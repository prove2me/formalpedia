-- Prove2me | solution 1 for QSPHamSim.Main.quantum_signal_processing
-- status  : ACCEPTED   (prove)
-- author  : @Helton
-- created : 2026-11-29T15:47:36.488131+00:00
-- url     : https://prove2.me/submissions/5d1af1ac-1432-4eb4-b88c-215156c401fc

import Mathlib
import Definitions.hex_b0.hex_5f.Def_QSPHamSim_Main_Setting

set_option autoImplicit false

open QSPHamSim.Main Matrix Complex Finset Polynomial
open scoped Kronecker ComplexConjugate

noncomputable section

/-! ### Part 1: Single-qubit rotation decomposition and projector algebra -/

private def qsp_E (k : ℤ) (θ : ℝ) : ℂ := Complex.exp ((k : ℂ) * (θ : ℂ) / 2 * I)

private def qsp_Pi (φ : ℝ) : QubitMatrix :=
  !![(1 : ℂ) / 2, Complex.exp (-(φ : ℂ) * I) / 2; Complex.exp ((φ : ℂ) * I) / 2, 1 / 2]

private theorem qsp_diag2 (a b : ℂ) : Matrix.diagonal ![a, b] = !![a, 0; 0, b] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private theorem qsp_R_eq (φ θ : ℝ) :
    R φ θ = qsp_E (-1) θ • qsp_Pi φ + qsp_E 1 θ • (1 - qsp_Pi φ) := by
  set u : ℂ := Complex.exp ((φ : ℂ) * I) with hu
  have hu0 : u ≠ 0 := Complex.exp_ne_zero _
  have hub : Complex.exp (-(φ : ℂ) * I) = u⁻¹ := by
    rw [hu, ← Complex.exp_neg]; ring_nf
  have hub2 : Complex.exp (-((φ : ℂ) * I)) = u⁻¹ := by rw [← hub]; ring_nf
  set s : ℂ := -(Complex.I * ((θ / 2 : ℝ) : ℂ)) with hs
  let V : QubitMatrix := !![1, 1; u, -u]
  let W : QubitMatrix := !![1 / 2, u⁻¹ / 2; 1 / 2, -u⁻¹ / 2]
  have hWV : W * V = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [W, V, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring
  have hVinv : V⁻¹ = W := Matrix.inv_eq_left_inv hWV
  have hVunit : IsUnit V := by
    have : IsUnit (W * V) := by rw [hWV]; exact isUnit_one
    exact isUnit_of_mul_isUnit_right this
  have hcos : ((Real.cos φ : ℝ) : ℂ) = (u + u⁻¹) / 2 := by
    rw [Complex.ofReal_cos, Complex.cos, hu, ← Complex.exp_neg]; ring_nf
  have hsin : ((Real.sin φ : ℝ) : ℂ) = (u - u⁻¹) / (2 * I) := by
    have h2 : (2 * I) ≠ 0 := by simp
    rw [eq_div_iff h2, Complex.ofReal_sin, Complex.sin, ← hu, hub]
    linear_combination (u⁻¹ - u) * Complex.I_sq
  have hXY : (Real.cos φ • sigmaX + Real.sin φ • sigmaY : QubitMatrix) = !![0, u⁻¹; u, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [sigmaX, sigmaY, Complex.real_smul, hcos, hsin, -Complex.ofReal_cos,
        -Complex.ofReal_sin]
    · field_simp; ring
    · field_simp; ring
  have harg : (s • (Real.cos φ • sigmaX + Real.sin φ • sigmaY) : QubitMatrix) =
      V * Matrix.diagonal ![s, -s] * V⁻¹ := by
    rw [hVinv, hXY, qsp_diag2]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [V, W, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring
  unfold R
  rw [← hs, harg, Matrix.exp_conj _ _ hVunit, Matrix.exp_diagonal, hVinv]
  have he1 : NormedSpace.exp ![s, -s] = ![qsp_E (-1) θ, qsp_E 1 θ] := by
    rw [Pi.exp_def]
    ext i
    fin_cases i <;>
    · simp [← Complex.exp_eq_exp_ℂ, qsp_E, hs]
      ring_nf
  rw [he1, qsp_diag2]
  ext i j
  fin_cases i <;> fin_cases j
  · simp [V, W, qsp_Pi, hub2, Matrix.mul_apply, Fin.sum_univ_two]; left; norm_num
  · simp [V, W, qsp_Pi, hub2, Matrix.mul_apply, Fin.sum_univ_two]; ring
  · simp [V, W, qsp_Pi, hub2, Matrix.mul_apply, Fin.sum_univ_two]; ring
  · simp [V, W, qsp_Pi, hub2, Matrix.mul_apply, Fin.sum_univ_two]; field_simp [hu0]; ring

private theorem qsp_E_add (a b : ℤ) (θ : ℝ) : qsp_E a θ * qsp_E b θ = qsp_E (a + b) θ := by
  unfold qsp_E; rw [← Complex.exp_add]; congr 1; push_cast; ring

private theorem qsp_E_zero_left (θ : ℝ) : qsp_E 0 θ = 1 := by simp [qsp_E]

private theorem qsp_E_at_zero (k : ℤ) : qsp_E k 0 = 1 := by simp [qsp_E]

private theorem qsp_E_conj (k : ℤ) (θ : ℝ) : conj (qsp_E k θ) = qsp_E (-k) θ := by
  unfold qsp_E; rw [← Complex.exp_conj]; congr 1
  simp [map_mul, map_div₀, map_ofNat, Complex.conj_ofReal]; ring

private theorem qsp_E_star (k : ℤ) (θ : ℝ) : star (qsp_E k θ) = qsp_E (-k) θ :=
  qsp_E_conj k θ

private theorem qsp_expPhi_neg (φ : ℝ) :
    Complex.exp (-((φ : ℂ) * I)) = (Complex.exp ((φ : ℂ) * I))⁻¹ :=
  Complex.exp_neg _

private theorem qsp_expPhi (φ : ℝ) :
    Complex.exp (-(φ : ℂ) * I) = (Complex.exp ((φ : ℂ) * I))⁻¹ := by
  rw [neg_mul, Complex.exp_neg]

private theorem qsp_conj_expPhi (φ : ℝ) :
    conj (Complex.exp ((φ : ℂ) * I)) = (Complex.exp ((φ : ℂ) * I))⁻¹ := by
  rw [← Complex.exp_conj, ← qsp_expPhi]; congr 1; simp

private theorem qsp_Pi_idem (φ : ℝ) : qsp_Pi φ * qsp_Pi φ = qsp_Pi φ := by
  have hu := Complex.exp_ne_zero ((φ : ℂ) * I)
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [qsp_Pi, qsp_expPhi_neg, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring

private theorem qsp_Pi_star (φ : ℝ) : star (qsp_Pi φ) = qsp_Pi φ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [qsp_Pi, qsp_expPhi_neg, Matrix.star_apply, qsp_conj_expPhi]

private theorem qsp_ZZ : sigmaZ * sigmaZ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sigmaZ, Matrix.mul_apply, Fin.sum_univ_two]

private theorem qsp_ZPi (φ : ℝ) : (1 - qsp_Pi φ) * sigmaZ = sigmaZ * qsp_Pi φ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [qsp_Pi, sigmaZ, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private theorem qsp_PiZ (φ : ℝ) : qsp_Pi φ * sigmaZ = sigmaZ * (1 - qsp_Pi φ) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [qsp_Pi, sigmaZ, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private theorem qsp_R_zero (φ : ℝ) : R φ 0 = 1 := by
  rw [qsp_R_eq, qsp_E_at_zero, qsp_E_at_zero, one_smul, one_smul, add_sub_cancel]

private theorem qsp_R_unitary (φ θ : ℝ) : star (R φ θ) * R φ θ = 1 := by
  rw [qsp_R_eq]
  set P := qsp_Pi φ
  have hPP : P * P = P := qsp_Pi_idem φ
  have hPs : star P = P := qsp_Pi_star φ
  have hw : qsp_E 1 θ * qsp_E (-1) θ = 1 := by rw [qsp_E_add]; simp [qsp_E_zero_left]
  rw [star_add, star_smul, star_smul, star_sub, star_one, hPs, qsp_E_star, qsp_E_star]
  simp only [neg_neg, add_mul, mul_add, smul_mul_smul_comm, mul_sub, sub_mul, mul_one, one_mul,
    hPP, sub_self, smul_zero, zero_add, add_zero]
  rw [hw, mul_comm (qsp_E (-1) θ), hw, one_smul, one_smul]
  abel

private theorem qsp_list_prod_unitary :
    ∀ L : List QubitMatrix, (∀ M ∈ L, star M * M = 1) → star L.prod * L.prod = 1 := by
  intro L
  induction L with
  | nil => intro _; simp
  | cons M Ms ih =>
    intro hM
    have h1 : star M * M = 1 := hM M (List.mem_cons_self ..)
    have h2 : star Ms.prod * Ms.prod = 1 := ih (fun X hX => hM X (List.mem_cons_of_mem M hX))
    rw [List.prod_cons, star_mul]
    calc star Ms.prod * star M * (M * Ms.prod)
        = star Ms.prod * (star M * M) * Ms.prod := by simp only [mul_assoc]
      _ = star Ms.prod * Ms.prod := by rw [h1, mul_one]
      _ = 1 := h2

private theorem qsp_seq_unitary (N : ℕ) (φ : Fin N → ℝ) (θ : ℝ) :
    star (qspSeq N φ θ) * qspSeq N φ θ = 1 := by
  unfold qspSeq
  apply qsp_list_prod_unitary
  intro M hM
  rw [List.mem_reverse, List.mem_ofFn] at hM
  obtain ⟨k, rfl⟩ := hM
  exact qsp_R_unitary (φ k) θ

/-! ### Part 2: Laurent peeling, coefficient extraction, and QSP phase synthesis -/

private def qsp_ev (n : ℕ) (c : ℕ → QubitMatrix) (θ : ℝ) : QubitMatrix :=
  ∑ j ∈ range (n + 1), qsp_E (2 * (j : ℤ) - n) θ • c j

private theorem qsp_peel (m : ℕ) (c : ℕ → QubitMatrix) (φ : ℝ)
    (hsym : ∀ j ≤ m + 1, c (m + 1 - j) = sigmaZ * c j * sigmaZ)
    (hP : qsp_Pi φ * c (m + 1) = 0) (θ : ℝ) :
    qsp_ev (m + 1) c θ =
      R φ θ * qsp_ev m (fun j => (1 - qsp_Pi φ) * c (j + 1) + qsp_Pi φ * c j) θ := by
  set P := qsp_Pi φ with hPdef
  have hPP : P * P = P := qsp_Pi_idem φ
  have hP1 : P * (1 - P) = 0 := by rw [mul_sub, mul_one, hPP, sub_self]
  have h1P : (1 - P) * P = 0 := by rw [sub_mul, one_mul, hPP, sub_self]
  have h11 : (1 - P) * (1 - P) = 1 - P := by rw [sub_mul, one_mul, hP1, sub_zero]
  have h0 : (1 - P) * c 0 = 0 := by
    have hc0 : c 0 = sigmaZ * c (m + 1) * sigmaZ := by simpa using hsym (m + 1) le_rfl
    rw [hc0, ← mul_assoc, ← mul_assoc, hPdef, qsp_ZPi, mul_assoc sigmaZ, ← hPdef, hP,
      mul_zero, zero_mul]
  have key : ∀ j : ℕ, (qsp_E (-1) θ • P + qsp_E 1 θ • (1 - P)) *
      (qsp_E (2 * (j : ℤ) - (m : ℕ)) θ • ((1 - P) * c (j + 1) + P * c j)) =
      qsp_E (2 * (j : ℤ) - ((m + 1 : ℕ) : ℤ)) θ • (P * c j) +
      qsp_E (2 * ((j + 1 : ℕ) : ℤ) - ((m + 1 : ℕ) : ℤ)) θ • ((1 - P) * c (j + 1)) := by
    intro j
    have e1 : qsp_E (-1) θ * qsp_E (2 * (j : ℤ) - (m : ℕ)) θ =
        qsp_E (2 * (j : ℤ) - ((m + 1 : ℕ) : ℤ)) θ := by
      rw [qsp_E_add]; congr 1; push_cast; ring
    have e2 : qsp_E 1 θ * qsp_E (2 * (j : ℤ) - (m : ℕ)) θ =
        qsp_E (2 * ((j + 1 : ℕ) : ℤ) - ((m + 1 : ℕ) : ℤ)) θ := by
      rw [qsp_E_add]; congr 1; push_cast; ring
    rw [add_mul, smul_mul_smul_comm, smul_mul_smul_comm, e1, e2]
    simp only [mul_add, ← mul_assoc, hPP, hP1, h1P, h11, zero_mul, add_zero, zero_add]
  rw [qsp_R_eq, ← hPdef]
  unfold qsp_ev
  rw [Finset.mul_sum]
  simp_rw [key]
  rw [Finset.sum_add_distrib]
  have hsplit : ∀ j : ℕ, qsp_E (2 * (j : ℤ) - ((m + 1 : ℕ) : ℤ)) θ • c j =
      qsp_E (2 * (j : ℤ) - ((m + 1 : ℕ) : ℤ)) θ • (P * c j) +
      qsp_E (2 * (j : ℤ) - ((m + 1 : ℕ) : ℤ)) θ • ((1 - P) * c j) := by
    intro j; rw [← smul_add, ← add_mul, add_sub_cancel, one_mul]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, Finset.sum_range_succ (fun j => qsp_E _ θ • (P * c j)),
    Finset.sum_range_succ' (fun j => qsp_E (2 * (j : ℤ) - ((m + 1 : ℕ) : ℤ)) θ • ((1 - P) * c j)),
    hP, h0, smul_zero, smul_zero, add_zero, add_zero]

private theorem qsp_circle_E (z : ℂ) (hz : ‖z‖ = 1) : ∃ θ : ℝ, qsp_E 1 θ = z := by
  refine ⟨2 * Complex.arg z, ?_⟩
  have h := Complex.norm_mul_exp_arg_mul_I z
  rw [hz] at h
  simp only [Complex.ofReal_one, one_mul] at h
  calc qsp_E 1 (2 * Complex.arg z)
      = Complex.exp ((Complex.arg z : ℂ) * I) := by unfold qsp_E; congr 1; push_cast; ring
    _ = z := h

private theorem qsp_circle_infinite : {z : ℂ | ‖z‖ = 1}.Infinite := by
  have hinj : Set.InjOn (fun t : ℝ => Complex.exp (t * I)) (Set.Ioo 0 1) := by
    intro x hx y hy hxy
    have h1 := Complex.arg_cos_add_sin_mul_I (θ := x)
      ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2, Real.pi_gt_three]⟩
    have h2 := Complex.arg_cos_add_sin_mul_I (θ := y)
      ⟨by linarith [hy.1, Real.pi_pos], by linarith [hy.2, Real.pi_gt_three]⟩
    rw [← Complex.exp_mul_I] at h1 h2
    rw [← h1, ← h2]
    exact congrArg Complex.arg hxy
  have himg := (Set.infinite_image_iff hinj).2 (Set.Ioo_infinite (by norm_num : (0 : ℝ) < 1))
  refine himg.mono ?_
  rintro z ⟨t, -, rfl⟩
  simp [Complex.norm_exp_ofReal_mul_I]

private theorem qsp_poly_eq_zero (P : Polynomial ℂ) (h : ∀ z : ℂ, ‖z‖ = 1 → P.eval z = 0) :
    P = 0 :=
  Polynomial.eq_zero_of_infinite_isRoot P (qsp_circle_infinite.mono (fun z hz => h z hz))

private theorem qsp_extract {ι : Type*} (s : Finset ι) (e : ι → ℤ) (a : ι → ℂ) (b : ℂ)
    (e0 : ℤ) (h : ∀ θ : ℝ, ∑ i ∈ s, a i * qsp_E (e i) θ = b * qsp_E e0 θ) (m : ℤ)
    (hm : m ≠ e0) : ∑ i ∈ s.filter (fun i => e i = m), a i = 0 := by
  classical
  set K : ℕ := (∑ i ∈ s, (e i).natAbs) + e0.natAbs with hKdef
  have hK : ∀ i ∈ s, 0 ≤ e i + K := by
    intro i hi
    have : (e i).natAbs ≤ ∑ i ∈ s, (e i).natAbs :=
      Finset.single_le_sum (f := fun i => (e i).natAbs) (fun _ _ => Nat.zero_le _) hi
    omega
  have hK0 : 0 ≤ e0 + K := by omega
  have hpow : ∀ θ : ℝ, ∀ k : ℤ, 0 ≤ k → qsp_E 1 θ ^ k.toNat = qsp_E k θ := by
    intro θ k hk
    unfold qsp_E
    rw [← Complex.exp_nat_mul]; congr 1
    have : ((k.toNat : ℕ) : ℂ) = (k : ℂ) := by exact_mod_cast Int.toNat_of_nonneg hk
    rw [this]; push_cast; ring
  have hshift : ∀ θ : ℝ, ∀ k : ℤ, qsp_E (k + K) θ = qsp_E K θ * qsp_E k θ := by
    intro θ k; rw [qsp_E_add]; congr 1; ring
  let P : Polynomial ℂ := (∑ i ∈ s, Polynomial.C (a i) * Polynomial.X ^ (e i + K).toNat) -
    Polynomial.C b * Polynomial.X ^ (e0 + K).toNat
  have hP : P = 0 := by
    apply qsp_poly_eq_zero
    intro z hz
    obtain ⟨θ, rfl⟩ := qsp_circle_E z hz
    simp only [P, Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [Finset.sum_congr rfl (fun i hi => by rw [hpow θ _ (hK i hi)]), hpow θ _ hK0]
    calc (∑ i ∈ s, a i * qsp_E (e i + K) θ) - b * qsp_E (e0 + K) θ
        = qsp_E K θ * ((∑ i ∈ s, a i * qsp_E (e i) θ) - b * qsp_E e0 θ) := by
          rw [mul_sub, Finset.mul_sum]
          simp only [hshift]
          congr 1
          · exact Finset.sum_congr rfl (fun i _ => by ring)
          · ring
      _ = 0 := by rw [h θ, sub_self, mul_zero]
  have hc := congrArg (fun P : Polynomial ℂ => P.coeff (m + K).toNat) hP
  simp only [P, Polynomial.coeff_sub, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_zero] at hc
  by_cases hmK : 0 ≤ m + K
  · have hne0 : (m + K).toNat ≠ (e0 + K).toNat := by
      intro h'
      have h1 := Int.toNat_of_nonneg hmK
      have h2 := Int.toNat_of_nonneg hK0
      apply hm; omega
    rw [if_neg hne0, sub_zero] at hc
    rw [Finset.sum_filter]
    trans (∑ x ∈ s, if (m + ↑K).toNat = (e x + ↑K).toNat then a x else 0)
    · refine Finset.sum_congr rfl (fun i hi => ?_)
      have hKi := hK i hi
      have h1 := Int.toNat_of_nonneg hmK
      have h2 := Int.toNat_of_nonneg hKi
      by_cases hi' : e i = m
      · rw [if_pos hi', if_pos (by rw [hi'])]
      · rw [if_neg hi', if_neg (by omega)]
    · exact hc
  · rw [Finset.sum_filter]
    refine Finset.sum_eq_zero (fun i hi => ?_)
    have := hK i hi
    rw [if_neg (by omega)]

private theorem qsp_star_ev_mul (n : ℕ) (c : ℕ → QubitMatrix) (θ : ℝ) :
    star (qsp_ev n c θ) * qsp_ev n c θ =
      ∑ p ∈ range (n + 1) ×ˢ range (n + 1),
        qsp_E (2 * (p.2 : ℤ) - 2 * (p.1 : ℤ)) θ • (star (c p.1) * c p.2) := by
  unfold qsp_ev
  rw [star_sum, Finset.sum_mul_sum, Finset.sum_product]
  refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => ?_))
  rw [star_smul, smul_mul_smul_comm, qsp_E_star, qsp_E_add]
  congr 2; ring

private theorem qsp_ev_mul_star (n : ℕ) (c : ℕ → QubitMatrix) (θ : ℝ) :
    qsp_ev n c θ * star (qsp_ev n c θ) =
      ∑ p ∈ range (n + 1) ×ˢ range (n + 1),
        qsp_E (2 * (p.1 : ℤ) - 2 * (p.2 : ℤ)) θ • (c p.1 * star (c p.2)) := by
  unfold qsp_ev
  rw [star_sum, Finset.sum_mul_sum, Finset.sum_product]
  refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => ?_))
  rw [star_smul, smul_mul_smul_comm, qsp_E_star, qsp_E_add]
  congr 2; ring

private theorem qsp_filter_corner (n : ℕ) (hn : 1 ≤ n) :
    (range (n + 1) ×ˢ range (n + 1)).filter
      (fun p : ℕ × ℕ => 2 * (p.2 : ℤ) - 2 * (p.1 : ℤ) = -2 * (n : ℤ)) = {(n, 0)} := by
  ext ⟨j, k⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_singleton,
    Prod.mk.injEq]
  omega

private theorem qsp_unit_coeff (n : ℕ) (hn : 1 ≤ n) (c : ℕ → QubitMatrix)
    (hU : ∀ θ, star (qsp_ev n c θ) * qsp_ev n c θ = 1) : star (c n) * c 0 = 0 := by
  ext a b
  have key : ∀ θ : ℝ, ∑ p ∈ range (n + 1) ×ˢ range (n + 1),
      (star (c p.1) * c p.2) a b * qsp_E (2 * (p.2 : ℤ) - 2 * (p.1 : ℤ)) θ =
      (1 : QubitMatrix) a b * qsp_E 0 θ := by
    intro θ
    have := congrArg (fun M : QubitMatrix => M a b) (hU θ)
    simp only [qsp_star_ev_mul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at this
    rw [qsp_E_zero_left, mul_one, ← this]
    exact Finset.sum_congr rfl (fun p _ => by ring)
  have := qsp_extract _ (fun p : ℕ × ℕ => 2 * (p.2 : ℤ) - 2 * (p.1 : ℤ))
    (fun p => (star (c p.1) * c p.2) a b) _ 0 key (-2 * (n : ℤ)) (by omega)
  rw [qsp_filter_corner n hn, Finset.sum_singleton] at this
  simpa using this

private theorem qsp_unit_coeff' (n : ℕ) (hn : 1 ≤ n) (c : ℕ → QubitMatrix)
    (hU : ∀ θ, qsp_ev n c θ * star (qsp_ev n c θ) = 1) : c 0 * star (c n) = 0 := by
  ext a b
  have key : ∀ θ : ℝ, ∑ p ∈ range (n + 1) ×ˢ range (n + 1),
      (c p.2 * star (c p.1)) a b * qsp_E (2 * (p.2 : ℤ) - 2 * (p.1 : ℤ)) θ =
      (1 : QubitMatrix) a b * qsp_E 0 θ := by
    intro θ
    have := congrArg (fun M : QubitMatrix => M a b) (hU θ)
    simp only [qsp_ev_mul_star, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at this
    rw [qsp_E_zero_left, mul_one, ← this]
    rw [Finset.sum_product, Finset.sum_product, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => by ring))
  have := qsp_extract _ (fun p : ℕ × ℕ => 2 * (p.2 : ℤ) - 2 * (p.1 : ℤ))
    (fun p => (c p.2 * star (c p.1)) a b) _ 0 key (-2 * (n : ℤ)) (by omega)
  rw [qsp_filter_corner n hn, Finset.sum_singleton] at this
  simpa using this

private theorem qsp_exists_phase (M : QubitMatrix)
    (h1 : star M * sigmaZ * M = 0) (h2 : M * sigmaZ * star M = 0) :
    ∃ φ : ℝ, qsp_Pi φ * M = 0 := by
  set a := M 0 0
  set b := M 0 1
  set c := M 1 0
  set d := M 1 1
  have h1_00 : conj a * a = conj c * c := by
    have := congrArg (fun X : QubitMatrix => X 0 0) h1
    simp only [Matrix.mul_apply, Matrix.star_apply, Complex.star_def, sigmaZ, Fin.sum_univ_two,
      Matrix.zero_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at this
    change conj (M 0 0) * M 0 0 = conj (M 1 0) * M 1 0
    linear_combination this
  have h1_01 : conj a * b = conj c * d := by
    have := congrArg (fun X : QubitMatrix => X 0 1) h1
    simp only [Matrix.mul_apply, Matrix.star_apply, Complex.star_def, sigmaZ, Fin.sum_univ_two,
      Matrix.zero_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at this
    change conj (M 0 0) * M 0 1 = conj (M 1 0) * M 1 1
    linear_combination this
  have h2_00 : a * conj a = b * conj b := by
    have := congrArg (fun X : QubitMatrix => X 0 0) h2
    simp only [Matrix.mul_apply, Matrix.star_apply, Complex.star_def, sigmaZ, Fin.sum_univ_two,
      Matrix.zero_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at this
    change M 0 0 * conj (M 0 0) = M 0 1 * conj (M 0 1)
    linear_combination this
  have h2_11 : c * conj c = d * conj d := by
    have := congrArg (fun X : QubitMatrix => X 1 1) h2
    simp only [Matrix.mul_apply, Matrix.star_apply, Complex.star_def, sigmaZ, Fin.sum_univ_two,
      Matrix.zero_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at this
    change M 1 0 * conj (M 1 0) = M 1 1 * conj (M 1 1)
    linear_combination this
  by_cases ha : a = 0
  · have hb : b = 0 := by
      have : b * conj b = 0 := by rw [← h2_00, ha, zero_mul]
      simpa using this
    have hc : c = 0 := by
      have : conj c * c = 0 := by rw [← h1_00, ha, mul_zero]
      simpa using this
    have hd : d = 0 := by
      have : d * conj d = 0 := by rw [← h2_11, hc, zero_mul]
      simpa using this
    refine ⟨0, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [qsp_Pi, Matrix.mul_apply, Fin.sum_univ_two, a, b, c, d, ha, hb, hc, hd]
  · have hca : conj a ≠ 0 := by simpa using ha
    have hc : c ≠ 0 := by
      intro hc0
      have : conj a * a = 0 := by rw [h1_00, hc0, mul_zero]
      exact mul_ne_zero hca ha this
    have hns : Complex.normSq c = Complex.normSq a := by
      have h1' : ((Complex.normSq a : ℝ) : ℂ) = ((Complex.normSq c : ℝ) : ℂ) := by
        rw [Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_conj_mul_self, h1_00]
      exact_mod_cast h1'.symm
    have hnorm : ‖-c / a‖ = 1 := by
      rw [norm_div, norm_neg]
      have hna : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
      have hnc : ‖c‖ = ‖a‖ := by
        have hsq : ‖c‖ ^ 2 = ‖a‖ ^ 2 := by
          rw [Complex.sq_norm, Complex.sq_norm, hns]
        nlinarith [norm_nonneg c, norm_nonneg a]
      rw [hnc, div_self hna]
    set φ : ℝ := Complex.arg (-c / a)
    have hexp : Complex.exp ((φ : ℂ) * I) = -c / a := by
      have h := Complex.norm_mul_exp_arg_mul_I (-c / a)
      rw [hnorm] at h
      simpa [φ] using h
    have hexp_neg : Complex.exp (-((φ : ℂ) * I)) = -a / c := by
      rw [Complex.exp_neg, hexp]
      field_simp
    have hcb : c * b = a * d := by
      have h0 : conj a * (c * b - a * d) = 0 := by
        calc conj a * (c * b - a * d)
            = c * (conj a * b) - (conj a * a) * d := by ring
          _ = c * (conj c * d) - (conj c * c) * d := by rw [h1_01, h1_00]
          _ = 0 := by ring
      exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hca)
    refine ⟨φ, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [qsp_Pi, Matrix.mul_apply, Fin.sum_univ_two, neg_mul, hexp, hexp_neg] <;>
      simp only [show M 0 0 = a from rfl, show M 0 1 = b from rfl,
        show M 1 0 = c from rfl, show M 1 1 = d from rfl] <;>
      field_simp [ha, hc]
    · ring
    · linear_combination hcb
    · ring
    · linear_combination -hcb

private theorem qsp_mul_star_eq_one {M : QubitMatrix} (h : star M * M = 1) : M * star M = 1 := by
  have hinv : M⁻¹ = star M := Matrix.inv_eq_left_inv h
  have hdet : IsUnit M.det := isUnit_iff_ne_zero.mpr fun hd => by
    have h1 : (star M).det * M.det = 1 := by rw [← Matrix.det_mul, h, Matrix.det_one]
    rw [hd, mul_zero] at h1
    exact zero_ne_one h1
  rw [← hinv, Matrix.mul_nonsing_inv M hdet]

private theorem qsp_seq_snoc (m : ℕ) (ψ : Fin m → ℝ) (φ : ℝ) (θ : ℝ) :
    qspSeq (m + 1) (Fin.snoc (α := fun _ => ℝ) ψ φ) θ = R φ θ * qspSeq m ψ θ := by
  unfold qspSeq
  have hlist : List.ofFn (fun k : Fin (m + 1) => R (Fin.snoc (α := fun _ => ℝ) ψ φ k) θ) =
      List.ofFn (fun k : Fin m => R (ψ k) θ) ++ [R φ θ] := by
    refine List.ext_getElem ?_ ?_
    · simp
    · intro i hi1 hi2
      simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn]
      split_ifs with h
      · have : (⟨i, by omega⟩ : Fin (m + 1)) = Fin.castSucc ⟨i, h⟩ := rfl
        rw [this, Fin.snoc_castSucc]
      · have hi : i = m := by simp at hi1; omega
        have : (⟨i, by omega⟩ : Fin (m + 1)) = Fin.last m := Fin.ext hi
        rw [this, Fin.snoc_last]
        simp [hi]
  rw [hlist, List.reverse_append, List.reverse_singleton, List.prod_append, List.prod_singleton]

private theorem qsp_ev_synthesis : ∀ (n : ℕ) (c : ℕ → QubitMatrix),
    (∀ θ, star (qsp_ev n c θ) * qsp_ev n c θ = 1) →
    (∀ j ≤ n, c (n - j) = sigmaZ * c j * sigmaZ) →
    qsp_ev n c 0 = 1 →
    ∃ φ : Fin n → ℝ, ∀ θ, qspSeq n φ θ = qsp_ev n c θ := by
  intro n
  induction n with
  | zero =>
    intro c _ _ h0
    refine ⟨Fin.elim0, fun θ => ?_⟩
    simp only [qspSeq, List.ofFn_zero, List.reverse_nil, List.prod_nil]
    have hc0 : c 0 = 1 := by simpa [qsp_ev, qsp_E_at_zero] using h0
    simp [qsp_ev, qsp_E_zero_left, hc0]
  | succ m ih =>
    intro c hU hsym h0
    have hU' : ∀ θ, qsp_ev (m + 1) c θ * star (qsp_ev (m + 1) c θ) = 1 := fun θ =>
      qsp_mul_star_eq_one (hU θ)
    have hc0_eq : c 0 = sigmaZ * c (m + 1) * sigmaZ := by simpa using hsym (m + 1) le_rfl
    have h1 : star (c (m + 1)) * sigmaZ * c (m + 1) = 0 := by
      have h := qsp_unit_coeff (m + 1) (Nat.succ_pos m) c hU
      rw [hc0_eq] at h
      calc star (c (m + 1)) * sigmaZ * c (m + 1)
          = (star (c (m + 1)) * (sigmaZ * c (m + 1) * sigmaZ)) * sigmaZ := by
            simp only [mul_assoc, qsp_ZZ, mul_one]
        _ = 0 * sigmaZ := by rw [h]
        _ = 0 := zero_mul _
    have h2 : c (m + 1) * sigmaZ * star (c (m + 1)) = 0 := by
      have h := qsp_unit_coeff' (m + 1) (Nat.succ_pos m) c hU'
      rw [hc0_eq] at h
      calc c (m + 1) * sigmaZ * star (c (m + 1))
          = sigmaZ * ((sigmaZ * c (m + 1) * sigmaZ) * star (c (m + 1))) := by
            simp only [← mul_assoc, qsp_ZZ, one_mul]
        _ = sigmaZ * 0 := by rw [h]
        _ = 0 := mul_zero _
    obtain ⟨φ, hP⟩ := qsp_exists_phase (c (m + 1)) h1 h2
    let c' : ℕ → QubitMatrix := fun j => (1 - qsp_Pi φ) * c (j + 1) + qsp_Pi φ * c j
    have hpeel : ∀ θ, qsp_ev (m + 1) c θ = R φ θ * qsp_ev m c' θ :=
      qsp_peel m c φ hsym hP
    have hinv : ∀ θ, qsp_ev m c' θ = star (R φ θ) * qsp_ev (m + 1) c θ := fun θ => by
      rw [hpeel θ, ← mul_assoc, qsp_R_unitary, one_mul]
    have hU_next : ∀ θ, star (qsp_ev m c' θ) * qsp_ev m c' θ = 1 := fun θ => by
      have hR' : R φ θ * star (R φ θ) = 1 := qsp_mul_star_eq_one (qsp_R_unitary φ θ)
      rw [hinv θ, star_mul, star_star]
      calc star (qsp_ev (m + 1) c θ) * R φ θ * (star (R φ θ) * qsp_ev (m + 1) c θ)
          = star (qsp_ev (m + 1) c θ) * (R φ θ * star (R φ θ)) * qsp_ev (m + 1) c θ := by
            simp only [mul_assoc]
        _ = star (qsp_ev (m + 1) c θ) * qsp_ev (m + 1) c θ := by rw [hR', mul_one]
        _ = 1 := hU θ
    have hsym_next : ∀ j ≤ m, c' (m - j) = sigmaZ * c' j * sigmaZ := by
      intro j hj
      dsimp only [c']
      have h1' : m - j + 1 = m + 1 - j := by omega
      have h2' : m - j = m + 1 - (j + 1) := by omega
      rw [h1', h2', hsym j (by omega), hsym (j + 1) (by omega)]
      simp only [mul_add, add_mul, ← mul_assoc, qsp_ZPi, qsp_PiZ]
      abel
    have h0_next : qsp_ev m c' 0 = 1 := by
      rw [hinv 0, qsp_R_zero, star_one, h0, one_mul]
    obtain ⟨ψ, hψ⟩ := ih c' hU_next hsym_next h0_next
    refine ⟨Fin.snoc (α := fun _ => ℝ) ψ φ, fun θ => ?_⟩
    rw [qsp_seq_snoc, hψ θ, hpeel θ]

private theorem qsp_sum_centered {α : Type*} [AddCommMonoid α] (M : ℕ) (f : ℕ → α) :
    ∑ j ∈ range (2 * M + 1), f j = f M + ∑ k ∈ Icc 1 M, (f (M + k) + f (M - k)) := by
  have hsplit1 : ∑ j ∈ range (2 * M + 1), f j =
      (∑ j ∈ range M, f j) + f M + ∑ j ∈ Ico (M + 1) (2 * M + 1), f j := by
    have h1 : range (2 * M + 1) = range (M + 1) ∪ Ico (M + 1) (2 * M + 1) := by
      ext x; simp only [mem_range, mem_union, mem_Ico]; omega
    have hd : Disjoint (range (M + 1)) (Ico (M + 1) (2 * M + 1)) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [mem_range, mem_Ico] at hx1 hx2; omega
    rw [h1, Finset.sum_union hd, Finset.sum_range_succ]
  have hleft : ∑ j ∈ range M, f j = ∑ k ∈ Icc 1 M, f (M - k) := by
    refine Finset.sum_bij (fun j _ => M - j) ?_ ?_ ?_ ?_
    · intro j hj; simp only [mem_range, mem_Icc] at hj ⊢; omega
    · intro j1 hj1 j2 hj2 h; simp only [mem_range] at hj1 hj2; omega
    · intro k hk; refine ⟨M - k, ?_, ?_⟩
      · simp only [mem_Icc, mem_range] at hk ⊢; omega
      · simp only [mem_Icc] at hk; omega
    · intro j hj; simp only [mem_range] at hj; congr 1; omega
  have hright : ∑ j ∈ Ico (M + 1) (2 * M + 1), f j = ∑ k ∈ Icc 1 M, f (M + k) := by
    refine Finset.sum_bij (fun j _ => j - M) ?_ ?_ ?_ ?_
    · intro j hj; simp only [mem_Ico, mem_Icc] at hj ⊢; omega
    · intro j1 hj1 j2 hj2 h; simp only [mem_Ico] at hj1 hj2; omega
    · intro k hk; refine ⟨M + k, ?_, ?_⟩
      · simp only [mem_Icc, mem_Ico] at hk ⊢; omega
      · omega
    · intro j hj; simp only [mem_Ico] at hj; congr 1; omega
  rw [hsplit1, hleft, hright, Finset.sum_add_distrib]
  abel

private theorem qsp_E_two_add (k : ℕ) (θ : ℝ) :
    qsp_E (2 * (k : ℤ)) θ + qsp_E (-(2 * (k : ℤ))) θ = 2 * ((Real.cos ((k : ℝ) * θ) : ℝ) : ℂ) := by
  unfold qsp_E
  rw [Complex.ofReal_cos, Complex.cos]
  have h1 : ((2 * (k : ℤ) : ℤ) : ℂ) * (θ : ℂ) / 2 * I = ((k : ℝ) * θ : ℂ) * I := by
    push_cast; ring
  have h2 : ((-(2 * (k : ℤ)) : ℤ) : ℂ) * (θ : ℂ) / 2 * I = -(((k : ℝ) * θ : ℂ) * I) := by
    push_cast; ring
  rw [h1, h2]
  push_cast
  rw [neg_mul]
  ring

private theorem qsp_E_two_sub (k : ℕ) (θ : ℝ) :
    qsp_E (2 * (k : ℤ)) θ - qsp_E (-(2 * (k : ℤ))) θ = 2 * I * ((Real.sin ((k : ℝ) * θ) : ℝ) : ℂ) := by
  unfold qsp_E
  rw [Complex.ofReal_sin, Complex.sin]
  have h1 : ((2 * (k : ℤ) : ℤ) : ℂ) * (θ : ℂ) / 2 * I = ((k : ℝ) * θ : ℂ) * I := by
    push_cast; ring
  have h2 : ((-(2 * (k : ℤ)) : ℤ) : ℂ) * (θ : ℂ) / 2 * I = -(((k : ℝ) * θ : ℂ) * I) := by
    push_cast; ring
  rw [h1, h2]
  have h2I : (2 * I : ℂ) ≠ 0 := by simp
  push_cast
  field_simp [h2I]
  linear_combination (cexp ((k : ℂ) * θ * I) - cexp (-((k : ℂ) * θ * I))) * Complex.I_sq

private theorem qsp_ZXZ : sigmaZ * sigmaX * sigmaZ = -sigmaX := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sigmaX, sigmaZ, Matrix.mul_apply, Fin.sum_univ_two]

private theorem qsp_ZYZ : sigmaZ * sigmaY * sigmaZ = -sigmaY := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sigmaY, sigmaZ, Matrix.mul_apply, Fin.sum_univ_two]

private theorem qsp_pauli_unitary (a b c d : ℝ) (h : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1) :
    let U : QubitMatrix := (a : ℂ) • 1 + (I * (b : ℂ)) • sigmaZ +
      (I * (c : ℂ)) • sigmaX + (I * (d : ℂ)) • sigmaY
    star U * U = 1 := by
  intro U
  have hC : (a : ℂ) ^ 2 + (b : ℂ) ^ 2 + (c : ℂ) ^ 2 + (d : ℂ) ^ 2 = 1 := by exact_mod_cast h
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [U, sigmaX, sigmaY, sigmaZ, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two]
  · linear_combination hC - ((b : ℂ) ^ 2 + (c : ℂ) ^ 2) * Complex.I_sq +
      ((d : ℂ) ^ 2 * (I ^ 2 - 1)) * Complex.I_sq
  · ring
  · ring
  · linear_combination hC - ((b : ℂ) ^ 2 + (c : ℂ) ^ 2) * Complex.I_sq +
      ((d : ℂ) ^ 2 * (I ^ 2 - 1)) * Complex.I_sq

private theorem qsp_synthesis_even (M : ℕ) (A B C D : ℝ → ℝ)
    (hA : IsCosSeries M A) (hB : IsCosSeries M B)
    (hC : IsSinSeries M C) (hD : IsSinSeries M D)
    (hA0 : A 0 = 1) (hB0 : B 0 = 0)
    (hunit : ∀ θ, (A θ) ^ 2 + (B θ) ^ 2 + (C θ) ^ 2 + (D θ) ^ 2 = 1) :
    ∃ φ : Fin (2 * M) → ℝ, ∀ θ,
      qspSeq (2 * M) φ θ =
        (A θ : ℂ) • (1 : QubitMatrix) + (I * (B θ : ℂ)) • sigmaZ +
        (I * (C θ : ℂ)) • sigmaX + (I * (D θ : ℂ)) • sigmaY := by
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hB
  obtain ⟨cs, hcs⟩ := hC
  obtain ⟨ds, hds⟩ := hD
  let coeff : ℕ → QubitMatrix := fun j =>
    if j = M then
      (a 0 : ℂ) • (1 : QubitMatrix) + (I * (b 0 : ℂ)) • sigmaZ
    else if M < j then
      let k := j - M
      ((a k / 2 : ℝ) : ℂ) • (1 : QubitMatrix) + (I * ((b k / 2 : ℝ) : ℂ)) • sigmaZ +
      ((cs k / 2 : ℝ) : ℂ) • sigmaX + ((ds k / 2 : ℝ) : ℂ) • sigmaY
    else
      let k := M - j
      ((a k / 2 : ℝ) : ℂ) • (1 : QubitMatrix) + (I * ((b k / 2 : ℝ) : ℂ)) • sigmaZ -
      ((cs k / 2 : ℝ) : ℂ) • sigmaX - ((ds k / 2 : ℝ) : ℂ) • sigmaY
  have hev : ∀ θ, qsp_ev (2 * M) coeff θ =
      (A θ : ℂ) • (1 : QubitMatrix) + (I * (B θ : ℂ)) • sigmaZ +
      (I * (C θ : ℂ)) • sigmaX + (I * (D θ : ℂ)) • sigmaY := by
    intro θ
    unfold qsp_ev
    rw [qsp_sum_centered]
    have hM : qsp_E (2 * (M : ℤ) - ((2 * M : ℕ) : ℤ)) θ • coeff M =
        (a 0 : ℂ) • (1 : QubitMatrix) + (I * (b 0 : ℂ)) • sigmaZ := by
      have he0 : 2 * (M : ℤ) - ((2 * M : ℕ) : ℤ) = 0 := by omega
      rw [he0, qsp_E_zero_left, one_smul]
      simp [coeff]
    have hpair : ∀ k ∈ Icc 1 M,
        qsp_E (2 * ((M + k : ℕ) : ℤ) - ((2 * M : ℕ) : ℤ)) θ • coeff (M + k) +
        qsp_E (2 * ((M - k : ℕ) : ℤ) - ((2 * M : ℕ) : ℤ)) θ • coeff (M - k) =
        ((a k * Real.cos ((k : ℝ) * θ) : ℝ) : ℂ) • (1 : QubitMatrix) +
        (I * ((b k * Real.cos ((k : ℝ) * θ) : ℝ) : ℂ)) • sigmaZ +
        (I * ((cs k * Real.sin ((k : ℝ) * θ) : ℝ) : ℂ)) • sigmaX +
        (I * ((ds k * Real.sin ((k : ℝ) * θ) : ℝ) : ℂ)) • sigmaY := by
      intro k hk
      simp only [mem_Icc] at hk
      have he1 : 2 * ((M + k : ℕ) : ℤ) - ((2 * M : ℕ) : ℤ) = 2 * (k : ℤ) := by omega
      have he2 : 2 * ((M - k : ℕ) : ℤ) - ((2 * M : ℕ) : ℤ) = -(2 * (k : ℤ)) := by omega
      have hc1 : coeff (M + k) =
          ((a k / 2 : ℝ) : ℂ) • (1 : QubitMatrix) + (I * ((b k / 2 : ℝ) : ℂ)) • sigmaZ +
          ((cs k / 2 : ℝ) : ℂ) • sigmaX + ((ds k / 2 : ℝ) : ℂ) • sigmaY := by
        dsimp only [coeff]
        rw [if_neg (by omega), if_pos (by omega)]
        simp
      have hc2 : coeff (M - k) =
          ((a k / 2 : ℝ) : ℂ) • (1 : QubitMatrix) + (I * ((b k / 2 : ℝ) : ℂ)) • sigmaZ -
          ((cs k / 2 : ℝ) : ℂ) • sigmaX - ((ds k / 2 : ℝ) : ℂ) • sigmaY := by
        dsimp only [coeff]
        rw [if_neg (by omega), if_neg (by omega)]
        have : M - (M - k) = k := by omega
        simp [this]
      rw [he1, he2, hc1, hc2]
      set eP := qsp_E (2 * (k : ℤ)) θ
      set eM := qsp_E (-(2 * (k : ℤ))) θ
      have hadd : eP + eM = 2 * ((Real.cos ((k : ℝ) * θ) : ℝ) : ℂ) := qsp_E_two_add k θ
      have hsub : eP - eM = 2 * I * ((Real.sin ((k : ℝ) * θ) : ℝ) : ℂ) := qsp_E_two_sub k θ
      simp only [smul_add, smul_sub, smul_smul]
      have s1 : (eP * ((a k / 2 : ℝ) : ℂ)) • (1 : QubitMatrix) +
          (eM * ((a k / 2 : ℝ) : ℂ)) • (1 : QubitMatrix) =
          ((a k * Real.cos ((k : ℝ) * θ) : ℝ) : ℂ) • (1 : QubitMatrix) := by
        rw [← add_smul]; congr 1
        rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat]
        linear_combination ((a k : ℂ) / 2) * hadd
      have s2 : (eP * (I * ((b k / 2 : ℝ) : ℂ))) • sigmaZ +
          (eM * (I * ((b k / 2 : ℝ) : ℂ))) • sigmaZ =
          (I * ((b k * Real.cos ((k : ℝ) * θ) : ℝ) : ℂ)) • sigmaZ := by
        rw [← add_smul]; congr 1
        rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat]
        linear_combination (I * (b k : ℂ) / 2) * hadd
      have s3 : (eP * ((cs k / 2 : ℝ) : ℂ)) • sigmaX -
          (eM * ((cs k / 2 : ℝ) : ℂ)) • sigmaX =
          (I * ((cs k * Real.sin ((k : ℝ) * θ) : ℝ) : ℂ)) • sigmaX := by
        rw [← sub_smul]; congr 1
        rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat]
        linear_combination ((cs k : ℂ) / 2) * hsub
      have s4 : (eP * ((ds k / 2 : ℝ) : ℂ)) • sigmaY -
          (eM * ((ds k / 2 : ℝ) : ℂ)) • sigmaY =
          (I * ((ds k * Real.sin ((k : ℝ) * θ) : ℝ) : ℂ)) • sigmaY := by
        rw [← sub_smul]; congr 1
        rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat]
        linear_combination ((ds k : ℂ) / 2) * hsub
      rw [← s1, ← s2, ← s3, ← s4]
      abel
    rw [hM, Finset.sum_congr rfl hpair]
    simp only [Finset.sum_add_distrib, ← Finset.sum_smul]
    have hcos_sum : ∀ f : ℕ → ℝ,
        (f 0 : ℂ) + ∑ k ∈ Icc 1 M, ((f k * Real.cos ((k : ℝ) * θ) : ℝ) : ℂ) =
        ((∑ k ∈ range (M + 1), f k * Real.cos ((k : ℝ) * θ) : ℝ) : ℂ) := by
      intro f
      suffices hR : f 0 + ∑ k ∈ Icc 1 M, f k * Real.cos ((k : ℝ) * θ) =
          ∑ k ∈ range (M + 1), f k * Real.cos ((k : ℝ) * θ) by
        rw [← hR]; simp
      rw [Finset.sum_range_succ']
      have hIcc : ∑ k ∈ range M, f (k + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * θ) =
          ∑ k ∈ Icc 1 M, f k * Real.cos ((k : ℝ) * θ) := by
        refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
        · intro k hk; simp only [mem_range, mem_Icc] at hk ⊢; omega
        · intro k1 _ k2 _ h; omega
        · intro k hk; refine ⟨k - 1, ?_, ?_⟩
          · simp only [mem_Icc, mem_range] at hk ⊢; omega
          · simp only [mem_Icc] at hk; omega
        · intro k _; rfl
      rw [hIcc]
      simp [add_comm]
    have hA' : ((a 0 : ℂ) + ∑ k ∈ Icc 1 M, ((a k * Real.cos ((k : ℝ) * θ) : ℝ) : ℂ)) = (A θ : ℂ) := by
      rw [ha θ, hcos_sum a]
    have hB' : (I * (b 0 : ℂ) + ∑ k ∈ Icc 1 M, I * ((b k * Real.cos ((k : ℝ) * θ) : ℝ) : ℂ)) =
        I * (B θ : ℂ) := by
      rw [← Finset.mul_sum, ← mul_add, hcos_sum b, ← hb θ]
    have hC' : (∑ k ∈ Icc 1 M, I * ((cs k * Real.sin ((k : ℝ) * θ) : ℝ) : ℂ)) = I * (C θ : ℂ) := by
      rw [← Finset.mul_sum, hcs θ]; push_cast; rfl
    have hD' : (∑ k ∈ Icc 1 M, I * ((ds k * Real.sin ((k : ℝ) * θ) : ℝ) : ℂ)) = I * (D θ : ℂ) := by
      rw [← Finset.mul_sum, hds θ]; push_cast; rfl
    rw [← hA', ← hB', ← hC', ← hD', add_smul, add_smul]
    abel
  have hU : ∀ θ, star (qsp_ev (2 * M) coeff θ) * qsp_ev (2 * M) coeff θ = 1 := fun θ => by
    rw [hev θ]
    exact qsp_pauli_unitary (A θ) (B θ) (C θ) (D θ) (hunit θ)
  have hsym : ∀ j ≤ 2 * M, coeff (2 * M - j) = sigmaZ * coeff j * sigmaZ := by
    intro j hj
    dsimp only [coeff]
    by_cases hjM : j = M
    · rw [hjM]
      have h2 : 2 * M - M = M := by omega
      rw [if_pos h2, if_pos rfl]
      simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, qsp_ZZ, one_mul]
    · by_cases hlt : M < j
      · have h1' : 2 * M - j ≠ M := by omega
        have h2' : ¬ M < 2 * M - j := by omega
        have hk : M - (2 * M - j) = j - M := by omega
        rw [if_neg h1', if_neg h2', if_neg hjM, if_pos hlt, hk]
        simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one,
          qsp_ZZ, one_mul, qsp_ZXZ, qsp_ZYZ, smul_neg]
        abel
      · have h1' : 2 * M - j ≠ M := by omega
        have h2' : M < 2 * M - j := by omega
        have hk : 2 * M - j - M = M - j := by omega
        rw [if_neg h1', if_pos h2', if_neg hjM, if_neg hlt, hk]
        simp only [mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one,
          qsp_ZZ, one_mul, qsp_ZXZ, qsp_ZYZ, smul_neg, sub_neg_eq_add]
  have hC0 : C 0 = 0 := by rw [hcs 0]; simp
  have hD0 : D 0 = 0 := by rw [hds 0]; simp
  have h0 : qsp_ev (2 * M) coeff 0 = 1 := by
    rw [hev 0, hA0, hB0, hC0, hD0]
    simp
  obtain ⟨φ, hφ⟩ := qsp_ev_synthesis (2 * M) coeff hU hsym h0
  exact ⟨φ, fun θ => by rw [hφ θ, hev θ]⟩

/-! ### Part 3: Strict-positivity real Fejér–Riesz theorem and `(B, D)` completion -/

private theorem qsp_eval_map_conj (Q : Polynomial ℝ) (z : ℂ) :
    (Q.map (algebraMap ℝ ℂ)).eval (conj z) = conj ((Q.map (algebraMap ℝ ℂ)).eval z) := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, map_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  simp [Polynomial.coeff_map, Complex.conj_ofReal]

private theorem qsp_palindromic (d : ℕ) (Q : Polynomial ℝ) (P : ℝ → ℝ)
    (hdeg : Q.natDegree ≤ 2 * d)
    (heval : ∀ θ : ℝ, (Q.map (algebraMap ℝ ℂ)).eval (Complex.exp ((θ : ℂ) * I)) =
      Complex.exp (((d : ℕ) : ℂ) * (θ : ℂ) * I) * (P θ : ℂ)) :
    (∀ z : ℂ, z ≠ 0 →
      z ^ (2 * d) * (Q.map (algebraMap ℝ ℂ)).eval z⁻¹ = (Q.map (algebraMap ℝ ℂ)).eval z) ∧
    Q.coeff (2 * d) = Q.coeff 0 := by
  set Qc : Polynomial ℂ := Q.map (algebraMap ℝ ℂ)
  have hQcdeg : Qc.natDegree ≤ 2 * d := by
    rw [Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective]
    exact hdeg
  let Qrev : Polynomial ℂ :=
    ∑ j ∈ range (2 * d + 1), Polynomial.C ((Q.coeff (2 * d - j) : ℝ) : ℂ) * Polynomial.X ^ j
  have hQrev_eval : ∀ z : ℂ, z ≠ 0 → Qrev.eval z = z ^ (2 * d) * Qc.eval z⁻¹ := by
    intro z hz
    simp only [Qrev, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    have href : ∑ j ∈ range (2 * d + 1), ((Q.coeff (2 * d - j) : ℝ) : ℂ) * z ^ j =
        ∑ k ∈ range (2 * d + 1), ((Q.coeff k : ℝ) : ℂ) * z ^ (2 * d - k) := by
      have := Finset.sum_range_reflect
        (fun k => ((Q.coeff k : ℝ) : ℂ) * z ^ (2 * d - k)) (2 * d + 1)
      rw [← this]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      simp only [mem_range] at hj
      have h1 : 2 * d + 1 - 1 - j = 2 * d - j := by omega
      have h2 : 2 * d - (2 * d - j) = j := by omega
      rw [h1, h2]
    rw [href, Polynomial.eval_eq_sum_range' (n := 2 * d + 1) (by omega), Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    simp only [mem_range] at hk
    have hcoeff : Qc.coeff k = ((Q.coeff k : ℝ) : ℂ) := by
      simp [Qc, Polynomial.coeff_map]
    rw [hcoeff]
    have hpow : z ^ (2 * d - k) = z ^ (2 * d) * (z⁻¹) ^ k := by
      have hzk : z ^ k ≠ 0 := pow_ne_zero k hz
      rw [inv_pow]
      apply mul_right_cancel₀ hzk
      rw [← pow_add, Nat.sub_add_cancel (by omega), mul_assoc, inv_mul_cancel₀ hzk, mul_one]
    rw [hpow]; ring
  have hQrev_eq : Qrev = Qc := by
    apply sub_eq_zero.mp
    apply qsp_poly_eq_zero
    intro z hz
    have hz0 : z ≠ 0 := by intro h; simp [h] at hz
    have hinv : z⁻¹ = conj z := by
      apply inv_eq_of_mul_eq_one_right
      rw [Complex.mul_conj, ← Complex.sq_norm, hz]; norm_num
    set θ : ℝ := Complex.arg z
    have hzexp : Complex.exp ((θ : ℂ) * I) = z := by
      have h := Complex.norm_mul_exp_arg_mul_I z
      rw [hz] at h
      simpa [θ] using h
    rw [Polynomial.eval_sub, hQrev_eval z hz0, hinv, qsp_eval_map_conj, ← hzexp, heval θ]
    have hconj : conj (Complex.exp (((d : ℕ) : ℂ) * (θ : ℂ) * I) * (P θ : ℂ)) =
        Complex.exp (-(((d : ℕ) : ℂ) * (θ : ℂ) * I)) * (P θ : ℂ) := by
      rw [map_mul, ← Complex.exp_conj, Complex.conj_ofReal]
      congr 2
      simp [map_mul, Complex.conj_ofReal]
    rw [hconj, ← Complex.exp_nat_mul, ← mul_assoc, ← Complex.exp_add]
    have hexp : ((2 * d : ℕ) : ℂ) * ((θ : ℂ) * I) + -(((d : ℕ) : ℂ) * (θ : ℂ) * I) =
        ((d : ℕ) : ℂ) * (θ : ℂ) * I := by
      push_cast; ring
    rw [hexp, sub_self]
  constructor
  · intro z hz
    rw [← hQrev_eval z hz, hQrev_eq]
  · have hc := congrArg (fun F : Polynomial ℂ => F.coeff (2 * d)) hQrev_eq
    have hlhs : Qrev.coeff (2 * d) = ((Q.coeff 0 : ℝ) : ℂ) := by
      simp only [Qrev, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single (2 * d)]
      · simp
      · intro j _ hj; rw [if_neg (Ne.symm hj)]
      · simp
    have hrhs : Qc.coeff (2 * d) = ((Q.coeff (2 * d) : ℝ) : ℂ) := by
      simp [Qc, Polynomial.coeff_map]
    rw [hlhs, hrhs] at hc
    exact_mod_cast hc.symm

private def qsp_quad (r : ℂ) : Polynomial ℝ :=
  Polynomial.X ^ 2 - Polynomial.C (2 * r.re) * Polynomial.X + Polynomial.C (Complex.normSq r)

private theorem qsp_quad_monic (r : ℂ) : (qsp_quad r).Monic := by
  unfold qsp_quad
  rw [sub_eq_add_neg, add_assoc]
  apply (Polynomial.monic_X_pow 2).add_of_left
  rw [Polynomial.degree_X_pow]
  refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
  · rw [Polynomial.degree_neg]
    refine lt_of_le_of_lt (Polynomial.degree_mul_le _ _) ?_
    calc Polynomial.degree (Polynomial.C (2 * r.re)) + Polynomial.degree Polynomial.X
        ≤ 0 + 1 := add_le_add Polynomial.degree_C_le (by simp)
      _ < (2 : WithBot ℕ) := by decide
  · exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)

private theorem qsp_quad_natDegree (r : ℂ) : (qsp_quad r).natDegree = 2 := by
  unfold qsp_quad
  rw [sub_eq_add_neg, add_assoc]
  have hlt : (-(Polynomial.C (2 * r.re) * Polynomial.X) + Polynomial.C (Complex.normSq r)).natDegree <
      (Polynomial.X ^ 2 : Polynomial ℝ).natDegree := by
    rw [Polynomial.natDegree_X_pow]
    refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt ?_ ?_)
    · rw [Polynomial.natDegree_neg]
      calc (Polynomial.C (2 * r.re) * Polynomial.X).natDegree
          ≤ (Polynomial.C (2 * r.re)).natDegree + Polynomial.X.natDegree :=
            Polynomial.natDegree_mul_le
        _ = 0 + 1 := by rw [Polynomial.natDegree_C, Polynomial.natDegree_X]
        _ < 2 := by omega
    · rw [Polynomial.natDegree_C]; omega
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]

private theorem qsp_quad_eval (r z : ℂ) :
    ((qsp_quad r).map (algebraMap ℝ ℂ)).eval z = (z - r) * (z - conj r) := by
  simp only [qsp_quad, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, Polynomial.eval_add,
    Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C]
  have h1 : r + conj r = ((2 * r.re : ℝ) : ℂ) := by
    rw [Complex.add_conj]
  have h2 : r * conj r = ((Complex.normSq r : ℝ) : ℂ) := Complex.mul_conj r
  change z ^ 2 - ((2 * r.re : ℝ) : ℂ) * z + ((Complex.normSq r : ℝ) : ℂ) = (z - r) * (z - conj r)
  rw [← h1, ← h2]; ring

private theorem qsp_quad_dvd (Q : Polynomial ℝ) (r : ℂ) (hrim : r.im ≠ 0)
    (hroot : (Q.map (algebraMap ℝ ℂ)).eval r = 0) :
    ∃ Q₀ : Polynomial ℝ, Q = qsp_quad r * Q₀ := by
  have hmon : (qsp_quad r).Monic := qsp_quad_monic r
  have hdeg : (qsp_quad r).natDegree = 2 := qsp_quad_natDegree r
  set rem := Q %ₘ qsp_quad r
  set Q₀ := Q /ₘ qsp_quad r
  have hdiv : rem + qsp_quad r * Q₀ = Q := Polynomial.modByMonic_add_div Q (qsp_quad r)
  have hlt : rem.degree < (qsp_quad r).degree := Polynomial.degree_modByMonic_lt Q hmon
  have hdegS : (qsp_quad r).degree = 2 := by
    rw [Polynomial.degree_eq_natDegree hmon.ne_zero, hdeg]; rfl
  rw [hdegS] at hlt
  have hrem_eq : rem = Polynomial.C (rem.coeff 0) + Polynomial.C (rem.coeff 1) * Polynomial.X := by
    ext k
    match k with
    | 0 => simp
    | 1 => simp
    | k + 2 =>
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
      have h0 : rem.coeff (k + 2) = 0 := Polynomial.coeff_eq_zero_of_degree_lt
        (lt_of_lt_of_le hlt (by exact_mod_cast (by omega : 2 ≤ k + 2)))
      simp [h0]
  have hrem_eval : (rem.map (algebraMap ℝ ℂ)).eval r = 0 := by
    have he := congrArg (fun F : Polynomial ℝ => (F.map (algebraMap ℝ ℂ)).eval r) hdiv
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.eval_add, Polynomial.eval_mul,
      qsp_quad_eval, sub_self, zero_mul, add_zero, hroot] at he
    exact he
  rw [hrem_eq] at hrem_eval
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at hrem_eval
  have him := congrArg Complex.im hrem_eval
  simp at him
  have hc1 : rem.coeff 1 = 0 := him.resolve_right hrim
  have hre := congrArg Complex.re hrem_eval
  simp [hc1] at hre
  have hrem0 : rem = 0 := by rw [hrem_eq, hc1, hre]; simp
  rw [hrem0, zero_add] at hdiv
  exact ⟨Q₀, hdiv.symm⟩

private theorem qsp_fejer_riesz_poly :
    ∀ (d : ℕ) (Q : Polynomial ℝ) (P : ℝ → ℝ),
      Q.natDegree ≤ 2 * d →
      (∀ θ : ℝ, 0 < P θ) →
      (∀ θ : ℝ, (Q.map (algebraMap ℝ ℂ)).eval (Complex.exp ((θ : ℂ) * I)) =
        Complex.exp (((d : ℕ) : ℂ) * (θ : ℂ) * I) * (P θ : ℂ)) →
      ∃ R : Polynomial ℝ, R.natDegree ≤ d ∧
        ∀ θ : ℝ, ‖(R.map (algebraMap ℝ ℂ)).eval (Complex.exp ((θ : ℂ) * I))‖ ^ 2 = P θ := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro Q P hdeg hpos heval
    let Qc : Polynomial ℂ := Q.map (algebraMap ℝ ℂ)
    have hQne : Q ≠ 0 := by
      intro hQ0
      have h0 := heval 0
      simp [hQ0] at h0
      have hp0 : P 0 = 0 := by exact_mod_cast h0.symm
      linarith [hpos 0]
    have hQcne : Qc ≠ 0 := by
      intro h0
      exact hQne (Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective
        (by simpa [Qc] using h0))
    have hQcdeg : Qc.natDegree = Q.natDegree := by
      dsimp only [Qc]
      rw [Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective]
    obtain ⟨hpal, hcoeff2d⟩ := qsp_palindromic d Q P hdeg heval
    by_cases hd0 : d = 0
    · subst hd0
      have hdeg0 : Q.natDegree = 0 := Nat.eq_zero_of_le_zero hdeg
      have hQconst : Q = Polynomial.C (Q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
      have hPconst : ∀ θ : ℝ, P θ = Q.coeff 0 := fun θ => by
        have h := heval θ
        rw [hQconst] at h
        simp at h
        exact_mod_cast h.symm
      have hcpos : 0 < Q.coeff 0 := by rw [← hPconst 0]; exact hpos 0
      refine ⟨Polynomial.C (Real.sqrt (Q.coeff 0)), by simp, fun θ => ?_⟩
      simp [hPconst θ, Real.sq_sqrt hcpos.le]
    · by_cases hq0 : Q.coeff 0 = 0
      · have hX : Polynomial.X ∣ Q := by
          rw [Polynomial.X_dvd_iff]
          exact hq0
        obtain ⟨Q₁, hQ₁⟩ := hX
        have hQ₁ne : Q₁ ≠ 0 := fun h => hQne (by rw [hQ₁, h, mul_zero])
        have hQdeg_lt : Q.natDegree < 2 * d := by
          apply lt_of_le_of_ne hdeg
          intro heq
          have hlc : Q.coeff (2 * d) ≠ 0 := by
            rw [← heq]; exact Polynomial.leadingCoeff_ne_zero.mpr hQne
          exact hlc (by rw [hcoeff2d, hq0])
        have hQ₁deg : Q₁.natDegree ≤ 2 * (d - 1) := by
          have hnd : Q.natDegree = 1 + Q₁.natDegree := by
            rw [hQ₁, Polynomial.natDegree_mul Polynomial.X_ne_zero hQ₁ne, Polynomial.natDegree_X]
          omega
        have heval₁ : ∀ θ : ℝ, (Q₁.map (algebraMap ℝ ℂ)).eval (Complex.exp ((θ : ℂ) * I)) =
            Complex.exp ((((d - 1 : ℕ) : ℂ)) * (θ : ℂ) * I) * (P θ : ℂ) := by
          intro θ
          have h := heval θ
          rw [hQ₁, Polynomial.map_mul, Polynomial.eval_mul, Polynomial.map_X, Polynomial.eval_X] at h
          apply mul_left_cancel₀ (Complex.exp_ne_zero ((θ : ℂ) * I))
          rw [h, ← mul_assoc, ← Complex.exp_add]
          congr 2
          have hd1 : (1 : ℂ) + ((d - 1 : ℕ) : ℂ) = ((d : ℕ) : ℂ) := by
            exact_mod_cast (show 1 + (d - 1) = d by omega)
          linear_combination -((θ : ℂ) * I) * hd1
        obtain ⟨R, hRdeg, hRval⟩ := ih (d - 1) (by omega) Q₁ P hQ₁deg hpos heval₁
        exact ⟨R, le_trans hRdeg (by omega), hRval⟩
      · have hQdeg : Q.natDegree = 2 * d := by
          apply le_antisymm hdeg
          exact Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff2d]; exact hq0)
        have hQcdeg_pos : Qc.degree ≠ 0 := by
          rw [Polynomial.degree_eq_natDegree hQcne, hQcdeg, hQdeg]
          intro h
          have : 2 * d = 0 := by exact_mod_cast h
          omega
        obtain ⟨r, hr⟩ := IsAlgClosed.exists_root Qc hQcdeg_pos
        have hr_eval : Qc.eval r = 0 := hr
        have hr0 : r ≠ 0 := by
          intro hr0'
          rw [hr0'] at hr_eval
          dsimp only [Qc] at hr_eval
          rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map] at hr_eval
          exact hq0 (by simpa using hr_eval)
        have hrnorm : ‖r‖ ≠ 1 := by
          intro h1
          set θ := Complex.arg r
          have hexp : Complex.exp ((θ : ℂ) * I) = r := by
            have h := Complex.norm_mul_exp_arg_mul_I r
            rw [h1] at h
            simpa [θ] using h
          have h := heval θ
          rw [hexp, hr_eval] at h
          have hne : Complex.exp (((d : ℕ) : ℂ) * (θ : ℂ) * I) * (P θ : ℂ) ≠ 0 :=
            mul_ne_zero (Complex.exp_ne_zero _) (by exact_mod_cast (hpos θ).ne')
          exact hne h.symm
        have hrinv_eval : Qc.eval r⁻¹ = 0 := by
          have h := hpal r hr0
          rw [hr_eval] at h
          exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero (2 * d) hr0)
        have hr_ne_inv : r ≠ r⁻¹ := by
          intro h
          have hsq : r ^ 2 = 1 := by
            calc r ^ 2 = r * r := sq r
              _ = r * r⁻¹ := by nth_rw 2 [h]
              _ = 1 := mul_inv_cancel₀ hr0
          have hn2 : ‖r‖ ^ 2 = 1 := by
            rw [← norm_pow, hsq, norm_one]
          have : ‖r‖ = 1 := by nlinarith [norm_nonneg r]
          exact hrnorm this
        by_cases hrim : r.im = 0
        · set x : ℝ := r.re
          have hrx : r = (x : ℂ) := Complex.ext rfl (by simp [hrim])
          have hx0 : x ≠ 0 := by intro hx; exact hr0 (by simp [hrx, hx])
          have hx_ne_inv : x ≠ x⁻¹ := by
            intro hx; apply hr_ne_inv; rw [hrx]; nth_rw 1 [hx]; push_cast; rfl
          have hmap_eval : ∀ t : ℝ, (Q.map (algebraMap ℝ ℂ)).eval (t : ℂ) = ((Q.eval t : ℝ) : ℂ) := by
            intro t
            rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, hQcdeg, Complex.ofReal_sum]
            refine Finset.sum_congr rfl (fun k _ => by simp [Polynomial.coeff_map])
          have hQx : Q.eval x = 0 := by
            have h : ((Q.eval x : ℝ) : ℂ) = 0 := by
              rw [← hmap_eval x, ← hrx]; exact hr_eval
            exact_mod_cast h
          have hQxinv : Q.eval x⁻¹ = 0 := by
            have h : ((Q.eval x⁻¹ : ℝ) : ℂ) = 0 := by
              rw [← hmap_eval x⁻¹]
              have : ((x⁻¹ : ℝ) : ℂ) = r⁻¹ := by rw [hrx]; push_cast; rfl
              rw [this]; exact hrinv_eval
            exact_mod_cast h
          obtain ⟨Q₀, hQ₀⟩ := Polynomial.dvd_iff_isRoot.mpr hQx
          have hQ₀xinv : Q₀.eval x⁻¹ = 0 := by
            have h := congrArg (fun F : Polynomial ℝ => F.eval x⁻¹) hQ₀
            simp only [hQxinv, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
              Polynomial.eval_C] at h
            exact (mul_eq_zero.mp h.symm).resolve_left (sub_ne_zero.mpr hx_ne_inv.symm)
          obtain ⟨Q₂, hQ₂⟩ := Polynomial.dvd_iff_isRoot.mpr hQ₀xinv
          let S : Polynomial ℝ := Polynomial.X - Polynomial.C x
          let F : Polynomial ℝ := (Polynomial.X - Polynomial.C x) * (1 - Polynomial.C x * Polynomial.X)
          let Q₁ : Polynomial ℝ := Polynomial.C (-x⁻¹) * Q₂
          have hQ_eq : Q = F * Q₁ := by
            have hlin : Polynomial.X - Polynomial.C x⁻¹ =
                (1 - Polynomial.C x * Polynomial.X) * Polynomial.C (-x⁻¹) := by
              symm
              calc (1 - Polynomial.C x * Polynomial.X) * Polynomial.C (-x⁻¹)
                  = Polynomial.C (-x⁻¹) - (Polynomial.C x * Polynomial.C (-x⁻¹)) * Polynomial.X := by
                    ring
                _ = Polynomial.C (-x⁻¹) - Polynomial.C (x * (-x⁻¹)) * Polynomial.X := by
                    rw [← map_mul]
                _ = -Polynomial.C x⁻¹ - Polynomial.C (-1) * Polynomial.X := by
                    rw [map_neg, mul_neg, mul_inv_cancel₀ hx0]
                _ = Polynomial.X - Polynomial.C x⁻¹ := by
                    rw [map_neg, map_one]; ring
            calc Q = (Polynomial.X - Polynomial.C x) * ((Polynomial.X - Polynomial.C x⁻¹) * Q₂) := by
                  rw [hQ₀, hQ₂]
              _ = F * Q₁ := by simp only [F, Q₁, hlin]; ring
          have hF_eval : ∀ θ : ℝ,
              (F.map (algebraMap ℝ ℂ)).eval (Complex.exp ((θ : ℂ) * I)) =
                Complex.exp ((θ : ℂ) * I) *
                ((‖(S.map (algebraMap ℝ ℂ)).eval (Complex.exp ((θ : ℂ) * I))‖ ^ 2 : ℝ) : ℂ) := by
            intro θ
            set w : ℂ := Complex.exp ((θ : ℂ) * I)
            have hw_conj : conj w = w⁻¹ := by
              rw [← Complex.exp_conj, ← Complex.exp_neg]; congr 1; simp
            have hSval : (S.map (algebraMap ℝ ℂ)).eval w = w - (x : ℂ) := by simp [S]
            have hnorm_sq : ((‖(S.map (algebraMap ℝ ℂ)).eval w‖ ^ 2 : ℝ) : ℂ) =
                (w - (x : ℂ)) * (w⁻¹ - (x : ℂ)) := by
              rw [hSval, Complex.sq_norm, ← Complex.mul_conj, map_sub, hw_conj,
                Complex.conj_ofReal]
            have hw0 : w ≠ 0 := Complex.exp_ne_zero _
            rw [hnorm_sq]
            simp only [F, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_one,
              Polynomial.map_X, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_sub,
              Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_C]
            change (w - (x : ℂ)) * (1 - (x : ℂ) * w) = w * ((w - (x : ℂ)) * (w⁻¹ - (x : ℂ)))
            field_simp [hw0]
          have hS_ne : ∀ θ : ℝ, (S.map (algebraMap ℝ ℂ)).eval (Complex.exp ((θ : ℂ) * I)) ≠ 0 := by
            intro θ h0
            simp only [S, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
              Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h0
            have heq : Complex.exp ((θ : ℂ) * I) = r := by rw [hrx]; exact sub_eq_zero.mp h0
            apply hrnorm
            rw [← heq, Complex.norm_exp_ofReal_mul_I]
          have hF_deg : F.natDegree = 2 := by
            have h1 : (Polynomial.X - Polynomial.C x).natDegree = 1 := Polynomial.natDegree_X_sub_C x
            have h2 : (1 - Polynomial.C x * Polynomial.X).natDegree = 1 := by
              rw [sub_eq_add_neg, add_comm]
              have hlt : (1 : Polynomial ℝ).natDegree < (-(Polynomial.C x * Polynomial.X)).natDegree := by
                rw [Polynomial.natDegree_neg, Polynomial.natDegree_C_mul_X x hx0]; simp
              rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_neg,
                Polynomial.natDegree_C_mul_X x hx0]
            have h1ne : Polynomial.X - Polynomial.C x ≠ 0 := Polynomial.X_sub_C_ne_zero x
            have h2ne : 1 - Polynomial.C x * Polynomial.X ≠ 0 := by
              intro h; rw [h] at h2; simp at h2
            rw [show F = (Polynomial.X - Polynomial.C x) * (1 - Polynomial.C x * Polynomial.X) from rfl,
              Polynomial.natDegree_mul h1ne h2ne, h1, h2]
          have hFne : F ≠ 0 := by intro h; rw [h] at hF_deg; simp at hF_deg
          have hQ₁ne : Q₁ ≠ 0 := fun h => hQne (by rw [hQ_eq, h, mul_zero])
          have hQ₁deg : Q₁.natDegree ≤ 2 * (d - 1) := by
            have := Polynomial.natDegree_mul hFne hQ₁ne
            rw [← hQ_eq, hQdeg, hF_deg] at this
            omega
          let P₁ : ℝ → ℝ := fun θ =>
            P θ / ‖(S.map (algebraMap ℝ ℂ)).eval (Complex.exp ((θ : ℂ) * I))‖ ^ 2
          have hP₁pos : ∀ θ : ℝ, 0 < P₁ θ := fun θ =>
            div_pos (hpos θ) (sq_pos_of_pos (norm_pos_iff.mpr (hS_ne θ)))
          have heval₁ : ∀ θ : ℝ, (Q₁.map (algebraMap ℝ ℂ)).eval (Complex.exp ((θ : ℂ) * I)) =
              Complex.exp ((((d - 1 : ℕ) : ℂ)) * (θ : ℂ) * I) * (P₁ θ : ℂ) := by
            intro θ
            have h := heval θ
            rw [hQ_eq, Polynomial.map_mul, Polynomial.eval_mul, hF_eval θ] at h
            have hSn0 : ((‖(S.map (algebraMap ℝ ℂ)).eval (Complex.exp ((θ : ℂ) * I))‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
              exact_mod_cast (sq_pos_of_pos (norm_pos_iff.mpr (hS_ne θ))).ne'
            have hw0 : Complex.exp ((θ : ℂ) * I) ≠ 0 := Complex.exp_ne_zero _
            apply mul_left_cancel₀ (mul_ne_zero hw0 hSn0)
            rw [h]
            have hP1 : ((‖(S.map (algebraMap ℝ ℂ)).eval (Complex.exp ((θ : ℂ) * I))‖ ^ 2 : ℝ) : ℂ) *
                (P₁ θ : ℂ) = (P θ : ℂ) := by
              dsimp only [P₁]
              rw [← Complex.ofReal_mul]
              exact_mod_cast mul_div_cancel₀ (P θ) (sq_pos_of_pos (norm_pos_iff.mpr (hS_ne θ))).ne'
            calc Complex.exp (((d : ℕ) : ℂ) * (θ : ℂ) * I) * (P θ : ℂ)
                = Complex.exp ((θ : ℂ) * I) * Complex.exp ((((d - 1 : ℕ) : ℂ)) * (θ : ℂ) * I) *
                    (((‖(S.map (algebraMap ℝ ℂ)).eval (Complex.exp ((θ : ℂ) * I))‖ ^ 2 : ℝ) : ℂ) *
                    (P₁ θ : ℂ)) := by
                  rw [hP1, ← Complex.exp_add]
                  congr 2
                  have hd1 : (1 : ℂ) + ((d - 1 : ℕ) : ℂ) = ((d : ℕ) : ℂ) := by
                    exact_mod_cast (show 1 + (d - 1) = d by omega)
                  linear_combination -((θ : ℂ) * I) * hd1
              _ = Complex.exp ((θ : ℂ) * I) *
                    ((‖(S.map (algebraMap ℝ ℂ)).eval (Complex.exp ((θ : ℂ) * I))‖ ^ 2 : ℝ) : ℂ) *
                    (Complex.exp ((((d - 1 : ℕ) : ℂ)) * (θ : ℂ) * I) * (P₁ θ : ℂ)) := by ring
          obtain ⟨R₁, hR₁deg, hR₁val⟩ := ih (d - 1) (by omega) Q₁ P₁ hQ₁deg hP₁pos heval₁
          refine ⟨S * R₁, ?_, fun θ => ?_⟩
          · calc (S * R₁).natDegree ≤ S.natDegree + R₁.natDegree := Polynomial.natDegree_mul_le
              _ = 1 + R₁.natDegree := by rw [Polynomial.natDegree_X_sub_C]
              _ ≤ d := by omega
          · rw [Polynomial.map_mul, Polynomial.eval_mul, norm_mul, mul_pow, hR₁val θ]
            dsimp only [P₁]
            exact mul_div_cancel₀ (P θ) (sq_pos_of_pos (norm_pos_iff.mpr (hS_ne θ))).ne'
        · obtain ⟨Q₀, hQ₀⟩ := qsp_quad_dvd Q r hrim hr_eval
          have hS_at_rinv : ((qsp_quad r).map (algebraMap ℝ ℂ)).eval r⁻¹ ≠ 0 := by
            rw [qsp_quad_eval]
            refine mul_ne_zero (sub_ne_zero.mpr hr_ne_inv.symm) (sub_ne_zero.mpr ?_)
            intro h
            have hn : ‖r⁻¹‖ = ‖conj r‖ := congrArg norm h
            rw [norm_inv, Complex.norm_conj] at hn
            have hn0 : ‖r‖ ≠ 0 := norm_ne_zero_iff.mpr hr0
            have hsq : ‖r‖ ^ 2 = 1 := by
              calc ‖r‖ ^ 2 = ‖r‖ * ‖r‖ := sq _
                _ = ‖r‖ * ‖r‖⁻¹ := by nth_rw 2 [← hn]
                _ = 1 := mul_inv_cancel₀ hn0
            exact hrnorm (by nlinarith [norm_nonneg r])
          have hQ₀_rinv : (Q₀.map (algebraMap ℝ ℂ)).eval r⁻¹ = 0 := by
            have h := congrArg (fun F : Polynomial ℝ => (F.map (algebraMap ℝ ℂ)).eval r⁻¹) hQ₀
            simp only [Polynomial.map_mul, Polynomial.eval_mul] at h
            rw [hrinv_eval] at h
            exact (mul_eq_zero.mp h.symm).resolve_left hS_at_rinv
          have hrinv_im : (r⁻¹).im ≠ 0 := by
            rw [Complex.inv_im]
            exact div_ne_zero (neg_ne_zero.mpr hrim) (Complex.normSq_pos.mpr hr0).ne'
          obtain ⟨Q₂, hQ₂⟩ := qsp_quad_dvd Q₀ r⁻¹ hrinv_im hQ₀_rinv
          let S : Polynomial ℝ := qsp_quad r
          let Srev : Polynomial ℝ :=
            Polynomial.C (Complex.normSq r) * Polynomial.X ^ 2 -
            Polynomial.C (2 * r.re) * Polynomial.X + 1
          let F : Polynomial ℝ := S * Srev
          let Q₁ : Polynomial ℝ := Polynomial.C (Complex.normSq r)⁻¹ * Q₂
          have hns_pos : 0 < Complex.normSq r := Complex.normSq_pos.mpr hr0
          have hSrev_eq : Srev = Polynomial.C (Complex.normSq r) * qsp_quad r⁻¹ := by
            have hre_inv : Complex.normSq r * (2 * (r⁻¹).re) = 2 * r.re := by
              rw [Complex.inv_re]; field_simp [hns_pos.ne']
            have hns_inv : Complex.normSq r * Complex.normSq r⁻¹ = 1 := by
              rw [map_inv₀]; exact mul_inv_cancel₀ hns_pos.ne'
            dsimp only [Srev, qsp_quad]
            simp only [mul_add, mul_sub, ← mul_assoc, ← map_mul, hre_inv, hns_inv, map_one]
          have hQ_eq : Q = F * Q₁ := by
            calc Q = S * (qsp_quad r⁻¹ * Q₂) := by rw [hQ₀, hQ₂]
              _ = S * (Polynomial.C (Complex.normSq r) * qsp_quad r⁻¹) *
                  (Polynomial.C (Complex.normSq r)⁻¹ * Q₂) := by
                have hc : Polynomial.C (Complex.normSq r) * Polynomial.C (Complex.normSq r)⁻¹ = 1 := by
                  rw [← map_mul, mul_inv_cancel₀ hns_pos.ne', map_one]
                calc S * (qsp_quad r⁻¹ * Q₂)
                    = S * ((Polynomial.C (Complex.normSq r) * Polynomial.C (Complex.normSq r)⁻¹) *
                        qsp_quad r⁻¹ * Q₂) := by rw [hc, one_mul]
                  _ = _ := by ring
              _ = F * Q₁ := by rw [← hSrev_eq]
          have hSrev_deg : Srev.natDegree = 2 := by
            rw [hSrev_eq, Polynomial.natDegree_C_mul hns_pos.ne', qsp_quad_natDegree]
          have hS_deg : S.natDegree = 2 := qsp_quad_natDegree r
          have hSne : S ≠ 0 := (qsp_quad_monic r).ne_zero
          have hSrevne : Srev ≠ 0 := by intro h; rw [h] at hSrev_deg; simp at hSrev_deg
          have hF_deg : F.natDegree = 4 := by
            rw [show F = S * Srev from rfl, Polynomial.natDegree_mul hSne hSrevne, hS_deg, hSrev_deg]
          have hFne : F ≠ 0 := mul_ne_zero hSne hSrevne
          have hQ₁ne : Q₁ ≠ 0 := fun h => hQne (by rw [hQ_eq, h, mul_zero])
          have hQdeg_eq : 2 * d = 4 + Q₁.natDegree := by
            have := Polynomial.natDegree_mul hFne hQ₁ne
            rw [← hQ_eq, hQdeg, hF_deg] at this
            exact this
          have hd2 : 2 ≤ d := by omega
          have hQ₁deg : Q₁.natDegree ≤ 2 * (d - 2) := by omega
          have hS_ne : ∀ θ : ℝ, (S.map (algebraMap ℝ ℂ)).eval (Complex.exp ((θ : ℂ) * I)) ≠ 0 := by
            intro θ
            rw [show S = qsp_quad r from rfl, qsp_quad_eval]
            refine mul_ne_zero (sub_ne_zero.mpr ?_) (sub_ne_zero.mpr ?_)
            · intro h; apply hrnorm; rw [← h, Complex.norm_exp_ofReal_mul_I]
            · intro h; apply hrnorm; rw [← Complex.norm_conj, ← h, Complex.norm_exp_ofReal_mul_I]
          have hF_eval : ∀ θ : ℝ,
              (F.map (algebraMap ℝ ℂ)).eval (Complex.exp ((θ : ℂ) * I)) =
                Complex.exp ((2 : ℂ) * (θ : ℂ) * I) *
                ((‖(S.map (algebraMap ℝ ℂ)).eval (Complex.exp ((θ : ℂ) * I))‖ ^ 2 : ℝ) : ℂ) := by
            intro θ
            set w : ℂ := Complex.exp ((θ : ℂ) * I)
            have hw0 : w ≠ 0 := Complex.exp_ne_zero _
            have hw2 : w ^ 2 = Complex.exp ((2 : ℂ) * (θ : ℂ) * I) := by
              rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
            have hw_conj : conj w = w⁻¹ := by
              rw [← Complex.exp_conj, ← Complex.exp_neg]; congr 1; simp
            have hSrev_val : (Srev.map (algebraMap ℝ ℂ)).eval w =
                w ^ 2 * conj ((S.map (algebraMap ℝ ℂ)).eval w) := by
              rw [← qsp_eval_map_conj, hw_conj]
              simp only [Srev, S, qsp_quad, Polynomial.map_add, Polynomial.map_sub,
                Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_X,
                Polynomial.map_C, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
                Polynomial.eval_pow, Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_C]
              change ((Complex.normSq r : ℝ) : ℂ) * w ^ 2 - ((2 * r.re : ℝ) : ℂ) * w + 1 =
                w ^ 2 * ((w⁻¹) ^ 2 - ((2 * r.re : ℝ) : ℂ) * w⁻¹ + ((Complex.normSq r : ℝ) : ℂ))
              field_simp [hw0]
              ring
            rw [show F = S * Srev from rfl, Polynomial.map_mul, Polynomial.eval_mul, hSrev_val,
              ← hw2, Complex.sq_norm, ← Complex.mul_conj]
            ring
          let P₁ : ℝ → ℝ := fun θ =>
            P θ / ‖(S.map (algebraMap ℝ ℂ)).eval (Complex.exp ((θ : ℂ) * I))‖ ^ 2
          have hP₁pos : ∀ θ : ℝ, 0 < P₁ θ := fun θ =>
            div_pos (hpos θ) (sq_pos_of_pos (norm_pos_iff.mpr (hS_ne θ)))
          have heval₁ : ∀ θ : ℝ, (Q₁.map (algebraMap ℝ ℂ)).eval (Complex.exp ((θ : ℂ) * I)) =
              Complex.exp ((((d - 2 : ℕ) : ℂ)) * (θ : ℂ) * I) * (P₁ θ : ℂ) := by
            intro θ
            have h := heval θ
            rw [hQ_eq, Polynomial.map_mul, Polynomial.eval_mul, hF_eval θ] at h
            have hSn0 : ((‖(S.map (algebraMap ℝ ℂ)).eval (Complex.exp ((θ : ℂ) * I))‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
              exact_mod_cast (sq_pos_of_pos (norm_pos_iff.mpr (hS_ne θ))).ne'
            have hw2 : Complex.exp ((2 : ℂ) * (θ : ℂ) * I) ≠ 0 := Complex.exp_ne_zero _
            apply mul_left_cancel₀ (mul_ne_zero hw2 hSn0)
            rw [h]
            have hP1 : ((‖(S.map (algebraMap ℝ ℂ)).eval (Complex.exp ((θ : ℂ) * I))‖ ^ 2 : ℝ) : ℂ) *
                (P₁ θ : ℂ) = (P θ : ℂ) := by
              dsimp only [P₁]
              rw [← Complex.ofReal_mul]
              exact_mod_cast mul_div_cancel₀ (P θ) (sq_pos_of_pos (norm_pos_iff.mpr (hS_ne θ))).ne'
            calc Complex.exp (((d : ℕ) : ℂ) * (θ : ℂ) * I) * (P θ : ℂ)
                = Complex.exp ((2 : ℂ) * (θ : ℂ) * I) *
                    Complex.exp ((((d - 2 : ℕ) : ℂ)) * (θ : ℂ) * I) *
                    (((‖(S.map (algebraMap ℝ ℂ)).eval (Complex.exp ((θ : ℂ) * I))‖ ^ 2 : ℝ) : ℂ) *
                    (P₁ θ : ℂ)) := by
                  rw [hP1, ← Complex.exp_add]
                  congr 2
                  have hd2' : (2 : ℂ) + ((d - 2 : ℕ) : ℂ) = ((d : ℕ) : ℂ) := by
                    exact_mod_cast (show 2 + (d - 2) = d by omega)
                  linear_combination -((θ : ℂ) * I) * hd2'
              _ = Complex.exp ((2 : ℂ) * (θ : ℂ) * I) *
                    ((‖(S.map (algebraMap ℝ ℂ)).eval (Complex.exp ((θ : ℂ) * I))‖ ^ 2 : ℝ) : ℂ) *
                    (Complex.exp ((((d - 2 : ℕ) : ℂ)) * (θ : ℂ) * I) * (P₁ θ : ℂ)) := by ring
          obtain ⟨R₁, hR₁deg, hR₁val⟩ := ih (d - 2) (by omega) Q₁ P₁ hQ₁deg hP₁pos heval₁
          refine ⟨S * R₁, ?_, fun θ => ?_⟩
          · calc (S * R₁).natDegree ≤ S.natDegree + R₁.natDegree := Polynomial.natDegree_mul_le
              _ = 2 + R₁.natDegree := by rw [hS_deg]
              _ ≤ d := by omega
          · rw [Polynomial.map_mul, Polynomial.eval_mul, norm_mul, mul_pow, hR₁val θ]
            dsimp only [P₁]
            exact mul_div_cancel₀ (P θ) (sq_pos_of_pos (norm_pos_iff.mpr (hS_ne θ))).ne'

private theorem qsp_cos_series_mono {M₁ M₂ : ℕ} (h : M₁ ≤ M₂) {f : ℝ → ℝ}
    (hf : IsCosSeries M₁ f) : IsCosSeries M₂ f := by
  obtain ⟨a, ha⟩ := hf
  refine ⟨fun k => if k ≤ M₁ then a k else 0, fun θ => ?_⟩
  rw [ha θ]
  have hsub : range (M₁ + 1) ⊆ range (M₂ + 1) := Finset.range_mono (by omega)
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl (fun k hk => ?_)
    simp only [mem_range] at hk
    dsimp only
    rw [if_pos (by omega)]
  · intro k _ hk
    simp only [mem_range] at hk
    dsimp only
    rw [if_neg (by omega), zero_mul]

private theorem qsp_cos_series_const (M : ℕ) (c : ℝ) : IsCosSeries M (fun _ => c) := by
  apply qsp_cos_series_mono (Nat.zero_le M)
  refine ⟨fun _ => c, fun θ => ?_⟩
  simp

private theorem qsp_cos_series_add {M : ℕ} {f g : ℝ → ℝ}
    (hf : IsCosSeries M f) (hg : IsCosSeries M g) : IsCosSeries M (fun θ => f θ + g θ) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  refine ⟨fun k => a k + b k, fun θ => ?_⟩
  simp only [ha θ, hb θ, add_mul, Finset.sum_add_distrib]

private theorem qsp_cos_series_sub {M : ℕ} {f g : ℝ → ℝ}
    (hf : IsCosSeries M f) (hg : IsCosSeries M g) : IsCosSeries M (fun θ => f θ - g θ) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  refine ⟨fun k => a k - b k, fun θ => ?_⟩
  simp only [ha θ, hb θ, sub_mul, Finset.sum_sub_distrib]

private theorem qsp_cos_series_smul {M : ℕ} (c : ℝ) {f : ℝ → ℝ}
    (hf : IsCosSeries M f) : IsCosSeries M (fun θ => c * f θ) := by
  obtain ⟨a, ha⟩ := hf
  refine ⟨fun k => c * a k, fun θ => ?_⟩
  simp only [ha θ, Finset.mul_sum, mul_assoc]

private theorem qsp_sin_series_smul {M : ℕ} (c : ℝ) {f : ℝ → ℝ}
    (hf : IsSinSeries M f) : IsSinSeries M (fun θ => c * f θ) := by
  obtain ⟨a, ha⟩ := hf
  refine ⟨fun k => c * a k, fun θ => ?_⟩
  simp only [ha θ, Finset.mul_sum, mul_assoc]

private theorem qsp_cos_series_single (M k : ℕ) (hk : k ≤ M) (c : ℝ) :
    IsCosSeries M (fun θ => c * Real.cos ((k : ℝ) * θ)) := by
  classical
  refine ⟨fun j => if j = k then c else 0, fun θ => ?_⟩
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hj; simp [hj]
  · intro h; exfalso; exact h (Finset.mem_range.mpr (by omega))

private theorem qsp_cos_series_finset_sum {ι : Type*} (M : ℕ) (s : Finset ι)
    (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, IsCosSeries M (f i)) :
    IsCosSeries M (fun θ => ∑ i ∈ s, f i θ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using qsp_cos_series_const M 0
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have := qsp_cos_series_add h1 h2
    simpa [Finset.sum_insert ha] using this

private theorem qsp_cos_sq_series {M : ℕ} {f : ℝ → ℝ} (hf : IsCosSeries M f) :
    IsCosSeries (2 * M) (fun θ => (f θ) ^ 2) := by
  obtain ⟨a, ha⟩ := hf
  have heq : (fun θ => (f θ) ^ 2) = fun θ =>
      ∑ p ∈ range (M + 1) ×ˢ range (M + 1),
        (a p.1 * a p.2 / 2 * Real.cos (((p.1 + p.2 : ℕ) : ℝ) * θ) +
         a p.1 * a p.2 / 2 * Real.cos (((Nat.dist p.1 p.2 : ℕ) : ℝ) * θ)) := by
    ext θ
    rw [ha θ, sq, Finset.sum_mul_sum, Finset.sum_product]
    refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => ?_))
    have htrig : Real.cos ((j : ℝ) * θ) * Real.cos ((k : ℝ) * θ) =
        (Real.cos (((j + k : ℕ) : ℝ) * θ) + Real.cos (((Nat.dist j k : ℕ) : ℝ) * θ)) / 2 := by
      have h1 : Real.cos (((j + k : ℕ) : ℝ) * θ) =
          Real.cos ((j : ℝ) * θ + (k : ℝ) * θ) := by push_cast; ring_nf
      have h2 : Real.cos (((Nat.dist j k : ℕ) : ℝ) * θ) =
          Real.cos ((j : ℝ) * θ - (k : ℝ) * θ) := by
        rcases le_total j k with hjk | hkj
        · rw [Nat.dist_eq_sub_of_le hjk, ← Real.cos_neg]
          congr 1; rw [Nat.cast_sub hjk]; ring
        · rw [Nat.dist_eq_sub_of_le_right hkj]
          congr 1; rw [Nat.cast_sub hkj]; ring
      rw [h1, h2, Real.cos_add, Real.cos_sub]; ring
    calc a j * Real.cos ((j : ℝ) * θ) * (a k * Real.cos ((k : ℝ) * θ))
        = a j * a k * (Real.cos ((j : ℝ) * θ) * Real.cos ((k : ℝ) * θ)) := by ring
      _ = _ := by rw [htrig]; ring
  rw [heq]
  refine qsp_cos_series_finset_sum (2 * M) _ _ (fun p hp => ?_)
  simp only [mem_product, mem_range] at hp
  refine qsp_cos_series_add
    (qsp_cos_series_single (2 * M) (p.1 + p.2) (by omega) _)
    (qsp_cos_series_single (2 * M) (Nat.dist p.1 p.2) ?_ _)
  rcases le_total p.1 p.2 with h | h
  · rw [Nat.dist_eq_sub_of_le h]; omega
  · rw [Nat.dist_eq_sub_of_le_right h]; omega

private theorem qsp_sin_sq_series {M : ℕ} {f : ℝ → ℝ} (hf : IsSinSeries M f) :
    IsCosSeries (2 * M) (fun θ => (f θ) ^ 2) := by
  obtain ⟨a, ha⟩ := hf
  have heq : (fun θ => (f θ) ^ 2) = fun θ =>
      ∑ p ∈ Icc 1 M ×ˢ Icc 1 M,
        (a p.1 * a p.2 / 2 * Real.cos (((Nat.dist p.1 p.2 : ℕ) : ℝ) * θ) -
         a p.1 * a p.2 / 2 * Real.cos (((p.1 + p.2 : ℕ) : ℝ) * θ)) := by
    ext θ
    rw [ha θ, sq, Finset.sum_mul_sum, Finset.sum_product]
    refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => ?_))
    have htrig : Real.sin ((j : ℝ) * θ) * Real.sin ((k : ℝ) * θ) =
        (Real.cos (((Nat.dist j k : ℕ) : ℝ) * θ) - Real.cos (((j + k : ℕ) : ℝ) * θ)) / 2 := by
      have h1 : Real.cos (((j + k : ℕ) : ℝ) * θ) =
          Real.cos ((j : ℝ) * θ + (k : ℝ) * θ) := by push_cast; ring_nf
      have h2 : Real.cos (((Nat.dist j k : ℕ) : ℝ) * θ) =
          Real.cos ((j : ℝ) * θ - (k : ℝ) * θ) := by
        rcases le_total j k with hjk | hkj
        · rw [Nat.dist_eq_sub_of_le hjk, ← Real.cos_neg]
          congr 1; rw [Nat.cast_sub hjk]; ring
        · rw [Nat.dist_eq_sub_of_le_right hkj]
          congr 1; rw [Nat.cast_sub hkj]; ring
      rw [h1, h2, Real.cos_add, Real.cos_sub]; ring
    calc a j * Real.sin ((j : ℝ) * θ) * (a k * Real.sin ((k : ℝ) * θ))
        = a j * a k * (Real.sin ((j : ℝ) * θ) * Real.sin ((k : ℝ) * θ)) := by ring
      _ = _ := by rw [htrig]; ring
  rw [heq]
  refine qsp_cos_series_finset_sum (2 * M) _ _ (fun p hp => ?_)
  simp only [mem_product, mem_Icc] at hp
  refine qsp_cos_series_sub
    (qsp_cos_series_single (2 * M) (Nat.dist p.1 p.2) ?_ _)
    (qsp_cos_series_single (2 * M) (p.1 + p.2) (by omega) _)
  rcases le_total p.1 p.2 with h | h
  · rw [Nat.dist_eq_sub_of_le h]; omega
  · rw [Nat.dist_eq_sub_of_le_right h]; omega

private theorem qsp_fejer_riesz_BD (M : ℕ) (A₁ C₁ : ℝ → ℝ)
    (hA : IsCosSeries M A₁) (hC : IsSinSeries M C₁)
    (hstrict : ∀ θ : ℝ, (A₁ θ) ^ 2 + (C₁ θ) ^ 2 < 1) :
    ∃ B D : ℝ → ℝ, IsCosSeries M B ∧ IsSinSeries M D ∧
      ∀ θ : ℝ, (B θ) ^ 2 + (D θ) ^ 2 = 1 - (A₁ θ) ^ 2 - (C₁ θ) ^ 2 := by
  let P : ℝ → ℝ := fun θ => 1 - (A₁ θ) ^ 2 - (C₁ θ) ^ 2
  have hPpos : ∀ θ : ℝ, 0 < P θ := fun θ => by dsimp only [P]; linarith [hstrict θ]
  have hPcos : IsCosSeries (2 * M) P :=
    qsp_cos_series_sub (qsp_cos_series_sub (qsp_cos_series_const (2 * M) 1) (qsp_cos_sq_series hA))
      (qsp_sin_sq_series hC)
  obtain ⟨p, hp⟩ := hPcos
  set L : ℕ := 2 * M
  let Q : Polynomial ℝ :=
    Polynomial.C (p 0) * Polynomial.X ^ L +
    ∑ k ∈ Icc 1 L, Polynomial.C (p k / 2) * (Polynomial.X ^ (L + k) + Polynomial.X ^ (L - k))
  have hQdeg : Q.natDegree ≤ 2 * L := by
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · calc (Polynomial.C (p 0) * Polynomial.X ^ L).natDegree
          ≤ (Polynomial.C (p 0)).natDegree + (Polynomial.X ^ L).natDegree :=
            Polynomial.natDegree_mul_le
        _ ≤ 0 + L := by simp
        _ ≤ 2 * L := by omega
    · refine le_trans (Polynomial.natDegree_sum_le _ _) (Finset.sup_le fun k hk => ?_)
      simp only [mem_Icc] at hk
      have hsum_deg : (Polynomial.X ^ (L + k) + Polynomial.X ^ (L - k) : Polynomial ℝ).natDegree ≤ L + k := by
        refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
        · rw [Polynomial.natDegree_X_pow]
        · rw [Polynomial.natDegree_X_pow]; omega
      calc (Polynomial.C (p k / 2) * (Polynomial.X ^ (L + k) + Polynomial.X ^ (L - k))).natDegree
          ≤ (Polynomial.C (p k / 2)).natDegree +
            (Polynomial.X ^ (L + k) + Polynomial.X ^ (L - k)).natDegree :=
            Polynomial.natDegree_mul_le
        _ ≤ 0 + (L + k) := add_le_add (by rw [Polynomial.natDegree_C]) hsum_deg
        _ ≤ 2 * L := by omega
  have hQeval : ∀ θ : ℝ, (Q.map (algebraMap ℝ ℂ)).eval (Complex.exp ((θ : ℂ) * I)) =
      Complex.exp (((L : ℕ) : ℂ) * (θ : ℂ) * I) * (P θ : ℂ) := by
    intro θ
    set w : ℂ := Complex.exp ((θ : ℂ) * I)
    simp only [Q, Polynomial.map_add, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_C, Polynomial.map_X, Polynomial.eval_add, Polynomial.eval_finsetSum,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
      Complex.coe_algebraMap]
    have hpow : ∀ n : ℕ, w ^ n = Complex.exp (((n : ℕ) : ℂ) * (θ : ℂ) * I) := fun n => by
      rw [← Complex.exp_nat_mul]; congr 1; ring
    have hterm : ∀ k ∈ Icc 1 L,
        ((p k / 2 : ℝ) : ℂ) * (w ^ (L + k) + w ^ (L - k)) =
        Complex.exp (((L : ℕ) : ℂ) * (θ : ℂ) * I) *
          ((p k * Real.cos ((k : ℝ) * θ) : ℝ) : ℂ) := by
      intro k hk
      simp only [mem_Icc] at hk
      rw [hpow (L + k), hpow (L - k)]
      have h1 : Complex.exp ((((L + k : ℕ) : ℂ)) * (θ : ℂ) * I) =
          Complex.exp (((L : ℕ) : ℂ) * (θ : ℂ) * I) * Complex.exp (((k : ℕ) : ℂ) * (θ : ℂ) * I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have h2 : Complex.exp ((((L - k : ℕ) : ℂ)) * (θ : ℂ) * I) =
          Complex.exp (((L : ℕ) : ℂ) * (θ : ℂ) * I) * Complex.exp (-(((k : ℕ) : ℂ) * (θ : ℂ) * I)) := by
        rw [← Complex.exp_add]; congr 1
        have : ((L - k : ℕ) : ℂ) = ((L : ℕ) : ℂ) - ((k : ℕ) : ℂ) := by
          exact_mod_cast Nat.cast_sub hk.2
        rw [this]; ring
      rw [h1, h2, ← mul_add]
      have hcos : Complex.exp (((k : ℕ) : ℂ) * (θ : ℂ) * I) +
          Complex.exp (-(((k : ℕ) : ℂ) * (θ : ℂ) * I)) = 2 * ((Real.cos ((k : ℝ) * θ) : ℝ) : ℂ) := by
        rw [Complex.ofReal_cos, Complex.cos]; push_cast; rw [neg_mul]; ring
      rw [hcos, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat]; ring
    rw [hpow L, Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hPsum : ((p 0 : ℝ) : ℂ) + ∑ k ∈ Icc 1 L, ((p k * Real.cos ((k : ℝ) * θ) : ℝ) : ℂ) =
        (P θ : ℂ) := by
      suffices hR : p 0 + ∑ k ∈ Icc 1 L, p k * Real.cos ((k : ℝ) * θ) = P θ by
        rw [← hR]; simp
      rw [hp θ, Finset.sum_range_succ']
      have hIcc : ∑ k ∈ range L, p (k + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * θ) =
          ∑ k ∈ Icc 1 L, p k * Real.cos ((k : ℝ) * θ) := by
        refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
        · intro k hk; simp only [mem_range, mem_Icc] at hk ⊢; omega
        · intro k1 _ k2 _ h; omega
        · intro k hk; refine ⟨k - 1, ?_, ?_⟩
          · simp only [mem_Icc, mem_range] at hk ⊢; omega
          · simp only [mem_Icc] at hk; omega
        · intro k _; rfl
      rw [hIcc]
      simp [add_comm]
    rw [← hPsum]; ring
  obtain ⟨R, hRdeg, hRval⟩ := qsp_fejer_riesz_poly L Q P hQdeg hPpos hQeval
  let r : ℕ → ℝ := fun j => R.coeff j
  let b : ℕ → ℝ := fun k => if k = 0 then r M else r (M + k) + r (M - k)
  let d_s : ℕ → ℝ := fun k => r (M + k) - r (M - k)
  let B : ℝ → ℝ := fun θ => ∑ k ∈ range (M + 1), b k * Real.cos ((k : ℝ) * θ)
  let D : ℝ → ℝ := fun θ => ∑ k ∈ Icc 1 M, d_s k * Real.sin ((k : ℝ) * θ)
  refine ⟨B, D, ⟨b, fun _ => rfl⟩, ⟨d_s, fun _ => rfl⟩, fun θ => ?_⟩
  have hBD : (B θ : ℂ) + (D θ : ℂ) * I =
      Complex.exp (-(((M : ℕ) : ℂ) * (θ : ℂ) * I)) *
      (R.map (algebraMap ℝ ℂ)).eval (Complex.exp ((θ : ℂ) * I)) := by
    have hRcdeg : (R.map (algebraMap ℝ ℂ)).natDegree ≤ 2 * M := by
      rw [Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective]
      exact hRdeg
    rw [Polynomial.eval_eq_sum_range' (n := 2 * M + 1) (by omega), Finset.mul_sum,
      qsp_sum_centered]
    have hM : Complex.exp (-(((M : ℕ) : ℂ) * (θ : ℂ) * I)) *
        ((R.map (algebraMap ℝ ℂ)).coeff M * Complex.exp ((θ : ℂ) * I) ^ M) = (r M : ℂ) := by
      rw [Polynomial.coeff_map, ← Complex.exp_nat_mul]
      calc Complex.exp (-(((M : ℕ) : ℂ) * (θ : ℂ) * I)) *
            (((r M : ℝ) : ℂ) * Complex.exp (((M : ℕ) : ℂ) * ((θ : ℂ) * I)))
          = (r M : ℂ) * (Complex.exp (-(((M : ℕ) : ℂ) * (θ : ℂ) * I)) *
              Complex.exp (((M : ℕ) : ℂ) * ((θ : ℂ) * I))) := by ring
        _ = (r M : ℂ) * Complex.exp 0 := by rw [← Complex.exp_add]; congr 2; ring
        _ = (r M : ℂ) := by simp
    have hpair : ∀ k ∈ Icc 1 M,
        Complex.exp (-(((M : ℕ) : ℂ) * (θ : ℂ) * I)) *
          ((R.map (algebraMap ℝ ℂ)).coeff (M + k) * Complex.exp ((θ : ℂ) * I) ^ (M + k)) +
        Complex.exp (-(((M : ℕ) : ℂ) * (θ : ℂ) * I)) *
          ((R.map (algebraMap ℝ ℂ)).coeff (M - k) * Complex.exp ((θ : ℂ) * I) ^ (M - k)) =
        (((r (M + k) + r (M - k)) * Real.cos ((k : ℝ) * θ) : ℝ) : ℂ) +
        (((r (M + k) - r (M - k)) * Real.sin ((k : ℝ) * θ) : ℝ) : ℂ) * I := by
      intro k hk
      simp only [mem_Icc] at hk
      rw [Polynomial.coeff_map, Polynomial.coeff_map, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
      have e1 : Complex.exp (-(((M : ℕ) : ℂ) * (θ : ℂ) * I)) *
          Complex.exp ((((M + k : ℕ) : ℂ)) * ((θ : ℂ) * I)) =
          Complex.exp (((k : ℝ) * θ : ℂ) * I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have e2 : Complex.exp (-(((M : ℕ) : ℂ) * (θ : ℂ) * I)) *
          Complex.exp ((((M - k : ℕ) : ℂ)) * ((θ : ℂ) * I)) =
          Complex.exp (-(((k : ℝ) * θ : ℂ) * I)) := by
        rw [← Complex.exp_add]; congr 1
        have : ((M - k : ℕ) : ℂ) = ((M : ℕ) : ℂ) - ((k : ℕ) : ℂ) := by
          exact_mod_cast Nat.cast_sub hk.2
        rw [this]; push_cast; ring
      calc Complex.exp (-(((M : ℕ) : ℂ) * (θ : ℂ) * I)) *
            ((r (M + k) : ℂ) * Complex.exp ((((M + k : ℕ) : ℂ)) * ((θ : ℂ) * I))) +
          Complex.exp (-(((M : ℕ) : ℂ) * (θ : ℂ) * I)) *
            ((r (M - k) : ℂ) * Complex.exp ((((M - k : ℕ) : ℂ)) * ((θ : ℂ) * I)))
          = (r (M + k) : ℂ) * (Complex.exp (-(((M : ℕ) : ℂ) * (θ : ℂ) * I)) *
              Complex.exp ((((M + k : ℕ) : ℂ)) * ((θ : ℂ) * I))) +
            (r (M - k) : ℂ) * (Complex.exp (-(((M : ℕ) : ℂ) * (θ : ℂ) * I)) *
              Complex.exp ((((M - k : ℕ) : ℂ)) * ((θ : ℂ) * I))) := by ring
        _ = (r (M + k) : ℂ) * Complex.exp (((k : ℝ) * θ : ℂ) * I) +
            (r (M - k) : ℂ) * Complex.exp (-(((k : ℝ) * θ : ℂ) * I)) := by rw [e1, e2]
        _ = (r (M + k) : ℂ) * (((Real.cos ((k : ℝ) * θ) : ℝ) : ℂ) +
              ((Real.sin ((k : ℝ) * θ) : ℝ) : ℂ) * I) +
            (r (M - k) : ℂ) * (((Real.cos ((k : ℝ) * θ) : ℝ) : ℂ) -
              ((Real.sin ((k : ℝ) * θ) : ℝ) : ℂ) * I) := by
          have hexp1 : Complex.exp (((k : ℝ) * θ : ℂ) * I) =
              ((Real.cos ((k : ℝ) * θ) : ℝ) : ℂ) + ((Real.sin ((k : ℝ) * θ) : ℝ) : ℂ) * I := by
            rw [← Complex.ofReal_mul, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
          have hexp2 : Complex.exp (-(((k : ℝ) * θ : ℂ) * I)) =
              ((Real.cos ((k : ℝ) * θ) : ℝ) : ℂ) - ((Real.sin ((k : ℝ) * θ) : ℝ) : ℂ) * I := by
            rw [show -(((k : ℝ) * θ : ℂ) * I) = ((-((k : ℝ) * θ) : ℝ) : ℂ) * I by push_cast; ring,
              Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
              Real.cos_neg, Real.sin_neg]
            push_cast; ring
          rw [hexp1, hexp2]
        _ = _ := by
          simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub]; ring
    rw [hM, Finset.sum_congr rfl hpair, Finset.sum_add_distrib, ← Finset.sum_mul]
    have hB : (B θ : ℂ) = (r M : ℂ) + ∑ k ∈ Icc 1 M,
        (((r (M + k) + r (M - k)) * Real.cos ((k : ℝ) * θ) : ℝ) : ℂ) := by
      suffices hR : B θ = r M + ∑ k ∈ Icc 1 M, (r (M + k) + r (M - k)) * Real.cos ((k : ℝ) * θ) by
        rw [hR]; simp
      dsimp only [B]
      rw [Finset.sum_range_succ']
      have hIcc : ∑ k ∈ range M, b (k + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * θ) =
          ∑ k ∈ Icc 1 M, (r (M + k) + r (M - k)) * Real.cos ((k : ℝ) * θ) := by
        refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
        · intro k hk; simp only [mem_range, mem_Icc] at hk ⊢; omega
        · intro k1 _ k2 _ h; omega
        · intro k hk; refine ⟨k - 1, ?_, ?_⟩
          · simp only [mem_Icc, mem_range] at hk ⊢; omega
          · simp only [mem_Icc] at hk; omega
        · intro k _
          simp only [b, Nat.succ_ne_zero, ↓reduceIte]
      rw [hIcc]
      simp [b, add_comm]
    have hD : (D θ : ℂ) = ∑ k ∈ Icc 1 M,
        (((r (M + k) - r (M - k)) * Real.sin ((k : ℝ) * θ) : ℝ) : ℂ) := by
      dsimp only [D, d_s]; simp
    rw [hB, hD]; ring
  have hnorm : (B θ) ^ 2 + (D θ) ^ 2 = ‖(B θ : ℂ) + (D θ : ℂ) * I‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [sq]
  rw [hnorm, hBD, norm_mul, mul_pow]
  have he1 : ‖Complex.exp (-(((M : ℕ) : ℂ) * (θ : ℂ) * I))‖ = 1 := by
    rw [show -(((M : ℕ) : ℂ) * (θ : ℂ) * I) = ((-(M : ℝ) * θ : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  rw [he1, one_pow, one_mul, hRval θ]

/-! ### Part 4: Pauli decomposition, spectral block representation, and norm bounds -/

section PauliDecomp
open scoped Matrix.Norms.Elementwise

private def qsp_rotationAlgebra : Subalgebra ℚ QubitMatrix where
  carrier := {M | M 1 1 = conj (M 0 0) ∧ M 1 0 = -conj (M 0 1)}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' := by
    rintro A B ⟨ha, ha'⟩ ⟨hb, hb'⟩
    change A 1 1 + B 1 1 = _ ∧ A 1 0 + B 1 0 = _
    simp [ha, ha', hb, hb']; ring
  mul_mem' := by
    rintro A B ⟨ha, ha'⟩ ⟨hb, hb'⟩
    change (A * B) 1 1 = conj ((A * B) 0 0) ∧
      (A * B) 1 0 = -conj ((A * B) 0 1)
    simp only [Matrix.mul_apply, Fin.sum_univ_two, ha, ha', hb, hb', map_add, map_mul,
      map_neg, conj_conj]
    constructor <;> ring
  algebraMap_mem' q := by
    change algebraMap ℚ QubitMatrix q 1 1 = conj (algebraMap ℚ QubitMatrix q 0 0) ∧
      algebraMap ℚ QubitMatrix q 1 0 = -conj (algebraMap ℚ QubitMatrix q 0 1)
    simp [Matrix.algebraMap_eq_diagonal]

private theorem qsp_rotation_mem (φ θ : ℝ) : R φ θ ∈ qsp_rotationAlgebra := by
  unfold R
  apply NormedSpace.exp_mem (R := ℚ)
  · change IsClosed {M : QubitMatrix | _ ∧ _}
    exact (isClosed_eq (by fun_prop) (by fun_prop)).inter
      (isClosed_eq (by fun_prop) (by fun_prop))
  · change
      ((-(I * ((θ / 2 : ℝ) : ℂ))) •
        (Real.cos φ • sigmaX + Real.sin φ • sigmaY) : QubitMatrix) 1 1 =
      conj (((-(I * ((θ / 2 : ℝ) : ℂ))) •
        (Real.cos φ • sigmaX + Real.sin φ • sigmaY) : QubitMatrix) 0 0) ∧ _
    simp [sigmaX, sigmaY, Matrix.smul_apply, Complex.real_smul,
      -Complex.ofReal_cos, -Complex.ofReal_sin, map_ofNat]

private theorem qsp_sequence_mem (N : ℕ) (φ : Fin N → ℝ) (θ : ℝ) :
    qspSeq N φ θ ∈ qsp_rotationAlgebra := by
  unfold qspSeq
  apply qsp_rotationAlgebra.list_prod_mem
  intro M hM
  rw [List.mem_reverse, List.mem_ofFn] at hM
  obtain ⟨i, rfl⟩ := hM
  exact qsp_rotation_mem (φ i) θ

private theorem qsp_pauli_decomposition (N : ℕ) (φ : Fin N → ℝ) (θ : ℝ) :
    let M := qspSeq N φ θ
    M = (compA M : ℂ) • (1 : QubitMatrix) +
      (Complex.I * (compB M : ℂ)) • sigmaZ +
      (Complex.I * (compC M : ℂ)) • sigmaX +
      (Complex.I * (compD M : ℂ)) • sigmaY := by
  dsimp only
  generalize hM : qspSeq N φ θ = M
  have h := qsp_sequence_mem N φ θ
  rw [hM] at h
  change M 1 1 = conj (M 0 0) ∧ M 1 0 = -conj (M 0 1) at h
  obtain ⟨hd, ho⟩ := h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [compA, compB, compC, compD, sigmaX, sigmaY, sigmaZ, hd, ho,
      Complex.ext_iff, Complex.div_re, Complex.normSq_apply, Complex.mul_im, Complex.mul_re] <;>
    constructor <;> ring_nf <;> simp [Complex.ofReal_im]

end PauliDecomp

private theorem qsp_projectors_sum (n : ℕ) (u : Matrix.unitaryGroup (Fin n) ℂ) :
    ∑ l, proj n u l = 1 := by
  have hu : u.1 * star u.1 = 1 := u.2.2
  ext i j
  simpa [Matrix.sum_apply, Matrix.mul_apply, proj, Matrix.vecMulVec_apply, Matrix.star_apply] using
    congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i j) hu

private theorem qsp_projectors_mul (n : ℕ) (u : Matrix.unitaryGroup (Fin n) ℂ) (l k : Fin n) :
    proj n u l * proj n u k = if l = k then proj n u l else 0 := by
  classical
  have hu := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M l k) u.2.1
  ext i j
  have hsum : (∑ a, conj (u.1 a l) * u.1 a k) = if l = k then 1 else 0 := by
    simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] using hu
  calc
    (proj n u l * proj n u k) i j =
        u.1 i l * (∑ a, conj (u.1 a l) * u.1 a k) * conj (u.1 j k) := by
      simp only [Matrix.mul_apply, proj, Matrix.vecMulVec_apply, starRingEnd_apply, Pi.star_apply,
        Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    _ = (if l = k then proj n u l else 0) i j := by
      rw [hsum]
      split_ifs with h <;> simp [h, proj, Matrix.vecMulVec_apply]

private def qsp_spectral (n : ℕ) (u : Matrix.unitaryGroup (Fin n) ℂ) :
    (Fin n → QubitMatrix) →* Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ where
  toFun A := ∑ l, A l ⊗ₖ proj n u l
  map_one' := by
    change (∑ l, (1 : QubitMatrix) ⊗ₖ proj n u l) = 1
    rw [← Matrix.one_kronecker_one (α := ℂ) (m := Fin 2) (n := Fin n), ← qsp_projectors_sum n u]
    ext i j
    simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.mul_sum]
  map_mul' A B := by
    classical
    change (∑ l, (A l * B l) ⊗ₖ proj n u l) =
      (∑ l, A l ⊗ₖ proj n u l) * (∑ k, B k ⊗ₖ proj n u k)
    simp_rw [Finset.sum_mul, Finset.mul_sum, ← Matrix.mul_kronecker_mul, qsp_projectors_mul]
    congr 1
    ext l
    rw [Finset.sum_eq_single l]
    · simp
    · intro k _ hk
      simp [Ne.symm hk]
    · simp

private theorem qsp_spectral_sequence (n N : ℕ) (u : Matrix.unitaryGroup (Fin n) ℂ)
    (θs : Fin n → ℝ) (φ : Fin N → ℝ) :
    Vop n N u θs φ = qsp_spectral n u (fun l => qspSeq N φ (θs l)) := by
  let L := (List.ofFn (fun k : Fin N => fun l : Fin n => R (φ k) (θs l))).reverse
  have h (l : Fin n) : L.prod l = qspSeq N φ (θs l) := by
    change (Pi.evalMonoidHom (fun _ : Fin n => QubitMatrix) l) L.prod = _
    rw [map_list_prod]
    simp [L, qspSeq, List.map_reverse, List.map_ofFn, Function.comp_def]
  rw [← funext h, map_list_prod]
  simp [L, Vop, List.map_reverse, List.map_ofFn, Function.comp_def, Uop, qsp_spectral]

private theorem qsp_plus_expectation (N : ℕ) (φ : Fin N → ℝ) (θ : ℝ) :
    let M := qspSeq N φ θ
    (∑ a : Fin 2, ∑ b : Fin 2, star (ketPlus a) * M a b * ketPlus b) =
      (compA M : ℂ) + (compC M : ℂ) * I := by
  dsimp only
  have hM := qsp_pauli_decomposition N φ θ
  dsimp only at hM
  generalize qspSeq N φ θ = M at hM ⊢
  nth_rw 1 [hM]
  have hs : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  simp [Fin.sum_univ_two, ketPlus, sigmaX, sigmaY, sigmaZ, Matrix.one_apply]
  field_simp
  linear_combination ((compA M : ℂ) + (compC M : ℂ) * I) * (-hsq)

private theorem qsp_plus_block_eq (n N : ℕ) (u : Matrix.unitaryGroup (Fin n) ℂ)
    (θs : Fin n → ℝ) (φ : Fin N → ℝ) :
    plusBlock n (Vop n N u θs φ) =
      ∑ l : Fin n,
        (((compA (qspSeq N φ (θs l)) : ℂ) +
          (compC (qspSeq N φ (θs l)) : ℂ) * Complex.I) • proj n u l) := by
  rw [qsp_spectral_sequence]
  ext i j
  simp only [plusBlock, qsp_spectral, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.sum_apply,
    Matrix.kronecker_apply, Matrix.smul_apply, smul_eq_mul]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  conv_lhs =>
    enter [2, a]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [← qsp_plus_expectation N φ (θs l)]
  simp only [Finset.sum_mul]
  exact Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => by ring))

private theorem qsp_dot_ketPlus (N : ℕ) (φ : Fin N → ℝ) (θ : ℝ) :
    dotProduct (star ketPlus) ((qspSeq N φ θ).mulVec ketPlus) =
      (compA (qspSeq N φ θ) : ℂ) + (compC (qspSeq N φ θ) : ℂ) * I := by
  rw [← qsp_plus_expectation N φ θ]
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => by ring))

private theorem qsp_comp_of_pauli (M : QubitMatrix) (a b c d : ℝ)
    (h : M = (a : ℂ) • (1 : QubitMatrix) + (I * (b : ℂ)) • sigmaZ +
      (I * (c : ℂ)) • sigmaX + (I * (d : ℂ)) • sigmaY) :
    compA M = a ∧ compC M = c := by
  subst h
  constructor
  · unfold compA
    simp [sigmaX, sigmaY, sigmaZ]
  · unfold compC
    simp [sigmaX, sigmaY, sigmaZ]
    have h1 : (I * (c : ℂ) + -(I * (d : ℂ) * I) + (I * (c : ℂ) + I * (d : ℂ) * I)) / (2 * I) =
        (c : ℂ) := by
      have h2I : (2 * I : ℂ) ≠ 0 := by simp
      field_simp [h2I]; ring
    rw [h1]; simp

private theorem qsp_unitary_plus_norm_le_one (N : ℕ) (φ : Fin N → ℝ) (θ : ℝ)
    (hU : star (qspSeq N φ θ) * qspSeq N φ θ = 1) :
    ‖(compA (qspSeq N φ θ) : ℂ) + (compC (qspSeq N φ θ) : ℂ) * I‖ ≤ 1 := by
  have hM := qsp_pauli_decomposition N φ θ
  dsimp only at hM
  generalize qspSeq N φ θ = M at hM hU ⊢
  set a := compA M
  set b := compB M
  set c := compC M
  set d := compD M
  have h00 := congrArg (fun X : QubitMatrix => X 0 0) hU
  rw [hM] at h00
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply, sigmaX, sigmaY, sigmaZ, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    smul_eq_mul, mul_one, mul_zero, add_zero, if_true] at h00
  have hre := congrArg Complex.re h00
  simp [Complex.mul_re, Complex.mul_im] at hre
  have hsq : a ^ 2 + c ^ 2 ≤ 1 := by nlinarith [sq_nonneg b, sq_nonneg d]
  have hn2 : ‖(a : ℂ) + (c : ℂ) * I‖ ^ 2 ≤ 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simpa [sq] using hsq
  nlinarith [norm_nonneg ((a : ℂ) + (c : ℂ) * I)]

private theorem qsp_unitary_vec_norm_sq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : star A * A = 1) (x : Fin n → ℂ) :
    ∑ i : Fin n, ‖(A.mulVec x) i‖ ^ 2 = ∑ i : Fin n, ‖x i‖ ^ 2 := by
  have hC : ((∑ i : Fin n, ‖(A.mulVec x) i‖ ^ 2 : ℝ) : ℂ) = ((∑ i : Fin n, ‖x i‖ ^ 2 : ℝ) : ℂ) := by
    have hnorm : ∀ v : Fin n → ℂ,
        ((∑ i : Fin n, ‖v i‖ ^ 2 : ℝ) : ℂ) = ∑ i : Fin n, conj (v i) * v i := by
      intro v
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Complex.sq_norm, Complex.normSq_eq_conj_mul_self]
    rw [hnorm, hnorm]
    calc ∑ i : Fin n, conj ((A.mulVec x) i) * (A.mulVec x) i
        = ∑ i : Fin n, (∑ j : Fin n, conj (A i j) * conj (x j)) * (∑ k : Fin n, A i k * x k) := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          simp only [Matrix.mulVec, dotProduct, map_sum, map_mul]
      _ = ∑ j : Fin n, ∑ k : Fin n, conj (x j) * (∑ i : Fin n, conj (A i j) * A i k) * x k := by
          simp_rw [Finset.sum_mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun k _ => ?_)
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl (fun i _ => by ring)
      _ = ∑ j : Fin n, ∑ k : Fin n, conj (x j) * ((star A * A) j k) * x k := by
          refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => ?_))
          simp [Matrix.mul_apply, Matrix.star_apply]
      _ = ∑ j : Fin n, conj (x j) * x j := by
          rw [hA]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [Finset.sum_eq_single j]
          · simp
          · intro k _ hk; simp [Ne.symm hk]
          · simp
  exact_mod_cast hC

private theorem qsp_spectral_op_bound (n : ℕ) (u : Matrix.unitaryGroup (Fin n) ℂ)
    (d : Fin n → ℂ) (C : ℝ) (hC : 0 ≤ C) (hd : ∀ l : Fin n, ‖d l‖ ≤ C)
    (ψ : EuclideanSpace ℂ (Fin n)) :
    ‖Matrix.toEuclideanLin (∑ l : Fin n, d l • proj n u l) ψ‖ ≤ C * ‖ψ‖ := by
  have hM : (∑ l : Fin n, d l • proj n u l) = u.1 * Matrix.diagonal d * star u.1 := by
    ext i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, proj, Matrix.vecMulVec_apply,
      Pi.star_apply, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.star_apply]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [Finset.sum_eq_single l]
    · simp only [if_true]; ring
    · intro k _ hk; simp [Ne.symm hk]
    · simp
  let v₀ : Fin n → ℂ := (star u.1).mulVec ψ.ofLp
  let v₁ : Fin n → ℂ := (Matrix.diagonal d).mulVec v₀
  let v₂ : Fin n → ℂ := u.1.mulVec v₁
  have hv₂ : (Matrix.toEuclideanLin (∑ l : Fin n, d l • proj n u l) ψ).ofLp = v₂ := by
    rw [hM]
    ext i
    simp only [v₂, v₁, v₀, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  have hnorm_lhs : ‖Matrix.toEuclideanLin (∑ l : Fin n, d l • proj n u l) ψ‖ ^ 2 =
      ∑ i : Fin n, ‖v₂ i‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← hv₂]
  have hnorm_rhs : ‖ψ‖ ^ 2 = ∑ i : Fin n, ‖ψ.ofLp i‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
  have h1 : ∑ i : Fin n, ‖v₂ i‖ ^ 2 = ∑ i : Fin n, ‖v₁ i‖ ^ 2 :=
    qsp_unitary_vec_norm_sq u.1 u.2.1 v₁
  have h2 : ∑ i : Fin n, ‖v₁ i‖ ^ 2 ≤ C ^ 2 * ∑ i : Fin n, ‖v₀ i‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun i _ => ?_)
    have hv1i : v₁ i = d i * v₀ i := by simp [v₁, Matrix.mulVec_diagonal]
    rw [hv1i, norm_mul, mul_pow]
    have hdi : ‖d i‖ ^ 2 ≤ C ^ 2 := sq_le_sq' (by linarith [norm_nonneg (d i), hd i]) (hd i)
    exact mul_le_mul_of_nonneg_right hdi (sq_nonneg _)
  have h3 : ∑ i : Fin n, ‖v₀ i‖ ^ 2 = ∑ i : Fin n, ‖ψ.ofLp i‖ ^ 2 := by
    have hsu : star (star u.1) * star u.1 = 1 := by rw [star_star]; exact u.2.2
    exact qsp_unitary_vec_norm_sq (star u.1) hsu ψ.ofLp
  have hsq : ‖Matrix.toEuclideanLin (∑ l : Fin n, d l • proj n u l) ψ‖ ^ 2 ≤ (C * ‖ψ‖) ^ 2 := by
    rw [hnorm_lhs, h1, mul_pow, hnorm_rhs, ← h3]
    exact h2
  nlinarith [norm_nonneg (Matrix.toEuclideanLin (∑ l : Fin n, d l • proj n u l) ψ),
    mul_nonneg hC (norm_nonneg ψ)]

private theorem qsp_conclusions_of_approx (N : ℕ) (φ : Fin N → ℝ) (h : ℝ → ℝ) (ε : ℝ)
    (hε : 0 ≤ ε)
    (hb : ∀ θ : ℝ,
      ‖((compA (qspSeq N φ θ) : ℂ) + (compC (qspSeq N φ θ) : ℂ) * I) -
        Complex.exp ((h θ : ℂ) * I)‖ ≤ 8 * ε) :
    (∀ θ : ℝ,
      1 - 16 * ε ≤
        ‖dotProduct (star ketPlus) ((qspSeq N φ θ).mulVec ketPlus)‖ ^ 2) ∧
    ∀ (n : ℕ) (u : Matrix.unitaryGroup (Fin n) ℂ)
      (θs : Fin n → ℝ) (ψ : EuclideanSpace ℂ (Fin n)),
      ‖Matrix.toEuclideanLin
          (plusBlock n (Vop n N u θs φ) - Videal n u θs h) ψ‖ ≤
        8 * ε * ‖ψ‖ := by
  constructor
  · intro θ
    rw [qsp_dot_ketPlus]
    set z : ℂ := (compA (qspSeq N φ θ) : ℂ) + (compC (qspSeq N φ θ) : ℂ) * I
    set w : ℂ := Complex.exp ((h θ : ℂ) * I)
    have hw : ‖w‖ = 1 := Complex.norm_exp_ofReal_mul_I (h θ)
    have htri : 1 - 8 * ε ≤ ‖z‖ := by
      have h1 : ‖w‖ - ‖z‖ ≤ ‖w - z‖ := norm_sub_norm_le w z
      rw [hw, norm_sub_rev] at h1
      linarith [hb θ]
    by_cases h8 : 8 * ε ≤ 1
    · nlinarith [sq_nonneg (8 * ε)]
    · nlinarith [sq_nonneg ‖z‖]
  · intro n u θs ψ
    have hdiff : plusBlock n (Vop n N u θs φ) - Videal n u θs h =
        ∑ l : Fin n,
          (((compA (qspSeq N φ (θs l)) : ℂ) + (compC (qspSeq N φ (θs l)) : ℂ) * I) -
            Complex.exp ((h (θs l) : ℂ) * I)) • proj n u l := by
      rw [qsp_plus_block_eq, Videal, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun l _ => ?_)
      rw [sub_smul]
    rw [hdiff]
    exact qsp_spectral_op_bound n u _ (8 * ε) (by linarith) (fun l => hb (θs l)) ψ

private theorem qsp_pointwise_error (ε a_val c_val b_val d_val c0 d0 h_val : ℝ)
    (hε_pos : 0 < ε) (hε_lt : ε < 1 / 4)
    (happrox : ‖((a_val : ℂ) + (c_val : ℂ) * Complex.I) -
      Complex.exp ((h_val : ℂ) * Complex.I)‖ ≤ ε)
    (hc0_ge : (1 - ε) / (1 + ε + ε ^ 2) ≤ c0)
    (hc0_lt : c0 < 1)
    (hcd : c0 ^ 2 + d0 ^ 2 = 1)
    (hBD : b_val ^ 2 + d_val ^ 2 =
      1 - ((1 / (1 + ε + ε ^ 2)) * a_val) ^ 2 - ((1 / (1 + ε + ε ^ 2)) * c_val) ^ 2) :
    let s := 1 + ε + ε ^ 2
    let a1 := (1 / s) * a_val
    let c1 := (1 / s) * c_val
    let a2 := c0 * a1 + d0 * b_val
    ‖((a2 : ℂ) + (c1 : ℂ) * Complex.I) - Complex.exp ((h_val : ℂ) * Complex.I)‖ ≤ 8 * ε := by
  intro s a1 c1 a2
  have hs_gt : 1 + ε < s := by dsimp only [s]; nlinarith only [hε_pos]
  have hs_pos : 0 < s := by linarith only [hε_pos, hs_gt]
  set z : ℂ := (a_val : ℂ) + (c_val : ℂ) * Complex.I
  set w : ℂ := Complex.exp ((h_val : ℂ) * Complex.I)
  have hw : ‖w‖ = 1 := Complex.norm_exp_ofReal_mul_I h_val
  have hz_le : ‖z‖ ≤ 1 + ε := by
    have h1 : ‖z‖ ≤ ‖z - w‖ + ‖w‖ := by
      simpa [sub_add_cancel] using norm_add_le (z - w) w
    linarith only [h1, happrox, hw]
  have hz_ge : 1 - ε ≤ ‖z‖ := by
    have h1 : ‖w‖ - ‖z‖ ≤ ‖w - z‖ := norm_sub_norm_le w z
    rw [hw, norm_sub_rev] at h1
    linarith only [h1, happrox]
  have hz_sq : a_val ^ 2 + c_val ^ 2 = ‖z‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [z, sq]
  have h1_sq : a1 ^ 2 + c1 ^ 2 = (a_val ^ 2 + c_val ^ 2) / s ^ 2 := by
    dsimp only [a1, c1]; field_simp [hs_pos.ne']
  have hlb : ((1 - ε) / s) ^ 2 ≤ a1 ^ 2 + c1 ^ 2 := by
    rw [h1_sq, hz_sq, div_pow]
    apply div_le_div_of_nonneg_right _ (sq_nonneg s)
    nlinarith only [hz_ge, hε_lt, norm_nonneg z]
  have hub : a1 ^ 2 + c1 ^ 2 ≤ ((1 + ε) / s) ^ 2 := by
    rw [h1_sq, hz_sq, div_pow]
    apply div_le_div_of_nonneg_right _ (sq_nonneg s)
    nlinarith only [hz_le, hε_pos, norm_nonneg z]
  have hlt1 : a1 ^ 2 + c1 ^ 2 < 1 := by
    have hlt_s : ((1 + ε) / s) ^ 2 < 1 := by
      rw [div_pow, div_lt_one (sq_pos_of_pos hs_pos)]
      nlinarith only [hs_gt, hε_pos]
    linarith only [hub, hlt_s]
  have herr1 : ‖((a1 : ℂ) + (c1 : ℂ) * Complex.I) - w‖ ≤ (2 * ε + ε ^ 2) / s := by
    have hdecomp : ((a1 : ℂ) + (c1 : ℂ) * Complex.I) - w =
        ((1 / s : ℝ) : ℂ) * (z - w) - (((s - 1) / s : ℝ) : ℂ) * w := by
      dsimp only [a1, c1, z]
      push_cast
      have hsC : (s : ℂ) ≠ 0 := by exact_mod_cast hs_pos.ne'
      field_simp [hsC]; ring
    rw [hdecomp]
    have htri := norm_sub_le (((1 / s : ℝ) : ℂ) * (z - w)) ((((s - 1) / s : ℝ) : ℂ) * w)
    rw [norm_mul, norm_mul, hw, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (div_pos one_pos hs_pos),
      abs_of_pos (div_pos (by linarith only [hs_gt, hε_pos] : 0 < s - 1) hs_pos)] at htri
    have hzw : (1 / s) * ‖z - w‖ ≤ (1 / s) * ε :=
      mul_le_mul_of_nonneg_left happrox (div_pos one_pos hs_pos).le
    have hsum : (1 / s) * ε + (s - 1) / s = (2 * ε + ε ^ 2) / s := by
      dsimp only [s]; ring
    linarith only [htri, hzw, hsum]
  have herr2 : |a2 - a1| ≤
      (2 * ε + ε ^ 2) / s + (2 * ε + ε ^ 2) * (2 + ε ^ 2) / s ^ 2 := by
    have hdiff : a2 - a1 = (c0 - 1) * a1 + d0 * b_val := by dsimp only [a2]; ring
    rw [hdiff]
    have htri : |(c0 - 1) * a1 + d0 * b_val| ≤ |c0 - 1| * |a1| + |d0| * |b_val| := by
      simpa [abs_mul] using abs_add_le ((c0 - 1) * a1) (d0 * b_val)
    have h1c : |c0 - 1| ≤ (2 * ε + ε ^ 2) / s := by
      rw [abs_of_neg (by linarith only [hc0_lt])]
      have hcalc : 1 - (1 - ε) / s = (2 * ε + ε ^ 2) / s := by
        dsimp only [s]; field_simp [hs_pos.ne']; ring
      linarith only [hc0_ge, hcalc]
    have ha1_abs : |a1| ≤ 1 := by
      have hsq : a1 ^ 2 ≤ 1 := by linarith only [hlt1, sq_nonneg c1]
      rw [abs_le]
      constructor <;> nlinarith only [hsq]
    have hterm1 : |c0 - 1| * |a1| ≤ (2 * ε + ε ^ 2) / s := by
      calc |c0 - 1| * |a1| ≤ |c0 - 1| * 1 := mul_le_mul_of_nonneg_left ha1_abs (abs_nonneg _)
        _ = |c0 - 1| := mul_one _
        _ ≤ (2 * ε + ε ^ 2) / s := h1c
    have hrem_eq : 1 - ((1 - ε) / s) ^ 2 = (2 * ε + ε ^ 2) * (2 + ε ^ 2) / s ^ 2 := by
      dsimp only [s]; field_simp [hs_pos.ne']; ring
    have hrem_nn : 0 ≤ 1 - ((1 - ε) / s) ^ 2 := by
      rw [hrem_eq]; positivity
    have hd_sq : d0 ^ 2 ≤ 1 - ((1 - ε) / s) ^ 2 := by
      have h0 : 0 ≤ (1 - ε) / s := div_nonneg (by linarith only [hε_lt]) hs_pos.le
      have hc_sq : ((1 - ε) / s) ^ 2 ≤ c0 ^ 2 := pow_le_pow_left₀ h0 hc0_ge 2
      linarith only [hcd, hc_sq]
    have hB_sq : b_val ^ 2 ≤ 1 - ((1 - ε) / s) ^ 2 := by
      have hBD' : b_val ^ 2 + d_val ^ 2 = 1 - a1 ^ 2 - c1 ^ 2 := hBD
      linarith only [hBD', hlb, sq_nonneg d_val]
    have hterm2 : |d0| * |b_val| ≤ (2 * ε + ε ^ 2) * (2 + ε ^ 2) / s ^ 2 := by
      rw [← hrem_eq]
      have hsq_le : (|d0| * |b_val|) ^ 2 ≤ (1 - ((1 - ε) / s) ^ 2) ^ 2 := by
        rw [mul_pow, sq_abs, sq_abs, sq (1 - ((1 - ε) / s) ^ 2)]
        exact mul_le_mul hd_sq hB_sq (sq_nonneg _) hrem_nn
      nlinarith only [hsq_le, hrem_nn, mul_nonneg (abs_nonneg d0) (abs_nonneg b_val)]
    linarith only [htri, hterm1, hterm2]
  have htotal : ‖((a2 : ℂ) + (c1 : ℂ) * Complex.I) - w‖ ≤
      |a2 - a1| + ‖((a1 : ℂ) + (c1 : ℂ) * Complex.I) - w‖ := by
    have hsplit : ((a2 : ℂ) + (c1 : ℂ) * Complex.I) - w =
        ((a2 - a1 : ℝ) : ℂ) + (((a1 : ℂ) + (c1 : ℂ) * Complex.I) - w) := by
      push_cast; ring
    rw [hsplit]
    have h1 := norm_add_le ((a2 - a1 : ℝ) : ℂ) (((a1 : ℂ) + (c1 : ℂ) * Complex.I) - w)
    rwa [Complex.norm_real, Real.norm_eq_abs] at h1
  have halg : (2 * ε + ε ^ 2) / s + (2 * ε + ε ^ 2) * (2 + ε ^ 2) / s ^ 2 +
      (2 * ε + ε ^ 2) / s ≤ 8 * ε := by
    have hs2 : 0 < s ^ 2 := sq_pos_of_pos hs_pos
    have hnum : (2 * ε + ε ^ 2) / s + (2 * ε + ε ^ 2) * (2 + ε ^ 2) / s ^ 2 +
        (2 * ε + ε ^ 2) / s =
        (2 * (2 * ε + ε ^ 2) * s + (2 * ε + ε ^ 2) * (2 + ε ^ 2)) / s ^ 2 := by
      field_simp [hs_pos.ne']; ring
    rw [hnum, div_le_iff₀ hs2]
    have hslack : 8 * ε * s ^ 2 -
        (2 * (2 * ε + ε ^ 2) * s + (2 * ε + ε ^ 2) * (2 + ε ^ 2)) =
        8 * ε ^ 2 + 16 * ε ^ 3 + 13 * ε ^ 4 + 8 * ε ^ 5 := by
      dsimp only [s]; ring
    have hpos_slack : 0 ≤ 8 * ε ^ 2 + 16 * ε ^ 3 + 13 * ε ^ 4 + 8 * ε ^ 5 := by positivity
    linarith only [hslack, hpos_slack]
  linarith only [htotal, herr1, herr2, halg]

private theorem qsp_main_case (M : ℕ) (h : ℝ → ℝ) (hh0 : h 0 = 0)
    (A C : ℝ → ℝ) (hA : IsCosSeries M A) (hC : IsSinSeries M C)
    (ε : ℝ) (hε_pos : 0 < ε) (hε_lt : ε < 1 / 4)
    (happrox : ∀ θ : ℝ,
      ‖((A θ : ℂ) + (C θ : ℂ) * Complex.I) -
        Complex.exp ((h θ : ℂ) * Complex.I)‖ ≤ ε) :
    ∃ φ : Fin (2 * M) → ℝ, ∀ θ : ℝ,
      ‖((compA (qspSeq (2 * M) φ θ) : ℂ) + (compC (qspSeq (2 * M) φ θ) : ℂ) * Complex.I) -
        Complex.exp ((h θ : ℂ) * Complex.I)‖ ≤ 8 * ε := by
  have hC0 : C 0 = 0 := by
    obtain ⟨cs, hcs⟩ := hC
    rw [hcs 0]; simp
  set s : ℝ := 1 + ε + ε ^ 2 with hs_def
  have hs_gt : 1 + ε < s := by rw [hs_def]; nlinarith
  have hs_pos : 0 < s := by linarith
  let A₁ : ℝ → ℝ := fun θ => (1 / s) * A θ
  let C₁ : ℝ → ℝ := fun θ => (1 / s) * C θ
  have hA₁ : IsCosSeries M A₁ := qsp_cos_series_smul (1 / s) hA
  have hC₁ : IsSinSeries M C₁ := qsp_sin_series_smul (1 / s) hC
  have hstrict : ∀ θ : ℝ, (A₁ θ) ^ 2 + (C₁ θ) ^ 2 < 1 := by
    intro θ
    set z : ℂ := (A θ : ℂ) + (C θ : ℂ) * Complex.I
    set w : ℂ := Complex.exp ((h θ : ℂ) * Complex.I)
    have hw : ‖w‖ = 1 := Complex.norm_exp_ofReal_mul_I (h θ)
    have hz_le : ‖z‖ ≤ 1 + ε := by
      have h1 : ‖z‖ ≤ ‖z - w‖ + ‖w‖ := by
        simpa [sub_add_cancel] using norm_add_le (z - w) w
      linarith [happrox θ]
    have hz_sq : (A θ) ^ 2 + (C θ) ^ 2 = ‖z‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [z, sq]
    have h1_sq : (A₁ θ) ^ 2 + (C₁ θ) ^ 2 = ((A θ) ^ 2 + (C θ) ^ 2) / s ^ 2 := by
      dsimp only [A₁, C₁]; field_simp [hs_pos.ne']
    rw [h1_sq, hz_sq, div_lt_one (sq_pos_of_pos hs_pos)]
    nlinarith [norm_nonneg z]
  obtain ⟨B, D, hB, hD, hBD⟩ := qsp_fejer_riesz_BD M A₁ C₁ hA₁ hC₁ hstrict
  have hC₁0 : C₁ 0 = 0 := by simp [C₁, hC0]
  have hD0 : D 0 = 0 := by
    obtain ⟨ds, hds⟩ := hD
    rw [hds 0]; simp
  have hA0_approx : |A 0 - 1| ≤ ε := by
    have h1 := happrox 0
    rw [hC0, hh0] at h1
    simp only [Complex.ofReal_zero, zero_mul, add_zero, Complex.exp_zero] at h1
    have h2 : (A 0 : ℂ) - 1 = ((A 0 - 1 : ℝ) : ℂ) := by push_cast; ring
    rw [h2, Complex.norm_real, Real.norm_eq_abs] at h1
    exact h1
  set c : ℝ := A₁ 0
  set d : ℝ := B 0
  have hcd : c ^ 2 + d ^ 2 = 1 := by
    have h0 := hBD 0
    rw [hC₁0, hD0] at h0
    linarith
  have hc_ge : (1 - ε) / s ≤ c := by
    dsimp only [c, A₁]
    have hA0_ge : 1 - ε ≤ A 0 := by linarith [(abs_le.mp hA0_approx).1]
    rw [one_div, ← div_eq_inv_mul]
    exact div_le_div_of_nonneg_right hA0_ge hs_pos.le
  have hc_lt : c < 1 := by
    dsimp only [c, A₁]
    have hA0_le : A 0 ≤ 1 + ε := by linarith [(abs_le.mp hA0_approx).2]
    rw [one_div, ← div_eq_inv_mul, div_lt_one hs_pos]
    linarith
  let A₂ : ℝ → ℝ := fun θ => c * A₁ θ + d * B θ
  let B₂ : ℝ → ℝ := fun θ => (-d) * A₁ θ + c * B θ
  have hA₂ : IsCosSeries M A₂ :=
    qsp_cos_series_add (qsp_cos_series_smul c hA₁) (qsp_cos_series_smul d hB)
  have hB₂ : IsCosSeries M B₂ :=
    qsp_cos_series_add (qsp_cos_series_smul (-d) hA₁) (qsp_cos_series_smul c hB)
  have hA₂0 : A₂ 0 = 1 := by dsimp only [A₂, c, d]; linear_combination hcd
  have hB₂0 : B₂ 0 = 0 := by dsimp only [B₂, c, d]; ring
  have hunit : ∀ θ : ℝ, (A₂ θ) ^ 2 + (B₂ θ) ^ 2 + (C₁ θ) ^ 2 + (D θ) ^ 2 = 1 := fun θ => by
    dsimp only [A₂, B₂]
    linear_combination (A₁ θ ^ 2 + B θ ^ 2) * hcd + hBD θ
  obtain ⟨φ, hφ⟩ := qsp_synthesis_even M A₂ B₂ C₁ D hA₂ hB₂ hC₁ hD hA₂0 hB₂0 hunit
  refine ⟨φ, fun θ => ?_⟩
  have hcomp := qsp_comp_of_pauli (qspSeq (2 * M) φ θ) (A₂ θ) (B₂ θ) (C₁ θ) (D θ) (hφ θ)
  rw [hcomp.1, hcomp.2]
  exact qsp_pointwise_error ε (A θ) (C θ) (B θ) (D θ) c d (h θ) hε_pos hε_lt
    (happrox θ) hc_ge hc_lt hcd (hBD θ)

end

/-! ### Part 5: Main Theorem (Quantum Signal Processing) -/

theorem solution (N : ℕ) (hN : 0 < N)
    (hNeven : Even N) (h : ℝ → ℝ)
    (hodd : ∀ θ : ℝ, -Real.pi < θ ∧ θ < Real.pi →
      h (-θ) = -h θ)
    (hper : ∀ θ : ℝ, h (θ + 2 * Real.pi) = h θ)
    (hrange : ∀ θ : ℝ, -Real.pi < h θ ∧ h θ ≤ Real.pi)
    (A C : ℝ → ℝ) (hA : IsCosSeries (N / 2) A)
    (hC : IsSinSeries (N / 2) C) (ε : ℝ)
    (happrox : ∀ θ : ℝ,
      ‖((A θ : ℂ) + (C θ : ℂ) * Complex.I) -
        Complex.exp ((h θ : ℂ) * Complex.I)‖ ≤ ε) :
    ∃ φ : Fin N → ℝ,
      (∀ θ : ℝ,
        1 - 16 * ε ≤
          ‖dotProduct (star ketPlus) ((qspSeq N φ θ).mulVec ketPlus)‖ ^ 2) ∧
      ∀ (n : ℕ) (u : Matrix.unitaryGroup (Fin n) ℂ)
        (θs : Fin n → ℝ) (ψ : EuclideanSpace ℂ (Fin n)),
        ‖Matrix.toEuclideanLin
            (plusBlock n (Vop n N u θs φ) - Videal n u θs h) ψ‖ ≤
          8 * ε * ‖ψ‖ := by
  have _ := hN; have _ := hper; have _ := hrange
  have hε_nonneg : 0 ≤ ε := le_trans (norm_nonneg _) (happrox 0)
  obtain ⟨M, hNM⟩ := hNeven
  have hN2M : N = 2 * M := by omega
  subst hN2M
  have hMdiv : (2 * M) / 2 = M := Nat.mul_div_right M (by norm_num)
  rw [hMdiv] at hA hC
  by_cases hge : (1 : ℝ) / 4 ≤ ε
  · refine ⟨fun _ => 0, qsp_conclusions_of_approx (2 * M) (fun _ => 0) h ε hε_nonneg (fun θ => ?_)⟩
    have hle1 : ‖(compA (qspSeq (2 * M) (fun _ => 0) θ) : ℂ) +
        (compC (qspSeq (2 * M) (fun _ => 0) θ) : ℂ) * Complex.I‖ ≤ 1 :=
      qsp_unitary_plus_norm_le_one (2 * M) (fun _ => 0) θ (qsp_seq_unitary (2 * M) (fun _ => 0) θ)
    have htri := norm_sub_le
      ((compA (qspSeq (2 * M) (fun _ => 0) θ) : ℂ) +
        (compC (qspSeq (2 * M) (fun _ => 0) θ) : ℂ) * Complex.I)
      (Complex.exp ((h θ : ℂ) * Complex.I))
    rw [Complex.norm_exp_ofReal_mul_I] at htri
    linarith
  · have hε_lt : ε < (1 : ℝ) / 4 := not_le.mp hge
    have hh0 : h 0 = 0 := by
      have h0 := hodd 0 ⟨by linarith [Real.pi_pos], Real.pi_pos⟩
      simp at h0
      linarith
    by_cases hε0 : ε = 0
    · have hC0 : C 0 = 0 := by
        obtain ⟨cs, hcs⟩ := hC
        rw [hcs 0]; simp
      have hAC_eq : ∀ θ : ℝ, ((A θ : ℂ) + (C θ : ℂ) * Complex.I) =
          Complex.exp ((h θ : ℂ) * Complex.I) := fun θ => by
        have h1 := happrox θ
        rw [hε0] at h1
        exact sub_eq_zero.mp (norm_le_zero_iff.mp h1)
      have hA0 : A 0 = 1 := by
        have h1 := hAC_eq 0
        rw [hC0, hh0] at h1
        simp at h1
        exact_mod_cast h1
      have hAC_sq : ∀ θ : ℝ, (A θ) ^ 2 + (C θ) ^ 2 = 1 := fun θ => by
        have h1 : ‖(A θ : ℂ) + (C θ : ℂ) * Complex.I‖ ^ 2 = 1 := by
          rw [hAC_eq θ, Complex.norm_exp_ofReal_mul_I, one_pow]
        rw [Complex.sq_norm, Complex.normSq_apply] at h1
        simpa [sq] using h1
      have hB : IsCosSeries M (fun _ => 0) := qsp_cos_series_const M 0
      have hD : IsSinSeries M (fun _ => 0) := ⟨fun _ => 0, fun _ => by simp⟩
      obtain ⟨φ, hφ⟩ := qsp_synthesis_even M A (fun _ => 0) C (fun _ => 0) hA hB hC hD hA0 rfl
        (fun θ => by simp [hAC_sq θ])
      refine ⟨φ, qsp_conclusions_of_approx (2 * M) φ h ε hε_nonneg (fun θ => ?_)⟩
      have hc := qsp_comp_of_pauli (qspSeq (2 * M) φ θ) (A θ) 0 (C θ) 0 (hφ θ)
      rw [hc.1, hc.2, hAC_eq θ, sub_self, norm_zero]
      linarith
    · have hε_pos : 0 < ε := lt_of_le_of_ne hε_nonneg (Ne.symm hε0)
      obtain ⟨φ, hφ⟩ := qsp_main_case M h hh0 A C hA hC ε hε_pos hε_lt happrox
      exact ⟨φ, qsp_conclusions_of_approx (2 * M) φ h ε hε_nonneg hφ⟩
