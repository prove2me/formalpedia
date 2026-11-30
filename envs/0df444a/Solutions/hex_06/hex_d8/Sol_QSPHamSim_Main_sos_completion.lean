-- Prove2me | solution 1 for QSPHamSim.Main.sos_completion
-- status  : ACCEPTED   (prove)
-- author  : @Helton
-- created : 2026-11-30T05:36:44.62877+00:00
-- url     : https://prove2.me/submissions/c2935f23-e002-470b-9b42-a1fde6fa9995

import Mathlib
import Definitions.hex_b0.hex_5f.Def_QSPHamSim_Main_Setting

set_option autoImplicit false

open QSPHamSim.Main Matrix Complex Finset Polynomial
open scoped Kronecker ComplexConjugate

noncomputable section

open Filter
open scoped Topology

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


-- Evaluate a bounded-degree real polynomial on the unit circle.
private def qsp_polyEval (d : ℕ) : (Fin (d + 1) → ℝ) →ₗ[ℝ] (ℝ → ℂ) :=
  LinearMap.pi fun θ =>
    (Polynomial.aeval (Complex.exp ((θ : ℂ) * I))).toLinearMap.comp (Polynomial.ofFn (d + 1))

private theorem qsp_polyEval_apply (d : ℕ) (v : Fin (d + 1) → ℝ) (θ : ℝ) :
    qsp_polyEval d v θ =
      ((Polynomial.ofFn (d + 1) v).map (algebraMap ℝ ℂ)).eval (Complex.exp ((θ : ℂ) * I)) := by
  change Polynomial.aeval (Complex.exp ((θ : ℂ) * I)) (Polynomial.ofFn (d + 1) v) = _
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]

private theorem qsp_polyEval_injective (d : ℕ) : Function.Injective (qsp_polyEval d) := by
  intro v w hvw
  apply Polynomial.injective_ofFn (d + 1)
  apply Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective
  apply sub_eq_zero.mp
  apply qsp_poly_eq_zero
  intro z hz
  have hz' : Complex.exp ((Complex.arg z : ℂ) * I) = z := by
    simpa only [hz, Complex.ofReal_one, one_mul] using Complex.norm_mul_exp_arg_mul_I z
  rw [Polynomial.eval_sub, ← hz', ← qsp_polyEval_apply, ← qsp_polyEval_apply, hvw, sub_self]

-- Factor P + ε first, then use compactness of the bounded coefficient vectors.
private theorem qsp_fejer_riesz_nonneg (d : ℕ) (Q : Polynomial ℝ) (P : ℝ → ℝ)
    (hdeg : Q.natDegree ≤ 2 * d) (hnonneg : ∀ θ, 0 ≤ P θ)
    (heval : ∀ θ : ℝ, (Q.map (algebraMap ℝ ℂ)).eval (Complex.exp ((θ : ℂ) * I)) =
      Complex.exp (((d : ℕ) : ℂ) * (θ : ℂ) * I) * (P θ : ℂ)) :
    ∃ R : Polynomial ℝ, R.natDegree ≤ d ∧
      ∀ θ : ℝ, ‖(R.map (algebraMap ℝ ℂ)).eval (Complex.exp ((θ : ℂ) * I))‖ ^ 2 = P θ := by
  let ε (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  have hε (k : ℕ) : 0 < ε k := by dsimp [ε]; positivity
  have hb (k : ℕ) : ε k ≤ 1 := by
    dsimp [ε]
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    exact (div_le_iff₀ (show 0 < (k : ℝ) + 1 by linarith)).2 (by linarith)
  have approx (k : ℕ) : ∃ R : Polynomial ℝ, R.natDegree ≤ d ∧
      ∀ θ : ℝ, ‖(R.map (algebraMap ℝ ℂ)).eval (Complex.exp ((θ : ℂ) * I))‖ ^ 2 = P θ + ε k := by
    apply qsp_fejer_riesz_poly d (Q + Polynomial.C (ε k) * Polynomial.X ^ d)
    · apply (Polynomial.natDegree_add_le _ _).trans
      apply max_le hdeg
      exact (Polynomial.natDegree_C_mul_le _ _).trans (by rw [Polynomial.natDegree_X_pow]; omega)
    · intro θ
      exact add_pos_of_nonneg_of_pos (hnonneg θ) (hε k)
    · intro θ
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
        Polynomial.map_X, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, heval, Complex.ofReal_add, Complex.coe_algebraMap]
      rw [← Complex.exp_nat_mul]
      have harg : (d : ℂ) * ((θ : ℂ) * I) = (d : ℂ) * (θ : ℂ) * I := by ring
      rw [harg]
      ring
  choose R hRdeg hR using approx
  let v (k : ℕ) := Polynomial.toFn (d + 1) (R k)
  have hv (k : ℕ) (θ : ℝ) : ‖qsp_polyEval d (v k) θ‖ ^ 2 = P θ + ε k := by
    rw [qsp_polyEval_apply, Polynomial.ofFn_comp_toFn_eq_id_of_natDegree_lt
      (Nat.lt_succ_of_le (hRdeg k))]
    exact hR k θ
  let box := Set.pi Set.univ (fun θ : ℝ => Metric.closedBall (0 : ℂ) (P θ + 2))
  have hcompact : IsCompact ((qsp_polyEval d) ⁻¹' box) :=
    (LinearMap.isClosedEmbedding_of_injective
      (LinearMap.ker_eq_bot.mpr (qsp_polyEval_injective d))).isCompact_preimage
        (isCompact_univ_pi fun _ => isCompact_closedBall _ _)
  have hmem (k : ℕ) : v k ∈ (qsp_polyEval d) ⁻¹' box := by
    intro θ _
    rw [Metric.mem_closedBall, dist_zero_right]
    nlinarith only [hv k θ, hb k, sq_nonneg (‖qsp_polyEval d (v k) θ‖ - 1 / 2)]
  obtain ⟨w, _, φ, hφ, hw⟩ := hcompact.tendsto_subseq hmem
  refine ⟨Polynomial.ofFn (d + 1) w,
    Nat.le_of_lt_succ (Polynomial.ofFn_natDegree_lt (by omega) w), fun θ => ?_⟩
  rw [← qsp_polyEval_apply]
  have hleft := ((tendsto_pi_nhds.mp
    ((qsp_polyEval d).continuous_of_finiteDimensional.continuousAt.tendsto.comp hw)) θ).norm.pow 2
  have hεlim : Tendsto ε atTop (𝓝 0) := by
    simpa [ε, add_comm] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hright : Tendsto (fun k => P θ + ε (φ k)) atTop (𝓝 (P θ)) := by
    simpa only [add_zero, Function.comp_def] using (hεlim.comp hφ.tendsto_atTop).const_add (P θ)
  exact tendsto_nhds_unique (by simpa only [Function.comp_def, hv] using hleft) hright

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
    (hunit : ∀ θ : ℝ, (A₁ θ) ^ 2 + (C₁ θ) ^ 2 ≤ 1) :
    ∃ B D : ℝ → ℝ, IsCosSeries M B ∧ IsSinSeries M D ∧
      ∀ θ : ℝ, (B θ) ^ 2 + (D θ) ^ 2 = 1 - (A₁ θ) ^ 2 - (C₁ θ) ^ 2 := by
  let P : ℝ → ℝ := fun θ => 1 - (A₁ θ) ^ 2 - (C₁ θ) ^ 2
  have hPpos : ∀ θ : ℝ, 0 ≤ P θ := fun θ => by dsimp only [P]; linarith [hunit θ]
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
  obtain ⟨R, hRdeg, hRval⟩ := qsp_fejer_riesz_nonneg L Q P hQdeg hPpos hQeval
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


theorem solution (M : ℕ) (A₁ C₁ : ℝ → ℝ)
    (hA : IsCosSeries M A₁) (hC : IsSinSeries M C₁)
    (hunit : ∀ θ : ℝ, A₁ θ ^ 2 + C₁ θ ^ 2 ≤ 1) :
    ∃ B D : ℝ → ℝ, IsCosSeries M B ∧ IsSinSeries M D ∧
      (∀ θ : ℝ, A₁ θ ^ 2 + B θ ^ 2 + C₁ θ ^ 2 + D θ ^ 2 = 1) ∧
      A₁ 0 ^ 2 + B 0 ^ 2 = 1 ∧
      (∀ δ : ℝ, Real.cos δ = A₁ 0 → |B 0| = |Real.sin δ|) := by
  obtain ⟨B, D, hB, hD, hBD⟩ := qsp_fejer_riesz_BD M A₁ C₁ hA hC hunit
  have hC0 : C₁ 0 = 0 := by obtain ⟨c, hc⟩ := hC; rw [hc 0]; simp
  have hD0 : D 0 = 0 := by obtain ⟨d, hd⟩ := hD; rw [hd 0]; simp
  have hAB0 : A₁ 0 ^ 2 + B 0 ^ 2 = 1 := by
    have hz := hBD 0
    rw [hC0, hD0] at hz
    linarith
  refine ⟨B, D, hB, hD, fun θ => by linarith [hBD θ], hAB0, fun δ hδ => ?_⟩
  have hs : B 0 ^ 2 = Real.sin δ ^ 2 := by
    linarith only [hAB0, hδ ▸ Real.sin_sq_add_cos_sq δ]
  exact (sq_eq_sq_iff_abs_eq_abs _ _).mp hs
