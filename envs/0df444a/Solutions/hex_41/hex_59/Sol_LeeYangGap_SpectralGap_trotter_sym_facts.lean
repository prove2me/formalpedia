-- Prove2me | solution 1 for LeeYangGap.SpectralGap.trotter_sym_facts
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:24:16.178302+00:00
-- url     : https://prove2.me/submissions/00785a4c-c3e3-4424-8e2d-4d4cb1728ed8

import Mathlib
import Theorems.hex_10.hex_1e.Thm_LeeYangGap_SpectralGap_bond_basic
import Theorems.hex_62.hex_8e.Thm_LeeYangGap_SpectralGap_field_basic
open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexOrder
set_option autoImplicit false
noncomputable section
open LeeYangGap.SpectralGap

namespace TSFacts

section generic
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem norm_one_le' : ‖(1 : Matrix ι ι ℂ)‖ ≤ 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self (1 : Matrix ι ι ℂ)
  rw [Matrix.conjTranspose_one, Matrix.one_mul] at h
  nlinarith [norm_nonneg (1 : Matrix ι ι ℂ)]

theorem exp_rem (x : Matrix ι ι ℂ) :
    ‖mexp x - 1 - x‖ ≤ Real.exp ‖x‖ - 1 - ‖x‖ := by
  have hs := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) x
  have hr := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (‖x‖)
  rw [← Real.exp_eq_exp_ℝ] at hr
  have hs2 := (hasSum_nat_add_iff' 2).mpr hs
  have hr2 := (hasSum_nat_add_iff' 2).mpr hr
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one,
    Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, one_smul, zero_add] at hs2 hr2
  have key := hs2.norm_le_of_bounded hr2 (fun k => by
    rw [norm_smul, smul_eq_mul]
    gcongr
    · simp
    · exact norm_pow_le' x (by omega))
  have e : mexp x - 1 - x = NormedSpace.exp x - (1 + x) := by unfold mexp; abel
  rw [e]; linarith [key]

theorem norm_exp_le' (x : Matrix ι ι ℂ) : ‖mexp x‖ ≤ Real.exp ‖x‖ := by
  have h := exp_rem x
  have h1 := norm_one_le' (ι := ι)
  calc ‖mexp x‖ = ‖(mexp x - 1 - x) + 1 + x‖ := by congr 1; abel
    _ ≤ ‖mexp x - 1 - x‖ + ‖(1 : Matrix ι ι ℂ)‖ + ‖x‖ := norm_add₃_le
    _ ≤ _ := by linarith

/-- E(x) = e^x - 1 - x -/
theorem prod_exp_lin (Bs : List (Matrix ι ι ℂ)) :
    ‖(Bs.map mexp).prod - 1 - Bs.sum‖ ≤
        Real.exp (Bs.map (fun B => ‖B‖)).sum - 1 - (Bs.map (fun B => ‖B‖)).sum ∧
      ‖(Bs.map mexp).prod‖ ≤ Real.exp (Bs.map (fun B => ‖B‖)).sum := by
  induction Bs with
  | nil => simp [norm_one_le']
  | cons B Bs ih =>
    obtain ⟨ih1, ih2⟩ := ih
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    set X := mexp B
    set Y := (Bs.map mexp).prod
    set v := Bs.sum
    set s := ‖B‖
    set t := (Bs.map (fun B => ‖B‖)).sum
    have hX := exp_rem B
    have hXn := norm_exp_le' B
    have hv : ‖v‖ ≤ t := by
      simp only [v, t]
      clear ih1 ih2 hX hXn X Y
      induction Bs with
      | nil => simp
      | cons C Cs ihc =>
        simp only [List.sum_cons, List.map_cons]
        exact (norm_add_le _ _).trans (by linarith)
    have hs0 : 0 ≤ s := norm_nonneg _
    have ht0 : 0 ≤ t := (norm_nonneg _).trans hv
    have hY1 : ‖Y - 1‖ ≤ Real.exp t - 1 := by
      calc ‖Y - 1‖ = ‖(Y - 1 - v) + v‖ := by congr 1; abel
        _ ≤ ‖Y - 1 - v‖ + ‖v‖ := norm_add_le _ _
        _ ≤ _ := by linarith
    have het := Real.exp_pos t
    have hes := Real.exp_pos s
    constructor
    · calc ‖X * Y - 1 - (B + v)‖ = ‖(X - 1 - B) * Y + (Y - 1 - v) + B * (Y - 1)‖ := by
            congr 1; noncomm_ring
        _ ≤ ‖(X - 1 - B) * Y‖ + ‖Y - 1 - v‖ + ‖B * (Y - 1)‖ := norm_add₃_le
        _ ≤ ‖X - 1 - B‖ * ‖Y‖ + ‖Y - 1 - v‖ + ‖B‖ * ‖Y - 1‖ := by
            gcongr <;> exact norm_mul_le _ _
        _ ≤ (Real.exp s - 1 - s) * Real.exp t + (Real.exp t - 1 - t) + s * (Real.exp t - 1) := by
            gcongr
            · linarith [Real.add_one_le_exp s]
        _ = Real.exp (s + t) - 1 - (s + t) := by rw [Real.exp_add]; ring
    · calc ‖X * Y‖ ≤ ‖X‖ * ‖Y‖ := norm_mul_le _ _
        _ ≤ Real.exp s * Real.exp t := by gcongr
        _ = Real.exp (s + t) := (Real.exp_add s t).symm

theorem psd_gram (K Kinv : Matrix ι ι ℂ) (hinv : Kinv * K = 1) (c : ℝ) (hc : 0 < c)
    (hK : ‖Kinv‖ ≤ c) : (Kᴴ * K - (((c ^ 2)⁻¹ : ℝ) : ℂ) • 1).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · refine Matrix.IsHermitian.sub (Matrix.isHermitian_conjTranspose_mul_self K) ?_
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal]
  · intro x
    set v := K *ᵥ x
    have hxv : x = Kinv *ᵥ v := by
      simp only [v, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
    have hsq : ∀ w : ι → ℂ, star w ⬝ᵥ w =
        ((‖(EuclideanSpace.equiv ι ℂ).symm w‖ ^ 2 : ℝ) : ℂ) := by
      intro w
      rw [EuclideanSpace.norm_sq_eq]
      simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum, Complex.ofReal_pow]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Complex.star_def, Complex.conj_mul']
      rfl
    have hnorm := Matrix.l2_opNorm_mulVec Kinv ((EuclideanSpace.equiv ι ℂ).symm v)
    have hxnorm : ‖(EuclideanSpace.equiv ι ℂ).symm x‖ ≤
        c * ‖(EuclideanSpace.equiv ι ℂ).symm v‖ := by
      calc ‖(EuclideanSpace.equiv ι ℂ).symm x‖ = ‖(EuclideanSpace.equiv ι ℂ).symm (Kinv *ᵥ v)‖ := by
            rw [← hxv]
        _ ≤ ‖Kinv‖ * ‖(EuclideanSpace.equiv ι ℂ).symm v‖ := by
            simpa using hnorm
        _ ≤ c * ‖(EuclideanSpace.equiv ι ℂ).symm v‖ := by gcongr
    have hexp : star x ⬝ᵥ ((Kᴴ * K - (((c ^ 2)⁻¹ : ℝ) : ℂ) • 1) *ᵥ x) =
        star v ⬝ᵥ v - (((c ^ 2)⁻¹ : ℝ) : ℂ) * (star x ⬝ᵥ x) := by
      rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.star_mulVec]
    rw [hexp, hsq, hsq, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.zero_le_real]
    set a := ‖(EuclideanSpace.equiv ι ℂ).symm x‖
    set b := ‖(EuclideanSpace.equiv ι ℂ).symm v‖
    have ha : 0 ≤ a := norm_nonneg _
    have : a ^ 2 ≤ c ^ 2 * b ^ 2 := by nlinarith
    have hc2 : 0 < c ^ 2 := by positivity
    rw [sub_nonneg, inv_mul_le_iff₀ hc2]
    linarith

end generic

section specific

theorem pZ_star (a : Fin 2) : star (DrezetGHZ.pauliZ a a) = DrezetGHZ.pauliZ a a := by
  fin_cases a <;> simp [DrezetGHZ.pauliZ]

theorem pZ_sq (a : Fin 2) : star (DrezetGHZ.pauliZ a a) * DrezetGHZ.pauliZ a a = 1 := by
  fin_cases a <;> simp [DrezetGHZ.pauliZ]

theorem pZ_off (a b : Fin 2) (hab : a ≠ b) : DrezetGHZ.pauliZ a b = 0 := by
  fin_cases a <;> fin_cases b <;> simp_all [DrezetGHZ.pauliZ]

theorem Z_diag {n : ℕ} (i : Fin n) :
    (Z i : QOp n) = Matrix.diagonal (fun x => DrezetGHZ.pauliZ (x i) (x i)) := by
  ext x y
  simp only [Z, atSite, Matrix.diagonal_apply]
  by_cases hxy : x = y
  · subst hxy
    simp
  · rw [if_neg hxy]
    obtain ⟨j, hj⟩ : ∃ j, x j ≠ y j := by
      by_contra hc; push Not at hc; exact hxy (funext hc)
    by_cases hji : j = i
    · subst hji
      simp [pZ_off _ _ hj]
    · rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hji, hj]), mul_zero]

theorem Z_herm {n : ℕ} (i : Fin n) : (Z i : QOp n).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [Z_diag, Matrix.diagonal_conjTranspose]
  congr 1; funext x; exact pZ_star _

theorem Z_norm_le {n : ℕ} (i : Fin n) : ‖(Z i : QOp n)‖ ≤ 1 := by
  have hZZ : (Z i : QOp n)ᴴ * Z i = 1 := by
    rw [Z_diag, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext x; exact pZ_sq _
  have h := Matrix.l2_opNorm_conjTranspose_mul_self (Z i : QOp n)
  rw [hZZ] at h
  have := norm_one_le' (ι := Config n)
  nlinarith [norm_nonneg (Z i : QOp n)]

theorem F_herm (n : ℕ) : (fieldSum n).IsHermitian := by
  unfold Matrix.IsHermitian fieldSum
  rw [Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl (fun i _ => Z_herm i)

theorem F_norm (n : ℕ) : ‖fieldSum n‖ ≤ n := by
  unfold fieldSum
  calc ‖∑ i : Fin n, (Z i : QOp n)‖ ≤ ∑ i : Fin n, ‖(Z i : QOp n)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum (fun i _ => Z_norm_le i)
    _ = n := by simp

theorem herm_rsmul {ι : Type*} [Fintype ι] [DecidableEq ι] (r : ℝ) (A : Matrix ι ι ℂ)
    (hA : A.IsHermitian) : ((r : ℂ) • A).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_smul, hA, Complex.star_def, Complex.conj_ofReal]

theorem exp_herm {ι : Type*} [Fintype ι] [DecidableEq ι] (r : ℝ) (A : Matrix ι ι ℂ)
    (hA : A.IsHermitian) : (mexp ((r : ℂ) • A)).IsHermitian :=
  Matrix.IsHermitian.exp (herm_rsmul r A hA)

theorem exp_inv {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) :
    mexp (-A) * mexp A = 1 := by
  unfold mexp
  rw [← Matrix.exp_add_of_commute _ _ (Commute.neg_left (Commute.refl A)), neg_add_cancel,
    NormedSpace.exp_zero]

theorem rev_prod_inv {ι : Type*} [Fintype ι] [DecidableEq ι] {α : Type*} (l : List α)
    (f g : α → Matrix ι ι ℂ) (hfg : ∀ a, g a * f a = 1) :
    (l.reverse.map g).prod * (l.map f).prod = 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.reverse_cons, List.map_append, List.prod_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, Matrix.mul_one]
    calc (l.reverse.map g).prod * g a * (f a * (l.map f).prod)
        = (l.reverse.map g).prod * (g a * f a) * (l.map f).prod := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hfg, Matrix.mul_one, ih]

theorem Eg_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Real.exp a - 1 - a ≤ Real.exp b - 1 - b := by
  have h1 : Real.exp b = Real.exp a * Real.exp (b - a) := by rw [← Real.exp_add]; ring_nf
  have h2 := Real.add_one_le_exp (b - a)
  have h3 : 1 ≤ Real.exp a := Real.one_le_exp ha
  nlinarith

theorem Eg_sq {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1) : Real.exp x - 1 - x ≤ x ^ 2 := by
  have := Real.abs_exp_sub_one_sub_id_le (x := x) (by rw [abs_of_nonneg hx0]; exact hx)
  exact (le_abs_self _).trans this

theorem bond_norm_sum {n : ℕ} (ε : ℝ) (hε : 0 < ε) (c : ℂ) (hc : ‖c‖ = ε / 2) (B : System n)
    (hLY : IsLeeYang B) :
    (B.map (fun b => ‖c • bondHamiltonian b‖)).sum ≤ ε / 2 * (3 * weight B) := by
  unfold weight
  induction B with
  | nil => simp
  | cons b B ih =>
    have hb : b.Admissible := hLY b (by simp)
    have hB : IsLeeYang B := fun b' hb' => hLY b' (by simp [hb'])
    simp only [List.map_cons, List.sum_cons]
    have h1 : ‖c • bondHamiltonian b‖ ≤ ε / 2 * (3 * b.wz) := by
      rw [norm_smul, hc]
      exact mul_le_mul_of_nonneg_left ((bond_basic b).2 hb).2 (by linarith)
    have := ih hB
    linarith

theorem ham_sum {n : ℕ} (c : ℂ) (B : System n) :
    (B.map (fun b => c • bondHamiltonian b)).sum = c • hamiltonian B := by
  unfold hamiltonian
  induction B with
  | nil => simp
  | cons b B ih => simp [ih, smul_add]

end specific

end TSFacts

open TSFacts in
theorem solution {n : ℕ} (B : System n) (hLY : IsLeeYang B) (h : ℝ) (hh : 0 ≤ h)
    (ε : ℝ) (hε : 0 < ε) (hεΓ : ε * gamma B h ≤ 1 / 2) :
    (trotterSym B h ε).IsHermitian ∧
    (trotterSym B h ε - (Real.exp (-(ε * gamma B h)) : ℂ) • 1).PosSemidef ∧
    (mexp ((-ε : ℂ) • fieldHamiltonian B h) - (Real.exp (-(ε * gamma B h)) : ℂ) • 1).PosSemidef ∧
    ‖trotterSym B h ε - mexp ((-ε : ℂ) • fieldHamiltonian B h)‖ ≤ 2 * ε ^ 2 * (gamma B h) ^ 2 := by
  set F := fieldSum n with hF
  set H := fieldHamiltonian B h with hH
  set Γ := gamma B h with hΓ
  obtain ⟨hHherm, hrest⟩ := field_basic B h
  obtain ⟨hW, hHn⟩ := hrest hLY
  have hHnorm := hHn hh
  have hWnn : 0 ≤ weight B := hW
  have hΓnn : 0 ≤ Γ := by rw [hΓ, gamma]; positivity
  have hFn := F_norm n
  -- generators
  set a : ℂ := (ε * h / 2 : ℂ) with ha
  have ha_norm : ‖a‖ = ε * h / 2 := by
    rw [ha]
    have : ((ε : ℂ) * h / 2) = ((ε * h / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  set c0 : ℂ := (-ε / 2 : ℂ) with hc0
  have hc0n : ‖c0‖ = ε / 2 := by
    rw [hc0]
    have : (-(ε : ℂ) / 2) = ((-ε / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]; ring
  set g0 : Bond n → QOp n := fun b => c0 • bondHamiltonian b with hg0
  set f : Bond n → QOp n := fun b => mexp (g0 b) with hf
  have hfH : ∀ b, (f b)ᴴ = f b := by
    intro b
    have : g0 b = ((-ε / 2 : ℝ) : ℂ) • bondHamiltonian b := by
      simp only [hg0, hc0]; push_cast; ring_nf
    simp only [hf]; rw [this]
    exact exp_herm _ _ (bond_basic b).1
  set E := mexp (a • F) with hE
  have hEH : Eᴴ = E := by
    have : a • F = ((ε * h / 2 : ℝ) : ℂ) • F := by rw [ha]; push_cast; ring_nf
    rw [hE, this]; exact exp_herm _ _ (F_herm n)
  set L := layerL B ε with hL
  have hLf : L = (B.map f).prod := by
    rw [hL, layerL]
  have hLH : Lᴴ = (B.reverse.map f).prod := by
    rw [hLf, Matrix.conjTranspose_list_prod, List.map_map, List.map_reverse]
    congr 2
    exact List.map_congr_left (fun b _ => hfH b)
  -- R as a product of exponentials
  set BsR : List (QOp n) := [a • F] ++ B.reverse.map g0 ++ B.map g0 ++ [a • F] with hBsR
  have hRprod : trotterSym B h ε = (BsR.map mexp).prod := by
    rw [trotterSym, ← hL, hLH, hLf]
    simp only [hBsR, List.map_append, List.prod_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, Matrix.mul_one, List.map_map]
    simp only [Matrix.mul_assoc]
    rfl
  have hsumR : BsR.sum = (-ε : ℂ) • H := by
    simp only [hBsR, List.sum_append, List.sum_cons, List.sum_nil, add_zero, List.map_reverse,
      List.sum_reverse]
    rw [show (B.map g0) = B.map (fun b => c0 • bondHamiltonian b) from rfl, ham_sum, hH,
      fieldHamiltonian, ha, hc0]
    module
  have hnormR : (BsR.map (fun B => ‖B‖)).sum ≤ ε * Γ := by
    simp only [hBsR, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, List.map_reverse, List.sum_reverse, List.map_map]
    have h1 := bond_norm_sum ε hε c0 hc0n B hLY
    have h2 : ‖a • F‖ ≤ ε * h / 2 * n := by
      rw [norm_smul, ha_norm]; exact mul_le_mul_of_nonneg_left hFn (by positivity)
    have h3 : (B.map ((fun B => ‖B‖) ∘ g0)).sum = (B.map (fun b => ‖c0 • bondHamiltonian b‖)).sum :=
      rfl
    rw [h3, hΓ, gamma]
    nlinarith
  -- T
  set BsT : List (QOp n) := [(-ε : ℂ) • H] with hBsT
  have hTprod : mexp ((-ε : ℂ) • H) = (BsT.map mexp).prod := by simp [hBsT]
  have hnormT : (BsT.map (fun B => ‖B‖)).sum ≤ ε * Γ := by
    simp only [hBsT, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [norm_smul]
    have : ‖(-ε : ℂ)‖ = ε := by
      rw [show (-(ε : ℂ)) = ((-ε : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_eq_abs,
        abs_of_neg (by linarith)]; ring
    rw [this]; exact mul_le_mul_of_nonneg_left hHnorm hε.le
  have hsumT : BsT.sum = (-ε : ℂ) • H := by simp [hBsT]
  have hεΓ0 : 0 ≤ ε * Γ := by positivity
  -- inverse factors for PSD bounds
  have hLinv : ((B.reverse.map (fun b => mexp (-(g0 b)))).prod) * L = 1 := by
    rw [hLf]; exact rev_prod_inv B f (fun b => mexp (-(g0 b))) (fun b => exp_inv (g0 b))
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Hermitian
    have : trotterSym B h ε = (L * E)ᴴ * (L * E) := by
      rw [trotterSym, ← hL, ← hE, Matrix.conjTranspose_mul, hEH]; simp only [Matrix.mul_assoc]
    rw [this]; exact Matrix.isHermitian_conjTranspose_mul_self _
  · -- R ⪰ e^{-εΓ}
    have hR : trotterSym B h ε = (L * E)ᴴ * (L * E) := by
      rw [trotterSym, ← hL, ← hE, Matrix.conjTranspose_mul, hEH]; simp only [Matrix.mul_assoc]
    set Kinv := mexp (-(a • F)) * (B.reverse.map (fun b => mexp (-(g0 b)))).prod with hKinv
    have hKK : Kinv * (L * E) = 1 := by
      calc Kinv * (L * E) = mexp (-(a • F)) * (((B.reverse.map (fun b => mexp (-(g0 b)))).prod) * L) * E := by
            simp only [hKinv, Matrix.mul_assoc]
        _ = 1 := by rw [hLinv, Matrix.mul_one, hE, exp_inv]
    have hKn : ‖Kinv‖ ≤ Real.exp (ε * Γ / 2) := by
      have hlist : Kinv = (((-(a • F)) :: B.reverse.map (fun b => -(g0 b))).map mexp).prod := by
        simp [hKinv, List.map_map]; rfl
      rw [hlist]
      refine (prod_exp_lin _).2.trans (Real.exp_le_exp.mpr ?_)
      simp only [List.map_cons, List.sum_cons, List.map_reverse, List.sum_reverse, List.map_map,
        Function.comp_def, norm_neg]
      have h1 := bond_norm_sum ε hε c0 hc0n B hLY
      have h2 : ‖a • F‖ ≤ ε * h / 2 * n := by
        rw [norm_smul, ha_norm]; exact mul_le_mul_of_nonneg_left hFn (by positivity)
      rw [hΓ, gamma]
      nlinarith
    have := psd_gram (L * E) Kinv hKK (Real.exp (ε * Γ / 2)) (Real.exp_pos _) hKn
    rw [hR]
    convert this using 4
    rw [← Real.exp_nat_mul, ← Real.exp_neg]; push_cast; ring_nf
  · -- T ⪰ e^{-εΓ}
    set K := mexp (((-ε / 2 : ℝ) : ℂ) • H) with hK
    have hKH : Kᴴ = K := exp_herm _ _ hHherm
    have hT : mexp ((-ε : ℂ) • H) = Kᴴ * K := by
      rw [hKH, hK, mexp, mexp, ← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul]
      congr 2; push_cast; ring
    set Kinv := mexp (-(((-ε / 2 : ℝ) : ℂ) • H)) with hKinv
    have hKK : Kinv * K = 1 := exp_inv _
    have hKn : ‖Kinv‖ ≤ Real.exp (ε * Γ / 2) := by
      refine (norm_exp_le' _).trans (Real.exp_le_exp.mpr ?_)
      rw [norm_neg, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
      nlinarith
    have := psd_gram K Kinv hKK (Real.exp (ε * Γ / 2)) (Real.exp_pos _) hKn
    rw [hT]
    convert this using 4
    rw [← Real.exp_nat_mul, ← Real.exp_neg]; push_cast; ring_nf
  · -- norm bound
    obtain ⟨hR1, -⟩ := prod_exp_lin BsR
    obtain ⟨hT1, -⟩ := prod_exp_lin BsT
    rw [← hRprod, hsumR] at hR1
    rw [← hTprod, hsumT] at hT1
    have hσR0 : 0 ≤ (BsR.map (fun B => ‖B‖)).sum :=
      List.sum_nonneg (fun x hx => by obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx; exact norm_nonneg _)
    have hσT0 : 0 ≤ (BsT.map (fun B => ‖B‖)).sum :=
      List.sum_nonneg (fun x hx => by obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx; exact norm_nonneg _)
    have eR := Eg_mono hσR0 hnormR
    have eT := Eg_mono hσT0 hnormT
    have esq := Eg_sq hεΓ0 (by linarith)
    calc ‖trotterSym B h ε - mexp ((-ε : ℂ) • H)‖
        = ‖(trotterSym B h ε - 1 - (-ε : ℂ) • H) - (mexp ((-ε : ℂ) • H) - 1 - (-ε : ℂ) • H)‖ := by
          congr 1; abel
      _ ≤ ‖trotterSym B h ε - 1 - (-ε : ℂ) • H‖ + ‖mexp ((-ε : ℂ) • H) - 1 - (-ε : ℂ) • H‖ :=
          norm_sub_le _ _
      _ ≤ 2 * (ε * Γ) ^ 2 := by linarith
      _ = 2 * ε ^ 2 * Γ ^ 2 := by ring
