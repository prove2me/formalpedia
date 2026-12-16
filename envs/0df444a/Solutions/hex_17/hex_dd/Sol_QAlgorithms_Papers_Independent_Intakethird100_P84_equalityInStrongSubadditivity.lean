-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P84.equalityInStrongSubadditivity
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-16T20:29:11.109856+00:00
-- url     : https://prove2.me/submissions/394fe048-2784-4133-a9a5-e756180bb472

import Theorems.hex_b1.hex_7d.Thm_QAlgorithms_Papers_Independent_Intakethird100_P84_equalityInMonotonicity

noncomputable section
open scoped Matrix ComplexOrder ComplexConjugate Kronecker
open Matrix QAlgorithms
open QAlgorithms.Papers.Independent.Intakethird100.P84
open QAlgorithms.Papers.Independent.Dependency50.P21
open QAlgorithms.Papers.Independent.Renew46.P35 (traceAdjoint)
attribute [local instance] Classical.propDecidable Classical.decEq
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false

namespace PetzSSA
variable {A B W K : Type*} [Fintype A] [Fintype B] [Fintype W] [Fintype K]
local notation "M" X => Matrix X X ℂ

-- Evaluate spectral functions using any unitary diagonalization.
private lemma eval_diag {X U : M A} (hX : X.IsHermitian)
    (u : U * Uᴴ = 1) (d : A → ℝ)
    (hd : X * U = U * diagonal (fun i => (d i : ℂ))) (f : ℝ → ℂ) :
    spectralFunction f X = U * diagonal (fun i => f (d i)) * Uᴴ := by
  let V : M A := hX.eigenvectorUnitary
  have v : V * Vᴴ = 1 := Unitary.coe_mul_star_self hX.eigenvectorUnitary
  have v' : Vᴴ * V = 1 := Unitary.coe_star_mul_self hX.eigenvectorUnitary
  have hx : X = V * diagonal (fun i => (hX.eigenvalues i : ℂ)) * Vᴴ := hX.spectral_theorem
  have hv : Vᴴ * X = diagonal (fun i => (hX.eigenvalues i : ℂ)) * Vᴴ := by
    conv => lhs; rw [hx]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, v', Matrix.one_mul]
  have h : diagonal (fun i => (hX.eigenvalues i : ℂ)) * (Vᴴ * U) =
      (Vᴴ * U) * diagonal (fun i => (d i : ℂ)) := by
    rw [← Matrix.mul_assoc, ← hv, Matrix.mul_assoc, hd, Matrix.mul_assoc]
  have hf : diagonal (fun i => f (hX.eigenvalues i)) * (Vᴴ * U) =
      (Vᴴ * U) * diagonal (fun i => f (d i)) := by
    ext i j
    have hij := congrArg (fun T : M A => T i j) h
    simp only [diagonal_mul, mul_diagonal] at hij ⊢
    by_cases z : (Vᴴ * U) i j = 0
    · simp [z]
    rw [mul_comm] at hij
    rw [Complex.ofReal_injective (mul_left_cancel₀ z hij), mul_comm]
  unfold spectralFunction
  rw [dif_pos hX]
  change V * _ * Vᴴ = _
  calc
    _ = V * (diagonal (fun i => f (hX.eigenvalues i)) * (Vᴴ * U)) * Uᴴ := by
      simp only [Matrix.mul_assoc, u, Matrix.mul_one]
    _ = _ := by rw [hf, ← Matrix.mul_assoc, ← Matrix.mul_assoc, v, Matrix.one_mul]

private lemma cf {X : M A} (h : X.IsHermitian) (f : ℝ → ℝ) :
    cfc f X = spectralFunction (fun x => (f x : ℂ)) X := by
  rw [h.cfc_eq, spectralFunction, dif_pos h]
  rfl

-- Tensor with the identity, allowing an arbitrary reassociation of registers.
private def liftK (e : W ≃ A × K) (X : M A) : M W :=
  (X ⊗ₖ (1 : M K)).submatrix e e

private lemma lift_mul (e : W ≃ A × K) (X Y : M A) :
    liftK e (X * Y) = liftK e X * liftK e Y := by
  simp only [liftK, submatrix_mul_equiv, ← mul_kronecker_mul, Matrix.one_mul]

private lemma lift_one (e : W ≃ A × K) : liftK e 1 = 1 := by
  simp [liftK]

private lemma lift_star (e : W ≃ A × K) (X : M A) :
    liftK e Xᴴ = (liftK e X)ᴴ := by
  simp [liftK, conjTranspose_kronecker, conjTranspose_submatrix]

private lemma lift_diag (e : W ≃ A × K) (d : A → ℂ) :
    liftK e (diagonal d) = diagonal (fun i => d (e i).1) := by
  ext i j
  by_cases hij : i = j
  · subst j; simp [liftK, kroneckerMap_apply]
  have hne : ¬ ((e i).1 = (e j).1 ∧ (e i).2 = (e j).2) :=
    fun h => hij (e.injective (Prod.ext h.1 h.2))
  simp [liftK, kroneckerMap_apply, one_apply, diagonal_apply, hij, mul_ite,
    ← ite_and]
  exact fun h₂ h₁ => (hne ⟨h₁, h₂⟩).elim

private lemma lift_scale (e : W ≃ A × K) (z : ℂ) (X : M A) :
    liftK e (z • X) = z • liftK e X := by
  ext i j
  simp [liftK, kroneckerMap_apply, mul_assoc]

private lemma lift_pd (e : W ≃ A × K) {X : M A} (h : X.PosDef) :
    (liftK e X).PosDef := (h.kronecker PosDef.one).submatrix e.injective

private lemma spectral_lift (e : W ≃ A × K) {X : M A} (h : X.PosDef)
    {a : ℝ} (ha : 0 < a) (f : ℝ → ℂ) :
    spectralFunction f ((a : ℂ) • liftK e X) =
      liftK e (spectralFunction (fun x => f (a*x)) X) := by
  let U : M A := h.1.eigenvectorUnitary
  let d := h.1.eigenvalues
  have u : U * Uᴴ = 1 := Unitary.coe_mul_star_self h.1.eigenvectorUnitary
  have u' : Uᴴ * U = 1 := Unitary.coe_star_mul_self h.1.eigenvectorUnitary
  have hx : X = U * diagonal (fun i => (d i : ℂ)) * Uᴴ := h.1.spectral_theorem
  have he : X * U = U * diagonal (fun i => (d i : ℂ)) := by
    rw [hx, Matrix.mul_assoc, u', Matrix.mul_one]
  have hp := (lift_pd e h).smul (show (0 : ℂ) < (a : ℂ) by positivity)
  have hu : liftK e U * (liftK e U)ᴴ = 1 := by
    rw [← lift_star, ← lift_mul, u, lift_one]
  have hdiag : (a : ℂ) • liftK e X * liftK e U =
      liftK e U * diagonal (fun i => ((a * d (e i).1 : ℝ) : ℂ)) := by
    rw [smul_mul_assoc, ← lift_mul, he, lift_mul, lift_diag, ← mul_smul_comm]
    congr 1
    ext i j
    simp [diagonal_apply, mul_ite]
  rw [eval_diag hp.1 hu (fun i => a * d (e i).1) hdiag, eval_diag h.1 u d he,
    lift_mul, lift_mul, lift_diag, lift_star]

private lemma log_lift (e : W ≃ A × K) {X : M A} (h : X.PosDef)
    {a : ℝ} (ha : 0 < a) :
    cfc Real.log ((a : ℂ) • liftK e X) =
      (Real.log a : ℂ) • (1 : M W) + liftK e (cfc Real.log X) := by
  have hp := (lift_pd e h).smul (show (0 : ℂ) < (a : ℂ) by positivity)
  rw [cf hp.1, spectral_lift e h ha, cf h.1]
  let U : M A := h.1.eigenvectorUnitary
  have u : U * Uᴴ = 1 := Unitary.coe_mul_star_self h.1.eigenvectorUnitary
  have hd : diagonal (fun i => (Real.log (a * h.1.eigenvalues i) : ℂ)) =
      (Real.log a : ℂ) • (1 : M A) + diagonal (fun i => (Real.log (h.1.eigenvalues i) : ℂ)) := by
    ext i j
    by_cases hij : i = j
    · subst j; simp [Real.log_mul ha.ne' (h.eigenvalues_pos i).ne']
    simp [one_apply, hij]
  have hadd (X Y : M A) : liftK e (X + Y) = liftK e X + liftK e Y := by
    ext i j; simp [liftK, kroneckerMap_apply, add_mul]
  simp only [spectralFunction, dif_pos h.1, hd, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, show (h.1.eigenvectorUnitary : M A) *
      (h.1.eigenvectorUnitary : M A)ᴴ = 1 from u, hadd, lift_scale, lift_one]

private lemma power_lift (e : W ≃ A × K) {X : M A} (h : X.PosDef)
    {a : ℝ} (ha : 0 < a) (t : ℝ) :
    imaginaryPower ((a : ℂ) • liftK e X) t =
      imaginaryScalar t a • liftK e (imaginaryPower X t) := by
  have hm (x : ℝ) : imaginaryScalar t (a*x) = imaginaryScalar t a * imaginaryScalar t x := by
    by_cases hx : x = 0
    · simp [hx, imaginaryScalar]
    simp [imaginaryScalar, ha.ne', hx, Real.log_mul ha.ne' hx, mul_add, add_mul,
      Complex.exp_add]
  unfold imaginaryPower
  rw [spectral_lift e h ha, ← lift_scale]
  congr 1
  simp only [spectralFunction, dif_pos h.1, hm]
  rw [← Matrix.smul_mul, ← Matrix.mul_smul]
  congr 2
  ext i j
  simp [diagonal_apply, mul_ite]

-- Partial trace over the last register after reindexing by e.
private def red (e : W ≃ A × K) (X : M W) : M A :=
  fun i j => ∑ k, X (e.symm (i,k)) (e.symm (j,k))

private lemma red_pd [Nonempty K] (e : W ≃ A × K) {X : M W} (h : X.PosDef) :
    (red e X).PosDef := by
  have eq : red e X = ∑ k : K, X.submatrix (fun i => e.symm (i,k))
      (fun i => e.symm (i,k)) := by
    ext i j; simp [red, Matrix.sum_apply]
  rw [eq]
  exact posDef_sum Finset.univ_nonempty fun k _ =>
    h.submatrix fun i j hij => congrArg Prod.fst (e.symm.injective hij)

private lemma red_trace (e : W ≃ A × K) (X : M W) : (red e X).trace = X.trace := by
  rw [Matrix.trace, Matrix.trace, ← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  rfl

private lemma pairing (e : W ≃ A × K) (X : M W) (Y : M A) :
    (X * liftK e Y).trace = (red e X * Y).trace := by
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, red, Finset.sum_mul]
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  conv => rhs; rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  simp [liftK, one_apply, mul_ite]

private lemma lift_trace (e : W ≃ A × K) (X : M A) :
    (liftK e X).trace = (Fintype.card K : ℂ) * X.trace := by
  rw [Matrix.trace, ← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  simp [liftK, Matrix.trace, Finset.mul_sum]

private lemma xlog {X : M A} (h : X.PosDef) :
    cfc (fun x : ℝ => x * Real.log x) X = X * cfc Real.log X := by
  rw [h.1.cfc_eq, h.1.cfc_eq]
  conv => rhs; lhs; rw [h.1.spectral_theorem]
  simp only [Matrix.IsHermitian.cfc, ← map_mul, diagonal_mul_diagonal]
  congr 2
  ext i
  simp

private lemma bits {X : M A} (h : X.PosDef) :
    (X * cfc Real.log X).trace.re = -vnEntropy X * Real.log 2 := by
  have hn : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have eq : cfc (fun x : ℝ => x * Real.log x) X =
      (Real.log 2 : ℂ) • cfc (fun x : ℝ => x * Real.logb 2 x) X := by
    rw [cf h.1, cf h.1]
    simp only [spectralFunction, dif_pos h.1]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2
    ext i j
    by_cases hij : i = j
    · subst j
      simp only [diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul, Real.logb, ← Complex.ofReal_mul]
      apply congrArg Complex.ofReal
      field_simp
    simp [hij]
  rw [← xlog h, eq, trace_smul, smul_eq_mul, Complex.re_ofReal_mul, vnEntropy,
    neg_neg, mul_comm]

private lemma rel (e : W ≃ A × K) {X : M W} (h : X.PosDef) (hx : X.trace = 1)
    [Nonempty K] {a : ℝ} (ha : 0 < a)
    (hy : ((a : ℂ) • liftK e (red e X)).trace = 1) :
    qRelEntropy X ((a : ℂ) • liftK e (red e X)) =
      (vnEntropy (red e X) - vnEntropy X) * Real.log 2 - Real.log a := by
  have hp := red_pd e h
  rw [qRelEntropy, xlog h, log_lift e hp ha, Matrix.mul_add, Matrix.mul_smul,
    Matrix.mul_one, trace_add, trace_sub, trace_sub, hy, hx, trace_add, pairing,
    trace_smul, hx, smul_eq_mul, mul_one]
  simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re, bits h, bits hp]
  ring

private def dropFirst : Matrix (A × B) (A × B) ℂ →ₗ[ℂ] Matrix B B ℂ where
  toFun := traceLeft
  map_add' X Y := by ext i j; simp [traceLeft, Finset.sum_add_distrib]
  map_smul' z X := by ext i j; simp [traceLeft, Finset.mul_sum]

private lemma two : IsTwoPositive (dropFirst (A := A) (B := B)) := by
  intro X h
  let f := fun (a : A) (p : Fin 2 × B) => (p.1, a, p.2)
  have he : idTensorSuperop (R := Fin 2) (dropFirst (A := A) (B := B)) X =
      ∑ a : A, X.submatrix (f a) (f a) := by
    ext i j; simp [idTensorSuperop, dropFirst, traceLeft, Matrix.sum_apply, f]
  rw [he]
  exact posSemidef_sum _ fun a _ => h.submatrix (f a)

private lemma drop_trace (X : M (A × B)) : (dropFirst X).trace = X.trace := by
  exact red_trace (Equiv.prodComm A B) X

private lemma adj (Y : M B) :
    traceAdjoint (dropFirst (A := A)) Y = (1 : M A) ⊗ₖ Y := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp [traceAdjoint, dropFirst, traceLeft, Matrix.trace, Matrix.mul_apply,
    Matrix.single_apply, one_apply, Prod.mk.injEq, ite_and, mul_ite]

private lemma drop_ref (X : M (A × B)) :
    traceLeft (liftK (Equiv.prodAssoc A B K).symm X) =
      liftK (Equiv.refl (B × K)) (traceLeft X) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp [traceLeft, liftK, Finset.sum_mul]

private lemma twice (X : M (A × B × K)) :
    traceLeft (marginalAB X) = traceRight (traceLeft X) := by
  ext i j
  exact Finset.sum_comm

private lemma emb (X : M (A × B)) :
    liftK (Equiv.prodAssoc A B K).symm X = embed12 X := by
  ext ⟨i,j,k⟩ ⟨l,m,n⟩
  simp [liftK, embed12, one_apply, mul_ite]

private lemma adj_mul (Y Z : M B) :
    traceAdjoint (dropFirst (A := A)) (Y * Z) =
      ((1 : M A) ⊗ₖ Y) * ((1 : M A) ⊗ₖ Z) := by
  rw [adj, ← mul_kronecker_mul, Matrix.one_mul]

private lemma adj_diff [DecidableEq (A × B)] (Y Z : M B) (z : ℂ) :
    traceAdjoint (dropFirst (A := A)) (Y - (z • 1 + Z)) =
      (1 : M A) ⊗ₖ Y - (z • (1 : M (A × B)) + (1 : M A) ⊗ₖ Z) := by
  rw [adj]
  ext ⟨i,j⟩ ⟨k,l⟩
  by_cases hi : i = k
  · subst k; simp [one_apply]
  simp [one_apply, hi]

private lemma normalized [Nonempty K] (e : W ≃ A × K) {X : M A} (hx : X.trace = 1) :
    ((((Fintype.card K : ℝ)⁻¹ : ℝ) : ℂ) • liftK e X).trace = 1 := by
  rw [trace_smul, lift_trace, hx, mul_one, smul_eq_mul, Complex.ofReal_inv,
    Complex.ofReal_natCast, inv_mul_cancel₀]
  exact_mod_cast Fintype.card_ne_zero

private lemma unitOfPD {X : M A} (h : X.PosDef) : IsUnit X := h.isUnit

end PetzSSA

open PetzSSA
theorem solution {I J K : Type*}
    [Fintype I] [Fintype J] [Fintype K]
    [Nonempty I] [Nonempty J] [Nonempty K]
    (rho : Matrix (I × (J × K)) (I × (J × K)) ℂ)
    (hrho : IsDensityMatrix rho) (hinv : IsUnit rho) :
    let D12 := marginalAB rho
    let D23 := traceLeft rho
    let D2 := traceRight D23
    let eqSSA := vnEntropy rho + vnEntropy D2 = vnEntropy D12 + vnEntropy D23
    (eqSSA ↔ ∀ t : ℝ,
      imaginaryPower rho t * embed12 (K := K) (imaginaryPower D12 (-t)) =
      Matrix.kronecker (1 : Matrix I I ℂ) (imaginaryPower D23 t) *
        Matrix.kronecker (1 : Matrix I I ℂ)
          (Matrix.kronecker (imaginaryPower D2 (-t)) (1 : Matrix K K ℂ))) ∧
    (eqSSA ↔
      cfc Real.log rho - embed12 (K := K) (cfc Real.log D12) =
      Matrix.kronecker (1 : Matrix I I ℂ) (cfc Real.log D23) -
        Matrix.kronecker (1 : Matrix I I ℂ)
          (Matrix.kronecker (cfc Real.log D2) (1 : Matrix K K ℂ))) := by
  -- Align product equality instances with the abstract spaces in Theorem 2.
  have d123 := Subsingleton.elim (by infer_instance : DecidableEq (I × J × K))
    (Classical.decEq (I × J × K))
  have d23 := Subsingleton.elim (by infer_instance : DecidableEq (J × K)) (Classical.decEq (J × K))
  have d12 := Subsingleton.elim (by infer_instance : DecidableEq (I × J)) (Classical.decEq (I × J))
  have p := hrho.1.posDef_iff_isUnit.mpr hinv
  dsimp only
  dsimp only [inferInstance] at d123 d23 d12
  rw [d123, d12, d23]
  let : DecidableEq (I × J × K) := Classical.decEq _
  let : DecidableEq (J × K) := Classical.decEq _
  let : DecidableEq (I × J) := Classical.decEq _
  let e := (Equiv.prodAssoc I J K).symm
  let g := Equiv.refl (J × K)
  let a := (Fintype.card K : ℝ)⁻¹
  have ha : 0 < a := by unfold a; positivity
  have hc := Complex.zero_lt_real.mpr ha
  have p12 : (marginalAB rho).PosDef := red_pd e p
  have p23 : (traceLeft rho).PosDef := red_pd (Equiv.prodComm I (J × K)) p
  have p2 : (traceRight (traceLeft rho)).PosDef := red_pd g p23
  -- The normalized reference state and its image under the channel.
  let S := (a : ℂ) • liftK e (marginalAB rho)
  let R := (a : ℂ) • liftK g (traceRight (traceLeft rho))
  have ps : S.PosDef := (lift_pd e p12).smul hc
  have pr : R.PosDef := (lift_pd g p2).smul hc
  have ts : S.trace = 1 := normalized e ((red_trace e rho).trans hrho.2)
  have tv : (traceLeft rho).trace = 1 := (drop_trace rho).trans hrho.2
  have tr : R.trace = 1 := normalized g ((red_trace g (traceLeft rho)).trans tv)
  have ds : dropFirst S = R := by
    unfold S R
    rw [map_smul]
    change (a : ℂ) • traceLeft (liftK (Equiv.prodAssoc I J K).symm (marginalAB rho)) = _
    rw [drop_ref, twice]
  have H := equalityInMonotonicity dropFirst two drop_trace rho S hrho
    ⟨ps.posSemidef, ts⟩ ⟨p23.posSemidef, tv⟩ (ds.symm ▸ (show IsDensityMatrix R from
      ⟨pr.posSemidef, tr⟩)) (unitOfPD p) (unitOfPD ps) (unitOfPD p23) (ds.symm ▸ unitOfPD pr)
  rw [ds] at H
  -- The log of the dimension cancels between the two relative entropies.
  have gap : (vnEntropy rho + vnEntropy (traceRight (traceLeft rho)) =
      vnEntropy (marginalAB rho) + vnEntropy (traceLeft rho)) ↔
      qRelEntropy rho S = qRelEntropy (dropFirst rho) R := by
    have hr := rel e p hrho.2 ha ts
    have hd := rel g p23 tv ha tr
    change qRelEntropy rho S =
      (vnEntropy (marginalAB rho) - vnEntropy rho) * Real.log 2 - Real.log a at hr
    change qRelEntropy (dropFirst rho) R =
      (vnEntropy (traceRight (traceLeft rho)) - vnEntropy (traceLeft rho)) *
        Real.log 2 - Real.log a at hd
    rw [hr, hd, sub_left_inj, mul_left_inj' (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
    constructor <;> intro h <;> linarith
  refine ⟨(gap.trans H.1).trans (forall_congr' fun t => ?_), (gap.trans H.2).trans ?_⟩
  · unfold S R
    rw [power_lift e p12 ha, power_lift g p2 ha, adj_mul, Matrix.mul_smul,
      kronecker_smul, Matrix.mul_smul, emb]
    have hn : imaginaryScalar (-t) a ≠ 0 := by
      simp [imaginaryScalar, ha.ne', Complex.exp_ne_zero]
    rw [smul_right_inj hn, eq_comm]
    rfl
  · unfold S R
    rw [log_lift e p12 ha, log_lift g p2 ha, adj_diff, emb]
    rw [add_comm ((Real.log a : ℂ) • (1 : Matrix (I × J × K) (I × J × K) ℂ)),
      add_comm ((Real.log a : ℂ) • (1 : Matrix (I × J × K) (I × J × K) ℂ)),
      ← sub_sub, ← sub_sub, sub_left_inj, eq_comm]
    rfl

end
