-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Bridge50.P31.lemma4
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T00:59:41.724063+00:00
-- url     : https://prove2.me/submissions/11d41b9a-37b3-47ad-ada1-b72fbcf73eaf

import Definitions.hex_ea.hex_a8.Def_QAlgorithms_Papers_Independent_Bridge50_P31

open Matrix
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder
open QAlgorithms.Papers.Independent.Information100.P60 (Mat)
open QAlgorithms.Papers.Independent.Information100.P30 (MatrixMap)
open QAlgorithms.Papers.Independent.Information100.P71 (supportPower)
open QAlgorithms.Papers.Independent.Dependency50.P28 (LE)
open QAlgorithms.Papers.Independent.Support50.P12
  (Alg AlgebraExtension PositiveOnConcreteAlgebra AlgebraTracePreserving AlgebraDensity)
open QAlgorithms.Papers.Independent.Bridge50.P31
  (SchwarzOn GeneralizedSchwarz SandwichDefined generalizedSandwich stateDual)

noncomputable section

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

private lemma supportPower_mul (M : Mat I) (hM : M.PosSemidef) (s t : ℝ) :
    supportPower M s * supportPower M t = supportPower M (s + t) := by
  unfold supportPower
  rw [← cfc_mul _ _ M (M.finite_real_spectrum.continuousOn _)
    (M.finite_real_spectrum.continuousOn _)]
  apply cfc_congr
  intro x hx
  by_cases h : x = 0
  · simp [h]
  · have hx' : 0 ≤ x := spectrum_nonneg_of_nonneg hM.nonneg hx
    simp [h, Real.rpow_add (lt_of_le_of_ne hx' (Ne.symm h))]

private lemma supportPower_one (M : Mat I) (hM : M.IsHermitian) :
    supportPower M 1 = M := by
  refine (cfc_congr (g := fun x : ℝ => x) ?_).trans (cfc_id' ℝ M hM.isSelfAdjoint)
  intro x _
  by_cases hx : x = 0 <;> simp [hx]

private lemma supportPower_zero_of_posDef (M : Mat I) (hM : M.PosDef) :
    supportPower M 0 = 1 := by
  have hzero : (0 : ℝ) ∉ spectrum ℝ M :=
    spectrum.zero_notMem ℝ (hM.posSemidef.posDef_iff_isUnit.mp hM)
  refine (cfc_congr (g := fun _ : ℝ => 1) ?_).trans (cfc_const_one ℝ M (ha := hM.isHermitian.isSelfAdjoint))
  intro x hx
  have hx' : x ≠ 0 := fun h => hzero (h ▸ hx)
  simp [hx']

private lemma supportPower_hermitian (M : Mat I) (s : ℝ) :
    (supportPower M s)ᴴ = supportPower M s :=
  IsSelfAdjoint.cfc

private lemma supportPower_mem (A : Alg I) {M : Mat I} (hM : M ∈ A) (s : ℝ) :
    supportPower M s ∈ A := by
  let : IsClosed (A : Set (Mat I)) := A.toSubmodule.closed_of_finiteDimensional
  exact cfc_mem (𝕜' := ℂ) _ hM

-- Every complex-linear map on the algebra that vanishes on its positive cone vanishes there.
private lemma map_eq_zero_of_posSemidef {V : Type*} [AddCommGroup V] [Module ℂ V]
    (A : Alg I) (F : Mat I →ₗ[ℂ] V)
    (hF : ∀ X ∈ A, X.PosSemidef → F X = 0) {X : Mat I} (hX : X ∈ A) : F X = 0 := by
  let : IsClosed (A : Set (Mat I)) := A.toSubmodule.closed_of_finiteDimensional
  have h_self (Y : Mat I) (hYA : Y ∈ A) (hY : IsSelfAdjoint Y) : F Y = 0 := by
    have hplus : Y⁺ ∈ A := cfcₙ_mem (𝕜' := ℂ) (·⁺ : ℝ → ℝ) hYA
    have hminus : Y⁻ ∈ A := cfcₙ_mem (𝕜' := ℂ) (·⁻ : ℝ → ℝ) hYA
    rw [← CFC.posPart_sub_negPart Y hY, map_sub,
      hF _ hplus (CFC.posPart_nonneg Y).posSemidef,
      hF _ hminus (CFC.negPart_nonneg Y).posSemidef, sub_zero]
  have hreal : (realPart X : Mat I) ∈ A := by
    rw [realPart_apply_coe, ← Complex.coe_smul]
    exact A.smul_mem (A.add_mem hX (A.star_mem' hX)) _
  have himag : (imaginaryPart X : Mat I) ∈ A := by
    rw [imaginaryPart_apply_coe, ← Complex.coe_smul]
    exact A.smul_mem (A.smul_mem (A.sub_mem hX (A.star_mem' hX)) _) _
  rw [← realPart_add_I_smul_imaginaryPart X, map_add, map_smul,
    h_self _ hreal (realPart X).property, h_self _ himag (imaginaryPart X).property,
    smul_zero, add_zero]

-- Since rho dominates a positive scalar multiple of 1, every positive input
-- is bounded above by a scalar multiple of rho. Hence all outputs lie in the support corner.
private lemma map_supported [Nonempty I] (A : Alg I) (T : MatrixMap I J)
    (hpos : PositiveOnConcreteAlgebra A T) {rho : Mat I} (hrho : rho ∈ A)
    (hfaith : rho.PosDef) :
    ∀ X ∈ A, supportPower (T rho) 0 * T X = T X ∧ T X * supportPower (T rho) 0 = T X := by
  let C := T rho
  let P := supportPower C 0
  let Q : Mat J := 1 - P
  have hC := hpos rho hrho hfaith.posSemidef
  have hCP : C * P = C := by
    simpa only [add_zero, supportPower_one C hC.isHermitian] using supportPower_mul C hC 1 0
  have hCQ : C * Q = 0 := by simp only [Q, mul_sub, mul_one, hCP, sub_self]
  obtain ⟨ε, hε, hεrho⟩ :=
    (CFC.exists_pos_algebraMap_le_iff hfaith.isStrictlyPositive.isSelfAdjoint).mpr
      (fun _ hx => hfaith.isStrictlyPositive.spectrum_pos hx)
  have hright (X : Mat I) (hX : X ∈ A) (hXpos : X.PosSemidef) : T X * Q = 0 := by
    let c := ‖X‖ / ε
    have hbound : X ≤ c • rho := calc
      X ≤ algebraMap ℝ (Mat I) ‖X‖ := hXpos.isHermitian.isSelfAdjoint.le_algebraMap_norm_self
      _ = c • algebraMap ℝ (Mat I) ε := by
        simp [Algebra.algebraMap_eq_smul_one, smul_smul, c, div_mul_cancel₀ _ hε.ne']
      _ ≤ c • rho := smul_le_smul_of_nonneg_left hεrho (div_nonneg (norm_nonneg _) hε.le)
    have hmem : c • rho - X ∈ A := A.sub_mem (by rw [← Complex.coe_smul]; exact A.smul_mem hrho _) hX
    have hTX := hpos X hX hXpos
    have hd := hpos _ hmem (Matrix.le_iff.mp hbound)
    rw [map_sub, ← Complex.coe_smul, map_smul] at hd
    apply ext_of_mulVec_single
    intro i
    let v := Q *ᵥ Pi.single i 1
    have hv : C *ᵥ v = 0 := by
      change C *ᵥ (Q *ᵥ Pi.single i 1) = 0
      rw [mulVec_mulVec, hCQ, zero_mulVec]
    have hq := hd.dotProduct_mulVec_nonneg v
    rw [sub_mulVec, smul_mulVec, hv, smul_zero, dotProduct_sub, dotProduct_zero,
      zero_sub, neg_nonneg] at hq
    have hz := le_antisymm hq (hTX.dotProduct_mulVec_nonneg v)
    rw [← mulVec_mulVec, zero_mulVec]
    exact (hTX.dotProduct_mulVec_zero_iff v).mp hz
  have hleft (X : Mat I) (hX : X ∈ A) (hXp : X.PosSemidef) : Q * T X = 0 := by
    have hQ : Qᴴ = Q := by simp [Q, P, supportPower_hermitian]
    simpa only [conjTranspose_mul, conjTranspose_zero, hQ, (hpos X hX hXp).isHermitian.eq]
      using congrArg Matrix.conjTranspose (hright X hX hXp)
  intro X hX
  have hL := map_eq_zero_of_posSemidef A ((LinearMap.mulLeft ℂ Q).comp T) hleft hX
  have hR := map_eq_zero_of_posSemidef A ((LinearMap.mulRight ℂ Q).comp T) hright hX
  change (1 - P) * T X = 0 at hL
  change T X * (1 - P) = 0 at hR
  rw [sub_mul, one_mul, sub_eq_zero] at hL
  rw [mul_sub, mul_one, sub_eq_zero] at hR
  exact ⟨hL.symm, hR.symm⟩

set_option linter.unusedVariables false in
/-- The output congruence is invertible on the support of `T rho`. -/
theorem solution [Nonempty I] [Nonempty J] (A : Alg I) (B : Alg J) (T : MatrixMap I J)
    (hmap : AlgebraExtension A B T) (hpos : PositiveOnConcreteAlgebra A T)
    (htp : AlgebraTracePreserving A T) (rho : Mat I)
    (hrho : AlgebraDensity A rho) (hfaith : rho.PosDef) :
    SchwarzOn A (stateDual T rho) ↔ GeneralizedSchwarz A T rho := by
  let R := supportPower rho (1 / 2)
  let Rinv := supportPower rho (-(1 / 2))
  let C := T rho
  let S := supportPower C (1 / 2)
  let N := supportPower C (-(1 / 2))
  let P := supportPower C 0
  have hC := hpos rho hrho.1 hfaith.posSemidef
  have hR : R ∈ A := supportPower_mem A hrho.1 _
  have hRinv : Rinv ∈ A := supportPower_mem A hrho.1 _
  have hRRinv : R * Rinv = 1 := by
    simpa only [add_neg_cancel, supportPower_zero_of_posDef rho hfaith] using
      supportPower_mul rho hfaith.posSemidef (1 / 2) (-(1 / 2))
  have hRinvR : Rinv * R = 1 := by
    simpa only [neg_add_cancel, supportPower_zero_of_posDef rho hfaith] using
      supportPower_mul rho hfaith.posSemidef (-(1 / 2)) (1 / 2)
  have half_add : -(1 / 2 : ℝ) + -(1 / 2) = -1 := by norm_num
  have hRinvSq : Rinv * Rinv = supportPower rho (-1) := by
    simpa only [half_add] using supportPower_mul rho hfaith.posSemidef (-(1 / 2)) (-(1 / 2))
  have hRinner : R * supportPower rho (-1) * R = 1 := by
    rw [← hRinvSq]
    calc
      _ = (R * Rinv) * (Rinv * R) := by noncomm_ring
      _ = 1 := by rw [hRRinv, hRinvR, one_mul]
  have hSN : S * N = P := by
    simpa only [add_neg_cancel] using supportPower_mul C hC (1 / 2) (-(1 / 2))
  have hNS : N * S = P := by
    simpa only [neg_add_cancel] using supportPower_mul C hC (-(1 / 2)) (1 / 2)
  have hNN : N * N = supportPower C (-1) := by
    simpa only [half_add] using supportPower_mul C hC (-(1 / 2)) (-(1 / 2))
  have hCCinv : C * supportPower C (-1) = P := by
    simpa only [add_neg_cancel, supportPower_one C hC.isHermitian] using
      supportPower_mul C hC 1 (-1)
  have hsupp := map_supported A T hpos hrho.1 hfaith
  have hRange (a : Mat I) (ha : a ∈ A) : SandwichDefined C (T a) := by
    rintro _ ⟨v, rfl⟩
    refine ⟨(supportPower C (-1) * T a) *ᵥ v, ?_⟩
    change C *ᵥ ((supportPower C (-1) * T a) *ᵥ v) = T a *ᵥ v
    rw [mulVec_mulVec, ← mul_assoc, hCCinv, (hsupp a ha).1]
  have hchange (b : Mat I) (hb : b ∈ A) :
      LE ((stateDual T rho b)ᴴ * stateDual T rho b) (stateDual T rho (bᴴ * b)) ↔
      LE (generalizedSandwich C (T (R * b * R))) (T (generalizedSandwich rho (R * b * R))) := by
    have hSand : generalizedSandwich rho (R * b * R) = R * (bᴴ * b) * R := by
      unfold generalizedSandwich
      rw [conjTranspose_mul, conjTranspose_mul, supportPower_hermitian]
      calc
        _ = R * bᴴ * (R * supportPower rho (-1) * R) * b * R := by noncomm_ring
        _ = _ := by rw [hRinner, mul_one, mul_assoc R bᴴ b]
    let X := T (R * b * R)
    let Y := T (R * (bᴴ * b) * R)
    let D := Y - Xᴴ * supportPower C (-1) * X
    rw [hSand]
    change (N * Y * N - (N * X * N)ᴴ * (N * X * N)).PosSemidef ↔ D.PosSemidef
    have hNstar : Nᴴ = N := supportPower_hermitian C _
    have hPstar : Pᴴ = P := supportPower_hermitian C _
    have hDefect : N * Y * N - (N * X * N)ᴴ * (N * X * N) = N * D * N := by
      simp only [D, conjTranspose_mul, hNstar, ← hNN]
      noncomm_ring
    rw [hDefect]
    have hXP : X * P = X := (hsupp _ (A.mul_mem (A.mul_mem hR hb) hR)).2
    have hPY : P * Y = Y ∧ Y * P = Y := hsupp (R * (bᴴ * b) * R)
      (A.mul_mem (A.mul_mem hR (A.mul_mem (A.star_mem' hb) hb)) hR)
    have hPXstar : P * Xᴴ = Xᴴ := by
      simpa only [conjTranspose_mul, hPstar] using congrArg Matrix.conjTranspose hXP
    have hPD : P * D * P = D := by
      simp only [D, mul_sub, sub_mul, hPY.1, hPY.2]
      rw [← mul_assoc, ← mul_assoc, hPXstar, mul_assoc (Xᴴ * supportPower C (-1)), hXP]
    constructor
    · intro h
      have hSstar : Sᴴ = S := supportPower_hermitian C _
      have hBack : S * (N * D * N) * S = D := calc
        _ = (S * N) * D * (N * S) := by noncomm_ring
        _ = D := by rw [hSN, hNS, hPD]
      simpa only [hSstar, hBack] using h.mul_mul_conjTranspose_same S
    · intro h
      simpa only [hNstar] using h.mul_mul_conjTranspose_same N
  constructor
  · intro h a ha
    let b := Rinv * a * Rinv
    have hb : b ∈ A := A.mul_mem (A.mul_mem hRinv ha) hRinv
    have hab : R * b * R = a := by
      calc
        _ = (R * Rinv) * a * (Rinv * R) := by dsimp only [b]; noncomm_ring
        _ = a := by rw [hRRinv, hRinvR, one_mul, mul_one]
    refine ⟨hRange a ha, ?_⟩
    simpa only [hab] using (hchange b hb).mp (h b hb)
  · intro h b hb
    exact (hchange b hb).mpr (h _ (A.mul_mem (A.mul_mem hR hb) hR)).2

end
