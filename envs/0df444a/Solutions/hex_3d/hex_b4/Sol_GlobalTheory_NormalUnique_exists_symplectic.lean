-- Prove2me | solution 1 for GlobalTheory.NormalUnique.exists_symplectic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:30:33.342423+00:00
-- url     : https://prove2.me/submissions/aaeb06c4-2277-4b23-8f94-f6b59d4471a3

import Mathlib
import Definitions.hex_21.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_KaRuleK
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_2b.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_GenMain
import Definitions.hex_d5.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ThetaLawSymplecticNormalForm
import Definitions.hex_5c.hex_51.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsEqCexpQuadraticOfEquivalentFactors
import Definitions.hex_7c.hex_08.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CharEqOfThetaCharEqMul
import Definitions.hex_72.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsLinearOfIsMonHom
import Definitions.hex_43.hex_97.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_HolomorphicUniformizationTangentUnimodularRiemann
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_71.hex_24.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ThetaFrameValueIndependentNormalForm
import Theorems.hex_5b.hex_01.Thm_GlobalTheory_NormalUnique_autFactor_eq_exp
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_d8.hex_bd.Thm_GlobalTheory_HasQExpansion_sub
import Theorems.hex_d8.hex_43.Thm_GlobalTheory_HasUnitLeadingExpansion_mul
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_87.hex_f8.Thm_GlobalTheory_SpMove_jAut_transpose_mulVec_period
import Theorems.hex_2e.hex_e2.Thm_GlobalTheory_alternating_eq_of_equivalent_factors
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_7d.hex_95.Thm_GlobalTheory_entire_eq_zero_or_eq_zero_of_mul_eq_zero
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_77.hex_00.Thm_ReciprocityTheory_ChartRestriction_G_Key_Chi_jAut_isUnit
import Theorems.hex_67.hex_f4.Thm_ReciprocityTheory_PTheta_thetaQuasiPeriod_holds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open GlobalTheory.KeyPow GlobalTheory.KeyKa
open GlobalTheory GlobalTheory.NormalUnique
open Matrix ReciprocityTheory.PTheta ReciprocityTheory.ChartRestriction.G.Key ReciprocityTheory.ChartRestriction.G.Key.Chi
variable {g : ℕ}
namespace GlobalTheory.NormalUnique
theorem _root_.solution {τ τ' : Matrix (Fin g) (Fin g) ℂ} (hτ : τ ∈ SiegelH (Fin g)) (hτ' : τ' ∈ SiegelH (Fin g))
    (φ : (Fin g → ℂ) →ₗ[ℂ] (Fin g → ℂ))
    (hφ : ∀ m' n' : Fin g → ℤ, ∃ m n : Fin g → ℤ,
      φ ((fun i => (m' i : ℂ)) + τ' *ᵥ (fun i => (n' i : ℂ))) = (fun i => (m i : ℂ)) + τ *ᵥ (fun i => (n i : ℂ)))
    {a b a' b' : Fin g → ℝ} {e : (Fin g → ℂ) → ℂ} (he : Differentiable ℂ e) (he0 : ∀ z, e z ≠ 0)
    (h : ∀ z, theta a' b' z τ' = e z * theta a b (φ z) τ) :
    ∃ δ ∈ Matrix.symplecticGroup (Fin g) ℤ, τ' = spAct δ τ ∧ ∀ z, φ z = (jAut δ τ)ᵀ *ᵥ z := by
  classical
  let m' : Fin g ⊕ Fin g → Fin g → ℤ := fun s i => (Pi.single s 1 : Fin g ⊕ Fin g → ℤ) (Sum.inr i)
  let n' : Fin g ⊕ Fin g → Fin g → ℤ := fun s i => (Pi.single s 1 : Fin g ⊕ Fin g → ℤ) (Sum.inl i)
  choose m n hmn using fun s => hφ (m' s) (n' s)
  let p : Fin g ⊕ Fin g → Fin g → ℂ := fun s => ofIntVec (m' s) + τ' *ᵥ ofIntVec (n' s)
  have hp : ∀ s, φ (p s) = ofIntVec (m s) + τ *ᵥ ofIntVec (n s) := hmn
  choose c' hc' using fun s => autFactor_eq_exp a' b' τ' (n' s) (m' s)
  choose c hc using fun s => autFactor_eq_exp a b τ (n s) (m s)
  have hφd : Differentiable ℂ φ := (LinearMap.toContinuousLinearMap φ).differentiable
  have key := alternating_eq_of_equivalent_factors p
    (fun s => (-(2 * Real.pi * Complex.I) : ℂ) • dotProductBilin ℂ ℂ (ofIntVec (n' s)))
    (fun s => (-(2 * Real.pi * Complex.I) : ℂ) • (dotProductBilin ℂ ℂ (ofIntVec (n s)) ∘ₗ φ)) c' c he.continuous he0
    (fun s v => by
      have hd : ∀ r : Fin g → ℂ, Differentiable ℂ fun z : Fin g → ℂ => r ⬝ᵥ z := fun r => by
        simp only [dotProduct]; fun_prop
      have := entire_eq_zero_or_eq_zero_of_mul_eq_zero
        (fun z => Complex.exp (-(2 * Real.pi * Complex.I) * (ofIntVec (n' s) ⬝ᵥ z) + c' s) * e z -
          Complex.exp (-(2 * Real.pi * Complex.I) * (ofIntVec (n s) ⬝ᵥ φ z) + c s) * e (z + p s))
        (fun z => theta a' b' z τ')
        (((((hd _).const_mul _).add_const _).cexp.mul he).sub
          (((((hd _).comp hφd).const_mul _).add_const _).cexp.mul (he.comp (differentiable_id.add_const _))))
        (differentiable_theta hτ' _ _) (fun z => by
          have h1 := h (z + p s)
          rw [map_add, hp] at h1
          simp only [p] at h1 ⊢
          rw [add_comm (ofIntVec (m' s)), add_comm (ofIntVec (m s)), ← add_assoc, ← add_assoc,
            thetaQuasiPeriod_holds _ _ _ _ _ _ _ hτ.1, thetaQuasiPeriod_holds _ _ _ _ _ _ _ hτ'.1, hc, hc'] at h1
          rw [add_comm (ofIntVec (m' s)), ← add_assoc]
          have h2 := h z
          linear_combination e z * h1 - Complex.exp (-(2 * Real.pi * Complex.I) * (ofIntVec (n s) ⬝ᵥ φ z) + c s) *
            e (z + τ' *ᵥ ofIntVec (n' s) + ofIntVec (m' s)) * h2)
      rcases this with h0 | h0
      · simpa [sub_eq_zero] using h0 v
      · exact absurd (funext h0) (theta_ne_zero hτ' _ _))
  have symm : ∀ {σ : Matrix (Fin g) (Fin g) ℂ}, σ.IsSymm → ∀ x y : Fin g → ℂ, x ⬝ᵥ σ *ᵥ y = y ⬝ᵥ σ *ᵥ x :=
    fun {σ} hσ x y => by rw [dotProduct_mulVec, ← mulVec_transpose, hσ.eq, dotProduct_comm]
  have cast : ∀ x y : Fin g → ℤ, ofIntVec x ⬝ᵥ ofIntVec y = ((x ⬝ᵥ y : ℤ) : ℂ) := fun x y => by
    simp [dotProduct, ofIntVec]
  have alt : ∀ s t, n' s ⬝ᵥ m' t - n' t ⬝ᵥ m' s = n s ⬝ᵥ m t - n t ⬝ᵥ m s := fun s t => by
    have h1 := key s t
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, hp, dotProductBilin_apply_apply, smul_eq_mul] at h1
    simp only [p, dotProduct_add, cast, symm hτ.1 (ofIntVec (n s)) (ofIntVec (n t)),
      symm hτ'.1 (ofIntVec (n' s)) (ofIntVec (n' t))] at h1
    have h2 : ((n' s ⬝ᵥ m' t - n' t ⬝ᵥ m' s : ℤ) : ℂ) = ((n s ⬝ᵥ m t - n t ⬝ᵥ m s : ℤ) : ℂ) := by
      apply mul_left_cancel₀ Complex.two_pi_I_ne_zero
      push_cast
      linear_combination -h1
    exact_mod_cast h2
  let δ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ := Matrix.of fun s => Sum.elim (n s) (m s)
  have hδ : δ ∈ Matrix.symplecticGroup (Fin g) ℤ := by
    rw [SymplecticGroup.mem_iff]
    ext s t
    have h1 : (δ * J (Fin g) ℤ * δᵀ) s t = -(n s ⬝ᵥ m t - n t ⬝ᵥ m s) := by
      simp [δ, Matrix.mul_apply, J, Fintype.sum_sum_type, Matrix.one_apply, dotProduct, mul_comm]
      ring
    rw [h1, ← alt]
    rcases s with s | s <;> rcases t with t | t <;>
      simp [m', n', J, dotProduct, Pi.single_apply, Matrix.one_apply, eq_comm]
  have per : ∀ s, φ (p s) = (jAut δ τ)ᵀ *ᵥ (ofIntVec (m' s) + spAct δ τ *ᵥ ofIntVec (n' s)) := fun s => by
    have h1 := SpMove.jAut_transpose_mulVec_period hδ hτ (Pi.single s 1)
    rw [hp]
    refine Eq.trans ?_ h1.symm
    simp only [Matrix.mulVec_single_one]
    rfl
  have hl : ∀ z, φ z = (jAut δ τ)ᵀ *ᵥ z := by
    have : φ = Matrix.mulVecLin (jAut δ τ)ᵀ := (Pi.basisFun ℂ (Fin g)).ext fun k => by
      have h1 := per (Sum.inr k)
      have e1 : ofIntVec (m' (Sum.inr k)) = Pi.single k 1 := by
        funext i; simp [m', ofIntVec, Pi.single_apply]
      have e2 : ofIntVec (n' (Sum.inr k)) = 0 := by
        funext i; simp [n', ofIntVec]
      simp only [p, e1, e2, mulVec_zero, add_zero] at h1
      simpa using h1
    intro z
    rw [this]
    rfl
  refine ⟨δ, hδ, ?_, hl⟩
  have hinj : Function.Injective (jAut δ τ)ᵀ.mulVec := by
    rw [Matrix.mulVec_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
    exact jAut_isUnit hδ hτ
  ext i k
  have h1 := per (Sum.inl k)
  rw [hl] at h1
  have h2 := hinj h1
  have e1 : ofIntVec (n' (Sum.inl k)) = Pi.single k 1 := by
    funext i; simp [n', ofIntVec, Pi.single_apply]
  simp only [p, e1, add_right_inj] at h2
  simpa using congrFun h2 i
end GlobalTheory.NormalUnique
