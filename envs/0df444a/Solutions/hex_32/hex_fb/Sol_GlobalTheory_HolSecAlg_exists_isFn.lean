-- Prove2me | solution 1 for GlobalTheory.HolSecAlg.exists_isFn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:43:50.556453+00:00
-- url     : https://prove2.me/submissions/ac23fd37-7eb8-4563-922c-06f998165cad

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_10.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsRegularFnIffOfIsAffineOpen
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_0b.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsUniquePointOfRingHom
import Definitions.hex_2d.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_EqZeroOfForallAlgHomComplex
import Definitions.hex_12.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsIntegralOfIsAbelianSchemeField
import Definitions.hex_dd.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLinearLiftOfIsMonHomPolAVStatement
import Definitions.hex_cb.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsEqMulOfContinuousOnQuotientStatement
import Definitions.hex_ad.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSecLbPowDivNeZeroStatement
import Definitions.hex_bb.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsAlgebraicSectionOfHolomorphicTheta
import Theorems.hex_d1.hex_57.Thm_GlobalTheory_HolSecAlg_exists_chart
import Theorems.hex_76.hex_71.Thm_GlobalTheory_HolSecAlg_val_compat
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
import Theorems.hex_10.hex_f4.Thm_GlobalTheory_top_le_preimage_inf
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply



set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory GlobalTheory.HolSecAlg
variable {A : Over (Sp ℂ)} [GrpObj A] {g : ℕ}
namespace GlobalTheory.HolSecAlg
theorem _root_.solution {M : LB A.left} (hM : ⨆ i, M.U i = ⊤) (u : HolUnif A M g) (s : M.Sec) :
    ∃ σ, Differentiable ℂ σ ∧ u.IsFn s σ := by
  choose c hc using fun z => exists_chart hM (u.ex z).left
  let σ : (Fin g → ℂ) → ℂ := fun z => valAt' (u.ex z).left (M.U (c z)) (s.f (c z)) / u.fr (c z) z
  have hfn : u.IsFn s σ := by
    intro i z hi
    have h : ⊤ ≤ (u.ex z).left ⁻¹ᵁ (M.U i ⊓ M.U (c z)) := (top_le_preimage_inf _ _ _).2 ⟨hi, hc z⟩
    have hne := u.fr_ne _ z (hc z)
    rw [val_compat s _ i (c z) h, u.fr_compat i (c z) z h]
    simp only [σ]
    field_simp
  refine ⟨σ, fun z => ?_, hfn⟩
  obtain ⟨ho, hd⟩ := u.hol _ (s.f (c z))
  have hn := ho.mem_nhds (hc z)
  have hq := (hd.differentiableAt hn).mul (((u.fr_hol (c z)).differentiableAt hn).inv
    (u.fr_ne _ z (hc z)))
  refine hq.congr_of_eventuallyEq ?_
  filter_upwards [hn] with w hw
  have := u.fr_ne _ w hw
  simp only [Pi.mul_apply, Pi.inv_apply]
  rw [hfn _ w hw]
  field_simp
end GlobalTheory.HolSecAlg
