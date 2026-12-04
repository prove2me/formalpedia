-- Prove2me | solution 1 for GlobalTheory.TrivDescentCompare.exists_gen_of_rep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:31:44.721002+00:00
-- url     : https://prove2.me/submissions/d203201f-c005-4770-85d8-74e0484cc9e4

import Mathlib
import Definitions.hex_c1.hex_cc.Def_Development_AbelianVarietyTheory_Statements_LocalTrivialization_ConnectedSpaceTorus
import Definitions.hex_5b.hex_1e.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_WeightBundle
import Definitions.hex_6d.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_NotExistsEvenTwistSymOne
import Definitions.hex_98.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SmoothProjOfFree
import Definitions.hex_e9.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsCPMapCompCancel
import Definitions.hex_09.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_EvSurjective
import Definitions.hex_34.hex_28.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_BiTrivTransport
import Definitions.hex_79.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ThickenedPointToTorusExtensionGenerator
import Definitions.hex_05.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_InvariantFunctionsDescend
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_6b.hex_22.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_GeometricallyConnectedOfIsPullbackOfSurjective
import Definitions.hex_30.hex_65.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ESecCompOfIsGrpPullback
import Definitions.hex_9f.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUnitOfIsWtZero
import Definitions.hex_33.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsValueEq
import Definitions.hex_23.hex_80.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsMemCommonChart
import Definitions.hex_35.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LiftConnectedOfTrivialUnique
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_IsCoaction_injective
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_93.hex_1b.Thm_GlobalTheory_coe_unitsAddMonoidAlgebraEquiv
import Theorems.hex_7b.hex_50.Thm_GlobalTheory_mem_coactionWeightSpace
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_7b.hex_27.Thm_GlobalTheory_trivialCoaction_apply
import Theorems.hex_bc.hex_c4.Thm_GlobalTheory_tupleCoface_last
import Theorems.hex_9d.hex_a0.Thm_GlobalTheory_tupleCoface_zero
import Theorems.hex_43.hex_26.Thm_GlobalTheory_tupleContraction_apply
import Theorems.hex_8d.hex_f4.Thm_P2M_GlobalTheory_hochschildD__trivialCoaction_d0af9f793cf0
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ef.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_gen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.coe_unitsAddMonoidAlgebraEquiv
attribute [local simp] GlobalTheory.mem_coactionWeightSpace
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] GlobalTheory.trivialCoaction_apply
attribute [local simp] GlobalTheory.tupleCoface_last
attribute [local simp] GlobalTheory.tupleCoface_zero
attribute [local simp] GlobalTheory.tupleContraction_apply
attribute [local simp] P2M_GlobalTheory_hochschildD__trivialCoaction_d0af9f793cf0



set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UU GlobalTheory.IndefiniteRowSideFullHecke.CubicalBundleRestrictions
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.TrivDescentCompare
open GlobalTheory.PairingLevels
variable {S : Scheme.{0}} {G : Over S} {Y : Over S} {L : LB G.left}
namespace GlobalTheory.TrivDescentCompare
theorem _root_.solution (hL : L.IsLB) {D} {f : ValFam L Y} (h : Rep L D f) {K : Type} [Fintype K]
    (φ : K → (Y.left ⟶ G.left)) (ε : K → ℤ) (hD : D = ∑ k, ε k • FreeAbelianGroup.of (φ k)) :
    ∃ u : LB.Gen (LB.LinComb L φ ε), u.IsGen ∧
      ∀ (Z : Over S) (r : Z ⟶ Y) (z : Z.left) (J), Good L z J → val u r.left z J = f Z r z J := by
  obtain ⟨K', _, φ', ε', t, ht, hs, hv⟩ := h
  obtain ⟨u, hu, k⟩ := exists_gen hL (φ' := φ) (ε' := ε) (fun U _ g => by
    have := congrArg (FreeAbelianGroup.lift (fun q => Additive.ofMul (g q))) (hs.trans hD)
    simp only [map_sum, map_zsmul, FreeAbelianGroup.lift_apply_of] at this
    apply Additive.ofMul.injective
    simpa only [ofMul_prod, ofMul_zpow] using this) t ht
  exact ⟨u, hu, fun Z r z J hJ => (k _ _ z J hJ).trans (hv Z r z J hJ)⟩
end GlobalTheory.TrivDescentCompare
