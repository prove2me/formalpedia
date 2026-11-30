-- Prove2me | solution 1 for GlobalTheory.KS.AdjDlog.sq_g
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:07:39.084822+00:00
-- url     : https://prove2.me/submissions/4ea4bad1-8c8e-4fe4-a7c7-782b5dd95e35

import Mathlib
import Definitions.hex_53.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsInvDer
import Definitions.hex_0c.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LeISupInfPreimage
import Definitions.hex_6b.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_InvariantVectorFieldsAlongGroupHom
import Definitions.hex_58.hex_28.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ConstThickeningFieldStructure
import Definitions.hex_a9.hex_19.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniqueInvariantVectorFieldOfTangent
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_0d.hex_59.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CohomologyLogDerivativeAdjointEndomorphisms
import Theorems.hex_7c.hex_8e.Thm_GlobalTheory_KS_AdjDlog_val_res_pullU
import Theorems.hex_77.hex_35.Thm_P2M_GlobalTheory_KS_AdjDlog_res_res__9b124e8c7a2e
import Theorems.hex_ea.hex_7e.Thm_P2M_ReciprocityTheory_ChartRestriction_G_DVR_res_res__b0a8af1c3378
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct ContDiff
open GlobalTheory.KS
noncomputable section
open GlobalTheory GlobalTheory.KS GlobalTheory.KS.AdjDlog
variable {X Y Z : Scheme.{0}}
namespace GlobalTheory.KS.AdjDlog
theorem _root_.solution (L : LB X) (ψ : Sq → (Z ⟶ X)) (J J' : Sq → L.ι) {O : Z.Opens}
    (h : O ≤ LB.wchart L ψ J ⊓ LB.wchart L ψ J') :
    (res h ((LB.LinComb L ψ sqε).g J J')).val * pbT (ψ ⟨{0}⟩) (L.g (J ⟨{0}⟩) (J' ⟨{0}⟩)).val O *
      pbT (ψ ⟨{1}⟩) (L.g (J ⟨{1}⟩) (J' ⟨{1}⟩)).val O =
      pbT (ψ ⟨∅⟩) (L.g (J ⟨∅⟩) (J' ⟨∅⟩)).val O * pbT (ψ ⟨{0, 1}⟩) (L.g (J ⟨{0, 1}⟩) (J' ⟨{0, 1}⟩)).val O := by
  have le : ∀ k, O ≤ ψ k ⁻¹ᵁ (L.U (J k) ⊓ L.U (J' k)) := fun k =>
    le_inf ((h.trans inf_le_left).trans (LB.wchart_le L ψ J k)) ((h.trans inf_le_right).trans (LB.wchart_le L ψ J' k))
  have e : res h ((LB.LinComb L ψ sqε).g J J') = ∏ k, res (le k) (pullU (ψ k) _ (L.g (J k) (J' k))) ^ sqε k := by
    refine (map_prod (res h) _ _).trans (Finset.prod_congr rfl fun k _ => (map_zpow (res h) _ _).trans ?_)
    exact congrArg (fun u : Γ(Z, O)ˣ => u ^ sqε k) (res_res' _ h _)
  have hu : (Finset.univ : Finset Sq) = {⟨∅⟩, ⟨{0}⟩, ⟨{1}⟩, ⟨{0, 1}⟩} := by decide
  rw [e, hu, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_singleton, ← val_res_pullU _ (le _), ← val_res_pullU _ (le _), ← val_res_pullU _ (le _),
    ← val_res_pullU _ (le _), ← Units.val_mul, ← Units.val_mul, ← Units.val_mul]
  congr 1
  have h0 : sqε ⟨∅⟩ = 1 := by decide
  have h1 : sqε ⟨{0}⟩ = -1 := by decide
  have h2 : sqε ⟨{1}⟩ = -1 := by decide
  have h3 : sqε ⟨{0, 1}⟩ = 1 := by decide
  rw [h0, h1, h2, h3, zpow_one, zpow_one, zpow_neg_one, zpow_neg_one]
  generalize res (le ⟨∅⟩) _ = a
  generalize res (le ⟨{0}⟩) _ = b
  generalize res (le ⟨{1}⟩) _ = c
  generalize res (le ⟨{0,1}⟩) _ = d
  rw [show a * (b⁻¹ * (c⁻¹ * d)) * b * c = a * d * (b⁻¹ * b) * (c⁻¹ * c) by ac_rfl]
  simp
end GlobalTheory.KS.AdjDlog
