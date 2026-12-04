-- Prove2me | solution 1 for GlobalTheory.ZH.FibTorus.hasWt_ratio
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T05:51:44.971709+00:00
-- url     : https://prove2.me/submissions/6773cb81-bd16-43e7-b207-c3fc0eff449b

import Mathlib
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_4a.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUniqueIsRatio
import Definitions.hex_2c.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsClosedImmersionBySectionsOfSpan
import Definitions.hex_fd.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsClosedImmersionAbelianPartBundleStatement
import Definitions.hex_d2.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsPartPartSec
import Definitions.hex_30.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_EqOfWeightEq
import Definitions.hex_67.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPureWeightSectionNeZeroAtStatement
import Definitions.hex_d3.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPointTranslatePure
import Definitions.hex_00.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsBasisUniqueMinAndSumsSeparated
import Definitions.hex_1e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsIsPowGrpSplitTorus
import Definitions.hex_1c.hex_09.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_NonemptyTorusExtensionOfIsGt
import Definitions.hex_c6.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsTorusActionWeightedCharts
import Theorems.hex_03.hex_b3.Thm_GlobalTheory_ZH_FibTorus_wt_eq_zero
import Theorems.hex_27.hex_6c.Thm_GlobalTheory_ZH_FibTorus_ap_res
import Theorems.hex_cb.hex_2f.Thm_GlobalTheory_ZH_FibTorus_hasWt_of_cover
import Theorems.hex_0d.hex_91.Thm_GlobalTheory_ZH_FibTorus_ap_ratio
import Theorems.hex_ed.hex_5e.Thm_GlobalTheory_SecRatio_isUnit_res
import Theorems.hex_1a.hex_9c.Thm_GlobalTheory_TorusTranslate_translate_le
import Theorems.hex_ca.hex_50.Thm_GlobalTheory_TorusTranslate_translate_pure
import Theorems.hex_ce.hex_00.Thm_GlobalTheory_ZH_FibPre_H_isLB
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_5f.hex_3d.Thm_GlobalTheory_ZJ_charUnit_zero_val
import Theorems.hex_15.hex_08.Thm_ReciprocityTheory_AnForm_R_WData_cover
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.FibTorus
open GlobalTheory.ZJ
variable {k : Type} [Field k] (Φ : FibPre k)
namespace GlobalTheory.ZH.FibTorus
theorem _root_.solution {d : ℕ} {φ ψ : (Φ.H d).Sec} {α : Φ.E.X} (hφ : Φ.Pure α φ) (hψ : Φ.Pure 0 ψ)
    {W : Φ.G.left.Opens} (hW : W ≤ nonzeroLocus ψ) {r : Γ(Φ.G.left, W)} (hr : IsRatio φ ψ W r) :
    HasWt Φ.D.i W r α := by
  refine hasWt_of_cover Φ.D.i (Φ.H d).U (Φ.H_isLB d).cover fun l Y t g h h' hl => ?_
  have hl' := TorusTranslate.translate_le Φ.D t g (Φ.N₀.U l) hl
  have e₁ := TorusTranslate.translate_pure Φ.D t g (Φ.ch l) (Φ.N₀.U l) (Φ.aff l) (Φ.le l) α (φ.f l)
    (fun β hβ => wt_eq_zero Φ hφ hβ l) hl hl'
  have e₂ := TorusTranslate.translate_pure Φ.D t g (Φ.ch l) (Φ.N₀.U l) (Φ.aff l) (Φ.le l) 0 (ψ.f l)
    (fun β hβ => wt_eq_zero Φ hψ hβ l) hl hl'
  rw [charUnit_zero_val, map_one, _root_.one_mul] at e₂
  have e₃ := ap_ratio hr g.left l h hl
  have e₄ := ap_ratio hr ((t ≫ Φ.D.i) * g).left l h' hl'
  have hu : IsUnit ((g.left.appLE _ ⊤ hl).hom (ψ.f l)) := by
    have h' : ⊤ ≤ g.left ⁻¹ᵁ (W ⊓ (Φ.H d).U l) := le_inf h hl
    have := (SecRatio.isUnit_res ψ l (inf_le_left.trans hW) (inf_le_right : W ⊓ (Φ.H d).U l ≤ _)).map
      (g.left.appLE _ ⊤ h').hom
    rwa [ap_res g.left _ h' hl] at this
  apply hu.mul_right_cancel
  exact (congrArg _ e₂.symm).trans (e₄.symm.trans (e₁.trans ((congrArg _ e₃).trans (_root_.mul_assoc _ _ _).symm)))
end GlobalTheory.ZH.FibTorus
