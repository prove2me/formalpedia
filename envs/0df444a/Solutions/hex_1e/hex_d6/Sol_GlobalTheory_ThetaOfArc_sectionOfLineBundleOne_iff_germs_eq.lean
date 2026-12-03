-- Prove2me | solution 1 for GlobalTheory.ThetaOfArc.sectionOfLineBundleOne_iff_germs_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T08:24:16.354998+00:00
-- url     : https://prove2.me/submissions/11245906-87da-4d4e-bd8b-c0c6498211bf

import Mathlib
import Definitions.hex_b4.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFramedPointChangedByLetters
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_44.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPowerSectionOfChartFunctions
import Definitions.hex_9c.hex_51.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpandsAtSecIsMul
import Definitions.hex_9d.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueThetaOf
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_f6.hex_a7.Thm_GlobalTheory_ThetaUnit_mem_chart_one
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
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory GlobalTheory.ThetaOfArc
open GlobalTheory.FieldBaseChange GlobalTheory.ConstFam GlobalTheory.IndivisibleSection GlobalTheory.ThetaUnit IsLocalRing
variable {X : Scheme.{0}} {L : LB X}
namespace GlobalTheory.ThetaOfArc
theorem _root_.solution {σ : H0 L 1} {θ : L.Sec} : SectionOfLineBundleOne σ θ ↔ ∀ (y : X) (k : L.ι), y ∈ L.U k →
    gs (𝟙 X) y (LB.wchart L (fun _ : Fin 1 => 𝟙 X) (fun _ => k)) (σ.f fun _ => k) = gs (𝟙 X) y (L.U k) (θ.f k) := by
  refine ⟨fun h y k hy => ?_, fun h j hj => ?_⟩
  · rw [h (fun _ => k) (fun z hz => Set.mem_iInter.1 hz 0)]
    exact gs_res (𝟙 X) y _ (mem_chart_one (𝟙 X) y hy) _
  · obtain ⟨k, rfl⟩ : ∃ k', j = fun _ => k' := ⟨j 0, funext fun i => congrArg j (Subsingleton.elim i 0)⟩
    exact fn_ext fun y hy => (h y k (hj hy)).trans (gs_res (𝟙 X) y hj hy _).symm
end GlobalTheory.ThetaOfArc
