-- Prove2me | solution 1 for GlobalTheory.ArcLieCompare.lieLifts_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T11:04:56.287321+00:00
-- url     : https://prove2.me/submissions/2460ed91-a005-4c06-a61f-95667e8a6058

import Mathlib
import Definitions.hex_93.hex_bd.Def_Formalism_LocalToGlobal_ProjectiveLattices_LieArcSt
import Definitions.hex_cd.hex_86.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_LieLiftsTangentReduction
import Definitions.hex_79.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ThickenedPointToTorusExtensionGenerator
import Definitions.hex_cb.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PmapsOfGenRelR
import Definitions.hex_70.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsAdicCompleteIdealEps
import Definitions.hex_96.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsUniqueFactorCompletedStalkOfMap
import Definitions.hex_fb.hex_87.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsTangentOfIsLieImage
import Theorems.hex_86.hex_24.Thm_GlobalTheory_ArcLieCompare_gtTan_iff
import Theorems.hex_b0.hex_7e.Thm_GlobalTheory_ArcLieCompare_isLieImage_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArcLieCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Out Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.LieLiftsTangentReduction
open ReciprocityTheory.ChartRestriction.G.Chart (dualMapR)
open scoped CategoryTheory.Obj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
variable {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β} {K₁ : Type} [Field K₁] {b : O →+* K₁}
  {a : ArcIn Dw l β K₁ b} {χ : Sp (PowerSeries K₁) ⟶ Y.X}
namespace GlobalTheory.ArcLieCompare
theorem _root_.solution
    (W : ArcWit Y a (Ideal.span {PowerSeries.X}) (PowerSeries.C (R := K₁)) PowerSeries.X χ) :
    (∀ ν : GtPt a.D₀ (epsR K₁), GtTan (a := a) ν → ∃ v : epsR (PowerSeries K₁) ⟶ W.t.G, IsLieImage W ν v) ↔
      LieLifts W :=
  forall_congr' fun ν => ⟨fun h hν => (h ((gtTan_iff ν).2 hν)).imp fun v => (isLieImage_iff W hν v).1,
    fun h hν => (h ((gtTan_iff ν).1 hν)).imp fun _ => And.right⟩
end GlobalTheory.ArcLieCompare
