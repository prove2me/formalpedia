-- Prove2me | solution 1 for GlobalTheory.LN.PelModel.exists_hyp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T09:01:51.800392+00:00
-- url     : https://prove2.me/submissions/1cb96fcd-2e7e-482b-90bc-29aff5b6f4c0

import Mathlib
import Definitions.hex_93.hex_98.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PelSt
import Definitions.hex_bf.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SecEqOfSecConst
import Definitions.hex_71.hex_2e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AdmissibleBasePowerSeries
import Definitions.hex_6f.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_SystemPrimesDistinctLevelsGeThree
import Definitions.hex_fb.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBasePowerSeriesSpanX

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.LN GlobalTheory.LN.PelModel
variable {E : Type} [Field E] [NumberField E] [IsCMField E] (H : Host E) (R : Type) [CommRing R] [IsDomain R]
  (I : Ideal R)
namespace GlobalTheory.LN.PelModel
theorem _root_.solution (h : AdmBase R I) : ∃ (t : SAB H (Sp R)) (D : DegData R I) (A : PolAV (Sp (FractionRing R)))
    (U : Unif I D A t.G), U.LG = t.PP := by
  haveI := h.2.2.2
  exact ⟨_, _, _, zeroU H R I, rfl⟩
end GlobalTheory.LN.PelModel
