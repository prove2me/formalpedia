-- Prove2me | solution 1 for GlobalTheory.PlaceInt.FormalPts.subPt_pt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T05:46:35.527507+00:00
-- url     : https://prove2.me/submissions/c5bdcdad-2502-4b6f-9aaf-f281dd487a78

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_d2.hex_21.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MvPowerSeriesSubstConstTermsLocalAlgHomSpec
import Definitions.hex_5a.hex_22.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_AddCharMemValuationSubring
import Definitions.hex_84.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_GaugeTrans
import Definitions.hex_24.hex_75.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MaximalIdealFormalPointsFormModule
import Theorems.hex_5e.hex_64.Thm_GlobalTheory_PlaceInt_evC_spec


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
open IsLocalRing ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB.WickVanishing
open GlobalTheory GlobalTheory.PlaceInt GlobalTheory.PlaceInt.FormalPts
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] {d : ℕ}
variable [IsAdicComplete (maximalIdeal V) V] [CharZero V]
namespace GlobalTheory.PlaceInt.FormalPts
theorem _root_.solution {m n : ℕ} (a : Fin m → Pt V n d) (ha : ∀ j, SmallPt (a j)) (j : Fin m) :
    subPt a (pt V d j) = a j := by
  funext i
  obtain ⟨⟨ψ, hX, hψ⟩, -⟩ :=
    evC_spec V (Fin m × Fin d) (Fin n × Fin d) (Fin n × Fin d) (fun p => a p.1 p.2) (fun p => ha p.1 p.2)
  show evC (fun p : Fin m × Fin d => a p.1 p.2) (MvPowerSeries.X (j, i)) = a j i
  rw [hψ, hX]
end GlobalTheory.PlaceInt.FormalPts
