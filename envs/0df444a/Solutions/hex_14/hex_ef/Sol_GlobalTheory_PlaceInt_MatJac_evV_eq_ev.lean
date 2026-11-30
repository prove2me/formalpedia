-- Prove2me | solution 1 for GlobalTheory.PlaceInt.MatJac.evV_eq_ev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T05:46:40.646527+00:00
-- url     : https://prove2.me/submissions/d62a514d-63ab-433f-9de0-4ff03d87111e

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_d2.hex_21.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MvPowerSeriesSubstConstTermsLocalAlgHomSpec
import Definitions.hex_03.hex_44.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FormalGroupLawCompMulNZero
import Definitions.hex_4c.hex_86.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_GermPointsNoConstantTermFirstZero
import Definitions.hex_70.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_DetJacobianFormalModuleMatrixEqConstMulUnit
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
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB IsLocalRing
open GlobalTheory GlobalTheory.PlaceInt GlobalTheory.PlaceInt.MatJac
open GlobalTheory.GaugeAdjoint
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
  [IsAdicComplete (maximalIdeal V) V] [CharZero V] {d : ℕ}
namespace GlobalTheory.PlaceInt.MatJac
theorem _root_.solution {m n : ℕ} {a : Fin m → Pt V n d} (ha : ∀ j i, constantCoeff (a j i) = 0)
    (f : PS V m d) : evV a f = ev a f := by
  obtain ⟨-, -, h3, -⟩ := GlobalTheory.PlaceInt.evC_spec V (Fin m × Fin d) (Fin n × Fin d) (Fin n × Fin d)
    (fun p => a p.1 p.2) (fun p => by rw [ha p.1 p.2]; exact Submodule.zero_mem _)
  exact h3 (fun p => ha p.1 p.2) f
end GlobalTheory.PlaceInt.MatJac
