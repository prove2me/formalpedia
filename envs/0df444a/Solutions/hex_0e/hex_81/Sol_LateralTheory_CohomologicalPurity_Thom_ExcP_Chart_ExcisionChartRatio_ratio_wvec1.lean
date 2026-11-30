-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Thom.ExcP.Chart.ExcisionChartRatio.ratio_wvec1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:09:17.698311+00:00
-- url     : https://prove2.me/submissions/7be5a12d-92e2-49d3-94b6-c718ed22e719

import Definitions.hex_56.hex_53.Def_Development_EtaleCohomology_CohomologicalPurity_LeafWCechRec
import Definitions.hex_c3.hex_bf.Def_Development_EtaleCohomology_CohomologicalPurity_WeightedVectorLaurentEvalHomTOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom LateralTheory.CohomologicalPurity.Thom.ExcP LateralTheory.CohomologicalPurity.Thom.ExcP.Chart LateralTheory.CohomologicalPurity.Thom.ExcP.Chart.ExcisionChartRatio
variable {d : ℕ}
variable {R : Type} [CommRing R]
namespace LateralTheory.CohomologicalPurity.Thom.ExcP.Chart.ExcisionChartRatio
theorem _root_.solution {A : Type} [CommRing A] (x : Fin d → A) (k : Fin d) :
    ratio (wvec1 x) k = (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom (x k) := by
  apply ratio_unique
  show (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom (x k) *
      (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom ((Fin.cons 1 x : Fin (d + 1) → A) 0) =
    (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom ((Fin.cons 1 x : Fin (d + 1) → A) k.succ)
  rw [Fin.cons_zero, Fin.cons_succ, map_one, mul_one]
end LateralTheory.CohomologicalPurity.Thom.ExcP.Chart.ExcisionChartRatio
