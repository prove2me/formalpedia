-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Metric.UnitMinor.det_castLE_triangular
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T10:40:10.295119+00:00
-- url     : https://prove2.me/submissions/afb5ff26-304f-4e60-b76d-969289c4e11a

import Mathlib
import Definitions.hex_bc.hex_28.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CapelliComplements_GeneralBFact
import Definitions.hex_98.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MinorRatioRegularOfInverse

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Metric GlobalTheory.CompanionTheory.Metric.UnitMinor
namespace GlobalTheory.CompanionTheory.Metric.UnitMinor
theorem _root_.solution {Φ : Type*} [CommRing Φ] {r a : ℕ} (ha : a ≤ r)
    (U : Matrix (Fin r) (Fin r) Φ) (hU : U.BlockTriangular id) :
    (U.submatrix (Fin.castLE ha) (Fin.castLE ha)).det =
      ∏ l : Fin a, U (Fin.castLE ha l) (Fin.castLE ha l) := by
  have : (U.submatrix (Fin.castLE ha) (Fin.castLE ha)).BlockTriangular id := by
    intro x y hxy
    apply hU
    show Fin.castLE ha y < Fin.castLE ha x
    show y.val < x.val
    exact hxy
  rw [Matrix.det_of_upperTriangular this]
  rfl
end GlobalTheory.CompanionTheory.Metric.UnitMinor
