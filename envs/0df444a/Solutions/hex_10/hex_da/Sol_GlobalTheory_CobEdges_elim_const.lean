-- Prove2me | solution 1 for GlobalTheory.CobEdges.elim_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T23:06:00.338595+00:00
-- url     : https://prove2.me/submissions/d44a22c4-50d4-4185-8f4c-4f09f5a4f7c8

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_22.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffEdgesMemOfCoboundaryTwoCoeffsInIdeal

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
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog
open GlobalTheory GlobalTheory.CobEdges
variable {R : Type} [CommRing R]
variable {d : ℕ} {τ : Type}
namespace GlobalTheory.CobEdges
theorem _root_.solution {u v : Fin d → MvPowerSeries τ R} (hu : ∀ i, constantCoeff (u i) = 0)
    (hv : ∀ i, constantCoeff (v i) = 0) (j : Fin d ⊕ Fin d) :
    constantCoeff (Sum.elim u v j) = 0 := by
  cases j with
  | inl i => exact hu i
  | inr i => exact hv i
end GlobalTheory.CobEdges
