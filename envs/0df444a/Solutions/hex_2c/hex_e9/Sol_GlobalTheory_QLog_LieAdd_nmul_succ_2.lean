-- Prove2me | solution 2 for GlobalTheory.QLog.LieAdd.nmul_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T09:33:07.580482+00:00
-- url     : https://prove2.me/submissions/72fc6bab-aed4-4815-a846-f6057753aa07

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_2e.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentEqZeroOfFormalGroupLawCoboundaryOneEqZero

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
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup
open GlobalTheory GlobalTheory.QLog GlobalTheory.QLog.LieAdd
variable {R : Type} [CommRing R] {d : ℕ}
namespace GlobalTheory.QLog.LieAdd
theorem _root_.solution {S : Type} [CommRing S] (μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) S) (n : ℕ) :
    nmul μ (n + 1) = op μ (nmul μ n) fun i => X i := by
  rw [nmul, Function.iterate_succ_apply', ← nmul]
end GlobalTheory.QLog.LieAdd
