-- Prove2me | solution 1 for GlobalTheory.GKLie.cim_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T21:10:08.374125+00:00
-- url     : https://prove2.me/submissions/ce037aa4-8122-4bd6-a1ca-56e59ce6c427

import Mathlib
import Definitions.hex_33.hex_82.Def_Formalism_PeriodIntegrals_DSInfCharCap
import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PseudoCoefficientSeparation
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_8a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementB
import Definitions.hex_39.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DRepAddAndBracket
import Definitions.hex_77.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DifferentiableAtOrbit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.GKModule GlobalTheory.RealInd
open GlobalTheory.SmoothGlob (lieSet)
open scoped InnerProductSpace ContDiff
open GlobalTheory GlobalTheory.GKLie
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
namespace GlobalTheory.GKLie
theorem _root_.solution {X : Matrix (Fin n) (Fin n) ℂ} (hX : X ∈ lieSet ε) : cim ε X = 0 := by
  rw [mem_lieSet_iff] at hX
  rw [cim, hX, sub_self, smul_zero]
end GlobalTheory.GKLie
