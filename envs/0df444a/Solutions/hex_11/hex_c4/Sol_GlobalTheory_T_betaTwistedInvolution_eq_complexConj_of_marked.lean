-- Prove2me | solution 1 for GlobalTheory.T.betaTwistedInvolution_eq_complexConj_of_marked
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:03:07.208856+00:00
-- url     : https://prove2.me/submissions/411d3677-f18b-4190-8e99-5cdac2f1aed1

import Mathlib
import Definitions.hex_b0.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BetaTwistedInvolutionEqComplexConjOfMarked
import Mathlib
import Definitions.hex_d3.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowMemConj
import Definitions.hex_c2.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BetaTwistedInvolutionEqComplexConjOfMarkedStatement
import Theorems.hex_44.hex_98.Thm_GlobalTheory_StabFin_iM_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.StabFin
open scoped TensorProduct Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (G : HTGroup p) (P : Pair G) (μ : ℂ), G.a = 1 → P.Mark μ → ∀ (τ : FM P →+* ℂ) (a : FM P), τ (iM P a) = (starRingEnd ℂ) (τ a) := by
  first | (exact @GlobalTheory.StabFin.iM_conj) | (exact GlobalTheory.StabFin.iM_conj) | (intros; apply GlobalTheory.StabFin.iM_conj  <;> assumption)
end _root_.GlobalTheory.T
