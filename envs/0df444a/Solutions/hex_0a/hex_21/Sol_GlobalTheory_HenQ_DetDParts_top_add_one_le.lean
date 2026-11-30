-- Prove2me | solution 1 for GlobalTheory.HenQ.DetDParts.top_add_one_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:10:17.292155+00:00
-- url     : https://prove2.me/submissions/b62bccd0-9dec-4cdc-91e3-5f68157dfe97

import Mathlib
import Definitions.hex_39.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LocPoly
import Definitions.hex_4f.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetDIsTestAndIntegralParts

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Polynomial GroundTheory.Automorphic UpperTheory.V
open GlobalTheory.CuspRep (GA Af Ad ratGL finGL locGL pFin)
open UpperTheory.V.TR (Rinf Lie chart infGL pInf toL rmul invSet CuspSub)
open scoped ContDiff
open GlobalTheory.HenQ
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HenQ GlobalTheory.HenQ.DetDParts
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
namespace GlobalTheory.HenQ.DetDParts
theorem _root_.solution : (((⊤ : ℕ∞) : WithTop ℕ∞) + 1) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := le_of_eq rfl
end GlobalTheory.HenQ.DetDParts
