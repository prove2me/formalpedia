-- Prove2me | solution 1 for GlobalTheory.NormSign.EvenSq.mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T08:15:26.666057+00:00
-- url     : https://prove2.me/submissions/2c73d9b1-8b5c-4266-9b5a-ed7a0f0ebd3c

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_10.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_QuadraticCharNegOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators Pointwise
open Formalism.FrobeniusOrbits
open GlobalTheory GlobalTheory.NormSign
namespace GlobalTheory.NormSign
namespace EvenSq
theorem _root_.solution {d : ℕ} [Fact d.Prime] {m n : ℕ} (hm : EvenSq d m) (hn : EvenSq d n) :
    EvenSq d (m * n) := by
  obtain ⟨k, u, rfl, hu⟩ := hm
  obtain ⟨l, v, rfl, hv⟩ := hn
  refine ⟨k + l, u * v, by ring, ?_⟩
  push_cast
  rw [map_mul, hu, hv, one_mul]
end EvenSq
end GlobalTheory.NormSign
