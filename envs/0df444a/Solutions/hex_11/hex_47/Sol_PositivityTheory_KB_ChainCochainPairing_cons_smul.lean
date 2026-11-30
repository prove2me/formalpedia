-- Prove2me | solution 1 for PositivityTheory.KB.ChainCochainPairing.cons_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T23:38:24.821876+00:00
-- url     : https://prove2.me/submissions/b2bbbf28-55de-472c-bc14-54e205b8bb0d

import Mathlib
import Definitions.hex_45.hex_01.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_EvaluationSums_SuccAboveSuccEqCons

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.ChainCochainPairing
variable {Y : Type}
namespace PositivityTheory.KB.ChainCochainPairing
theorem _root_.solution {H : Type} [Monoid H] [MulAction H Y] {n : ℕ} (h : H) (v : Y) (x : Fin n → Y) :
    (Fin.cons (h • v) (fun j => h • x j) : Fin (n + 1) → Y) = fun j => h • (Fin.cons v x : Fin (n + 1) → Y) j := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j <;> simp
end PositivityTheory.KB.ChainCochainPairing
