-- Prove2me | solution 1 for GlobalTheory.FiltrationEquivalenceRelation.word_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T14:10:06.596925+00:00
-- url     : https://prove2.me/submissions/a6219357-ac44-4ca8-a7e8-4e6fc1c4c5f9

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_7f.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemOrthSucc
import Theorems.hex_19.hex_63.Thm_GlobalTheory_FiltrationEquivalenceRelation_mem_orth_succ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FiltrationEquivalenceRelation
open Formalism.BasicNotions.TH
open scoped InnerProductSpace
variable {p q : ℕ}
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable {E : Ix p q → Ix p q → Module.End ℂ V} {U : Submodule ℂ V} {π : Module.End ℂ V}
namespace GlobalTheory.FiltrationEquivalenceRelation
theorem _root_.solution (h : Rep E) (hπ : IsPr π U) : ∀ (k : ℕ) (w : Fin k → Ix p q × Ix p q) (x : V),
    x ∈ (Fil E U (k + 1))ᗮ → π (Ew E k w x) = 0
  | 0, _, _, hx => ((mem_orth_succ h hπ).mp hx).1
  | k + 1, w, _, hx => solution h hπ k (Fin.tail w) _ (((mem_orth_succ h hπ).mp hx).2 _ _)
end GlobalTheory.FiltrationEquivalenceRelation
