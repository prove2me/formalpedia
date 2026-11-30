-- Prove2me | solution 1 for GlobalTheory.FiltrationEquivalenceRelation.KSt.orth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T10:09:38.721599+00:00
-- url     : https://prove2.me/submissions/ea14f7c9-b638-43ae-846d-882764fdada9

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_7f.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemOrthSucc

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
variable {E : Ix p q → Ix p q → Module.End ℂ V}
namespace GlobalTheory.FiltrationEquivalenceRelation
namespace KSt
theorem _root_.solution (h : Rep E) {S : Submodule ℂ V} (hS : KSt E S) : KSt E Sᗮ := by
  intro a b hab x hx
  rw [Submodule.mem_orthogonal] at hx ⊢
  intro u hu
  rw [← h.2.1 b a (sb_symm hab)]
  exact hx _ (hS b a (sb_symm hab) u hu)
end KSt
end GlobalTheory.FiltrationEquivalenceRelation
