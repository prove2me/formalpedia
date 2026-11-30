-- Prove2me | solution 1 for GlobalTheory.FiltrationEquivalenceRelation.Low_le_K
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T00:55:27.724005+00:00
-- url     : https://prove2.me/submissions/5395852e-6635-4e36-be28-38ea22faae35

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_7f.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemOrthSucc
import Theorems.hex_a4.hex_07.Thm_GlobalTheory_FiltrationEquivalenceRelation_Low_le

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
theorem _root_.solution {u : V} {N : Submodule ℂ V} (h1 : u ∈ N) (h2 : KSt E N) : Low E u ≤ N :=
  Low_le h1 fun a b hab => h2 b a (sb_symm (posC_sb hab))
end GlobalTheory.FiltrationEquivalenceRelation
