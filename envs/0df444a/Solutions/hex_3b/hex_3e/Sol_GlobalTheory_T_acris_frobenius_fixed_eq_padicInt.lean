-- Prove2me | solution 1 for GlobalTheory.T.acris_frobenius_fixed_eq_padicInt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T08:31:33.861255+00:00
-- url     : https://prove2.me/submissions/7d836357-7215-4b3b-9528-6dd851ac195b

import Mathlib
import Definitions.hex_97.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AcrisFrobeniusFixedEqPadicInt
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_13.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AcrisFrobeniusFixedEqPadicIntStatement
import Theorems.hex_a8.hex_ca.Thm_GlobalTheory_MemLoc_phi_fixed_eq_padicInt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime], ∀ x : Per.Acris l, phiA l x = x → ∃ z : ℤ_[l], x = algebraMap (Per.Ainf l) (Per.Acris l) (Per.zA l z) := by
  first | exact @GlobalTheory.MemLoc.phi_fixed_eq_padicInt | exact GlobalTheory.MemLoc.phi_fixed_eq_padicInt | (intros; apply GlobalTheory.MemLoc.phi_fixed_eq_padicInt <;> assumption)
end _root_.GlobalTheory.T
