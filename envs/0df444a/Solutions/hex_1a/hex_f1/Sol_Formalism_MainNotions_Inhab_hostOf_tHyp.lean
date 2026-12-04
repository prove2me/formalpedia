-- Prove2me | solution 1 for Formalism.MainNotions.Inhab.hostOf_tHyp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T16:07:51.335221+00:00
-- url     : https://prove2.me/submissions/9b810def-18c6-4592-8200-b1f6a842b6f4

import Definitions.hex_78.hex_6c.Def_Formalism_SharpRestriction_InertJacobiLevels_HostFam
import Definitions.hex_cc.hex_f7.Def_Formalism_LocalRingCardinality_SpanPowerMembership_PlacesOverNcardOfSplitInj
import Definitions.hex_2c.hex_2c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleNewtypesIdempotentZero
import Definitions.hex_64.hex_62.Def_Formalism_SharpRestriction_InertJacobiLevels_GenSplit
import Theorems.hex_ca.hex_ef.Thm_Formalism_MainNotions_Inhab_typePrime_facts

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.BasicNotions.Examples₂ NumberField
variable {s B : ℕ} (A : Arith B (4 * (2 * s + 15) * 9 + 1))
namespace Formalism.MainNotions.Inhab
theorem _root_.solution (u0 : _) (T Lw : ℕ) : THyp (hostOf A u0 T Lw) := by
  have hq2 : Odd A.q := Nat.odd_iff.2 (by have := A.hyp.2.2.1; omega)
  have hd2 : Odd A.d := Nat.odd_iff.2 (by have := A.hyp.2.2.2.1; omega)
  have hg0 := A.sixty_one_lt_first_prime
  have hg1 := A.first_prime_lt_second
  have hM : 1 < 16 * A.q * A.d := by
    have := A.hyp.1.pos
    have := A.hyp.2.1.pos
    nlinarith [Nat.mul_pos A.hyp.1.pos A.hyp.2.1.pos]
  have hc : ∀ g : ℕ, g ≡ 1 [MOD 16 * A.q * A.d] → g % (4 * 4 * A.q * A.d) = 1 := by
    intro g hg
    have h1 : g % (16 * A.q * A.d) = 1 % (16 * A.q * A.d) := hg
    rw [Nat.mod_eq_of_lt hM] at h1
    exact h1
  obtain ⟨a0, -, -, -, e0, -⟩ := typePrime_facts A.hyp.1 A.hyp.2.1 hq2 hd2 (by omega) A.first_prime_modEq_one
  obtain ⟨a1, -, -, -, e1, -⟩ := typePrime_facts A.hyp.1 A.hyp.2.1 hq2 hd2 (by omega) A.second_prime_modEq_one
  refine ⟨fun k => ?_, A.bb, fun k => ?_⟩
  · fin_cases k
    · exact hc _ A.first_prime_modEq_one
    · exact hc _ A.second_prime_modEq_one
  · fin_cases k
    · exact ⟨a0, e0⟩
    · exact ⟨a1, e1⟩
end Formalism.MainNotions.Inhab
