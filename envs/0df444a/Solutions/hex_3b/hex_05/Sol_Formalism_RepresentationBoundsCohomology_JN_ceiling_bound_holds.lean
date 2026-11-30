-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.JN.ceiling_bound_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:23:15.862905+00:00
-- url     : https://prove2.me/submissions/f9ee7bb5-2516-4c05-b5bc-bb73bf7de80a

import Definitions.hex_43.hex_9b.Def_Formalism_WachLatticeTwists_HerrComplexInjectivity_StatementA
import Definitions.hex_4f.hex_25.Def_Formalism_WachLatticeTwists_HerrComplexInjectivity_HerrComplexProofs_ShortExactSequenceHolds
import Definitions.hex_fe.hex_24.Def_Formalism_WachLatticeTwists_HerrComplexInjectivity_HerrComplexProofs_RegulatorQuotientCaseA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.JN
open Formalism.CoboundaryTransfers Formalism.RepresentationBoundsCohomology.N1 Formalism.RepresentationBoundsCohomology.N2
namespace Formalism.RepresentationBoundsCohomology.JN
theorem _root_.solution : StatCeil := by
  intro ℓ H hℓ
  obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 2 := ⟨ℓ - 2, by omega⟩
  have e1 : m + 2 - 1 = m + 1 := by omega
  have e2 : m + 2 - 2 = m := by omega
  rw [e1, e2, one_mul]
  have hpos : (0 : ℚ) < ((m + 1 : ℕ) : ℚ) := by positivity
  apply le_antisymm
  · rw [Nat.ceil_le, div_le_iff₀ hpos]
    have h1 := Nat.div_add_mod (H + m) (m + 1)
    have h2 : (H + m) % (m + 1) < m + 1 := Nat.mod_lt (H + m) (Nat.succ_pos m)
    have h3 : H ≤ (H + m) / (m + 1) * (m + 1) := by
      rw [mul_comm]; omega
    exact_mod_cast h3
  · have h1 := Nat.le_ceil ((H : ℚ) / ((m + 1 : ℕ) : ℚ))
    rw [div_le_iff₀ hpos] at h1
    have h2 : H ≤ ⌈(H : ℚ) / ((m + 1 : ℕ) : ℚ)⌉₊ * (m + 1) := by exact_mod_cast h1
    have hm1 : 0 < m + 1 := Nat.succ_pos m
    refine Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul hm1).2 ?_)
    rw [Nat.succ_mul]
    omega
end Formalism.RepresentationBoundsCohomology.JN
