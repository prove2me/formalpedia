-- Prove2me | solution 1 for Q791.Assemble.pair_facts_q853s
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-17T17:12:52.355093+00:00
-- url     : https://prove2.me/submissions/88d7d7cf-f436-4f26-af62-f51485cb30d8

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Definitions.hex_24.hex_9d.Def_ChachaPolyCt_Calls
import Definitions.hex_5d.hex_be.Def_ChachaPolyCt_ErrQ
import Definitions.hex_f9.hex_17.Def_ChachaPolyCt_Glue
import Definitions.hex_b8.hex_ab.Def_ChachaPolyCt_Heap
import Definitions.hex_11.hex_1a.Def_ChachaPolyCt_Heap_v2
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_f6.hex_ed.Def_Q853S000

section
-- module Solutions.Q853S.Q791.Assemble
/-!
# q791: the ChaCha20 methods' `CtCallOut`s (M13/M14 at `ae = .chacha`)

`Q789.ctCallOut_of_nruns` gives two admissible entry states `s₁ s₂`; the pair
`S b = cond b s₂ s₁` meets every slice's hypotheses, and a case split on public conditions of `p`
picks the slice. Its `Reach k S S Q` (the `sp` side condition being trivial) gives the runs.
-/

open Arm64 ChachaPolyCt

namespace Q791.Assemble

/-- The pair meets the slices' entry hypotheses. -/
theorem pair_facts_q853s_oai {entry : BitVec 64} {S : Secrets} {Pre : State → Prop} {s₁ s₂ : State}
    (h1 : s₁.pc = entry) (h2 : s₁.status = .Running) (h3 : ImageLoaded s₁)
    (h4 : ImageLoaded s₂) (h5 : ¬ CallStop s₁ s₁) (h6 : ¬ CallStop s₂ s₂) (h7 : Pre s₁)
    (h8 : Pre s₂) (h9 : LowEq S s₁ s₂) :
    (∀ b, (pair s₁ s₂ b).pc = entry) ∧ (∀ b, (pair s₁ s₂ b).status = .Running) ∧
      (∀ b, ImageLoaded (pair s₁ s₂ b)) ∧ (∀ b, ¬ CallStop (pair s₁ s₂ b) (pair s₁ s₂ b)) ∧
      (∀ b, Pre (pair s₁ s₂ b)) ∧ LowEq S (pair s₁ s₂ false) (pair s₁ s₂ true) := by
  have hpc : s₂.pc = entry := h9.2.2.2.2.2.2.2.2.1 ▸ h1
  have hst : s₂.status = .Running := h9.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ h2
  refine ⟨?_, ?_, ?_, ?_, ?_, h9⟩ <;> intro b <;> cases b <;> assumption

end Q791.Assemble
end

theorem solution : type_of% @Q791.Assemble.pair_facts_q853s_oai := @Q791.Assemble.pair_facts_q853s_oai
