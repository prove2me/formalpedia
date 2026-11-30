-- Prove2me | solution 1 for GlobalTheory.FinGL.Mir.mem_pat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T05:05:06.740629+00:00
-- url     : https://prove2.me/submissions/98a7799a-ca67-4f83-8753-8ed52b09886c

import Mathlib
import Definitions.hex_d4.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SplitDoublingNBlock
import Definitions.hex_46.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankMirabolicWhittakerEigenspace

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FinGL GlobalTheory.FinGL.Mir
open GlobalTheory.FinGL Formalism.L2.DIV Module
variable {F : Type} [Field F] [Fintype F] {n : ℕ}
namespace GlobalTheory.FinGL.Mir
theorem _root_.solution {a e e' m : ℕ} {u : GL (Fin n) F} : u ∈ pat F n a e e' m ↔ u ∈ unip F n ∧
    ∀ i j : Fin n, i < j → (i.val = a ∧ j.val < e) ∨ (e' ≤ i.val ∧ j.val = m) →
      (u : Matrix (Fin n) (Fin n) F) i j = 0 := Iff.rfl
end GlobalTheory.FinGL.Mir
