-- Prove2me | solution 3 for GlobalTheory.FinGL.Mir.mem_pat
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T07:10:30.435463+00:00
-- url     : https://prove2.me/submissions/1c37505d-2008-4eb5-9bec-5855e2a3287f

import Mathlib
import Definitions.hex_d4.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SplitDoublingNBlock
import Definitions.hex_46.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankMirabolicWhittakerEigenspace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 120000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FinGL GlobalTheory.FinGL.Mir
open GlobalTheory.FinGL Formalism.L2.DIV Module
variable {F : Type} [Field F] [Fintype F] {n : ℕ}
theorem solution {a e e' m : ℕ} {u : GL (Fin n) F} : u ∈ pat F n a e e' m ↔ u ∈ unip F n ∧
    ∀ i j : Fin n, i < j → (i.val = a ∧ j.val < e) ∨ (e' ≤ i.val ∧ j.val = m) →
      (u : Matrix (Fin n) (Fin n) F) i j = 0 := by
  try intros
  first | exact Iff.rfl | tauto | simp | simp_all | (constructor <;> intro h <;> simp_all)
