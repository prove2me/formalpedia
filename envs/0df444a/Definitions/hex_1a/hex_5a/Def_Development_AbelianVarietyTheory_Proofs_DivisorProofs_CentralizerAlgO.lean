-- Prove2me | Definitions.hex_1a.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralizerAlgO
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralizerAlgO
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T23:01:50.121072+00:00
-- url     : https://prove2.me/theorems/1a5a0be5-378e-4bd3-a2fd-77dffd126613
-- title:
--   Centralizer Alg O
-- statement:
--   Definitions and structural lemmas for Centralizer Alg O, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CentralizerAlgO.lean

import Mathlib
import Definitions.hex_31.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemUQptsStarCIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
namespace GlobalTheory.UPel.HT
variable {p : ℕ} [Fact p.Prime] (D : Datum p)
def Datum.algO : Subalgebra ℚ (Module.End ℚ D.VQ) := Algebra.adjoin ℚ (Set.range D.actQ)
instance Datum.nontrivialVQ : Nontrivial D.VQ := by
  apply Module.nontrivial_of_finrank_pos (R := ℚ)
  haveI := D.freeLa; haveI := D.finLa
  rw [Module.finrank_baseChange, D.rankLa]
  exact Nat.mul_pos (Nat.mul_pos D.m_pos D.n_pos) Module.finrank_pos
end GlobalTheory.UPel.HT


