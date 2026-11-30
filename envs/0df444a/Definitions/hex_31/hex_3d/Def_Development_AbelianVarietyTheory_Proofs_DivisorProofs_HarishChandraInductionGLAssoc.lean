-- Prove2me | Definitions.hex_31.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraInductionGLAssoc
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraInductionGLAssoc
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T12:30:01.722842+00:00
-- url     : https://prove2.me/theorems/313d206c-d30b-5bba-a326-67dcee4b4b86
-- title:
--   Harish Chandra Induction GLAssoc
-- statement:
--   Definitions and structural lemmas for Harish Chandra Induction GLAssoc, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarishChandraInductionGLAssoc.lean

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_6c.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBlockParabolicSubgroupLeviProjectionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.Shin.HcAssoc
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
variable {F : Type} [Field F]
def InParM (a : ℕ) {n : ℕ} (M : Matrix (Fin n) (Fin n) F) : Prop :=
  ∀ i j : Fin n, (j : ℕ) < a → a ≤ (i : ℕ) → M i j = 0
def hcT [Fintype F] (a b : ℕ) (Φ : GL (Fin a) F → GL (Fin b) F → ℂ) (n : ℕ) (x : GL (Fin n) F) : ℂ :=
  ∑ y : GL (Fin n) F, if InPar a (y⁻¹ * x * y) then
    Φ (tlG a (y⁻¹ * x * y)) (brG a b (y⁻¹ * x * y)) else 0
def blk0 (a b : ℕ) (α : GL (Fin a) F → ℂ) (β : GL (Fin b) F → ℂ) (n : ℕ) (z : GL (Fin n) F) : ℂ :=
  if InPar a z then α (tlG a z) * β (brG a b z) else 0
end GlobalTheory.Shin.HcAssoc


