-- Prove2me | Definitions.hex_9b.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectorGridScalarOfProjectorScalar
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectorGridScalarOfProjectorScalar
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T16:00:19.973155+00:00
-- url     : https://prove2.me/theorems/9be39dfd-1ddb-5e3a-a8eb-6dbdf9072856
-- title:
--   Projector Grid Scalar Of Projector Scalar
-- statement:
--   Definitions and structural lemmas for Projector Grid Scalar Of Projector Scalar, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectorGridScalarOfProjectorScalar.lean

import Mathlib
import Definitions.hex_c9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaSchur
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply


set_option autoImplicit false
open GlobalTheory.LeviCut
noncomputable section
namespace GlobalTheory.LeviCut.GridScalarProof
variable {V : Type} [AddCommGroup V] [Module ℚ V]
def vanSub (N : ℕ) (e : ℕ → ℕ → Module.End ℚ V) (lam : ℕ → ℤ) (s : Finset ℕ) :
    Submodule ℚ (Module.End ℚ V) where
  carrier := {U | ∀ (μ : ℕ → ℤ) (x : V), IsWt N e μ x → ∑ c ∈ s, μ c < ∑ c ∈ s, lam c → U x = 0}
  add_mem' := by
    intro U W hU hW μ x hx hlt
    simp [hU μ x hx hlt, hW μ x hx hlt]
  zero_mem' := by
    intro μ x _ _
    simp
  smul_mem' := by
    intro r U hU μ x hx hlt
    simp [hU μ x hx hlt]
end GlobalTheory.LeviCut.GridScalarProof
namespace GlobalTheory.LeviCut
end GlobalTheory.LeviCut


