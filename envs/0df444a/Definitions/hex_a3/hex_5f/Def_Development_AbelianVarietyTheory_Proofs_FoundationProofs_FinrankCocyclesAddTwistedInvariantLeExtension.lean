-- Prove2me | Definitions.hex_a3.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinrankCocyclesAddTwistedInvariantLeExtension
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinrankCocyclesAddTwistedInvariantLeExtension
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T16:06:27.85148+00:00
-- url     : https://prove2.me/theorems/a35fcf89-87ec-5786-ab77-2db26cbdd165
-- title:
--   Finrank Cocycles Add Twisted Invariant Le Extension
-- statement:
--   Definitions and structural lemmas for Finrank Cocycles Add Twisted Invariant Le Extension, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FinrankCocyclesAddTwistedInvariantLeExtension.lean

import Mathlib
import Definitions.hex_cf.hex_04.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemTwInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.HeckeFamilyMatrices.CocBound
variable {G : Type} [Group G] {E : Type} [AddCommGroup E] [Module ℂ E]
def extnToCocyc (Γ : Subgroup G) (ρ : G → E →ₗ[ℂ] E) (s : G) : extn Γ ρ s →ₗ[ℂ] cocyc Γ ρ where
  toFun u := ⟨fun γ => u.1 γ - u.1 1, fun γ δ => by
    have := u.2.1 γ γ.2 δ
    simp only [Subgroup.coe_mul]
    rw [← this]; abel⟩
  map_add' u v := by
    apply Subtype.ext; funext γ
    simp only [Submodule.coe_add, Pi.add_apply]
    abel
  map_smul' c u := by
    apply Subtype.ext; funext γ
    simp [smul_sub]
end GlobalTheory.HeckeFamilyMatrices.CocBound


