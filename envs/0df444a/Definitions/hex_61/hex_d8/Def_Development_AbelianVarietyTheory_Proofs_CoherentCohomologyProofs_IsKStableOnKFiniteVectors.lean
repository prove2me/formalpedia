-- Prove2me | Definitions.hex_61.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsKStableOnKFiniteVectors
-- name    : Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsKStableOnKFiniteVectors
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T03:42:56.600617+00:00
-- url     : https://prove2.me/theorems/61d8e84f-c178-516e-86b6-2dc23ef07043
-- title:
--   Is KStable On KFinite Vectors
-- statement:
--   Definitions and structural lemmas for Is KStable On KFinite Vectors, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/IsKStableOnKFiniteVectors.lean

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GlobalTheory.KFiniteVectors
open Formalism.MainNotions.S
variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
def kFiniteVectors (ε : Fin n → Bool) (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) : Submodule ℂ H where
  carrier := {v | IsKFin ε σ v}
  zero_mem' := by
    refine ⟨⊥, inferInstance, Submodule.zero_mem _, ?_⟩
    intro g _ x hx
    rw [Submodule.mem_bot] at hx ⊢
    rw [hx, map_zero]
  add_mem' := by
    rintro a b ⟨S, hS, ha, hSK⟩ ⟨T, hT, hb, hTK⟩
    refine ⟨S ⊔ T, inferInstance, Submodule.add_mem_sup ha hb, ?_⟩
    intro g hg x hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add]
    exact Submodule.add_mem_sup (hSK g hg y hy) (hTK g hg z hz)
  smul_mem' := by
    rintro c a ⟨S, hS, ha, hSK⟩
    exact ⟨S, hS, S.smul_mem c ha, hSK⟩
end GlobalTheory.KFiniteVectors


