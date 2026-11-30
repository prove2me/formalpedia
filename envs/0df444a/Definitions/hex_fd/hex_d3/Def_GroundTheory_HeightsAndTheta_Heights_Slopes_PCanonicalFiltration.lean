-- Prove2me | Definitions.hex_fd.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_Slopes_PCanonicalFiltration
-- name    : GroundTheory_HeightsAndTheta_Heights_Slopes_PCanonicalFiltration
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T09:09:47.660158+00:00
-- url     : https://prove2.me/theorems/fdd3f11c-9ba5-5870-8e6a-2268056ca38c
-- title:
--   PCanonical Filtration
-- statement:
--   Definitions and structural lemmas for PCanonical Filtration, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Slopes/PCanonicalFiltration.lean

import Mathlib
import Definitions.hex_15.hex_e5.Def_GroundTheory_HeightsAndTheta_Heights_Slopes
import Definitions.hex_f0.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_Slopes_StatementsSupInf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights
open NumberField
noncomputable section
namespace CanonicalFiltration
variable {K : Type} [Field K] [NumberField K] (E : HermitianBundle.{0} K)
def saturation (G : Submodule (𝓞 K) E.carrier) : Submodule (𝓞 K) E.carrier where
  carrier := {x | ∃ a : 𝓞 K, a ≠ 0 ∧ a • x ∈ G}
  add_mem' := by
    rintro x y ⟨a, ha, hx⟩ ⟨b, hb, hy⟩
    refine ⟨a * b, mul_ne_zero ha hb, ?_⟩
    have h1 : (a * b) • x = b • (a • x) := by rw [mul_comm, mul_smul]
    have h2 : (a * b) • y = a • (b • y) := by rw [mul_smul]
    rw [smul_add, h1, h2]
    exact G.add_mem (G.smul_mem b hx) (G.smul_mem a hy)
  zero_mem' := ⟨1, one_ne_zero, by rw [smul_zero]; exact G.zero_mem⟩
  smul_mem' := by
    rintro c x ⟨a, ha, hx⟩
    refine ⟨a, ha, ?_⟩
    rw [smul_comm]
    exact G.smul_mem c hx
structure IsCanonicalFrom (F : Submodule (𝓞 K) E.carrier) {m : ℕ}
    (f : Fin (m + 1) → Submodule (𝓞 K) E.carrier) : Prop where
  bot : f 0 = F
  top : f (Fin.last m) = ⊤
  strictMono : StrictMono f
  saturated : ∀ i, E.Saturated (f i)
  semistable : ∀ (i : Fin m) (G : Submodule (𝓞 K) E.carrier), f i.castSucc < G → G ≤ f i.succ →
    E.relSlope (f i.castSucc) G ≤ E.relSlope (f i.castSucc) (f i.succ)
  anti : StrictAnti fun i : Fin m ↦ E.relSlope (f i.castSucc) (f i.succ)
theorem isCanonicalFrom_bot_iff {m : ℕ} (f : Fin (m + 1) → Submodule (𝓞 K) E.carrier) :
    IsCanonicalFrom E ⊥ f ↔ E.IsCanonicalFiltration f :=
  ⟨fun h ↦ ⟨h.bot, h.top, h.strictMono, h.saturated, h.semistable, h.anti⟩,
    fun h ↦ ⟨h.bot, h.top, h.strictMono, h.saturated, h.semistable, h.anti⟩⟩
end CanonicalFiltration
example (K : Type) [Field K] [NumberField K] :
    CanonicalFiltration.IsCanonicalFrom (HermitianBundle.integers K) ⊥
      (trivialFlag (HermitianBundle.integers K)) :=
  (CanonicalFiltration.isCanonicalFrom_bot_iff _ _).mpr (isCanonicalFiltration_integers K)
end
end GroundTheory.Heights₂.Heights


