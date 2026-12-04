-- Prove2me | Definitions.hex_35.hex_7d.Def_Formalism_LocalToGlobal_ThresholdSelection
-- name    : Formalism_LocalToGlobal_ThresholdSelection
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T20:05:33.164165+00:00
-- url     : https://prove2.me/theorems/357da1b3-45db-5542-a0fe-d34aa8f1b2a1
-- title:
--   Threshold Selection
-- statement:
--   Definitions and structural lemmas for Threshold Selection, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ThresholdSelection.lean

import Definitions.hex_b9.hex_ef.Def_Formalism_LocalToGlobal_ClassRec
import Theorems.hex_a3.hex_da.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_x1__a3dada

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions
namespace Formalism.L2
def TSelF {eps : ℝ} (Fm : FamP eps) : Type _ :=
  Σ' x0 : ℝ, ∀ x (hx : Fm.x1 < x), x0 ≤ x → ∀ i : Fm.Ix x, RecT (Fm.ex x hx i)
def TSel (𝒞 : FamClass) : Type _ := ∀ {eps : ℝ} (Fm : FamP eps), 𝒞 Fm → TSelF Fm
def thresholdSelection : TSel LayerTwoFamilyClass := fun _ h =>
  ⟨Classical.choose h.1, fun x hx h0 i => Classical.choice (Classical.choose_spec h.1 x hx h0 i)⟩
def TSel.ofSub {𝒞 : FamClass} (hs : ∀ {eps : ℝ} (Fm : FamP eps), 𝒞 Fm → LayerTwoFamilyClass Fm) : TSel 𝒞 := fun Fm h => thresholdSelection Fm (hs Fm h)
end Formalism.L2
end


