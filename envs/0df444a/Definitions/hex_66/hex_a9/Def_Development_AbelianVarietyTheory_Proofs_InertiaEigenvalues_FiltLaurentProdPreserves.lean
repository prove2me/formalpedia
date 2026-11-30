-- Prove2me | Definitions.hex_66.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiltLaurentProdPreserves
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiltLaurentProdPreserves
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T11:08:06.736404+00:00
-- url     : https://prove2.me/theorems/66a9dda0-458b-447d-814d-5ff71dc6818f
-- title:
--   Filt Laurent Prod Preserves
-- statement:
--   Definitions and structural lemmas for Filt Laurent Prod Preserves, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FiltLaurentProdPreserves.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries
namespace GlobalTheory
noncomputable def filtLaurentDiag {L : Type} [Field L] (w : ℕ → L) : Module.End L L⟦X⟧ where
  toFun f := PowerSeries.mk fun i => w i * coeff i f
  map_add' f g := by ext i; simp [mul_add]
  map_smul' a f := by ext i; simp [mul_left_comm]
end GlobalTheory


