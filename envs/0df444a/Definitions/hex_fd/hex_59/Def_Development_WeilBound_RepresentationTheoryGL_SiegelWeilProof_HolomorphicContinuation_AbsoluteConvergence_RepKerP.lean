-- Prove2me | Definitions.hex_fd.hex_59.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_RepKerP
-- name    : Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_RepKerP
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T03:58:37.788986+00:00
-- url     : https://prove2.me/theorems/fd591839-858e-5369-b412-b8b04bd80b02
-- title:
--   Rep Ker P
-- statement:
--   Definitions and structural lemmas for Rep Ker P, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/RepKerP.lean

import Mathlib
import Definitions.hex_04.hex_6b.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_ProjSt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
namespace PositivityTheory.Rg.Sw.AbsSt.Proj
namespace RK
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] [T2Space H]
  [MeasurableSpace H] [BorelSpace H] (μ : Measure H) [μ.IsHaarMeasure]
def ip (u w : H → ℂ) : ℂ := ∫ y, star (u y) * w y ∂μ
variable {N : ℕ} (φ : Fin N → H → ℂ)
def gram : Matrix (Fin N) (Fin N) ℂ := fun i j => ip μ (φ i) (φ j)
def coef (g : H → ℂ) : Fin N → ℂ := (gram μ φ)⁻¹ *ᵥ fun j => ip μ (φ j) g
def proj (g : H → ℂ) : H → ℂ := fun x => ∑ i, coef μ φ g i * φ i x
end RK
end PositivityTheory.Rg.Sw.AbsSt.Proj


