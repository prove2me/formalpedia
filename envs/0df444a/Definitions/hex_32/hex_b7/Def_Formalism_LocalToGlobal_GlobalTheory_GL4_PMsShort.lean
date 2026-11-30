-- Prove2me | Definitions.hex_32.hex_b7.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PMsShort
-- name    : Formalism_LocalToGlobal_GlobalTheory_GL4_PMsShort
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-30T16:00:05.226476+00:00
-- url     : https://prove2.me/theorems/32b7a748-649d-5d2e-b60c-e256272909ed
-- title:
--   PMs Short
-- statement:
--   Definitions and structural lemmas for PMs Short, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PMsShort.lean

import Definitions.hex_f8.hex_1d.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PMsGram
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions NumberField Formalism.MainNotions.flipTwoThree
section Short
variable {E : Type} [Field E] [NumberField E] [StarRing E]
end Short
section ShortRecord
attribute [local instance] Formalism.BasicNotions.Host.cmStar
def radiusSq (D : D7) (u : D.what₂.Word) (C₀ : ℝ) (n : ℕ) : ℝ :=
  C₀ * D.R.f * (n : ℝ) ^ 2 * D.host.v ^ 2 * (Tu D u : ℝ) ^ 2
def msRho (D : D7) (u : D.what₂.Word) (C₀ : ℝ) (n : ℕ) : ℝ := radiusSq D u C₀ n
def coordinateLogBound (D : D7) (u : D.what₂.Word) (C₀ : ℝ) (n : ℕ) : ℝ :=
  4 * D.R.f * n * ((n : ℝ) + 1) * (Real.log (radiusSq D u C₀ n) / 2)
def ShortAt (D : D7) (u : D.what₂.Word) (C₀ : ℝ) (S : HSpace D.host.E) (q n : ℕ) : Prop :=
  ShortFrame S q (msRho D u C₀ n) ∧ CSAt S ∧ CoordCount S q (msRho D u C₀ n) (coordinateLogBound D u C₀ n)
end ShortRecord
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
end


