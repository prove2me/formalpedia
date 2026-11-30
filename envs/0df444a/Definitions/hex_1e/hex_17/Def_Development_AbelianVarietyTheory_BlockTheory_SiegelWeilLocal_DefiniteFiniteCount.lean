-- Prove2me | Definitions.hex_1e.hex_17.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_DefiniteFiniteCount
-- name    : Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_DefiniteFiniteCount
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T03:57:31.527365+00:00
-- url     : https://prove2.me/theorems/1e17f95f-fc9f-425b-983d-084790104b31
-- title:
--   Definite Finite Count
-- statement:
--   Definitions and structural lemmas for Definite Finite Count, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/SiegelWeilLocal/DefiniteFiniteCount.lean

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory
namespace GlobalTheory.IndefiniteRowSideFullHecke.DefiniteFiniteCount
open Formalism.MainNotions.S GlobalTheory.Count
def DefiniteHyp (B : RowsAut) (d : InfinitePlace B.I.F → ℝ) (p : ℕ) : Prop :=
  IsDSData B d ∧ SigIs B p 0 ∧ 1 ≤ p ∧ 1 ≤ B.g ∧ B.g₀.Prime ∧ 4 * B.I.n < B.g₀ ∧
    (Ideal.primesOver (Ideal.span {(B.g₀ : ℤ)}) (𝓞 B.I.E)).ncard = Module.finrank ℚ B.I.E
def DefiniteCount : Prop :=
  ∀ (B : RowsAut) (d : InfinitePlace B.I.F → ℝ) (p : ℕ), DefiniteHyp B d p →
    (B.D : ℝ) = mainTerm B d
def DefiniteCountFin : Prop :=
  ∀ (B : RowsAut) (d : InfinitePlace B.I.F → ℝ) (p : ℕ), DefiniteHyp B d p →
    FiniteDimensional ℂ (B.I.eHom B.σs B.μf B.fund B.R B.Re) ∧
      B.I.muA B.μf B.fund ≠ ⊤ ∧ (B.D : ℝ) = mainTerm B d
end GlobalTheory.IndefiniteRowSideFullHecke.DefiniteFiniteCount


