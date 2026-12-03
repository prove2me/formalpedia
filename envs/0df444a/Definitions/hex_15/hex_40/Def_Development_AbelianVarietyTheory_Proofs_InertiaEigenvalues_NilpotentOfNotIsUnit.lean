-- Prove2me | Definitions.hex_15.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NilpotentOfNotIsUnit
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NilpotentOfNotIsUnit
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T08:25:56.642232+00:00
-- url     : https://prove2.me/theorems/15408869-f7c8-53ed-89f1-236db149683c
-- title:
--   Nilpotent Of Not Is Unit
-- statement:
--   Definitions and structural lemmas for Nilpotent Of Not Is Unit, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NilpotentOfNotIsUnit.lean

import Mathlib
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Per Ideal Finset
namespace GlobalTheory.Per.AinfComplete
section General
variable {A : Type*} [CommRing A]
def Summ (y : A) : Prop :=
  ∀ b : ℕ → A, ∃ L, ∀ n, L - ∑ i ∈ range n, y ^ i * b i ∈ span {y ^ n}
def Tails (y : A) : Prop := ∀ b : ℕ → A, ∃ t : ℕ → A, ∀ n, b n = t n - y * t (n + 1)
end General
section Perf
variable {p : ℕ} [hp : Fact p.Prime] {R : Type*} [CommRing R] [CharP R p]
end Perf
section Witt
open WittVector
variable {p : ℕ} [hp : Fact p.Prime] {R : Type*} [CommRing R] [CharP R p] [PerfectRing R p]
end Witt
end GlobalTheory.Per.AinfComplete


