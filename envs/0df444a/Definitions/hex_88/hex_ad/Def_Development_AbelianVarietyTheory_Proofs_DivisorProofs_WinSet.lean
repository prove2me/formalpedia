-- Prove2me | Definitions.hex_88.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WinSet
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_WinSet
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T12:53:43.142178+00:00
-- url     : https://prove2.me/theorems/88ad1d45-5614-5beb-a158-ee6bec64e103
-- title:
--   Win Set
-- statement:
--   Definitions and structural lemmas for Win Set, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WinSet.lean

import Mathlib
import Definitions.hex_b1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperFact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.FlagPoly GlobalTheory.FlagForm
noncomputable section
namespace GlobalTheory.FlagCurve
def winSet (ι : Type) [Fintype ι] (N j : ℕ) : Finset (ι × Fin N × Fin N) :=
  Finset.univ.filter fun p => p.2.1 < p.2.2 ∧ ((p.2.2 : ℕ) < j ∨ j ≤ (p.2.1 : ℕ))
def crSet (ι : Type) [Fintype ι] (N j : ℕ) : Finset (ι × Fin N × Fin N) :=
  Finset.univ.filter fun p => p.2.1 < p.2.2 ∧ (p.2.1 : ℕ) < j ∧ j ≤ (p.2.2 : ℕ)
def mono {σ : Type} [DecidableEq σ] (R : Finset σ) : σ →₀ ℕ := ∑ s ∈ R, Finsupp.single s 1
end GlobalTheory.FlagCurve


