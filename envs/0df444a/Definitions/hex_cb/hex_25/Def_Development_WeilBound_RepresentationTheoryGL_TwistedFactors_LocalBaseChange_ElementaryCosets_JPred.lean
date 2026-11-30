-- Prove2me | Definitions.hex_cb.hex_25.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_LocalBaseChange_ElementaryCosets_JPred
-- name    : Development_WeilBound_RepresentationTheoryGL_TwistedFactors_LocalBaseChange_ElementaryCosets_JPred
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T05:42:58.763882+00:00
-- url     : https://prove2.me/theorems/cb251cff-f763-53e0-b3bd-23c38d61c71b
-- title:
--   JPred
-- statement:
--   Definitions and structural lemmas for JPred, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/TwistedFactors/LocalBaseChange/ElementaryCosets/JPred.lean

import Mathlib
import Definitions.hex_af.hex_fe.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_LocalBaseChange_ElementaryCosets_CosetMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL ValuativeRel
namespace PositivityTheory.Lbc
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable (k) in

def JPred (N m : ℕ) (K : Fin N → Subgroup kˣ) (g : GL (Fin N) k) : Prop :=
  (∀ i, ∃ x ∈ K i, (g : Matrix (Fin N) (Fin N) k) i i = x) ∧
    ∀ i j, i ≠ j → valuation k ((g : Matrix (Fin N) (Fin N) k) i j) ≤ uniformizer k ^ m
variable (k) in

def KHyp (N m : ℕ) (K : Fin N → Subgroup kˣ) : Prop :=
  1 ≤ m ∧ (∀ i, IsOpen (K i : Set kˣ)) ∧ (∀ i, ∀ x ∈ K i, valuation k (x : k) = 1) ∧
    ∀ i (x : kˣ), valuation k ((x : k) - 1) ≤ uniformizer k ^ (2 * m) → x ∈ K i
end PositivityTheory.Lbc
end


