-- Prove2me | Definitions.hex_83.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RelativeFormsMapMemSpan
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RelativeFormsMapMemSpan
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T20:48:36.159288+00:00
-- url     : https://prove2.me/theorems/8358601e-076f-582f-a923-914ca7fd4150
-- title:
--   Relative Forms Map Mem Span
-- statement:
--   Definitions and structural lemmas for Relative Forms Map Mem Span, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RelativeFormsMapMemSpan.lean

import Mathlib
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing
import Definitions.hex_24.hex_24.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MonLNegMul
import Definitions.hex_96.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExceptionalIdealLeSpanPosDegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CrystallineSemistableComparison.Onto GlobalTheory.CompanionTheory.SurjectionOntoH4
namespace GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSub
variable {K : Type} [Field K] {n d : ℕ}
def goodSpan (K : Type) [Field K] (n d : ℕ) (S : Finset (Fin d)) (a : ℕ) : Submodule K (Om K (Lr K n d) a) :=
  Submodule.span K {w : Om K (Lr K n d) a | ∃ (g : Gam n d) (D : {D : Finset (E n d) // D.card = a}),
    good g D.1 ∧ Tset g D.1 ⊆ S ∧ w = monW K g D}
def MonS (K : Type) [Field K] (n : ℕ) {d : ℕ} (S : Finset (Fin d)) (q : Prop) : Set (R0 K n d S) :=
  {y | ∃ (g : Gam n d) (hg : g ∈ (cone S : AddSubmonoid (Gam n d))), (q → 1 ≤ tdeg g) ∧ y = mon K g hg}
section Generic
variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A]
end Generic
end GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSub


