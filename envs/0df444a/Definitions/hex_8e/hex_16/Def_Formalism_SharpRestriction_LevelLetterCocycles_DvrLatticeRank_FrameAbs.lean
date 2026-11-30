-- Prove2me | Definitions.hex_8e.hex_16.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FrameAbs
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FrameAbs
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T05:24:29.980088+00:00
-- url     : https://prove2.me/theorems/8e161275-ca73-4fb8-b1f4-aab567634b83
-- title:
--   Frame Abs
-- statement:
--   Definitions and structural lemmas for Frame Abs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/FrameAbs.lean

import Mathlib
import Definitions.hex_db.hex_52.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CapelliComplements_FirstLemmaO
import Definitions.hex_aa.hex_be.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CapelliComplements_FirstLemmaJ
import Definitions.hex_88.hex_c4.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CapelliComplements_FirstLemmaI
import Definitions.hex_bb.hex_3f.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CapelliComplements_FirstLemmaB
import Theorems.hex_12.hex_81.Thm_Bl_FirstLemmaB_goal1
import Theorems.hex_52.hex_f1.Thm_Bl_MatrixMapSmul_goal1
import Theorems.hex_fd.hex_1a.Thm_Bl_MatrixMapSub_goal1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace DualFramesAlt.FrameAbs
open Matrix
variable {A : Type*} [CommRing A] {d : ℕ}
def MatIn (I : Ideal A) (H : Matrix (Fin d) (Fin d) A) : Prop := by
  first | exact @Bl.FirstLemmaO.goal1 A ‹_› d I H | exact @Bl.FirstLemmaO.goal1 A ‹_› d I | exact @Bl.FirstLemmaO.goal1 A ‹_› d | exact @Bl.FirstLemmaO.goal1 A ‹_› | exact @Bl.FirstLemmaO.goal1 A | exact @Bl.FirstLemmaO.goal1
def IsFrame (σ : A →+* A) (Γ : Matrix (Fin d) (Fin d) A) (π c : A) (M : ℕ)
    (H : Matrix (Fin d) (Fin d) A) : Prop :=
  MatIn (Ideal.span {π}) (H - c • (1 : Matrix (Fin d) (Fin d) A)) ∧
    MatIn (Ideal.span {π ^ M}) (Γ * H.map σ - H)
def IsDualFrame (σ : A →+* A) (Γ : Matrix (Fin d) (Fin d) A) (π c : A) (M : ℕ)
    (F : Matrix (Fin d) (Fin d) A) : Prop :=
  MatIn (Ideal.span {π}) (F - c • (1 : Matrix (Fin d) (Fin d) A)) ∧
    MatIn (Ideal.span {π ^ M}) (F * Γ - F.map σ)
structure Hyp (O : Type*) [CommRing O] [Algebra O A] (σ : A →+* A) (Γ : Matrix (Fin d) (Fin d) A)
    (π : A) (ev : ℕ → A) : Prop where
  hσ : ∀ a : A, σ a - a ∈ (Ideal.span {π} : Ideal A)
  hΓ : MatIn (Ideal.span {π}) (Γ - 1)
  hΓunit : IsUnit Γ.det
  hπ : π ∈ nonZeroDivisors A
  hσπ : ∀ y : ℕ, σ (π ^ y) - (ev y + 1) * π ^ y ∈ (Ideal.span {π ^ (y + 1)} : Ideal A)
  hσev : ∀ y : ℕ, σ (ev y) = ev y
  hnzd : ∀ (y : ℕ) (a : A), 1 ≤ y → ev y * a ∈ (Ideal.span {π} : Ideal A) → a ∈ (Ideal.span {π} : Ideal A)
  hO : ∀ o : O, σ (algebraMap O A o) = algebraMap O A o
  hdec : ∀ a : A, ∃ o : O, a - algebraMap O A o ∈ (Ideal.span {π} : Ideal A)
  hinj : ∀ o : O, algebraMap O A o ∈ (Ideal.span {π} : Ideal A) → o = 0
  hev : ∀ y : ℕ, ∃ o : O, ev y = algebraMap O A o
section SlopeTestRemainingChoices
variable {I J : Ideal A} {X Y : Matrix (Fin d) (Fin d) A}
end SlopeTestRemainingChoices
section Core
variable {σ : A →+* A} {π : A} {ev : ℕ → A}
end Core
section Const
variable {O : Type*} [CommRing O] [Algebra O A] {σ : A →+* A} {Γ : Matrix (Fin d) (Fin d) A}
  {π : A} {ev : ℕ → A}
end Const
section Main
variable {O : Type*} [CommRing O] [Algebra O A] {σ : A →+* A} {Γ : Matrix (Fin d) (Fin d) A}
  {π : A} {ev : ℕ → A}
end Main
end DualFramesAlt.FrameAbs


