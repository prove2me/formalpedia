-- Prove2me | Definitions.hex_ca.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountUp
-- name    : Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountUp
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T09:57:34.643508+00:00
-- url     : https://prove2.me/theorems/ca6bee44-2c07-4d9c-9656-132a824a5a97
-- title:
--   Count Up
-- statement:
--   Definitions and structural lemmas for Count Up, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/CountUp.lean

import Definitions.hex_24.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountDefs
import Definitions.hex_29.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_LeAndHalfLeProdOneSubExpNegOfBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Function
abbrev Tgt (s r : ℕ) := (Fin (2 * s + 1 + 1) → Fin (r + 1) → ℤ) × (Fin r → ℤ) × ℕ
def Inter {r : ℕ} (mu : Fin (r + 1) → ℤ) (lam : Fin r → ℤ) : Prop :=
  ∀ i : Fin r, mu i.succ ≤ lam i ∧ lam i ≤ mu i.castSucc
open Classical in

def Gt {s r : ℕ} (LLk : ChainLetters (2 * s + 1)) (B : ℕ) (t : Tgt s r) : ℚ :=
  if IsChain LLk t.1 ∧ Inter (t.1 (Fin.last _)) t.2.1 ∧ t.2.2 ≤ B then wdim t.2.1 * (sdXi r (B - t.2.2) : ℚ) else 0
def kLetters {s : ℕ} (A0 : ℕ) (A C : Fin s → ℕ) : ChainLetters (2 * s + 1) where
  vec := fun a => decide ((a : ℕ) = 0 ∨ (a : ℕ) % 2 = 1)
  deg := fun a => if (a : ℕ) = 0 then A0 else
    if h : ((a : ℕ) - 1) / 2 < s then (if (a : ℕ) % 2 = 1 then A ⟨((a : ℕ) - 1) / 2, h⟩ else C ⟨((a : ℕ) - 1) / 2, h⟩) else 0
abbrev FinalTheorems (s r t : ℕ) := SegBlock s r × ((Fin t → ℕ) × ℕ) × (Fin (2 * s + 1 + 1) → Fin r → ℤ)
abbrev BD (C0 CE1 CE2 : ℝ) (X : Loc) (j : Fin (numSeg X.TT)) (m : ℝ) (b : SegBlock (segS X.TT j) X.m) :
    BlockData (2 * segS X.TT j + 1) :=
  blockData X.p (X.seg C0 CE1 CE2 j) (segATop X.TT X.aT j) (segAPlus X.TT X.aT j) m b
def SrcOK (C0 CE1 CE2 : ℝ) (X : Loc) [NeZero X.m] (j : Fin (numSeg X.TT)) (m : ℝ)
    (rz ry : Fin (segS X.TT j) → Fin (X.m + 1) → ℕ) (z : FinalTheorems (segS X.TT j) X.m (X.seg C0 CE1 CE2 j).t) : Prop :=
  (Kept X.p X.m (X.seg C0 CE1 CE2 j) (segATop X.TT X.aT j) z.1 ∧ z.1.rz = rz ∧ z.1.ry = ry) ∧
    (BD C0 CE1 CE2 X j m z.1).LevelOK z.2.1.1 z.2.1.2 ∧
    IsChain ((BD C0 CE1 CE2 X j m z.1).lettersAt z.2.1.1 z.2.1.2) z.2.2 ∧
    ChainOK (BD C0 CE1 CE2 X j m z.1).T.J (BD C0 CE1 CE2 X j m z.1).T.thr z.2.2
open Classical in

def Fs (C0 CE1 CE2 : ℝ) (X : Loc) [NeZero X.m] (j : Fin (numSeg X.TT)) (m : ℝ)
    (rz ry : Fin (segS X.TT j) → Fin (X.m + 1) → ℕ) (z : FinalTheorems (segS X.TT j) X.m (X.seg C0 CE1 CE2 j).t) : ℚ :=
  if SrcOK C0 CE1 CE2 X j m rz ry z then
    wdim (z.2.2 (Fin.last _)) * (sdXi X.m ((X.seg C0 CE1 CE2 j).bPlus - z.2.1.2) : ℚ) else 0
def mmLetters (C0 CE1 CE2 : ℝ) (X : Loc) (j : Fin (numSeg X.TT)) (rz ry : Fin (segS X.TT j) → Fin (X.m + 1) → ℕ) :
    ChainLetters (2 * segS X.TT j + 1) :=
  kLetters ((X.seg C0 CE1 CE2 j).A0 X.p).toNat
    (fun i => coarseA X.p (X.seg C0 CE1 CE2 j) (digitBlock rz ry) i)
    (fun i => coarseC X.p (X.seg C0 CE1 CE2 j) (segATop X.TT X.aT j) (digitBlock rz ry) i)
def MatchUpAt (C0 CYb Cde Ck CD Cb CE1 CE2 Cc : ℝ) : Prop :=
  ∀ (X : Loc) [NeZero X.m], D1num X → HIext C0 CYb Cde Ck CD Cb X → CBound Cc X →
    ∀ (j : Fin (numSeg X.TT)) (m : ℝ), 0 ≤ m →
    ∀ rz ry : Fin (segS X.TT j) → Fin (X.m + 1) → ℕ,
      DigitsOK X.p (X.seg C0 CE1 CE2 j) (segATop X.TT X.aT j) (digitBlock rz ry) →
      ∃ Φ : FinalTheorems (segS X.TT j) X.m (X.seg C0 CE1 CE2 j).t → Tgt (segS X.TT j) X.m,
        Set.InjOn Φ {z | SrcOK C0 CE1 CE2 X j m rz ry z} ∧
        ∀ z, SrcOK C0 CE1 CE2 X j m rz ry z →
          IsChain (mmLetters C0 CE1 CE2 X j rz ry) (Φ z).1 ∧ Inter ((Φ z).1 (Fin.last _)) (Φ z).2.1 ∧
            (Φ z).2.1 = z.2.2 (Fin.last _) ∧ (Φ z).2.2 = z.2.1.2
def RestMatchUp : Prop := TransportedAlt fun C0 CYb Cde Ck CD Cb CE1 CE2 _ Cc => MatchUpAt C0 CYb Cde Ck CD Cb CE1 CE2 Cc
end Formalism.MainNotions.ColumnSystems.Pf


