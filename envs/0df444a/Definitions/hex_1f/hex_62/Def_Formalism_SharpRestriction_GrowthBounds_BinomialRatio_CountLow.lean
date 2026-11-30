-- Prove2me | Definitions.hex_1f.hex_62.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountLow
-- name    : Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountLow
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T10:40:58.078442+00:00
-- url     : https://prove2.me/theorems/1f62220a-b66e-4d2f-8c14-cddc646d451a
-- title:
--   Count Low
-- statement:
--   Definitions and structural lemmas for Count Low, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/CountLow.lean

import Definitions.hex_24.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountDefs
import Definitions.hex_3d.hex_43.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FirstCoefficientFacts
import Definitions.hex_29.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_LeAndHalfLeProdOneSubExpNegOfBounds
import Definitions.hex_ca.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountUp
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
open Formalism.MainNotions.G Finset
def IsPair {s r : ℕ} (A : ℕ) (Ai Ci : Fin s → ℕ) (mu : Fin (2 * s + 1 + 1) → Fin (r + 1) → ℤ) (lam : Fin r → ℤ) : Prop :=
  IsChain (kLetters A Ai Ci) mu ∧ Inter (mu (Fin.last _)) lam
section Data
variable {s r : ℕ} (mu : Fin (2 * s + 1 + 1) → Fin (r + 1) → ℤ) (lam : Fin r → ℤ)
def pairC (l : ℕ) : ℤ := mu (finPos (2 * s + 1) (2 * l + 1)) 0
def pairTail (n : ℕ) : ℤ := ∑ t : Fin r, mu (finPos (2 * s + 1) n) t.succ
def pairRho [NeZero r] (i : ℕ) : ℤ := mu (finPos (2 * s + 1) (2 * i + 2)) (0 : Fin r).succ
def pairO (Ai : Fin s → ℕ) (i : Fin s) : ℤ := pairC mu i + Ai i - pairC mu (i + 1)
def pairW (i : ℕ) : ℤ := pairTail mu (2 * i + 2) - pairTail mu (2 * i + 1)
def pairSg (Ai : Fin s → ℕ) (i : Fin s) : ℤ := pairO mu Ai i - pairW mu i
def pairN (i : ℕ) : ℤ := -(if h : r - s + i < r then lam ⟨r - s + i, h⟩ else 0)
def pairD : ℤ := ∑ t, lam t - pairTail mu (2 * s + 1)
end Data
def KeptPair (p : ℕ) (La : ℝ) {s r : ℕ} [NeZero r] (Ai Ci : Fin s → ℕ) (mu : Fin (2 * s + 1 + 1) → Fin (r + 1) → ℤ)
    (lam : Fin r → ℤ) : Prop :=
  ∀ i : Fin s,
    ((pairO mu Ai i - pairRho mu i : ℤ) : ℝ) + 4 * ((Ai i : ℝ) + r) / (p : ℝ) ^ 2 ≤
        La * max ((pairC mu i : ℤ) : ℝ) (Ai i : ℝ) / ((r : ℝ) + 1) ∧
      (Ci i : ℝ) * (1 - La / ((r : ℝ) + 1)) ≤ ((pairN (s := s) lam i : ℤ) : ℝ)
open Classical in

def keptPairSum (p : ℕ) (La : ℝ) {s r : ℕ} [NeZero r] (A : ℕ) (Ai Ci : Fin s → ℕ) : ℚ :=
  ∑ᶠ x : (Fin (2 * s + 1 + 1) → Fin (r + 1) → ℤ) × (Fin r → ℤ),
    if IsPair A Ai Ci x.1 x.2 ∧ KeptPair p La Ai Ci x.1 x.2 then wdim x.2 else 0
abbrev clA (C0 CE1 CE2 : ℝ) (X : Loc) (j : Fin (numSeg X.TT)) (rz ry : Fin (segS X.TT j) → Fin (X.m + 1) → ℕ) :
    Fin (segS X.TT j) → ℕ := fun i => coarseA X.p (X.seg C0 CE1 CE2 j) (digitBlock rz ry) i
abbrev clC (C0 CE1 CE2 : ℝ) (X : Loc) (j : Fin (numSeg X.TT)) (rz ry : Fin (segS X.TT j) → Fin (X.m + 1) → ℕ) :
    Fin (segS X.TT j) → ℕ := fun i => coarseC X.p (X.seg C0 CE1 CE2 j) (segATop X.TT X.aT j) (digitBlock rz ry) i
def TailAt (C0 CYb Cde Ck CD Cb CE1 CE2 Cc : ℝ) : Prop :=
  ∀ (X : Loc) [NeZero X.m], D1num X → HIext C0 CYb Cde Ck CD Cb X → CBound Cc X →
    ∀ (j : Fin (numSeg X.TT)) (rz ry : Fin (segS X.TT j) → Fin (X.m + 1) → ℕ),
      DigitsOK X.p (X.seg C0 CE1 CE2 j) (segATop X.TT X.aT j) (digitBlock rz ry) →
      ∀ A : ℕ, ((X.seg C0 CE1 CE2 j).A0 X.p : ℝ) * (1 - X.N1 * X.La C0 / X.k) ≤ (A : ℝ) →
        (A : ℝ) ≤ ((X.seg C0 CE1 CE2 j).A0 X.p : ℝ) →
        (1 - Real.exp (-(X.La C0) / 8)) *
            (dimMM (X.m + 1) (A : ℤ) (clA C0 CE1 CE2 X j rz ry) (clC C0 CE1 CE2 X j rz ry) : ℝ) ≤
          ((keptPairSum X.p (X.La C0) (r := X.m) A (clA C0 CE1 CE2 X j rz ry) (clC C0 CE1 CE2 X j rz ry) : ℚ) : ℝ)
def MatchAt (C0 CYb Cde Ck CD Cb CE1 CE2 Cc : ℝ) : Prop :=
  ∀ (X : Loc) [NeZero X.m], D1num X → HIext C0 CYb Cde Ck CD Cb X → CBound Cc X →
    ∀ (j : Fin (numSeg X.TT)) (m : ℝ), 0 ≤ m →
    (⌈m⌉₊ : ℝ) ≤ ((X.seg C0 CE1 CE2 j).A0 X.p : ℝ) * X.N1 * X.La C0 / X.k →
    ∀ rz ry : Fin (segS X.TT j) → Fin (X.m + 1) → ℕ,
      DigitsOK X.p (X.seg C0 CE1 CE2 j) (segATop X.TT X.aT j) (digitBlock rz ry) →
      keptPairSum X.p (X.La C0) (r := X.m) ((X.seg C0 CE1 CE2 j).A0 X.p - (⌈m⌉₊ : ℤ)).toNat
          (clA C0 CE1 CE2 X j rz ry) (clC C0 CE1 CE2 X j rz ry) *
        (∑ jp ∈ range (⌊X.La C0 * ((X.seg C0 CE1 CE2 j).bPlus : ℝ) / X.k⌋₊ + 1),
          (sdXi X.m ((X.seg C0 CE1 CE2 j).bPlus - jp) : ℚ)) ≤
      chainCount C0 CE1 CE2 X j m rz ry
def RestTail : Prop := TransportedAlt fun C0 CYb Cde Ck CD Cb CE1 CE2 _ Cc => TailAt C0 CYb Cde Ck CD Cb CE1 CE2 Cc
def RestMatch : Prop := TransportedAlt fun C0 CYb Cde Ck CD Cb CE1 CE2 _ Cc => MatchAt C0 CYb Cde Ck CD Cb CE1 CE2 Cc
def TgtOK (C0 CE1 CE2 : ℝ) (X : Loc) [NeZero X.m] (j : Fin (numSeg X.TT)) (m : ℝ)
    (rz ry : Fin (segS X.TT j) → Fin (X.m + 1) → ℕ) (t : Tgt (segS X.TT j) X.m) : Prop :=
  (IsPair ((X.seg C0 CE1 CE2 j).A0 X.p - (⌈m⌉₊ : ℤ)).toNat (clA C0 CE1 CE2 X j rz ry) (clC C0 CE1 CE2 X j rz ry) t.1 t.2.1 ∧
    KeptPair X.p (X.La C0) (clA C0 CE1 CE2 X j rz ry) (clC C0 CE1 CE2 X j rz ry) t.1 t.2.1) ∧
    t.2.2 ≤ ⌊X.La C0 * ((X.seg C0 CE1 CE2 j).bPlus : ℝ) / X.k⌋₊
def MatchLowAt (C0 CYb Cde Ck CD Cb CE1 CE2 Cc : ℝ) : Prop :=
  ∀ (X : Loc) [NeZero X.m], D1num X → HIext C0 CYb Cde Ck CD Cb X → CBound Cc X →
    ∀ (j : Fin (numSeg X.TT)) (m : ℝ), 0 ≤ m →
    (⌈m⌉₊ : ℝ) ≤ ((X.seg C0 CE1 CE2 j).A0 X.p : ℝ) * X.N1 * X.La C0 / X.k →
    ∀ rz ry : Fin (segS X.TT j) → Fin (X.m + 1) → ℕ,
      DigitsOK X.p (X.seg C0 CE1 CE2 j) (segATop X.TT X.aT j) (digitBlock rz ry) →
      ∃ Ψ : Tgt (segS X.TT j) X.m → FinalTheorems (segS X.TT j) X.m (X.seg C0 CE1 CE2 j).t,
        Set.InjOn Ψ {t | TgtOK C0 CE1 CE2 X j m rz ry t} ∧
        ∀ t, TgtOK C0 CE1 CE2 X j m rz ry t →
          SrcOK C0 CE1 CE2 X j m rz ry (Ψ t) ∧ (Ψ t).2.2 (Fin.last _) = t.2.1 ∧ (Ψ t).2.1.2 = t.2.2
def RestMatchLow : Prop := TransportedAlt fun C0 CYb Cde Ck CD Cb CE1 CE2 _ Cc => MatchLowAt C0 CYb Cde Ck CD Cb CE1 CE2 Cc
def pairChain {s r : ℕ} (mu : Fin (2 * s + 1 + 1) → Fin (r + 1) → ℤ) (lam : Fin r → ℤ) :
    Fin (2 * s + 1 + 1) → Fin r → ℤ :=
  fun n => if h : (n : ℕ) < 2 * s + 1 then (fun t => mu ⟨(n : ℕ) + 1, by omega⟩ t.succ) else lam
def pairBlock {s r : ℕ} (S : SegData s) (rz ry : Fin s → Fin (r + 1) → ℕ) (Ai : Fin s → ℕ)
    (mu : Fin (2 * s + 1 + 1) → Fin (r + 1) → ℤ) (lam : Fin r → ℤ) (jp : ℕ) : SegBlock s r where
  rz := rz
  ry := ry
  o := fun i => if (i : ℕ) < S.sigma then 0 else (pairO mu Ai i).toNat
  w := fun i => if (i : ℕ) < S.sigma then (pairW mu i).toNat else 0
  sg := fun i => if (i : ℕ) < S.sigma then (pairSg mu Ai i).toNat else 0
  oPlus := (pairD mu lam).toNat + jp
def pairLevel {s r : ℕ} (S : SegData s) (Ai : Fin s → ℕ) (mu : Fin (2 * s + 1 + 1) → Fin (r + 1) → ℤ) : Fin S.t → ℕ :=
  fun l => (pairSg mu Ai (uTop S l)).toNat
def pairMap (C0 CE1 CE2 : ℝ) (X : Loc) (j : Fin (numSeg X.TT)) (rz ry : Fin (segS X.TT j) → Fin (X.m + 1) → ℕ)
    (t : Tgt (segS X.TT j) X.m) : FinalTheorems (segS X.TT j) X.m (X.seg C0 CE1 CE2 j).t :=
  (pairBlock (X.seg C0 CE1 CE2 j) rz ry (clA C0 CE1 CE2 X j rz ry) t.1 t.2.1 t.2.2,
    (pairLevel (X.seg C0 CE1 CE2 j) (clA C0 CE1 CE2 X j rz ry) t.1, t.2.2), pairChain t.1 t.2.1)
def KeptBlockAt (C0 CYb Cde Ck CD Cb CE1 CE2 Cc : ℝ) : Prop :=
  ∀ (X : Loc) [NeZero X.m], D1num X → HIext C0 CYb Cde Ck CD Cb X → CBound Cc X →
    ∀ (j : Fin (numSeg X.TT)) (m : ℝ), 0 ≤ m →
    (⌈m⌉₊ : ℝ) ≤ ((X.seg C0 CE1 CE2 j).A0 X.p : ℝ) * X.N1 * X.La C0 / X.k →
    ∀ rz ry : Fin (segS X.TT j) → Fin (X.m + 1) → ℕ,
      DigitsOK X.p (X.seg C0 CE1 CE2 j) (segATop X.TT X.aT j) (digitBlock rz ry) →
      ∀ t, TgtOK C0 CE1 CE2 X j m rz ry t → SrcOK C0 CE1 CE2 X j m rz ry (pairMap C0 CE1 CE2 X j rz ry t)
def KeptBlocksBeyondThreshold : Prop := TransportedAlt fun C0 CYb Cde Ck CD Cb CE1 CE2 _ Cc => KeptBlockAt C0 CYb Cde Ck CD Cb CE1 CE2 Cc
end Formalism.MainNotions.ColumnSystems.Pf


