-- Prove2me | Definitions.hex_4f.hex_9c.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_KLettersDegEven
-- name    : Formalism_SharpRestriction_GrowthBounds_BinomialRatio_KLettersDegEven
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T10:39:49.612693+00:00
-- url     : https://prove2.me/theorems/4f9ce7bd-4242-4b8c-91a7-f8a42eebb2c0
-- title:
--   KLetters Deg Even
-- statement:
--   Definitions and structural lemmas for KLetters Deg Even, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/KLettersDegEven.lean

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
open Formalism.MainNotions.G Function
def fstOf {s : ℕ} (A : Fin s → ℕ) (cp : ℕ → ℤ) (LLv : ChainLetters (2 * s + 1)) (n : ℕ) : ℤ :=
  if n % 2 = 1 then cp ((n - 1) / 2) else
    if h : (n - 2) / 2 < s then cp ((n - 2) / 2) + A ⟨(n - 2) / 2, h⟩ - LLv.deg ⟨2 * ((n - 2) / 2), by omega⟩ else 0
def muOf {s r : ℕ} (fst : ℕ → ℤ) (ka : Fin (2 * s + 1 + 1) → Fin r → ℤ) : Fin (2 * s + 1 + 1) → Fin (r + 1) → ℤ :=
  fun l => if l.val = 0 then 0 else Fin.cons (fst l.val) (ka ⟨l.val - 1, by omega⟩)
structure LevFacts {s r : ℕ} (A0 : ℤ) (A C : Fin s → ℕ) (cp : ℕ → ℤ) (LLv : ChainLetters (2 * s + 1))
    (ka : Fin (2 * s + 1 + 1) → Fin r → ℤ) : Prop where
  c0 : cp 0 = A0
  A0nn : 0 ≤ A0
  vecv : ∀ a, LLv.vec a = decide (a.val % 2 = 0)
  hw : ∀ i : Fin s, (LLv.deg ⟨2 * i.val, by omega⟩ : ℤ) ≤ A i
  hc : ∀ i : Fin s, cp (i.val + 1) ≤ cp i.val + A i - LLv.deg ⟨2 * i.val, by omega⟩
  he : ∀ i : Fin s, cp i.val + A i - LLv.deg ⟨2 * i.val, by omega⟩ - cp (i.val + 1) +
    LLv.deg ⟨2 * i.val + 1, by omega⟩ = C i
  hb : ∀ (i : Fin s) (c : Fin r), c.val = 0 → ka ⟨2 * i.val + 1, by omega⟩ c ≤ cp i.val
  hd : ∀ (i : Fin s) (c : Fin r), c.val = 0 → ka ⟨2 * i.val + 1, by omega⟩ c ≤ cp (i.val + 1)
  hf : ∀ c : Fin r, c.val = 0 → ka (Fin.last _) c ≤ cp s
def LevFactsAt (C0 CYb Cde Ck CD Cb CE1 CE2 Cc : ℝ) : Prop :=
  ∀ (X : Loc) [NeZero X.m], D1num X → HIext C0 CYb Cde Ck CD Cb X → CBound Cc X →
    ∀ (j : Fin (numSeg X.TT)) (m : ℝ), 0 ≤ m →
    ∀ rz ry : Fin (segS X.TT j) → Fin (X.m + 1) → ℕ,
      DigitsOK X.p (X.seg C0 CE1 CE2 j) (segATop X.TT X.aT j) (digitBlock rz ry) →
      ∀ z, SrcOK C0 CE1 CE2 X j m rz ry z →
        LevFacts ((X.seg C0 CE1 CE2 j).A0 X.p)
          (fun i => coarseA X.p (X.seg C0 CE1 CE2 j) (digitBlock rz ry) i)
          (fun i => coarseC X.p (X.seg C0 CE1 CE2 j) (segATop X.TT X.aT j) (digitBlock rz ry) i)
          (fun l => cap X.p (X.seg C0 CE1 CE2 j) z.1 l)
          ((BD C0 CE1 CE2 X j m z.1).lettersAt z.2.1.1 z.2.1.2) z.2.2
def SrcInjAt : Prop :=
  ∀ (C0 CE1 CE2 : ℝ) (X : Loc) [NeZero X.m] (j : Fin (numSeg X.TT)) (m : ℝ)
    (rz ry : Fin (segS X.TT j) → Fin (X.m + 1) → ℕ) (z z' : FinalTheorems (segS X.TT j) X.m (X.seg C0 CE1 CE2 j).t),
    SrcOK C0 CE1 CE2 X j m rz ry z → SrcOK C0 CE1 CE2 X j m rz ry z' → z.2.2 = z'.2.2 → z.2.1.2 = z'.2.1.2 → z = z'
end Formalism.MainNotions.ColumnSystems.Pf


