-- Prove2me | Definitions.hex_a3.hex_52.Def_DRE_Model
-- name    : DRE_Model
-- status  : Definition
-- author  : @Marshall
-- created : 2026-12-11T16:29:27.068548+00:00
-- url     : https://prove2.me/theorems/a352a4f2-4baa-5537-90cf-f6892dead894
-- title:
--   Perfect DREs and matching communication bounds
-- statement:
--   A sender has one private input bit, a fixed message width, and access to the shared finite seed. The referee sees all the messages. Correctness holds throughout the seed support. Privacy requires equal distributions of the entire transcript on equal-output inputs. The upper bound applies to every truth table. The lower bound gives, at every sufficiently large length, one truth table hard for every protocol. Both bounds use the sum of sender widths.
-- source:
--   Mission and Lean formalization credits: Marshall Ball, Vladimir Podolskii, and Morgan Prior.

import Mathlib.Probability.Distributions.Uniform

/-!
# DRE (multiparty PSM)
Mission and Lean formalization credits: Marshall Ball, Vladimir Podolskii, and Morgan Prior.
Each of the n senders holds one bit. The encoders and decoder may depend on the truth table.
-/
namespace TightPrivate
namespace SharingAndMessages

abbrev Word (m : ℕ) := Fin m → Bool
abbrev Inputs (k m : ℕ) := Fin k → Word m
abbrev Task (k m : ℕ) := Inputs k m → Bool
abbrev Transcript {k : ℕ} (width : Fin k → ℕ) := (i : Fin k) → Word (width i)

/-- A finite source with an arbitrary probability law, or a uniform finite fair tape.
The representation keeps tape length available for joint resource questions. -/
inductive Coins where
  | general (outcomes : ℕ) (weights : PMF (Fin outcomes))
  | fair (length : ℕ)

def Coins.Seed : Coins → Type
  | .general size _ => Fin size
  | .fair length => Word length

noncomputable def Coins.law : (c : Coins) → PMF c.Seed
  | .general _ weights => weights
  | .fair length => PMF.uniformOfFintype (Word length)

/-- The argument `n` is the size parameter of a particular mission. -/
abbrev Policy := ℕ → Coins → Prop

def arbitraryCoins : Policy := fun _ _ => True
structure PSM (k m : ℕ) where
  coins : Coins
  width : Fin k → ℕ
  send : (i : Fin k) → Word m → coins.Seed → Word (width i)
  decode : Transcript width → Bool

def PSM.transcript {k m : ℕ} (P : PSM k m) (x : Inputs k m)
    (r : P.coins.Seed) : Transcript P.width := fun i => P.send i (x i) r

/-- A finite source may contain zero-mass seeds. Correctness covers its whole support.
For fair tapes this is correctness on every tape. -/
def PSM.Perfect {k m : ℕ} (P : PSM k m) (f : Task k m) : Prop :=
  (∀ x r, r ∈ P.coins.law.support → P.decode (P.transcript x r) = f x) ∧
  ∀ x y, f x = f y →
    P.coins.law.map (P.transcript x) = P.coins.law.map (P.transcript y)

def psmFits {k m : ℕ} (allow : Coins → Prop) (f : Task k m) (b : ℕ) : Prop :=
  ∃ P : PSM k m, allow P.coins ∧ P.Perfect f ∧ ∑ i, P.width i ≤ b

end SharingAndMessages
end TightPrivate

namespace DRE
open TightPrivate.SharingAndMessages

/-- Every n-bit truth table has a perfect protocol of the stated asymptotic cost. -/
def Upper (g : ℕ → ℕ) : Prop :=
  ∃ A n₀ : ℕ, 0 < A ∧ ∀ n ≥ n₀, ∀ f : Task n 1,
    psmFits (arbitraryCoins n) f (A * g n)

/-- At each sufficiently large length a single truth table is hard for every protocol. -/
def Lower (g : ℕ → ℕ) : Prop :=
  ∃ B n₀ : ℕ, 0 < B ∧ ∀ n ≥ n₀, ∃ f : Task n 1,
    ∀ b, psmFits (arbitraryCoins n) f b → g n ≤ B * b

/-- A proposed numerical rate matches the worst-case total communication up to constants. -/
def Tight (g : ℕ → ℕ) : Prop := Upper g ∧ Lower g

end DRE


