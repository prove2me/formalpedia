-- Prove2me | Definitions.hex_e0.hex_25.Def_Prove2MeLambieHansonUhrikStrongGuessing
-- name    : Prove2MeLambieHansonUhrikStrongGuessing
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T06:15:23.833054+00:00
-- url     : https://prove2.me/theorems/e025f83a-8806-5a8e-b307-ce034cbaec11
-- title:
--   Strong disjoint-type guessing on two stationary sets under two bounded interleaving parameters — definitions
-- statement:
--   The ground type is the actual initial segment of ordinals below ω₁. Clubs are closed under limit points and unbounded. Stationarity means meeting every club. The binary words have equal numbers of zeros and ones and end with one after normalization. Depth counts the ones before the last zero. Lower reach counts the zeros before the last of those ones, with value zero when none exists. The merged prefixes enforce the original order letter by letter.
-- source:
--   Lambie-Hanson–Uhrik, Question 6.1 and Definition 2.6, later ZFC two-parameter theorem, https://arxiv.org/pdf/2312.01828#page=15

import Mathlib

namespace Prove2MeLambieHansonUhrikStrongGuessing

abbrev O := {a : Ordinal.{0} | a < Ordinal.omega 1}

def Limit (a : O) : Prop :=
  (∃ b : O, b < a) ∧ ∀ b : O, b < a → ∃ c : O, b < c ∧ c < a

def Club (S : Set O) : Prop :=
  (∀ a : O, ∃ b ∈ S, a < b) ∧
  ∀ a : O, Limit a → (∀ b : O, b < a → ∃ c ∈ S, b < c ∧ c < a) → a ∈ S

def Stationary (S : Set O) : Prop :=
  ∀ E : Set O, Club E → (S ∩ E).Nonempty

def LadderSystem (C : O → ℕ → O) : Prop :=
  ∀ a : O, Limit a → StrictMono (C a) ∧ (∀ n, C a n < a) ∧
    ∀ b : O, b < a → ∃ n, b ≤ C a n

def ValidTypes (width : ℕ → ℕ) (words : ℕ → List Bool) : Prop :=
  ∀ k, 1 ≤ width k ∧ (words k).count false=width k ∧
    (words k).count true=width k ∧ (words k).getLast?=some true

def beforeLastZero (w : List Bool) : List Bool := (w.reverse.dropWhile id).drop 1

def depth (w : List Bool) : ℕ := (beforeLastZero w).count true

def lowerReach (w : List Bool) : ℕ :=
  (((beforeLastZero w).dropWhile (fun b => !b)).drop 1).count false

def BoundedTypes (words : ℕ → List Bool) : Prop :=
  ∃ d r : ℕ, ∀ k, depth (words k) ≤ d ∧ lowerReach (words k) ≤ r

def Interleaves {n : ℕ} (a b : Fin n → O) (w : List Bool) : Prop :=
  StrictMono a ∧ StrictMono b ∧ Disjoint (Set.range a) (Set.range b) ∧
  ∃ z : Fin (2*n) → O, StrictMono z ∧ Set.range z=Set.range a ∪ Set.range b ∧
    ∀ i : Fin (2*n), (z i ∈ Set.range a ↔ w[i.val]?=some false) ∧
      (z i ∈ Set.range b ↔ w[i.val]?=some true)

end Prove2MeLambieHansonUhrikStrongGuessing


