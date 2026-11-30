-- Prove2me | Definitions.hex_45.hex_a4.Def_B66S0103
-- name    : B66S0103
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T05:35:38.096277+00:00
-- url     : https://prove2.me/theorems/45a4758f-9ff1-5ee4-bc66-8c5e6d4674c9
-- title:
--   Finite posterior mixtures with record-specific selected label sets
-- statement:
--   Each record lists its k covered labels first and the remaining l labels second. The probabilities on all entries are nonnegative and normalized. Averaging conditional hit mass and collision mass gives overall coverage and mean collision. The explicit cyclic relabeling makes the label prior uniform independently of these masses.
-- source:
--   Formalized research result, inventory entry S01-03.

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators

namespace PosteriorCoverage
/-- A record's labels are reordered with its k covered labels first; the other l
labels are still included in both the normalization and collision probability. -/
structure Record (k l : Nat) where
  left : Fin k → ℝ
  right : Fin l → ℝ

def hit {k l} (p : Record k l) := ∑ i, p.left i
def miss {k l} (p : Record k l) := ∑ i, p.right i
def collision {k l} (p : Record k l) := (∑ i, (p.left i)^2) + ∑ i, (p.right i)^2
def valid {k l} (p : Record k l) := (∀ i, 0≤p.left i) ∧ (∀ i,0≤p.right i) ∧ hit p + miss p=1

def realizes (k l : Nat) (C a : ℝ) : Prop :=
  ∃ (m : Nat) (w : Fin m → ℝ) (p : Fin m → Record k l),
    (∀ r, 0≤w r) ∧ (∑ r, w r)=1 ∧ (∀ r, valid (p r)) ∧
    (∑ r, w r * collision (p r))=C ∧ (∑ r, w r * hit (p r))=a

noncomputable def envelope (K L C : ℝ) :=
  min 1 (K/(K+L)+Real.sqrt (K*L/(K+L)*(C-1/(K+L))))

/-- Make the prior on named labels uniform by independently rotating every record's
ordered label positions. Selected positions and posterior masses rotate together. -/
def uniformPrior (k l : Nat) (h : 0<k+l) : Prop := by
  letI : NeZero (k+l) := ⟨h.ne'⟩
  exact ∃ enc : ZMod (k+l) ≃ (Fin k ⊕ Fin l),
    ∀ (m : Nat) (w : Fin m → ℝ) (p : Fin m → Record k l), (∑ r, w r)=1 → (∀ r, valid (p r)) →
      ∀ x : ZMod (k+l), (∑ r, w r * ((∑ s : ZMod (k+l), Sum.elim (p r).left (p r).right (enc (s+x))) / (k+l:ℝ))) = 1/(k+l:ℝ)
end PosteriorCoverage


