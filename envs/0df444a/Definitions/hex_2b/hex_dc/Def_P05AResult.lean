-- Prove2me | Definitions.hex_2b.hex_dc.Def_P05AResult
-- name    : P05AResult
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-16T00:03:26.615435+00:00
-- url     : https://prove2.me/theorems/2bdce4cf-34de-593f-b30c-bad24459155b
-- title:
--   Minimum support, parity rigidity and exact block total variation — model
-- statement:
--   Finite mass functions and uniform pushforwards describe k-wise uniformity. A block array has g rows and k+1 columns; the weight is scaled by 2^g on the zero syndrome and vanishes elsewhere.
-- source:
--   P05, 20261206T125900Z.

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

set_option autoImplicit false

namespace P05AStructure

abbrev BitString (n : ℕ) := Fin n → Bool

def IsPMF {α : Type} [Fintype α] (p : α → ℝ) : Prop :=
  (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1

noncomputable def push {α β : Type} [Fintype α]
    (p : α → ℝ) (f : α → β) (y : β) : ℝ := by
  classical
  exact ∑ x : {x // f x = y}, p x

def UniformImage {α β : Type} [Fintype α] [Fintype β]
    (p : α → ℝ) (f : α → β) : Prop :=
  ∀ y, push p f y = 1 / (Fintype.card β : ℝ)

def KUniform {N k : ℕ} (p : BitString N → ℝ) : Prop :=
  ∀ e : Fin k → Fin N, Function.Injective e →
    UniformImage p (fun x i => x (e i))

noncomputable def supportPoints {α : Type} [Fintype α] (p : α → ℝ) : Finset α :=
  Finset.univ.filter (fun x => p x ≠ 0)

def bitValue (b : Bool) : ZMod 2 := if b then 1 else 0

def parity {k : ℕ} (x : BitString k) : ZMod 2 :=
  ∑ i : Fin k, bitValue (x i)

def flipAt {k : ℕ} (x : BitString k) (i : Fin k) : BitString k :=
  Function.update x i (!x i)

def allFalse (k : ℕ) : BitString k := fun _ => false

end P05AStructure

namespace P05AStructure
abbrev Place (g k : ℕ) := Fin g × Fin (k+1)
abbrev Board (g k : ℕ) := Place g k → Bool
abbrev Syndrome (g : ℕ) := Fin g → ZMod 2

def syndrome {g k : ℕ} (x : Board g k) : Syndrome g := fun i => parity (fun j => x (i,j))
noncomputable def flat (g k : ℕ) : Board g k → ℝ := fun _ => 1 / Fintype.card (Board g k)
noncomputable def blocks (g k : ℕ) : Board g k → ℝ :=
  fun x => if syndrome x = 0 then 2^g * flat g k x else 0

def Classification := ∀ {N k : ℕ}, 2 ≤ k → k ≤ N → ∀ p : BitString N → ℝ, IsPMF p →
    KUniform (k:=k) p → 2^k ≤ (supportPoints p).card ∧ ((supportPoints p).card=2^k →
      N ≤ k+1 ∧ (∀ x, p x ≠ 0 → p x = 1/(2^k:ℝ)) ∧
      (N=k → ∀ y, p y = 1/(2^k:ℝ)) ∧
      (∀ (e : Fin k → Fin N), Function.Injective e → ∀ j : Fin N, (∀ i, e i ≠ j) →
        ∃ c : ZMod 2, ∀ x, p x ≠ 0 → bitValue (x j) = parity (fun i => x (e i)) + c) ∧
      (∀ h : N=k+1, ∃ c : ZMod 2, ∀ x, p x =
          if bitValue (x ⟨k,by omega⟩) = parity (fun i : Fin k => x ⟨i.val,by omega⟩) + c
          then 1/(2^k:ℝ) else 0))

def BlockTV := ∀ g k, IsPMF (blocks g k) ∧
  (∀ s ≤ k, ∀ e : Fin s → Place g k, Function.Injective e →
    UniformImage (blocks g k) (fun x i => x (e i))) ∧
  (1/2 : ℝ) * (∑ x : Board g k, |blocks g k x - flat g k x|) = 1 - 1/(2^g:ℝ)
end P05AStructure


