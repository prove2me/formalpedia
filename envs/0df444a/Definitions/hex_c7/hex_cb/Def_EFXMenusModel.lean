-- Prove2me | Definitions.hex_c7.hex_cb.Def_EFXMenusModel
-- name    : EFXMenusModel
-- status  : Definition
-- author  : @Mahmoud Fakhry
-- created : 2026-12-19T09:37:38.463961+00:00
-- url     : https://prove2.me/theorems/c7cb581a-57c9-5b47-a331-db5e10b26bac
-- title:
--   Allocations, deletion tests, menus and valuation regions
-- statement:
--   Four labeled bundles form a partition when they are disjoint and cover all goods. Each observer compares their own bundle with every one-good deletion. The model specifies additive weights, personalized bivalued rows, menu closure, conic generation, normalized mask pairs, uniformity and the ten-good example. Lean labels agents from zero, with agent 3 representing the fourth observer.
-- source:
--   EFX for four agents and up to ten goods with two bivalued agents, Sections 1–5, EFX condition and menu cover condition

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace EFXMenus
abbrev Bundle (m : ℕ) := Finset (Fin m)
abbrev Allocation (m : ℕ) := Fin 4 → Bundle m
abbrev Row (m : ℕ) := Fin m → ℝ
abbrev Profile (m : ℕ) := Fin 3 → Row m
variable {m : ℕ}
def Partition (A : Allocation m) : Prop :=
  (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧ ∀ g : Fin m, ∃ i, g ∈ A i
def Add (w : Row m) (B : Bundle m) : ℝ := ∑ g ∈ B, w g
def Test (A : Allocation m) (i : Fin 4) (v : Bundle m → ℝ) : Prop :=
  ∀ j, ∀ g ∈ A j, v ((A j).erase g) ≤ v (A i)
def Works (A : Allocation m) (w : Profile m) (u : Bundle m → ℝ) : Prop :=
  Partition A ∧ (∀ i : Fin 3, Test A i.castSucc (Add (w i))) ∧ Test A 3 u
def Bi (w : Row m) : Prop := ∃ a b : ℝ, ∀ g, w g = a ∨ w g = b
def Closed (S : Finset (Allocation m)) : Prop :=
  S.Nonempty ∧ ∀ A ∈ S, ∀ i : Fin 3, ∀ g ∈ A i.castSucc,
    ∃ B ∈ S, (A i.castSucc).erase g ⊆ B 3
def Generated (R : Finset (Row m)) (w : Row m) : Prop :=
  ∃ c : Row m → ℝ, (∀ r ∈ R, 0 ≤ c r) ∧ ∀ g, w g = ∑ r ∈ R, c r * r g
def Root (p : Fin 1024 × Fin 1024) (w : Profile 10) : Prop :=
  (∃ a b : ℝ, 0 ≤ a ∧ a ≤ 1 ∧ 0 ≤ b ∧ b ≤ 1 ∧
    (∀ g, w 0 g = if p.1.val.testBit g.val then 1 else a) ∧
    (∀ g, w 1 g = if p.2.val.testBit g.val then 1 else b)) ∧
  Antitone (w 2) ∧ ∀ g, 0 ≤ w 2 g
def Uniform (p : Fin 1024 × Fin 1024) : Prop :=
  ∀ u : Bundle 10 → ℝ, Monotone u → ∃ A, ∀ w, Root p w → Works A w u
def Box (w : Profile 10) : Prop :=
  ∀ i g,
    let l : ℝ := if i.val = (if g.val < 5 then 0 else if g.val < 9 then 1 else 2) then 1000 else 10
    l ≤ w i g ∧ w i g ≤ l + 1
end EFXMenus


