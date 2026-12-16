-- Prove2me | Definitions.hex_c6.hex_bc.Def_CuiWangWei2026_Defs
-- name    : CuiWangWei2026_Defs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T00:13:23.788157+00:00
-- url     : https://prove2.me/theorems/c6bc0e13-9637-53fb-89e8-e84e2481079f
-- title:
--   Valuations, allocations, EFX, admissible allocations, weighted coverage and the lower-bound instance
-- statement:
--   Agents are Fin n and goods Fin m. A valuation profile v gives agent i a real value v i S for each bundle S. IsMonotoneVal: S subset T implies v i S <= v i T. IsNonnegVal: all values are >= 0. IsSubmodularVal: v i (S u T) + v i (S n T) <= v i S + v i T. IsWeightedCoverage: there are finitely many features with weights >= 0 and cover sets C i g, and v i S is the total weight of the features covered by S. IsAllocation X: bundles of different agents are disjoint (goods may be unassigned). IsCompleteAlloc X: also every good is assigned. IsEFX v X (EFX_0): v i (X j minus g) <= v i (X i) for all agents i, j and every g in X j. HasCompleteEFX v: a complete EFX allocation exists. spares X: the unassigned goods. IsAdmissible v S X: X is an EFX allocation, all bundles are nonempty, every good outside S is a singleton bundle, and every agent values her bundle at least as much as each single good of S. lbVal n m high: the lower-bound instance of Theorem 5.1 (empty set 0, singleton m if high and m - 1 if low, larger bundles m).
-- source:
--   G. Cui, Z. Wang and Z. Wei, The Exact Threshold for EFX with Monotone Valuations, arXiv:2612.20620 (2026), Section 1 and Section 5

import Mathlib

/-!
# Definitions for Cui, Wang, Wei (2026), "The Exact Threshold for EFX with Monotone Valuations"

arXiv:2612.20620. Agents are `Fin n`, goods are `Fin m`. A valuation profile assigns to each
agent a real-valued set function on bundles of goods. EFX is the strong version (EFX_0) used in
the paper: every deletion is tested, even of a good worth nothing.
-/

set_option autoImplicit false

namespace CuiWangWei2026

open Finset

/-- A valuation profile: agent `i` values bundle `S` at `v i S`. -/
abbrev Valuations (n m : ℕ) := Fin n → Finset (Fin m) → ℝ

/-- Every agent's valuation is monotone: `S ⊆ T → v i S ≤ v i T`. -/
def IsMonotoneVal {n m : ℕ} (v : Valuations n m) : Prop := ∀ i, Monotone (v i)

/-- Every value is nonnegative (the paper's `v_i : 2^M → ℝ_{≥0}`). -/
def IsNonnegVal {n m : ℕ} (v : Valuations n m) : Prop := ∀ i S, 0 ≤ v i S

/-- Every agent's valuation is submodular. -/
def IsSubmodularVal {n m : ℕ} (v : Valuations n m) : Prop :=
  ∀ i S T, v i (S ∪ T) + v i (S ∩ T) ≤ v i S + v i T

/-- Weighted coverage: there are finitely many features with nonnegative weights, each agent `i`
and good `g` cover a set `C i g` of features, and `v i S` is the total weight of the features
covered by the goods of `S`. -/
def IsWeightedCoverage {n m : ℕ} (v : Valuations n m) : Prop :=
  ∃ (F : ℕ) (w : Fin F → ℝ) (C : Fin n → Fin m → Finset (Fin F)),
    (∀ f, 0 ≤ w f) ∧ ∀ i S, v i S = ∑ f ∈ S.biUnion (C i), w f

/-- A (partial) allocation: bundles of distinct agents are disjoint. Goods may be unassigned. -/
def IsAllocation {n m : ℕ} (X : Fin n → Finset (Fin m)) : Prop :=
  Pairwise fun i j => Disjoint (X i) (X j)

/-- A complete allocation: a partition of all goods into `n` (possibly empty) bundles. -/
def IsCompleteAlloc {n m : ℕ} (X : Fin n → Finset (Fin m)) : Prop :=
  IsAllocation X ∧ ∀ g, ∃ i, g ∈ X i

/-- EFX (EFX_0): for all agents `i, j` and every good `g ∈ X j`, `v i (X j \ {g}) ≤ v i (X i)`. -/
def IsEFX {n m : ℕ} (v : Valuations n m) (X : Fin n → Finset (Fin m)) : Prop :=
  ∀ i j, ∀ g ∈ X j, v i ((X j).erase g) ≤ v i (X i)

/-- The instance admits a complete EFX allocation. -/
def HasCompleteEFX {n m : ℕ} (v : Valuations n m) : Prop :=
  ∃ X : Fin n → Finset (Fin m), IsCompleteAlloc X ∧ IsEFX v X

/-- The unassigned goods ("spares") of an allocation. -/
def spares {n m : ℕ} (X : Fin n → Finset (Fin m)) : Finset (Fin m) :=
  univ.filter fun g => ∀ i, g ∉ X i

/-- A partial allocation is admissible for `S` if it is EFX, all bundles are nonempty, each good
outside `S` forms a singleton bundle, and each agent gets at least the value of every single good
in `S`. -/
def IsAdmissible {n m : ℕ} (v : Valuations n m) (S : Finset (Fin m))
    (X : Fin n → Finset (Fin m)) : Prop :=
  IsAllocation X ∧ IsEFX v X ∧ (∀ i, (X i).Nonempty) ∧ (∀ g ∉ S, ∃ i, X i = {g}) ∧
    ∀ i, ∀ g ∈ S, v i {g} ≤ v i (X i)

/-- The lower-bound instance of Theorem 5.1 (Section "Deterministic value queries"): the empty
set is worth `0`, a singleton `{g}` is worth `m` if `g` is high for agent `i` and `m - 1`
otherwise, and every bundle of at least two goods is worth `m`. -/
noncomputable def lbVal (n m : ℕ) (high : Fin n → Fin m → Bool) : Valuations n m :=
  fun i S => if S = ∅ then 0
    else if S.card = 1 then (if ∃ g ∈ S, high i g = true then (m : ℝ) else (m : ℝ) - 1)
    else (m : ℝ)

end CuiWangWei2026


