-- Prove2me | Definitions.hex_34.hex_5d.Def_definable_saturated_flypitch_02
-- name    : definable_saturated_flypitch_02
-- status  : Definition
-- author  : @kmehltretter82
-- created : 2026-11-30T02:48:41.203812+00:00
-- url     : https://prove2.me/theorems/345d337d-fc7e-50c0-b042-8b1cbadcfd74
-- title:
--   Definable saturated arithmetic: Flypitch4 Boolean-valued forcing supplement (02)
-- statement:
--   Supplementary Boolean-valued set theory and forcing lemmas from `Flypitch4` (not already present in `Def_CH_Cohen_Library01`–`10`) required for the relative consistency of CH with a parameter-free definable saturated arithmetic isomorphism type having no ordinal-definable copy.
--
--   This bundle extends `Def_CH_Cohen_Library10` with declarations from: Flypitch4.PSetOrdinal, Flypitch4.SetTheoryExt.
--
--   **Formalization Note.** Ported under Apache-2.0 from Jesse Han and Floris van Doorn's Flypitch, Ian Klatzco's Lean 4 port, and Elliot Glazer's `erdos501` (`218d1c1e46f77d4db80e566d1721782e85b94a17`).
-- source:
--   https://github.com/elliotglazer/erdos501/tree/218d1c1e46f77d4db80e566d1721782e85b94a17/Flypitch4

import Definitions.hex_57.hex_c8.Def_CH_Cohen_Library10
import Definitions.hex_79.hex_55.Def_definable_saturated_flypitch_01
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Countable
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.Zorn
import Mathlib.SetTheory.Cardinal.Basic
import Mathlib.SetTheory.Cardinal.Cofinality
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.SetTheory.Ordinal.Basic
import Mathlib.SetTheory.ZFC.Basic
import Mathlib.SetTheory.ZFC.Ordinal
import Mathlib.Topology.Bases
import Mathlib.Topology.Sets.Opens

/-!
Ported from Elliot Glazer's Apache-2.0 formalization `definable-saturated`
(commit `e683bba9e758323b43dd1d6206ed2f6fc9510f06`) and `erdos501` / `Flypitch4`
(Jesse Han and Floris van Doorn, Lean 4 port by Ian Klatzco, Apache-2.0).
-/

section Mod_Flypitch4_PSetOrdinal
set_option autoImplicit true
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2019 The Flypitch Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Authors: Jesse Han, Floris van Doorn
Lean 4 port: Ian Klatzco, Claude
-/
/- Lean 4 port of src/pSet_ordinal.lean (lines 1-500) — Task 6a -/


/-!
## Port notes (src/pSet_ordinal.lean → Flypitch4.PSetOrdinal)

### Key API renames

- `tactic.tidy` → `aesop` / `simp` / hand proofs
- `ordinal.limit_rec_on` → `induction η using Ordinal.limitRecOn`
- `ordinal.is_limit` → `Order.IsSuccLimit`
- `ordinal.lt_succ` / `lt_succ_self` → `Order.lt_succ`
- `ordinal.succ η` → `Order.succ η`
- `pSet` → `PSet`; `pSet.equiv` → `PSet.Equiv`; `pSet.mem.mk` → `PSet.Mem.mk`
- `pSet.succ x = insert x x` → `PSet.succ_ord x`
- `ordinal.mk` (Lean 3) → `Ordinal.toPSet` (mathlib4, aliased as `PSet.ordinalMk`)
- `mem_Union` → `PSet.mem_sUnion`
- `Set` (Lean 3 ZFC quotient) → `ZFSet`
- `Set.regularity` → `ZFSet.regularity`
- `push_neg` → `push Not` (deprecated, warning only)
- `ZFSet.not_mem_empty` → `ZFSet.notMem_empty`
- `⟦x⟧ : ZFSet` → `ZFSet.mk x` (more reliable elaboration)
- `typein` (in PSet namespace) → `Ordinal.typein` (fully qualified)
- `PSet.Type ∅ = PEmpty` (not `ULift Empty` as in Lean 3)
- `ordinal.mk_zero_type` etc: adapted to mathlib4 universe conventions

### Namespace choices for 6b, 6c

All declarations in `namespace PSet`.
`ordinalMk = Ordinal.toPSet`.
`succ_ord = insert x x`.
-/

universe u

noncomputable section

-- ============================================================
-- Ordinal namespace: tiny helper
-- ============================================================

namespace Ordinal

end Ordinal

-- ============================================================
-- PSet namespace
-- Lines 30+ of src/pSet_ordinal.lean
-- ============================================================

namespace PSet

-- `ordinalMk η` = `Ordinal.toPSet η` (the von Neumann ordinal as a pre-set).


-- `succ_ord x = insert x x` — the pre-set ordinal successor.
-- Named `succ_ord` to avoid collision with `Order.succ`.


/-! ### Basic structural lemmas -/

lemma mem_unfold {x y : PSet} : x ∈ y ↔ ∃ j : y.Type, Equiv x (y.Func j) := by
  cases y; rfl

-- typein of out.r is less than the ordinal itself


/-! ### Key facts about ordinalMk = Ordinal.toPSet -/

-- The type of `ordinalMk η` is `η.ToType`


-- Membership characterization (the main tool)


-- Elementary membership


-- The zero case: ordinalMk 0 ≡ ∅ (extensionally equivalent)
-- Note: this is Equiv, not equality, since Ordinal.ToType 0 ≠ PEmpty definitionally


-- For convenience in downstream proofs, state the simp lemma for ZFSet


-- For 6b/6c: type of ordinalMk 0 is empty.
-- Note: `Ordinal.ToType 0` is the empty type (mathlib provides
-- `isEmpty_toType_zero`) but it is not definitionally `PEmpty`, so we state
-- the result as `IsEmpty` rather than `= PEmpty`.


-- Successor: membership in ordinalMk(succ η) ↔ in ordinalMk η or ≡ ordinalMk η


-- `succ_ord`: the type is Option

-- The type of ordinalMk for a limit ordinal is η.ToType

/-! ### Epsilon well-orders and pre-set ordinals -/

-- PSet membership ↔ ZFSet membership

-- Helpers for insert membership

-- Type of empty PSet is PEmpty (mathlib4: `PSet.empty = ⟨_, PEmpty.elim⟩`)

lemma is_epsilon_well_founded (x : PSet.{u}) :
    ∀ (u : PSet.{u}), u ⊆ x → ¬ Equiv u (∅ : PSet.{u}) →
    ∃ (y : PSet), y ∈ u ∧ ∀ (z' : PSet), z' ∈ u → z' ∉ y := by
  intro u _Hu Hu_ne_empty
  classical
  by_contra h
  push_neg at h
  -- h : ∀ y ∈ u, ∃ z ∈ u, z ∈ y
  have Hu_ne : ZFSet.mk u ≠ ∅ := not_empty_of_not_equiv_empty Hu_ne_empty
  obtain ⟨y, Hy₁, Hy₂⟩ := ZFSet.regularity (ZFSet.mk u) Hu_ne
  -- y is a ZFSet with y ∈ ZFSet.mk u and (ZFSet.mk u) ∩ y = ∅
  -- Get a PSet representative: y.out is a PSet with ZFSet.mk y.out = y
  have Hy₁' : y.out ∈ u := by
    have : ZFSet.mk y.out ∈ ZFSet.mk u := by
      rw [ZFSet.mk_out y]; exact Hy₁
    exact mem_iff.mpr this
  obtain ⟨z, Hz₁, Hz₂⟩ := h y.out Hy₁'
  -- z ∈ u and z ∈ y.out → contradiction since ZFSet.mk u ∩ y = ∅
  apply ZFSet.notMem_empty (ZFSet.mk z)
  rw [← Hy₂]
  apply ZFSet.mem_inter.mpr
  exact ⟨mem_iff.mp Hz₁, by rw [← ZFSet.mk_out y]; exact mem_iff.mp Hz₂⟩

-- Ord is invariant under PSet.Equiv


-- Key: ordinalMk (Order.succ η) ≡ succ_ord (ordinalMk η)

-- card_ex: cardinal → PSet via ordinal


-- WARNING: is_func corresponds to bSet.is_function, not bSet.is_func
-- f ⊆ prod x y ∧ ∀z ∈ x, ∃! w, pair z w ∈ f

@[reducible] def is_surj (x y f : PSet.{u}) : Prop :=
  ∀ b : PSet.{u}, b ∈ y →
    ∃ a : PSet.{u}, a ∈ x ∧ ZFSet.pair (ZFSet.mk a) (ZFSet.mk b) ∈ ZFSet.mk f

-- ============================================================
-- Task 6b additions: lines 512-1000 of src/pSet_ordinal.lean
-- ============================================================

/-! ### Injectivity of ordinalMk (src lines 512-618) -/

/-! ### Cardinal type size lemmas (src lines 620-666) -/

open Cardinal in
/-- The cardinality of `(ordinalMk η).Type` is `η.card`.
    Port of `ordinal.mk_card` (src/pSet_ordinal.lean:645). -/
lemma ordinalMk_card {η : Ordinal} : Cardinal.mk (ordinalMk η).Type = η.card := by
  simp [ordinalMk_type, Cardinal.mk_toType]

/-! ### Ordinal arithmetic helpers (src lines 668-697) -/

open Cardinal in
lemma aleph_one_eq_succ_aleph_zero :
    Cardinal.aleph 1 = Order.succ ℵ₀ := by
  exact Cardinal.succ_aleph0.symm

open Cardinal in
lemma is_regular_aleph_one : Cardinal.IsRegular (Cardinal.aleph 1) := by
  rw [aleph_one_eq_succ_aleph_zero]
  exact Cardinal.isRegular_succ le_rfl

/-! ### Subset helpers (src lines 698-704) -/

/-! ### ofNat lemmas (src lines 706-768) -/
-- In mathlib4, Lean 3's `of_nat` is `PSet.ofNat`.
-- Lean 3 omega.type = ℕ-indexed; mathlib4 uses ULift ℕ.

lemma ofNat_of_mem_ofNat {y : PSet.{u}} {k : ℕ}
    (H_mem : y ∈ (PSet.ofNat k : PSet.{u})) :
    ∃ j, Equiv y (PSet.ofNat j : PSet.{u}) := by
  induction k with
  | zero => exact absurd H_mem (PSet.notMem_empty _)
  | succ k ih =>
    rw [ofNat_succ, succ_ord] at H_mem
    rcases PSet.mem_insert_iff.mp H_mem with heq | hin
    · exact ⟨k, heq⟩
    · exact ih hin

/-! ### Transitivity and well-orders for omega (src lines 770-800) -/

lemma is_transitive_omega : is_transitive (PSet.omega : PSet.{u}) := by
  intro z Hz
  rw [PSet.mem_def] at Hz
  obtain ⟨⟨k⟩, Hk⟩ := Hz
  apply subset_of_all_mem; intro y Hy
  rw [PSet.mem_def]
  -- omega.Type = ULift ℕ; Func ⟨k⟩ = ofNat k
  simp only [PSet.omega]
  -- Hy : y ∈ z, Hk : Equiv z (ofNat k)
  -- So y ∈ ofNat k; find j with y ≡ ofNat j
  obtain ⟨j, hj⟩ := ofNat_of_mem_ofNat ((PSet.Mem.congr_right Hk).mp Hy)
  exact ⟨⟨j⟩, hj⟩

lemma is_ewo_omega : epsilon_well_orders (PSet.omega : PSet.{u}) := by
  constructor
  · -- trichotomy
    intro y Hy z Hz
    rw [PSet.mem_def] at Hy Hz
    obtain ⟨⟨k₁⟩, Hk₁⟩ := Hy
    obtain ⟨⟨k₂⟩, Hk₂⟩ := Hz
    rcases lt_trichotomy k₁ k₂ with h | rfl | h
    · right; left
      rw [PSet.Mem.congr_left Hk₁, PSet.Mem.congr_right Hk₂]
      exact ofNat_mem_of_lt h
    · left; exact PSet.Equiv.trans Hk₁ Hk₂.symm
    · right; right
      rw [PSet.Mem.congr_left Hk₂, PSet.Mem.congr_right Hk₁]
      exact ofNat_mem_of_lt h
  · exact is_epsilon_well_founded _

/-- Injectivity of `ofNat`.
    Port of `of_nat_inj` (src/pSet_ordinal.lean:792). -/
lemma ofNat_inj {n k : ℕ} (H_neq : n ≠ k) :
    ¬ Equiv (PSet.ofNat n : PSet.{u}) (PSet.ofNat k : PSet.{u}) := by
  intro H
  rcases lt_trichotomy n k with h | rfl | h
  · exact PSet.mem_irrefl (PSet.ofNat n)
      ((PSet.Mem.congr_right H).mpr (ofNat_mem_of_lt h))
  · exact H_neq rfl
  · exact PSet.mem_irrefl (PSet.ofNat k)
      ((PSet.Mem.congr_right H.symm).mpr (ofNat_mem_of_lt h))

/-- The indexing function for omega is injective.
    Port of `omega_inj` (src/pSet_ordinal.lean:798). -/
lemma omega_inj {n k : PSet.omega.Type} :
    Equiv (PSet.omega.Func n) (PSet.omega.Func k) → n = k := by
  intro H
  cases n with | up n => cases k with | up k =>
  suffices h : n = k by subst h; rfl
  by_contra H'
  exact ofNat_inj H' H

/-! ### Pair and product for pSets (src lines 945-984) -/

lemma equiv_iff_eq_pSet_pair {x y x' y' : PSet.{u}} :
    Equiv x x' ∧ Equiv y y' ↔ Equiv (pSet_pair x y) (pSet_pair x' y') := by
  constructor
  · rintro ⟨H₁, H₂⟩
    apply ZFSet.exact
    simp only [pSet_pair_sound]
    rw [ZFSet.pair_inj]
    exact ⟨ZFSet.sound H₁, ZFSet.sound H₂⟩
  · intro H
    have h : ZFSet.pair (ZFSet.mk x) (ZFSet.mk y) =
             ZFSet.pair (ZFSet.mk x') (ZFSet.mk y') := by
      rw [← pSet_pair_sound, ← pSet_pair_sound]; exact ZFSet.sound H
    exact ⟨ZFSet.exact (ZFSet.pair_inj.mp h).1, ZFSet.exact (ZFSet.pair_inj.mp h).2⟩

/-- The cartesian product pSet. -/
def pSet_prod (x y : PSet.{u}) : PSet.{u} :=
  ⟨x.Type × y.Type, fun pr => pSet_pair (x.Func pr.1) (y.Func pr.2)⟩

lemma pSet_prod_sound {x y : PSet.{u}} :
    ZFSet.mk (pSet_prod x y) = ZFSet.prod (ZFSet.mk x) (ZFSet.mk y) := by
  apply ZFSet.ext
  intro z
  rw [ZFSet.mem_prod]
  constructor
  · intro hz
    rw [← ZFSet.mk_out z, ZFSet.mk_mem_iff, PSet.mem_def] at hz
    obtain ⟨⟨i, j⟩, hij⟩ := hz
    exact ⟨ZFSet.mk (x.Func i),
           by rw [ZFSet.mk_mem_iff]; exact PSet.func_mem x i,
           ZFSet.mk (y.Func j),
           by rw [ZFSet.mk_mem_iff]; exact PSet.func_mem y j,
           by rw [← pSet_pair_sound, ← ZFSet.mk_out z]; exact ZFSet.sound hij⟩
  · rintro ⟨a, ha, b, hb, hab⟩
    rw [hab, ← ZFSet.mk_out a, ← ZFSet.mk_out b]
    rw [← ZFSet.mk_out a, ZFSet.mk_mem_iff, PSet.mem_def] at ha
    rw [← ZFSet.mk_out b, ZFSet.mk_mem_iff, PSet.mem_def] at hb
    obtain ⟨i, hi⟩ := ha
    obtain ⟨j, hj⟩ := hb
    have h_pair : (ZFSet.mk a.out).pair (ZFSet.mk b.out) = ZFSet.mk (pSet_pair a.out b.out) :=
      pSet_pair_sound.symm
    rw [h_pair, ZFSet.mk_mem_iff, PSet.mem_def]
    refine ⟨⟨i, j⟩, ?_⟩
    show PSet.Equiv (pSet_pair a.out b.out) (pSet_pair (x.Func i) (y.Func j))
    apply ZFSet.exact
    show ZFSet.mk (pSet_pair a.out b.out) = ZFSet.mk (pSet_pair (x.Func i) (y.Func j))
    rw [pSet_pair_sound, pSet_pair_sound, ZFSet.pair_inj]
    exact ⟨ZFSet.sound hi, ZFSet.sound hj⟩

lemma mem_pSet_prod_iff {x y a b : PSet.{u}} :
    pSet_pair a b ∈ pSet_prod x y ↔ a ∈ x ∧ b ∈ y := by
  rw [mem_iff, pSet_pair_sound, pSet_prod_sound, ZFSet.pair_mem_prod, ← mem_iff, ← mem_iff]

/-! ### Injection predicates (src lines 986-990) -/

/-! ### Subset characterization via ZFSet (src/pSet_ordinal.lean:994-1000) -/

lemma subset_sound {x y : PSet.{u}} :
    x ⊆ y ↔ ZFSet.mk x ⊆ ZFSet.mk y := by
  rw [ZFSet.subset_iff]

-- ============================================================
-- Task 6c additions: lines 1000-1391 of src/pSet_ordinal.lean
-- ============================================================

/-! ### is_func characterization (src lines 1002-1045) -/

/-- `is_func x y f` iff `f ⊆ pSet_prod x y` and for every `z ∈ x` there exists a unique `w`
    with `pSet_pair z w ∈ f`.
    Port of `is_func_iff` (src/pSet_ordinal.lean:1002). -/
lemma is_func_iff {x y f : PSet.{u}} :
    is_func x y f ↔ f ⊆ pSet_prod x y ∧ ∀ z, z ∈ x →
      (∃ w, pSet_pair z w ∈ f ∧ ∀ v, pSet_pair z v ∈ f → Equiv v w) := by
  unfold is_func ZFSet.IsFunc
  rw [← pSet_prod_sound, ← subset_sound]
  constructor
  · rintro ⟨H_sub, H_uniq⟩
    refine ⟨H_sub, fun z Hz => ?_⟩
    specialize H_uniq (ZFSet.mk z) (mem_iff.mp Hz)
    obtain ⟨w, Hw₁, Hw₂⟩ := H_uniq
    refine ⟨w.out, ?_, fun v Hv => ?_⟩
    · rw [mem_iff, pSet_pair_sound, ZFSet.mk_out]; exact Hw₁
    · rw [mem_iff, pSet_pair_sound] at Hv
      rw [equiv_iff_eq, ZFSet.mk_out]
      exact Hw₂ (ZFSet.mk v) Hv
  · rintro ⟨H_sub, H_uniq⟩
    refine ⟨H_sub, fun z Hz => ?_⟩
    rw [← ZFSet.mk_out z] at Hz
    rw [ZFSet.mk_mem_iff] at Hz
    obtain ⟨w, Hw₁, Hw₂⟩ := H_uniq z.out Hz
    refine ⟨ZFSet.mk w, ?_, fun v Hv => ?_⟩
    · -- goal: (fun w => z.pair w ∈ ZFSet.mk f) (ZFSet.mk w)
      -- = z.pair (ZFSet.mk w) ∈ ZFSet.mk f
      change z.pair (ZFSet.mk w) ∈ ZFSet.mk f
      rw [← ZFSet.mk_out z]
      rw [show (ZFSet.mk z.out).pair (ZFSet.mk w) = ZFSet.mk (pSet_pair z.out w)
          from pSet_pair_sound.symm]
      exact mem_iff.mp Hw₁
    · -- goal: v = ZFSet.mk w
      -- v : ZFSet, Hv : z.pair v ∈ ZFSet.mk f
      rw [← ZFSet.mk_out z, ← ZFSet.mk_out v] at Hv
      rw [show (ZFSet.mk z.out).pair (ZFSet.mk v.out) = ZFSet.mk (pSet_pair z.out v.out)
          from pSet_pair_sound.symm, ZFSet.mk_mem_iff] at Hv
      have h := Hw₂ v.out Hv
      rw [equiv_iff_eq] at h
      rw [← ZFSet.mk_out v]
      exact h

lemma subset_prod_of_is_func {x y f : PSet.{u}} (H_func : is_func x y f) : f ⊆ pSet_prod x y := by
  rw [is_func_iff] at H_func
  exact H_func.left

def is_total (x y f : PSet.{u}) : Prop := ∀ z ∈ x, ∃ w, w ∈ y ∧ pSet_pair z w ∈ f

lemma is_total_of_is_func {x y f : PSet.{u}} (H_func : is_func x y f) : is_total x y f := by
  intro z Hz
  rw [is_func_iff] at H_func
  obtain ⟨H_sub, H_uniq⟩ := H_func
  obtain ⟨w, Hw₁, _⟩ := H_uniq z Hz
  exact ⟨w, (mem_pSet_prod_iff.mp (all_mem_of_subset H_sub _ Hw₁)).2, Hw₁⟩

/-! ### powerset_sound (src line 1047) -/

/-! ### set_of_indicator, functions, mem_functions_iff (src lines 1049-1067) -/

def set_of_indicator {x : PSet.{u}} (χ : x.Type → Prop) : PSet.{u} :=
  ⟨{i // χ i}, fun p => x.Func p.1⟩

/-- The set of all functions from x to y (as a pSet).
    Port of `functions` (src/pSet_ordinal.lean:1052). -/
def functions (x y : PSet.{u}) : PSet.{u} :=
  @set_of_indicator (PSet.powerset (pSet_prod x y))
    (fun i_S => is_func x y ((PSet.powerset (pSet_prod x y)).Func i_S))

lemma mem_functions_iff {x y : PSet.{u}} (z : PSet.{u}) : z ∈ functions x y ↔ is_func x y z := by
  constructor
  · intro H
    rw [mem_unfold] at H
    obtain ⟨⟨j, Hj_prop⟩, Hj_eq⟩ := H
    -- Hj_prop : is_func x y ((powerset (pSet_prod x y)).Func j)
    -- Hj_eq : Equiv z ((powerset (pSet_prod x y)).Func j)
    unfold is_func ZFSet.IsFunc at Hj_prop ⊢
    rw [equiv_iff_eq] at Hj_eq
    rw [Hj_eq]
    exact Hj_prop
  · intro H
    -- H : is_func x y z
    -- z is a subset of pSet_prod x y (from H), so z ∈ powerset(pSet_prod x y)
    have H_sub : z ⊆ pSet_prod x y := subset_prod_of_is_func H
    have H_pow : z ∈ PSet.powerset (pSet_prod x y) := PSet.mem_powerset.mpr H_sub
    rw [mem_unfold] at H_pow
    obtain ⟨j, Hj⟩ := H_pow
    rw [mem_unfold]
    refine ⟨⟨j, ?_⟩, Hj⟩
    -- need: is_func x y ((powerset (pSet_prod x y)).Func j)
    unfold is_func ZFSet.IsFunc at H ⊢
    rw [equiv_iff_eq] at Hj
    rw [← Hj]
    exact H

/-! ### card_ex_aleph_exists_mem (src line 1071) -/

/-! ### function.mk and related (src lines 1080-1132) -/

namespace function_mk

/-- Build a pSet function graph from a family `ψ : x.Type → PSet`.
    Port of `pSet.function.mk` (src/pSet_ordinal.lean:1080). -/
def mk {x : PSet.{u}} (ψ : x.Type → PSet.{u})
    (H_ext : ∀ i j, Equiv (x.Func i) (x.Func j) → Equiv (ψ i) (ψ j)) : PSet.{u} :=
  ⟨x.Type, fun i => pSet_pair (x.Func i) (ψ i)⟩

lemma mk_mem {x : PSet.{u}} {ψ : x.Type → PSet.{u}}
    {H_ext : ∀ i j, Equiv (x.Func i) (x.Func j) → Equiv (ψ i) (ψ j)}
    {i : x.Type} : pSet_pair (x.Func i) (ψ i) ∈ mk ψ H_ext :=
  PSet.func_mem (mk ψ H_ext) i

lemma mk_is_func {x y : PSet.{u}} (ψ : x.Type → PSet.{u})
    {H_ext : ∀ i j, Equiv (x.Func i) (x.Func j) → Equiv (ψ i) (ψ j)}
    (H_im : ∀ i, ψ i ∈ y) : is_func x y (mk ψ H_ext) := by
  rw [is_func_iff]
  constructor
  · apply subset_of_all_mem
    intro w hw
    rw [mem_unfold] at hw ⊢
    obtain ⟨i, hi⟩ := hw
    obtain ⟨j, hj⟩ := mem_unfold.mp (H_im i)
    refine ⟨⟨i, j⟩, ?_⟩
    apply PSet.Equiv.trans hi
    show PSet.Equiv (pSet_pair (x.Func i) (ψ i)) (pSet_pair (x.Func i) (y.Func j))
    exact equiv_iff_eq_pSet_pair.mp ⟨PSet.Equiv.refl _, hj⟩
  · intro z hz
    obtain ⟨i, hi⟩ := mem_unfold.mp hz
    refine ⟨ψ i, ?_, ?_⟩
    · rw [mem_unfold]; refine ⟨i, ?_⟩
      show PSet.Equiv (pSet_pair z (ψ i)) (pSet_pair (x.Func i) (ψ i))
      exact equiv_iff_eq_pSet_pair.mp ⟨hi, PSet.Equiv.refl _⟩
    · intro v hv
      rw [mem_unfold] at hv
      obtain ⟨k, hk⟩ := hv
      have ⟨hzk, hvk⟩ := equiv_iff_eq_pSet_pair.mpr hk
      have hki : PSet.Equiv (x.Func k) (x.Func i) := hzk.symm.trans hi
      exact PSet.Equiv.trans hvk (H_ext k i hki)

lemma mk_inj_of_inj {x : PSet.{u}} (ψ : x.Type → PSet.{u})
    (H_ext : ∀ i j, Equiv (x.Func i) (x.Func j) → Equiv (ψ i) (ψ j))
    (H_inj : ∀ i₁ i₂, Equiv (ψ i₁) (ψ i₂) → Equiv (x.Func i₁) (x.Func i₂)) :
    is_inj (mk ψ H_ext) := by
  intro w₁ w₂ v₁ v₂ ⟨Hpr₁, Hpr₂, H_eq⟩
  rw [mem_unfold] at Hpr₁ Hpr₂
  obtain ⟨i, Hi⟩ := Hpr₁
  obtain ⟨j, Hj⟩ := Hpr₂
  have ⟨hw₁xi, hv₁ψi⟩ := equiv_iff_eq_pSet_pair.mpr Hi
  have ⟨hw₂xj, hv₂ψj⟩ := equiv_iff_eq_pSet_pair.mpr Hj
  have hψiψj : PSet.Equiv (ψ i) (ψ j) := hv₁ψi.symm.trans (H_eq.trans hv₂ψj)
  have hxixj : PSet.Equiv (x.Func i) (x.Func j) := H_inj i j hψiψj
  exact hw₁xi.trans (hxixj.trans hw₂xj.symm)

end function_mk

/-! ### P_ext predicate (src lines 1144-1161) -/

/-! ### mem_sep_iff (src line 1163) -/

-- PSet.sep for P_ext-respecting predicates
-- Note: must use `PSet.sep p x` explicitly (not `{z ∈ x | p z}` which resolves to Set.sep)


/-! ### sep_subset (src line 1134) -/

/-! ### sep_equiv_iff (src line 1179) -/

lemma sep_equiv_iff {p₁ p₂ : PSet → Prop} {x : PSet}
    (H_congr₁ : P_ext p₁) (H_congr₂ : P_ext p₂) :
    Equiv (PSet.sep p₁ x) (PSet.sep p₂ x) ↔ ∀ z, z ∈ x ∧ p₁ z ↔ z ∈ x ∧ p₂ z := by
  constructor
  · intro H z
    rw [← mem_sep_iff H_congr₁, ← mem_sep_iff H_congr₂]
    exact PSet.Mem.congr_right H
  · intro H
    apply PSet.Mem.ext; intro z
    rw [mem_sep_iff H_congr₁, mem_sep_iff H_congr₂]
    exact H z

/-! ### mem_two (src line 1186) -/

lemma mem_two {x : PSet.{u}} (H : x ∈ (PSet.ofNat 2 : PSet.{u})) :
    Equiv x (PSet.ofNat 0 : PSet.{u}) ∨ Equiv x (PSet.ofNat 1 : PSet.{u}) := by
  -- ofNat 2 = insert (ofNat 1) (insert (ofNat 0) (insert (ofNat 0) ∅))
  -- membership means x ≡ ofNat 1 or x ∈ ofNat 1
  -- ofNat 1 = insert (ofNat 0) ∅, membership means x ≡ ofNat 0
  rcases PSet.mem_insert_iff.mp H with heq | hin
  · -- x ≡ ofNat 1
    right; exact heq
  · -- x ∈ ofNat 1 = insert (ofNat 0) ∅
    rcases PSet.mem_insert_iff.mp hin with heq | hin'
    · left; exact heq
    · -- x ∈ ofNat 0 = ∅, impossible
      exact absurd hin' (PSet.notMem_empty _)

/-! ### pair_mem.congr_right/left (src lines 1194-1215) -/

/-! ### section injects_powerset (src lines 1218-1369) -/

section injects_powerset

variable {x : PSet.{u}}

-- Abbreviation for functions x {0,1}
private abbrev fx2 (x : PSet.{u}) : PSet.{u} := functions x (PSet.ofNat 2 : PSet.{u})

-- Predicate: "z maps to 0 under χ"
private def preimage0 (x : PSet.{u}) (χ : (fx2 x).Type) : PSet → Prop :=
  fun z => pSet_pair z (PSet.ofNat 0 : PSet.{u}) ∈ (fx2 x).Func χ

-- For each function χ in fx2, the "preimage of 0" subset of x
private def f2ip_F (x : PSet.{u}) : (fx2 x).Type → PSet.{u} :=
  fun χ => PSet.sep (preimage0 x χ) x

lemma f2ip_P_ext {x : PSet.{u}} {χ : (fx2 x).Type} {b : PSet} :
    P_ext (fun z => pSet_pair z b ∈ (fx2 x).Func χ) :=
  P_ext_pair_mem_left

lemma f2ip_F_ext (x : PSet.{u}) :
    ∀ i j, Equiv ((fx2 x).Func i) ((fx2 x).Func j) → Equiv (f2ip_F x i) (f2ip_F x j) := by
  intro χ₁ χ₂ H_eqv
  -- f2ip_F x χ = PSet.sep (preimage0 x χ) x
  show Equiv (PSet.sep (preimage0 x χ₁) x) (PSet.sep (preimage0 x χ₂) x)
  apply (sep_equiv_iff (f2ip_P_ext (χ := χ₁)) (f2ip_P_ext (χ := χ₂))).mpr
  intro z
  constructor
  · rintro ⟨Hz, Hpr⟩
    refine ⟨Hz, ?_⟩
    rw [mem_iff, pSet_pair_sound] at Hpr ⊢
    rwa [← equiv_iff_eq.mp H_eqv]
  · rintro ⟨Hz, Hpr⟩
    refine ⟨Hz, ?_⟩
    rw [mem_iff, pSet_pair_sound] at Hpr ⊢
    rwa [equiv_iff_eq.mp H_eqv]

def f2ip (x : PSet.{u}) : PSet.{u} := function_mk.mk (f2ip_F x) (f2ip_F_ext x)

lemma mem_f2ip_iff {x a b : PSet.{u}} :
    pSet_pair a b ∈ f2ip x ↔
    a ∈ fx2 x ∧ b ∈ PSet.powerset x ∧
    Equiv b (PSet.sep (fun z => pSet_pair z (PSet.ofNat 0 : PSet.{u}) ∈ a) x) := by
  constructor
  · intro H
    rw [mem_unfold] at H
    obtain ⟨χ, Hχ⟩ := H
    have ⟨ha, hb⟩ := equiv_iff_eq_pSet_pair.mpr Hχ
    refine ⟨?_, ?_, ?_⟩
    · exact (PSet.Mem.congr_left ha).mpr (PSet.func_mem (fx2 x) χ)
    · rw [PSet.mem_powerset]
      exact (PSet.Subset.congr_left hb).mpr (sep_subset f2ip_P_ext)
    · apply PSet.Equiv.trans hb
      apply (sep_equiv_iff f2ip_P_ext P_ext_pair_mem_left).mpr
      intro z
      constructor
      · rintro ⟨Hz, Hpr⟩; exact ⟨Hz, (PSet.Mem.congr_right ha.symm).mp Hpr⟩
      · rintro ⟨Hz, Hpr⟩; exact ⟨Hz, (PSet.Mem.congr_right ha).mp Hpr⟩
  · rintro ⟨H₁, _H₂, H₃⟩
    rw [mem_unfold] at H₁ ⊢
    obtain ⟨χ, Hχ⟩ := H₁
    refine ⟨χ, ?_⟩
    show PSet.Equiv (pSet_pair a b) (pSet_pair ((fx2 x).Func χ) (f2ip_F x χ))
    apply equiv_iff_eq_pSet_pair.mp
    refine ⟨Hχ, PSet.Equiv.trans H₃ ?_⟩
    apply (sep_equiv_iff P_ext_pair_mem_left f2ip_P_ext).mpr
    intro z
    constructor
    · rintro ⟨Hz, Hpr⟩; exact ⟨Hz, (PSet.Mem.congr_right Hχ).mp Hpr⟩
    · rintro ⟨Hz, Hpr⟩; exact ⟨Hz, (PSet.Mem.congr_right Hχ.symm).mp Hpr⟩

lemma rel_eq_iff {x y f g : PSet.{u}} (H₁ : f ⊆ pSet_prod x y) (H₂ : g ⊆ pSet_prod x y) :
    Equiv f g ↔ ∀ a ∈ x, ∀ b ∈ y, pSet_pair a b ∈ f ↔ pSet_pair a b ∈ g := by
  constructor
  · intro H a _Ha b _Hb
    exact PSet.Mem.congr_right H
  · intro H
    apply PSet.Mem.ext; intro p
    constructor
    · intro hpf
      have hprod := all_mem_of_subset H₁ p hpf
      rw [mem_unfold] at hprod
      obtain ⟨⟨i, j⟩, hpr⟩ := hprod
      specialize H (x.Func i) (PSet.func_mem x i) (y.Func j) (PSet.func_mem y j)
      exact (PSet.Mem.congr_left hpr).mpr (H.mp ((PSet.Mem.congr_left hpr).mp hpf))
    · intro hpg
      have hprod := all_mem_of_subset H₂ p hpg
      rw [mem_unfold] at hprod
      obtain ⟨⟨i, j⟩, hpr⟩ := hprod
      specialize H (x.Func i) (PSet.func_mem x i) (y.Func j) (PSet.func_mem y j)
      exact (PSet.Mem.congr_left hpr).mpr (H.mpr ((PSet.Mem.congr_left hpr).mp hpg))

lemma false_of_zero_eq_one (H : Equiv (PSet.ofNat 0 : PSet.{u}) (PSet.ofNat 1 : PSet.{u})) :
    False := ofNat_inj (Nat.zero_ne_one) H

lemma function_to_2_eq_aux₂ {w : PSet} (Hfunc : is_func x (PSet.ofNat 2) w) {a} :
    pSet_pair a (PSet.ofNat 0) ∈ w → pSet_pair a (PSet.ofNat 1) ∈ w → False := by
  intro H₁ H₂
  rw [is_func_iff] at Hfunc
  obtain ⟨_H_sub, H⟩ := Hfunc
  have Ha : a ∈ x := (mem_pSet_prod_iff.mp (all_mem_of_subset _H_sub _ H₁)).1
  obtain ⟨_w', _Hw'₁, Hw'₂⟩ := H a Ha
  have h1 := Hw'₂ (PSet.ofNat 0) H₁
  have h2 := Hw'₂ (PSet.ofNat 1) H₂
  -- h1 : Equiv (ofNat 0) _w', h2 : Equiv (ofNat 1) _w'
  exact false_of_zero_eq_one (h1.trans h2.symm)

-- Auxiliary: sep for predicate "pair z k ∈ w" is P_ext-respecting
private lemma P_ext_pair_in_w {k w : PSet} : P_ext (fun z => pSet_pair z k ∈ w) :=
  P_ext_pair_mem_left

lemma function_to_2_eq_aux {w₁ w₂ : PSet}
    (Hfunc₁ : is_func x (PSet.ofNat 2) w₁)
    (Hfunc₂ : is_func x (PSet.ofNat 2) w₂)
    (H_eq : Equiv (PSet.sep (fun z => pSet_pair z (PSet.ofNat 0) ∈ w₁) x)
                  (PSet.sep (fun z => pSet_pair z (PSet.ofNat 0) ∈ w₂) x)) :
    Equiv (PSet.sep (fun z => pSet_pair z (PSet.ofNat 1) ∈ w₁) x)
          (PSet.sep (fun z => pSet_pair z (PSet.ofNat 1) ∈ w₂) x) := by
  apply PSet.Mem.ext; intro w
  constructor
  · intro Hmem
    rw [mem_sep_iff P_ext_pair_in_w] at Hmem ⊢
    obtain ⟨Hx, H1⟩ := Hmem
    refine ⟨Hx, ?_⟩
    by_contra Hcontra
    obtain ⟨k, Hk₁, Hk₂⟩ := is_total_of_is_func Hfunc₂ w Hx
    rcases mem_two Hk₁ with H_zero | H_one
    · have H0 : pSet_pair w (PSet.ofNat 0) ∈ w₂ := (pSet_pair_mem_congr_right H_zero).mp Hk₂
      have Hmem2 : w ∈ PSet.sep (fun z => pSet_pair z (PSet.ofNat 0) ∈ w₂) x :=
        (mem_sep_iff P_ext_pair_in_w).mpr ⟨Hx, H0⟩
      have Hmem1 : w ∈ PSet.sep (fun z => pSet_pair z (PSet.ofNat 0) ∈ w₁) x :=
        (PSet.Mem.congr_right H_eq.symm).mp Hmem2
      exact function_to_2_eq_aux₂ Hfunc₁ ((mem_sep_iff P_ext_pair_in_w).mp Hmem1).2 H1
    · exact Hcontra ((pSet_pair_mem_congr_right H_one).mp Hk₂)
  · intro Hmem
    rw [mem_sep_iff P_ext_pair_in_w] at Hmem ⊢
    obtain ⟨Hx, H1⟩ := Hmem
    refine ⟨Hx, ?_⟩
    by_contra Hcontra
    obtain ⟨k, Hk₁, Hk₂⟩ := is_total_of_is_func Hfunc₁ w Hx
    rcases mem_two Hk₁ with H_zero | H_one
    · have H0 : pSet_pair w (PSet.ofNat 0) ∈ w₁ := (pSet_pair_mem_congr_right H_zero).mp Hk₂
      have Hmem1 : w ∈ PSet.sep (fun z => pSet_pair z (PSet.ofNat 0) ∈ w₁) x :=
        (mem_sep_iff P_ext_pair_in_w).mpr ⟨Hx, H0⟩
      have Hmem2 : w ∈ PSet.sep (fun z => pSet_pair z (PSet.ofNat 0) ∈ w₂) x :=
        (PSet.Mem.congr_right H_eq).mp Hmem1
      exact function_to_2_eq_aux₂ Hfunc₂ ((mem_sep_iff P_ext_pair_in_w).mp Hmem2).2 H1
    · exact Hcontra ((pSet_pair_mem_congr_right H_one).mp Hk₂)

lemma functions_to_2_eq {w₁ w₂ : PSet}
    (H_eq : Equiv (PSet.sep (fun z => pSet_pair z (PSet.ofNat 0) ∈ w₁) x)
                  (PSet.sep (fun z => pSet_pair z (PSet.ofNat 0) ∈ w₂) x))
    (H₁₁ : w₁ ∈ functions x (PSet.ofNat 2))
    (H₂₁ : w₂ ∈ functions x (PSet.ofNat 2)) : Equiv w₁ w₂ := by
  have H'₁₁ := H₁₁
  have H'₂₁ := H₂₁
  rw [mem_functions_iff] at H₁₁ H₂₁
  rw [is_func_iff] at H₁₁ H₂₁
  obtain ⟨H₁_sub, H₁⟩ := H₁₁
  obtain ⟨H₂_sub, _H₂⟩ := H₂₁
  rw [rel_eq_iff H₁_sub H₂_sub]
  intro a Ha b Hb
  constructor
  · -- w₁ → w₂ direction: use H_eq to move from sep_w₁ to sep_w₂
    intro H
    rcases mem_two Hb with H_zero | H_one
    · rw [pSet_pair_mem_congr_right H_zero] at H ⊢
      -- H : pair a 0 ∈ w₁; want: pair a 0 ∈ w₂
      have Hmem : a ∈ PSet.sep (fun z => pSet_pair z (PSet.ofNat 0) ∈ w₁) x :=
        (mem_sep_iff P_ext_pair_in_w).mpr ⟨Ha, H⟩
      exact ((mem_sep_iff P_ext_pair_in_w).mp ((PSet.Mem.congr_right H_eq).mp Hmem)).2
    · replace H_eq := function_to_2_eq_aux (mem_functions_iff _ |>.mp H'₁₁)
        (mem_functions_iff _ |>.mp H'₂₁) H_eq
      rw [pSet_pair_mem_congr_right H_one] at H ⊢
      have Hmem : a ∈ PSet.sep (fun z => pSet_pair z (PSet.ofNat 1) ∈ w₁) x :=
        (mem_sep_iff P_ext_pair_in_w).mpr ⟨Ha, H⟩
      exact ((mem_sep_iff P_ext_pair_in_w).mp ((PSet.Mem.congr_right H_eq).mp Hmem)).2
  · -- w₂ → w₁ direction: use H_eq.symm
    intro H
    rcases mem_two Hb with H_zero | H_one
    · rw [pSet_pair_mem_congr_right H_zero] at H ⊢
      have Hmem : a ∈ PSet.sep (fun z => pSet_pair z (PSet.ofNat 0) ∈ w₂) x :=
        (mem_sep_iff P_ext_pair_in_w).mpr ⟨Ha, H⟩
      exact ((mem_sep_iff P_ext_pair_in_w).mp ((PSet.Mem.congr_right H_eq.symm).mp Hmem)).2
    · replace H_eq := function_to_2_eq_aux (mem_functions_iff _ |>.mp H'₁₁)
        (mem_functions_iff _ |>.mp H'₂₁) H_eq
      rw [pSet_pair_mem_congr_right H_one] at H ⊢
      have Hmem : a ∈ PSet.sep (fun z => pSet_pair z (PSet.ofNat 1) ∈ w₂) x :=
        (mem_sep_iff P_ext_pair_in_w).mpr ⟨Ha, H⟩
      exact ((mem_sep_iff P_ext_pair_in_w).mp ((PSet.Mem.congr_right H_eq.symm).mp Hmem)).2

lemma functions_2_injects_into_powerset (x : PSet.{u}) :
    ∃ (f : PSet.{u}), is_injective_function
      (functions x (PSet.ofNat 2) : PSet.{u}) (PSet.powerset x : PSet.{u}) f := by
  refine ⟨f2ip x, ?_, ?_⟩
  · -- is_func (functions x 2) (powerset x) (f2ip x)
    unfold f2ip
    apply function_mk.mk_is_func
    intro χ
    rw [PSet.mem_powerset]
    exact sep_subset f2ip_P_ext
  · -- is_inj (f2ip x): follows from functions_to_2_eq via mem_f2ip_iff
    intro w₁ w₂ v₁ v₂ ⟨H₁, H₂, H_eq⟩
    rw [mem_f2ip_iff] at H₁ H₂
    obtain ⟨H₁₁, _H₁₂, H₁₃⟩ := H₁
    obtain ⟨H₂₁, _H₂₂, H₂₃⟩ := H₂
    have : Equiv (PSet.sep (fun z => pSet_pair z (PSet.ofNat 0) ∈ w₁) x)
                 (PSet.sep (fun z => pSet_pair z (PSet.ofNat 0) ∈ w₂) x) := by
      -- H₁₃ : Equiv v₁ (sep ... w₁), H₂₃ : Equiv v₂ (sep ... w₂), H_eq : Equiv v₁ v₂
      exact H₁₃.symm.trans (H_eq.trans H₂₃)
    exact functions_to_2_eq this H₁₁ H₂₁

end injects_powerset

/-! ### eq_of_is_func_of_eq (src line 1372) -/

lemma eq_of_is_func_of_eq {a b c d : PSet.{u}} {x y f : PSet.{u}}
    (H_func : is_func x y f) (H₁ : pSet_pair a c ∈ f) (H₂ : pSet_pair b d ∈ f)
    (H_eq : Equiv a b) : Equiv c d := by
  rw [is_func_iff] at H_func
  obtain ⟨H_sub, H⟩ := H_func
  have Ha : a ∈ x := (mem_pSet_prod_iff.mp (all_mem_of_subset H_sub _ H₁)).1
  obtain ⟨_w, _Hw₁, Hw₂⟩ := H a Ha
  have h1 : Equiv c _w := Hw₂ c H₁
  have h2 : Equiv d _w := by
    apply Hw₂
    exact (pSet_pair_mem_congr_left H_eq).mpr H₂
  exact PSet.Equiv.trans h1 h2.symm

/-! ### exists_mem_of_nonzero, exists_mem_of_regular (src lines 1384-1388) -/

lemma exists_mem_of_nonzero {η : Ordinal} (H_nonzero : 0 < η) :
    ∃ z : PSet, z ∈ ordinalMk η :=
  ⟨ordinalMk 0, mk_mem_mk_of_lt H_nonzero⟩

open Cardinal in
lemma exists_mem_of_regular {κ : Cardinal} (H_reg : Cardinal.IsRegular κ) :
    ∃ z : PSet, z ∈ card_ex κ :=
  exists_mem_of_nonzero H_reg.ord_pos

end PSet

end -- noncomputable section
end Mod_Flypitch4_PSetOrdinal

section Mod_Flypitch4_SetTheoryExt
set_option autoImplicit true
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2019 The Flypitch Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Authors: Jesse Han, Floris van Doorn
Lean 4 port: Ian Klatzco, Claude
-/
/- Lean 4 port of src/set_theory.lean -/


/-! ## Lean 3 → Lean 4 Port: scope-narrowed slice of `src/set_theory.lean`

The original Lean 3 `set_theory.lean` (713 lines) bundles two largely independent
chunks of infrastructure:

1. **The delta-system lemma** and its supporting machinery (lines 1–388).
2. **CCC (Countable Chain Condition)** plus the **product topology** section
   (lines 389–713).

Cross-flypitch grep confirms only **two** symbols from this file are used by any
other Lean 3 source:

- `countable_chain_condition` — used by `src/regular_open_algebra.lean`.
- `countable_chain_condition_pi` — called once at `src/cantor_space.lean:436`.

Everything else (`is_delta_system` and friends, the `delta_system_lemma_*`
theorems, `pi_basis`, `pi_subbasis`, `support`, `extend`, `eq_on'`, …) is
internal scaffolding that the Lean 3 authors wrote but never ended up using on
the path to `independence_of_CH`. It has been dropped from the port.

If a future port needs the dropped material, the Lean 3 source remains
verbatim in `src/set_theory.lean` as a reference.

### Renames (Lean 3 → Lean 4)

- `pairwise_disjoint s` (set-valued, Lean 3) → `s.PairwiseDisjoint id`
-/

universe u v

open Set TopologicalSpace Cardinal

/-! ## CCC: Countable Chain Condition -/

section CCC

variable (α : Type u) [TopologicalSpace α]

variable {α}

lemma countable_chain_condition_of_nonempty
    (h : ∀ s : Set (Set α), (∀ ⦃o⦄, o ∈ s → o ≠ ∅) → (∀ ⦃o⦄, o ∈ s → IsOpen o) →
      s.PairwiseDisjoint id → s.Countable) : countable_chain_condition α := by
  intro s open_s hs
  let s' : Set (Set α) := s \ {∅}
  have hs' : ∀ ⦃o : Set α⦄, o ∈ s' → o ≠ ∅ := fun o ho h2o => ho.2 (by rw [mem_singleton_iff, h2o])
  have open_s' : ∀ ⦃o : Set α⦄, o ∈ s' → IsOpen o := fun o ho => open_s ho.1
  have h2s' : s'.PairwiseDisjoint id := hs.subset diff_subset
  have hcountable : s'.Countable := h s' hs' open_s' h2s'
  exact (hcountable.insert ∅).mono (by rw [insert_diff_singleton]; exact subset_insert _ _)

/-- In a separable space, the CCC holds. -/
lemma countable_chain_condition_of_separable_space [SeparableSpace α] :
    countable_chain_condition α := by
  intro s open_s hs
  suffices h : (s \ {(∅ : Set α)}).Countable by
    have hsub : s ⊆ insert (∅ : Set α) (s \ {∅}) := by
      intro o ho
      rcases eq_or_ne o ∅ with rfl | hne
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_iff.mpr (Or.inr ⟨ho, fun h => hne (Set.mem_singleton_iff.mp h)⟩)
    exact (h.insert ∅).mono hsub
  apply Set.PairwiseDisjoint.countable_of_isOpen (s := id) (a := s \ {(∅ : Set α)})
  · intro o ⟨ho, _⟩ o' ⟨ho', _⟩ hne
    exact hs ho ho' hne
  · intro o ⟨ho, _⟩; exact open_s ho
  · intro o ⟨_, hne⟩
    exact Set.nonempty_iff_ne_empty.mpr (fun h => hne (Set.mem_singleton_iff.mpr h))

lemma countable_chain_condition_of_countable (h : #α ≤ ℵ₀) : countable_chain_condition α := by
  haveI : Countable α := Cardinal.mk_le_aleph0_iff.mp h
  haveI : SeparableSpace α := inferInstance
  exact countable_chain_condition_of_separable_space

/-- CCC is preserved when we can witness it on a topological basis. -/
lemma countable_chain_condition_of_topological_basis (B : Set (Set α))
    (hB : IsTopologicalBasis B)
    (h : ∀ s : Set (Set α), s ⊆ B → s.PairwiseDisjoint id → s.Countable) :
    countable_chain_condition α := by
  apply countable_chain_condition_of_nonempty
  intro s s_nonempty s_open hs
  -- For each x ∈ s, choose a non-empty basis element b ⊆ x.
  have hpick : ∀ x : s, ∃ b : Set α, b ∈ B ∧ b ≠ ∅ ∧ b ⊆ x.1 := by
    rintro ⟨x, hx⟩
    have hxne : x.Nonempty := Set.nonempty_iff_ne_empty.mpr (s_nonempty hx)
    obtain ⟨y, hy⟩ := hxne
    obtain ⟨b, hbB, hyb, hbx⟩ := hB.isOpen_iff.mp (s_open hx) y hy
    refine ⟨b, hbB, ?_, hbx⟩
    intro hbe; rw [hbe] at hyb; exact hyb
  choose f hfB hfne hfsub using hpick
  -- s' = range of f.
  let s' : Set (Set α) := Set.range f
  have hs'B : s' ⊆ B := by rintro _ ⟨x, rfl⟩; exact hfB x
  have hs'pd : s'.PairwiseDisjoint id := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hne
    have hxy' : x ≠ y := by
      rintro rfl; exact hne rfl
    have h1 : (x : Set α) ≠ y := fun h => hxy' (Subtype.ext h)
    exact (hs x.2 y.2 h1).mono (hfsub x) (hfsub y)
  have hs'count : s'.Countable := h s' hs'B hs'pd
  -- Now f : s → s' is injective: f x non-empty subset of both x.1 and y.1
  -- forces x.1 = y.1 (else they would be disjoint).
  have hf_inj : Function.Injective f := by
    intro x y hxy
    by_contra hne
    have hxy' : (x : Set α) ≠ y := fun h => hne (Subtype.ext h)
    have hd : Disjoint (x : Set α) (y : Set α) := hs x.2 y.2 hxy'
    have : (f x).Nonempty := Set.nonempty_iff_ne_empty.mpr (hfne x)
    obtain ⟨z, hz⟩ := this
    have hzx : z ∈ (x : Set α) := hfsub x hz
    have hzy : z ∈ (y : Set α) := hfsub y (hxy ▸ hz)
    have : ¬ Disjoint (x : Set α) (y : Set α) := by
      rw [Set.not_disjoint_iff]; exact ⟨z, hzx, hzy⟩
    exact this hd
  -- Therefore s.Countable, since f : s → s' is injective.
  have hs_count : s.Countable := by
    have hsub : Countable (Set.range f) := hs'count.to_subtype
    have : Countable s := by
      have hf' : Function.Injective (fun x : s => (⟨f x, Set.mem_range_self x⟩ : Set.range f)) := by
        intro x y hxy
        exact hf_inj (Subtype.ext_iff.mp hxy)
      exact hf'.countable
    exact Set.countable_coe_iff.mp this
  exact hs_count

end CCC

/-! ## Δ-system lemma (uncountable case, for finite-set families) -/

namespace DeltaSystemAux

/-- Helper: an uncountable set has cardinality `> ℵ₀`. -/
private lemma aleph0_lt_of_not_countable {ι : Type v} {t : Set ι} (h : ¬ t.Countable) :
    ℵ₀ < #t := by
  rw [← not_le]
  intro hle
  exact h (Cardinal.le_aleph0_iff_set_countable.mp hle)

/-- Pigeonhole: an uncountable family `f : ι → ℕ` has an uncountable fiber. -/
private lemma exists_uncountable_fiber_nat {ι : Type v} (f : ι → ℕ)
    (hι : ¬ (Set.univ : Set ι).Countable) :
    ∃ n : ℕ, ¬ (f ⁻¹' {n}).Countable := by
  by_contra hne
  push_neg at hne
  -- ι = ⋃ n, f ⁻¹' {n}
  have huniv : (Set.univ : Set ι) = ⋃ n : ℕ, f ⁻¹' {n} := by
    ext x; simp
  apply hι
  rw [huniv]
  exact Set.countable_iUnion hne

/-- The Δ-system lemma for size-`n` families (induction on `n`).

If `A : ι → Set α` is an uncountable family of finite sets all of size `n`,
then there is an uncountable subfamily forming a Δ-system. -/
private theorem delta_system_size_n {α : Type u} {ι : Type v}
    (n : ℕ) (A : ι → Set α)
    (hι : ¬ (Set.univ : Set ι).Countable)
    (hA_fin : ∀ i, (A i).Finite)
    (hA_card : ∀ i, Set.ncard (A i) = n) :
    ∃ t : Set ι, ¬ t.Countable ∧ ∃ root : Set α,
      ∀ ⦃x⦄, x ∈ t → ∀ ⦃y⦄, y ∈ t → x ≠ y → A x ∩ A y = root := by
  induction n generalizing ι with
  | zero =>
    -- Every A i is empty.
    refine ⟨Set.univ, hι, ∅, ?_⟩
    intro x _ y _ _
    have hx : A x = ∅ := by
      have h0 : Set.ncard (A x) = 0 := hA_card x
      exact (Set.ncard_eq_zero (hA_fin x)).mp h0
    rw [hx, Set.empty_inter]
  | succ n ih =>
    by_cases hcase : ∃ x : α, ¬ {i | x ∈ A i}.Countable
    · -- Case 1: pick such x. Restrict to t₀ = {i | x ∈ A i}.
      obtain ⟨x, hx⟩ := hcase
      let t₀ : Set ι := {i | x ∈ A i}
      let A' : t₀ → Set α := fun i => A i.1 \ {x}
      have hA'_fin : ∀ i : t₀, (A' i).Finite := fun i => (hA_fin i.1).diff
      have hA'_card : ∀ i : t₀, Set.ncard (A' i) = n := by
        intro i
        have hxA : x ∈ A i.1 := i.2
        have h := Set.ncard_diff_singleton_add_one hxA (hA_fin i.1)
        have h2 : Set.ncard (A i.1) = n + 1 := hA_card i.1
        change Set.ncard (A i.1 \ {x}) = n
        omega
      have ht₀_ucnt : ¬ (Set.univ : Set t₀).Countable := by
        intro hc
        apply hx
        rw [Set.countable_univ_iff] at hc
        exact Set.countable_coe_iff.mp hc
      obtain ⟨t', ht'_ucnt, r', hr'⟩ := ih A' ht₀_ucnt hA'_fin hA'_card
      -- Push t' down to ι.
      let t : Set ι := Subtype.val '' t'
      have ht_inj : Set.InjOn (Subtype.val : t₀ → ι) t' := fun a _ b _ h => Subtype.ext h
      have ht_ucnt : ¬ t.Countable := by
        intro hc
        apply ht'_ucnt
        exact Set.countable_of_injective_of_countable_image ht_inj hc
      refine ⟨t, ht_ucnt, insert x r', ?_⟩
      rintro _ ⟨⟨a, ha₀⟩, hat', rfl⟩ _ ⟨⟨b, hb₀⟩, hbt', rfl⟩ hab
      have hab' : (⟨a, ha₀⟩ : t₀) ≠ ⟨b, hb₀⟩ := fun h => hab (congr_arg Subtype.val h)
      have h_intersect : A' ⟨a, ha₀⟩ ∩ A' ⟨b, hb₀⟩ = r' := hr' hat' hbt' hab'
      -- Compute A a ∩ A b = insert x r'.
      ext y
      simp only [Set.mem_inter_iff, Set.mem_insert_iff]
      constructor
      · rintro ⟨hya, hyb⟩
        by_cases hyx : y = x
        · exact Or.inl hyx
        · refine Or.inr ?_
          have hyA' : y ∈ A' ⟨a, ha₀⟩ ∩ A' ⟨b, hb₀⟩ := by
            refine ⟨⟨hya, ?_⟩, ⟨hyb, ?_⟩⟩ <;> simp [hyx]
          rw [h_intersect] at hyA'
          exact hyA'
      · rintro (rfl | hyr)
        · exact ⟨ha₀, hb₀⟩
        · have : y ∈ A' ⟨a, ha₀⟩ ∩ A' ⟨b, hb₀⟩ := by rw [h_intersect]; exact hyr
          exact ⟨this.1.1, this.2.1⟩
    · -- Case 2: every x ∈ α appears in countably many A i.
      push_neg at hcase
      -- Key fact: for any countable s : Set α, only countably many i have A i ∩ s ≠ ∅.
      have key : ∀ s : Set α, s.Countable →
          {i : ι | (A i ∩ s).Nonempty}.Countable := by
        intro s hs
        have hsub : {i : ι | (A i ∩ s).Nonempty} ⊆ ⋃ y ∈ s, {i | y ∈ A i} := by
          intro i ⟨y, hy⟩
          exact Set.mem_iUnion₂.mpr ⟨y, hy.2, hy.1⟩
        exact Set.Countable.mono hsub (hs.biUnion (fun y _ => hcase y))
      -- Each A i is nonempty (size n+1 > 0).
      have hAne : ∀ i, (A i).Nonempty := by
        intro i
        rw [← Set.ncard_pos (hA_fin i), hA_card i]
        omega
      -- Apply Zorn to get a maximal disjoint family.
      let P : Set ι → Prop := fun M => M.PairwiseDisjoint A
      have hP_chain : ∀ c ⊆ {M | P M}, IsChain (· ⊆ ·) c → ∃ ub ∈ {M | P M}, ∀ s ∈ c, s ⊆ ub := by
        intro c hc hchain
        refine ⟨⋃₀ c, ?_, fun s hs => Set.subset_sUnion_of_mem hs⟩
        rintro i ⟨M₁, hM₁c, hi⟩ j ⟨M₂, hM₂c, hj⟩ hij
        rcases hchain.total hM₁c hM₂c with hsub | hsub
        · exact (hc hM₂c) (hsub hi) hj hij
        · exact (hc hM₁c) hi (hsub hj) hij
      obtain ⟨M, hM_max⟩ := zorn_subset {M | P M} hP_chain
      have hM_S : P M := hM_max.prop
      -- Claim: M is uncountable.
      by_cases hM_cnt : M.Countable
      · -- Contradiction: extend M.
        let B : Set α := ⋃ i ∈ M, A i
        have hB_cnt : B.Countable :=
          hM_cnt.biUnion (fun i _ => (hA_fin i).countable)
        have hbad_cnt : {i : ι | (A i ∩ B).Nonempty}.Countable := key B hB_cnt
        -- Find i₀ ∉ {i | (A i ∩ B).Nonempty}.
        have hex : ∃ i : ι, ¬ (A i ∩ B).Nonempty := by
          by_contra hne
          push_neg at hne
          apply hι
          have huniv : (Set.univ : Set ι) ⊆ {i | (A i ∩ B).Nonempty} := fun i _ => hne i
          exact hbad_cnt.mono huniv
        obtain ⟨i₀, hi₀⟩ := hex
        rw [Set.not_nonempty_iff_eq_empty] at hi₀
        have hi₀_dis : ∀ i ∈ M, Disjoint (A i₀) (A i) := by
          intro i hi
          rw [Set.disjoint_iff_inter_eq_empty]
          have hsub : A i₀ ∩ A i ⊆ A i₀ ∩ B := fun y ⟨ha, hb⟩ =>
            ⟨ha, Set.mem_biUnion hi hb⟩
          exact Set.subset_eq_empty hsub hi₀
        have hi₀_notM : i₀ ∉ M := by
          intro hin
          have hAi : A i₀ ⊆ B := Set.subset_biUnion_of_mem hin
          obtain ⟨y, hy⟩ := hAne i₀
          have : y ∈ A i₀ ∩ B := ⟨hy, hAi hy⟩
          rw [hi₀] at this
          exact this.elim
        -- Build M' := insert i₀ M, still pairwise disjoint.
        let M' : Set ι := insert i₀ M
        have hM'_P : P M' := by
          intro a ha b hb hab
          simp only [M', Set.mem_insert_iff] at ha hb
          rcases ha with rfl | ha
          · rcases hb with rfl | hb
            · exact absurd rfl hab
            · exact hi₀_dis b hb
          · rcases hb with rfl | hb
            · exact (hi₀_dis a ha).symm
            · exact hM_S ha hb hab
        have hM_sub : M ⊆ M' := Set.subset_insert _ _
        have heq : M' = M := hM_max.eq_of_superset hM'_P hM_sub
        have hin : i₀ ∈ M := heq ▸ Set.mem_insert _ _
        exact absurd hin hi₀_notM
      -- M is uncountable: take t := M, root := ∅.
      refine ⟨M, hM_cnt, ∅, ?_⟩
      intro a ha b hb hab
      exact Set.disjoint_iff_inter_eq_empty.mp (hM_S ha hb hab)

end DeltaSystemAux

/-- The Δ-system lemma at `ω₁`: any uncountably-indexed family of finite sets
contains an uncountable Δ-subsystem. (Lean 3 source:
`src/set_theory.lean:308 (delta_system_lemma_uncountable)`.) -/
theorem delta_system_lemma_aleph1
    {α : Type u} {ι : Type v} (A : ι → Set α)
    (hι : ℵ₀ < #ι) (h2A : ∀ i, (A i).Finite) :
    ∃ t : Set ι, ℵ₀ < #t ∧ IsDeltaSystem (fun i : t => A i.1) := by
  -- Step 1: pigeonhole on the size function. Some size `n` has uncountable preimage.
  have hι_uncnt : ¬ (Set.univ : Set ι).Countable := by
    intro hc
    have hCount : Countable ι := by
      rw [← Set.countable_univ_iff]; exact hc
    have : #ι ≤ ℵ₀ := Cardinal.mk_le_aleph0_iff.mpr hCount
    exact absurd hι (not_lt.mpr this)
  let f : ι → ℕ := fun i => Set.ncard (A i)
  obtain ⟨n, hn⟩ := DeltaSystemAux.exists_uncountable_fiber_nat f hι_uncnt
  let t₀ : Set ι := f ⁻¹' {n}
  let A' : t₀ → Set α := fun i => A i.1
  have ht₀_uncnt : ¬ (Set.univ : Set t₀).Countable := by
    intro hc
    apply hn
    rw [Set.countable_univ_iff] at hc
    exact Set.countable_coe_iff.mp hc
  have hA'_fin : ∀ i : t₀, (A' i).Finite := fun i => h2A i.1
  have hA'_card : ∀ i : t₀, Set.ncard (A' i) = n := fun i => i.2
  obtain ⟨t', ht'_uncnt, root, hroot⟩ :=
    DeltaSystemAux.delta_system_size_n n A' ht₀_uncnt hA'_fin hA'_card
  let t : Set ι := Subtype.val '' t'
  have ht_inj : Set.InjOn (Subtype.val : t₀ → ι) t' := fun a _ b _ h => Subtype.ext h
  refine ⟨t, ?_, root, ?_⟩
  · -- t is uncountable.
    apply DeltaSystemAux.aleph0_lt_of_not_countable
    intro hc
    exact ht'_uncnt (Set.countable_of_injective_of_countable_image ht_inj hc)
  · -- Δ-system property.
    rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
    obtain ⟨a, hat', rfl⟩ := hx
    obtain ⟨b, hbt', rfl⟩ := hy
    have hab' : a ≠ b := by
      intro h; apply hxy
      apply Subtype.ext
      show (↑a : ι) = ↑b
      rw [h]
    exact hroot hat' hbt' hab'

/-! ## CCC for product topologies -/

variable {α : Type u} {β : α → Type v} [∀ x, TopologicalSpace (β x)]

private lemma isTopologicalBasis_piOpenBasis :
    IsTopologicalBasis (piOpenBasis (β := β)) :=
  isTopologicalBasis_pi (X := β) (T := fun _ => { U | IsOpen U })
    (fun _ => isTopologicalBasis_opens)

/-- Restricting a pi-basis element to a coordinate subset `R` yields an open
set in `(∀ x : R, β x)`. -/
private lemma isOpen_restrict_image_piOpenBasis
    (R : Set α) {S : Set (∀ x, β x)} (hS : S ∈ piOpenBasis (β := β)) :
    IsOpen ((fun f : ∀ x, β x => fun x : R => f x.1) '' S) := by
  classical
  obtain ⟨U, F, hU, rfl⟩ := hS
  -- Key claim: image equals an explicit pi cylinder in (∀ x : R, β x).
  by_cases hpi : ((F : Set α).pi U).Nonempty
  · -- Non-empty case: image = (F ∩ R).pi (U ∘ ↑)
    obtain ⟨f₀, hf₀⟩ := hpi
    have himg : (fun f : ∀ x, β x => fun x : R => f x.1) '' ((F : Set α).pi U) =
        (Subtype.val ⁻¹' (F : Set α) : Set R).pi (fun x : R => U x.1) := by
      ext g
      constructor
      · rintro ⟨f, hf, rfl⟩ ⟨x, hxR⟩ hxF
        exact hf x hxF
      · intro hg
        refine ⟨fun x => if hx : x ∈ R then g ⟨x, hx⟩ else f₀ x, ?_, ?_⟩
        · intro x hxF
          by_cases hxR : x ∈ R
          · simp only [dif_pos hxR]; exact hg ⟨x, hxR⟩ hxF
          · simp only [dif_neg hxR]; exact hf₀ x hxF
        · funext ⟨x, hxR⟩; simp only [dif_pos hxR]
    rw [himg]
    apply isTopologicalBasis_piOpenBasis.isOpen
    refine ⟨fun x : R => U x.1, F.subtype (· ∈ R), ?_, ?_⟩
    · intro x hx
      rw [Finset.mem_subtype] at hx
      exact hU x.1 hx
    · ext g
      constructor
      · intro hg x hxF
        rw [Finset.mem_coe, Finset.mem_subtype] at hxF
        exact hg ⟨x, x.2⟩ hxF
      · intro hg ⟨x, hxR⟩ hxF
        have : (⟨x, hxR⟩ : R) ∈ F.subtype (· ∈ R) := by
          rw [Finset.mem_subtype]; exact hxF
        exact hg _ this
  · -- Empty case: image is empty.
    rw [Set.not_nonempty_iff_eq_empty] at hpi
    rw [hpi, Set.image_empty]
    exact isOpen_empty

/-- Disjoint pi-basis elements whose supports form a Δ-system with root `R`
have disjoint restrictions to `R`. -/
private lemma disjoint_restrict_image_of_delta
    {S₁ S₂ : Set (∀ x, β x)}
    {U₁ U₂ : ∀ x, Set (β x)} {F₁ F₂ : Finset α}
    (h₁ : S₁ = (F₁ : Set α).pi U₁) (h₂ : S₂ = (F₂ : Set α).pi U₂)
    (hd : Disjoint S₁ S₂) (R : Set α)
    (hroot : ((F₁ : Set α)) ∩ ((F₂ : Set α)) = R) :
    Disjoint ((fun f : ∀ x, β x => fun x : R => f x.1) '' S₁)
             ((fun f : ∀ x, β x => fun x : R => f x.1) '' S₂) := by
  classical
  rw [Set.disjoint_iff_inter_eq_empty, Set.eq_empty_iff_forall_notMem]
  rintro g ⟨⟨f₁, hf₁S, rfl⟩, ⟨f₂, hf₂S, hfeq⟩⟩
  -- Construct f := f₁ on F₁, f₂ off F₁. Then f ∈ S₁ and f ∈ S₂.
  rw [h₁] at hf₁S
  rw [h₂] at hf₂S
  let f : ∀ x, β x := fun x => if x ∈ F₁ then f₁ x else f₂ x
  have hfS₁ : f ∈ S₁ := by
    rw [h₁]
    intro x hxF
    simp only [Finset.mem_coe] at hxF
    show f x ∈ U₁ x
    simp only [f, if_pos hxF]
    exact hf₁S x hxF
  have hfS₂ : f ∈ S₂ := by
    rw [h₂]
    intro x hxF
    simp only [Finset.mem_coe] at hxF
    show f x ∈ U₂ x
    by_cases hx1 : x ∈ F₁
    · -- x ∈ F₁ ∩ F₂ ⊆ R; use that f₁ and f₂ agree on R
      have hxR : x ∈ R := by
        rw [← hroot]
        exact ⟨hx1, hxF⟩
      simp only [f, if_pos hx1]
      have heq : f₂ x = f₁ x := by
        have := congr_fun hfeq ⟨x, hxR⟩
        simpa using this
      rw [← heq]
      exact hf₂S x hxF
    · simp only [f, if_neg hx1]
      exact hf₂S x hxF
  exact (Set.disjoint_iff_forall_ne.mp hd hfS₁ hfS₂) rfl

theorem countable_chain_condition_pi
    (h : ∀ s : Set α, s.Finite → countable_chain_condition (∀ x : s, β x)) :
    countable_chain_condition (∀ x, β x) := by
  classical
  apply countable_chain_condition_of_topological_basis (piOpenBasis (β := β))
    isTopologicalBasis_piOpenBasis
  intro C hC h2C
  by_contra h3Cne
  have h3C : ℵ₀ < #C := by
    by_contra hle
    push_neg at hle
    exact h3Cne (Cardinal.le_aleph0_iff_set_countable.mp hle)
  -- For each S ∈ C, choose its support data via the basis description.
  have hCdata : ∀ S : C, ∃ (U : ∀ x, Set (β x)) (F : Finset α),
      (∀ x ∈ F, IsOpen (U x)) ∧ S.1 = (F : Set α).pi U := by
    rintro ⟨S, hS⟩; exact hC hS
  choose U F hUopen hSeq using hCdata
  -- Apply Δ-system lemma to the supports F.
  let A : C → Set α := fun S => (F S : Set α)
  have hA_fin : ∀ S : C, (A S).Finite := fun S => Finset.finite_toSet _
  obtain ⟨C', hC'_card, R, hR⟩ := delta_system_lemma_aleph1 A h3C hA_fin
  -- The root R is finite.
  have h2R : R.Finite := by
    -- Any two distinct elements x, y ∈ C' give A x ∩ A y = R, and A x is finite.
    have : ∃ x y : C', x ≠ y := by
      by_contra hne
      push_neg at hne
      have hsub : Subsingleton C' := ⟨fun x y => hne x y⟩
      have hone : #C' ≤ 1 := Cardinal.mk_le_one_iff_set_subsingleton.mpr (by
        intro x hx y hy
        exact congr_arg Subtype.val (hsub.elim ⟨x, hx⟩ ⟨y, hy⟩))
      have : ℵ₀ < (1 : Cardinal) := lt_of_lt_of_le hC'_card hone
      have : ℵ₀ < ℵ₀ := this.trans_le (by simp)
      exact absurd this (lt_irrefl _)
    obtain ⟨x, y, hxy⟩ := this
    rw [← hR hxy]
    exact (hA_fin x.1).inter_of_left _
  -- Define π : (∀ x, β x) → (∀ x : R, β x) and the family D of restrictions.
  let π : (∀ x, β x) → (∀ x : R, β x) := fun f x => f x.1
  let D : Set (Set (∀ x : R, β x)) := (fun S : C' => π '' S.1.1) '' Set.univ
  -- Each member of D is open.
  have hD_open : ∀ ⦃o⦄, o ∈ D → IsOpen o := by
    rintro _ ⟨S, _, rfl⟩
    exact isOpen_restrict_image_piOpenBasis _ (hC S.1.2)
  -- Key lemma about disjoint images.
  have h2'D : ∀ S₁ S₂ : C', S₁ ≠ S₂ → Disjoint (π '' S₁.1.1) (π '' S₂.1.1) := by
    intro S₁ S₂ hne
    -- S₁ ≠ S₂ in C', so S₁.1 ≠ S₂.1 in C, so the underlying sets differ.
    have h12 : S₁.1.1 ≠ S₂.1.1 := fun heq => by
      apply hne
      apply Subtype.ext
      apply Subtype.ext
      exact heq
    -- The C-pairwise-disjoint hypothesis gives Disjoint S₁.1.1 S₂.1.1.
    have hdis : Disjoint S₁.1.1 S₂.1.1 :=
      h2C S₁.1.2 S₂.1.2 h12
    -- Apply the support-extension lemma.
    apply disjoint_restrict_image_of_delta (hSeq S₁.1) (hSeq S₂.1) hdis R
    -- Need: F S₁.1 ∩ F S₂.1 (as Sets) = R
    have := hR (x := S₁) (y := S₂) hne
    -- A is fun S => (F S : Set α), so A S₁ = F S₁ as Set α.
    simpa [A] using this
  -- Members of D are pairwise disjoint.
  have hD_disj : D.PairwiseDisjoint id := by
    rintro _ ⟨S₁, _, rfl⟩ _ ⟨S₂, _, rfl⟩ hne
    have hS₁S₂ : S₁ ≠ S₂ := fun heq => by rw [heq] at hne; exact hne rfl
    exact h2'D S₁ S₂ hS₁S₂
  -- D is uncountable: π is injective on C'.
  -- Two basis elements with disjoint images are not equal,
  -- so the map S ↦ π '' S.1.1 is injective on C' (assuming non-empty images).
  have hD_card : ℵ₀ < #D := by
    -- The function S ↦ π '' S.1.1 is injective on { S : C' | S.1.1 ≠ ∅ }
    -- (because disjoint non-empty sets can't be equal). Plus, there's at most
    -- one S ∈ C' with S.1.1 = ∅. So #D ≥ #C' - 1 > ℵ₀.
    -- We use that an injective function from an uncountable set has uncountable image.
    let C'ne : Set C' := { S | S.1.1 ≠ ∅ }
    have hC'ne_card : ℵ₀ < #C'ne := by
      -- C' = C'ne ∪ (C' ∩ {empty}). The empty part has at most 1 element.
      -- More precisely, the set of S : C' with S.1.1 = ∅ has at most 1 element,
      -- since all such S have S.1.1 = ∅ (as a value in Set (∀ x, β x)),
      -- and S.1 is determined by S.1.1 (S.1 ∈ C is the set, no extra data).
      have hcompl : (C'ne)ᶜ ⊆ {S : C' | S.1.1 = ∅} := by
        intro S hS
        simp only [Set.mem_compl_iff, ne_eq, not_not] at hS
        change S.1.1 = ∅
        by_contra hne
        exact hS hne
      have hsub : { S : C' | S.1.1 = ∅ }.Subsingleton := by
        intro x hx y hy
        apply Subtype.ext
        apply Subtype.ext
        rw [hx, hy]
      have hsub_card : #({ S : C' | S.1.1 = ∅ } : Set C') ≤ 1 := by
        rw [Cardinal.mk_le_one_iff_set_subsingleton]
        exact hsub
      -- C' = univ = C'ne ∪ (C'ne)ᶜ; the latter has ≤ 1 element.
      have hsplit : (Set.univ : Set C') = C'ne ∪ (C'ne)ᶜ := (Set.union_compl_self _).symm
      have hcard_le : #C' ≤ #C'ne + #((C'ne)ᶜ : Set C') := by
        have hsplit2 : #(Set.univ : Set C') ≤ #C'ne + #((C'ne)ᶜ : Set C') := by
          have := Cardinal.mk_union_le C'ne (C'ne)ᶜ
          rw [Set.union_compl_self] at this
          exact this
        rwa [Cardinal.mk_univ] at hsplit2
      have hcompl_card : #((C'ne)ᶜ : Set C') ≤ 1 :=
        le_trans (Cardinal.mk_le_mk_of_subset hcompl) hsub_card
      -- ℵ₀ < #C' ≤ #C'ne + 1, and one cannot get a finite bump above ℵ₀.
      have h1 : ℵ₀ < #C'ne + #((C'ne)ᶜ : Set C') := lt_of_lt_of_le hC'_card hcard_le
      by_contra hle
      push_neg at hle
      have : #C'ne + #((C'ne)ᶜ : Set C') ≤ ℵ₀ := by
        have h_cmpl : #((C'ne)ᶜ : Set C') ≤ ℵ₀ := le_trans hcompl_card (by exact_mod_cast (one_le_aleph0))
        exact Cardinal.add_le_aleph0.mpr ⟨hle, h_cmpl⟩
      exact absurd h1 (not_lt.mpr this)
    -- Now define the injection from C'ne to D.
    -- Map: S ↦ π '' S.1.1. Need this is injective on C'ne and lands in D.
    let f : C'ne → D := fun S =>
      ⟨π '' S.1.1.1, S.1, trivial, rfl⟩
    have hf_inj : Function.Injective f := by
      intro S₁ S₂ hSeq
      have heq : π '' S₁.1.1.1 = π '' S₂.1.1.1 := by
        have := congr_arg Subtype.val hSeq
        exact this
      -- If S₁ ≠ S₂ as elements of C', then h2'D gives disjoint images, so they
      -- can't be equal AND non-empty.
      by_contra hne
      have hSne : S₁.1 ≠ S₂.1 := fun heq' => hne (Subtype.ext heq')
      have hdisj := h2'D S₁.1 S₂.1 hSne
      rw [heq] at hdisj
      -- π '' S₂.1.1 is disjoint from itself; so it's empty.
      have : π '' S₂.1.1.1 = ∅ := by
        rw [disjoint_self] at hdisj
        exact hdisj
      -- S₂.1.1.1 is non-empty (since S₂ ∈ C'ne), so π '' S₂.1.1.1 is non-empty.
      have hS₂ne : S₂.1.1.1 ≠ ∅ := S₂.2
      rw [Set.image_eq_empty] at this
      exact hS₂ne this
    -- Now ℵ₀ < #C'ne ≤ #D.
    have : #C'ne ≤ #D := Cardinal.mk_le_of_injective hf_inj
    exact lt_of_lt_of_le hC'ne_card this
  -- Apply CCC for (∀ x : R, β x) to get D countable, contradiction.
  have hD_count : D.Countable := h R h2R D hD_open hD_disj
  have : #D ≤ ℵ₀ := Cardinal.le_aleph0_iff_set_countable.mpr hD_count
  exact absurd hD_card (not_lt.mpr this)
end Mod_Flypitch4_SetTheoryExt


