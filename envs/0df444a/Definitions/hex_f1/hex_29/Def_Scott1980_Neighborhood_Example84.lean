-- Prove2me | Definitions.hex_f1.hex_29.Def_Scott1980_Neighborhood_Example84
-- name    : Scott1980_Neighborhood_Example84
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T10:15:15.975548+00:00
-- url     : https://prove2.me/theorems/f1298104-e296-5bb9-94ec-f72878755469
-- title:
--   Example84
-- statement:
--   Definitions and structural lemmas for Example84, from Lars Warren Ericson (catskillsresearch/scott1980; see pinned Apache-2.0 LICENSE, NOTICE, and formalization.yaml)'s pinned Scott 1981: Universality of the neighborhood system U (Theorem 8.8) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example84.lean

import Definitions.hex_3a.hex_02.Def_Scott1980_Neighborhood_Definition83
import Definitions.hex_38.hex_8d.Def_Scott1980_Neighborhood_Product
import Theorems.hex_89.hex_50.Thm_P2M_Scott1980_Neighborhood_ApproximableMap__mem_toElementMap__b047a4182865
import Theorems.hex_53.hex_c9.Thm_P2M_Scott1980_Neighborhood_toElementMap__toMap__bc6edf1281b9
import Theorems.hex_19.hex_76.Thm_Scott1980_Neighborhood_ApproximableMap_comp_rel
import Theorems.hex_bb.hex_97.Thm_Scott1980_Neighborhood_ApproximableMap_ext
import Theorems.hex_74.hex_10.Thm_Scott1980_Neighborhood_ApproximableMap_idMap_rel
import Theorems.hex_b2.hex_d7.Thm_Scott1980_Neighborhood_ApproximableMap_mem_toElementMap
import Theorems.hex_b1.hex_31.Thm_Scott1980_Neighborhood_ApproximableMap_toElementMap_comp
import Theorems.hex_bf.hex_32.Thm_Scott1980_Neighborhood_ApproximableMap_toElementMap_idMap
import Theorems.hex_c4.hex_a4.Thm_Scott1980_Neighborhood_ApproximableMap_toElementMap_mono
import Theorems.hex_7c.hex_d8.Thm_Scott1980_Neighborhood_Isomorphic_symm
import Theorems.hex_18.hex_d4.Thm_Scott1980_Neighborhood_Isomorphic_trans
import Theorems.hex_9e.hex_f0.Thm_Scott1980_Neighborhood_NeighborhoodSystem_ext
import Theorems.hex_27.hex_38.Thm_Scott1980_Neighborhood_NeighborhoodSystem_mem_principal
import Theorems.hex_ce.hex_24.Thm_Scott1980_Neighborhood_Subsystem_antisymm
import Theorems.hex_3f.hex_e2.Thm_Scott1980_Neighborhood_Subsystem_trans
import Theorems.hex_4e.hex_86.Thm_Scott1980_Neighborhood_isRetraction_idMap
import Theorems.hex_0c.hex_0b.Thm_Scott1980_Neighborhood_toElementMap_paired
attribute [local simp] P2M_Scott1980_Neighborhood_ApproximableMap__mem_toElementMap__b047a4182865
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.comp_rel
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.idMap_rel
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.mem_toElementMap
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.toElementMap_idMap
attribute [local simp] Scott1980.Neighborhood.NeighborhoodSystem.mem_principal
attribute [local simp] Scott1980.Neighborhood.isRetraction_idMap


set_option autoImplicit true
namespace Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap ApproximableMap₂
theorem fin2_zero_subset_zero_one : ({0} : Set (Fin 2)) ⊆ ({0, 1} : Set (Fin 2)) := by
  intro x hx; simp only [Set.mem_singleton_iff] at hx; subst hx; simp
theorem fin2_zero_ne_zero_one : ({0} : Set (Fin 2)) ≠ ({0, 1} : Set (Fin 2)) := by
  intro h
  have h1 : (1 : Fin 2) ∈ ({0, 1} : Set (Fin 2)) := by simp
  rw [← h] at h1
  simp at h1
def O : NeighborhoodSystem (Fin 2) where
  mem X := X = ({0} : Set (Fin 2)) ∨ X = ({0, 1} : Set (Fin 2))
  master := ({0, 1} : Set (Fin 2))
  master_nonempty := ⟨0, by simp⟩
  master_mem := Or.inr rfl
  inter_mem := by
    rintro X Y Z (rfl | rfl) (rfl | rfl) _ _
    · exact Or.inl (Set.inter_self _)
    · exact Or.inl (Set.inter_eq_left.mpr fin2_zero_subset_zero_one)
    · exact Or.inl (Set.inter_eq_right.mpr fin2_zero_subset_zero_one)
    · exact Or.inr (Set.inter_self _)
  sub_master := by
    rintro X (rfl | rfl)
    · exact fin2_zero_subset_zero_one
    · exact subset_rfl
theorem O_master_eq : O.master = ({0, 1} : Set (Fin 2)) := rfl
@[simp] theorem O_mem_iff {X : Set (Fin 2)} :
    O.mem X ↔ X = ({0} : Set (Fin 2)) ∨ X = ({0, 1} : Set (Fin 2)) := Iff.rfl
theorem O_mem_zero : O.mem ({0} : Set (Fin 2)) := Or.inl rfl
def Otop : O.Element := O.principal O_mem_zero
@[simp] theorem mem_Otop {Y : Set (Fin 2)} : Otop.mem Y ↔ O.mem Y ∧ ({0} : Set (Fin 2)) ⊆ Y :=
  Iff.rfl
variable {α : Type*} {D : NeighborhoodSystem α}
theorem exists_mem_ne_master_of_ne_bot {y : D.Element} (hy : y ≠ D.bot) :
    ∃ Z, y.mem Z ∧ Z ≠ D.master := by
  by_contra hcon
  push Not at hcon
  apply hy
  apply Element.ext
  intro Z
  rw [mem_bot]
  exact ⟨fun hZ => hcon Z hZ, fun hZ => hZ ▸ y.master_mem⟩
def check : ApproximableMap D O where
  rel X Y := D.mem X ∧ O.mem Y ∧ (Y = ({0, 1} : Set (Fin 2)) ∨ X ≠ D.master)
  rel_dom h := h.1
  rel_cod h := h.2.1
  master_rel := ⟨D.master_mem, O.master_mem, Or.inl rfl⟩
  inter_right := by
    rintro X Y Y' ⟨hX, hY, hY1⟩ ⟨-, hY', hY1'⟩
    refine ⟨hX, ?_, ?_⟩
    · rcases hY with rfl | rfl <;> rcases hY' with rfl | rfl
      · exact Or.inl (Set.inter_self _)
      · exact Or.inl (Set.inter_eq_left.mpr fin2_zero_subset_zero_one)
      · exact Or.inl (Set.inter_eq_right.mpr fin2_zero_subset_zero_one)
      · exact Or.inr (Set.inter_self _)
    · rcases hY1 with h1 | hXne
      · rcases hY1' with h1' | hXne'
        · left; rw [h1, h1']; simp
        · right; exact hXne'
      · right; exact hXne
  mono := by
    rintro X X' Y Y' ⟨hX, hY, hY1⟩ hXX' hYY' hX' hY'
    refine ⟨hX', hY', ?_⟩
    rcases hY1 with hYeq | hXne
    · left
      subst hYeq
      rcases hY' with rfl | rfl
      · exfalso
        have h1 : (1 : Fin 2) ∈ ({0, 1} : Set (Fin 2)) := by simp
        have h2 : (1 : Fin 2) ∈ ({0} : Set (Fin 2)) := hYY' h1
        simp at h2
      · rfl
    · right
      intro hX'eq
      apply hXne
      exact Set.Subset.antisymm (D.sub_master hX) (hX'eq ▸ hXX')
@[simp] theorem check_rel {X : Set α} {Y : Set (Fin 2)} :
    (check : ApproximableMap D O).rel X Y ↔
      D.mem X ∧ O.mem Y ∧ (Y = ({0, 1} : Set (Fin 2)) ∨ X ≠ D.master) :=
  Iff.rfl
theorem mem_toElementMap_check {x : D.Element} {Y : Set (Fin 2)} :
    (check.toElementMap x).mem Y ↔ O.mem Y ∧ (Y = ({0, 1} : Set (Fin 2)) ∨ x ≠ D.bot) := by
  rw [mem_toElementMap]
  constructor
  · rintro ⟨X, hxX, hXD, hYO, hcase⟩
    refine ⟨hYO, ?_⟩
    rcases hcase with h | hXne
    · exact Or.inl h
    · refine Or.inr fun hxbot => hXne ?_
      have hxX' : x.mem X := hxX
      rw [hxbot, mem_bot] at hxX'
      exact hxX'
  · rintro ⟨hYO, hYeq | hxne⟩
    · exact ⟨D.master, x.master_mem, D.master_mem, hYO, Or.inl hYeq⟩
    · obtain ⟨X, hxX, hXne⟩ := exists_mem_ne_master_of_ne_bot hxne
      exact ⟨X, hxX, x.sub hxX, hYO, Or.inr hXne⟩
def fade₂ : ApproximableMap₂ O D D where
  rel X Y Z := O.mem X ∧ D.mem Y ∧ D.mem Z ∧ (Z = D.master ∨ (X = ({0} : Set (Fin 2)) ∧ Y ⊆ Z))
  rel_dom₀ h := h.1
  rel_dom₁ h := h.2.1
  rel_cod h := h.2.2.1
  master_rel := ⟨O.master_mem, D.master_mem, D.master_mem, Or.inl rfl⟩
  inter_right := by
    rintro X Y Z Z' ⟨hX, hY, hZ, hZ1⟩ ⟨-, -, hZ', hZ1'⟩
    refine ⟨hX, hY, ?_, ?_⟩
    · rcases hZ1 with rfl | ⟨-, hYZ⟩
      · rwa [Set.inter_eq_right.mpr (D.sub_master hZ')]
      · rcases hZ1' with rfl | ⟨-, hYZ'⟩
        · rwa [Set.inter_eq_left.mpr (D.sub_master hZ)]
        · exact D.inter_mem hZ hZ' hY (Set.subset_inter hYZ hYZ')
    · rcases hZ1 with rfl | ⟨hXeq, hYZ⟩
      · rcases hZ1' with rfl | ⟨hXeq', hYZ'⟩
        · left; exact Set.inter_self _
        · right
          refine ⟨hXeq', ?_⟩
          rw [Set.inter_eq_right.mpr (D.sub_master hZ')]
          exact hYZ'
      · right
        refine ⟨hXeq, ?_⟩
        rcases hZ1' with rfl | ⟨-, hYZ'⟩
        · rw [Set.inter_eq_left.mpr (D.sub_master hZ)]
          exact hYZ
        · exact Set.subset_inter hYZ hYZ'
  mono := by
    rintro X X' Y Y' Z Z' ⟨hX, hY, hZ, hZ1⟩ hXX' hYY' hZZ' hX' hY' hZ'
    refine ⟨hX', hY', hZ', ?_⟩
    rcases hZ1 with rfl | ⟨hXeq, hYZ⟩
    · left; exact Set.Subset.antisymm (D.sub_master hZ') hZZ'
    · have hX'eq : X' = ({0} : Set (Fin 2)) := by
        rcases hX' with rfl | rfl
        · rfl
        · exfalso
          have h1 : (1 : Fin 2) ∈ ({0, 1} : Set (Fin 2)) := by simp
          have h2 : (1 : Fin 2) ∈ X := hXX' h1
          rw [hXeq] at h2
          simp at h2
      right
      exact ⟨hX'eq, hYY'.trans (hYZ.trans hZZ')⟩
def fade : ApproximableMap (prod O D) D := ofMap₂ fade₂
theorem toElementMap_ofMap₂_pair {β γ δ : Type*} {V₀ : NeighborhoodSystem β}
    {V₁ : NeighborhoodSystem γ} {V₂ : NeighborhoodSystem δ} (f₂ : ApproximableMap₂ V₀ V₁ V₂)
    (p : V₀.Element) (q : V₁.Element) :
    (ofMap₂ f₂).toElementMap (pair p q) = f₂.toElementMap₂ p q := by
  have h := toElementMap₂_toMap₂ (ofMap₂ f₂) p q
  rw [toMap₂_ofMap₂] at h
  exact h.symm
theorem mem_toElementMap₂_fade (t : O.Element) (y : D.Element) {Z : Set α} :
    (fade₂.toElementMap₂ t y).mem Z ↔
      D.mem Z ∧ (Z = D.master ∨ (t.mem ({0} : Set (Fin 2)) ∧ y.mem Z)) := by
  rw [mem_toElementMap₂]
  constructor
  · rintro ⟨X, Y, htX, hyY, hXO, hYD, hZD, hcase⟩
    refine ⟨hZD, ?_⟩
    rcases hcase with h | ⟨hXeq, hYZ⟩
    · exact Or.inl h
    · exact Or.inr ⟨hXeq ▸ htX, y.up_mem hyY hZD hYZ⟩
  · rintro ⟨hZD, hZeq | ⟨ht0, hyZ⟩⟩
    · exact ⟨O.master, D.master, t.master_mem, y.master_mem, O.master_mem, D.master_mem, hZD,
        Or.inl hZeq⟩
    · exact ⟨({0} : Set (Fin 2)), Z, ht0, hyZ, O_mem_zero, hZD, hZD, Or.inr ⟨rfl, subset_rfl⟩⟩
variable (u : D.Element) (hu : u ≠ D.bot)
def a : ApproximableMap D D := fade.comp (paired check (constMap D u))
theorem mem_toElementMap_a {x : D.Element} {Z : Set α} :
    ((a u).toElementMap x).mem Z ↔ D.mem Z ∧ (Z = D.master ∨ (x ≠ D.bot ∧ u.mem Z)) := by
  show ((fade.comp (paired check (constMap D u))).toElementMap x).mem Z ↔ _
  rw [toElementMap_comp, toElementMap_paired, toElementMap_constMap]
  show (fade.toElementMap (pair (check.toElementMap x) u)).mem Z ↔ _
  rw [show fade = ofMap₂ fade₂ from rfl, toElementMap_ofMap₂_pair, mem_toElementMap₂_fade,
    mem_toElementMap_check]
  constructor
  · rintro ⟨hZD, hZeq | ⟨⟨-, hcase⟩, huZ⟩⟩
    · exact ⟨hZD, Or.inl hZeq⟩
    · rcases hcase with hYeq | hxne
      · exact absurd hYeq fin2_zero_ne_zero_one
      · exact ⟨hZD, Or.inr ⟨hxne, huZ⟩⟩
  · rintro ⟨hZD, hZeq | ⟨hxne, huZ⟩⟩
    · exact ⟨hZD, Or.inl hZeq⟩
    · exact ⟨hZD, Or.inr ⟨⟨O_mem_zero, Or.inr hxne⟩, huZ⟩⟩
def fixOfO (t : O.Element) : D.Element where
  mem Z := D.mem Z ∧ (Z = D.master ∨ (t.mem ({0} : Set (Fin 2)) ∧ u.mem Z))
  sub h := h.1
  master_mem := ⟨D.master_mem, Or.inl rfl⟩
  inter_mem := by
    rintro Z Z' ⟨hZ, hZ1⟩ ⟨hZ', hZ1'⟩
    refine ⟨?_, ?_⟩
    · rcases hZ1 with rfl | ⟨-, huZ⟩
      · rwa [Set.inter_eq_right.mpr (D.sub_master hZ')]
      · rcases hZ1' with rfl | ⟨-, huZ'⟩
        · rwa [Set.inter_eq_left.mpr (D.sub_master hZ)]
        · exact u.sub (u.inter_mem huZ huZ')
    · rcases hZ1 with rfl | ⟨ht, huZ⟩
      · rcases hZ1' with rfl | ⟨ht', huZ'⟩
        · left; exact Set.inter_self _
        · right
          refine ⟨ht', ?_⟩
          rw [Set.inter_eq_right.mpr (D.sub_master hZ')]
          exact huZ'
      · right
        refine ⟨ht, ?_⟩
        rcases hZ1' with rfl | ⟨-, huZ'⟩
        · rw [Set.inter_eq_left.mpr (D.sub_master hZ)]
          exact huZ
        · exact u.inter_mem huZ huZ'
  up_mem := by
    rintro Z Z' ⟨hZ, hZ1⟩ hZ'D hZZ'
    refine ⟨hZ'D, ?_⟩
    rcases hZ1 with rfl | ⟨ht, huZ⟩
    · left; exact Set.Subset.antisymm (D.sub_master hZ'D) hZZ'
    · right; exact ⟨ht, u.up_mem huZ hZ'D hZZ'⟩
@[simp] theorem mem_fixOfO {t : O.Element} {Z : Set α} :
    (fixOfO u t).mem Z ↔ D.mem Z ∧ (Z = D.master ∨ (t.mem ({0} : Set (Fin 2)) ∧ u.mem Z)) :=
  Iff.rfl
theorem fixOfO_ne_bot_iff (hu : u ≠ D.bot) {t : O.Element} :
    fixOfO u t ≠ D.bot ↔ t.mem ({0} : Set (Fin 2)) := by
  constructor
  · intro hne
    by_contra ht0
    apply hne
    apply Element.ext
    intro Z
    rw [mem_fixOfO, mem_bot]
    constructor
    · rintro ⟨-, rfl | ⟨ht0', -⟩⟩
      · rfl
      · exact absurd ht0' ht0
    · rintro rfl
      exact ⟨D.master_mem, Or.inl rfl⟩
  · intro ht0 hbot
    obtain ⟨Z, huZ, hZne⟩ := exists_mem_ne_master_of_ne_bot hu
    have : (fixOfO u t).mem Z := ⟨u.sub huZ, Or.inr ⟨ht0, huZ⟩⟩
    rw [hbot, mem_bot] at this
    exact hZne this
theorem toElementMap_a_fixOfO (hu : u ≠ D.bot) (t : O.Element) :
    (a u).toElementMap (fixOfO u t) = fixOfO u t := by
  apply Element.ext
  intro Z
  rw [mem_toElementMap_a, mem_fixOfO, fixOfO_ne_bot_iff u hu]
theorem check_toElementMap_fixOfO (hu : u ≠ D.bot) (t : O.Element) :
    check.toElementMap (fixOfO u t) = t := by
  apply Element.ext
  intro Y
  rw [mem_toElementMap_check, fixOfO_ne_bot_iff u hu]
  constructor
  · rintro ⟨hYO, hYeq | ht0⟩
    · rw [hYeq, ← O_master_eq]; exact t.master_mem
    · rcases hYO with rfl | rfl
      · exact ht0
      · rw [← O_master_eq]; exact t.master_mem
  · intro htY
    have hYO : O.mem Y := t.sub htY
    refine ⟨hYO, ?_⟩
    rcases O_mem_iff.mp hYO with rfl | rfl
    · exact Or.inr htY
    · exact Or.inl rfl
theorem fixOfO_check_toElementMap (x : D.Element) :
    fixOfO u (check.toElementMap x) = (a u).toElementMap x := by
  apply Element.ext
  intro Z
  rw [mem_fixOfO, mem_toElementMap_a]
  have hcheck : (check.toElementMap x).mem ({0} : Set (Fin 2)) ↔ x ≠ D.bot := by
    rw [mem_toElementMap_check]
    constructor
    · rintro ⟨-, h | h⟩
      · exact absurd h fin2_zero_ne_zero_one
      · exact h
    · intro h; exact ⟨O_mem_zero, Or.inr h⟩
  rw [hcheck]
theorem O_le_iff {t t' : O.Element} :
    t ≤ t' ↔ (t.mem ({0} : Set (Fin 2)) → t'.mem ({0} : Set (Fin 2))) := by
  constructor
  · intro h; exact h _
  · intro h Y hY
    rcases O_mem_iff.mp (t.sub hY) with rfl | rfl
    · exact h hY
    · exact t'.master_mem
theorem fixOfO_mono {t t' : O.Element} (h : t ≤ t') : fixOfO u t ≤ fixOfO u t' := by
  intro Z hZ
  rw [mem_fixOfO] at hZ ⊢
  obtain ⟨hZD, hZeq | ⟨ht0, huZ⟩⟩ := hZ
  · exact ⟨hZD, Or.inl hZeq⟩
  · exact ⟨hZD, Or.inr ⟨O_le_iff.mp h ht0, huZ⟩⟩
def fixIso (hu : u ≠ D.bot) : O.Element ≃o {y : D.Element // (a u).toElementMap y = y} where
  toFun t := ⟨fixOfO u t, toElementMap_a_fixOfO u hu t⟩
  invFun y := check.toElementMap y.1
  left_inv t := check_toElementMap_fixOfO u hu t
  right_inv y := by
    apply Subtype.ext
    show fixOfO u (check.toElementMap y.1) = y.1
    rw [fixOfO_check_toElementMap, y.2]
  map_rel_iff' := by
    intro t t'
    show fixOfO u t ≤ fixOfO u t' ↔ t ≤ t'
    constructor
    · intro h
      have := toElementMap_mono check h
      rwa [check_toElementMap_fixOfO u hu, check_toElementMap_fixOfO u hu] at this
    · exact fixOfO_mono u


