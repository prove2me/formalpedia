-- Prove2me | Definitions.hex_78.hex_56.Def_ZF209Chunk01_g2
-- name    : ZF209Chunk01_g2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T02:22:34.345375+00:00
-- url     : https://prove2.me/theorems/7856f073-1648-58a9-934b-eb9a8d33aa6e
-- title:
--   ZF209Chunk01_g2
-- statement:
--   ZF209Chunk01_g2 is the second chunk of the ZF209 development, following the published chunk 00_g2. Transformed like 00_g2 by deleting syntax/macro registrations and expanding affected notations inline while keeping notation/infix declarations, it continues the foundational logic and first-order syntax preliminaries for the ZF209 chain.
-- source:
--   Local v4.33.1 port; see handoffs/zf209/ZF209Chunk01_g2r/chunk_01_g2.lean (gate run182).

module

public import Definitions.hex_ac.hex_3a.Def_ZF209Chunk00_g2
public import Mathlib.Logic.Encodable.Basic
public import Mathlib.Data.Nat.Cast.Order.Basic
public import Mathlib.Data.Fintype.Basic

set_option autoImplicit false
set_option linter.unreachableTactic false
@[expose] public section

section
/-! unit: Foundation.Logic.Entailment (from Vendor/Foundation/Logic/Entailment.lean) -/


/-!
# Basic definitions and properties of proof system related notions

This file defines a characterization of the system/proof/provability/calculus of formulae.
Also defines soundness and completeness.

## Main Definitions
* `FFL.Entailment S F`: a general framework of deductive system `S` for formulae `F`.
* `FFL.Entailment.Inconsistent 𝓢`: a proposition that states that all formulae in `F` is provable
  from `𝓢`.
* `FFL.Entailment.Consistent 𝓢`: a proposition that states that `𝓢` is not inconsistent.
* `FFL.Entailment.Sound 𝓢 𝓜`: provability from `𝓢` implies satisfiability on `𝓜`.
* `FFL.Entailment.Complete 𝓢 𝓜`: satisfiability on `𝓜` implies provability from `𝓢`.

## Notation
* `𝓢 ⊢ φ`: a proposition that states `φ` is provable from `𝓢`.
* `𝓢 ⊬ φ`: a proposition that states `φ` is not provable from `𝓢`.
* `𝓢 ⊢* T`: a proposition that states each formulae in `T` is provable from `𝓢`.

-/


section

namespace FFL

/-- Entailment relation on proof system `S` and formula `F` -/
class Entailment (S : Type*) (F : outParam Type*) where
  Entails : S → F → Prop

infix:45 " ⊢ " => Entailment.Entails

namespace Entailment

variable {F : Type*} {S T U : Type*} [Entailment S F] [Entailment T F] [Entailment U F]

section

variable (𝓢 : S)

/-- Abbreviation for unprovability. -/
abbrev Unprovable (φ : F) : Prop := ¬𝓢 ⊢ φ

infix:45 " ⊬ " => Unprovable

/-- Proposition for existance of proofs of set of formulae. -/
def ProvableSet (s : Set F) : Prop := ∀ {φ}, φ ∈ s → 𝓢 ⊢ φ

infix:45 " ⊢* " => ProvableSet

/-- Set of all provable formulae. -/
def theory : Set F := {φ | 𝓢 ⊢ φ}

end

@[grind ⇒] lemma cast {𝓢 : S} {φ ψ : F} (b : 𝓢 ⊢ φ) (e : φ = ψ := by simp) : 𝓢 ⊢ ψ := e ▸ b

/-- Provability strength relation of proof systems -/
class WeakerThan (𝓢 : S) (𝓣 : T) : Prop where
  subset : theory 𝓢 ⊆ theory 𝓣

infix:40 " ⪯ " => WeakerThan

/-- Strict provability strength relation of proof systems -/
class StrictlyWeakerThan (𝓢 : S) (𝓣 : T) : Prop where
   weakerThan : 𝓢 ⪯ 𝓣
   notWT : ¬𝓣 ⪯ 𝓢

infix:40 " ⪱ " => StrictlyWeakerThan

/-- Provability equivalence relation of proof systems -/
class Equiv (𝓢 : S) (𝓣 : T) : Prop where
  eq : theory 𝓢 = theory 𝓣

infix:40 " ≊ " => Equiv

/-! ### Provability strength -/

section WeakerThan

variable {𝓢 : S} {𝓣 : T} {𝓤 : U}

@[instance, simp, refl] protected lemma WeakerThan.refl (𝓢 : S) : 𝓢 ⪯ 𝓢 := ⟨Set.Subset.refl _⟩

lemma WeakerThan.wk (h : 𝓢 ⪯ 𝓣) {φ} : 𝓢 ⊢ φ → 𝓣 ⊢ φ := @h.subset φ

lemma WeakerThan.pbl [h : 𝓢 ⪯ 𝓣] {φ} : 𝓢 ⊢ φ → 𝓣 ⊢ φ := @h.subset φ

@[trans] lemma WeakerThan.trans : 𝓢 ⪯ 𝓣 → 𝓣 ⪯ 𝓤 → 𝓢 ⪯ 𝓤 :=
  fun w₁ w₂ ↦ ⟨Set.Subset.trans w₁.subset w₂.subset⟩

instance : Trans (α := S) (β := T) (γ := U) (· ⪯ ·) (· ⪯ ·) (· ⪯ ·) where
  trans := WeakerThan.trans

lemma weakerThan_iff : 𝓢 ⪯ 𝓣 ↔ (∀ {φ}, 𝓢 ⊢ φ → 𝓣 ⊢ φ) :=
  ⟨fun h _ hf ↦ h.subset hf, fun h ↦ ⟨fun _ hf ↦ h hf⟩⟩

lemma not_weakerThan_iff : ¬𝓢 ⪯ 𝓣 ↔ (∃ φ, 𝓢 ⊢ φ ∧ 𝓣 ⊬ φ) := by simp [weakerThan_iff, Unprovable];

lemma strictlyWeakerThan_iff : 𝓢 ⪱ 𝓣 ↔ (∀ {φ}, 𝓢 ⊢ φ → 𝓣 ⊢ φ) ∧ (∃ φ, 𝓢 ⊬ φ ∧ 𝓣 ⊢ φ) := by
  constructor
  · rintro ⟨wt, nwt⟩
    exact ⟨weakerThan_iff.mp wt, by
      rcases not_weakerThan_iff.mp nwt with ⟨φ, ht, hs⟩; exact ⟨φ, hs, ht⟩⟩
  · rintro ⟨h, φ, hs, ht⟩
    exact ⟨weakerThan_iff.mpr h, not_weakerThan_iff.mpr ⟨φ, ht, hs⟩⟩

lemma swt_of_swt_of_wt : 𝓢 ⪱ 𝓣 → 𝓣 ⪯ 𝓤 → 𝓢 ⪱ 𝓤 := by
  rintro ⟨h₁, nh₁⟩ h₂
  constructor
  · exact WeakerThan.trans h₁ h₂
  · intro h
    exact nh₁ (WeakerThan.trans h₂ h)

lemma swt_of_wt_of_swt : 𝓢 ⪯ 𝓣 → 𝓣 ⪱ 𝓤 → 𝓢 ⪱ 𝓤 := by
  rintro h₁ ⟨h₂, nh₂⟩
  constructor
  · exact WeakerThan.trans h₁ h₂
  · intro h
    exact nh₂ (WeakerThan.trans h h₁)

instance [𝓢 ⪱ 𝓣] : 𝓢 ⪯ 𝓣 := StrictlyWeakerThan.weakerThan

lemma StrictlyWeakerThan.trans : 𝓢 ⪱ 𝓣 → 𝓣 ⪱ 𝓤 → 𝓢 ⪱ 𝓤 :=
  fun h₁ h₂ ↦ swt_of_swt_of_wt h₁ h₂.weakerThan

instance : Trans (α := S) (β := T) (γ := U) (· ⪱ ·) (· ⪯ ·) (· ⪱ ·) where
  trans := swt_of_swt_of_wt

instance : Trans (α := S) (β := T) (γ := U) (· ⪯ ·) (· ⪱ ·) (· ⪱ ·) where
  trans := swt_of_wt_of_swt

instance : Trans (α := S) (β := T) (γ := U) (· ⪱ ·) (· ⪱ ·) (· ⪱ ·) where
  trans := StrictlyWeakerThan.trans

lemma weakening (h : 𝓢 ⪯ 𝓣) {φ} : 𝓢 ⊢ φ → 𝓣 ⊢ φ := weakerThan_iff.mp h

lemma StrictlyWeakerThan.of_unprovable_provable {𝓢 : S} {𝓣 : T} [𝓢 ⪯ 𝓣] {φ : F}
    (hS : 𝓢 ⊬ φ) (hT : 𝓣 ⊢ φ) : 𝓢 ⪱ 𝓣 := ⟨inferInstance, fun h ↦ hS (h.wk hT)⟩

lemma Equiv.iff : 𝓢 ≊ 𝓣 ↔ (∀ φ, 𝓢 ⊢ φ ↔ 𝓣 ⊢ φ) :=
  ⟨fun e ↦ by simpa [Set.ext_iff, theory] using e.eq,
    fun e ↦ ⟨by simpa [Set.ext_iff, theory] using e⟩⟩

@[instance, simp, refl] protected lemma Equiv.refl (𝓢 : S) : 𝓢 ≊ 𝓢 := ⟨rfl⟩

@[symm, grind .] lemma Equiv.symm : 𝓢 ≊ 𝓣 → 𝓣 ≊ 𝓢 := fun e ↦ ⟨Eq.symm e.eq⟩

@[trans] lemma Equiv.trans : 𝓢 ≊ 𝓣 → 𝓣 ≊ 𝓤 → 𝓢 ≊ 𝓤 := fun e₁ e₂ ↦ ⟨Eq.trans e₁.eq e₂.eq⟩

@[grind =]
lemma Equiv.antisymm_iff : 𝓢 ≊ 𝓣 ↔ 𝓢 ⪯ 𝓣 ∧ 𝓣 ⪯ 𝓢 := by
  constructor
  · intro e
    exact ⟨⟨Set.Subset.antisymm_iff.mp e.eq |>.1⟩, ⟨Set.Subset.antisymm_iff.mp e.eq |>.2⟩⟩
  · rintro ⟨w₁, w₂⟩
    exact ⟨Set.Subset.antisymm w₁.subset w₂.subset⟩

alias ⟨_, Equiv.antisymm⟩ := Equiv.antisymm_iff

@[grind ->] lemma Equiv.le : 𝓢 ≊ 𝓣 → 𝓢 ⪯ 𝓣 := fun e ↦ ⟨by rw [e.eq]⟩

instance : Trans (α := S) (β := T) (γ := U) (· ≊ ·) (· ≊ ·) (· ≊ ·) where
  trans := Equiv.trans

instance : Trans (α := S) (β := T) (γ := U) (· ≊ ·) (· ⪯ ·) (· ⪯ ·) where
  trans h₁ h₂ := WeakerThan.trans h₁.le h₂

instance : Trans (α := S) (β := T) (γ := U) (· ≊ ·) (· ≊ ·) (· ⪯ ·) where
  trans h₁ h₂ := WeakerThan.trans h₁.le h₂.le

instance : Trans (α := S) (β := T) (γ := U) (· ⪯ ·) (· ≊ ·) (· ⪯ ·) where
  trans h₁ h₂ := WeakerThan.trans h₁ h₂.le

instance : Trans (α := S) (β := T) (γ := U) (· ≊ ·) (· ⪱ ·) (· ⪱ ·) where
  trans h₁ h₂ := swt_of_wt_of_swt h₁.le h₂

instance : Trans (α := S) (β := T) (γ := U) (· ⪱ ·) (· ≊ ·) (· ⪱ ·) where
  trans h₁ h₂ := swt_of_swt_of_wt h₁ h₂.le

@[grind =]
lemma iff_strictlyWeakerThan_weakerThan_not_equiv : 𝓢 ⪱ 𝓣 ↔ 𝓢 ⪯ 𝓣 ∧ ¬(𝓢 ≊ 𝓣) := by
  constructor
  · rintro ⟨_, _⟩; grind;
  · rintro ⟨_, _⟩; constructor <;> grind;

class Incomparable (𝓢 : S) (𝓣 : T) where
  notWT₁ : ¬𝓢 ⪯ 𝓣
  notWT₂ : ¬𝓣 ⪯ 𝓢

lemma Incomparable.of_unprovable
  (h₁ : ∃ φ, 𝓢 ⊢ φ ∧ 𝓣 ⊬ φ)
  (h₂ : ∃ ψ, 𝓣 ⊢ ψ ∧ 𝓢 ⊬ ψ)
  : Incomparable (𝓢 : S) (𝓣 : T) := by
  constructor <;>
  · apply Entailment.not_weakerThan_iff.mpr;
    assumption;

end WeakerThan

/-! ### Consistency and inconsistency -/

@[simp] lemma provableSet_theory (𝓢 : S) : 𝓢 ⊢* theory 𝓢 := fun hf ↦ hf

def Inconsistent (𝓢 : S) : Prop := ∀ φ, 𝓢 ⊢ φ

class Consistent (𝓢 : S) : Prop where
  not_inconsistent : ¬Inconsistent 𝓢

lemma inconsistent_def {𝓢 : S} :
    Inconsistent 𝓢 ↔ ∀ φ, 𝓢 ⊢ φ := by simp [Inconsistent]

lemma inconsistent_iff_theory_eq {𝓢 : S} :
    Inconsistent 𝓢 ↔ theory 𝓢 = Set.univ := by
  simp [Inconsistent, Set.ext_iff, theory]

@[simp] lemma not_inconsistent_iff_consistent {𝓢 : S} :
    ¬Inconsistent 𝓢 ↔ Consistent 𝓢 :=
  ⟨fun h ↦ ⟨h⟩, by rintro ⟨h⟩; exact h⟩

alias ⟨_, Consistent.not_inc⟩ := not_inconsistent_iff_consistent

@[simp] lemma not_consistent_iff_inconsistent {𝓢 : S} :
    ¬Consistent 𝓢 ↔ Inconsistent 𝓢 := by simp [←not_inconsistent_iff_consistent]

alias ⟨_, Inconsistent.not_con⟩ := not_consistent_iff_inconsistent

lemma consistent_iff_exists_unprovable {𝓢 : S} :
    Consistent 𝓢 ↔ ∃ φ, 𝓢 ⊬ φ := by
  simp [←not_inconsistent_iff_consistent, inconsistent_def]

alias ⟨Consistent.exists_unprovable, _⟩ := consistent_iff_exists_unprovable

lemma Consistent.of_unprovable {𝓢 : S} {φ} (h : 𝓢 ⊬ φ) : Consistent 𝓢 :=
  ⟨fun hp ↦ h (hp φ)⟩

lemma inconsistent_iff_theory_eq_univ {𝓢 : S} :
    Inconsistent 𝓢 ↔ theory 𝓢 = Set.univ := by simp [inconsistent_def, theory, Set.ext_iff]

alias ⟨Inconsistent.theory_eq, _⟩ := inconsistent_iff_theory_eq_univ

lemma Inconsistent.of_ge {𝓢 : S} {𝓣 : T} (h𝓢 : Inconsistent 𝓢) (h : 𝓢 ⪯ 𝓣) : Inconsistent 𝓣 :=
  fun φ ↦ h.subset (h𝓢 φ)

lemma Consistent.of_le {𝓢 : S} {𝓣 : T} (h𝓢 : Consistent 𝓢) (h : 𝓣 ⪯ 𝓢) : Consistent 𝓣 :=
  ⟨fun H ↦ not_consistent_iff_inconsistent.mpr (H.of_ge h) h𝓢⟩

variable (S)

class DeductiveExplosion [LogicalNeutral F] where
  dexp {𝓢 : S} : 𝓢 ⊢ ⊥ → (φ : F) → 𝓢 ⊢ φ

variable {S}

section

variable [LogicalNeutral F] [DeductiveExplosion S]

lemma inconsistent_iff_provable_bot {𝓢 : S} :
    Inconsistent 𝓢 ↔ 𝓢 ⊢ ⊥ := ⟨fun h ↦ h ⊥, fun h φ ↦ DeductiveExplosion.dexp h φ⟩

alias ⟨_, inconsistent_of_provable⟩ := inconsistent_iff_provable_bot

lemma consistent_iff_unprovable_bot {𝓢 : S} :
    Consistent 𝓢 ↔ 𝓢 ⊬ ⊥ := by
  simp [inconsistent_iff_provable_bot, ←not_inconsistent_iff_consistent]

@[simp, grind .] lemma Consistent.not_bot {𝓢 : S} [Consistent 𝓢] : 𝓢 ⊬ ⊥ :=
  consistent_iff_unprovable_bot.mp inferInstance

end

/-! ### Completeness and incompleteness -/

section

variable [Tilde F] (𝓢 : S)

/-- `𝓢` is complete if, for every formula, either it or its negation is provable by `𝓢`. -/
class Complete : Prop where
  con : ∀ φ, 𝓢 ⊢ φ ∨ 𝓢 ⊢ ∼φ

/-- A formula `φ` is independent from `𝓢` if, neither it nor its negation is provable by `𝓢`. -/
def Independent (φ : F) : Prop := 𝓢 ⊬ φ ∧ 𝓢 ⊬ ∼φ

/-- A proof system is incomplete if and only if there exists a formula that is both unprovable
and irrefutable. -/
class Incomplete : Prop where
  indep : ∃ φ, Independent 𝓢 φ

variable {𝓢 : S} {𝓣 : T}

lemma complete_def : Complete 𝓢 ↔ ∀ φ, 𝓢 ⊢ φ ∨ 𝓢 ⊢ ∼φ :=
  ⟨fun h ↦ h.con, Complete.mk⟩

lemma incomplete_def : Incomplete 𝓢 ↔ ∃ φ, Independent 𝓢 φ :=
  ⟨fun h ↦ h.indep, Incomplete.mk⟩

omit [Tilde F] in
lemma Equiv.unprovable (e : 𝓢 ≊ 𝓣) {φ : F} : 𝓢 ⊬ φ ↔ 𝓣 ⊬ φ :=
  not_congr <| Equiv.iff.mp e φ

lemma Equiv.incomplete (e : 𝓢 ≊ 𝓣) : Incomplete 𝓢 → Incomplete 𝓣 := by
  rintro ⟨φ, hφ⟩
  exact ⟨φ, e.unprovable.mp hφ.1, e.unprovable.mp hφ.2⟩

lemma Equiv.incomplete_iff (e : 𝓢 ≊ 𝓣) : Incomplete 𝓢 ↔ Incomplete 𝓣 :=
  ⟨e.incomplete, e.symm.incomplete⟩

@[simp] lemma not_complete_iff_incomplete : ¬Complete 𝓢 ↔ Incomplete 𝓢 := by
  simp [complete_def, incomplete_def, Independent, not_or]

@[simp] lemma not_incomplete_iff_complete : ¬Incomplete 𝓢 ↔ Complete 𝓢 :=
  Iff.symm <| iff_not_comm.mp not_complete_iff_incomplete.symm

instance consistent_of_incomplete [h : Incomplete 𝓢] : Consistent 𝓢 :=
  consistent_iff_exists_unprovable.mpr <| by rcases h.indep with ⟨φ, hφ⟩; exact ⟨φ, hφ.1⟩

end

/-! ### Axiomatized provability -/

variable (S T)

class Axiomatized [AdjunctiveSet F S] where
  prfAxm {𝓢 : S} : 𝓢 ⊢* AdjunctiveSet.set 𝓢
  weakening {𝓢 𝓣 : S} (h : 𝓢 ⊆ 𝓣 := by simp) {φ : F} : 𝓢 ⊢ φ → 𝓣 ⊢ φ

alias wk := Axiomatized.weakening

class StrongCut [AdjunctiveSet F T] where
  cut {𝓢 : S} {𝓣 : T} {φ} : 𝓢 ⊢* AdjunctiveSet.set 𝓣 → 𝓣 ⊢ φ → 𝓢 ⊢ φ

variable {S T}

section Axiomatized

namespace Axiomatized

variable [AdjunctiveSet F S] [Axiomatized S] {𝓢 𝓣 : S} {φ ψ : F}

lemma by_axm {𝓢 : S} (h : φ ∈ 𝓢) : 𝓢 ⊢ φ := prfAxm (by simp [h])

@[simp] lemma provable_refl (𝓢 : S) : 𝓢 ⊢* AdjunctiveSet.set 𝓢 := prfAxm

lemma axm_subset (𝓢 : S) : AdjunctiveSet.set 𝓢 ⊆ theory 𝓢 := fun _ hp ↦ provable_refl 𝓢 hp

@[simp] protected lemma adjoin (φ : F) (𝓢 : S) : adjoin φ 𝓢 ⊢ φ := prfAxm (by simp)

lemma le_of_subset (h : 𝓢 ⊆ 𝓣) : 𝓢 ⪯ 𝓣 := ⟨fun _ ↦ weakening h⟩

abbrev weakerThanOfSubset (h : 𝓢 ⊆ 𝓣) : 𝓢 ⪯ 𝓣 := ⟨fun _ ↦ weakening h⟩

theorem to_adjoin {𝓢 : S} : 𝓢 ⊢ ψ → adjoin φ 𝓢 ⊢ ψ := weakening

end Axiomatized

alias by_axm := Axiomatized.by_axm

section axiomatized

variable [AdjunctiveSet F S] [AdjunctiveSet F T] [Axiomatized S]

def FiniteAxiomatizable (𝓢 : S) : Prop := ∃ 𝓕 : S, AdjunctiveSet.Finite 𝓕 ∧ 𝓕 ≊ 𝓢

lemma Consistent.of_subset {𝓢 𝓣 : S} (h𝓢 : Consistent 𝓢) (h : 𝓣 ⊆ 𝓢) : Consistent 𝓣 :=
  h𝓢.of_le (Axiomatized.le_of_subset h)

lemma Inconsistent.of_supset {𝓢 𝓣 : S} (h𝓢 : Inconsistent 𝓢) (h : 𝓢 ⊆ 𝓣) : Inconsistent 𝓣 :=
  h𝓢.of_ge (Axiomatized.le_of_subset h)

end axiomatized

abbrev WeakerThan.ofAxm! [AdjunctiveSet F S] [StrongCut S S] {𝓢₁ 𝓢₂ : S}
    (B : 𝓢₂ ⊢* AdjunctiveSet.set 𝓢₁) : 𝓢₁ ⪯ 𝓢₂ := ⟨fun _ b ↦ StrongCut.cut B b⟩

abbrev WeakerThan.ofSubset [AdjunctiveSet F S] [Axiomatized S] {𝓢 𝓣 : S} (h : 𝓢 ⊆ 𝓣) : 𝓢 ⪯ 𝓣 :=
  ⟨fun _ ↦ Axiomatized.weakening h⟩

/-! ### Compactness -/

variable (S)

class Compact [AdjunctiveSet F S] where
  finite_provable {𝓢 : S} {φ : F} : 𝓢 ⊢ φ → ∃ 𝓕 : S, 𝓕 ⊆ 𝓢 ∧ AdjunctiveSet.Finite 𝓕 ∧ 𝓕 ⊢ φ

variable {S}

end Axiomatized

end Entailment

namespace Entailment

variable {S : Type*} {F : Type*} [LogicalConnective F] [LogicalNeutral F] [Entailment S F]

section

variable [DeductiveExplosion S] [AdjunctiveSet F S] [Axiomatized S] [Compact S]

omit [LogicalConnective F] in
lemma inconsistent_compact {𝓢 : S} :
    Inconsistent 𝓢 ↔ ∃ 𝓕 : S, 𝓕 ⊆ 𝓢 ∧ AdjunctiveSet.Finite 𝓕 ∧ Inconsistent 𝓕 :=
  ⟨fun H ↦ by
    rcases Compact.finite_provable (H ⊥) with ⟨𝓕, h𝓕, fin, h⟩
    exact ⟨𝓕, h𝓕, fin, inconsistent_of_provable h⟩, by
    rintro ⟨𝓕, h𝓕, _, H⟩; exact H.of_supset h𝓕⟩

omit [LogicalConnective F] in
lemma consistent_compact {𝓢 : S} :
    Consistent 𝓢 ↔ ∀ 𝓕 : S, 𝓕 ⊆ 𝓢 → AdjunctiveSet.Finite 𝓕 → Consistent 𝓕 := by
  simp [←not_inconsistent_iff_consistent, inconsistent_compact (𝓢 := 𝓢)]

end

/-! ### Deduction theorem -/

variable (S)

class Deduction [Adjoin F S] where
  ofInsert {φ ψ : F} {𝓢 : S} : adjoin φ 𝓢 ⊢ ψ → 𝓢 ⊢ φ 🡒 ψ
  inv {φ ψ : F} {𝓢 : S} : 𝓢 ⊢ φ 🡒 ψ → adjoin φ 𝓢 ⊢ ψ

variable {S}

section deduction

variable [Adjoin F S] [Deduction S] {𝓢 : S} {φ ψ : F}

alias deduction := Deduction.ofInsert

omit [LogicalNeutral F] in
lemma deduction_iff : adjoin φ 𝓢 ⊢ ψ ↔ 𝓢 ⊢ φ 🡒 ψ := ⟨deduction, Deduction.inv⟩

end deduction

end Entailment

/-! ### Soundness and Completeness -/

section

variable {S : Type*} {F : Type*} [Entailment S F] {M : Type*} [Semantics M F]

class Sound (𝓢 : S) (𝓜 : M) : Prop where
  sound : ∀ {φ : F}, 𝓢 ⊢ φ → 𝓜 ⊧ φ

class Complete (𝓢 : S) (𝓜 : M) : Prop where
  complete : ∀ {φ : F}, 𝓜 ⊧ φ → 𝓢 ⊢ φ

namespace Sound

section

variable {𝓢 𝓣 : S} {𝓜 𝓝 : M} [Sound 𝓢 𝓜] [Sound 𝓣 𝓝]

lemma not_provable_of_countermodel {φ : F} (hp : 𝓜 ⊭ φ) : 𝓢 ⊬ φ :=
  fun b ↦ hp (Sound.sound b)

lemma consistent_of_meaningful : Semantics.Meaningful 𝓜 → Entailment.Consistent 𝓢 :=
  fun H ↦ ⟨fun h ↦ by rcases H with ⟨φ, hf⟩; exact hf (Sound.sound (h φ))⟩

lemma consistent_of_model [LogicalNeutral F] [Semantics.Bot M] (𝓜 : M) [Sound 𝓢 𝓜] :
    Entailment.Consistent 𝓢 := consistent_of_meaningful (𝓜 := 𝓜) inferInstance

lemma modelsSet_of_prfSet {T : Set F} (b : 𝓢 ⊢* T) : 𝓜 ⊧* T :=
  ⟨fun _ hf ↦ sound (b hf)⟩

end

section

variable {𝓢 : S} {T : Set F} [Sound 𝓢 (Semantics.models M T)]

lemma consequence_of_provable {φ : F} : 𝓢 ⊢ φ → T ⊨[M] φ := sound

lemma consistent_of_satisfiable [∀ 𝓜 : M, Semantics.Meaningful 𝓜] :
    Semantics.Satisfiable M T → Entailment.Consistent 𝓢 :=
  fun H ↦ consistent_of_meaningful (Semantics.meaningful_iff_satisfiableSet.mp H)

end

end Sound

namespace Complete

section

variable {𝓢 : S} {𝓜 : M} [Complete 𝓢 𝓜]

lemma exists_countermodel_of_not_provable {φ : F} (h : 𝓢 ⊬ φ) : 𝓜 ⊭ φ := by
  contrapose! h;
  simpa using Complete.complete (𝓢 := 𝓢) h;

lemma meaningful_of_consistent : Entailment.Consistent 𝓢 → Semantics.Meaningful 𝓜 := by
  contrapose
  suffices (∀ (φ : F), 𝓜 ⊧ φ) → Entailment.Inconsistent 𝓢 by
    simpa [Semantics.not_meaningful_iff, Entailment.not_consistent_iff_inconsistent]
  exact fun h φ ↦ Complete.complete (h φ)

end

section

variable {𝓢 : S} {s : Set F} [Complete 𝓢 (Semantics.models M s)]

lemma provable_of_consequence {φ : F} : s ⊨[M] φ → 𝓢 ⊢ φ := complete

lemma provable_iff_consequence [Sound 𝓢 (Semantics.models M s)] {φ : F} : s ⊨[M] φ ↔ 𝓢 ⊢ φ :=
  ⟨complete, Sound.sound⟩


section

variable [∀ 𝓜 : M, Semantics.Meaningful 𝓜]

lemma satisfiable_of_consistent :
    Entailment.Consistent 𝓢 → Semantics.Satisfiable M s :=
  fun H ↦ Semantics.meaningful_iff_satisfiableSet.mpr (meaningful_of_consistent H)

lemma inconsistent_of_unsatisfiable :
    ¬Semantics.Satisfiable M s → Entailment.Inconsistent 𝓢 := by
  contrapose; simpa [←Entailment.not_consistent_iff_inconsistent] using satisfiable_of_consistent

lemma consistent_iff_satisfiable [Sound 𝓢 (Semantics.models M s)] :
    Entailment.Consistent 𝓢 ↔ Semantics.Satisfiable M s :=
  ⟨satisfiable_of_consistent, Sound.consistent_of_satisfiable⟩

end

lemma weakerthan_of_models {𝓣 : S} {t : Set F} [Sound 𝓣 (Semantics.models M t)]
    (H : ∀ 𝓜 : M, 𝓜 ⊧* s → 𝓜 ⊧* t) : 𝓣 ⪯ 𝓢 :=
  Entailment.weakerThan_iff.mpr <| fun h ↦ provable_of_consequence <|
    fun 𝓜 h𝓜 ↦ Sound.consequence_of_provable (M := M) (T := t) h (H 𝓜 h𝓜)

end

end Complete

end

namespace Entailment

variable (S : Type*) {F G : Type*} [Entailment S F]

structure Pullback (f : G → F) : Type _ where
  forget : S

variable {S}

abbrev pullback (𝓢 : S) (f : G → F) : Pullback S f := ⟨𝓢⟩

instance (f : G → F) : Entailment (Pullback S f) G where
  Entails := fun 𝓢 φ ↦ 𝓢.forget ⊢ f φ

namespace Pullback

section basics

variable {f : G → F}

omit [Entailment S F] in
@[simp] lemma pullback_forget (𝓢 : S) : (pullback 𝓢 f).forget = 𝓢 := rfl

@[simp] lemma provable_iff {𝓢 : S} {φ : G} : pullback 𝓢 f ⊢ φ ↔ 𝓢 ⊢ f φ := by rfl

@[simp] lemma unprovable_iff {𝓢 : S} {φ : G} : pullback 𝓢 f ⊬ φ ↔ 𝓢 ⊬ f φ := by rfl

@[simp] lemma provableSet_iff {𝓢 : S} {s : Set G} : pullback 𝓢 f ⊢* s ↔ 𝓢 ⊢* f '' s := by
  simp [ProvableSet]

@[simp] lemma theory_eq (𝓢 : S) : theory (pullback 𝓢 f) = f ⁻¹' theory 𝓢 := rfl

lemma weakerThan (𝓢 𝓣 : S) (h : 𝓢 ⪯ 𝓣) : pullback 𝓢 f ⪯ pullback 𝓣 f := by
  simp_all [Entailment.weakerThan_iff]

lemma inconsistent {𝓢 : S} : Inconsistent 𝓢 → Inconsistent (pullback 𝓢 f) := by
  simp_all [Inconsistent]

lemma consistent {𝓢 : S} : Consistent (pullback 𝓢 f) → Consistent 𝓢 := by
  contrapose; simpa using inconsistent

end basics

end Pullback

end Entailment

end FFL

end
end

section
/-! unit: Foundation.Syntax.Predicate.Language (from Vendor/Foundation/Syntax/Predicate/Language.lean) -/


section

/-!
# Language of first-order logic

This file defines the language of first-order logic.

- `FFL.FirstOrder.Language.empty` is the empty language.
- `FFL.FirstOrder.Language.constant C` is a language with only constants of the element `C`.
- `FFL.FirstOrder.Language.oRing`, `ℒₒᵣ` is the language of ordered ring.
-/

namespace FFL

namespace FirstOrder

universe u

structure Language where
  Func : Nat → Type u
  Rel  : Nat → Type u

namespace Language

class Relational (L : Language) where
  func_empty : ∀ k, IsEmpty (L.Func k)

instance {L : Language} [L.Relational] {k : Nat} : IsEmpty (L.Func k) := Relational.func_empty k

class IsConstant (L : Language) where
  func_empty : ∀ k, IsEmpty (L.Func (k + 1))
  rel_empty  : ∀ k, IsEmpty (L.Rel k)

class ConstantInhabited (L : Language) extends Inhabited (L.Func 0)

instance {L : Language} [L.ConstantInhabited] : Inhabited (L.Func 0) := inferInstance

protected def empty : Language where
  Func := fun _ => PEmpty
  Rel  := fun _ => PEmpty

instance : Inhabited Language := ⟨Language.empty⟩

inductive GraphFunc : ℕ → Type
  | start : GraphFunc 0
  | terminal : GraphFunc 0

inductive GraphRel : ℕ → Type
  | equal : GraphRel 2
  | le : GraphRel 2

def graph : Language where
  Func := GraphFunc
  Rel := GraphRel

inductive BinaryRel : ℕ → Type
  | isone : BinaryRel 1
  | equal : BinaryRel 2
  | le : BinaryRel 2

def binary : Language where
  Func := fun _ => Empty
  Rel := BinaryRel

inductive EqRel : ℕ → Type
  | equal : EqRel 2

@[reducible]
def equal : Language where
  Func := fun _ => Empty
  Rel := EqRel

instance (k) : ToString (equal.Func k) := ⟨fun _ => ""⟩

instance (k) : ToString (equal.Rel k) := ⟨fun _ => "\\mathrm{Eq}"⟩

instance (k) : DecidableEq (equal.Func k) := fun a b => by rcases a

instance (k) : DecidableEq (equal.Rel k) := fun a b => by rcases a; rcases b; exact isTrue (by simp)

instance (k) : Encodable (equal.Func k) := IsEmpty.toEncodable

instance (k) : Encodable (equal.Rel k) where
  encode := fun _ => 0
  decode := fun _ =>
    match k with
    | 2 => some EqRel.equal
    | _ => none
  encodek := fun x => by rcases x; simp

namespace ORing

inductive Func : ℕ → Type
  | zero : Func 0
  | one : Func 0
  | add : Func 2
  | mul : Func 2

inductive Rel : ℕ → Type
  | eq : Rel 2
  | lt : Rel 2

end ORing

@[reducible]
def oRing : Language where
  Func := ORing.Func
  Rel := ORing.Rel

notation "ℒₒᵣ" => oRing

namespace ORing

instance (k) : ToString (oRing.Func k) :=
⟨ fun s =>
  match s with
  | Func.zero => "0"
  | Func.one  => "1"
  | Func.add  => "(+)"
  | Func.mul  => "(\\cdot)"⟩

instance (k) : ToString (oRing.Rel k) :=
⟨ fun s =>
  match s with
  | Rel.eq => "\\mathrm{Eq}"
  | Rel.lt    => "\\mathrm{LT}"⟩

instance (k) : DecidableEq (oRing.Func k) := fun a b => by
  rcases a <;> rcases b <;>
  simp only [reduceCtorEq] <;> try {exact instDecidableTrue} <;> try {exact instDecidableFalse}

instance (k) : DecidableEq (oRing.Rel k) := fun a b => by
  rcases a <;> rcases b <;>
  simp only [reduceCtorEq] <;> try {exact instDecidableTrue} <;> try {exact instDecidableFalse}

instance (k) : Encodable (oRing.Func k) where
  encode := fun x =>
    match x with
    | Func.zero => 0
    | Func.one  => 1
    | Func.add  => 0
    | Func.mul  => 1
  decode := fun e =>
    match k, e with
    | 0, 0 => some Func.zero
    | 0, 1 => some Func.one
    | 2, 0 => some Func.add
    | 2, 1 => some Func.mul
    | _, _ => none
  encodek := fun x => by rcases x <;> simp

instance Func1IsEmpty : IsEmpty (oRing.Func 1) := ⟨by rintro ⟨⟩⟩

lemma FuncGe3IsEmpty : ∀ k ≥ 3, IsEmpty (oRing.Func k)
  | 0       => by simp
  | 1       => by simp [show ¬3 ≤ 1 from of_decide_eq_false rfl]
  | 2       => by simp [show ¬3 ≤ 2 from of_decide_eq_false rfl]
  | (n + 3) => fun _ => ⟨by rintro ⟨⟩⟩

instance (k) : Encodable (oRing.Rel k) where
  encode := fun x =>
    match x with
    | Rel.eq => 0
    | Rel.lt => 1
  decode := fun e =>
    match k, e with
    | 2, 0 => some Rel.eq
    | 2, 1 => some Rel.lt
    | _, _ => none
  encodek := fun x => by rcases x <;> simp

def funcEquivFinFour : (k : ℕ) × oRing.Func k ≃ Fin 4 where
  toFun f :=
    match f with
    | ⟨0, Func.zero⟩ => 0
    | ⟨0,  Func.one⟩ => 1
    | ⟨2,  Func.add⟩ => 2
    | ⟨2,  Func.mul⟩ => 3
  invFun x :=
    match x with
    | 0 => ⟨0, Func.zero⟩
    | 1 => ⟨0,  Func.one⟩
    | 2 => ⟨2,  Func.add⟩
    | 3 => ⟨2,  Func.mul⟩
  left_inv f :=
    match f with
    | ⟨0, Func.zero⟩ => rfl
    | ⟨0,  Func.one⟩ => rfl
    | ⟨2,  Func.add⟩ => rfl
    | ⟨2,  Func.mul⟩ => rfl
  right_inv x :=
    match x with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | 3 => rfl

def relEquivFinTwo : (k : ℕ) × oRing.Rel k ≃ Fin 2 where
  toFun f :=
    match f with
    | ⟨2, Rel.eq⟩ => 0
    | ⟨2, Rel.lt⟩ => 1
  invFun x :=
    match x with
    | 0 => ⟨2, Rel.eq⟩
    | 1 => ⟨2, Rel.lt⟩
  left_inv f :=
    match f with
    | ⟨2, Rel.eq⟩ => rfl
    | ⟨2, Rel.lt⟩ => rfl
  right_inv x :=
    match x with
    | 0 => rfl
    | 1 => rfl

end ORing

namespace Constant

variable (C : Type*)

inductive Func : ℕ → Type _
  | const (c : C) : Func 0

end Constant

section Constant

variable (C : Type*)

def constant : Language := ⟨Constant.Func C, fun _ => PEmpty⟩

--instance : Coe (Type*) Language := ⟨constant⟩

instance : Coe C ((constant C).Func 0) := ⟨Constant.Func.const⟩

instance : IsConstant (constant C) where
  func_empty := fun k => ⟨by rintro ⟨⟩⟩
  rel_empty  := fun k => ⟨by rintro ⟨⟩⟩

abbrev unit : Language := constant PUnit

end Constant

universe v u₁ u₂

def ofFunc (F : ℕ → Type v) : Language := ⟨F, fun _ => PEmpty⟩

def add (L₁ : Language.{u₁}) (L₂ : Language.{u₂}) : Language :=
  ⟨fun k => L₁.Func k ⊕ L₂.Func k, fun k => L₁.Rel k ⊕ L₂.Rel k⟩

instance : _root_.Add Language := ⟨add⟩

variable {ι : Type*}

def sigma (L : ι → Language) : Language := ⟨fun k => Σ i, (L i).Func k, fun k => Σ i, (L i).Rel k⟩

protected class Eq (L : Language) where
  eq : L.Rel 2

protected class LT (L : Language) where
  lt : L.Rel 2

protected class Mem (L : Language) where
  mem : L.Rel 2

protected class Zero (L : Language) where
  zero : L.Func 0

protected class One (L : Language) where
  one : L.Func 0

protected class Add (L : Language) where
  add : L.Func 2

protected class Mul (L : Language) where
  mul : L.Func 2

protected class Pow (L : Language) where
  pow : L.Func 2

protected class Exp (L : Language) where
  exp : L.Func 1

class Pairing (L : Language) where
  pair : L.Func 2

class Star (L : Language) where
  star : L.Func 0

attribute [match_pattern] Zero.zero One.one Add.add Mul.mul Exp.exp Eq.eq LT.lt Mem.mem Star.star

class ORing (L : Language) extends L.Eq, L.LT, L.Zero, L.One, L.Add, L.Mul

instance : ORing oRing where
  eq := .eq
  lt := .lt
  zero := .zero
  one := .one
  add := .add
  mul := .mul

instance : ConstantInhabited ℒₒᵣ where
  default := Language.Zero.zero

instance : Star unit where
  star := ()

instance (L : Language) (S : Language) [Star S] : Star (L.add S) where
  star := Sum.inr Star.star

instance (L : Language) (S : Language) [L.Zero] : (L.add S).Zero where
  zero := Sum.inl Zero.zero

instance (L : Language) (S : Language) [L.One] : (L.add S).One where
  one := Sum.inl One.one

instance (L : Language) (S : Language) [L.Add] : (L.add S).Add where
  add := Sum.inl Add.add

instance (L : Language) (S : Language) [L.Mul] : (L.add S).Mul where
  mul := Sum.inl Mul.mul

instance (L : Language) (S : Language) [L.Eq] : (L.add S).Eq where
  eq := Sum.inl Eq.eq

instance (L : Language) (S : Language) [L.LT] : (L.add S).LT where
  lt := Sum.inl LT.lt

@[ext] structure Hom (L₁ L₂ : Language) where
  func : {k : ℕ} → L₁.Func k → L₂.Func k
  rel : {k : ℕ} → L₁.Rel k → L₂.Rel k

/--
A structure for the homomorphisms (respecting function and relation symbols) between
first-order languages.
-/
scoped[FFL.FirstOrder] infix:25 " →ᵥ " => FFL.FirstOrder.Language.Hom

namespace Hom
variable (L L₁ L₂ L₃ : Language) (Φ : Hom L₁ L₂) {k : ℕ}

protected def id : L →ᵥ L where
  func := id
  rel := id

variable {L L₁ L₂ L₃}

def comp (Ψ : L₂ →ᵥ L₃) (Φ : L₁ →ᵥ L₂) : L₁ →ᵥ L₃ where
  func := Ψ.func ∘ Φ.func
  rel  := Ψ.rel ∘ Φ.rel

def add₁ (L₁ : Language) (L₂ : Language) : L₁ →ᵥ L₁.add L₂ := ⟨Sum.inl, Sum.inl⟩

def add₂ (L₁ : Language) (L₂ : Language) : L₂ →ᵥ L₁.add L₂ := ⟨Sum.inr, Sum.inr⟩

lemma func_add₁ (L₁ : Language) (L₂ : Language) (f : L₁.Func k) :
    (add₁ L₁ L₂).func f = Sum.inl f := rfl

lemma rel_add₁ (L₁ : Language) (L₂ : Language) (r : L₁.Rel k) :
    (add₁ L₁ L₂).rel r = Sum.inl r := rfl

lemma func_add₂ (L₁ : Language) (L₂ : Language) (f : L₂.Func k) :
    (add₂ L₁ L₂).func f = Sum.inr f := rfl

lemma rel_add₂ (L₁ : Language) (L₂ : Language) (r : L₂.Rel k) :
    (add₂ L₁ L₂).rel r = Sum.inr r := rfl

@[simp] lemma add₂_star (L₁ : Language) (L₂ : Language) [Star L₂] :
    (add₂ L₁ L₂).func Star.star = Star.star := rfl

@[simp] lemma add₁_zero (L₁ : Language) (L₂ : Language) [L₁.Zero] :
    (add₁ L₁ L₂).func Zero.zero = Zero.zero := rfl

@[simp] lemma add₁_one (L₁ : Language) (L₂ : Language) [L₁.One] :
    (add₁ L₁ L₂).func One.one = One.one := rfl

@[simp] lemma add₁_add (L₁ : Language) (L₂ : Language) [L₁.Add] :
    (add₁ L₁ L₂).func Add.add = Add.add := rfl

@[simp] lemma add₁_mul (L₁ : Language) (L₂ : Language) [L₁.Mul] :
    (add₁ L₁ L₂).func Mul.mul = Mul.mul := rfl

@[simp] lemma add₁_eq (L₁ : Language) (L₂ : Language) [L₁.Eq] :
    (add₁ L₁ L₂).rel Eq.eq = Eq.eq := rfl

@[simp] lemma add₁_lt (L₁ : Language) (L₂ : Language) [L₁.LT] :
    (add₁ L₁ L₂).rel LT.lt = LT.lt := rfl

def sigma (L : ι → Language) (i : ι) : L i →ᵥ Language.sigma L := ⟨fun f => ⟨i, f⟩, fun r => ⟨i, r⟩⟩

lemma func_sigma (L : ι → Language) (i : ι) (f : (L i).Func k) : (sigma L i).func f = ⟨i, f⟩ := rfl

lemma rel_sigma (L : ι → Language) (i : ι) (r : (L i).Rel k) : (sigma L i).rel r = ⟨i, r⟩ := rfl

end Hom

def ORing.embedding (L : Language) [ORing L] : ℒₒᵣ →ᵥ L where
  func := fun {n} f ↦
    match n, f with
    | 0, Zero.zero => Zero.zero
    | 0, One.one   => One.one
    | 2, Add.add   => Add.add
    | 2, Mul.mul   => Mul.mul
  rel := fun {n} r ↦
    match n, r with
    | 2, Eq.eq => Eq.eq
    | 2, LT.lt => LT.lt
end Language

protected class Language.DecidableEq (L : Language) where
  func : (k : ℕ) → DecidableEq (L.Func k)
  rel : (k : ℕ) → DecidableEq (L.Rel k)

instance (L : Language) [(k : ℕ) → DecidableEq (L.Func k)] [(k : ℕ) → DecidableEq (L.Rel k)] :
    L.DecidableEq := ⟨fun _ ↦ inferInstance, fun _ ↦ inferInstance⟩

instance (L : Language) [L.DecidableEq] (k : ℕ) : DecidableEq (L.Func k) :=
  Language.DecidableEq.func k

instance (L : Language) [L.DecidableEq] (k : ℕ) : DecidableEq (L.Rel k) :=
  Language.DecidableEq.rel k

instance (L : Language) [L.DecidableEq] (k : ℕ) : DecidableEq (L.Rel k) :=
  Language.DecidableEq.rel k

protected class Language.Encodable (L : Language) where
  func : (k : ℕ) → Encodable (L.Func k)
  rel : (k : ℕ) → Encodable (L.Rel k)

instance (L : Language) [(k : ℕ) → Encodable (L.Func k)] [(k : ℕ) → Encodable (L.Rel k)] :
    L.Encodable := ⟨fun _ ↦ inferInstance, fun _ ↦ inferInstance⟩

instance (L : Language) [L.Encodable] (k : ℕ) : Encodable (L.Func k) := Language.Encodable.func k

instance (L : Language) [L.Encodable] (k : ℕ) : Encodable (L.Rel k) := Language.Encodable.rel k

instance (L : Language) [L.Encodable] (k : ℕ) : Encodable (L.Rel k) := Language.Encodable.rel k

class Language.Finite (L : Language) where
  func : Fintype ((k : ℕ) × L.Func k)
  rel : Fintype ((k : ℕ) × L.Rel k)

instance : Language.Finite ℒₒᵣ where
  func := Fintype.ofEquiv (Fin 4) Language.ORing.funcEquivFinFour.symm
  rel := Fintype.ofEquiv (Fin 2) Language.ORing.relEquivFinTwo.symm

end FirstOrder

end FFL
end
end

section
/-! unit: Foundation.Vorspiel.String (from Vendor/Foundation/Vorspiel/String.lean) -/

section

namespace String

def vecToStr : ∀ {n}, (Fin n → String) → String
  | 0,     _ => ""
  | n + 1, s => if n = 0 then s 0 else s 0 ++ ", " ++ @vecToStr n (fun i => s (Fin.succ i))

end String

end
end

section
/-! unit: Foundation.Syntax.Predicate.Term (from Vendor/Foundation/Syntax/Predicate/Term.lean) -/


section

/-!
# Terms of first-order logic

This file defines the terms of first-order logic.

The bounded variables are denoted by `#x` for `x : Fin n`, and free variables are denoted by
`&x` for `x : ξ`.
`t : Semiterm L ξ n` is a (semi-)term of language `L` with bounded variables of `Fin n` and
free variables of `ξ`.

-/

namespace FFL

namespace FirstOrder

/--
A semiterm of language `L`, with bound variables indexed by `Fin n` and free variables indexed
by `ξ`. In `FFL.FirstOrder.Semiformula`, bound variables are de Bruijn indices with a separate
type from free variables.
-/
inductive Semiterm (L : Language) (ξ : Type*) (n : ℕ)
  | bvar : Fin n → Semiterm L ξ n
  | fvar : ξ → Semiterm L ξ n
  | func : ∀ {arity}, L.Func arity → (Fin arity → Semiterm L ξ n) → Semiterm L ξ n

/-- `&x` is the free variable indexed by the element `x : ξ`. -/
scoped prefix:max "&" => Semiterm.fvar

/-- `#x` is the bound variable with de Bruijn index `x`. -/
scoped prefix:max "#" => Semiterm.bvar

abbrev Term (L : Language) (ξ : Type*) := Semiterm L ξ 0

abbrev ClosedSemiterm (L : Language) (n : ℕ) := Semiterm L Empty n

abbrev ClosedTerm (L : Language) := Semiterm L Empty 0

abbrev SyntacticSemiterm (L : Language) (n : ℕ) := Semiterm L ℕ n

abbrev SyntacticTerm (L : Language) := SyntacticSemiterm L 0

namespace Semiterm

variable {L L' L₁ L₂ L₃ : Language} {ξ ξ' ξ₁ ξ₂ ξ₃ : Type*} {n n₁ n₂ n₃ : ℕ}

instance [Inhabited ξ] : Inhabited (Semiterm L ξ n) := ⟨&default⟩

section ToString

variable [∀ k, ToString (L.Func k)] [ToString ξ]

def toStr : Semiterm L ξ n → String
  |                        #x => "x_{" ++ toString (n - 1 - (x : ℕ)) ++ "}"
  |                        &x => "z_{" ++ toString x ++ "}"
  |     func (arity := 0) c _ => toString c
  | func (arity := _ + 1) f v =>
      "{" ++ toString f ++ "} \\left(" ++ String.vecToStr (fun i => toStr (v i)) ++ "\\right)"

instance : Repr (Semiterm L ξ n) := ⟨fun t _ => toStr t⟩

instance : ToString (Semiterm L ξ n) := ⟨toStr⟩

end ToString

section Decidable

variable [∀ k, DecidableEq (L.Func k)] [DecidableEq ξ]

def hasDecEq : (t u : Semiterm L ξ n) → Decidable (Eq t u)
  |                   #x,                   #y => by simpa using decEq x y
  |                   #_,                   &_ => isFalse (by simp)
  |                   #_,             func _ _ => isFalse (by simp)
  |                   &_,                   #_ => isFalse (by simp)
  |                   &x,                   &y => by simpa using decEq x y
  |                   &_,             func _ _ => isFalse (by simp)
  |             func _ _,                   #_ => isFalse (by simp)
  |             func _ _,                   &_ => isFalse (by simp)
  | @func L ξ _ k₁ r₁ v₁, @func L ξ _ k₂ r₂ v₂ => by
      by_cases e : k₁ = k₂
      · rcases e with rfl
        exact match decEq r₁ r₂ with
        |  isTrue h => by simpa [h] using Matrix.decVec _ _ fun i ↦ hasDecEq (v₁ i) (v₂ i)
        | isFalse h => isFalse (by simp [h])
      · exact isFalse (by simp [e])

instance : DecidableEq (Semiterm L ξ n) := hasDecEq

end Decidable

/--
The complexity of a semiterm, taking suprema at function symbols.
-/
def complexity : Semiterm L ξ n → ℕ
  |       #_ => 0
  |       &_ => 0
  | func _ v => Finset.sup Finset.univ (fun i ↦ complexity (v i)) + 1

@[simp] lemma complexity_bvar (x : Fin n) : (#x : Semiterm L ξ n).complexity = 0 := rfl

@[simp] lemma complexity_fvar (x : ξ) : (&x : Semiterm L ξ n).complexity = 0 := rfl

lemma complexity_func {k} (f : L.Func k) (v : Fin k → Semiterm L ξ n) :
    (func f v).complexity = Finset.sup Finset.univ (fun i ↦ complexity (v i)) + 1 := rfl

@[simp] lemma complexity_func_lt {k} (f : L.Func k) (v : Fin k → Semiterm L ξ n) (i) :
    (v i).complexity < (func f v).complexity := by
  simpa [complexity_func, Nat.lt_add_one_iff] using
    Finset.le_sup (f := fun i ↦ complexity (v i)) (by simp)

abbrev func! (k) (f : L.Func k) (v : Fin k → Semiterm L ξ n) := func f v

/--
The set of bound variables occurring in a semiterm.
-/
def bv : Semiterm L ξ n → Finset (Fin n)
  |       #x => {x}
  |       &_ => ∅
  | func _ v => .biUnion .univ fun i ↦ bv (v i)

@[simp] lemma bv_bvar (x : Fin n) : (#x : Semiterm L ξ n).bv = {x} := rfl

@[simp] lemma bv_fvar (x : ξ) : (&x : Semiterm L ξ n).bv = ∅ := rfl

lemma bv_func {k} (f : L.Func k) (v : Fin k → Semiterm L ξ n) :
    (func f v).bv = .biUnion .univ fun i ↦ bv (v i) := rfl

@[simp] lemma bv_constant (f : L.Func 0) (v : Fin 0 → Semiterm L ξ n) : (func f v).bv = ∅ := rfl

def Positive (t : Semiterm L ξ (n + 1)) : Prop := ∀ x ∈ t.bv, 0 < x

namespace Positive

@[simp] protected lemma bvar (x : Fin (n + 1)) : Positive (#x : Semiterm L ξ (n + 1)) ↔ 0 < x := by
  simp [Positive]

@[simp] protected lemma fvar (x : ξ) : Positive (&x : Semiterm L ξ (n + 1)) := by simp [Positive]

@[simp] protected lemma func {k} (f : L.Func k) (v : Fin k → Semiterm L ξ (n + 1)) :
    Positive (func f v) ↔ ∀ i, Positive (v i) := by
  simpa [Positive, bv] using forall_comm

end Positive

lemma bv_eq_empty_of_positive {t : Semiterm L ξ 1} (ht : t.Positive) : t.bv = ∅ :=
  Finset.eq_empty_of_forall_notMem <| by simp_all [Positive]

section freeVariables

variable [DecidableEq ξ]

/--
The set of free variables occuring in a semiterm.
-/
def freeVariables : Semiterm L ξ n → Finset ξ
  |       #_ => ∅
  |       &x => {x}
  | func _ v => .biUnion .univ fun i ↦ freeVariables (v i)

@[simp] lemma freeVariables_bvar (x : Fin n) : (#x : Semiterm L ξ n).freeVariables = ∅ := rfl

@[simp] lemma freeVariables_fvar (x : ξ) : (&x : Semiterm L ξ n).freeVariables = {x} := rfl

lemma freeVariables_func {k} (f : L.Func k) (v : Fin k → Semiterm L ξ n) :
    (func f v).freeVariables = .biUnion .univ fun i ↦ (v i).freeVariables := rfl

@[simp] lemma freeVariables_constant (f : L.Func 0) (v : Fin 0 → Semiterm L ξ n) :
    (func f v).freeVariables = ∅ := rfl

@[simp] lemma freeVariables_empty {ο : Type*} [IsEmpty ο] {t : Semiterm L ο n} :
    t.freeVariables = ∅ := by
  ext x; exact IsEmpty.elim inferInstance x

abbrev FVar? (t : Semiterm L ξ n) (x : ξ) : Prop := x ∈ t.freeVariables

@[simp] lemma fvar?_bvar (x z) : ¬(#x : Semiterm L ξ n).FVar? z := by simp [FVar?]

@[simp] lemma fvar?_fvar (x z) : (&x : Semiterm L ξ n).FVar? z ↔ x = z := by simp [FVar?, eq_comm]

@[simp] lemma fvar?_func (x) {k} (f : L.Func k) (v : Fin k → Semiterm L ξ n) :
    (func f v).FVar? x ↔ ∃ i, (v i).FVar? x := by simp [FVar?, freeVariables_func]

end freeVariables

section lMap

variable (Φ : L₁ →ᵥ L₂)

/--
The map on terms induced from a homomorphism between languages.
-/
def lMap (Φ : L₁ →ᵥ L₂) : Semiterm L₁ ξ n → Semiterm L₂ ξ n
  |       #x => #x
  |       &x => &x
  | func f v => func (Φ.func f) fun i ↦ lMap Φ (v i)

@[simp] lemma lMap_bvar (x : Fin n) : (#x : Semiterm L₁ ξ n).lMap Φ = #x := rfl

@[simp] lemma lMap_fvar (x : ξ) : (&x : Semiterm L₁ ξ n).lMap Φ = &x := rfl

@[simp] lemma lMap_func {k} (f : L₁.Func k) (v : Fin k → Semiterm L₁ ξ n) :
    (func f v).lMap Φ = func (Φ.func f) (lMap Φ ∘ v) := rfl

lemma lMap_func' {k} (f : L₁.Func k) (v : Fin k → Semiterm L₁ ξ n) :
    (func f v).lMap Φ = func (Φ.func f) fun i ↦ lMap Φ (v i) := rfl

@[simp] lemma lMap_positive (t : Semiterm L₁ ξ (n + 1)) : (t.lMap Φ).Positive ↔ t.Positive := by
  induction t <;> simp [lMap_func, *]

@[simp] lemma freeVariables_lMap [DecidableEq ξ] (Φ : L₁ →ᵥ L₂) (t : Semiterm L₁ ξ n) :
    (Semiterm.lMap Φ t).freeVariables = t.freeVariables := by
  induction t
  case bvar => simp
  case fvar => simp
  case func k f v ih =>
    ext x; simp [lMap_func, freeVariables_func, ih]

end lMap

section

variable [L.ConstantInhabited]

instance : Inhabited (Semiterm L ξ n) := ⟨func default ![]⟩

lemma default_def : (default : Semiterm L ξ n) = func default ![] := rfl

end

section idxOfFVar

def fvarList : Semiterm L ξ n → List ξ
  |       #_ => []
  |       &x => [x]
  | func _ v => List.flatten <| Matrix.toList fun i ↦ fvarList (v i)

def idxOfFVar [DecidableEq ξ] (t : Semiterm L ξ n) : ξ → ℕ := t.fvarList.idxOf

def enumerateFVar [Inhabited ξ] (t : Semiterm L ξ n) : ℕ → ξ :=
  fun i ↦ if hi : i < t.fvarList.length then t.fvarList.get ⟨i, hi⟩ else default

lemma enumerateFVar_idxOfFVar [DecidableEq ξ] [Inhabited ξ] {t : Semiterm L ξ n} {x : ξ}
    (hx : x ∈ t.fvarList) : enumerateFVar t (idxOfFVar t x) = x := by
  simpa [enumerateFVar, idxOfFVar]
  using fun h ↦ False.elim <| not_le.mpr (List.idxOf_lt_length_iff.mpr <| hx) h

lemma mem_fvarList_iff_fvar? [DecidableEq ξ] {t : Semiterm L ξ n} {x : ξ} :
    x ∈ t.fvarList ↔ t.FVar? x := by
  induction t <;> { simp [fvarList, *]; try tauto }

end idxOfFVar

end Semiterm

end FirstOrder

end FFL
end
end

section
/-! unit: Foundation.Syntax.Predicate.Quantifier (from Vendor/Foundation/Syntax/Predicate/Quantifier.lean) -/


section

namespace FFL

inductive Polarity where | sigma | pi

namespace Polarity

instance : SigmaSymbol Polarity := ⟨sigma⟩

instance : PiSymbol Polarity := ⟨pi⟩

def alt : Polarity → Polarity
  | 𝚺 => 𝚷
  | 𝚷 => 𝚺

@[simp] lemma eq_sigma : sigma = 𝚺 := rfl

@[simp] lemma eq_pi : pi = 𝚷 := rfl

@[simp] lemma alt_sigma : alt 𝚺 = 𝚷 := rfl

@[simp] lemma alt_pi : alt 𝚷 = 𝚺 := rfl

@[simp] lemma alt_alt (Γ : Polarity) : Γ.alt.alt = Γ := by rcases Γ <;> simp

/-- `Γ` with its polarity flipped `k` times. -/
abbrev altItr (Γ : Polarity) (k : ℕ) : Polarity := Polarity.alt^[k] Γ

@[simp] lemma altItr_zero (Γ : Polarity) : Γ.altItr 0 = Γ := rfl

lemma altItr_succ (Γ : Polarity) (k : ℕ) : Γ.altItr (k + 1) = (Γ.altItr k).alt :=
  Function.iterate_succ_apply' _ _ _

lemma altItr_succ' (Γ : Polarity) (k : ℕ) : Γ.altItr (k + 1) = Γ.alt.altItr k :=
  Function.iterate_succ_apply _ _ _

section symbol

variable {α : Type*} [SigmaSymbol α] [PiSymbol α]

protected def coe : Polarity → α
 | 𝚺 => 𝚺
 | 𝚷 => 𝚷

instance : Coe Polarity α := ⟨Polarity.coe⟩

@[simp] lemma coe_sigma : ((𝚺 : Polarity) : α) = 𝚺 := rfl

@[simp] lemma coe_pi : ((𝚷 : Polarity) : α) = 𝚷 := rfl

end symbol

end Polarity

inductive SigmaPiDelta where | sigma | pi | delta

namespace SigmaPiDelta

instance : SigmaSymbol SigmaPiDelta := ⟨sigma⟩

instance : PiSymbol SigmaPiDelta := ⟨pi⟩

instance : DeltaSymbol SigmaPiDelta := ⟨delta⟩

def alt : SigmaPiDelta → SigmaPiDelta
  | 𝚺 => 𝚷
  | 𝚷 => 𝚺
  | 𝚫 => 𝚫

@[simp] lemma eq_sigma : sigma = 𝚺 := rfl

@[simp] lemma eq_pi : pi = 𝚷 := rfl

@[simp] lemma eq_delta : delta = 𝚫 := rfl

@[simp] lemma alt_sigma : alt 𝚺 = 𝚷 := rfl

@[simp] lemma alt_pi : alt 𝚷 = 𝚺 := rfl

@[simp] lemma alt_delta : alt 𝚫 = 𝚫 := rfl

@[simp] lemma alt_alt (Γ : SigmaPiDelta) : Γ.alt.alt = Γ := by rcases Γ <;> simp

@[simp] lemma alt_coe (Γ : Polarity) : SigmaPiDelta.alt Γ = (Γ.alt : SigmaPiDelta) := by
  cases Γ <;> simp

end SigmaPiDelta

/-! ## First-order quantifiers -/

namespace FirstOrder

class UnivQuantifier (α : ℕ → Type*) where
  all : {n : ℕ} → α (n + 1) → α n

prefix:64 "∀¹ " => UnivQuantifier.all

class ExsQuantifier (α : ℕ → Type*) where
  exs : {n : ℕ} → α (n + 1) → α n

prefix:64 "∃¹ " => ExsQuantifier.exs

attribute [match_pattern] UnivQuantifier.all ExsQuantifier.exs

class Quantifier (α : ℕ → Type*) extends UnivQuantifier α, ExsQuantifier α

/-- Logical Connectives with Quantifiers. -/
class LCWQ (α : ℕ → Type*) extends Quantifier α where
  connectives : (n : ℕ) → LogicalConnective (α n)
  neutrals : (n : ℕ) → LogicalNeutral (α n)

instance (α : ℕ → Type*) [LCWQ α] (n : ℕ) : LogicalConnective (α n) := LCWQ.connectives n

instance (α : ℕ → Type*) [LCWQ α] (n : ℕ) : LogicalNeutral (α n) := LCWQ.neutrals n

instance (α : ℕ → Type*) [Quantifier α] [(n : ℕ) → LogicalConnective (α n)]
    [(n : ℕ) → LogicalNeutral (α n)] : LCWQ α where
  connectives := inferInstance
  neutrals := inferInstance

section UnivQuantifier

variable {α : ℕ → Type*} [UnivQuantifier α]

def allClosure : {n : ℕ} → α n → α 0
  |     0, a => a
  | _ + 1, a => allClosure (∀¹ a)

/--
The universal closure of a formula.
-/
prefix:64 "∀¹* " => allClosure

@[simp] lemma allClosure_zero (a : α 0) : ∀¹* a = a := rfl

lemma allClosure_succ {n} (a : α (n + 1)) : ∀¹* a = ∀¹* ∀¹ a := rfl

variable {n : ℕ}

def allItr : (k : ℕ) → α (n + k) → α n
  |     0, a => a
  | k + 1, a => allItr k (∀¹ a)

notation "∀¹^[" k "] " φ:64 => allItr k φ

@[simp] lemma allItr_zero (a : α n) : ∀¹^[0] a = a := rfl

@[simp] lemma allItr_one (a : α (n + 1)) : ∀¹^[1] a = ∀¹ a := rfl

lemma allItr_succ {k} (a : α (n + (k + 1))) : ∀¹^[k + 1] a = ∀¹^[k] (∀¹ a) := rfl

end UnivQuantifier

section ExsQuantifier

variable {α : ℕ → Type*} [ExsQuantifier α]

def exsClosure : {n : ℕ} → α n → α 0
  |     0, a => a
  | _ + 1, a => exsClosure (∃¹ a)

/--
The existential closure of a formula.
-/
prefix:64 "∃¹* " => exsClosure

@[simp] lemma exsClosure_zero (a : α 0) : ∃¹* a = a := rfl

lemma exsClosure_succ {n} (a : α (n + 1)) : ∃¹* a = ∃¹* ∃¹ a := rfl

variable {n : ℕ}

def exsItr : (k : ℕ) → α (n + k) → α n
  |     0, a => a
  | k + 1, a => exsItr k (∃¹ a)

/-- Iterated application of `k` existential quantifiers. -/
notation "∃¹^[" k "] " φ:64 => exsItr k φ

@[simp] lemma exsItr_zero (a : α n) : ∃¹^[0] a = a := rfl

@[simp] lemma exsItr_one (a : α (n + 1)) : ∃¹^[1] a = ∃¹ a := rfl

lemma exsItr_succ {k} (a : α (n + (k + 1))) : ∃¹^[k + 1] a = ∃¹^[k] (∃¹ a) := rfl

end ExsQuantifier

section quantifier

variable {α : ℕ → Type*} {n : ℕ}

def ball [UnivQuantifier α] [Arrow (α (n + 1))] (φ : α (n + 1)) (ψ : α (n + 1)) : α n := ∀¹ (φ 🡒 ψ)

def bexs [ExsQuantifier α] [Wedge (α (n + 1))] (φ : α (n + 1)) (ψ : α (n + 1)) : α n := ∃¹ (φ ⋏ ψ)

/-- A bounded universal quantifier. `∀¹[φ] ψ` is defined as `∀¹ (φ 🡒 ψ)`. -/
notation:64 "∀¹[" φ "] " ψ => ball φ ψ

/-- A bounded existential quantifier. `∃¹[φ] ψ` is defined as `∃¹ (φ ⋏ ψ)`. -/
notation:64 "∃¹[" φ "] " ψ => bexs φ ψ

end quantifier

end FirstOrder

namespace Polarity

variable {α : ℕ → Type*} [FirstOrder.UnivQuantifier α] [FirstOrder.ExsQuantifier α]
variable {n : ℕ} {Γ : Polarity}

def quant : Polarity → α (n + 1) → α n
  | 𝚺 => FirstOrder.ExsQuantifier.exs
  | 𝚷 => FirstOrder.UnivQuantifier.all

@[simp] lemma quant_sigma (φ : α (n + 1)) : (𝚺 : Polarity).quant φ = ∃¹ φ := rfl

@[simp] lemma quant_pi (φ : α (n + 1)) : (𝚷 : Polarity).quant φ = ∀¹ φ := rfl

/-- Prefixes `k` alternating quantifiers starting with `Γ`. -/
def quantItr (Γ : Polarity) : (k : ℕ) → {n : ℕ} → α (n + k) → α n
  | 0,     n, φ => φ
  | k + 1, n, φ => Γ.quant <| quantItr Γ.alt k (cast (by grind) φ)

@[simp]
lemma quantItr_zero (φ : α n) : quantItr Γ 0 φ = φ := rfl

@[simp] lemma quantItr_one (φ : α (n + 1)) : quantItr Γ 1 φ = Γ.quant φ := rfl

lemma quantItr_succ {k} (φ : α (n + (k + 1))) :
    quantItr Γ (k + 1) φ = Γ.quant (quantItr Γ.alt k (cast (by grind) φ)) := rfl

lemma cast_quant {m₁ m₂ : ℕ} (h : m₁ = m₂) (Γ : Polarity) (φ : α (m₁ + 1)) :
  cast (congrArg α h) (Γ.quant φ) = Γ.quant (cast (by grind) φ) := by
  subst h; rfl

lemma quantItr_succ' {k} (φ : α (n + (k + 1))) :
    quantItr Γ (k + 1) φ = quantItr Γ k ((Γ.altItr k).quant φ) := by
  induction k generalizing n Γ with
  | zero => simp [quantItr_one];
  | succ k ih =>
    rw [quantItr_succ, ih, quantItr_succ, altItr_succ']
    congr 2;
    grind;

end Polarity

/-! ## Second-order quantifiers -/

namespace SecondOrder

class UnivQuantifier (α : ℕ → ℕ → Type*) where
  all₁ : {m n : ℕ} → α (m + 1) n → α m n

prefix:64 "∀² " => UnivQuantifier.all₁

class ExsQuantifier (α : ℕ → ℕ → Type*) where
  exs₁ : {m n : ℕ} → α (m + 1) n → α m n

prefix:64 "∃² " => ExsQuantifier.exs₁

attribute [match_pattern] UnivQuantifier.all₁ ExsQuantifier.exs₁

class Quantifier (α : ℕ → ℕ → Type*) extends UnivQuantifier α, ExsQuantifier α

/-- Logical Connectives with Quantifiers. -/
class LCWQ (α : ℕ → ℕ → Type*) extends Quantifier α where
  firstOrder : (m : ℕ) → FirstOrder.LCWQ (α m)

instance (α : ℕ → ℕ → Type*) [LCWQ α] (m : ℕ) : FirstOrder.LCWQ (α m) := LCWQ.firstOrder m

instance (α : ℕ → ℕ → Type*) [Quantifier α] [(m : ℕ) → FirstOrder.LCWQ (α m)] : LCWQ α where
  firstOrder := inferInstance

section UnivQuantifier

variable {α : ℕ → ℕ → Type*} [UnivQuantifier α]
variable {n : ℕ}

def allClosure : {m : ℕ} → α m n → α 0 n
  |     0, a => a
  | _ + 1, a => allClosure (∀² a)

prefix:64 "∀²* " => allClosure

@[simp] lemma allClosure_zero (a : α 0 n) : ∀²* a = a := rfl

lemma allClosure_succ {n} (a : α (n + 1) n) : ∀²* a = ∀²* ∀² a := rfl

variable {m : ℕ}

def allItr : (k : ℕ) → α (m + k) n → α m n
  |     0, a => a
  | k + 1, a => allItr k (∀² a)

notation "∀²^[" k "] " φ:64 => allItr k φ

@[simp] lemma allItr_zero (a : α m n) : ∀²^[0] a = a := rfl

@[simp] lemma allItr_one (a : α (m + 1) n) : ∀²^[1] a = ∀² a := rfl

lemma allItr_succ {k} (a : α (m + (k + 1)) n) : ∀²^[k + 1] a = ∀²^[k] (∀² a) := rfl

end UnivQuantifier

section ExsQuantifier

variable {α : ℕ → ℕ → Type*} [ExsQuantifier α]
variable {n : ℕ}

def exsClosure : {m : ℕ} → α m n → α 0 n
  |     0, a => a
  | _ + 1, a => exsClosure (∃² a)

prefix:64 "∃²* " => exsClosure

@[simp] lemma exsClosure_zero (a : α 0 n) : ∃²* a = a := rfl

variable {m : ℕ}

lemma exsClosure_succ (a : α (m + 1) n) : ∃²* a = ∃²* ∃² a := rfl

def exsItr : (k : ℕ) → α (m + k) n → α m n
  |     0, a => a
  | k + 1, a => exsItr k (∃² a)

notation "∃²^[" k "] " φ:64 => exsItr k φ

@[simp] lemma exsItr_zero (a : α m n) : ∃²^[0] a = a := rfl

@[simp] lemma exsItr_one (a : α (m + 1) n) : ∃²^[1] a = ∃² a := rfl

lemma exsItr_succ {k} (a : α (m + (k + 1)) n) : ∃²^[k + 1] a = ∃²^[k] (∃² a) := rfl

end ExsQuantifier

section quantifier

variable {α : ℕ → ℕ → Type*} {m n : ℕ}

def ball [UnivQuantifier α] [Arrow (α (m + 1) n)] (φ ψ : α (m + 1) n) : α m n := ∀² (φ 🡒 ψ)

def bexs [ExsQuantifier α] [Wedge (α (m + 1) n)] (φ ψ : α (m + 1) n) : α m n := ∃² (φ ⋏ ψ)

notation:64 "∀²[" φ "] " ψ => ball φ ψ

notation:64 "∃²[" φ "] " ψ => bexs φ ψ

end quantifier

end SecondOrder

end FFL

end
end

section
/-! unit: Foundation.FirstOrder.Syntax.Classical.Formula (from Vendor/Foundation/FirstOrder/Syntax/Classical/Formula.lean) -/


set_option autoImplicit true

section

/-!
# Formulas of first-order logic

This file defines the formulas of first-order logic.

`φ : Semiformula L ξ n` is a (semi-)formula of language `L` with bounded variables of `Fin n` and
free variables of `ξ`.
The quantification is represented by de Bruijn index.

-/

namespace FFL.FirstOrder

/--
A semiformula of language `L`. Free variables are of type `ξ`, and bound variables are implemented
as de Bruijn indices, of a type `Fin n` separate from free variables.
-/
inductive Semiformula (L : Language) (ξ : Type*) : ℕ → Type _ where
  |  verum {n : ℕ} : Semiformula L ξ n
  | falsum {n : ℕ} : Semiformula L ξ n
  |    rel {n arity : ℕ} : L.Rel arity → (Fin arity → Semiterm L ξ n) → Semiformula L ξ n
  |   nrel {n arity : ℕ} : L.Rel arity → (Fin arity → Semiterm L ξ n) → Semiformula L ξ n
  |    and {n : ℕ} : Semiformula L ξ n → Semiformula L ξ n → Semiformula L ξ n
  |     or {n : ℕ} : Semiformula L ξ n → Semiformula L ξ n → Semiformula L ξ n
  |    all {n : ℕ} : Semiformula L ξ (n + 1) → Semiformula L ξ n
  |    exs {n : ℕ} : Semiformula L ξ (n + 1) → Semiformula L ξ n

abbrev Formula (L : Language) (ξ : Type*) := Semiformula L ξ 0

abbrev Sentence (L : Language) := Formula L Empty

abbrev Semisentence (L : Language) (n : ℕ) := Semiformula L Empty n

abbrev Semiproposition (L : Language) (n : ℕ) := Semiformula L ℕ n

abbrev Proposition (L : Language) := Semiproposition L 0

namespace Semiformula

variable
  {L : Language} {L₁ : Language} {L₂ : Language} {L₃ : Language}
  {ξ ξ₁ ξ₂ ξ₃ : Type*}
  {n n₁ n₂ n₂ m m₁ m₂ m₃ : ℕ}

def neg {n} : Semiformula L ξ n → Semiformula L ξ n
  |    verum => falsum
  |   falsum => verum
  |  rel r v => nrel r v
  | nrel r v => rel r v
  |  and φ ψ => or (neg φ) (neg ψ)
  |   or φ ψ => and (neg φ) (neg ψ)
  |    all φ => exs (neg φ)
  |    exs φ => all (neg φ)

lemma neg_neg (φ : Semiformula L ξ n) : neg (neg φ) = φ :=
  by induction φ <;> simp [*, neg]

instance : LogicalConnective (Semiformula L ξ n) where
  arrow := fun φ ψ => or (neg φ) ψ
  wedge := and
  vee := or
  tilde := neg

instance : LogicalNeutral (Semiformula L ξ n) where
  top := verum
  bot := falsum

instance : TildeInvolutive (Semiformula L ξ n) where
  tilde_involutive := neg_neg

instance : LogicalConnective.DeMorgan (Semiformula L ξ n) where
  imply := fun _ _ => rfl
  and := fun _ _ => rfl
  or := fun _ _ => rfl

instance : LogicalNeutral.DeMorgan (Semiformula L ξ n) where
  verum := rfl
  falsum := rfl

instance : Quantifier (Semiformula L ξ) where
  all := all
  exs := exs

section ToString

variable [∀ k, ToString (L.Func k)] [∀ k, ToString (L.Rel k)] [ToString ξ]

def toStr {n} : Semiformula L ξ n → String
  |                         ⊤ => "\\top"
  |                         ⊥ => "\\bot"
  |      rel (arity := 0) r _ => "{" ++ toString r ++ "}"
  |  rel (arity := _ + 1) r v =>
    "{" ++ toString r ++ "} \\left(" ++ String.vecToStr (fun i => toString (v i)) ++ "\\right)"
  |     nrel (arity := 0) r _ => "\\lnot {" ++ toString r ++ "}"
  | nrel (arity := _ + 1) r v =>
    "\\lnot {" ++ toString r ++ "} \\left(" ++ String.vecToStr (fun i => toString (v i)) ++
      "\\right)"
  |                     φ ⋏ ψ => "\\left(" ++ toStr φ ++ " \\land " ++ toStr ψ ++ "\\right)"
  |                     φ ⋎ ψ => "\\left(" ++ toStr φ ++ " \\lor "  ++ toStr ψ ++ "\\right)"
  |                      ∀¹ φ => "(\\forall x_{" ++ toString n ++ "}) " ++ toStr φ
  |                      ∃¹ φ => "(\\exists x_{" ++ toString n ++ "}) " ++ toStr φ

instance : Repr (Semiformula L ξ n) := ⟨fun t _ ↦ toStr t⟩

instance : ToString (Semiformula L ξ n) := ⟨toStr⟩

end ToString

@[simp] lemma neg_rel {k} (r : L.Rel k) (v : Fin k → Semiterm L ξ n) : ∼(rel r v) = nrel r v := rfl

@[simp] lemma neg_nrel {k} (r : L.Rel k) (v : Fin k → Semiterm L ξ n) : ∼(nrel r v) = rel r v := rfl

@[simp] lemma neg_all (φ : Semiformula L ξ (n + 1)) : ∼(∀¹ φ) = ∃¹ ∼φ := rfl

@[simp] lemma neg_ex (φ : Semiformula L ξ (n + 1)) : ∼(∃¹ φ) = ∀¹ ∼φ := rfl

/-- `φ.toPrenex Γ s` prefixes `φ` with `s` alternating quantifiers, the outermost one being `Γ`. -/
abbrev toPrenex (Γ : Polarity) (s : ℕ) (φ : Semiformula L ξ (n + s)) : Semiformula L ξ n :=
  Polarity.quantItr Γ s φ

@[simp] lemma neg_quant (Γ : Polarity) (φ : Semiformula L ξ (n + 1)) :
    ∼(Γ.quant φ) = Γ.alt.quant (∼φ) := by
  rcases Γ <;> rfl

@[simp] lemma neg_toPrenex (Γ : Polarity) (s : ℕ) (φ : Semiformula L ξ (n + s)) :
    ∼(φ.toPrenex Γ s) = (∼φ).toPrenex Γ.alt s := by
  induction s generalizing n with
  | zero => rfl
  | succ s ih =>
    change ∼(Polarity.quantItr Γ (s + 1) φ) = Polarity.quantItr Γ.alt (s + 1) (∼φ)
    rw [Polarity.quantItr_succ', ih, neg_quant, Polarity.quantItr_succ']
    rw [← Polarity.altItr_succ, Polarity.altItr_succ']

@[simp] lemma neg_inj (φ ψ : Semiformula L ξ n) : ∼φ = ∼ψ ↔ φ = ψ := by
  constructor
  · intro h; simpa using congr_arg (∼·) h
  · exact congr_arg _

@[simp] lemma neg_allClosure (φ : Semiformula L ξ n) : ∼(∀¹* φ) = ∃¹* ∼φ := by
  induction n <;> simp [allClosure, exsClosure, *]

@[simp] lemma neg_exsClosure (φ : Semiformula L ξ n) : ∼(∃¹* φ) = ∀¹* ∼φ := by
  induction n <;> simp [allClosure, exsClosure, *]

lemma neg_eq (φ : Semiformula L ξ n) : ∼φ = neg φ := rfl

lemma imp_eq (φ ψ : Semiformula L ξ n) : φ 🡒 ψ = ∼φ ⋎ ψ := rfl

lemma iff_eq (φ ψ : Semiformula L ξ n) : φ 🡘 ψ = (∼φ ⋎ ψ) ⋏ (∼ψ ⋎ φ) := rfl

lemma ball_eq (φ ψ : Semiformula L ξ (n + 1)) : (∀¹[φ] ψ) = ∀¹ (φ 🡒 ψ) := rfl

lemma bexs_eq (φ ψ : Semiformula L ξ (n + 1)) : (∃¹[φ] ψ) = ∃¹ (φ ⋏ ψ) := rfl

@[simp] lemma neg_ball (φ ψ : Semiformula L ξ (n + 1)) : ∼(∀¹[φ] ψ) = ∃¹[φ] ∼ψ := by
  simp [ball, bexs, imp_eq]

@[simp] lemma neg_bexs (φ ψ : Semiformula L ξ (n + 1)) : ∼(∃¹[φ] ψ) = ∀¹[φ] ∼ψ := by
  simp [ball, bexs, imp_eq]

@[simp] lemma and_inj (φ₁ ψ₁ φ₂ ψ₂ : Semiformula L ξ n) : φ₁ ⋏ φ₂ = ψ₁ ⋏ ψ₂ ↔ φ₁ = ψ₁ ∧ φ₂ = ψ₂ :=
  Iff.of_eq <| and.injEq _ _ _ _

@[simp] lemma or_inj (φ₁ ψ₁ φ₂ ψ₂ : Semiformula L ξ n) : φ₁ ⋎ φ₂ = ψ₁ ⋎ ψ₂ ↔ φ₁ = ψ₁ ∧ φ₂ = ψ₂ :=
  Iff.of_eq <| or.injEq _ _ _ _

@[simp] lemma all_inj (φ ψ : Semiformula L ξ (n + 1)) : ∀¹ φ = ∀¹ ψ ↔ φ = ψ :=
  Iff.of_eq <| all.injEq _ _

@[simp] lemma exs_inj (φ ψ : Semiformula L ξ (n + 1)) : ∃¹ φ = ∃¹ ψ ↔ φ = ψ :=
  Iff.of_eq <| exs.injEq _ _

@[simp] lemma allClosure_inj (φ ψ : Semiformula L ξ n) : ∀¹* φ = ∀¹* ψ ↔ φ = ψ := by
  induction n <;> simp [*, allClosure_succ]

@[simp] lemma exsClosure_inj (φ ψ : Semiformula L ξ n) : ∃¹* φ = ∃¹* ψ ↔ φ = ψ := by
  induction n <;> simp [*, exsClosure_succ]

@[simp] lemma allItr_inj {k} (φ ψ : Semiformula L ξ (n + k)) : ∀¹^[k] φ = ∀¹^[k] ψ ↔ φ = ψ := by
  induction k <;> simp [*, allItr_succ]

@[simp] lemma exsItr_inj {k} (φ ψ : Semiformula L ξ (n + k)) : ∃¹^[k] φ = ∃¹^[k] ψ ↔ φ = ψ := by
  induction k <;> simp [*, exsItr_succ]

@[simp] lemma imp_inj {φ₁ φ₂ ψ₁ ψ₂ : Semiformula L ξ n} :
    φ₁ 🡒 φ₂ = ψ₁ 🡒 ψ₂ ↔ φ₁ = ψ₁ ∧ φ₂ = ψ₂ := by simp [imp_eq]

abbrev rel! (L : Language) (k) (r : L.Rel k) (v : Fin k → Semiterm L ξ n) := rel r v

abbrev nrel! (L : Language) (k) (r : L.Rel k) (v : Fin k → Semiterm L ξ n) := nrel r v

/--
The complexity of a semiformula, taking max at logical connectives.
-/
def complexity {n : ℕ} : Semiformula L ξ n → ℕ
|        ⊤ => 0
|        ⊥ => 0
|  rel _ _ => 0
| nrel _ _ => 0
|    φ ⋏ ψ => max φ.complexity ψ.complexity + 1
|    φ ⋎ ψ => max φ.complexity ψ.complexity + 1
|     ∀¹ φ => φ.complexity + 1
|     ∃¹ φ => φ.complexity + 1

@[simp] lemma complexity_top : complexity (⊤ : Semiformula L ξ n) = 0 := rfl

@[simp] lemma complexity_bot : complexity (⊥ : Semiformula L ξ n) = 0 := rfl

@[simp] lemma complexity_rel {k} (r : L.Rel k) (v : Fin k → Semiterm L ξ n) :
    complexity (rel r v) = 0 := rfl

@[simp] lemma complexity_nrel {k} (r : L.Rel k) (v : Fin k → Semiterm L ξ n) :
    complexity (nrel r v) = 0 := rfl

@[simp] lemma complexity_and (φ ψ : Semiformula L ξ n) :
    complexity (φ ⋏ ψ) = max φ.complexity ψ.complexity + 1 := rfl
@[simp] lemma complexity_and' (φ ψ : Semiformula L ξ n) :
    complexity (and φ ψ) = max φ.complexity ψ.complexity + 1 := rfl

@[simp] lemma complexity_or (φ ψ : Semiformula L ξ n) :
    complexity (φ ⋎ ψ) = max φ.complexity ψ.complexity + 1 := rfl
@[simp] lemma complexity_or' (φ ψ : Semiformula L ξ n) :
    complexity (or φ ψ) = max φ.complexity ψ.complexity + 1 := rfl

@[simp] lemma complexity_all (φ : Semiformula L ξ (n + 1)) :
    complexity (∀¹ φ) = φ.complexity + 1 := rfl
@[simp] lemma complexity_all' (φ : Semiformula L ξ (n + 1)) :
    complexity (all φ) = φ.complexity + 1 := rfl

@[simp] lemma complexity_exs (φ : Semiformula L ξ (n + 1)) :
    complexity (∃¹ φ) = φ.complexity + 1 := rfl
@[simp] lemma complexity_exs' (φ : Semiformula L ξ (n + 1)) :
    complexity (exs φ) = φ.complexity + 1 := rfl

-- dropped attribute
def cases' {C : ∀ n, Semiformula L ξ n → Sort w}
    (hverum : ∀ {n : ℕ}, C n ⊤)
    (hfalsum : ∀ {n : ℕ}, C n ⊥)
    (hrel : ∀ {n k : ℕ} (r : L.Rel k) (v : Fin k → Semiterm L ξ n), C n (rel r v))
    (hnrel : ∀ {n k : ℕ} (r : L.Rel k) (v : Fin k → Semiterm L ξ n), C n (nrel r v))
    (hand : ∀ {n : ℕ} (φ ψ : Semiformula L ξ n), C n (φ ⋏ ψ))
    (hor : ∀ {n : ℕ} (φ ψ : Semiformula L ξ n), C n (φ ⋎ ψ))
    (hall : ∀ {n : ℕ} (φ : Semiformula L ξ (n + 1)), C n (∀¹ φ))
    (hexs : ∀ {n : ℕ} (φ : Semiformula L ξ (n + 1)), C n (∃¹ φ)) {n : ℕ} :
    (φ : Semiformula L ξ n) → C n φ
  |    verum => hverum
  |   falsum => hfalsum
  |  rel r v => hrel r v
  | nrel r v => hnrel r v
  |  and φ ψ => hand φ ψ
  |   or φ ψ => hor φ ψ
  |     ∀¹ φ => hall φ
  |     ∃¹ φ => hexs φ

-- dropped attribute
def rec' {C : ∀ n, Semiformula L ξ n → Sort w}
    (hverum : ∀ {n : ℕ}, C n ⊤)
    (hfalsum : ∀ {n : ℕ}, C n ⊥)
    (hrel : ∀ {n k : ℕ} (r : L.Rel k) (v : Fin k → Semiterm L ξ n), C n (rel r v))
    (hnrel : ∀ {n k : ℕ} (r : L.Rel k) (v : Fin k → Semiterm L ξ n), C n (nrel r v))
    (hand : ∀ {n : ℕ} (φ ψ : Semiformula L ξ n), C n φ → C n ψ → C n (φ ⋏ ψ))
    (hor : ∀ {n : ℕ} (φ ψ : Semiformula L ξ n), C n φ → C n ψ → C n (φ ⋎ ψ))
    (hall : ∀ {n : ℕ} (φ : Semiformula L ξ (n + 1)), C (n + 1) φ → C n (∀¹ φ))
    (hexs : ∀ {n : ℕ} (φ : Semiformula L ξ (n + 1)), C (n + 1) φ → C n (∃¹ φ)) {n : ℕ} :
    (φ : Semiformula L ξ n) → C n φ
  |    verum => hverum
  |   falsum => hfalsum
  |  rel r v => hrel r v
  | nrel r v => hnrel r v
  |  and φ ψ => hand φ ψ (rec' hverum hfalsum hrel hnrel hand hor hall hexs φ)
      (rec' hverum hfalsum hrel hnrel hand hor hall hexs ψ)
  |   or φ ψ => hor φ ψ (rec' hverum hfalsum hrel hnrel hand hor hall hexs φ)
      (rec' hverum hfalsum hrel hnrel hand hor hall hexs ψ)
  |     ∀¹ φ => hall φ (rec' hverum hfalsum hrel hnrel hand hor hall hexs φ)
  |     ∃¹ φ => hexs φ (rec' hverum hfalsum hrel hnrel hand hor hall hexs φ)

@[simp] lemma complexity_neg (φ : Semiformula L ξ n) : complexity (∼φ) = complexity φ :=
  by induction φ using rec' <;> simp [*]

section Decidable

variable [L.DecidableEq] [DecidableEq ξ]

def hasDecEq {n : ℕ} : (φ ψ : Semiformula L ξ n) → Decidable (φ = ψ)
  |        ⊤, ψ => by cases ψ using cases' <;>
      { simp only [reduceCtorEq]; infer_instance }
  |        ⊥, ψ => by cases ψ using cases' <;>
      { simp only [reduceCtorEq]; infer_instance }
  |  rel r v, ψ => by
      cases ψ using cases' <;> try { simp only [reduceCtorEq]; infer_instance }
      case hrel k₁ k₂ r₂ v₂ =>
        by_cases e : k₁ = k₂
        · rcases e with rfl
          exact match decEq r r₂ with
          |  isTrue h => by simpa [h] using Matrix.decVec _ _ fun i ↦ decEq (v i) (v₂ i)
          | isFalse h => isFalse (by simp [h])
        · exact isFalse (by simp [e])
  | nrel r v, ψ => by
      cases ψ using cases' <;> try { simp only [reduceCtorEq]; infer_instance }
      case hnrel k₁ k₂ r₂ v₂ =>
        by_cases e : k₁ = k₂
        · rcases e with rfl
          exact match decEq r r₂ with
          |  isTrue h => by simpa [h] using Matrix.decVec _ _ fun i ↦ decEq (v i) (v₂ i)
          | isFalse h => isFalse (by simp [h])
        · exact isFalse (by simp [e])
  |    φ ⋏ ψ, r => by
      cases r using cases' <;> try { simp only [reduceCtorEq]; infer_instance }
      case hand φ' ψ' =>
        exact match hasDecEq φ φ' with
        |  isTrue hp =>
          match hasDecEq ψ ψ' with
          |  isTrue hq => isTrue (hp ▸ hq ▸ rfl)
          | isFalse hq => isFalse (by simp [hp, hq])
        | isFalse hp => isFalse (by simp [hp])
  |    φ ⋎ ψ, r => by
      cases r using cases' <;> try { simp only [reduceCtorEq]; infer_instance }
      case hor φ' ψ' =>
        exact match hasDecEq φ φ' with
        | isTrue hp =>
          match hasDecEq ψ ψ' with
          |  isTrue hq => isTrue (hp ▸ hq ▸ rfl)
          | isFalse hq => isFalse (by simp [hp, hq])
        | isFalse hp => isFalse (by simp [hp])
  |     ∀¹ φ, ψ => by
      cases ψ using cases' <;> try { simp only [reduceCtorEq]; infer_instance }
      case hall φ' => simpa using hasDecEq φ φ'
  |     ∃¹ φ, ψ => by
      cases ψ using cases' <;> try { simp only [reduceCtorEq]; infer_instance }
      case hexs φ' => simpa using hasDecEq φ φ'

instance : DecidableEq (Semiformula L ξ n) := hasDecEq

end Decidable

/-! Quantifier rank -/

section qr

def qr {n} : Semiformula L ξ n → ℕ
  |        ⊤ => 0
  |        ⊥ => 0
  |  rel _ _ => 0
  | nrel _ _ => 0
  |    φ ⋏ ψ => max φ.qr ψ.qr
  |    φ ⋎ ψ => max φ.qr ψ.qr
  |     ∀¹ φ => φ.qr + 1
  |     ∃¹ φ => φ.qr + 1

@[simp] lemma qr_top : (⊤ : Semiformula L ξ n).qr = 0 := rfl

@[simp] lemma qr_bot : (⊥ : Semiformula L ξ n).qr = 0 := rfl

@[simp] lemma qr_rel {k} (r : L.Rel k) (v : Fin k → Semiterm L ξ n) : (rel r v).qr = 0 := rfl

@[simp] lemma qr_nrel {k} (r : L.Rel k) (v : Fin k → Semiterm L ξ n) : (nrel r v).qr = 0 := rfl

@[simp] lemma qr_and (φ ψ : Semiformula L ξ n) : (φ ⋏ ψ).qr = max φ.qr ψ.qr := rfl

@[simp] lemma qr_or (φ ψ : Semiformula L ξ n) : (φ ⋎ ψ).qr = max φ.qr ψ.qr := rfl

@[simp] lemma qr_all (φ : Semiformula L ξ (n + 1)) : (∀¹ φ).qr = φ.qr + 1 := rfl

@[simp] lemma qr_exs (φ : Semiformula L ξ (n + 1)) : (∃¹ φ).qr = φ.qr + 1 := rfl

@[simp] lemma qr_neg (φ : Semiformula L ξ n) : (∼φ).qr = φ.qr := by
  induction φ using rec' <;> simp [*]

@[simp] lemma qr_imply (φ ψ : Semiformula L ξ n) : (φ 🡒 ψ).qr = max φ.qr ψ.qr :=
  by simp [imp_eq]

@[simp] lemma qr_iff (φ ψ : Semiformula L ξ n) : (φ 🡘 ψ).qr = max φ.qr ψ.qr :=
  by simp [iff_eq, total_of]

end qr

/-! Open (Semi-)Formula -/

section Open

def Open (φ : Semiformula L ξ n) : Prop := φ.qr = 0

@[simp] lemma open_top : (⊤ : Semiformula L ξ n).Open := rfl

@[simp] lemma open_bot : (⊥ : Semiformula L ξ n).Open := rfl

@[simp] lemma open_rel {k} (r : L.Rel k) (v : Fin k → Semiterm L ξ n) : (rel r v).Open := rfl

@[simp] lemma open_nrel {k} (r : L.Rel k) (v : Fin k → Semiterm L ξ n) : (nrel r v).Open := rfl

@[simp] lemma open_and {φ ψ : Semiformula L ξ n} : (φ ⋏ ψ).Open ↔ φ.Open ∧ ψ.Open := by simp [Open]

@[simp] lemma open_or {φ ψ : Semiformula L ξ n} : (φ ⋎ ψ).Open ↔ φ.Open ∧ ψ.Open := by simp [Open]

@[simp] lemma not_open_all {φ : Semiformula L ξ (n + 1)} : ¬(∀¹ φ).Open := by simp [Open]

@[simp] lemma not_open_exs {φ : Semiformula L ξ (n + 1)} : ¬(∃¹ φ).Open := by simp [Open]

@[simp] lemma open_neg {φ : Semiformula L ξ n} : (∼φ).Open ↔ φ.Open := by
  simp [Open]

@[simp] lemma open_imply {φ ψ : Semiformula L ξ n} : (φ 🡒 ψ).Open ↔ φ.Open ∧ ψ.Open :=
  by simp [Open]

@[simp] lemma open_iff {φ ψ : Semiformula L ξ n} : (φ 🡘 ψ).Open ↔ φ.Open ∧ ψ.Open :=
  by simp [Open]

end Open

/-! Free Variables -/

section FreeVariables

variable [DecidableEq ξ]

def freeVariables {n} : Semiformula L ξ n → Finset ξ
  |  rel _ v => .biUnion .univ fun i ↦ (v i).freeVariables
  | nrel _ v => .biUnion .univ fun i ↦ (v i).freeVariables
  |        ⊤ => ∅
  |        ⊥ => ∅
  |    φ ⋏ ψ => freeVariables φ ∪ freeVariables ψ
  |    φ ⋎ ψ => freeVariables φ ∪ freeVariables ψ
  |     ∀¹ φ => freeVariables φ
  |     ∃¹ φ => freeVariables φ

lemma freeVariables_rel {k} (r : L.Rel k) (v : Fin k → Semiterm L ξ n) :
    (rel r v).freeVariables = .biUnion .univ fun i ↦ (v i).freeVariables := rfl

lemma freeVariables_nrel {k} (r : L.Rel k) (v : Fin k → Semiterm L ξ n) :
    (nrel r v).freeVariables = .biUnion .univ fun i ↦ (v i).freeVariables := rfl

@[simp] lemma freeVariables_verum : (⊤ : Semiformula L ξ n).freeVariables = ∅ := rfl

@[simp] lemma freeVariables_falsum : (⊥ : Semiformula L ξ n).freeVariables = ∅ := rfl

@[simp] lemma freeVariables_and (φ ψ : Semiformula L ξ n) :
    (φ ⋏ ψ).freeVariables = φ.freeVariables ∪ ψ.freeVariables := rfl

@[simp] lemma freeVariables_or (φ ψ : Semiformula L ξ n) :
    (φ ⋎ ψ).freeVariables = φ.freeVariables ∪ ψ.freeVariables := rfl

@[simp] lemma freeVariables_all (φ : Semiformula L ξ (n + 1)) :
    (∀¹ φ).freeVariables = φ.freeVariables := rfl

@[simp] lemma freeVariables_exs (φ : Semiformula L ξ (n + 1)) :
    (∃¹ φ).freeVariables = φ.freeVariables := rfl

@[simp] lemma freeVariables_not (φ : Semiformula L ξ n) : (∼φ).freeVariables = φ.freeVariables := by
  induction φ using rec' <;> simp [*, freeVariables_rel, freeVariables_nrel]

@[simp] lemma freeVariables_imp (φ ψ : Semiformula L ξ n) :
    (φ 🡒 ψ).freeVariables = φ.freeVariables ∪ ψ.freeVariables := by simp [imp_eq]

@[simp] lemma freeVariables_allClosure (φ : Semiformula L ξ n) :
    (∀¹* φ).freeVariables = φ.freeVariables := by
  induction n <;> simp [allClosure, *]

@[simp] lemma freeVariables_sentence {ο : Type*} [IsEmpty ο] (φ : Semiformula L ο n) :
    φ.freeVariables = ∅ := by
  ext x; exact IsEmpty.elim inferInstance x

abbrev FVar? (φ : Semiformula L ξ n) (x : ξ) : Prop := x ∈ φ.freeVariables

@[simp] lemma fvar?_rel {x k} {R : L.Rel k} {v : Fin k → Semiterm L ξ n} :
    (rel R v).FVar? x ↔ ∃ i, (v i).FVar? x := by simp [FVar?, freeVariables_rel]

@[simp] lemma fvar?_nrel {x k} {R : L.Rel k} {v : Fin k → Semiterm L ξ n} :
    (nrel R v).FVar? x ↔ ∃ i, (v i).FVar? x := by simp [FVar?, freeVariables_nrel]

@[simp] lemma fvar?_top (x) : ¬(⊤ : Semiformula L ξ n).FVar? x := by simp [FVar?]

@[simp] lemma fvar?_falsum (x) : ¬(⊥ : Semiformula L ξ n).FVar? x := by simp [FVar?]

@[simp] lemma fvar?_and (x) (φ ψ : Semiformula L ξ n) :
    (φ ⋏ ψ).FVar? x ↔ φ.FVar? x ∨ ψ.FVar? x := by simp [FVar?]

@[simp] lemma fvar?_or (x) (φ ψ : Semiformula L ξ n) :
    (φ ⋎ ψ).FVar? x ↔ φ.FVar? x ∨ ψ.FVar? x := by simp [FVar?]

@[simp] lemma fvar?_all (x) (φ : Semiformula L ξ (n + 1)) :
    (∀¹ φ).FVar? x ↔ φ.FVar? x := by simp [FVar?]

@[simp] lemma fvar?_exs (x) (φ : Semiformula L ξ (n + 1)) :
    (∃¹ φ).FVar? x ↔ φ.FVar? x := by simp [FVar?]

@[simp] lemma fvar?_allClosure (x) (φ : Semiformula L ξ n) :
    (∀¹* φ).FVar? x ↔ φ.FVar? x := by simp [FVar?]

def fvSup (φ : Semiproposition L n) : ℕ := (φ.freeVariables.max).recBotCoe 0 .succ

lemma lt_fvSup_of_fvar? {φ : Semiproposition L n} : φ.FVar? m → m < φ.fvSup := by
  unfold fvSup FVar?
  intro hm
  have : ∃ s : ℕ, φ.freeVariables.max = s := Finset.max_of_mem hm
  rcases this with ⟨s, hs⟩
  have : m ≤ s := by
    have : (m : WithBot ℕ) ≤ ↑s := by simpa [hs, -Nat.cast_le] using Finset.le_max hm
    exact WithBot.coe_le_coe.mp this
  simpa [hs, WithBot.recBotCoe] using Nat.lt_add_one_of_le this

lemma not_fvar?_of_lt_fvSup (φ : Semiproposition L n) (h : φ.fvSup ≤ m) : ¬φ.FVar? m :=
  fun hm ↦ (lt_self_iff_false _).mp (lt_of_le_of_lt h <| lt_fvSup_of_fvar? hm)

@[simp] lemma not_fvar?_fvSup (φ : Semiproposition L n) : ¬φ.FVar? φ.fvSup :=
  not_fvar?_of_lt_fvSup φ (by simp)

end FreeVariables

section

variable {α : Type*} [LinearOrder α]

lemma List.maximam?_some_of_not_nil {l : List α} (h : l ≠ []) : l.max?.isSome := by
  cases l
  case nil => simp at h
  case cons l => simp [List.max?_cons]

lemma List.maximam?_eq_some [Std.LawfulOrderSup α] {l : List α} {a} (h : l.max? = some a) :
    ∀ x ∈ l, x ≤ a :=
  List.max?_le_iff h (x := a) |>.mp (by rfl)

end

lemma ne_of_ne_complexity {φ ψ : Semiformula L ξ n} (h : φ.complexity ≠ ψ.complexity) : φ ≠ ψ :=
  by rintro rfl; contradiction

@[simp] lemma ne_or_left (φ ψ : Semiformula L ξ n) : φ ≠ φ ⋎ ψ := ne_of_ne_complexity (by simp)

@[simp] lemma ne_or_right (φ ψ : Semiformula L ξ n) : ψ ≠ φ ⋎ ψ := ne_of_ne_complexity (by simp)

variable {L : Language} {L₁ : Language} {L₂ : Language} {L₃ : Language} {ξ : Type*} {Φ : L₁ →ᵥ L₂}

def lMapAux (Φ : L₁ →ᵥ L₂) {n} : Semiformula L₁ ξ n → Semiformula L₂ ξ n
  |        ⊤ => ⊤
  |        ⊥ => ⊥
  |  rel r v => rel (Φ.rel r) (Semiterm.lMap Φ ∘ v)
  | nrel r v => nrel (Φ.rel r) (Semiterm.lMap Φ ∘ v)
  |    φ ⋏ ψ => lMapAux Φ φ ⋏ lMapAux Φ ψ
  |    φ ⋎ ψ => lMapAux Φ φ ⋎ lMapAux Φ ψ
  |     ∀¹ φ => ∀¹ lMapAux Φ φ
  |     ∃¹ φ => ∃¹ lMapAux Φ φ

lemma lMapAux_neg {n} (φ : Semiformula L₁ ξ n) :
    (∼φ).lMapAux Φ = ∼φ.lMapAux Φ := by
  induction φ using Semiformula.rec' <;> simp [*, lMapAux]

/--
The map on semiformulas induced by a homomorphism between languages.
-/
def lMap (Φ : L₁ →ᵥ L₂) {n} : Semiformula L₁ ξ n →ˡᶜ Semiformula L₂ ξ n where
  toTr := lMapAux Φ
  map_top' := by simp [lMapAux]
  map_bot' := by simp [lMapAux]
  map_and' := by simp [lMapAux]
  map_or'  := by simp [lMapAux]
  map_neg' := by simp [lMapAux_neg]
  map_imply' := by simp [Semiformula.imp_eq, lMapAux_neg, ←Semiformula.neg_eq, lMapAux]

@[simp] lemma lMap_rel {k} (r : L₁.Rel k) (v : Fin k → Semiterm L₁ ξ n) :
    lMap Φ (rel r v) = rel (Φ.rel r) (Semiterm.lMap Φ ∘ v) := rfl

@[simp] lemma lMap_nrel {k} (r : L₁.Rel k) (v : Fin k → Semiterm L₁ ξ n) :
    lMap Φ (nrel r v) = nrel (Φ.rel r) (Semiterm.lMap Φ ∘ v) := rfl

@[simp] lemma lMap_all (φ : Semiformula L₁ ξ (n + 1)) :
    lMap Φ (∀¹ φ) = ∀¹ lMap Φ φ := rfl

@[simp] lemma lMap_exs (φ : Semiformula L₁ ξ (n + 1)) :
    lMap Φ (∃¹ φ) = ∃¹ lMap Φ φ := rfl

@[simp] lemma lMap_ball (φ ψ : Semiformula L₁ ξ (n + 1)) :
    lMap Φ (∀¹[φ] ψ) = ∀¹[lMap Φ φ] lMap Φ ψ := by simp [ball]

@[simp] lemma lMap_bexs (φ ψ : Semiformula L₁ ξ (n + 1)) :
    lMap Φ (∃¹[φ] ψ) = ∃¹[lMap Φ φ] lMap Φ ψ := by simp [bexs]

@[simp] lemma lMap_allClosure (φ : Semiformula L₁ ξ n) :
    lMap Φ (∀¹* φ) = ∀¹* lMap Φ φ := by induction n <;> simp [*, allClosure_succ]

@[simp] lemma lMap_exsClosure (φ : Semiformula L₁ ξ n) :
    lMap Φ (∃¹* φ) = ∃¹* lMap Φ φ := by induction n <;> simp [*, exsClosure_succ]

@[simp] lemma lMap_allItr {k} (φ : Semiformula L₁ ξ (n + k)) :
    lMap Φ (∀¹^[k] φ) = ∀¹^[k] lMap Φ φ := by induction k <;> simp [*, allItr_succ];

@[simp] lemma lMap_exsItr {k} (φ : Semiformula L₁ ξ (n + k)) :
    lMap Φ (∃¹^[k] φ) = ∃¹^[k] lMap Φ φ := by induction k <;> simp [*, exsItr_succ];

@[simp] lemma freeVariables_lMap [DecidableEq ξ] (Φ : L₁ →ᵥ L₂) (φ : Semiformula L₁ ξ n) :
    (Semiformula.lMap Φ φ).freeVariables = φ.freeVariables := by
  induction φ using Semiformula.rec' <;>
    try simp [lMap_rel, lMap_nrel, freeVariables_rel, freeVariables_nrel, *]

section enumerateFVar

def fvarList {n : ℕ} : Semiformula L ξ n → List ξ
  |        ⊤ => []
  |        ⊥ => []
  |  rel _ v => List.flatten <| Matrix.toList fun i ↦ (v i).fvarList
  | nrel _ v => List.flatten <| Matrix.toList fun i ↦ (v i).fvarList
  |    p ⋏ q => p.fvarList ++ q.fvarList
  |    p ⋎ q => p.fvarList ++ q.fvarList
  |     ∀¹ p => p.fvarList
  |     ∃¹ p => p.fvarList

def idxOfFVar [DecidableEq ξ] (φ : Semiformula L ξ n) : ξ → ℕ := φ.fvarList.idxOf

def enumerateFVar [Inhabited ξ] (φ : Semiformula L ξ n) : ℕ → ξ :=
  fun i ↦ if hi : i < φ.fvarList.length then φ.fvarList.get ⟨i, hi⟩ else default

lemma enumerateFVar_idxOfFVar [DecidableEq ξ] [Inhabited ξ] {φ : Semiformula L ξ n} {x : ξ}
    (hx : x ∈ φ.fvarList) :
    enumerateFVar φ (idxOfFVar φ x) = x := by
  simpa [enumerateFVar, idxOfFVar]
  using fun h ↦ False.elim <| not_le.mpr (List.idxOf_lt_length_iff.mpr hx) h

lemma mem_fvarList_iff_fvar? [DecidableEq ξ] {φ : Semiformula L ξ n} :
    x ∈ φ.fvarList ↔ φ.FVar? x := by
  induction φ using rec' <;> simp [fvarList, Semiterm.mem_fvarList_iff_fvar?, *]

end enumerateFVar

end Semiformula

abbrev Theory (L : Language) := Set (Sentence L)

namespace Theory

def lMap (Φ : L₁ →ᵥ L₂) (T : Theory L₁) : Theory L₂ := Semiformula.lMap Φ '' T

end Theory

end FFL.FirstOrder

end
end

section
/-! unit: Foundation.FirstOrder.Syntax.Intuitionistic.Formula (from Vendor/Foundation/FirstOrder/Syntax/Intuitionistic/Formula.lean) -/


section
set_option autoImplicit true
/-!
# Formulas of intuitionistic first-order logic

This file defines the formulas of first-order logic.

`φ : Semiformulaᵢ L ξ n` is a (semi-)formula of language `L` with bounded variables of `Fin n` and
free variables of `ξ`.
The quantification is represented by de Bruijn index.

-/

namespace FFL.FirstOrder

inductive Semiformulaᵢ (L : Language) (ξ : Type*) : ℕ → Type _ where
  | falsum : Semiformulaᵢ L ξ n
  |    rel : {arity : ℕ} → L.Rel arity → (Fin arity → Semiterm L ξ n) → Semiformulaᵢ L ξ n
  |    and : Semiformulaᵢ L ξ n → Semiformulaᵢ L ξ n → Semiformulaᵢ L ξ n
  |     or : Semiformulaᵢ L ξ n → Semiformulaᵢ L ξ n → Semiformulaᵢ L ξ n
  |    imp : Semiformulaᵢ L ξ n → Semiformulaᵢ L ξ n → Semiformulaᵢ L ξ n
  |    all : Semiformulaᵢ L ξ (n + 1) → Semiformulaᵢ L ξ n
  |    exs : Semiformulaᵢ L ξ (n + 1) → Semiformulaᵢ L ξ n

abbrev Formulaᵢ (L : Language) (ξ : Type*) := Semiformulaᵢ L ξ 0

abbrev Sentenceᵢ (L : Language) := Formulaᵢ L Empty

abbrev Semisentenceᵢ (L : Language) (n : ℕ) := Semiformulaᵢ L Empty n

abbrev Semipropositionᵢ (L : Language) (n : ℕ) := Semiformulaᵢ L ℕ n

abbrev Propositionᵢ (L : Language) := Semipropositionᵢ L 0

variable {L : Language}

namespace Semiformulaᵢ

instance : Bot (Semiformulaᵢ L ξ n) := ⟨falsum⟩

instance : Arrow (Semiformulaᵢ L ξ n) := ⟨imp⟩

abbrev neg (φ : Semiformulaᵢ L ξ n) : Semiformulaᵢ L ξ n := φ 🡒 ⊥

abbrev verum : Semiformulaᵢ L ξ n := ⊥ 🡒 ⊥

instance : LogicalConnective (Semiformulaᵢ L ξ n) where
  arrow := imp
  wedge := and
  vee := or
  tilde := neg

instance : LogicalNeutral (Semiformulaᵢ L ξ n) where
  top := verum
  bot := falsum

lemma neg_def (φ : Semiformulaᵢ L ξ n) : ∼φ = φ 🡒 ⊥ := rfl

lemma verum_def : (⊤ : Semiformulaᵢ L ξ n) = ⊥ 🡒 ⊥ := rfl

instance : Quantifier (Semiformulaᵢ L ξ) where
  all := all
  exs := exs

section ToString

variable [∀ k, ToString (L.Func k)] [∀ k, ToString (L.Rel k)] [ToString ξ]

def toStr : ∀ {n}, Semiformulaᵢ L ξ n → String
  | _, ⊥ => "\\bot"
  | _, rel (arity := 0) r _ => "{" ++ toString r ++ "}"
  | _, rel (arity := _ + 1) r v =>
    "{" ++ toString r ++ "} \\left(" ++ String.vecToStr (fun i => toString (v i)) ++ "\\right)"
  | _, φ ⋏ ψ => "\\left(" ++ toStr φ ++ " \\land " ++ toStr ψ ++ "\\right)"
  | _, φ ⋎ ψ => "\\left(" ++ toStr φ ++ " \\lor "  ++ toStr ψ ++ "\\right)"
  | _, φ 🡒 ψ => "\\left(" ++ toStr φ ++ " \\to "  ++ toStr ψ ++ "\\right)"
  | n, all φ => "(\\forall x_{" ++ toString n ++ "}) " ++ toStr φ
  | n, exs φ => "(\\exists x_{" ++ toString n ++ "}) " ++ toStr φ

instance : Repr (Semiformulaᵢ L ξ n) := ⟨fun t _ => toStr t⟩

instance : ToString (Semiformulaᵢ L ξ n) := ⟨toStr⟩

end ToString

@[simp] lemma and_inj (φ₁ ψ₁ φ₂ ψ₂ : Semiformulaᵢ L ξ n) : φ₁ ⋏ φ₂ = ψ₁ ⋏ ψ₂ ↔ φ₁ = ψ₁ ∧ φ₂ = ψ₂ :=
  Iff.of_eq <| and.injEq _ _ _ _

@[simp] lemma or_inj (φ₁ ψ₁ φ₂ ψ₂ : Semiformulaᵢ L ξ n) : φ₁ ⋎ φ₂ = ψ₁ ⋎ ψ₂ ↔ φ₁ = ψ₁ ∧ φ₂ = ψ₂ :=
  Iff.of_eq <| or.injEq _ _ _ _

@[simp] lemma imp_inj {φ₁ φ₂ ψ₁ ψ₂ : Semiformulaᵢ L ξ n} :
    φ₁ 🡒 φ₂ = ψ₁ 🡒 ψ₂ ↔ φ₁ = ψ₁ ∧ φ₂ = ψ₂ := Iff.of_eq <| imp.injEq _ _ _ _

@[simp] lemma all_inj (φ ψ : Semiformulaᵢ L ξ (n + 1)) : ∀¹ φ = ∀¹ ψ ↔ φ = ψ := by
  simp [UnivQuantifier.all]

@[simp] lemma exs_inj (φ ψ : Semiformulaᵢ L ξ (n + 1)) : ∃¹ φ = ∃¹ ψ ↔ φ = ψ := by
  simp [ExsQuantifier.exs]

@[simp] lemma allClosure_inj (φ ψ : Semiformulaᵢ L ξ n) : ∀¹* φ = ∀¹* ψ ↔ φ = ψ := by
  induction n <;> simp [*, allClosure_succ]

@[simp] lemma exsClosure_inj (φ ψ : Semiformulaᵢ L ξ n) : ∃¹* φ = ∃¹* ψ ↔ φ = ψ := by
  induction n <;> simp [*, exsClosure_succ]

@[simp] lemma allItr_inj {k} (φ ψ : Semiformulaᵢ L ξ (n + k)) : ∀¹^[k] φ = ∀¹^[k] ψ ↔ φ = ψ := by
  induction k <;> simp [*, allItr_succ]

@[simp] lemma exsItr_inj {k} (φ ψ : Semiformulaᵢ L ξ (n + k)) : ∃¹^[k] φ = ∃¹^[k] ψ ↔ φ = ψ := by
  induction k <;> simp [*, exsItr_succ]

def complexity {n} : Semiformulaᵢ L ξ n → ℕ
|       ⊥ => 0
| rel _ _ => 0
|   φ ⋏ ψ => max φ.complexity ψ.complexity + 1
|   φ ⋎ ψ => max φ.complexity ψ.complexity + 1
|   φ 🡒 ψ => max φ.complexity ψ.complexity + 1
|    ∀¹ φ => φ.complexity + 1
|    ∃¹ φ => φ.complexity + 1

@[simp] lemma complexity_top : complexity (⊤ : Semiformulaᵢ L ξ n) = 1 := rfl

@[simp] lemma complexity_bot : complexity (⊥ : Semiformulaᵢ L ξ n) = 0 := rfl

@[simp] lemma complexity_rel {k} (r : L.Rel k) (v : Fin k → Semiterm L ξ n) :
    complexity (rel r v) = 0 := rfl

@[simp] lemma complexity_and (φ ψ : Semiformulaᵢ L ξ n) :
    complexity (φ ⋏ ψ) = max φ.complexity ψ.complexity + 1 := rfl
@[simp] lemma complexity_and' (φ ψ : Semiformulaᵢ L ξ n) :
    complexity (and φ ψ) = max φ.complexity ψ.complexity + 1 := rfl

@[simp] lemma complexity_or (φ ψ : Semiformulaᵢ L ξ n) :
    complexity (φ ⋎ ψ) = max φ.complexity ψ.complexity + 1 := rfl
@[simp] lemma complexity_or' (φ ψ : Semiformulaᵢ L ξ n) :
    complexity (or φ ψ) = max φ.complexity ψ.complexity + 1 := rfl

@[simp] lemma complexity_imp (φ ψ : Semiformulaᵢ L ξ n) :
    complexity (φ 🡒 ψ) = max φ.complexity ψ.complexity + 1 := rfl
@[simp] lemma complexity_imp' (φ ψ : Semiformulaᵢ L ξ n) :
    complexity (imp φ ψ) = max φ.complexity ψ.complexity + 1 := rfl

@[simp] lemma complexity_all (φ : Semiformulaᵢ L ξ (n + 1)) :
    complexity (∀¹ φ) = φ.complexity + 1 := rfl
@[simp] lemma complexity_all' (φ : Semiformulaᵢ L ξ (n + 1)) :
    complexity (all φ) = φ.complexity + 1 := rfl

@[simp] lemma complexity_exs (φ : Semiformulaᵢ L ξ (n + 1)) :
    complexity (∃¹ φ) = φ.complexity + 1 := rfl
@[simp] lemma complexity_exs' (φ : Semiformulaᵢ L ξ (n + 1)) :
    complexity (exs φ) = φ.complexity + 1 := rfl

@[simp] lemma complexity_neg (φ : Semiformulaᵢ L ξ n) : complexity (∼φ) = complexity φ + 1 := by
  simp [neg_def]

-- dropped attribute
def cases' {C : ∀ n, Semiformulaᵢ L ξ n → Sort w}
  (hRel : ∀ {n k : ℕ} (r : L.Rel k) (v : Fin k → Semiterm L ξ n), C n (rel r v))
  (hFalsum : ∀ {n : ℕ}, C n ⊥)
  (hAnd : ∀ {n : ℕ} (φ ψ : Semiformulaᵢ L ξ n), C n (φ ⋏ ψ))
  (hOr : ∀ {n : ℕ} (φ ψ : Semiformulaᵢ L ξ n), C n (φ ⋎ ψ))
  (hImp : ∀ {n : ℕ} (φ ψ : Semiformulaᵢ L ξ n), C n (φ 🡒 ψ))
  (hAll : ∀ {n : ℕ} (φ : Semiformulaᵢ L ξ (n + 1)), C n (∀¹ φ))
  (hExs : ∀ {n : ℕ} (φ : Semiformulaᵢ L ξ (n + 1)), C n (∃¹ φ)) {n} :
    (φ : Semiformulaᵢ L ξ n) → C n φ
  | rel r v => hRel r v
  |       ⊥ => hFalsum
  |   φ ⋏ ψ => hAnd φ ψ
  |   φ ⋎ ψ => hOr φ ψ
  |   φ 🡒 ψ => hImp φ ψ
  |    ∀¹ φ => hAll φ
  |    ∃¹ φ => hExs φ

-- dropped attribute
def rec' {C : ∀ n, Semiformulaᵢ L ξ n → Sort w}
  (hRel : ∀ {n k : ℕ} (r : L.Rel k) (v : Fin k → Semiterm L ξ n), C n (rel r v))
  (hFalsum : ∀ {n : ℕ}, C n ⊥)
  (hAnd : ∀ {n : ℕ} (φ ψ : Semiformulaᵢ L ξ n), C n φ → C n ψ → C n (φ ⋏ ψ))
  (hOr : ∀ {n : ℕ} (φ ψ : Semiformulaᵢ L ξ n), C n φ → C n ψ → C n (φ ⋎ ψ))
  (hImp : ∀ {n : ℕ} (φ ψ : Semiformulaᵢ L ξ n), C n φ → C n ψ → C n (φ 🡒 ψ))
  (hAll : ∀ {n : ℕ} (φ : Semiformulaᵢ L ξ (n + 1)), C (n + 1) φ → C n (∀¹ φ))
  (hExs : ∀ {n : ℕ} (φ : Semiformulaᵢ L ξ (n + 1)), C (n + 1) φ → C n (∃¹ φ)) {n} :
    (φ : Semiformulaᵢ L ξ n) → C n φ
  | rel r v => hRel r v
  |       ⊥ => hFalsum
  |   φ ⋏ ψ => hAnd φ ψ (rec' hRel hFalsum hAnd hOr hImp hAll hExs φ)
      (rec' hRel hFalsum hAnd hOr hImp hAll hExs ψ)
  |   φ ⋎ ψ => hOr φ ψ (rec' hRel hFalsum hAnd hOr hImp hAll hExs φ)
      (rec' hRel hFalsum hAnd hOr hImp hAll hExs ψ)
  |   φ 🡒 ψ => hImp φ ψ (rec' hRel hFalsum hAnd hOr hImp hAll hExs φ)
      (rec' hRel hFalsum hAnd hOr hImp hAll hExs ψ)
  |    ∀¹ φ => hAll φ (rec' hRel hFalsum hAnd hOr hImp hAll hExs φ)
  |    ∃¹ φ => hExs φ (rec' hRel hFalsum hAnd hOr hImp hAll hExs φ)

section Decidable

variable [L.DecidableEq] [DecidableEq ξ]

def hasDecEq {n} : (φ ψ : Semiformulaᵢ L ξ n) → Decidable (φ = ψ)
  | ⊥, ψ => by cases ψ using cases' <;>
      { simp only [reduceCtorEq]; try { exact isFalse not_false }; try { exact isTrue trivial } }
  | rel r v, ψ => by
      cases ψ using cases' <;> try { simpa using isFalse not_false }
      case hRel k₁ k₂ r₂ v₂ =>
        by_cases e : k₁ = k₂
        · rcases e with rfl
          exact match decEq r r₂ with
          | isTrue h  => by simpa [h] using Matrix.decVec _ _ (fun i => decEq (v i) (v₂ i))
          | isFalse h => isFalse (by simp [h])
        · exact isFalse (by simp [e])
  | φ ⋏ ψ, χ => by
      cases χ using cases' <;> try { simpa using isFalse not_false }
      case hAnd φ' ψ' =>
        exact match hasDecEq φ φ' with
        | isTrue hp =>
          match hasDecEq ψ ψ' with
          | isTrue hq  => isTrue (hp ▸ hq ▸ rfl)
          | isFalse hq => isFalse (by simp [hp, hq])
        | isFalse hp => isFalse (by simp [hp])
  | φ ⋎ ψ, χ => by
      cases χ using cases' <;> try { simpa using isFalse not_false }
      case hOr φ' ψ' =>
        exact match hasDecEq φ φ' with
        | isTrue hp =>
          match hasDecEq ψ ψ' with
          | isTrue hq  => isTrue (hp ▸ hq ▸ rfl)
          | isFalse hq => isFalse (by simp [hp, hq])
        | isFalse hp => isFalse (by simp [hp])
  | φ 🡒 ψ, χ => by
      cases χ using cases' <;> try { simpa using isFalse not_false }
      case hImp φ' ψ' =>
        exact match hasDecEq φ φ' with
        | isTrue hp =>
          match hasDecEq ψ ψ' with
          | isTrue hq  => isTrue (hp ▸ hq ▸ rfl)
          | isFalse hq => isFalse (by simp [hp, hq])
        | isFalse hp => isFalse (by simp [hp])
  | ∀¹ φ, ψ => by
      cases ψ using cases' <;> try { simpa using isFalse not_false }
      case hAll φ' => simpa using hasDecEq φ φ'
  | ∃¹ φ, ψ => by
      cases ψ using cases' <;> try { simpa using isFalse not_false }
      case hExs φ' => simpa using hasDecEq φ φ'

instance : DecidableEq (Semiformulaᵢ L ξ n) := hasDecEq

end Decidable

end Semiformulaᵢ

/-! ## (Weak) Negative formula -/

namespace Semiformulaᵢ

inductive IsNegative : Semiformulaᵢ L ξ n → Prop
  | falsum : IsNegative ⊥
  | and {φ ψ} : IsNegative φ → IsNegative ψ → IsNegative (φ ⋏ ψ)
  | imply {φ ψ} : IsNegative ψ → IsNegative (φ 🡒 ψ)
  | all {φ} : IsNegative φ → IsNegative (∀¹ φ)

attribute [simp] IsNegative.falsum

namespace IsNegative

@[simp] lemma and_iff {φ ψ : Semiformulaᵢ L ξ n} :
    (φ ⋏ ψ).IsNegative ↔ φ.IsNegative ∧ ψ.IsNegative :=
  ⟨by rintro ⟨⟩; simp_all, by rintro ⟨hφ, hψ⟩; exact .and hφ hψ⟩

@[simp] lemma imp_iff {φ ψ : Semiformulaᵢ L ξ n} : (φ 🡒 ψ).IsNegative ↔ ψ.IsNegative :=
  ⟨by rintro ⟨⟩; simp_all, by rintro h; exact .imply h⟩

@[simp] lemma all_iff {φ : Semiformulaᵢ L ξ (n + 1)} : (∀¹ φ).IsNegative ↔ φ.IsNegative :=
  ⟨by rintro ⟨⟩; simp_all, by rintro h; exact .all h⟩

@[simp] lemma verum : (⊤ : Semiformulaᵢ L ξ n).IsNegative := by simp [verum_def]

@[simp] lemma not_or {φ ψ : Semiformulaᵢ L ξ n} : ¬(φ ⋎ ψ).IsNegative := by rintro ⟨⟩

@[simp] lemma not_exs {φ : Semiformulaᵢ L ξ (n + 1)} : ¬(∃¹ φ).IsNegative := by rintro ⟨⟩

@[simp] lemma not_rel {k} (r : L.Rel k) (v : Fin k → Semiterm L ξ n) : ¬(rel r v).IsNegative := by
  rintro ⟨⟩

@[simp] lemma neg (φ : Semiformulaᵢ L ξ n) : (∼φ).IsNegative := .imply .falsum

end IsNegative

end Semiformulaᵢ


end FFL.FirstOrder
end

section
/-! unit: Foundation.Vorspiel.Function (from Vendor/Foundation/Vorspiel/Function.lean) -/


section

namespace Function

variable {α : Type*} {β : Type*}

def funEqOn (φ : α → Prop) (f g : α → β) : Prop := ∀ a, φ a → f a = g a

lemma funEqOn.of_subset {φ ψ : α → Prop} {f g : α → β} (e : funEqOn φ f g)
    (h : ∀ a, ψ a → φ a) : funEqOn ψ f g :=
  by intro a ha; exact e a (h a ha)

end Function

end
end

section
/-! unit: Foundation.Syntax.Predicate.Rew (from Vendor/Foundation/Syntax/Predicate/Rew.lean) -/


/-!
# Rewriting

term/formula morphisms such as rewritings, substitutions, and embeddings are handled by the
structure `FFL.FirstOrder.Rew`.
- `FFL.FirstOrder.Rew.rewrite f` is a rewriting of the free variables occurring in a term by
  `f : ξ₁ → Semiterm L ξ₂ n`.
- `FFL.FirstOrder.Rew.subst v` is a substitution of the bounded variables occurring in a term by
  `v : Fin n → Semiterm L ξ n'`.
- `FFL.FirstOrder.Rew.bShift` is a transformation of the bounded variables occurring in a term by
  `#x ↦ #(Fin.succ x)`.
- `FFL.FirstOrder.Rew.shift` is a transformation of the free variables occurring in a term by
  `&x ↦ &(x + 1)`.
- `FFL.FirstOrder.Rew.emb` is a embedding of a term with no free variables.

Rewritings `FFL.FirstOrder.Rew` is naturally converted to formula rewritings by
`FFL.FirstOrder.Rew.hom`.

-/

section

namespace FFL

namespace FirstOrder

/--
A structure for maps which rewrite the semiterms occurring in a term.

toFun - A function from `Semiterm L ξ₁ n₁` to `Semiterm L ξ₂ n₂`.

func'' - A proof that `toFun` respects the function symbols of `L`.
-/
structure Rew (L : Language) (ξ₁ : Type*) (n₁ : ℕ) (ξ₂ : Type*) (n₂ : ℕ) where
  toFun : Semiterm L ξ₁ n₁ → Semiterm L ξ₂ n₂
  func'' {k : ℕ} (f : L.Func k) (v : Fin k → Semiterm L ξ₁ n₁) :
    toFun (Semiterm.func f v) = Semiterm.func f fun i ↦ toFun (v i)

abbrev SyntacticRew (L : Language) (n₁ n₂ : ℕ) := Rew L ℕ n₁ ℕ n₂

namespace Rew

open Semiterm
variable {L L' L₁ L₂ L₃ : Language} {ξ ξ' ξ₁ ξ₂ ξ₃ : Type*} {n n₁ n₂ n₃ : ℕ}
variable (ω : Rew L ξ₁ n₁ ξ₂ n₂)

instance : FunLike (Rew L ξ₁ n₁ ξ₂ n₂) (Semiterm L ξ₁ n₁) (Semiterm L ξ₂ n₂) where
  coe := fun f => f.toFun
  coe_injective := fun f g h => by rcases f; rcases g; simpa using h

instance : CoeFun (Rew L ξ₁ n₁ ξ₂ n₂) (fun _ => Semiterm L ξ₁ n₁ → Semiterm L ξ₂ n₂) :=
  DFunLike.toCoeFun

@[simp] protected lemma func {k} (f : L.Func k) (v : Fin k → Semiterm L ξ₁ n₁) :
    ω (func f v) = func f (ω ∘ v) := ω.func'' f v

lemma func' {k} (f : L.Func k) (v : Fin k → Semiterm L ξ₁ n₁) :
    ω (func f v) = func f fun i ↦ ω (v i) := ω.func'' f v

@[ext] lemma ext (ω₁ ω₂ : Rew L ξ₁ n₁ ξ₂ n₂) (hb : ∀ x, ω₁ #x = ω₂ #x) (hf : ∀ x, ω₁ &x = ω₂ &x) :
    ω₁ = ω₂ := by
  apply DFunLike.ext ω₁ ω₂; intro t
  induction t <;> simp [*, ω₁.func, ω₂.func, Function.comp_def]

lemma ext' {ω₁ ω₂ : Rew L ξ₁ n₁ ξ₂ n₂} (h : ω₁ = ω₂) (t) : ω₁ t = ω₂ t := by simp [h]

protected def id : Rew L ξ n ξ n where
  toFun := id
  func'' := fun _ _ => rfl

@[simp] lemma id_app (t : Semiterm L ξ n) : Rew.id t = t := rfl

protected def comp (ω₂ : Rew L ξ₂ n₂ ξ₃ n₃) (ω₁ : Rew L ξ₁ n₁ ξ₂ n₂) : Rew L ξ₁ n₁ ξ₃ n₃ where
  toFun := fun t => ω₂ (ω₁ t)
  func'' := fun f v => by simp; rfl

lemma comp_app (ω₂ : Rew L ξ₂ n₂ ξ₃ n₃) (ω₁ : Rew L ξ₁ n₁ ξ₂ n₂) (t : Semiterm L ξ₁ n₁) :
    (ω₂.comp ω₁) t = ω₂ (ω₁ t) := rfl

@[simp] lemma id_comp (ω : Rew L ξ₁ n₁ ξ₂ n₂) : Rew.id.comp ω = ω := by ext <;> simp [comp_app]

@[simp] lemma comp_id (ω : Rew L ξ₁ n₁ ξ₂ n₂) : ω.comp Rew.id = ω := by ext <;> simp [comp_app]

def bindAux (b : Fin n₁ → Semiterm L ξ₂ n₂) (e : ξ₁ → Semiterm L ξ₂ n₂) :
    Semiterm L ξ₁ n₁ → Semiterm L ξ₂ n₂
  |       #x => b x
  |       &x => e x
  | func f v => func f (fun i => bindAux b e (v i))

/-- `FFL.FirstOrder.Rew.bind f` is a substitution of the bound variables occurring in a term by
`b : Fin n₁ → Semiterm L ξ₂ n₂`, and the free variables occurring in a term by
`e : ξ₁ → Semiterm L ξ₂ n₂`. -/
def bind (b : Fin n₁ → Semiterm L ξ₂ n₂) (e : ξ₁ → Semiterm L ξ₂ n₂) : Rew L ξ₁ n₁ ξ₂ n₂ where
  toFun := bindAux b e
  func'' := fun _ _ => rfl

/-- `FFL.FirstOrder.Rew.rewrite f` is a substitution of the free variables occurring in a term by
`f : ξ₁ → Semiterm L ξ₂ n`. -/
def rewrite (f : ξ₁ → Semiterm L ξ₂ n) : Rew L ξ₁ n ξ₂ n := bind Semiterm.bvar f

/-- `FFL.FirstOrder.Rew.rewriteMap` f is a substitution of the free variables occurring in a term
by `e : ξ₁ → ξ₂`. -/
def rewriteMap (e : ξ₁ → ξ₂) : Rew L ξ₁ n ξ₂ n := rewrite (fun m => &(e m))

def map (b : Fin n₁ → Fin n₂) (e : ξ₁ → ξ₂) : Rew L ξ₁ n₁ ξ₂ n₂ :=
  bind (fun n => #(b n)) (fun m => &(e m))

/-- `FFL.FirstOrder.Rew.subst v` is a substitution of the bound variables occurring in a term by
`v : Fin n → Semiterm L ξ n'`. -/
def subst {n'} (v : Fin n → Semiterm L ξ n') : Rew L ξ n ξ n' :=
  bind v fvar

/-- `FFL.FirstOrder.Rew.emb` is a embedding of a term with no free variables. It can be thought of
as a cast from `Semiterm L Empty n` to `Semiterm L ξ n` for any type `ξ`. -/
def emb {o : Type*} [h : IsEmpty o] {ξ : Type*} {n} : Rew L o n ξ n := map id h.elim

abbrev embs {o : Type*} [IsEmpty o] {n} : Rew L o n ℕ n := emb

def empty {o : Type*} [h : IsEmpty o] {ξ : Type*} {n} : Rew L o 0 ξ n := map Fin.elim0 h.elim

/-- `FFL.FirstOrder.Rew.bShift` is a transformation of the bounded variables occurring in a term by
`#x ↦ #(Fin.succ x)`. -/
def bShift : Rew L ξ n ξ (n + 1) :=
  map Fin.succ id

def bShiftAdd (m : ℕ) : Rew L ξ n ξ (n + m) :=
  map (Fin.addNat · m) id

def cast {n n' : ℕ} (h : n = n') : Rew L ξ n ξ n' :=
  map (Fin.cast h) id

def castLE {n n' : ℕ} (h : n ≤ n') : Rew L ξ n ξ n' :=
  map (Fin.castLE h) id

/-- `FFL.FirstOrder.Rew.embSubsts v` is a substitution of the bound variables occurring in a term
with no free variables by `v : Fin n → Semiterm L ξ n'`.
This closely resembles `FFL.FirstOrder.Rew.subst`, however the term is required to have free
variables of type `Empty`. -/
def embSubsts {k : ℕ} (v : Fin k → Semiterm L ξ n) : Rew L Empty k ξ n := Rew.bind v Empty.elim

protected def q (ω : Rew L ξ₁ n₁ ξ₂ n₂) : Rew L ξ₁ (n₁ + 1) ξ₂ (n₂ + 1) :=
  bind (#0 :> bShift ∘ ω ∘ bvar) (bShift ∘ ω ∘ fvar)

lemma eq_id_of_eq {ω : Rew L ξ n ξ n} (hb : ∀ x, ω #x = #x) (he : ∀ x, ω &x = &x) (t) :
    ω t = t := by
  have : ω = Rew.id := by ext <;> simp [*]
  simp [this]

def qpow (ω : Rew L ξ₁ n₁ ξ₂ n₂) : (k : ℕ) → Rew L ξ₁ (n₁ + k) ξ₂ (n₂ + k)
  |     0 => ω
  | k + 1 => (ω.qpow k).q

@[simp] lemma qpow_zero (ω : Rew L ξ₁ n₁ ξ₂ n₂) : qpow ω 0 = ω := rfl

@[simp] lemma qpow_succ (ω : Rew L ξ₁ n₁ ξ₂ n₂) (k : ℕ) : qpow ω (k + 1) = (ω.qpow k).q := rfl

section bind

variable (b : Fin n₁ → Semiterm L ξ₂ n₂) (e : ξ₁ → Semiterm L ξ₂ n₂)

@[simp] lemma bind_fvar (m : ξ₁) : bind b e (&m : Semiterm L ξ₁ n₁) = e m := rfl

@[simp] lemma bind_bvar (n : Fin n₁) : bind b e (#n : Semiterm L ξ₁ n₁) = b n := rfl

lemma eq_bind (ω : Rew L ξ₁ n₁ ξ₂ n₂) : ω = bind (ω ∘ bvar) (ω ∘ fvar) := by
  ext t; induction t
  · simp
  · simp [*]

@[simp] lemma bind_eq_id_of_zero (f : Fin 0 → Semiterm L ξ₂ 0) : bind f fvar = Rew.id := by
  ext x <;> simp only [bind_bvar, bind_fvar, id_app]; exact Fin.elim0 x

end bind

section map

variable (b : Fin n₁ → Fin n₂) (e : ξ₁ → ξ₂)

@[simp] lemma map_fvar (m : ξ₁) : map b e (&m : Semiterm L ξ₁ n₁) = &(e m) := rfl

@[simp] lemma map_bvar (n : Fin n₁) : map b e (#n : Semiterm L ξ₁ n₁) = #(b n) := rfl

@[simp] lemma map_id : map (L := L) (id : Fin n → Fin n) (id : ξ → ξ) = Rew.id := by ext <;> simp

lemma map_inj {b : Fin n₁ → Fin n₂} {e : ξ₁ → ξ₂} (hb : Function.Injective b)
    (he : Function.Injective e) :
    Function.Injective <| map (L := L) b e
  |                    #x,                    #y => by simpa using @hb _ _
  |                    #x,                    &y => by simp
  |                    #x,              func f w => by simp [Rew.func]
  |                    &x,                    #y => by simp
  |                    &x,                    &y => by simpa using @he _ _
  |                    &x,              func f w => by simp [Rew.func]
  |              func f v,                    #y => by simp [Rew.func]
  |              func f v,                    &y => by simp [Rew.func]
  | func (arity := k) f v, func (arity := l) g w => fun h ↦ by
    have : k = l := by simp [Rew.func] at h; simp_all
    rcases this
    have : f = g := by simp [Rew.func] at h; simp_all
    rcases this
    have : v = w := by
      have : (fun i ↦ (map b e) (v i)) = (fun i ↦ (map b e) (w i)) := by
        simpa [Rew.func, Function.comp_def] using h
      funext i; exact map_inj hb he (congrFun this i)
    simp_all

end map

section rewrite

variable (f : ξ₁ → Semiterm L ξ₂ n)

@[simp] lemma rewrite_fvar (x : ξ₁) : rewrite f &x = f x := rfl

@[simp] lemma rewrite_bvar (x : Fin n) : rewrite f (#x : Semiterm L ξ₁ n) = #x := rfl

lemma rewrite_comp_rewrite (v : ξ₂ → Semiterm L ξ₃ n) (w : ξ₁ → Semiterm L ξ₂ n) :
    (rewrite v).comp (rewrite w) = rewrite (rewrite v ∘ w) := by
  ext <;> simp [comp_app]

@[simp] lemma rewrite_eq_id : (rewrite Semiterm.fvar : Rew L ξ n ξ n) = Rew.id := by ext <;> simp

end rewrite

section rewriteMap

variable (e : ξ₁ → ξ₂)

@[simp] lemma rewriteMap_fvar (x : ξ₁) : rewriteMap e (&x : Semiterm L ξ₁ n) = &(e x) := rfl

@[simp] lemma rewriteMap_bvar (x : Fin n) : rewriteMap e (#x : Semiterm L ξ₁ n) = #x := rfl

@[simp] lemma rewriteMap_id : rewriteMap (L := L) (n := n) (id : ξ → ξ) = Rew.id := by ext <;> simp

lemma eq_rewriteMap_of_funEqOn_fv [DecidableEq ξ₁] (t : Semiterm L ξ₁ n₁)
    (f g : ξ₁ → Semiterm L ξ₂ n₂) (h : Function.funEqOn t.FVar? f g) :
    Rew.rewriteMap f t = Rew.rewriteMap g t := by
  induction t
  case bvar => simp
  case fvar x => simpa using h x (by simp)
  case func f v ih =>
    simp only [Rew.func, func.injEq, heq_eq_eq, true_and]
    funext i
    exact ih i (fun x hx ↦ h x (by simpa [Semiterm.fvar?_func] using ⟨i, hx⟩))

end rewriteMap

section emb

variable {o : Type*} [IsEmpty o]

@[simp] lemma emb_bvar (x : Fin n) : emb (ξ := ξ) (#x : Semiterm L o n) = #x := rfl

@[simp] lemma emb_eq_id : (emb : Rew L o n o n) = Rew.id := by
  ext x <;> simp only [emb_bvar, id_app]; exact isEmptyElim x

lemma eq_empty [h : IsEmpty ξ₁] (ω : Rew L ξ₁ 0 ξ₂ n) :
  ω = empty := by ext x; { exact x.elim0 }; { exact h.elim' x }

end emb

section bShift

@[simp] lemma bShift_bvar (x : Fin n) : bShift (#x : Semiterm L ξ n) = #(Fin.succ x) := rfl

@[simp] lemma bShift_fvar (x : ξ) : bShift (&x : Semiterm L ξ n) = &x := rfl

@[simp] lemma bShift_ne_zero (t : Semiterm L ξ n) : bShift t ≠ #0 := by
  cases t <;> simp [Rew.func, Fin.succ_ne_zero]

@[simp] lemma bShift_positive (t : Semiterm L ξ n) : (bShift t).Positive := by
  induction t <;> simp [Rew.func, *]

lemma positive_iff {t : Semiterm L ξ (n + 1)} : t.Positive ↔ ∃ t', t = bShift t' :=
  ⟨by induction t
      case bvar x =>
        simp only [Positive.bvar]
        intro hx; exact ⟨#(x.pred (Fin.pos_iff_ne_zero.mp hx)), by simp⟩
      case fvar x => simpa using ⟨&x, by simp⟩
      case func k f v ih =>
        simp only [Positive.func]
        intro h
        have : ∀ i, ∃ t', v i = bShift t' := fun i => ih i (h i)
        choose w hw using this
        exact ⟨func f w, by
          simp only [Rew.func, func.injEq, heq_eq_eq, true_and]; funext i; exact hw i⟩,
   by rintro ⟨t', rfl⟩; simp⟩

@[simp] lemma leftConcat_bShift_comp_bvar :
    (#0 :> bShift ∘ bvar : Fin (n + 1) → Semiterm L ξ (n + 1)) = bvar :=
  funext (Fin.cases (by simp) (by simp))

@[simp] lemma bShift_comp_fvar :
    (bShift ∘ fvar : ξ → Semiterm L ξ (n + 1)) = fvar :=
  funext (by simp)

end bShift

section bShiftAdd

@[simp] lemma bShiftAdd_bvar (m) (x : Fin n) :
    bShiftAdd m (#x : Semiterm L ξ n) = #(Fin.addNat x m) := rfl

@[simp] lemma bShiftAdd_fvar (m) (x : ξ) : bShiftAdd m (&x : Semiterm L ξ n) = &x := rfl

end bShiftAdd

section subst

variable {n'} (w : Fin n → Semiterm L ξ n')

@[simp] lemma subst_bvar (x : Fin n) : subst w #x = w x := by
  simp [subst]

@[simp] lemma subst_fvar (x : ξ) : subst w &x = &x := by
  simp [subst]

@[simp] lemma subst_zero (w : Fin 0 → Term L ξ) : subst w = Rew.id := by
  ext x
  · exact Fin.elim0 x
  · simp

lemma subst_comp_subst {l k : ℕ} (v : Fin l → Semiterm L ξ k) (w : Fin k → Semiterm L ξ n) :
    (subst w).comp (subst v) = subst (subst w ∘ v) := by
  ext <;> simp [comp_app]

@[simp] lemma subst_eq_id : (subst Semiterm.bvar : Rew L ξ n ξ n) = Rew.id := by ext <;> simp

end subst

section cast

variable {n'} (h : n = n')

@[simp] lemma cast_bvar (x : Fin n) : cast h (#x : Semiterm L ξ n) = #(Fin.cast h x) := rfl

@[simp] lemma cast_fvar (x : ξ) : cast h (&x : Semiterm L ξ n) = &x := rfl

@[simp] lemma cast_eq_id {h} : (cast h : Rew L ξ n ξ n) = Rew.id := by ext <;> simp

end cast

section castLE

@[simp] lemma castLe_bvar {n'} (h : n ≤ n') (x : Fin n) :
    castLE h (#x : Semiterm L ξ n) = #(Fin.castLE h x) := rfl

@[simp] lemma castLe_fvar {n'} (h : n ≤ n') (x : ξ) : castLE h (&x : Semiterm L ξ n) = &x := rfl

@[simp] lemma castLe_eq_id {h} : (castLE h : Rew L ξ n ξ n) = Rew.id := by ext <;> simp

@[simp] lemma castLE_comp {h₁ : n₁ ≤ n₂} {h₂ : n₂ ≤ n₃} :
    (castLE h₂).comp (castLE h₁) = (castLE (h₁.trans h₂) : Rew L ξ n₁ ξ n₃) := by
  ext x <;> simp [comp_app]

end castLE

section embSubsts

variable {k} (w : Fin k → Semiterm L ξ n)

@[simp] lemma embSubsts_bvar (x : Fin k) : embSubsts w #x = w x := by
  simp [embSubsts]

@[simp] lemma embSubsts_zero (w : Fin 0 → Term L ξ) : embSubsts w = Rew.emb := by
  ext x
  · exact Fin.elim0 x
  · exact Empty.elim x

lemma subst_comp_embSubsts {l : ℕ} (v : Fin l → Semiterm L ξ k) (w : Fin k → Semiterm L ξ n) :
    (subst w).comp (embSubsts v) = embSubsts (subst w ∘ v) := by
  ext x
  · simp [comp_app]
  · exact Empty.elim x

@[simp] lemma embSubsts_eq_id : (embSubsts Semiterm.bvar : Rew L Empty n ξ n) = Rew.emb := by
  ext x <;> try simp
  · exact Empty.elim x

end embSubsts

section ψ

variable (ω : Rew L ξ₁ n₁ ξ₂ n₂)

@[simp] lemma q_bvar_zero : ω.q #0 = #0 := by simp [Rew.q]

@[simp] lemma q_bvar_succ (i : Fin n₁) : ω.q #(i.succ) = bShift (ω #i) := by simp [Rew.q]

@[simp] lemma q_fvar (x : ξ₁) : ω.q &x = bShift (ω &x) := by simp [Rew.q]

@[simp] lemma q_comp_bShift : ω.q.comp bShift = bShift.comp ω := by
  ext x <;> simp [comp_app]

@[simp] lemma q_comp_bShift_app (t : Semiterm L ξ₁ n₁) : ω.q (bShift t) = bShift (ω t) := by
  have := ext' (ω.q_comp_bShift) t; simpa only [comp_app] using this

@[simp] lemma q_id : (Rew.id : Rew L ξ n ξ n).q = Rew.id := by
  ext x
  · cases x using Fin.cases <;> simp
  · simp

@[simp] lemma q_eq_zero_iff {t : Semiterm L ξ₁ (n₁ + 1)} : ω.q t = #0 ↔ t = #0 := by
  cases t
  case bvar i =>
    cases i using Fin.cases <;> simp [Fin.succ_ne_zero]
  · simp
  · simp [Rew.func]

@[simp] lemma q_positive_iff {t : Semiterm L ξ₁ (n₁ + 1)} : (ω.q t).Positive ↔ t.Positive := by
  induction t
  case bvar x =>
    cases x using Fin.cases <;> simp
  · simp
  · simp [Rew.func, *]

@[simp] lemma qpow_id {k} : (Rew.id : Rew L ξ n ξ n).qpow k = Rew.id := by induction k <;> simp [*]

lemma q_comp (ω₂ : Rew L ξ₂ n₂ ξ₃ n₃) (ω₁ : Rew L ξ₁ n₁ ξ₂ n₂) :
    (Rew.comp ω₂ ω₁).q = ω₂.q.comp ω₁.q := by
  ext x
  · cases x using Fin.cases <;> simp [comp_app]
  · simp [comp_app]

lemma qpow_comp (k) (ω₂ : Rew L ξ₂ n₂ ξ₃ n₃) (ω₁ : Rew L ξ₁ n₁ ξ₂ n₂) :
    (Rew.comp ω₂ ω₁).qpow k = (ω₂.qpow k).comp (ω₁.qpow k) := by
  induction k <;> simp [*, q_comp]

lemma q_bind (b : Fin n₁ → Semiterm L ξ₂ n₂) (e : ξ₁ → Semiterm L ξ₂ n₂) :
    (bind b e).q = bind (#0 :> bShift ∘ b) (bShift ∘ e) := by
  ext x
  · cases x using Fin.cases <;> simp
  · simp

lemma q_map (b : Fin n₁ → Fin n₂) (e : ξ₁ → ξ₂) :
    (map (L := L) b e).q = map (0 :> Fin.succ ∘ b) e := by
  ext x
  · cases x using Fin.cases <;> simp
  · simp

lemma q_rewrite (f : ξ₁ → Semiterm L ξ₂ n) :
    (rewrite f).q = rewrite (bShift ∘ f) := by
  ext x
  · cases x using Fin.cases <;> simp
  · simp

@[simp] lemma q_rewriteMap (e : ξ₁ → ξ₂) :
    (rewriteMap (L := L) (n := n) e).q = rewriteMap e := by
  ext x
  · cases x using Fin.cases <;> simp
  · simp

@[simp] lemma q_emb {o : Type*} [e : IsEmpty o] {n} :
    (emb (L := L) (o := o) (ξ := ξ₂) (n := n)).q = emb := by
  ext x
  · cases x using Fin.cases <;> simp
  · exact e.elim x

@[simp] lemma qpow_emb {o : Type*} [e : IsEmpty o] {n k} :
    (emb (L := L) (o := o) (ξ := ξ₂) (n := n)).qpow k = emb := by induction k <;> simp [*]

@[simp] lemma q_cast {n n'} (h : n = n') :
    (cast h : Rew L ξ n ξ n').q = cast (congrFun (congrArg HAdd.hAdd h) 1) := by
  ext x <;> simp; cases x using Fin.cases <;> simp

@[simp] lemma q_castLE {n n'} (h : n ≤ n') :
    (castLE h : Rew L ξ n ξ n').q = castLE (Nat.add_le_add_right h 1) := by
  ext x <;> simp; cases x using Fin.cases <;> simp

@[simp] lemma qpow_castLE {n n'} (h : n ≤ n') {k} :
    (castLE h : Rew L ξ n ξ n').qpow k = castLE (Nat.add_le_add_right h k) := by
  induction k <;> simp [*]

lemma q_subst {n'} (w : Fin n → Semiterm L ξ n') :
    (subst w).q = subst (#0 :> bShift ∘ w) := by
  ext x; { cases x using Fin.cases <;> simp }; { simp }

lemma q_embSubsts {k} (w : Fin k → Semiterm L ξ n) :
    (embSubsts w).q = embSubsts (#0 :> bShift ∘ w) := by
  ext x; { cases x using Fin.cases <;> simp }; { simpa using Empty.elim x }

end ψ

section Syntactic

/-
  #0 #1 ... #(n - 1) &0 &1 ...
   ↓shift
  #0 #1 ... #(n - 1) &1 &2 &3 ...
-/

/-- `FFL.FirstOrder.Rew.shift` is a transformation of the free variables occurring in the term by
`&x ↦ &(x + 1)`. -/
def shift : SyntacticRew L n n := map id Nat.succ

/-
  #0 #1 ... #(n - 1) #n &0 &1 ...
   ↓free           ↑fix
  #0 #1 ... #(n - 1) &0 &1 &2 ...
 -/

def free : SyntacticRew L (n + 1) n := bind (bvar <: &0) (fun m => &(Nat.succ m))

def fix : SyntacticRew L n (n + 1) := bind (fun x => #(Fin.castSucc x)) (#(Fin.last n) :>ₙ fvar)

abbrev rewrite1 (t : SyntacticSemiterm L n) : SyntacticRew L n n := bind Semiterm.bvar (t :>ₙ fvar)

section shift

@[simp] lemma shift_bvar (x : Fin n) : shift (#x : SyntacticSemiterm L n) = #x := rfl

@[simp] lemma shift_fvar (x : ℕ) : shift (&x : SyntacticSemiterm L n) = &(x + 1) := rfl

lemma shift_func {k} (f : L.Func k) (v : Fin k → SyntacticSemiterm L n) :
    shift (func f v) = func f (fun i => shift (v i)) := rfl

lemma shift_Injective : Function.Injective (@shift L n) :=
  Function.LeftInverse.injective (g := map id Nat.pred)
    (by intros φ; simp only [← comp_app]; apply eq_id_of_eq <;> simp [comp_app])

end shift

section free

@[simp] lemma free_bvar_castSucc (x : Fin n) :
    free (#(Fin.castSucc x) : SyntacticSemiterm L (n + 1)) = #x := by simp [free]

@[simp] lemma free_bvar_castSucc_zero : free (#0 : SyntacticSemiterm L (n + 1 + 1)) = #0 :=
  free_bvar_castSucc 0

@[simp] lemma free_bvar_last : free (#(Fin.last n) : SyntacticSemiterm L (n + 1)) = &0 := by
  simp [free]

@[simp] lemma free_bvar_last_zero : free (#0 : SyntacticSemiterm L 1) = &0 := free_bvar_last

@[simp] lemma free_fvar (x : ℕ) : free (&x : SyntacticSemiterm L (n + 1)) = &(x + 1) := by
  simp [free]

end free

section fix

@[simp] lemma fix_bvar (x : Fin n) : fix (#x : SyntacticSemiterm L n) = #(Fin.castSucc x) := by
  simp [fix]

@[simp] lemma fix_fvar_zero : fix (&0 : SyntacticSemiterm L n) = #(Fin.last n) := by simp [fix]

@[simp] lemma fix_fvar_succ (x : ℕ) : fix (&(x + 1) : SyntacticSemiterm L n) = &x := by simp [fix]

end fix

@[simp] lemma free_comp_fix : (free (L := L) (n := n)).comp fix = Rew.id := by
  ext x
  · simp [comp_app]
  · simp [comp_app]
    cases x <;> simp

@[simp] lemma fix_comp_free : (fix (L := L) (n := n)).comp free = Rew.id := by
  ext x
  · simp [comp_app]
    cases x using Fin.lastCases <;> simp
  · simp [comp_app]

@[simp] lemma bShift_free_eq_shift : (free (L := L) (n := 0)).comp bShift = shift := by
  ext x
  · exact Fin.elim0 x
  · simp [comp_app]

lemma bShift_comp_subst (v : Fin n₁ → Semiterm L ξ₂ n₂) :
    bShift.comp (subst v) = subst (bShift ∘ v) := by ext x <;> simp [comp_app]

lemma shift_comp_subst (v : Fin n₁ → SyntacticSemiterm L n₂) :
    shift.comp (subst v) = (subst (shift ∘ v)).comp shift := by ext x <;> simp [comp_app]

lemma shift_comp_subst1 (t : SyntacticSemiterm L n₂) :
    shift.comp (subst ![t]) = (subst ![shift t]).comp shift := by ext x <;> simp [comp_app]

@[simp] lemma rewrite_comp_emb {o : Type*} [e : IsEmpty o] (f : ξ₂ → Semiterm L ξ₃ n) :
    (rewrite f).comp emb = (emb : Rew L o n ξ₃ n) := by
  ext x
  · simp [comp_app]
  · exact IsEmpty.elim e x

@[simp] lemma shift_comp_emb {o : Type*} [e : IsEmpty o] :
    shift.comp emb = (emb : Rew L o n ℕ n) := by
  ext x
  · simp [comp_app]
  · exact IsEmpty.elim e x

@[simp] lemma comp_emb_eq_emb {o : Type*} [e : IsEmpty o] {ω : Rew L ξ₁ 0 ξ₂ 0} :
    ω.comp emb = (emb : Rew L o 0 ξ₂ 0) := by
  ext x
  · exact Fin.elim0 x
  · exact IsEmpty.elim e x

lemma rewrite_comp_free_eq_subst (t : SyntacticTerm L) :
    (rewrite (t :>ₙ Semiterm.fvar)).comp free = subst ![t] := by ext x <;> simp [comp_app]

lemma rewrite_comp_shift_eq_id (t : SyntacticTerm L) :
    (rewrite (t :>ₙ Semiterm.fvar)).comp shift = Rew.id := by ext x <;> simp [comp_app]

@[simp] lemma subst_mbar_zero_comp_shift_eq_free :
    (subst (L := L) ![&0]).comp shift = free := by ext x <;> simp [comp_app]

@[simp] lemma subst_comp_bShift_eq_id (v : Fin 1 → Semiterm L ξ 0) :
    (subst (L := L) v).comp bShift = Rew.id := by
  ext x
  · exact Fin.elim0 x
  · simp [comp_app]

lemma free_comp_subst_eq_subst_comp_shift {n'} (w : Fin n' → SyntacticSemiterm L (n + 1)) :
    free.comp (subst w) = (subst (free ∘ w)).comp shift := by
  ext x <;> simp [comp_app]

@[simp] lemma rewriteMap_comp_rewriteMap (f : ξ₁ → ξ₂) (g : ξ₂ → ξ₃) :
    (rewriteMap (L := L) (n := n) g).comp (rewriteMap f) = rewriteMap (g ∘ f) := by
  ext x <;> simp [comp_app]

@[simp] lemma fix_free_app (t : SyntacticSemiterm L (n + 1)) : fix (free t) = t := by
  simp [←comp_app]

@[simp] lemma free_fix_app (t : SyntacticSemiterm L n) : free (fix t) = t := by simp [←comp_app]

@[simp] lemma free_bShift_app (t : SyntacticSemiterm L 0) : free (bShift t) = shift t := by
  simp [←comp_app]

@[simp] lemma subst_bShift_app (v : Fin 1 → Semiterm L ξ 0) {t : Semiterm L ξ 0} :
    subst v (bShift t) = t := by simp [←comp_app]

lemma rewrite_comp_fix_eq_subst (t) :
    ((rewrite (t :>ₙ (&·))).comp free : SyntacticRew L 1 0) = subst ![t] := by
  ext x <;> simp [comp_app]

lemma bShift_eq_rewrite :
    (Rew.bShift : SyntacticRew L 0 1) = Rew.subst ![] := by
  ext x
  · exact x.elim0
  · simp

section ψ

variable (ω : SyntacticRew L n₁ n₂)

@[simp] lemma q_shift : (shift (L := L) (n := n)).q = shift := by
  ext x
  · cases x using Fin.cases <;> simp
  · simp

@[simp] lemma q_free : (free (L := L) (n := n)).q = free := by
  ext x
  · cases x using Fin.cases with
    | zero => simp
    | succ x =>
      simp
      cases x using Fin.lastCases <;> simp [-Fin.castSucc_succ, Fin.succ_castSucc]
  · simp

@[simp] lemma q_fix : (fix (L := L) (n := n)).q = fix := by
  ext x
  · cases x using Fin.cases <;> simp [-Fin.castSucc_succ, Fin.succ_castSucc]
  · cases x <;> simp

--@[simp] lemma qpow_fix (k : ℕ) : (fix (L := L) (n := n)).qpow k = fix := by

end ψ

def fixitr (n : ℕ) : (m : ℕ) → SyntacticRew L n (n + m)
  |     0 => Rew.id
  | m + 1 => Rew.fix.comp (fixitr n m)

@[simp] lemma fixitr_zero :
    fixitr (L := L) n 0 = Rew.id := by simp [fixitr]

lemma fixitr_succ (m) :
    fixitr (L := L) n (m + 1) = Rew.fix.comp (fixitr n m) := by
  simp [fixitr]

@[simp] lemma fixitr_bvar (n m) (x : Fin n) :
    fixitr n m (#x : SyntacticSemiterm L n) = #(x.castAdd m) := by
  induction m
  · simp [*]
  case succ m ih =>
    rw [fixitr_succ, comp_app, ih]; simp [Fin.castSucc_castAdd]

lemma fixitr_fvar (n m) (x : ℕ) :
    fixitr n m (&x : SyntacticSemiterm L n) =
      if h : x < m then #(Fin.natAdd n ⟨x, h⟩) else &(x - m) := by
  induction m
  · simp [*]
  case succ m ih =>
    suffices fix (fixitr n m &x) = if h : x < m + 1 then #⟨n + x, _⟩ else &(x - (m + 1)) from
      Eq.trans (comp_app _ _ _) this
    simp only [ih, Fin.natAdd_mk]
    by_cases hx : x < m
    · simp [hx, Nat.lt_add_right 1 hx]
    by_cases hx2 : x < m + 1
    · have : x = m := Nat.le_antisymm (by { simpa [Nat.lt_succ_iff] using hx2 }) (by simpa using hx)
      aesop
    · simp [hx, hx2]
      have : x - m = x - (m + 1) + 1 := by omega
      simp [this]

end Syntactic

lemma subst_bv {m : ℕ} (t : Semiterm L ξ n) (v : Fin n → Semiterm L ξ m) :
    (Rew.subst v t).bv = t.bv.biUnion (fun i ↦ (v i).bv) := by
  induction t <;> simp [Rew.func, Semiterm.bv_func, Finset.biUnion_biUnion, *]

@[simp] lemma subst_positive {m : ℕ} (t : Semiterm L ξ n) (v : Fin n → Semiterm L ξ (m + 1)) :
    (Rew.subst v t).Positive ↔ ∀ i ∈ t.bv, (v i).Positive := by
  simpa [Semiterm.Positive, subst_bv]
    using ⟨fun H i hi x hx ↦ H x i hi hx, fun H x i hi hx ↦ H i hi x hx⟩

lemma embSubsts_bv {m : ℕ} (t : ClosedSemiterm L n) (v : Fin n → Semiterm L ξ m) :
    (Rew.embSubsts v t).bv = t.bv.biUnion (fun i ↦ (v i).bv) := by
  induction t
  · simp
  · contradiction
  · simp [Rew.func, Semiterm.bv_func, Finset.biUnion_biUnion, *]

@[simp] lemma embSubsts_positive {m : ℕ} (t : ClosedSemiterm L n)
    (v : Fin n → Semiterm L ξ (m + 1)) :
    (Rew.embSubsts v t).Positive ↔ ∀ i ∈ t.bv, (v i).Positive := by
  simpa [Semiterm.Positive, embSubsts_bv]
    using ⟨fun H i hi x hx ↦ H x i hi hx, fun H x i hi hx ↦ H i hi x hx⟩

@[simp] lemma bshift_positive (t : Semiterm L ξ n) : Positive (Rew.bShift t) := by
  induction t <;> simp

lemma emb_comp_bShift_comm {o : Type*} [IsEmpty o] :
    Rew.bShift.comp (Rew.emb : Rew L o n ξ n) = Rew.emb.comp Rew.bShift := by
  ext x
  · simp [comp_app]
  · exact IsEmpty.elim (by assumption) x

lemma emb_bShift_term {o : Type*} [IsEmpty o] (t : Semiterm L o n) :
    Rew.bShift (Rew.emb t : Semiterm L ξ n) = Rew.emb (Rew.bShift t) := by
  simp [←comp_app, emb_comp_bShift_comm]

end Rew

/-! ### Rewriting system of terms -/

namespace Semiterm

variable {L L' L₁ L₂ L₃ : Language} {ξ ξ' ξ₁ ξ₂ ξ₃ : Type*} {n n₁ n₂ n₃ : ℕ}

instance : Coe (ClosedSemiterm L n) (SyntacticSemiterm L n) := ⟨Rew.emb⟩

@[simp] lemma freeVariables_emb {ο : Type*} [IsEmpty ο] [DecidableEq ξ] {t : Semiterm L ο n} :
    (Rew.emb t : Semiterm L ξ n).freeVariables = ∅ := by
  induction t
  case bvar => simp
  case fvar x => exact IsEmpty.elim inferInstance x
  case func k f v ih =>
    ext x; simp [Rew.func, freeVariables_func, ih]

lemma rew_eq_of_funEqOn [DecidableEq ξ₁] (ω₁ ω₂ : Rew L ξ₁ n₁ ξ₂ n₂) (t : Semiterm L ξ₁ n₁)
  (hb : ∀ x, ω₁ #x = ω₂ #x)
  (he : Function.funEqOn t.FVar? (ω₁ ∘ Semiterm.fvar) (ω₂ ∘ Semiterm.fvar)) :
    ω₁ t = ω₂ t := by
  induction t
  case bvar => simp [hb]
  case fvar => simpa [FVar?, Function.funEqOn] using he
  case func k f v ih =>
    simp only [Rew.func, func.injEq, heq_eq_eq, true_and]
    funext i
    exact ih i (he.of_subset <| by intro x hx; simpa using ⟨i, hx⟩)

section lMap

variable (Φ : L₁ →ᵥ L₂)
open Rew

lemma lMap_bind (b : Fin n₁ → Semiterm L₁ ξ₂ n₂) (e : ξ₁ → Semiterm L₁ ξ₂ n₂) (t) :
    lMap Φ (bind b e t) = bind (lMap Φ ∘ b) (lMap Φ ∘ e) (t.lMap Φ) := by
  induction t <;> simp [*, -lMap_func, lMap_func', -Rew.func, Rew.func']

lemma lMap_map (b : Fin n₁ → Fin n₂) (e : ξ₁ → ξ₂) (t) :
    (map b e t).lMap Φ = map b e (t.lMap Φ) := by
  simp [map, lMap_bind, Function.comp_def]

lemma lMap_bShift (t : Semiterm L₁ ξ₁ n) : (bShift t).lMap Φ = bShift (t.lMap Φ) := by
  simp [bShift, lMap_map]

lemma lMap_shift (t : SyntacticSemiterm L₁ n) : (shift t).lMap Φ = shift (t.lMap Φ) := by
  simp [shift, lMap_map]

lemma lMap_free (t : SyntacticSemiterm L₁ (n + 1)) : (free t).lMap Φ = free (t.lMap Φ) := by
  simp only [free, Nat.succ_eq_add_one, lMap_bind]
  congr; exact funext <| Fin.lastCases (by simp) (by simp)

lemma lMap_fix (t : SyntacticSemiterm L₁ n) : (fix t).lMap Φ = fix (t.lMap Φ) := by
  simp only [fix, lMap_bind]
  congr; funext x; cases x <;> simp

end lMap

lemma fvar?_rew [DecidableEq ξ₁] [DecidableEq ξ₂]
    {ω : Rew L ξ₁ n₁ ξ₂ n₂}
    {t : Semiterm L ξ₁ n₁} {x} :
    (ω t).FVar? x → (∃ i : Fin n₁, (ω #i).FVar? x) ∨ (∃ z : ξ₁, t.FVar? z ∧ (ω &z).FVar? x) := by
  induction t
  case bvar z =>
    intro h; left; exact ⟨z, h⟩
  case fvar z =>
    intro h; right; exact ⟨z, by simp [h]⟩
  case func k F v ih =>
    simp only [Rew.func, fvar?_func, forall_exists_index]
    intro i hx
    rcases ih i hx with (h | ⟨z, hi, hz⟩)
    · left; exact h
    · right; exact ⟨z, ⟨i, hi⟩, hz⟩

@[simp] lemma fvar?_bShift [DecidableEq ξ] {t : Semiterm L ξ n} {x} :
    (Rew.bShift t).FVar? x ↔ t.FVar? x := by
  induction t <;> simp [Rew.func, *]

def toEmpty [DecidableEq ξ] {n : ℕ} :
    (t : Semiterm L ξ n) → t.freeVariables = ∅ → ClosedSemiterm L n
  |       #x, _ => #x
  |       &x, h => by simp at h
  | func f v, h =>
    have : ∀ i, (v i).freeVariables = ∅ := by
      intro i; ext x
      have := by simpa using Eq.to_iff (congrFun (congrArg Membership.mem h) x)
      simpa using this i
    func f fun i ↦ toEmpty (v i) (this i)

@[simp] lemma emb_toEmpty [DecidableEq ξ] (t : Semiterm L ξ n) (ht : t.freeVariables = ∅) :
    Rew.emb (t.toEmpty ht) = t := by
  induction t <;> try simp [toEmpty, Rew.func, *, Function.comp_def]
  case fvar => simp at ht

@[simp] lemma toEmpty_emb [DecidableEq ξ] (t : ClosedSemiterm L n) :
    (Rew.emb t : Semiterm L ξ n).toEmpty (by simp) = t := by
  induction t <;> try simp [toEmpty, Rew.func, *]
  case fvar => contradiction

end Semiterm

/-! ### Rewriting system of formulae -/

/--
A typeclass for `Rew`s which additionally respect quantifiers.

`app` - A notion of application of `Rew`s to formulas.

`app_all` - Application preserves universal quantification.

`app_exs` - Application preserves existential quantification.
-/
class Rewriting (L : outParam Language) (ξ : outParam Type*) (F : ℕ → Type*) (ζ : Type*)
    (G : outParam (ℕ → Type*))
    [LCWQ F] [LCWQ G] where
  app {n₁ n₂} : Rew L ξ n₁ ζ n₂ → F n₁ →ˡᶜ G n₂
  app_all {n₁ n₂} (ω₁₂ : Rew L ξ n₁ ζ n₂) (φ) : app ω₁₂ (∀¹ φ) = ∀¹ (app ω₁₂.q φ)
  app_exs {n₁ n₂} (ω₁₂ : Rew L ξ n₁ ζ n₂) (φ) : app ω₁₂ (∃¹ φ) = ∃¹ (app ω₁₂.q φ)

abbrev SyntacticRewriting (L : outParam Language) (F : ℕ → Type*) (G : outParam (ℕ → Type*))
    [LCWQ F] [LCWQ G] :=
  Rewriting L ℕ F ℕ G

namespace Rewriting

variable {L : Language} {ξ ζ : Type*} {F G : ℕ → Type*} {n n₁ n₂ n₃ k : ℕ}
variable [LCWQ F] [LCWQ G] [Rewriting L ξ F ζ G]

attribute [simp] app_all app_exs

/-- Application of a `Rewriting` to a formula. -/
infixr:73 " ▹ " => app

lemma smul_ext' {ω₁ ω₂ : Rew L ξ n₁ ζ n₂} (h : ω₁ = ω₂) {φ : F n₁} : ω₁ ▹ φ = ω₂ ▹ φ := by rw [h]

@[simp] lemma smul_ball (ω : Rew L ξ n₁ ζ n₂) (φ ψ : F (n₁ + 1)) :
    ω ▹ (∀¹[φ] ψ) = ∀¹[ω.q ▹ φ] (ω.q ▹ ψ) := by simp [ball]

@[simp] lemma smul_bexs (ω : Rew L ξ n₁ ζ n₂) (φ ψ : F (n₁ + 1)) :
    ω ▹ (∃¹[φ] ψ) = ∃¹[ω.q ▹ φ] (ω.q ▹ ψ) := by simp [bexs]

@[simp] lemma smul_allItr (ω : Rew L ξ n₁ ζ n₂) (φ : F (n₁ + k)) :
    ω ▹ (∀¹^[k] φ) = ∀¹^[k] (ω.qpow k ▹ φ : G (n₂ + k)) := by
  induction k <;> simp [allItr_succ, *]

@[simp] lemma smul_exsItr (ω : Rew L ξ n₁ ζ n₂) (φ : F (n₁ + k)) :
    ω ▹ (∃¹^[k] φ) = ∃¹^[k] (ω.qpow k ▹ φ : G (n₂ + k)) := by
  induction k <;> simp [exsItr_succ, *]

@[simp] lemma smul_quant (ω : Rew L ξ n₁ ζ n₂) (Γ : Polarity) (φ : F (n₁ + 1)) :
    ω ▹ Γ.quant φ = Γ.quant (ω.q ▹ φ) := by
  rcases Γ <;> simp

@[simp] lemma smul_quantItr (ω : Rew L ξ n₁ ζ n₂) (Γ : Polarity) (φ : F (n₁ + k)) :
    ω ▹ Polarity.quantItr Γ k φ = Polarity.quantItr Γ k (ω.qpow k ▹ φ : G (n₂ + k)) := by
  induction k <;> simp [Polarity.quantItr_succ', *]

abbrev subst [Rewriting L ξ F ξ F] (φ : F n₁) (w : Fin n₁ → Semiterm L ξ n₂) : F n₂ :=
  Rew.subst w ▹ φ

/-- Applies the substitution `FFL.FirstOrder.Rew.subst w` to a formula. This substitutes the bound
variables occurring in the formula by `w : Fin n₁ → Semiterm L ξ n₂`. -/
infix:90 " ⇜ " => FFL.FirstOrder.Rewriting.subst

/-- Applies the substitution `FFL.FirstOrder.Rew.shift` to a formula. This substitutes each free
variable `&x` with `&(x + 1)`. -/
abbrev shift [Rewriting L ℕ F ℕ F] : F n →ˡᶜ F n := app Rew.shift

abbrev free [Rewriting L ℕ F ℕ F] : F (n + 1) →ˡᶜ F n := app Rew.free

abbrev fix [Rewriting L ℕ F ℕ F] : F n →ˡᶜ F (n + 1) := app Rew.fix

def shifts [Rewriting L ℕ F ℕ F] (Γ : Multiset (F n)) : Multiset (F n) := Γ.map Rewriting.shift

scoped[FFL.FirstOrder] postfix:max "⁺" => FirstOrder.Rewriting.shifts

@[simp] lemma shifts_empty [Rewriting L ℕ F ℕ F] : (0 : Multiset (F n))⁺ = 0 := by rfl

@[simp] lemma shifts_add [Rewriting L ℕ F ℕ F] (Γ Δ : Multiset (F n)) : (Γ + Δ)⁺ = Γ⁺ + Δ⁺ := by
  simp [shifts]

@[simp] lemma shifts_singleton [Rewriting L ℕ F ℕ F] (φ : F n) :
    ((Multiset.atom (φ)) : Multiset (F n))⁺ = (Multiset.atom (shift φ)) := by simp [shifts]

@[simp] lemma shifts_neg [Rewriting L ℕ F ℕ F] (Γ : Multiset (F n)) :
    (∼Γ)⁺ = ∼(Γ⁺) := by
  simp [shifts, Multiset.tilde_def]

abbrev emb {ο ξ} [IsEmpty ο] {O F : ℕ → Type*} [LCWQ O] [LCWQ F] [Rewriting L ο O ξ F] :
    O n →ˡᶜ F n := app (Rew.emb (ξ := ξ))

end Rewriting

section Notation

open Lean PrettyPrinter Delaborator




end Notation

class ReflectiveRewriting (L : outParam Language) (ξ : outParam Type*) (F : ℕ → Type*)
    [LCWQ F] [Rewriting L ξ F ξ F] where
  id_app {n} (φ : F n) : @Rew.id L ξ n ▹ φ = φ

class TransitiveRewriting (L : outParam Language)
    (ξ₁ : outParam Type*) (F₁ : ℕ → Type*) (ξ₂ : Type*) (F₂ : outParam (ℕ → Type*)) (ξ₃ : Type*)
    (F₃ : outParam (ℕ → Type*))
    [LCWQ F₁] [LCWQ F₂] [LCWQ F₃]
    [Rewriting L ξ₁ F₁ ξ₂ F₂] [Rewriting L ξ₂ F₂ ξ₃ F₃] [Rewriting L ξ₁ F₁ ξ₃ F₃] where
  comp_app {n₁ n₂ n₃} (ω₁₂ : Rew L ξ₁ n₁ ξ₂ n₂) (ω₂₃ : Rew L ξ₂ n₂ ξ₃ n₃) (φ : F₁ n₁) :
    (ω₂₃.comp ω₁₂) ▹ φ = ω₂₃ ▹ ω₁₂ ▹ φ

class InjMapRewriting (L : outParam Language) (ξ : outParam Type*) (F : ℕ → Type*) (ζ : Type*)
    (G : outParam (ℕ → Type*))
    [LCWQ F] [LCWQ G] [Rewriting L ξ F ζ G] where
  smul_map_injective {n₁ n₂} {b : Fin n₁ → Fin n₂} {f : ξ → ζ} :
    (hb : Function.Injective b) → (hf : Function.Injective f) →
      Function.Injective fun φ : F n₁ ↦ Rew.map (L := L) b f ▹ φ

class LawfulSyntacticRewriting (L : outParam Language) (S : ℕ → Type*) [LCWQ S]
    [SyntacticRewriting L S S] extends
  ReflectiveRewriting L ℕ S, TransitiveRewriting L ℕ S ℕ S ℕ S, InjMapRewriting L ℕ S ℕ S

attribute [simp] ReflectiveRewriting.id_app

namespace Rewriting

variable {L : Language} {ξ : Type*} {F : ℕ → Type*} {n s : ℕ} {Γ : Polarity}
variable [LCWQ F] [Rewriting L ξ F ξ F] [ReflectiveRewriting L ξ F]

lemma quantItr_succ_smul_castLE {φ : F ((n + 1) + s)} :
    Polarity.quantItr Γ (s + 1)
      ((Rew.castLE (Nat.succ_add n s).le : Rew L ξ ((n + 1) + s) ξ (n + (s + 1))) ▹ φ)
      = Γ.quant (Polarity.quantItr Γ.alt s φ) := by
  induction s with
  | zero => simp [Polarity.quantItr_succ']
  | succ s ih =>
    have hcast :
        (Rew.castLE (Nat.succ_add n (s + 1)).le : Rew L ξ ((n + 1) + (s + 1)) ξ (n + ((s + 1) + 1)))
          = (Rew.castLE (Nat.succ_add n s).le : Rew L ξ ((n + 1) + s) ξ (n + (s + 1))).q := by
      simp
    rw [Polarity.quantItr_succ', hcast, ← smul_quant]
    rw [ih]
    congr 1
    rw [Polarity.quantItr_succ', Polarity.altItr_succ']

end Rewriting

namespace Rewriting

variable {L : Language} {n : ℕ} {S : ℕ → Type*} [LCWQ S] [SyntacticRewriting L S S]
  [ReflectiveRewriting L ℕ S] [TransitiveRewriting L ℕ S ℕ S ℕ S]

/-- Renaming free variables by predecessor undoes shift (a routine substitution law). -/
lemma rewriteMap_pred_shift (φ : S n) : Rew.rewriteMap Nat.pred ▹ shift φ = φ := by
  change Rew.rewriteMap Nat.pred ▹ (Rew.rewriteMap Nat.succ ▹ φ) = φ;
  rw [← TransitiveRewriting.comp_app, Rew.rewriteMap_comp_rewriteMap];
  change Rew.rewriteMap id ▹ φ = φ;
  simp;

end Rewriting

namespace LawfulSyntacticRewriting

variable {L : Language} {n : ℕ} {S : ℕ → Type*} [LCWQ S] [SyntacticRewriting L S S]

open Rewriting ReflectiveRewriting TransitiveRewriting InjMapRewriting Semiterm

lemma fix_allClosure (φ : S n) :
    ∀¹ fix (∀¹* φ) = ∀¹* fix φ := by
  induction n
  case zero => simp [allClosure_succ]
  case succ n ih => simp [allClosure_succ, ih]

variable [LawfulSyntacticRewriting L S]

lemma shift_injective : Function.Injective fun φ : S n ↦ shift φ :=
  smul_map_injective Function.injective_id Nat.succ_injective

@[simp] lemma fix_free (φ : S (n + 1)) :
    fix (free φ) = φ := by simp [←comp_app]

@[simp] lemma free_fix (φ : S n) :
    free (fix φ) = φ := by simp [←comp_app]

@[simp] lemma subst_empty (φ : S 0) (v : Fin 0 → Semiterm L ℕ 0) : (φ ⇜ v) = φ := by simp [subst]

/-- `hom_subst_mbar_zero_comp_shift_eq_free` -/
@[simp] lemma app_subst_fbar_zero_comp_shift_eq_free (φ : S 1) :
    ((shift φ) ⇜ ![&0]) = free φ := by simp [← comp_app, Rew.subst_mbar_zero_comp_shift_eq_free]

lemma free_rewrite_eq (f : ℕ → SyntacticTerm L) (φ : S 1) :
    free ((Rew.rewrite fun x ↦ Rew.bShift (f x)) ▹ φ) =
    Rew.rewrite (&0 :>ₙ fun x ↦ Rew.shift (f x)) ▹ free φ := by
  simpa [← comp_app] using smul_ext' <| by ext x <;> simp [Rew.comp_app]

lemma shift_rewrite_eq (f : ℕ → SyntacticTerm L) (φ : S 0) :
    shift (Rew.rewrite f ▹ φ) = (Rew.rewrite (&0 :>ₙ fun x ↦ Rew.shift (f x))) ▹ shift φ := by
  simpa [←comp_app] using smul_ext' <| by ext x <;> simp [Rew.comp_app]

lemma rewrite_subst_eq (f : ℕ → SyntacticTerm L) (t) (φ : S 1) :
    Rew.rewrite f ▹ (φ ⇜ ![t]) = ((Rew.rewrite (Rew.bShift ∘ f) ▹ φ) ⇜ ![Rew.rewrite f t]) := by
  simpa [←comp_app] using smul_ext' <| by ext x <;> simp [Rew.comp_app]

@[simp] lemma free_subst_nil (φ : S 0) : free (Rewriting.subst (ξ := ℕ) φ ![]) = shift φ := by
  simpa [←comp_app] using smul_ext' <| by
    ext x <;> simp only [Rew.comp_app, Rew.subst_fvar, Rew.free_fvar, Rew.shift_fvar]
    { exact Fin.elim0 x }

lemma rewrite_subst_nil (f : ℕ → SyntacticTerm L) (φ : S 0) :
    Rew.rewrite (Rew.bShift ∘ f) ▹ (Rewriting.subst (ξ := ℕ) φ ![]) =
    Rewriting.subst (ξ := ℕ) (Rew.rewrite f ▹ φ) ![] := by
  simpa [←comp_app] using smul_ext' <| by
    ext x
    · exact x.elim0
    · simp [Rew.comp_app, Rew.bShift_eq_rewrite]

@[simp] lemma cast_subst_eq (t : SyntacticTerm L) (φ : S 0) :
    ((Rewriting.subst (ξ := ℕ) φ ![]) ⇜ ![t]) = φ := by
  suffices ((Rewriting.subst (ξ := ℕ) φ ![]) ⇜ ![t]) = Rew.id ▹ φ by
    rwa [ReflectiveRewriting.id_app] at this
  simpa [←comp_app, -id_app] using smul_ext' <| by
    ext x <;> simp only [Rew.comp_app, Rew.subst_bvar, Rew.subst_fvar, Rew.id_app]
    exact x.elim0

lemma rewrite_free_eq_subst (t : SyntacticTerm L) (φ : S 1) :
    Rew.rewrite (t :>ₙ fun x ↦ &x) ▹ free φ = (φ ⇜ ![t]) := by
  simpa [←comp_app] using smul_ext' <| by ext x <;> simp [Rew.comp_app]

def shiftEmb : S n ↪ S n where
  toFun := shift
  inj' := shift_injective

lemma shiftEmb_def (φ : S n) :
  shiftEmb φ = shift φ := rfl

lemma allClosure_fixitr {m : ℕ} (φ : S 0) :
    ∀¹* Rew.fixitr 0 (m + 1) ▹ φ = ∀¹ Rew.fix ▹ (∀¹* Rew.fixitr 0 m ▹ φ) := by
  simp [Rew.fixitr_succ, fix_allClosure, comp_app];

@[simp] lemma mem_shifts_iff {φ : S n} {Γ : Multiset (S n)} :
    Rewriting.shift φ ∈ Γ⁺ ↔ φ ∈ Γ :=
  Multiset.mem_map_of_injective shift_injective

@[simp] lemma shifts_ss (Γ Δ : Multiset (S n)) :
    Γ⁺ ⊆ Δ⁺ ↔ Γ ⊆ Δ := Multiset.map_subset_iff _ shift_injective

end LawfulSyntacticRewriting

namespace Rewriting

variable {L : Language} {n k : ℕ} {ο ξ ξ₁ ξ₂ : Type*} [IsEmpty ο] {O F F₁ F₂ : ℕ → Type*}
  [LCWQ O] [LCWQ F] [LCWQ F₁] [LCWQ F₂]

open ReflectiveRewriting TransitiveRewriting InjMapRewriting Semiterm

lemma emb_injective [Rewriting L ο O ξ F] [InjMapRewriting L ο O ξ F] :
    Function.Injective fun φ : O n ↦ (emb (ξ := ξ) φ : F n) :=
  smul_map_injective Function.injective_id (IsEmpty.elim inferInstance)

@[simp] lemma emb_allClosure [Rewriting L ο O ξ F] {σ : O n} :
    (emb (ξ := ξ) (∀¹* σ)) = ∀¹* (emb (ξ := ξ) σ) := by induction n <;> simp [*, allClosure_succ]

@[simp] lemma rew_emb_eq_emb
    [Rewriting L ξ₁ F₁ ξ₂ F₂] [Rewriting L ο O ξ₁ F₁] [Rewriting L ο O ξ₂ F₂]
    [TransitiveRewriting L ο O ξ₁ F₁ ξ₂ F₂]
    (φ : O 0) (ω : Rew L ξ₁ 0 ξ₂ 0) :
    ω ▹ (emb (ξ := ξ₁) φ) = emb (ξ := ξ₂) φ := by
  unfold emb
  rw [←comp_app]
  congr 2
  simp

/-- `coe_subst_eq_subst_coe` -/
lemma emb_subst_eq_subst_emb
    [Rewriting L ο O ο O] [Rewriting L ο O ξ F] [Rewriting L ξ F ξ F]
    [TransitiveRewriting L ο O ο O ξ F]
    [TransitiveRewriting L ο O ξ F ξ F]
    (φ : O k) (v : Fin k → Semiterm L ο n) :
    (emb (ξ := ξ) (φ ⇜ v)) = Rewriting.subst (ξ := ξ) (emb (ξ := ξ) φ) (fun i ↦ Rew.emb (v i)) := by
  unfold emb subst
  rw [←comp_app, ←comp_app]
  congr 2
  ext x
  · simp [Rew.comp_app]
  · exact IsEmpty.elim inferInstance x

/-- `coe_subst_eq_subst_coe₁` -/
lemma emb_subst_eq_subst_coe₁
    [Rewriting L ο O ο O] [Rewriting L ο O ξ F] [Rewriting L ξ F ξ F]
    [TransitiveRewriting L ο O ο O ξ F]
    [TransitiveRewriting L ο O ξ F ξ F]
    (φ : O 1) (t : Semiterm L ο n) :
    (emb (ξ := ξ) ((φ ⇜ ![t]))) = ((emb (ξ := ξ) φ) ⇜ ![(Rew.emb t : Semiterm L ξ n)]) := by
  simpa [Matrix.constant_eq_singleton] using emb_subst_eq_subst_emb φ ![t]

variable {S : ℕ → Type*} [LCWQ S] [SyntacticRewriting L S S] [LawfulSyntacticRewriting L S]

@[simp] lemma shifts_emb
    [Rewriting L ο O ℕ F] [Rewriting L ℕ F ℕ F]
    [TransitiveRewriting L ο O ℕ F ℕ F]
    (Γ : Multiset (O n)) :
    (Γ.map (Rewriting.emb (ξ := ℕ)))⁺ = Γ.map (Rewriting.emb (ξ := ℕ)) := by
  suffices ∀ a ∈ Γ, shift (emb (ξ := ℕ) a) = emb (ξ := ℕ) a by simp [shifts, ← comp_app]
  intro j hj
  unfold emb shift
  rw [←comp_app]; congr 2
  ext x <;> simp

@[simp] lemma subst1_bvar0_eq [Rewriting L ξ F ξ F] [ReflectiveRewriting L ξ F] (φ : F 1) :
    (φ ⇜ ![(#0 : Semiterm L ξ 1)]) = φ := by
  suffices (φ ⇜ ![(#0 : Semiterm L ξ 1)]) = Rew.id ▹ φ by rwa [ReflectiveRewriting.id_app] at this
  apply smul_ext'
  ext x <;> simp

end Rewriting

end FirstOrder

end FFL

end
end

section
/-! unit: Foundation.FirstOrder.Syntax.Intuitionistic.Rew (from Vendor/Foundation/FirstOrder/Syntax/Intuitionistic/Rew.lean) -/


section
set_option autoImplicit true

namespace FFL.FirstOrder

namespace Semiformulaᵢ

def rewAux (ω : Rew L ξ₁ n₁ ξ₂ n₂) : Semiformulaᵢ L ξ₁ n₁ → Semiformulaᵢ L ξ₂ n₂
  |       ⊥ => ⊥
  | rel r v => rel r (ω ∘ v)
  |   φ ⋏ ψ => rewAux ω φ ⋏ rewAux ω ψ
  |   φ ⋎ ψ => rewAux ω φ ⋎ rewAux ω ψ
  |   φ 🡒 ψ => rewAux ω φ 🡒 rewAux ω ψ
  |    ∀¹ φ => ∀¹ rewAux ω.q φ
  |    ∃¹ φ => ∃¹ rewAux ω.q φ

def rew (ω : Rew L ξ₁ n₁ ξ₂ n₂) : Semiformulaᵢ L ξ₁ n₁ →ˡᶜ Semiformulaᵢ L ξ₂ n₂ where
  toTr := rewAux ω
  map_top' := rfl
  map_bot' := rfl
  map_neg' := by simp [Semiformulaᵢ.neg_def, rewAux]
  map_and' := fun _ _ ↦ rfl
  map_or' := fun _ _ ↦ rfl
  map_imply' := fun _ _ ↦ rfl

instance : Rewriting L ξ (Semiformulaᵢ L ξ) ζ (Semiformulaᵢ L ζ) where
  app := rew
  app_all (_ _) := rfl
  app_exs (_ _) := rfl

instance : Coe (Semisentenceᵢ L n) (Semipropositionᵢ L n) := ⟨Rewriting.emb (ξ := ℕ)⟩

lemma rew_rel (ω : Rew L ξ₁ n₁ ξ₂ n₂) {k} (r : L.Rel k) (v : Fin k → Semiterm L ξ₁ n₁) :
    ω ▹ rel r v = rel r fun i ↦ ω (v i) := rfl

lemma rew_rel_eq_comp (ω : Rew L ξ₁ n₁ ξ₂ n₂) {k} {r : L.Rel k} {v : Fin k → Semiterm L ξ₁ n₁} :
    ω ▹ rel r v = rel r (ω ∘ v) := rfl

set_option linter.flexible false in
private lemma map_inj {n₁ n₂} {b : Fin n₁ → Fin n₂} {f : ξ₁ → ξ₂}
    (hb : Function.Injective b) (hf : Function.Injective f) :
    Function.Injective fun φ : Semiformulaᵢ L ξ₁ n₁ ↦ @Rew.map L ξ₁ ξ₂ n₁ n₂ b f ▹ φ
  | ⊥, φ => by cases φ using cases' <;> simp [rew_rel]
  | rel r v, φ => by
    cases φ using cases' <;> simp [rew_rel]
    case hRel =>
      rintro rfl; simp; rintro rfl h; simp
      funext i; exact Rew.map_inj hb hf (congr_fun h i)
  | φ ⋏ ψ, χ => by
    cases χ using cases' <;> simp [rew_rel]
    intro hp hq; exact ⟨map_inj hb hf hp, map_inj hb hf hq⟩
  | φ ⋎ ψ, χ => by
    cases χ using cases' <;> simp [rew_rel]
    intro hp hq; exact ⟨map_inj hb hf hp, map_inj hb hf hq⟩
  | φ 🡒 ψ, χ => by
    cases χ using cases' <;> simp [rew_rel]
    intro hp hq; exact ⟨map_inj hb hf hp, map_inj hb hf hq⟩
  | ∀¹ φ, ψ => by
    cases ψ using cases' <;> simp [rew_rel, Rew.q_map]
    intro h; exact map_inj (b := 0 :> Fin.succ ∘ b)
      (Matrix.injective_vecCons ((Fin.succ_injective _).comp hb)
        (fun _ ↦ (Fin.succ_ne_zero _).symm)) hf h
  | ∃¹ φ, ψ => by
    cases ψ using cases' <;> simp [rew_rel, Rew.q_map]
    intro h; exact map_inj (b := 0 :> Fin.succ ∘ b)
      (Matrix.injective_vecCons ((Fin.succ_injective _).comp hb)
        (fun _ ↦ (Fin.succ_ne_zero _).symm)) hf h

instance : ReflectiveRewriting L ξ (Semiformulaᵢ L ξ) where
  id_app (φ) := by induction φ using rec' <;> simp [rew_rel, *]

instance :
    TransitiveRewriting L ξ₁ (Semiformulaᵢ L ξ₁) ξ₂ (Semiformulaᵢ L ξ₂) ξ₃ (Semiformulaᵢ L ξ₃) where
  comp_app {n₁ n₂ n₃ ω₁₂ ω₂₃ φ} := by
    induction φ using rec' generalizing n₂ n₃ <;> simp [rew_rel, Rew.comp_app, Rew.q_comp, *]

instance : InjMapRewriting L ξ (Semiformulaᵢ L ξ) ζ (Semiformulaᵢ L ζ) where
  smul_map_injective := map_inj

instance : LawfulSyntacticRewriting L (Semipropositionᵢ L) where

@[simp] lemma complexity_rew (ω : Rew L ξ₁ n₁ ξ₂ n₂) (φ : Semiformulaᵢ L ξ₁ n₁) :
    (ω ▹ φ).complexity = φ.complexity := by
  induction φ using rec' generalizing n₂ <;> simp [*, rew_rel]

@[simp] lemma IsNegative.rew {ω : Rew L ξ₁ n₁ ξ₂ n₂} {φ : Semiformulaᵢ L ξ₁ n₁} :
    (ω ▹ φ).IsNegative ↔ φ.IsNegative := by
  induction φ using rec' generalizing n₂ <;> simp [rew_rel, *]

end Semiformulaᵢ

end FFL.FirstOrder
end


