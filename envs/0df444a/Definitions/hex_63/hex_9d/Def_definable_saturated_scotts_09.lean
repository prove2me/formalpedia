-- Prove2me | Definitions.hex_63.hex_9d.Def_definable_saturated_scotts_09
-- name    : definable_saturated_scotts_09
-- status  : Definition
-- author  : @kmehltretter82
-- created : 2026-11-30T03:12:09.069363+00:00
-- url     : https://prove2.me/theorems/639d34cc-8cfd-54d4-8c01-884d4bb884fc
-- title:
--   Definable saturated arithmetic: forcing and category library (part 09)
-- statement:
--   Part 09 of the Collapse-Cohen forcing, internal saturated ultrapower, and hereditary category-obstruction development proving the relative consistency of CH with a definable saturated arithmetic isomorphism type having no ordinal-definable copy.
--
--   Includes topologically ordered modules: Scotts.Cohen.CoordinateHom, Scotts.Cohen.ProductExtension, Scotts.Cohen.RelativeDenseExtension, Scotts.Forcing.DefinableFamilies, Scotts.Forcing.EvaluationCertificates, Scotts.Forcing.HomomorphismNames, Scotts.Cohen.RelativeReading, Scotts.Forcing.GroundDefinitions, ... (11 modules).
--
--   **Formalization Note.** Ported under Apache-2.0 from Elliot Glazer's `definable-saturated` (commit `e683bba9e758323b43dd1d6206ed2f6fc9510f06`), reusing `Def_definable_saturated_arithmetic` and `Def_CH_Cohen_Library10`.
-- source:
--   https://github.com/elliotglazer/definable-saturated/tree/e683bba9e758323b43dd1d6206ed2f6fc9510f06/Scotts

import Definitions.hex_5a.hex_8d.Def_definable_saturated_arithmetic
import Definitions.hex_da.hex_77.Def_definable_saturated_erdos501
import Definitions.hex_d2.hex_03.Def_definable_saturated_scotts_08
import Mathlib.Algebra.Order.Group.End
import Mathlib.Data.Countable.Defs
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.PFun
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Countable
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.ModelTheory.Arithmetic.Presburger.Basic
import Mathlib.ModelTheory.ElementaryMaps
import Mathlib.ModelTheory.Encoding
import Mathlib.ModelTheory.Satisfiability
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.Hom.BoundedLattice
import Mathlib.Order.Hom.CompleteLattice
import Mathlib.Order.PFilter
import Mathlib.Order.Zorn
import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Cardinal.Basic
import Mathlib.SetTheory.Cardinal.Cofinality
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.SetTheory.Cardinal.Pigeonhole
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.SetTheory.Ordinal.Basic
import Mathlib.SetTheory.Ordinal.Family
import Mathlib.SetTheory.ZFC.Basic
import Mathlib.SetTheory.ZFC.Ordinal
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Topology.Constructions
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.Sets.Opens

/-!
Ported from Elliot Glazer's Apache-2.0 formalization `definable-saturated`
(commit `e683bba9e758323b43dd1d6206ed2f6fc9510f06`) and `erdos501` / `Flypitch4`
(Jesse Han and Floris van Doorn, Lean 4 port by Ian Klatzco, Apache-2.0).
-/

section Mod_Scotts_Cohen_CoordinateHom
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! The canonical embedding of a coordinate factor preserves arbitrary joins
and meets. This bundles the existing geometric embedding as an actual complete
Boolean homomorphism, for use with name lifts and coded-open readings. -/

namespace Scotts.Cohen

open Set

universe u
variable {I : Type u}

theorem coordinateEmbed_mono (s : Set I) : Monotone (coordinateEmbed s) :=
  fun _ _ h => (coordinateEmbed_le_iff s _ _).mpr h

theorem coordinateEmbed_sSup (s : Set I) (A : Set (Algebra s)) :
    coordinateEmbed s (sSup A) = sSup (coordinateEmbed s '' A) := by
  let b := sSup (coordinateEmbed s '' A)
  have hb : Supports s b.val := by
    change Supports s (sSup (coordinateEmbed s '' A)).val
    rw [sSup_eq_iSup']
    apply Supports.boolean_iSup
    intro a
    obtain ⟨c, _, hc⟩ := a.property
    rw [← hc]
    exact coordinateProjection_preimage_supported s c.val
  let c := (coordinateFactorIso s).symm ⟨b, hb⟩
  have hc : coordinateEmbed s c = b := coordinateEmbed_factorIso_symm s _
  apply le_antisymm
  · have hAc : sSup A ≤ c := by
      apply sSup_le
      intro a ha
      apply (coordinateEmbed_le_iff s a c).mp
      rw [hc]
      exact le_sSup (Set.mem_image_of_mem _ ha)
    exact (coordinateEmbed_mono s hAc).trans_eq hc
  · apply sSup_le
    rintro _ ⟨a, ha, rfl⟩
    exact coordinateEmbed_mono s (le_sSup ha)

theorem coordinateEmbed_sInf (s : Set I) (A : Set (Algebra s)) :
    coordinateEmbed s (sInf A) = sInf (coordinateEmbed s '' A) := by
  let b := sInf (coordinateEmbed s '' A)
  have hb : Supports s b.val := by
    change Supports s (sInf (coordinateEmbed s '' A)).val
    rw [sInf_eq_iInf']
    apply Supports.boolean_iInf
    intro a
    obtain ⟨c, _, hc⟩ := a.property
    rw [← hc]
    exact coordinateProjection_preimage_supported s c.val
  let c := (coordinateFactorIso s).symm ⟨b, hb⟩
  have hc : coordinateEmbed s c = b := coordinateEmbed_factorIso_symm s _
  apply le_antisymm
  · apply le_sInf
    rintro _ ⟨a, ha, rfl⟩
    exact coordinateEmbed_mono s (sInf_le ha)
  · have hcA : c ≤ sInf A := by
      apply le_sInf
      intro a ha
      apply (coordinateEmbed_le_iff s c a).mp
      rw [hc]
      exact sInf_le (Set.mem_image_of_mem _ ha)
    exact hc.symm.le.trans (coordinateEmbed_mono s hcA)

noncomputable def coordinateHom (s : Set I) :
    CompleteLatticeHom (Algebra s) (Algebra I) where
  toFun := coordinateEmbed s
  map_sSup' := coordinateEmbed_sSup s
  map_sInf' := coordinateEmbed_sInf s

@[simp] theorem coordinateHom_apply (s : Set I) (b : Algebra s) :
    coordinateHom s b = coordinateEmbed s b := rfl

theorem coordinateHom_injective (s : Set I) : Function.Injective (coordinateHom s) := by
  intro a b h
  apply le_antisymm
  · exact (coordinateEmbed_le_iff s a b).mp h.le
  · exact (coordinateEmbed_le_iff s b a).mp h.ge

@[simp] theorem coordinateHom_coordinateBit (s : Set I) (i : s) :
    coordinateHom s (coordinateBit i) = coordinateBit i.val := by
  apply Subtype.ext
  rfl

end Scotts.Cohen
end Mod_Scotts_Cohen_CoordinateHom

section Mod_Scotts_Cohen_ProductExtension
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Extending automorphisms through complementary coordinate factors

Positive Boolean rectangles in complementary coordinate factors form a dense subset of the
full Cohen algebra. Their order is exactly the product order. Isomorphisms of the two factors
therefore induce a genuine isomorphism of the full completion by the dense-extension theorem.
-/

open Set Flypitch Flypitch.RegularOpens Scotts.Forcing

namespace Scotts.Cohen

universe u v
variable {I : Type u} {J : Type v}

/-- The Boolean rectangle belonging to the two complementary coordinate factors. -/
noncomputable def coordinateRectangle (s : Set I) (a : Algebra s)
    (b : Algebra {i : I // i ∉ s}) : Algebra I :=
  coordinateEmbed s a ⊓ coordinateEmbed (sᶜ) b

theorem mem_coordinateRectangle (s : Set I) (a : Algebra s)
    (b : Algebra {i : I // i ∉ s}) (x : Set I) :
    x ∈ (coordinateRectangle s a b).val ↔
      (coordinateSplit s x).1 ∈ a.val ∧ (coordinateSplit s x).2 ∈ b.val := Iff.rfl

theorem mem_coordinateRectangle_symm (s : Set I) (a : Algebra s)
    (b : Algebra {i : I // i ∉ s}) (x : Set s) (y : Set {i : I // i ∉ s}) :
    (coordinateSplit s).symm (x, y) ∈ (coordinateRectangle s a b).val ↔
      x ∈ a.val ∧ y ∈ b.val := by
  rw [mem_coordinateRectangle, Homeomorph.apply_symm_apply]

@[simp] theorem coordinateRectangle_top_right (s : Set I) (a : Algebra s) :
    coordinateRectangle s a ⊤ = coordinateEmbed s a := by
  change coordinateEmbed s a ⊓ coordinateEmbed (sᶜ : Set I) (⊤ : Algebra ↥(sᶜ : Set I)) = _
  rw [coordinateEmbed_top, inf_top_eq]

@[simp] theorem coordinateRectangle_top_left (s : Set I) (b : Algebra {i : I // i ∉ s}) :
    coordinateRectangle s ⊤ b = coordinateEmbed (sᶜ) b := by
  change coordinateEmbed s ⊤ ⊓ coordinateEmbed (sᶜ) b = _
  rw [coordinateEmbed_top, top_inf_eq]

theorem coordinateRectangle_pos (s : Set I) {a : Algebra s}
    {b : Algebra {i : I // i ∉ s}} (ha : ⊥ < a) (hb : ⊥ < b) :
    ⊥ < coordinateRectangle s a b := by
  obtain ⟨x, hx⟩ := bot_lt_iff.mp ha
  obtain ⟨y, hy⟩ := bot_lt_iff.mp hb
  exact bot_lt_iff.mpr ⟨(coordinateSplit s).symm (x, y),
    (mem_coordinateRectangle_symm s a b x y).mpr ⟨hx, hy⟩⟩

/-- Positivity makes the two factors recoverable from the rectangle order. -/
theorem coordinateRectangle_le_iff (s : Set I) {a c : Algebra s}
    {b d : Algebra {i : I // i ∉ s}} (ha : ⊥ < a) (hb : ⊥ < b) :
    coordinateRectangle s a b ≤ coordinateRectangle s c d ↔ a ≤ c ∧ b ≤ d := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := bot_lt_iff.mp ha
    obtain ⟨y, hy⟩ := bot_lt_iff.mp hb
    constructor
    · intro z hz
      exact ((mem_coordinateRectangle_symm s c d z y).mp
        (h ((mem_coordinateRectangle_symm s a b z y).mpr ⟨hz, hy⟩))).1
    · intro z hz
      exact ((mem_coordinateRectangle_symm s c d x z).mp
        (h ((mem_coordinateRectangle_symm s a b x z).mpr ⟨hx, hz⟩))).2
  · rintro ⟨hac, hbd⟩ x hx
    exact ⟨hac hx.1, hbd hx.2⟩

theorem Condition.restrict_decomposition (p : Condition I) (s : Set I) :
    (p.restrict s).value ⊓ (p.restrict (sᶜ)).value = p.value := by
  classical
  apply Subtype.ext
  ext x
  constructor
  · rintro ⟨hs, hc⟩
    constructor
    · intro i hi
      by_cases his : i ∈ s
      · exact hs.1 ((p.mem_restrict_positive s i).mpr ⟨hi, his⟩)
      · exact hc.1 ((p.mem_restrict_positive (sᶜ) i).mpr ⟨hi, his⟩)
    · intro i hi
      by_cases his : i ∈ s
      · exact hs.2 ((p.mem_restrict_negative s i).mpr ⟨hi, his⟩)
      · exact hc.2 ((p.mem_restrict_negative (sᶜ) i).mpr ⟨hi, his⟩)
  · intro hx
    exact ⟨⟨fun i hi => hx.1 ((p.mem_restrict_positive s i).mp hi).1,
      fun i hi => hx.2 ((p.mem_restrict_negative s i).mp hi).1⟩,
      ⟨fun i hi => hx.1 ((p.mem_restrict_positive (sᶜ) i).mp hi).1,
      fun i hi => hx.2 ((p.mem_restrict_negative (sᶜ) i).mp hi).1⟩⟩

abbrev RectangleFactors (s : Set I) :=
  {a : Algebra s // ⊥ < a} × {b : Algebra {i : I // i ∉ s} // ⊥ < b}

noncomputable def rectangleValue (s : Set I) (p : RectangleFactors s) : Algebra I :=
  coordinateRectangle s p.1.val p.2.val

theorem rectangleValue_le_iff (s : Set I) (p q : RectangleFactors s) :
    rectangleValue s p ≤ rectangleValue s q ↔ p ≤ q :=
  coordinateRectangle_le_iff s p.1.property p.2.property

theorem rectangleValue_injective (s : Set I) : Function.Injective (rectangleValue s) := by
  intro p q hpq
  exact le_antisymm ((rectangleValue_le_iff s p q).mp hpq.le)
    ((rectangleValue_le_iff s q p).mp hpq.symm.le)

/-- Dense positive rectangles are an actual subset of the full completion. -/
theorem positiveDense_rectangles (s : Set I) : PositiveDense (Set.range (rectangleValue s)) := by
  constructor
  · rintro ⟨r, p, rfl⟩
    exact coordinateRectangle_pos s p.1.property p.2.property
  · intro r hr
    obtain ⟨p, hp⟩ := exists_condition_below hr
    let a : coordinateFactor s := ⟨(p.restrict s).value,
      (p.restrict s).supports_cylinder.mono (p.restrict_support s)⟩
    let b : coordinateFactor (sᶜ) := ⟨(p.restrict (sᶜ)).value,
      (p.restrict (sᶜ)).supports_cylinder.mono (p.restrict_support (sᶜ))⟩
    let a' := (coordinateFactorIso s).symm a
    let b' := (coordinateFactorIso (sᶜ)).symm b
    have ha : ⊥ < a' := (coordinateEmbed_pos_iff s a').mp (by
      rw [coordinateEmbed_factorIso_symm]
      exact (p.restrict s).value_pos)
    have hb : ⊥ < b' := (coordinateEmbed_pos_iff (sᶜ) b').mp (by
      rw [coordinateEmbed_factorIso_symm]
      exact (p.restrict (sᶜ)).value_pos)
    let q : RectangleFactors s := (⟨a', ha⟩, ⟨b', hb⟩)
    have hq : rectangleValue s q = p.value := by
      change coordinateEmbed s a' ⊓ coordinateEmbed (sᶜ) b' = p.value
      rw [coordinateEmbed_factorIso_symm, coordinateEmbed_factorIso_symm]
      exact p.restrict_decomposition s
    refine ⟨⟨rectangleValue s q, ⟨q, rfl⟩⟩, ?_⟩
    exact hq.le.trans hp

/-- The product of positive factors presents the dense rectangle set without redundancy. -/
noncomputable def rectangleOrderIso (s : Set I) :
    RectangleFactors s ≃o Set.range (rectangleValue s) where
  toEquiv := Equiv.ofInjective (rectangleValue s) (rectangleValue_injective s)
  map_rel_iff' := by
    intro p q
    change rectangleValue s p ≤ rectangleValue s q ↔ p ≤ q
    exact rectangleValue_le_iff s p q

@[simp] theorem rectangleOrderIso_val (s : Set I) (p : RectangleFactors s) :
    (rectangleOrderIso s p).val = rectangleValue s p := rfl

private noncomputable def positiveIso {β : Type*} {γ : Type*}
    [CompleteBooleanAlgebra β] [CompleteBooleanAlgebra γ] (σ : β ≃o γ) :
    {a : β // ⊥ < a} ≃o {b : γ // ⊥ < b} where
  toFun a := ⟨σ a.val, by simpa only [map_bot] using σ.strictMono a.property⟩
  invFun b := ⟨σ.symm b.val, by simpa only [map_bot] using σ.symm.strictMono b.property⟩
  left_inv a := Subtype.ext (σ.symm_apply_apply a.val)
  right_inv b := Subtype.ext (σ.apply_symm_apply b.val)
  map_rel_iff' := by
    intro a b
    change σ a.val ≤ σ b.val ↔ a.val ≤ b.val
    exact σ.le_iff_le

private noncomputable def rectangleFactorsIso (s : Set I) (t : Set J)
    (σ : Algebra s ≃o Algebra t)
    (τ : Algebra {i : I // i ∉ s} ≃o Algebra {j : J // j ∉ t}) :
    RectangleFactors s ≃o RectangleFactors t where
  toFun p := (positiveIso σ p.1, positiveIso τ p.2)
  invFun p := ((positiveIso σ).symm p.1, (positiveIso τ).symm p.2)
  left_inv p := Prod.ext ((positiveIso σ).symm_apply_apply p.1)
    ((positiveIso τ).symm_apply_apply p.2)
  right_inv p := Prod.ext ((positiveIso σ).apply_symm_apply p.1)
    ((positiveIso τ).apply_symm_apply p.2)
  map_rel_iff' := by
    intro p q
    change (positiveIso σ p.1 ≤ positiveIso σ q.1 ∧ positiveIso τ p.2 ≤ positiveIso τ q.2) ↔
      (p.1 ≤ q.1 ∧ p.2 ≤ q.2)
    exact and_congr (positiveIso σ).le_iff_le (positiveIso τ).le_iff_le

/-- Two complementary factor isomorphisms extend to an actual complete Boolean isomorphism. -/
noncomputable def productIso (s : Set I) (t : Set J)
    (σ : Algebra s ≃o Algebra t)
    (τ : Algebra {i : I // i ∉ s} ≃o Algebra {j : J // j ∉ t}) : Algebra I ≃o Algebra J :=
  denseOrderIso (positiveDense_rectangles s) (positiveDense_rectangles t)
    ((rectangleOrderIso s).symm.trans ((rectangleFactorsIso s t σ τ).trans (rectangleOrderIso t)))

theorem productIso_rectangle (s : Set I) (t : Set J)
    (σ : Algebra s ≃o Algebra t)
    (τ : Algebra {i : I // i ∉ s} ≃o Algebra {j : J // j ∉ t})
    {a : Algebra s} {b : Algebra {i : I // i ∉ s}} (ha : ⊥ < a) (hb : ⊥ < b) :
    productIso s t σ τ (coordinateRectangle s a b) = coordinateRectangle t (σ a) (τ b) := by
  let p : RectangleFactors s := (⟨a, ha⟩, ⟨b, hb⟩)
  have h := denseOrderIso_apply (positiveDense_rectangles s) (positiveDense_rectangles t)
    ((rectangleOrderIso s).symm.trans ((rectangleFactorsIso s t σ τ).trans (rectangleOrderIso t)))
    (rectangleOrderIso s p)
  simp only [OrderIso.trans_apply, OrderIso.symm_apply_apply, rectangleOrderIso_val] at h
  exact h

/-- On the first coordinate factor, the completed product map is the prescribed map. -/
theorem productIso_left (s : Set I) (t : Set J)
    (σ : Algebra s ≃o Algebra t)
    (τ : Algebra {i : I // i ∉ s} ≃o Algebra {j : J // j ∉ t}) (a : Algebra s) :
    productIso s t σ τ (coordinateEmbed s a) = coordinateEmbed t (σ a) := by
  by_cases ha : a = ⊥
  · subst a
    simp only [coordinateEmbed_bot, map_bot]
  · have h := productIso_rectangle s t σ τ (bot_lt_iff_ne_bot.mpr ha)
      (show (⊥ : Algebra {i : I // i ∉ s}) < ⊤ from bot_lt_top)
    rw [map_top, coordinateRectangle_top_right, coordinateRectangle_top_right] at h
    exact h

/-- On the complementary factor, the completed product map is the other prescribed map. -/
theorem productIso_right (s : Set I) (t : Set J)
    (σ : Algebra s ≃o Algebra t)
    (τ : Algebra {i : I // i ∉ s} ≃o Algebra {j : J // j ∉ t})
    (b : Algebra {i : I // i ∉ s}) :
    productIso s t σ τ (coordinateEmbed (sᶜ) b) = coordinateEmbed (tᶜ) (τ b) := by
  by_cases hb : b = ⊥
  · subst b
    change productIso s t σ τ (coordinateEmbed (sᶜ : Set I) (⊥ : Algebra ↥(sᶜ : Set I))) =
      coordinateEmbed (tᶜ : Set J) (τ ⊥)
    rw [map_bot, coordinateEmbed_bot, coordinateEmbed_bot, map_bot]
  · have h := productIso_rectangle s t σ τ
      (show (⊥ : Algebra s) < ⊤ from bot_lt_top) (bot_lt_iff_ne_bot.mpr hb)
    rw [map_top, coordinateRectangle_top_left, coordinateRectangle_top_left] at h
    exact h

/-- Extend a complete coordinate-factor isomorphism using an explicit bijection between
the complementary coordinate sets. No lifting of automorphisms is assumed. -/
noncomputable def coordinateFactorExtension (s t : Set I)
    (σ : coordinateFactor s ≃o coordinateFactor t)
    (e : {i : I // i ∉ s} ≃ {i : I // i ∉ t}) : Algebra I ≃o Algebra I :=
  productIso s t ((coordinateFactorIso s).trans (σ.trans (coordinateFactorIso t).symm))
    (cohenReindex e)

theorem coordinateFactorExtension_apply (s t : Set I)
    (σ : coordinateFactor s ≃o coordinateFactor t)
    (e : {i : I // i ∉ s} ≃ {i : I // i ∉ t}) (a : coordinateFactor s) :
    coordinateFactorExtension s t σ e a.val = (σ a).val := by
  have h := productIso_left s t
    ((coordinateFactorIso s).trans (σ.trans (coordinateFactorIso t).symm))
    (cohenReindex e) ((coordinateFactorIso s).symm a)
  rw [coordinateEmbed_factorIso_symm] at h
  change coordinateFactorExtension s t σ e a.val =
    coordinateEmbed t ((coordinateFactorIso t).symm (σ (coordinateFactorIso s
      ((coordinateFactorIso s).symm a)))) at h
  rw [OrderIso.apply_symm_apply, coordinateEmbed_factorIso_symm] at h
  exact h

/-- Every isomorphism between countable coordinate factors of an uncountable Cohen algebra
extends to a full Boolean automorphism. The complement bijection is obtained from cardinal
arithmetic, so this is the concrete small-factor extension lemma used at width aleph one. -/
theorem exists_countable_coordinateFactor_extension [Uncountable I]
    (s t : Set I) (hs : s.Countable) (ht : t.Countable)
    (σ : coordinateFactor s ≃o coordinateFactor t) :
    ∃ g : Algebra I ≃o Algebra I, ∀ a : coordinateFactor s, g a.val = (σ a).val := by
  have hslt : Cardinal.mk s < Cardinal.mk I :=
    (Cardinal.le_aleph0_iff_set_countable.mpr hs).trans_lt Cardinal.aleph0_lt_mk
  have htlt : Cardinal.mk t < Cardinal.mk I :=
    (Cardinal.le_aleph0_iff_set_countable.mpr ht).trans_lt Cardinal.aleph0_lt_mk
  have heq := Cardinal.mk_compl_eq_mk_compl_infinite hslt htlt
  obtain ⟨e⟩ := Cardinal.eq.mp heq
  exact ⟨coordinateFactorExtension s t σ e, coordinateFactorExtension_apply s t σ e⟩

end Scotts.Cohen
end Mod_Scotts_Cohen_ProductExtension

section Mod_Scotts_Cohen_RelativeDenseExtension
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Dense completion inside coordinate factors

An order isomorphism of positive dense subsets of two coordinate factors extends to an
isomorphism of the complete factors. Pulling back through their actual coordinate
presentations reduces this relative statement to the proved complete Boolean algebra
extension theorem, without treating an uncompleted union as complete.
-/

open Scotts.Forcing

namespace Scotts.Cohen

universe u v
variable {I : Type u} {J : Type v}

structure RelativePositiveDense (U : Set I) (s : Set (Algebra I)) : Prop where
  supported : ∀ a : s, Supports U a.val.val
  positive : ∀ a : s, ⊥ < a.val
  dense : ∀ b : coordinateFactor U, ⊥ < b.val → ∃ a : s, a.val ≤ b.val

def pullDenseSet (U : Set I) (s : Set (Algebra I)) : Set (Algebra U) :=
  {b | coordinateEmbed U b ∈ s}

/-- Pull a supported subset through the specified coordinate presentation. -/
noncomputable def pullDenseIso {U : Set I} {s : Set (Algebra I)}
    (hs : ∀ a : s, Supports U a.val.val) : pullDenseSet U s ≃o s where
  toFun a := ⟨coordinateEmbed U a.val, a.property⟩
  invFun a := ⟨(coordinateFactorIso U).symm ⟨a.val, hs a⟩, by
    change coordinateEmbed U ((coordinateFactorIso U).symm ⟨a.val, hs a⟩) ∈ s
    rw [coordinateEmbed_factorIso_symm]
    exact a.property⟩
  left_inv a := by
    apply Subtype.ext
    exact (coordinateFactorIso U).symm_apply_apply a.val
  right_inv a := by
    apply Subtype.ext
    exact coordinateEmbed_factorIso_symm U ⟨a.val, hs a⟩
  map_rel_iff' := by
    intro a b
    change coordinateEmbed U a.val ≤ coordinateEmbed U b.val ↔ a.val ≤ b.val
    exact coordinateEmbed_le_iff U a.val b.val

theorem pullDenseIso_val {U : Set I} {s : Set (Algebra I)}
    (hs : ∀ a : s, Supports U a.val.val) (a : pullDenseSet U s) :
    (pullDenseIso hs a).val = coordinateEmbed U a.val := rfl

theorem RelativePositiveDense.pull {U : Set I} {s : Set (Algebra I)}
    (hs : RelativePositiveDense U s) : PositiveDense (pullDenseSet U s) := by
  constructor
  · intro a
    exact (coordinateEmbed_pos_iff U a.val).mp (hs.positive (pullDenseIso hs.supported a))
  · intro b hb
    obtain ⟨a, ha⟩ := hs.dense (coordinateFactorIso U b)
      ((coordinateEmbed_pos_iff U b).mpr hb)
    refine ⟨(pullDenseIso hs.supported).symm a, ?_⟩
    apply (coordinateEmbed_le_iff U _ _).mp
    change coordinateEmbed U ((coordinateFactorIso U).symm ⟨a.val, hs.supported a⟩) ≤ _
    rw [coordinateEmbed_factorIso_symm]
    exact ha

/-- Complete an isomorphism of relative positive dense sets to the actual factors. -/
noncomputable def relativeDenseOrderIso {U : Set I} {V : Set J}
    {s : Set (Algebra I)} {t : Set (Algebra J)}
    (hs : RelativePositiveDense U s) (ht : RelativePositiveDense V t) (e : s ≃o t) :
    coordinateFactor U ≃o coordinateFactor V :=
  (coordinateFactorIso U).symm.trans
    ((denseOrderIso hs.pull ht.pull
      ((pullDenseIso hs.supported).trans (e.trans (pullDenseIso ht.supported).symm))).trans
        (coordinateFactorIso V))

theorem relativeDenseOrderIso_apply {U : Set I} {V : Set J}
    {s : Set (Algebra I)} {t : Set (Algebra J)}
    (hs : RelativePositiveDense U s) (ht : RelativePositiveDense V t) (e : s ≃o t) (a : s) :
    (relativeDenseOrderIso hs ht e ⟨a.val, hs.supported a⟩).val = (e a).val := by
  let ep := (pullDenseIso hs.supported).trans (e.trans (pullDenseIso ht.supported).symm)
  have h := denseOrderIso_apply hs.pull ht.pull ep ((pullDenseIso hs.supported).symm a)
  change denseOrderIso hs.pull ht.pull ep
    ((coordinateFactorIso U).symm ⟨a.val, hs.supported a⟩) =
      ((pullDenseIso ht.supported).symm (e
        (pullDenseIso hs.supported ((pullDenseIso hs.supported).symm a)))).val at h
  rw [OrderIso.apply_symm_apply] at h
  change coordinateEmbed V (denseOrderIso hs.pull ht.pull ep
    ((coordinateFactorIso U).symm ⟨a.val, hs.supported a⟩)) = (e a).val
  rw [h]
  exact coordinateEmbed_factorIso_symm V ⟨(e a).val, ht.supported (e a)⟩

/-- Relative coherent completion: the source and target unions are completed inside their
specified coordinate factors, which may have different coordinate sets. -/
theorem exists_relative_coherent_extension {K : Type*} [SemilatticeSup K]
    (F : CoherentSystem (Algebra I) (Algebra J) K) (U : Set I) (V : Set J)
    (hs : RelativePositiveDense U F.sourceUnion)
    (ht : RelativePositiveDense V F.targetUnion) :
    ∃ Φ : coordinateFactor U ≃o coordinateFactor V,
      ∀ k (a : F.source k),
        (Φ ⟨a.val, hs.supported ⟨a.val, Set.mem_iUnion.mpr ⟨k, a.property⟩⟩⟩).val =
          (F.iso k a).val := by
  refine ⟨relativeDenseOrderIso hs ht F.unionIso, ?_⟩
  intro k a
  exact (relativeDenseOrderIso_apply hs ht F.unionIso
    ⟨a.val, Set.mem_iUnion.mpr ⟨k, a.property⟩⟩).trans (F.unionIso_apply k a)

end Scotts.Cohen
end Mod_Scotts_Cohen_RelativeDenseExtension

section Mod_Scotts_Forcing_DefinableFamilies
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Actual definability supplies the family invariance used in orbit bounds

The hypotheses below are Boolean truth values of concrete translated formulas, with
uniqueness among all names. Check-name parameters include the ground ordinal parameters.
The resulting invariance feeds the existing orbit embedding and CCC mixture-code bound.
There is no assumption that an external standard-set semantic equivalence holds internally.
-/

open Fol bSet
open scoped Flypitch

namespace Scotts.Forcing.DefinableFamilies

open Expanded

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

/-- A fixed family has exactly the covariant membership truth values below its condition. -/
theorem membership_covariance_below (σ : β ≃o β) (A x : bSet β) {Γ : β}
    (hA : Γ ≤ mapName σ A =ᴮ A) :
    Γ ⊓ (mapName σ x ∈ᴮ A) = Γ ⊓ σ (x ∈ᴮ A) := by
  rw [← mapName_mem]
  apply le_antisymm
  · exact le_inf inf_le_left
      (mem_congr bv_refl (inf_le_left.trans (bv_symm hA)) inf_le_right)
  · exact le_inf inf_le_left
      (mem_congr bv_refl (inf_le_left.trans hA) inf_le_right)

/-- Membership in a uniquely defined family is preserved below a fixed condition. -/
theorem map_member_of_unique_definition {n : ℕ} (σ : β ≃o β)
    (φ : bounded_formula L_ZFC (n + 1)) (p : DVec (bSet β) n) (A x : bSet β)
    {Γ : β} (hΓ : σ Γ = Γ)
    (hp : ∀ i : Fin n, Γ ≤ mapName σ (p.nth i.val i.isLt) =ᴮ p.nth i.val i.isLt)
    (hdef : Γ ≤ Expanded.uniqueDefinitionValue φ p A) (hx : Γ ≤ x ∈ᴮ A) :
    Γ ≤ mapName σ x ∈ᴮ A := by
  apply subst_congr_mem_right'
    (Expanded.uniquely_defined_fixed_of_forced_parameters σ φ p A hΓ hp hdef)
  rw [mapName_mem, ← hΓ]
  exact σ.monotone hx

/-- The family-invariance hypothesis now follows from a translated formula and genuine
check-name parameters. The defined object occupies the final Mathlib variable. -/
theorem check_defined_family_invariant {n : ℕ}
    (φ : Erdos501.FOL.L.BoundedFormula Empty (n + 1)) (p : Fin n → PSet)
    (A : bSet β)
    (hdef : (⊤ : β) ≤ Expanded.uniqueDefinitionValue (Erdos501.FOL.tr φ)
      (Erdos501.FOL.dvecOfCtx (fun i => (check (p i) : bSet β))) A) :
    ∀ σ : β ≃o β, (⊤ : β) ≤ mapName σ A =ᴮ A := fun σ =>
  Expanded.translated_unique_check_fixed σ φ p A (map_top σ) hdef

/-- Ground ordinal parameters are the special case relevant to OD families. -/
theorem ordinal_defined_family_invariant {n : ℕ}
    (φ : Erdos501.FOL.L.BoundedFormula Empty (n + 1)) (p : Fin n → Ordinal)
    (A : bSet β)
    (hdef : (⊤ : β) ≤ Expanded.uniqueDefinitionValue (Erdos501.FOL.tr φ)
      (Erdos501.FOL.dvecOfCtx (fun i => (check (p i).toPSet : bSet β))) A) :
    ∀ σ : β ≃o β, (⊤ : β) ≤ mapName σ A =ᴮ A :=
  check_defined_family_invariant φ (fun i => (p i).toPSet) A hdef

/-- This is the concrete bridge from a Boolean unique definition to the orbit-code
embedding: no separate invariance assumption remains. -/
noncomputable def check_defined_stabilizerCodeEmbedding {n : ℕ} {ι : Type}
    (hccc : CCC β) (φ : Erdos501.FOL.L.BoundedFormula Empty (n + 1))
    (p : Fin n → PSet) (e : ι → bSet β) (A x : bSet β)
    (hdef : (⊤ : β) ≤ Expanded.uniqueDefinitionValue (Erdos501.FOL.tr φ)
      (Erdos501.FOL.dvecOfCtx (fun i => (check (p i) : bSet β))) A)
    (he : (⊤ : β) ≤ A =ᴮ Scotts.Cohen.familyName e)
    (hx : (⊤ : β) ≤ x ∈ᴮ A) :
    ((β ≃o β) ⧸ nameStabilizer x) ↪ (ℕ → β × ι) :=
  stabilizerQuotientCodeEmbedding hccc e A x he
    (check_defined_family_invariant φ p A hdef) hx

theorem check_defined_stabilizer_cardinal_le_continuum {n : ℕ} {ι : Type}
    (hccc : CCC β) (hβ : Cardinal.mk β ≤ Cardinal.continuum)
    (hι : Cardinal.mk ι ≤ Cardinal.continuum)
    (φ : Erdos501.FOL.L.BoundedFormula Empty (n + 1)) (p : Fin n → PSet)
    (e : ι → bSet β) (A x : bSet β)
    (hdef : (⊤ : β) ≤ Expanded.uniqueDefinitionValue (Erdos501.FOL.tr φ)
      (Erdos501.FOL.dvecOfCtx (fun i => (check (p i) : bSet β))) A)
    (he : (⊤ : β) ≤ A =ᴮ Scotts.Cohen.familyName e)
    (hx : (⊤ : β) ≤ x ∈ᴮ A) :
    Cardinal.mk ((β ≃o β) ⧸ nameStabilizer x) ≤ Cardinal.continuum :=
  stabilizerQuotient_cardinal_le_continuum hccc hβ hι e A x he
    (check_defined_family_invariant φ p A hdef) hx

/-- Specialization to the actual ordinary Cohen algebra. -/
theorem cohen_ordinal_defined_stabilizer_cardinal_le_continuum
    {I ι : Type} [Infinite I] {n : ℕ}
    (hI : Cardinal.mk I ≤ Cardinal.continuum)
    (hι : Cardinal.mk ι ≤ Cardinal.continuum)
    (φ : Erdos501.FOL.L.BoundedFormula Empty (n + 1)) (p : Fin n → Ordinal)
    (e : ι → bSet (Scotts.Cohen.Algebra I)) (A x : bSet (Scotts.Cohen.Algebra I))
    (hdef : (⊤ : Scotts.Cohen.Algebra I) ≤ Expanded.uniqueDefinitionValue (Erdos501.FOL.tr φ)
      (Erdos501.FOL.dvecOfCtx (fun i => (check (p i).toPSet :
        bSet (Scotts.Cohen.Algebra I)))) A)
    (he : (⊤ : Scotts.Cohen.Algebra I) ≤ A =ᴮ Scotts.Cohen.familyName e)
    (hx : (⊤ : Scotts.Cohen.Algebra I) ≤ x ∈ᴮ A) :
    Cardinal.mk (((Scotts.Cohen.Algebra I) ≃o (Scotts.Cohen.Algebra I)) ⧸
      nameStabilizer x) ≤ Cardinal.continuum :=
  check_defined_stabilizer_cardinal_le_continuum (Scotts.Cohen.ccc I)
    (Scotts.Cohen.algebra_cardinal_le_continuum hI) hι φ (fun i => (p i).toPSet)
    e A x hdef he hx

end Scotts.Forcing.DefinableFamilies
end Mod_Scotts_Forcing_DefinableFamilies

section Mod_Scotts_Forcing_EvaluationCertificates
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! Actual Boolean semantics of the literal evaluation certificate, together
with the set-sized graph of the code-driven recursion. -/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.EvaluationCertificates

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

noncomputable def totalValue (D f : bSet β) : β :=
  ⨅ d : bSet β, imp (d ∈ᴮ D) (⨆ V : bSet β,
    (pair d V ∈ᴮ f) ⊓ ⨅ W : bSet β, imp (pair d W ∈ᴮ f) (W =ᴮ V))

noncomputable def shapeValue (D f : bSet β) : β :=
  ⨅ z : bSet β, imp (z ∈ᴮ f) (⨆ d : bSet β, (d ∈ᴮ D) ⊓
    ⨆ V : bSet β, z =ᴮ pair d V)

noncomputable def closedValue (D : bSet β) : β :=
  ⨅ d : bSet β, imp (d ∈ᴮ D) (⨅ a : bSet β, ⨅ b : bSet β,
    imp (pair a b ∈ᴮ d) (a ∈ᴮ D))

noncomputable def stepValue (H D f d z : bSet β) : β :=
  ⨆ a : bSet β, (a ∈ᴮ D) ⊓ ⨆ b : bSet β,
    (b ∈ᴮ H) ⊓ ((pair a b ∈ᴮ d) ⊓ (pair a z ∈ᴮ f))

noncomputable def recursionValue (H D f : bSet β) : β :=
  ⨅ d : bSet β, ⨅ V : bSet β, imp (pair d V ∈ᴮ f)
    (⨅ z : bSet β, _root_.biimp (z ∈ᴮ V) (stepValue H D f d z))

noncomputable def graphValue (H D f : bSet β) : β :=
  totalValue D f ⊓ (shapeValue D f ⊓ (closedValue D ⊓ recursionValue H D f))

noncomputable def evaluatesValue (H c x : bSet β) : β :=
  ⨆ D : bSet β, ⨆ f : bSet β, graphValue H D f ⊓ ((c ∈ᴮ D) ⊓ (pair c x ∈ᴮ f))

section Formula

open Fol Erdos501.FOL Scotts.FOL.NameEvaluation

private theorem material_biimp (a b : β) : _root_.biimp a b = bihimp a b := by
  simp only [_root_.biimp, bihimp, himp_eq, imp, sup_comm, inf_comm]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem evaluationGraphFormula_realize (H D f : bSet β) :
    boolean_realize_bounded_formula (S := V β) (.cons f (.cons D (.cons H .nil)))
      (tr evaluationGraphFormula) .nil = graphValue H D f := by
  simp only [evaluationGraphFormula, evaluationGraphF, appF,
    allIn, exIn, allF, exF, andF, impF, iffF, memF, eqF, varT, pairT,
    tr_inf, tr_equal, tr_iff, tr, trT,
    FirstOrder.Language.Relations.boundedFormula₂, FirstOrder.Language.Relations.boundedFormula,
    Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, dif_pos,
    Matrix.cons_val_zero, Matrix.cons_val_one,
    boolean_realize_bounded_formula_and, boolean_realize_bounded_formula_biimp,
    boolean_realize_bounded_formula_mem', boolean_realize_bounded_formula,
    boolean_realize_bounded_term_pair', boolean_realize_bounded_term, DVec.nth, V_forall, V_eq,
    imp_bot, compl_iInf, compl_compl]
  simp only [← material_biimp]
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem evaluatesFormula_realize (H c x : bSet β) :
    boolean_realize_bounded_formula (S := V β) (.cons x (.cons c (.cons H .nil)))
      (tr evaluatesFormula) .nil = evaluatesValue H c x := by
  simp only [evaluatesFormula, evaluatesF, evaluationGraphF, appF,
    allIn, exIn, allF, exF, andF, impF, iffF, memF, eqF, varT, pairT,
    tr_inf, tr_equal, tr_iff, tr, trT,
    FirstOrder.Language.Relations.boundedFormula₂, FirstOrder.Language.Relations.boundedFormula,
    Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, dif_pos,
    Matrix.cons_val_zero, Matrix.cons_val_one,
    boolean_realize_bounded_formula_and, boolean_realize_bounded_formula_biimp,
    boolean_realize_bounded_formula_mem', boolean_realize_bounded_formula,
    boolean_realize_bounded_term_pair', boolean_realize_bounded_term, DVec.nth, V_forall, V_eq,
    imp_bot, compl_iInf, compl_compl]
  simp only [← material_biimp]
  rfl

end Formula

/-- The graph on a specified ground set domain; there is no proper-class index. -/
noncomputable def evalGraph (H : bSet β) (D : PSet) : bSet β :=
  .mk D.Type (fun i => pair (check (D.Func i)) (evalCode H (D.Func i))) (fun _ => ⊤)

theorem mem_evalGraph (H z : bSet β) (D : PSet) :
    z ∈ᴮ evalGraph H D =
      ⨆ i : D.Type, z =ᴮ pair (check (D.Func i)) (evalCode H (D.Func i)) := by
  simp only [evalGraph, bSet.mem, top_inf_eq]

theorem evalGraph_at_check (H x : bSet β) (D d : PSet) (hd : d ∈ D) :
    pair (check d) x ∈ᴮ evalGraph H D = x =ᴮ evalCode H d := by
  rw [mem_evalGraph]
  apply le_antisymm
  · apply iSup_le
    intro i
    by_cases hi : PSet.Equiv d (D.Func i)
    · have he := evalCode_eq_of_equiv H d (D.Func i) hi
      exact bv_trans (pair_eq_pair_iff.mp le_rfl).2 (le_top.trans (bv_symm he))
    · exact ((pair_eq_pair_iff.mp le_rfl).1.trans_eq
        (check_bv_eq_bot_of_not_equiv hi)).trans bot_le
  · obtain ⟨i, hi⟩ := hd
    apply le_iSup_of_le i
    apply pair_congr (check_bv_eq hi)
    exact bv_trans le_rfl (le_top.trans (evalCode_eq_of_equiv H d (D.Func i) hi))

private theorem total_at_check (H : bSet β) (D d : PSet) (hd : d ∈ D) (y : bSet β) :
    (y =ᴮ check d) ≤ ⨆ V : bSet β,
      (pair y V ∈ᴮ evalGraph H D) ⊓
        ⨅ W : bSet β, imp (pair y W ∈ᴮ evalGraph H D) (W =ᴮ V) := by
  apply le_iSup_of_le (evalCode H d)
  apply le_inf
  · exact subst_congr_mem_left' (bv_symm (pair_congr le_rfl bv_refl))
      (le_top.trans (show (⊤ : β) ≤ pair (check d) (evalCode H d) ∈ᴮ evalGraph H D by
        rw [evalGraph_at_check H _ D d hd]
        exact bv_refl))
  · apply le_iInf
    intro W
    rw [← deduction]
    have hw := subst_congr_mem_left' (pair_congr inf_le_left bv_refl)
      (show (y =ᴮ check d) ⊓ (pair y W ∈ᴮ evalGraph H D) ≤
        pair y W ∈ᴮ evalGraph H D from inf_le_right)
    simpa only [evalGraph_at_check H W D d hd] using hw

theorem evalGraph_total (H : bSet β) (D : PSet) :
    (⊤ : β) ≤ totalValue (check D) (evalGraph H D) := by
  apply le_iInf
  intro d
  rw [← deduction, top_inf_eq, check_unfold, mem_unfold]
  apply iSup_le
  intro i
  change (⊤ : β) ⊓ (d =ᴮ check (D.Func i)) ≤ _
  rw [top_inf_eq]
  exact total_at_check H D (D.Func i) (PSet.func_mem D i) d

theorem evalGraph_shape (H : bSet β) (D : PSet) :
    (⊤ : β) ≤ shapeValue (check D) (evalGraph H D) := by
  apply le_iInf
  intro z
  rw [← deduction, top_inf_eq, mem_evalGraph]
  apply iSup_le
  intro i
  apply le_iSup_of_le (check (D.Func i))
  apply le_inf (le_top.trans (check_mem (PSet.func_mem D i)))
  exact le_iSup_of_le (evalCode H (D.Func i)) le_rfl

end Scotts.Forcing.EvaluationCertificates
end Mod_Scotts_Forcing_EvaluationCertificates

section Mod_Scotts_Forcing_HomomorphismNames
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! Complete Boolean homomorphisms act recursively on actual names. Atomic
covariance holds without surjectivity; no covariance of unrestricted quantifiers
is asserted. These facts are used to reconstruct a local Boolean isomorphism
from evaluation at another generic-filter presentation. -/

namespace Scotts.Forcing

open bSet
open scoped Flypitch

universe u
variable {β γ δ : Type u}
  [NontrivialCompleteBooleanAlgebra β] [NontrivialCompleteBooleanAlgebra γ]
  [NontrivialCompleteBooleanAlgebra δ]

/-- Apply a complete Boolean homomorphism to every coefficient of a name. -/
noncomputable def homName (j : CompleteLatticeHom β γ) : bSet β → bSet γ
  | .mk α A B => .mk α (fun i => homName j (A i)) (fun i => j (B i))

@[simp] theorem homName_mk (j : CompleteLatticeHom β γ) {α : Type u}
    (A : α → bSet β) (B : α → β) :
    homName j (.mk α A B) = .mk α (fun i => homName j (A i)) (fun i => j (B i)) := rfl

@[simp] theorem homName_id (x : bSet β) : homName (CompleteLatticeHom.id β) x = x := by
  induction x with
  | mk α A B ih => simp only [homName_mk, ih, CompleteLatticeHom.id_apply]

@[simp] theorem homName_comp (j : CompleteLatticeHom β γ) (k : CompleteLatticeHom γ δ)
    (x : bSet β) : homName k (homName j x) = homName (k.comp j) x := by
  induction x with
  | mk α A B ih => simp only [homName_mk, ih, CompleteLatticeHom.comp_apply]

theorem hom_map_imp (j : CompleteLatticeHom β γ) (a b : β) :
    j (imp a b) = imp (j a) (j b) := by
  simp only [imp, map_sup, map_compl']

/-- Atomic equality covariance is a theorem about the recursive name lift. -/
theorem homName_bv_eq (j : CompleteLatticeHom β γ) (x y : bSet β) :
    homName j x =ᴮ homName j y = j (x =ᴮ y) := by
  induction x generalizing y with
  | mk α A B ih =>
    cases y with
    | mk α' A' B' =>
      simp only [homName_mk, bv_eq, map_inf, map_iInf, map_iSup, hom_map_imp, ih]

theorem homName_mem (j : CompleteLatticeHom β γ) (x y : bSet β) :
    homName j x ∈ᴮ homName j y = j (x ∈ᴮ y) := by
  cases y with
  | mk α A B =>
    simp only [homName_mk, bSet.mem, homName_bv_eq, map_iSup, map_inf]

theorem homName_subset (j : CompleteLatticeHom β γ) (x y : bSet β) :
    homName j x ⊆ᴮ homName j y = j (x ⊆ᴮ y) := by
  cases x with
  | mk α A B =>
    simp only [homName_mk, bSet.subset, homName_mem, map_iInf, hom_map_imp]

@[simp] theorem homName_check (j : CompleteLatticeHom β γ) (x : PSet.{u}) :
    homName j (check x) = check x := by
  induction x with
  | mk α A ih => simp only [check, homName_mk, ih, map_top]

/-- For an automorphism this lift is the existing actual name action. -/
@[simp] theorem homName_orderIso (σ : β ≃o β) (x : bSet β) :
    homName (CompleteLatticeHom.OrderIso.toCompleteLatticeHom σ) x = mapName σ x := by
  induction x with
  | mk α A B ih => simp only [homName_mk, mapName_mk, ih]; rfl

/-- Evaluating a ground code at a filter with membership values `j b` is the
homomorphic lift of evaluation at the canonical generic filter. -/
theorem evalCode_eq_homName (j : CompleteLatticeHom β β) (H : bSet β)
    (hj : ∀ b : β, check (coefficientCode b) ∈ᴮ H = j b) (c : PSet.{u}) :
    evalCode H c = homName j (evalCode genericFilterName c) := by
  rw [evalCode.eq_def H c, evalCode.eq_def genericFilterName c, homName_mk]
  congr 1
  · funext e
    exact evalCode_eq_homName j H hj e.child
  · funext e
    rw [hj, code_mem_genericFilterName]
termination_by c.rank
decreasing_by exact CodeEntry.child_rank_lt _

end Scotts.Forcing
end Mod_Scotts_Forcing_HomomorphismNames

section Mod_Scotts_Cohen_RelativeReading
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! Relative homogeneity for actual truth values. Invariance under toggles
outside a coordinate set is equivalent to dependence on that set. Consequently
the truth value of membership in an arbitrary-rank invariant name lies in the
factor generated by its stabilizer support and the input real's support.

This is a statement about truth values, not descent of arbitrary-rank names to
an intermediate universe. It supplies a factor reading for a fixed name and
input; identifying traces at all generic inputs over a common base remains a
separate forcing argument. -/

namespace Scotts.Cohen

open Set bSet Scotts.Forcing
open scoped Flypitch

universe u
variable {I : Type u}

/-- Toggles outside `s` already detect literal coordinate dependence. -/
theorem supports_of_toggle_fixed {s : Set I} {b : Algebra I}
    (h : ∀ t : Set I, Disjoint s t → toggleAuto t b = b) : Supports s b.val := by
  classical
  intro x y hxy
  let t : Set I := {i | ¬ (i ∈ x ↔ i ∈ y)}
  have hst : Disjoint s t := Set.disjoint_left.mpr fun i hi hit => hit (hxy i hi)
  have htoggle : toggle t x = y := by
    ext i
    by_cases hx : i ∈ x <;> by_cases hy : i ∈ y <;> simp [toggle, t, hx, hy]
  have he := Set.ext_iff.mp (congrArg Subtype.val (h t hst)) x
  change (toggle t x ∈ b.val ↔ x ∈ b.val) at he
  rwa [htoggle, Iff.comm] at he

theorem supports_iff_toggle_fixed (s : Set I) (b : Algebra I) :
    Supports s b.val ↔ ∀ t : Set I, Disjoint s t → toggleAuto t b = b :=
  ⟨fun hb _ ht => toggleAuto_eq_of_support hb ht, supports_of_toggle_fixed⟩

/-- Boolean equality of the parameters suffices; literal equality of names is
not needed for invariant membership truth values. -/
theorem mem_value_fixed_of_names_fixed (σ : Algebra I ≃o Algebra I)
    {x y : bSet (Algebra I)}
    (hx : (⊤ : Algebra I) ≤ mapName σ x =ᴮ x)
    (hy : (⊤ : Algebra I) ≤ mapName σ y =ᴮ y) :
    σ (x ∈ᴮ y) = x ∈ᴮ y := by
  rw [← mapName_mem]
  apply le_antisymm
  · exact mem_congr (le_top.trans hx) (le_top.trans hy) le_rfl
  · exact mem_congr (le_top.trans (bv_symm hx)) (le_top.trans (bv_symm hy)) le_rfl

/-- Membership in an invariant arbitrary-rank name is read on the union of
the two sets of coordinates fixing the names. -/
theorem mem_value_support_of_toggle_fixed {s t : Set I}
    {x y : bSet (Algebra I)}
    (hx : ∀ a : Set I, Disjoint s a →
      (⊤ : Algebra I) ≤ mapName (toggleAuto a) x =ᴮ x)
    (hy : ∀ a : Set I, Disjoint t a →
      (⊤ : Algebra I) ≤ mapName (toggleAuto a) y =ᴮ y) :
    Supports (s ∪ t) (x ∈ᴮ y).val := by
  apply supports_of_toggle_fixed
  intro a ha
  exact mem_value_fixed_of_names_fixed _
    (hx a (Set.disjoint_union_left.mp ha).1)
    (hy a (Set.disjoint_union_left.mp ha).2)

/-- The full pointwise fixer of a coordinate factor contains every toggle
outside those coordinates. -/
theorem toggle_fixed_of_factor_fixed {s : Set I} {y : bSet (Algebra I)}
    (hy : ∀ σ : Algebra I ≃o Algebra I,
      (∀ b : coordinateFactor s, σ b.val = b.val) →
      (⊤ : Algebra I) ≤ mapName σ y =ᴮ y)
    (a : Set I) (ha : Disjoint s a) :
    (⊤ : Algebra I) ≤ mapName (toggleAuto a) y =ᴮ y :=
  hy _ fun b => toggleAuto_eq_of_support b.property ha

/-- A real input and an arbitrary-rank name fixed over a countable factor have
a membership truth value in a countable factor. No hereditary support of the
second name is asserted. -/
theorem exists_countable_factor_membership {s : Set I} (hs : s.Countable)
    {r y : bSet (Algebra I)} (hr : (⊤ : Algebra I) ≤ r ⊆ᴮ bSet.omega)
    (hy : ∀ σ : Algebra I ≃o Algebra I,
      (∀ b : coordinateFactor s, σ b.val = b.val) →
      (⊤ : Algebra I) ≤ mapName σ y =ᴮ y) :
    ∃ (t : Set I) (b : Algebra t), s ⊆ t ∧ t.Countable ∧
      coordinateEmbed t b = r ∈ᴮ y := by
  obtain ⟨a, hac, ha⟩ := exists_countable_toggle_fixed_support hr
  have hv : Supports (a ∪ s) (r ∈ᴮ y).val :=
    mem_value_support_of_toggle_fixed ha (toggle_fixed_of_factor_fixed hy)
  refine ⟨a ∪ s, (coordinateFactorIso (a ∪ s)).symm ⟨r ∈ᴮ y, hv⟩,
    Set.subset_union_right, hac.union hs, ?_⟩
  exact coordinateEmbed_factorIso_symm _ _

section GroundFormula

open Fol
open Scotts.Forcing.GroundStructure

variable {J : Type}

private theorem ground_realize_congr_top {n : ℕ}
    (φ : bounded_formula language n) (v w : DVec (bSet (Algebra J)) n)
    (h : ∀ i : Fin n, (⊤ : Algebra J) ≤ v.nth i.val i.isLt =ᴮ w.nth i.val i.isLt) :
    realize φ v = realize φ w := by
  have hf : ∀ v w : DVec (bSet (Algebra J)) n,
      (∀ i : Fin n, (⊤ : Algebra J) ≤ v.nth i.val i.isLt =ᴮ w.nth i.val i.isLt) →
      realize φ v ≤ realize φ w := by
    intro v w hvw
    have he : (⊤ : Algebra J) ≤ ⨅ i : Fin n,
        (model (Algebra J)).eq (v.nth i.val i.isLt) (w.nth i.val i.isLt) :=
      le_iInf hvw
    exact (le_inf (le_top.trans he) le_rfl).trans
      (boolean_realize_bounded_formula_congr (S := model (Algebra J))
        inferInstance v w φ .nil)
  exact le_antisymm (hf v w h) (hf w v fun i => bv_symm (h i))

/-- Relative homogeneity applies to formulas with the actual original-ground
predicate as well as all the set-theoretic function symbols. Only the displayed
parameters must be fixed; quantifiers still range over all Boolean names. -/
theorem ground_formula_value_support {n : ℕ} (s : Set J)
    (φ : bounded_formula language n) (v : DVec (bSet (Algebra J)) n)
    (hv : ∀ a : Set J, Disjoint s a → ∀ i : Fin n,
      (⊤ : Algebra J) ≤ mapName (toggleAuto a) (v.nth i.val i.isLt) =ᴮ
        v.nth i.val i.isLt) :
    Supports s (realize φ v).val := by
  apply supports_of_toggle_fixed
  intro a ha
  rw [← realize_covariance]
  apply ground_realize_congr_top
  intro i
  rw [DVec.map_nth]
  exact hv a ha i

/-- The supported truth value is represented by an actual regular-open
element of the coordinate factor, with equality after the canonical embedding. -/
theorem ground_formula_value_in_factor {n : ℕ} (s : Set J)
    (φ : bounded_formula language n) (v : DVec (bSet (Algebra J)) n)
    (hv : ∀ a : Set J, Disjoint s a → ∀ i : Fin n,
      (⊤ : Algebra J) ≤ mapName (toggleAuto a) (v.nth i.val i.isLt) =ᴮ
        v.nth i.val i.isLt) :
    ∃ b : Algebra s, coordinateEmbed s b = realize φ v := by
  exact ⟨(coordinateFactorIso s).symm ⟨realize φ v,
    ground_formula_value_support s φ v hv⟩, coordinateEmbed_factorIso_symm s _⟩

end GroundFormula

end Scotts.Cohen
end Mod_Scotts_Cohen_RelativeReading

section Mod_Scotts_Forcing_GroundDefinitions
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Genuine definitions using the original-ground predicate

Uniqueness in the expanded first-order structure gives semantic invariance of
actual names. The local version allows parameters fixed only below the condition.
-/

open Fol bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.GroundStructure

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

noncomputable def definitionValue {n} (φ : bounded_formula language (n + 1))
    (p : DVec (bSet β) n) (x : bSet β) : β := realize φ (.cons x p)

noncomputable def uniqueDefinitionValue {n} (φ : bounded_formula language (n + 1))
    (p : DVec (bSet β) n) (x : bSet β) : β :=
  definitionValue φ p x ⊓ ⨅ y : bSet β, imp (definitionValue φ p y) (y =ᴮ x)

def uniqueDefinitionFormula {n} (φ : bounded_formula language (n + 1)) :
    bounded_formula language (n + 1) :=
  bd_and φ (bd_all (bd_imp (φ ↑ᶠᵇ' 1 # 1)
    (bd_equal (bd_var ⟨0, by omega⟩) (bd_var ⟨1, by omega⟩))))

theorem uniqueDefinitionFormula_realize {n} (φ : bounded_formula language (n + 1))
    (p : DVec (bSet β) n) (x : bSet β) :
    realize (uniqueDefinitionFormula φ) (.cons x p) = uniqueDefinitionValue φ p x := by
  unfold realize uniqueDefinitionFormula
  erw [boolean_realize_bounded_formula_and]
  change definitionValue φ p x ⊓ (⨅ y : bSet β,
    imp (boolean_realize_bounded_formula (S := model β) (.cons y (.cons x p))
      (φ ↑ᶠᵇ' 1 # 1) .nil) (y =ᴮ x)) = _
  apply congrArg (fun b => definitionValue φ p x ⊓ b)
  apply iInf_congr
  intro y
  congr 1
  exact boolean_realize_bounded_formula_insert_lift (S := model β)
    (.cons y p) x 1 (by omega) φ .nil

theorem definitionValue_covariance (σ : β ≃o β) {n}
    (φ : bounded_formula language (n + 1)) (p : DVec (bSet β) n) (x : bSet β) :
    definitionValue φ (DVec.map (mapName σ) p) (mapName σ x) =
      σ (definitionValue φ p x) := realize_covariance σ φ (.cons x p)

theorem uniquely_defined_fixed_of_forced_parameters {n} (σ : β ≃o β)
    (φ : bounded_formula language (n + 1)) (p : DVec (bSet β) n) (x : bSet β)
    {Γ : β} (hΓ : σ Γ = Γ)
    (hp : ∀ i : Fin n, Γ ≤ mapName σ (p.nth i.val i.isLt) =ᴮ p.nth i.val i.isLt)
    (hdef : Γ ≤ uniqueDefinitionValue φ p x) : Γ ≤ mapName σ x =ᴮ x := by
  have htrue : Γ ≤ definitionValue φ p x := hdef.trans inf_le_left
  have hmapped : Γ ≤ definitionValue φ (DVec.map (mapName σ) p) (mapName σ x) := by
    rw [definitionValue_covariance, ← hΓ]
    exact σ.monotone htrue
  have henv : Γ ≤ ⨅ i : Fin (n + 1), (model β).eq
      ((DVec.cons (mapName σ x) (DVec.map (mapName σ) p)).nth i.val i.isLt)
      ((DVec.cons (mapName σ x) p).nth i.val i.isLt) := by
    apply le_iInf
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact bv_refl
    · change Γ ≤ (DVec.map (mapName σ) p).nth j.val j.isLt =ᴮ p.nth j.val j.isLt
      rw [DVec.map_nth]
      exact hp j
  have himage : Γ ≤ definitionValue φ p (mapName σ x) :=
    (le_inf henv hmapped).trans
      (boolean_realize_bounded_formula_congr (S := model β) inferInstance
        (.cons (mapName σ x) (DVec.map (mapName σ) p)) (.cons (mapName σ x) p) φ .nil)
  have huni : Γ ≤ imp (definitionValue φ p (mapName σ x)) (mapName σ x =ᴮ x) :=
    (hdef.trans inf_le_right).trans (iInf_le _ (mapName σ x))
  exact (le_inf huni himage).trans bv_imp_elim

theorem uniquely_defined_check_fixed {n} (σ : β ≃o β)
    (φ : bounded_formula language (n + 1)) (p : Fin n → PSet) (x : bSet β)
    {Γ : β} (hΓ : σ Γ = Γ)
    (hdef : Γ ≤ uniqueDefinitionValue φ
      (Erdos501.FOL.dvecOfCtx (fun i => (check (p i) : bSet β))) x) :
    Γ ≤ mapName σ x =ᴮ x := by
  apply uniquely_defined_fixed_of_forced_parameters σ φ _ x hΓ _ hdef
  intro i
  have h := Expanded.check_context_fixed σ p
  have hi := congrArg (fun v : DVec (bSet β) n => v.nth i.val i.isLt) h
  simp only [DVec.map_nth] at hi
  rw [hi]
  exact bv_refl

end Scotts.Forcing.GroundStructure
end Mod_Scotts_Forcing_GroundDefinitions

section Mod_Scotts_Forcing_LocalHomomorphismAutomorphisms
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! A complete Boolean homomorphism that is locally surjective agrees locally
with a full automorphism. The proof separates two principal ideals and swaps
them; on a piece where no separating coefficient exists, the identity works. -/

namespace Scotts.Forcing

universe u
variable {β : Type u} [CompleteBooleanAlgebra β]

theorem exists_separating_coefficient (j : CompleteLatticeHom β β) (p : β)
    (hne : ¬ ∀ b : β, p ⊓ j b = p ⊓ b) :
    ∃ a : β, (p ⊓ j a) ⊓ aᶜ ≠ ⊥ := by
  classical
  by_contra hn
  have hz : ∀ a : β, (p ⊓ j a) ⊓ aᶜ = ⊥ := by simpa only [not_exists, not_not] using hn
  have hle : ∀ a : β, p ⊓ j a ≤ a := fun a =>
    disjoint_compl_right_iff.mp (disjoint_iff.mpr (hz a))
  apply hne
  intro b
  apply le_antisymm (le_inf inf_le_left (hle b))
  apply le_inf inf_le_left
  apply disjoint_compl_right_iff.mp
  apply disjoint_iff.mpr
  apply le_antisymm _ bot_le
  have hh : p ⊓ (j b)ᶜ ≤ bᶜ := by simpa only [map_compl'] using hle bᶜ
  calc
    (p ⊓ b) ⊓ (j b)ᶜ = (p ⊓ (j b)ᶜ) ⊓ b := by ac_rfl
    _ ≤ bᶜ ⊓ b := inf_le_inf_right b hh
    _ = ⊥ := compl_inf_eq_bot

theorem exists_local_auto_of_principal_hom
    (j : CompleteLatticeHom β β) (p d : β) (e : Set.Iic d ≃o Set.Iic p)
    (he : ∀ b : Set.Iic d, (e b).val = p ⊓ j b.val) (hp : p ≠ ⊥) :
    ∃ q : β, q ≠ ⊥ ∧ q ≤ p ∧ ∃ σ : β ≃o β, ∀ b : β, q ⊓ j b = q ⊓ σ b := by
  classical
  by_cases hid : ∀ b : β, p ⊓ j b = p ⊓ b
  · exact ⟨p, hp, le_rfl, OrderIso.refl β, hid⟩
  obtain ⟨a, ha⟩ := exists_separating_coefficient j p hid
  let q := (p ⊓ j a) ⊓ aᶜ
  have hqp : q ≤ p := inf_le_left.trans inf_le_left
  let v : Set.Iic p := ⟨q, hqp⟩
  let w : Set.Iic d := e.symm v
  have hew : (e w).val = q := congrArg Subtype.val (e.apply_symm_apply v)
  have htop : p ⊓ j d = p := by
    rw [← he ⟨d, le_rfl⟩]
    exact congrArg Subtype.val (map_top e)
  have hea : (e ⟨d ⊓ a, inf_le_left⟩).val = p ⊓ j a := by
    rw [he, map_inf, ← inf_assoc, htop]
  have hwa : w.val ≤ a := by
    have hh : e w ≤ e ⟨d ⊓ a, inf_le_left⟩ := by
      change (e w).val ≤ (e ⟨d ⊓ a, inf_le_left⟩).val
      rw [hew, hea]
      exact inf_le_left
    have hh' : w.val ≤ d ⊓ a := e.le_iff_le.mp hh
    exact hh'.trans inf_le_right
  have hwq : Disjoint w.val (e w).val :=
    disjoint_compl_right.mono hwa (by rw [hew]; exact inf_le_right)
  let σ := swapPrincipal hwq (restrictPrincipalIso e w)
  have hσ : ∀ b : Set.Iic w.val,
      σ b.val = (e ⟨b.val, b.property.trans w.property⟩).val :=
    swapPrincipal_apply_left hwq (restrictPrincipalIso e w)
  have hσw : σ w.val = q := (hσ ⟨w.val, le_rfl⟩).trans hew
  refine ⟨q, ha, hqp, σ, fun b => ?_⟩
  calc
    q ⊓ j b = (p ⊓ j w.val) ⊓ j b := by rw [← he w, hew]
    _ = p ⊓ j (b ⊓ w.val) := by rw [map_inf]; ac_rfl
    _ = (e ⟨b ⊓ w.val, inf_le_right.trans w.property⟩).val :=
      (he ⟨b ⊓ w.val, inf_le_right.trans w.property⟩).symm
    _ = σ (b ⊓ w.val) := (hσ ⟨b ⊓ w.val, inf_le_right⟩).symm
    _ = q ⊓ σ b := by rw [map_inf, hσw, inf_comm]

theorem exists_local_auto_of_local_surjective
    (j : CompleteLatticeHom β β) (p : β) (hp : p ≠ ⊥)
    (hsurj : ∀ c : β, c ≤ p → ∃ b : β, p ⊓ j b = c) :
    ∃ q : β, q ≠ ⊥ ∧ q ≤ p ∧ ∃ σ : β ≃o β, ∀ b : β, q ⊓ j b = q ⊓ σ b := by
  obtain ⟨d, e, he⟩ := exists_principal_iso_of_local_surjective j p hsurj
  exact exists_local_auto_of_principal_hom j p d e he hp

end Scotts.Forcing
end Mod_Scotts_Forcing_LocalHomomorphismAutomorphisms

section Mod_Scotts_Forcing_ProductMemberMixtures
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! Local countable mixture codes for arbitrary-rank members of families in
the closed–CCC product. Coefficients are clipped by the retained condition,
so compatibility is genuinely global. No global orbit or index bound follows. -/

namespace Scotts.Forcing.ProductMemberMixtures

open Set bSet Flypitch Flypitch.RegularOpens ProductAlgebra
open Scotts.Cohen (familyName mem_familyName codedMixture equality_coefficients_compatible)
open scoped Flypitch

set_option backward.isDefEq.respectTransparency false

universe u v
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
variable [Nonempty X] [Nonempty Y] {ι : Type (max u v)}

abbrev Code (Y : Type v) [TopologicalSpace Y] (ι : Type (max u v)) :=
  ℕ → RegularOpens Y × ι

noncomputable def coefficient (Γ : Algebra X Y) (c : Code Y ι) (n : ℕ) : Algebra X Y :=
  Γ ⊓ rightHom (c n).1

noncomputable def name (Γ : Algebra X Y) (e : ι → bSet (Algebra X Y))
    (c : Code Y ι) : bSet (Algebra X Y) :=
  codedMixture e (fun n => (coefficient Γ c n, (c n).2))

/-- The code records the actual equality coefficients on the whole retained
condition, and those coefficients cover that condition. -/
structure Reading (e : ι → bSet (Algebra X Y)) (x : bSet (Algebra X Y))
    (Γ : Algebra X Y) (c : Code Y ι) : Prop where
  coefficient_eq : ∀ n, coefficient Γ c n = Γ ⊓ (x =ᴮ e (c n).2)
  cover : (⨆ n, coefficient Γ c n) = Γ

theorem Reading.compatible {e : ι → bSet (Algebra X Y)} {x : bSet (Algebra X Y)}
    {Γ : Algebra X Y} {c : Code Y ι} (h : Reading e x Γ c) (m n : ℕ) :
    coefficient Γ c m ⊓ coefficient Γ c n ≤ e (c m).2 =ᴮ e (c n).2 := by
  rw [h.coefficient_eq m, h.coefficient_eq n]
  exact (inf_le_inf inf_le_right inf_le_right).trans
    (equality_coefficients_compatible e x (c m).2 (c n).2)

theorem Reading.mixture_eq_entry {e : ι → bSet (Algebra X Y)} {x : bSet (Algebra X Y)}
    {Γ : Algebra X Y} {c : Code Y ι} (h : Reading e x Γ c) (n : ℕ) :
    coefficient Γ c n ≤ name Γ e c =ᴮ e (c n).2 :=
  mixing_lemma' (fun n : ULift.{max u v} ℕ => coefficient Γ c n.down)
    (fun n => e (c n.down).2) (fun m n => h.compatible m.down n.down) ⟨n⟩

theorem Reading.eq_mixture {e : ι → bSet (Algebra X Y)} {x : bSet (Algebra X Y)}
    {Γ : Algebra X Y} {c : Code Y ι} (h : Reading e x Γ c) :
    Γ ≤ x =ᴮ name Γ e c := by
  apply h.cover.ge.trans
  apply iSup_le
  intro n
  exact bv_trans ((h.coefficient_eq n).le.trans inf_le_right) (bv_symm (h.mixture_eq_entry n))

theorem Reading.mono {e : ι → bSet (Algebra X Y)} {x : bSet (Algebra X Y)}
    {Γ Δ : Algebra X Y} {c : Code Y ι} (h : Reading e x Γ c) (hΔ : Δ ≤ Γ) :
    Reading e x Δ c := by
  constructor
  · intro n
    have he := congrArg (fun z : Algebra X Y => Δ ⊓ z) (h.coefficient_eq n)
    simpa only [coefficient, ← inf_assoc, inf_eq_left.mpr hΔ] using he
  · have he := congrArg (fun z : Algebra X Y => Δ ⊓ z) h.cover
    simpa only [inf_iSup_eq, coefficient, ← inf_assoc, inf_eq_left.mpr hΔ] using he

/-- The same native sequence code identifies its members on the overlap of
their reading conditions, without any global orbit-class conclusion. -/
theorem Reading.eq_on_overlap {e : ι → bSet (Algebra X Y)} {x y : bSet (Algebra X Y)}
    {Γ Δ : Algebra X Y} {c : Code Y ι} (hx : Reading e x Γ c) (hy : Reading e y Δ c) :
    Γ ⊓ Δ ≤ x =ᴮ y :=
  bv_trans (hx.mono inf_le_left).eq_mixture (bv_symm (hy.mono inf_le_right).eq_mixture)

/-- The membership condition is arbitrary. The positive left strengthening
does not assert that its intersection with this condition is positive. -/
theorem exists_local_reading_below [Nonempty ι]
    {D : Set (RegularOpens X)} (hD : DenseOmegaClosed D) (hccc : CCC (RegularOpens Y))
    (e : ι → bSet (Algebra X Y)) (x : bSet (Algebra X Y)) (Γ : Algebra X Y)
    (hx : Γ ≤ x ∈ᴮ familyName e) (a : RegularOpens X) (ha : ⊥ < a) :
    ∃ d : RegularOpens X, d ∈ D ∧ ⊥ < d ∧ d ≤ a ∧ ∃ c : Code Y ι,
      Reading e x (leftHom d ⊓ Γ) c := by
  classical
  let U : ι → Algebra X Y := fun i => Γᶜ ⊔ (x =ᴮ e i)
  have hcover : (⨆ i, U i) = ⊤ := by
    apply top_unique
    rw [← sup_compl_eq_top (x := Γ)]
    apply sup_le
    · rw [mem_familyName] at hx
      exact hx.trans (iSup_mono (fun _ => le_sup_right))
    · exact le_iSup_of_le (Classical.arbitrary ι) le_sup_left
  obtain ⟨d₀, _hd₀D, hd₀, hd₀a, s, hs, hsc⟩ := exists_countable_subcover hD hccc U hcover a ha
  have hleft : ⊥ < leftHom (Y := Y) d₀ := by
    simpa only [rectangle_top_right] using (rectangle_pos_iff d₀ (⊤ : RegularOpens Y)).mpr ⟨hd₀, bot_lt_top⟩
  have hsne : s.Nonempty := by
    by_contra hn
    have hempty : s = ∅ := Set.not_nonempty_iff_eq_empty.mp hn
    simp only [hempty, Set.mem_empty_iff_false, iSup_of_empty, iSup_bot] at hsc
    exact not_le_of_gt hleft hsc
  obtain ⟨f, hf⟩ := hs.exists_surjective hsne
  have hsc' : leftHom (Y := Y) d₀ ≤ ⨆ n : ℕ, U (f n).val := by
    rw [hf.iSup_comp (fun i : s => U i.val), iSup_subtype]
    exact hsc
  obtain ⟨d, hdD, hd, hdd₀, b, hb⟩ := exists_simultaneous_localization hD hccc
    (fun n => x =ᴮ e (f n).val) d₀ hd₀
  let c : Code Y ι := fun n => (b n, (f n).val)
  have hc (n : ℕ) : coefficient (leftHom d ⊓ Γ) c n =
      (leftHom d ⊓ Γ) ⊓ (x =ᴮ e (c n).2) := by
    have he := congrArg (fun z : Algebra X Y => Γ ⊓ z) (hb n).symm
    simpa only [coefficient, c, ← inf_assoc, inf_comm Γ (leftHom d)] using he
  refine ⟨d, hdD, hd, hdd₀.trans hd₀a, c, hc, ?_⟩
  have hΓcover : (leftHom d ⊓ Γ) ≤ ⨆ n : ℕ, x =ᴮ e (f n).val := by
    have hle : leftHom (Y := Y) d ≤ ⨆ n : ℕ, U (f n).val :=
      (OrderHomClass.monotone leftHom hdd₀).trans hsc'
    have he : Γ ⊓ (⨆ n : ℕ, U (f n).val) = Γ ⊓ (⨆ n : ℕ, x =ᴮ e (f n).val) := by
      simp only [inf_iSup_eq, U, inf_sup_left, inf_compl_eq_bot, bot_sup_eq]
    exact (((inf_le_inf_right Γ hle).trans_eq (inf_comm _ _)).trans_eq he).trans inf_le_right
  simp_rw [hc]
  rw [← inf_iSup_eq, inf_eq_left.mpr hΓcover]

/-- A total arbitrary-rank member has an old right-factor sequence code on
a positive left strengthening. All compatibility remains condition-clipped. -/
theorem exists_local_reading {D : Set (RegularOpens X)}
    (hD : DenseOmegaClosed D) (hccc : CCC (RegularOpens Y))
    (e : ι → bSet (Algebra X Y)) (x : bSet (Algebra X Y))
    (hx : (⊤ : Algebra X Y) ≤ x ∈ᴮ familyName e) (a : RegularOpens X) (ha : ⊥ < a) :
    ∃ d : RegularOpens X, d ∈ D ∧ ⊥ < d ∧ d ≤ a ∧ ∃ c : Code Y ι,
      Reading e x (leftHom d) c := by
  have hidx := hx
  rw [mem_familyName] at hidx
  obtain ⟨i, _⟩ := nonzero_inf_of_nonzero_le_supr (show (⊥ : Algebra X Y) < ⊤ from bot_lt_top) hidx
  let : Nonempty ι := ⟨i⟩
  simpa only [inf_top_eq] using exists_local_reading_below hD hccc e x ⊤ hx a ha

/-- Explicit mixture form of the total-member result. -/
theorem exists_local_member_mixture {D : Set (RegularOpens X)}
    (hD : DenseOmegaClosed D) (hccc : CCC (RegularOpens Y))
    (e : ι → bSet (Algebra X Y)) (x : bSet (Algebra X Y))
    (hx : (⊤ : Algebra X Y) ≤ x ∈ᴮ familyName e) (a : RegularOpens X) (ha : ⊥ < a) :
    ∃ d : RegularOpens X, d ∈ D ∧ ⊥ < d ∧ d ≤ a ∧ ∃ c : Code Y ι,
      (∀ m n, coefficient (leftHom d) c m ⊓ coefficient (leftHom d) c n ≤
        e (c m).2 =ᴮ e (c n).2) ∧
      (⨆ n, coefficient (leftHom d) c n) = leftHom d ∧
      leftHom d ≤ x =ᴮ name (leftHom d) e c := by
  obtain ⟨d, hdD, hd, hda, c, hr⟩ := exists_local_reading hD hccc e x hx a ha
  exact ⟨d, hdD, hd, hda, c, hr.compatible, hr.cover, hr.eq_mixture⟩

/-- For membership forced on an arbitrary condition, start inside any positive
rectangle below it. The resulting mixture condition is still a positive
rectangle below that original condition. -/
theorem exists_rectangle_reading {D : Set (RegularOpens X)}
    (hD : DenseOmegaClosed D) (hccc : CCC (RegularOpens Y))
    (e : ι → bSet (Algebra X Y)) (x : bSet (Algebra X Y)) (Γ : Algebra X Y)
    (hx : Γ ≤ x ∈ᴮ familyName e) (a : RegularOpens X) (b : RegularOpens Y)
    (ha : ⊥ < a) (hb : ⊥ < b) (hab : rectangle a b ≤ Γ) :
    ∃ d : RegularOpens X, d ∈ D ∧ ⊥ < d ∧ d ≤ a ∧ ∃ c : Code Y ι,
      Reading e x (rectangle d b) c ∧ (⊥ < rectangle d b) ∧
      rectangle d b ≤ Γ ∧ rectangle d b ≤ x =ᴮ name (rectangle d b) e c := by
  have hidx := hab.trans hx
  rw [mem_familyName] at hidx
  obtain ⟨i, _⟩ := nonzero_inf_of_nonzero_le_supr ((rectangle_pos_iff a b).mpr ⟨ha, hb⟩) hidx
  let : Nonempty ι := ⟨i⟩
  obtain ⟨d, hdD, hd, hda, c, hr⟩ := exists_local_reading_below hD hccc e x Γ hx a ha
  have hdΓ : rectangle d b ≤ Γ :=
    (inf_le_inf (OrderHomClass.monotone leftHom hda) le_rfl).trans hab
  have hr' : Reading e x (rectangle d b) c := hr.mono (le_inf inf_le_left hdΓ)
  exact ⟨d, hdD, hd, hda, c, hr', (rectangle_pos_iff d b).mpr ⟨hd, hb⟩, hdΓ, hr'.eq_mixture⟩

end Scotts.Forcing.ProductMemberMixtures
end Mod_Scotts_Forcing_ProductMemberMixtures

section Mod_Scotts_Arithmetic_Order
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! The canonical linear order of an elementary extension of the naturals,
and identification of its nonstandard part. -/

open FirstOrder FirstOrder.Language

namespace Scotts.Arithmetic.Order

open NoCoinitialSequence

noncomputable section

def lessAt {n : ℕ} (i j : Fin n) : language.Formula (Fin n) := lessFormula.relabel ![i, j]

theorem lessAt_realize {M : Type*} [language.Structure M] {n : ℕ}
    (i j : Fin n) (v : Fin n → M) : (lessAt i j).Realize v ↔ Less (v i) (v j) := by
  rw [lessAt, Formula.realize_relabel]
  have hv : v ∘ ![i, j] = ![v i, v j] := by funext k; fin_cases k <;> rfl
  rw [hv]
  rfl

def transitivityFormula : language.Formula (Fin 3) :=
  (lessAt 0 1).imp ((lessAt 1 2).imp (lessAt 0 2))

theorem transitivityFormula_realize {M : Type*} [language.Structure M] (v : Fin 3 → M) :
    transitivityFormula.Realize v ↔
      (Less (v 0) (v 1) → Less (v 1) (v 2) → Less (v 0) (v 2)) := by
  simp only [transitivityFormula, Formula.realize_imp, lessAt_realize]

theorem less_trans {M : Type*} [language.Structure M]
    (e : ℕ ↪ₑ[language] M) {x y z : M} (hxy : Less x y) (hyz : Less y z) : Less x z := by
  have h := forall_formula_of_elementaryEmbedding e transitivityFormula (fun v =>
    (transitivityFormula_realize v).mpr fun h₁ h₂ =>
      (less_nat _ _).mpr ((less_nat _ _).mp h₁ |>.trans ((less_nat _ _).mp h₂)))
  exact ((transitivityFormula_realize ![x, y, z]).mp (h ![x, y, z])) hxy hyz

def trichotomyFormula : language.Formula (Fin 2) :=
  lessAt 0 1 ⊔ ((Term.var 0).equal (Term.var 1) ⊔ lessAt 1 0)

theorem trichotomyFormula_realize {M : Type*} [language.Structure M] (v : Fin 2 → M) :
    trichotomyFormula.Realize v ↔
      (Less (v 0) (v 1) ∨ v 0 = v 1 ∨ Less (v 1) (v 0)) := by
  simp [trichotomyFormula, Formula.realize_sup, lessAt_realize, Formula.realize_equal]

theorem less_trichotomy {M : Type*} [language.Structure M]
    (e : ℕ ↪ₑ[language] M) (x y : M) : Less x y ∨ x = y ∨ Less y x := by
  have h := forall_formula_of_elementaryEmbedding e trichotomyFormula (fun v =>
    (trichotomyFormula_realize v).mpr (by simp only [less_nat]; exact lt_trichotomy _ _))
  exact (trichotomyFormula_realize ![x, y]).mp (h ![x, y])

/-- The order is derived from arithmetic truth, with no extra order hypothesis. -/
@[instance_reducible] def linearOrder {M : Type*} [language.Structure M]
    (e : ℕ ↪ₑ[language] M) : LinearOrder M where
  le x y := x = y ∨ Less x y
  lt := Less
  le_refl _ := Or.inl rfl
  le_trans x y z hxy hyz := by
    rcases hxy with rfl | hxy
    · exact hyz
    rcases hyz with rfl | hyz
    · exact Or.inr hxy
    · exact Or.inr (less_trans e hxy hyz)
  le_antisymm x y hxy hyx := by
    rcases hxy with hxy | hxy
    · exact hxy
    rcases hyx with hyx | hyx
    · exact hyx.symm
    · exact (less_asymm e hxy hyx).elim
  lt_iff_le_not_ge x y := by
    constructor
    · intro h
      refine ⟨Or.inr h, ?_⟩
      rintro (he | h')
      · subst y
        exact less_irrefl e x h
      · exact less_asymm e h h'
    · rintro ⟨he | h, hn⟩
      · exact (hn (Or.inl he.symm)).elim
      · exact h
  le_total x y := by
    rcases less_trichotomy e x y with h | h | h
    · exact Or.inl (Or.inr h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inr h)
  toDecidableLE := Classical.decRel _

theorem linearOrder_lt_iff {M : Type*} [language.Structure M]
    (e : ℕ ↪ₑ[language] M) (x y : M) :
    @LT.lt M (linearOrder e).toLT x y ↔ Less x y := Iff.rfl

theorem linearOrder_le_iff {M : Type*} [language.Structure M]
    (e : ℕ ↪ₑ[language] M) (x y : M) :
    @LE.le M (linearOrder e).toLE x y ↔ x = y ∨ Less x y := Iff.rfl

def finiteInitialFormula (n : ℕ) : language.Formula ℕ :=
  ((BoundedFormula.relabel ![Sum.inr (0 : Fin 1), Sum.inl n] lessFormula).imp
    (BoundedFormula.iSup fun i : Fin n =>
      (Term.var (Sum.inr (0 : Fin 1)) : language.Term (ℕ ⊕ Fin 1)).bdEqual
        (.var (.inl i.val)))).all

theorem finiteInitialFormula_realize {M : Type*} [language.Structure M]
    (v : ℕ → M) (n : ℕ) :
    (finiteInitialFormula n).Realize v ↔ ∀ x, Less x (v n) → ∃ i : Fin n, x = v i.val := by
  simp only [finiteInitialFormula, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_iSup]
  apply forall_congr'
  intro x
  apply imp_congr
  · rw [BoundedFormula.realize_relabel]
    have h₀ : (Fin.snoc (default : Fin 0 → M) x ∘ Fin.natAdd 1 : Fin 0 → M) = default :=
      Subsingleton.elim _ _
    have h₁ : Sum.elim v (Fin.snoc (default : Fin 0 → M) x ∘ Fin.castAdd 0) ∘
        ![Sum.inr (0 : Fin 1), Sum.inl n] = ![x, v n] := by
      funext i
      fin_cases i <;> rfl
    rw [h₀, h₁]
    rfl
  · apply exists_congr
    intro i
    rfl

theorem below_standard_is_standard {M : Type*} [language.Structure M]
    (e : ℕ ↪ₑ[language] M) (n : ℕ) {x : M} (hx : Less x (e n)) :
    ∃ i : Fin n, x = e i.val := by
  have hnat : (finiteInitialFormula n).Realize (id : ℕ → ℕ) :=
    (finiteInitialFormula_realize id n).mpr fun x hx =>
      ⟨⟨x, (less_nat x n).mp hx⟩, rfl⟩
  have hM := (e.map_formula (finiteInitialFormula n) id).mpr hnat
  exact (finiteInitialFormula_realize e n).mp hM x hx

/-- In an elementary extension of the standard naturals, being above all
standard numerals is exactly being outside the embedded standard copy. -/
theorem infinitelyLarge_iff_not_mem_range {M : Type*} [language.Structure M]
    (e : ℕ ↪ₑ[language] M) (x : M) :
    InfinitelyLarge e x ↔ x ∉ Set.range e := by
  constructor
  · intro h hx
    obtain ⟨n, rfl⟩ := hx
    exact less_irrefl e (e n) (h n)
  · intro h n
    rcases less_trichotomy e (e n) x with hn | hn | hn
    · exact hn
    · exact (h ⟨n, hn⟩).elim
    · obtain ⟨i, hi⟩ := below_standard_is_standard e n hn
      exact (h ⟨i.val, hi.symm⟩).elim

theorem no_countable_coinitial_nonstandard {M : Type*} [language.Structure M]
    (e : ℕ ↪ₑ[language] M) (hs : Scotts.ModelTheory.CountablySaturated language M) :
    letI := linearOrder e
    ¬ ∃ c : ℕ → M, (∀ i, c i ∉ Set.range e) ∧
      ∀ x : M, x ∉ Set.range e → ∃ i, c i ≤ x := by
  let := linearOrder e
  rintro ⟨c, hc, hcoin⟩
  exact no_countable_coinitial_sequence e hs c
    (fun i => (infinitelyLarge_iff_not_mem_range e (c i)).mpr (hc i))
    (fun x hx => hcoin x ((infinitelyLarge_iff_not_mem_range e x).mp hx))

/-- The set form used when the category argument returns a countable
coinitial collection instead of a chosen enumeration. -/
theorem no_countable_coinitial_set {M : Type*} [language.Structure M]
    (e : ℕ ↪ₑ[language] M) (hs : Scotts.ModelTheory.CountablySaturated language M) :
    letI := linearOrder e
    ¬ ∃ A : Set M, A.Countable ∧ (∀ x ∈ A, x ∉ Set.range e) ∧
      ∀ x : M, x ∉ Set.range e → ∃ a ∈ A, a ≤ x := by
  let := linearOrder e
  rintro ⟨A, hA, hns, hcoin⟩
  obtain ⟨x, hx⟩ := exists_infinitelyLarge e hs
  obtain ⟨a, ha, _⟩ := hcoin x ((infinitelyLarge_iff_not_mem_range e x).mp hx)
  obtain ⟨f, hf⟩ := hA.exists_surjective ⟨a, ha⟩
  apply no_countable_coinitial_nonstandard e hs
  refine ⟨fun i => (f i).val, fun i => hns _ (f i).property, ?_⟩
  intro y hy
  obtain ⟨b, hb, hby⟩ := hcoin y hy
  obtain ⟨i, hi⟩ := hf ⟨b, hb⟩
  exact ⟨i, by simpa only [hi] using hby⟩

end

end Scotts.Arithmetic.Order
end Mod_Scotts_Arithmetic_Order


