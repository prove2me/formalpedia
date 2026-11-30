-- Prove2me | Definitions.hex_80.hex_2f.Def_definable_saturated_scotts_07
-- name    : definable_saturated_scotts_07
-- status  : Definition
-- author  : @kmehltretter82
-- created : 2026-11-30T03:09:24.660217+00:00
-- url     : https://prove2.me/theorems/802fb6ea-4496-52c6-9d76-bf3743981a40
-- title:
--   Definable saturated arithmetic: forcing and category library (part 07)
-- statement:
--   Part 07 of the Collapse-Cohen forcing, internal saturated ultrapower, and hereditary category-obstruction development proving the relative consistency of CH with a definable saturated arithmetic isomorphism type having no ordinal-definable copy.
--
--   Includes topologically ordered modules: Scotts.Cohen.CoordinatePresentation, Scotts.Cohen.Automorphisms, Scotts.Cohen.RealCatalogue, Scotts.Forcing.MemberStabilizers, Scotts.Forcing.CollapseGroundFunctions, Scotts.Forcing.FunctionEnumerationGraph, Scotts.Forcing.CodeEvaluation, Scotts.Forcing.GroundAutomorphisms, ... (12 modules).
--
--   **Formalization Note.** Ported under Apache-2.0 from Elliot Glazer's `definable-saturated` (commit `e683bba9e758323b43dd1d6206ed2f6fc9510f06`), reusing `Def_definable_saturated_arithmetic` and `Def_CH_Cohen_Library10`.
-- source:
--   https://github.com/elliotglazer/definable-saturated/tree/e683bba9e758323b43dd1d6206ed2f6fc9510f06/Scotts

import Definitions.hex_5a.hex_8d.Def_definable_saturated_arithmetic
import Definitions.hex_da.hex_77.Def_definable_saturated_erdos501
import Definitions.hex_0c.hex_12.Def_definable_saturated_scotts_06
import Mathlib.Algebra.Order.Group.End
import Mathlib.Data.Countable.Defs
import Mathlib.Data.List.Basic
import Mathlib.Data.PFun
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Countable
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.MeasureTheory.Measure.AEDisjoint
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.ModelTheory.Satisfiability
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.GaloisConnection.Basic
import Mathlib.Order.Hom.BoundedLattice
import Mathlib.Order.Hom.CompleteLattice
import Mathlib.Order.PFilter
import Mathlib.Order.Zorn
import Mathlib.Probability.ProductMeasure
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

section Mod_Scotts_Cohen_CoordinatePresentation
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Presenting a coordinate factor by its own Cohen algebra

Splitting a point into its coordinates on `s` and its complement is a homeomorphism.
The projection onto `s` is continuous, open, and onto, so inverse image embeds its regular
open algebra into the full Cohen algebra. Its image is exactly the specified coordinate
factor of supported Boolean values.
-/

open Set CantorSpace Flypitch Flypitch.Regular Flypitch.RegularOpens

namespace Scotts.Cohen

universe u v
variable {I : Type u} {J : Type v}

/-- Reindexing coordinates, with the direction chosen so inverse image maps the source
Cohen algebra to the target Cohen algebra. -/
noncomputable def coordinateReindexHomeomorph (e : I ≃ J) : Set J ≃ₜ Set I where
  toFun x := fun i => x (e i)
  invFun y := fun j => y (e.symm j)
  left_inv x := by funext j; simp only [Equiv.apply_symm_apply]
  right_inv y := by funext i; simp only [Equiv.symm_apply_apply]
  continuous_toFun := continuous_pi fun i => continuous_apply (e i)
  continuous_invFun := continuous_pi fun j => continuous_apply (e.symm j)

private theorem homeomorph_regular_preimage {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (h : X ≃ₜ Y) (U : RegularOpens Y) :
    IsRegularOpen (h ⁻¹' U.val) := by
  unfold IsRegularOpen
  rw [← h.preimage_closure, ← h.preimage_interior, ← U.property]

/-- Equinumerous coordinate sets give isomorphic actual Cohen completions. -/
noncomputable def cohenReindex (e : I ≃ J) : Algebra I ≃o Algebra J where
  toFun U := ⟨coordinateReindexHomeomorph e ⁻¹' U.val,
    homeomorph_regular_preimage (coordinateReindexHomeomorph e) U⟩
  invFun U := ⟨(coordinateReindexHomeomorph e).symm ⁻¹' U.val,
    homeomorph_regular_preimage (coordinateReindexHomeomorph e).symm U⟩
  left_inv U := by
    apply Subtype.ext
    ext x
    simp only [Set.mem_preimage, Homeomorph.apply_symm_apply]
  right_inv U := by
    apply Subtype.ext
    ext x
    simp only [Set.mem_preimage, Homeomorph.symm_apply_apply]
  map_rel_iff' := (coordinateReindexHomeomorph e).surjective.preimage_subset_preimage_iff

/-- The actual product decomposition of Cohen space along a coordinate subset. -/
noncomputable def coordinateSplit (s : Set I) : Set I ≃ₜ (Set s × Set {i : I // i ∉ s}) := by
  classical
  exact {
    toFun := fun x => (fun i => x i.val, fun i => x i.val)
    invFun := fun z i => if hi : i ∈ s then z.1 ⟨i, hi⟩ else z.2 ⟨i, hi⟩
    left_inv := by
      intro x
      funext i
      by_cases hi : i ∈ s <;> simp only [hi, dite_true, dite_false]
    right_inv := by
      intro z
      apply Prod.ext
      · funext i
        simp only [i.property, dite_true]
      · funext i
        simp only [i.property, dite_false]
    continuous_toFun :=
      (continuous_pi fun i => continuous_apply i.val).prodMk
        (continuous_pi fun i => continuous_apply i.val)
    continuous_invFun := by
      apply continuous_pi
      intro i
      by_cases hi : i ∈ s
      · simp only [hi, dite_true]
        exact (continuous_apply (⟨i, hi⟩ : s)).comp
          (continuous_fst : Continuous (fun z : Set s × Set {i : I // i ∉ s} => z.1))
      · simp only [hi, dite_false]
        exact (continuous_apply (⟨i, hi⟩ : {i : I // i ∉ s})).comp
          (continuous_snd : Continuous (fun z : Set s × Set {i : I // i ∉ s} => z.2)) }

noncomputable def coordinateProjection (s : Set I) (x : Set I) : Set s :=
  (coordinateSplit s x).1

noncomputable def coordinateSection (s : Set I) (x : Set s) : Set I :=
  (coordinateSplit s).symm (x, ∅)

@[simp] theorem coordinateProjection_apply (s : Set I) (x : Set I) (i : s) :
    coordinateProjection s x i ↔ i.val ∈ x := Iff.rfl

@[simp] theorem coordinateProjection_section (s : Set I) (x : Set s) :
    coordinateProjection s (coordinateSection s x) = x :=
  congrArg Prod.fst ((coordinateSplit s).apply_symm_apply (x, ∅))

theorem coordinateProjection_continuous (s : Set I) : Continuous (coordinateProjection s) :=
  continuous_fst.comp (coordinateSplit s).continuous

theorem coordinateProjection_open (s : Set I) : IsOpenMap (coordinateProjection s) :=
  isOpenMap_fst.comp (coordinateSplit s).isOpenMap

theorem coordinateProjection_surjective (s : Set I) :
    Function.Surjective (coordinateProjection s) :=
  fun x => ⟨coordinateSection s x, coordinateProjection_section s x⟩

theorem coordinateProjection_preimage_supported (s : Set I) (U : Set (Set s)) :
    Supports s (coordinateProjection s ⁻¹' U) := by
  intro x y hxy
  have heq : coordinateProjection s x = coordinateProjection s y := by
    funext i
    exact propext (hxy i.val i.property)
  exact congrArg (fun z => z ∈ U) heq |>.to_iff

theorem supported_eq_projection_preimage {s : Set I} {U : Set (Set I)} (hU : Supports s U) :
    coordinateProjection s ⁻¹' (coordinateSection s ⁻¹' U) = U := by
  ext x
  apply hU
  intro i hi
  exact (congrFun (coordinateProjection_section s (coordinateProjection s x)) ⟨i, hi⟩).to_iff

private theorem projection_regular_preimage (s : Set I) (U : Algebra s) :
    IsRegularOpen (coordinateProjection s ⁻¹' U.val) := by
  unfold IsRegularOpen
  rw [← (coordinateProjection_open s).preimage_closure_eq_closure_preimage
    (coordinateProjection_continuous s)]
  rw [← (coordinateProjection_open s).preimage_interior_eq_interior_preimage
    (coordinateProjection_continuous s)]
  rw [← U.property]

private theorem section_regular_preimage (s : Set I) (U : Algebra I)
    (hU : Supports s U.val) : IsRegularOpen (coordinateSection s ⁻¹' U.val) := by
  unfold IsRegularOpen
  apply (coordinateProjection_surjective s).preimage_injective
  rw [(coordinateProjection_open s).preimage_interior_eq_interior_preimage
    (coordinateProjection_continuous s)]
  rw [(coordinateProjection_open s).preimage_closure_eq_closure_preimage
    (coordinateProjection_continuous s)]
  rw [supported_eq_projection_preimage hU, ← U.property]

/-- The regular-open embedding associated with projection onto `s`. -/
noncomputable def coordinateEmbed (s : Set I) (U : Algebra s) : Algebra I :=
  ⟨coordinateProjection s ⁻¹' U.val, projection_regular_preimage s U⟩

/-- The complete coordinate factor is isomorphic to the Cohen algebra on those coordinates.
This statement identifies the actual supported subalgebra inside the ambient completion. -/
noncomputable def coordinateFactorIso (s : Set I) : Algebra s ≃o coordinateFactor s where
  toFun U := ⟨coordinateEmbed s U, coordinateProjection_preimage_supported s U.val⟩
  invFun U := ⟨coordinateSection s ⁻¹' U.val.val, section_regular_preimage s U.val U.property⟩
  left_inv U := by
    apply Subtype.ext
    ext x
    exact congrArg (fun z => z ∈ U.val) (coordinateProjection_section s x) |>.to_iff
  right_inv U := by
    apply Subtype.ext
    apply Subtype.ext
    exact supported_eq_projection_preimage U.property
  map_rel_iff' := by
    intro U V
    change coordinateProjection s ⁻¹' U.val ⊆ coordinateProjection s ⁻¹' V.val ↔ U.val ⊆ V.val
    exact (coordinateProjection_surjective s).preimage_subset_preimage_iff

@[simp] theorem coordinateFactorIso_val (s : Set I) (U : Algebra s) :
    (coordinateFactorIso s U).val = coordinateEmbed s U := rfl

@[simp] theorem coordinateEmbed_bot (s : Set I) : coordinateEmbed s ⊥ = ⊥ := by
  apply Subtype.ext
  rfl

@[simp] theorem coordinateEmbed_top (s : Set I) : coordinateEmbed s ⊤ = ⊤ := by
  apply Subtype.ext
  rfl

theorem coordinateEmbed_le_iff (s : Set I) (U V : Algebra s) :
    coordinateEmbed s U ≤ coordinateEmbed s V ↔ U ≤ V :=
  (coordinateProjection_surjective s).preimage_subset_preimage_iff

theorem coordinateEmbed_pos_iff (s : Set I) (U : Algebra s) :
    ⊥ < coordinateEmbed s U ↔ ⊥ < U := by
  rw [bot_lt_iff_ne_bot, bot_lt_iff_ne_bot]
  constructor
  · intro h hU
    exact h (hU ▸ coordinateEmbed_bot s)
  · intro h hU
    apply h
    apply le_antisymm _ bot_le
    apply (coordinateEmbed_le_iff s U ⊥).mp
    rw [coordinateEmbed_bot, hU]

@[simp] theorem coordinateEmbed_factorIso_symm (s : Set I) (U : coordinateFactor s) :
    coordinateEmbed s ((coordinateFactorIso s).symm U) = U.val :=
  congrArg Subtype.val ((coordinateFactorIso s).apply_symm_apply U)

end Scotts.Cohen
end Mod_Scotts_Cohen_CoordinatePresentation

section Mod_Scotts_Cohen_Automorphisms
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Coordinate automorphisms and supported real names

Homeomorphisms induce order automorphisms of the regular-open Boolean algebra by preimage.
This includes coordinate permutations and toggles in Cohen space. An action that fixes each
membership coefficient fixes the corresponding canonical real name literally. An arbitrary
name forced to be a real is fixed up to Boolean equality at top, using its proved normalization.
-/

open Set bSet Flypitch Flypitch.RegularOpens Scotts.Forcing
open scoped Flypitch

namespace Scotts.Cohen

universe u

section RegularOpenAction

variable {X : Type u} [TopologicalSpace X]

private theorem regular_preimage (h : X ≃ₜ X) (U : RegularOpens X) :
    IsRegularOpen (h ⁻¹' U.val) := by
  unfold IsRegularOpen
  rw [← h.preimage_closure, ← h.preimage_interior, ← U.property]

/-- A homeomorphism acts on regular open sets by inverse image. As an order isomorphism
of a complete Boolean algebra, this preserves all Boolean operations and arbitrary joins. -/
noncomputable def regularOpenAuto (h : X ≃ₜ X) : RegularOpens X ≃o RegularOpens X where
  toFun U := ⟨h ⁻¹' U.val, regular_preimage h U⟩
  invFun U := ⟨h.symm ⁻¹' U.val, regular_preimage h.symm U⟩
  left_inv U := by
    apply Subtype.ext
    ext x
    simp only [Set.mem_preimage, Homeomorph.apply_symm_apply]
  right_inv U := by
    apply Subtype.ext
    ext x
    simp only [Set.mem_preimage, Homeomorph.symm_apply_apply]
  map_rel_iff' := h.surjective.preimage_subset_preimage_iff

@[simp] theorem regularOpenAuto_val (h : X ≃ₜ X) (U : RegularOpens X) :
    (regularOpenAuto h U).val = h ⁻¹' U.val := rfl

end RegularOpenAction

section CanonicalNames

variable {β : Type u} [NontrivialCompleteBooleanAlgebra β]

/-- The membership coefficients of an arbitrary name transform by the Boolean automorphism. -/
@[simp] theorem nameBits_mapName (σ : β ≃o β) (x : bSet β) (n : ℕ) :
    nameBits (mapName σ x) n = σ (nameBits x n) := by
  simpa only [nameBits, mapName_of_nat] using mapName_mem σ (of_nat n) x

/-- The recursive action agrees with the pointwise action on coefficients of a real name. -/
@[simp] theorem mapName_realName (σ : β ≃o β) (b : ℕ → β) :
    mapName σ (realName b) = realName (fun n => σ (b n)) := by
  simp only [realName, set_of_indicator, mapName_mk]
  congr 1; funext j
  rw [show omega.func j = of_nat j.down from omega_func, mapName_of_nat]

/-- Fixed membership coefficients imply Boolean equality of an arbitrary real name with
its image. This uses normalization of actual names, not a support axiom. -/
theorem mapName_eq_self_of_fixed_bits (σ : β ≃o β) {x : bSet β}
    (hx : (⊤ : β) ≤ x ⊆ᴮ omega) (hbits : ∀ n, σ (nameBits x n) = nameBits x n) :
    (⊤ : β) ≤ mapName σ x =ᴮ x := by
  have hnorm := eq_realName_of_subset_omega hx
  have hfixed : mapName σ (realName (nameBits x)) = realName (nameBits x) := by
    rw [mapName_realName]
    exact congrArg realName (funext hbits)
  have hmap : (⊤ : β) ≤ mapName σ x =ᴮ mapName σ (realName (nameBits x)) := by
    rw [mapName_bv_eq]
    exact (map_top σ).symm.le.trans (σ.monotone hnorm)
  rw [hfixed] at hmap
  exact bv_trans hmap (bv_symm hnorm)

end CanonicalNames

section CoordinateActions

variable {I : Type u}

/-- Permute the coordinates of a point, using precomposition by the permutation. -/
noncomputable def permuteHomeomorph (π : I ≃ I) : Set I ≃ₜ Set I where
  toFun x := π ⁻¹' x
  invFun x := π.symm ⁻¹' x
  left_inv x := by ext i; simp only [Set.mem_preimage, Equiv.apply_symm_apply]
  right_inv x := by ext i; simp only [Set.mem_preimage, Equiv.symm_apply_apply]
  continuous_toFun := continuous_pi fun i => continuous_apply (π i)
  continuous_invFun := continuous_pi fun i => continuous_apply (π.symm i)

/-- The complete Boolean algebra automorphism associated to a coordinate permutation. -/
noncomputable def permuteAuto (π : I ≃ I) : Algebra I ≃o Algebra I :=
  regularOpenAuto (permuteHomeomorph π)

/-- The complete Boolean algebra automorphism associated to toggling a coordinate set. -/
noncomputable def toggleAuto (t : Set I) : Algebra I ≃o Algebra I :=
  regularOpenAuto (toggleHomeomorph t)

theorem Supports.permute_preimage {s : Set I} {U : Set (Set I)} (h : Supports s U)
    {π : I ≃ I} (hπ : ∀ i ∈ s, π i = i) : (permuteHomeomorph π) ⁻¹' U = U := by
  ext x
  apply h
  intro i hi
  change π i ∈ x ↔ i ∈ x
  rw [hπ i hi]

/-- Fixing the support pointwise fixes a Boolean value under a coordinate permutation. -/
theorem permuteAuto_eq_of_support {s : Set I} {b : Algebra I} (hb : Supports s b.val)
    {π : I ≃ I} (hπ : ∀ i ∈ s, π i = i) : permuteAuto π b = b :=
  Subtype.ext (hb.permute_preimage hπ)

/-- Toggling outside the support fixes a Boolean value. -/
theorem toggleAuto_eq_of_support {s t : Set I} {b : Algebra I} (hb : Supports s b.val)
    (hst : Disjoint s t) : toggleAuto t b = b :=
  Subtype.ext (hb.toggle_preimage hst)

/-- Supported canonical real names are fixed literally by permutations fixing the support. -/
theorem permute_realName_fixed {s : Set I} {b : ℕ → Algebra I}
    (hb : ∀ n, Supports s (b n).val) {π : I ≃ I} (hπ : ∀ i ∈ s, π i = i) :
    mapName (permuteAuto π) (realName b) = realName b := by
  rw [mapName_realName]
  exact congrArg realName (funext fun n => permuteAuto_eq_of_support (hb n) hπ)

/-- Supported canonical real names are fixed literally by toggles outside the support. -/
theorem toggle_realName_fixed {s t : Set I} {b : ℕ → Algebra I}
    (hb : ∀ n, Supports s (b n).val) (hst : Disjoint s t) :
    mapName (toggleAuto t) (realName b) = realName b := by
  rw [mapName_realName]
  exact congrArg realName (funext fun n => toggleAuto_eq_of_support (hb n) hst)

/-- Every actual Cohen real name has a countable support outside which toggles fix it
with Boolean truth value top. -/
theorem exists_countable_toggle_fixed_support {x : bSet (Algebra I)}
    (hx : (⊤ : Algebra I) ≤ x ⊆ᴮ omega) :
    ∃ s : Set I, s.Countable ∧ ∀ t : Set I, Disjoint s t →
      (⊤ : Algebra I) ≤ mapName (toggleAuto t) x =ᴮ x := by
  obtain ⟨s, hsc, hs⟩ := exists_countable_nameBits_support x
  refine ⟨s, hsc, fun t hst => ?_⟩
  exact mapName_eq_self_of_fixed_bits (toggleAuto t) hx
    (fun n => toggleAuto_eq_of_support (hs n) hst)

/-- Every actual Cohen real name has a countable support whose pointwise stabilizer
fixes it with Boolean truth value top. -/
theorem exists_countable_permute_fixed_support {x : bSet (Algebra I)}
    (hx : (⊤ : Algebra I) ≤ x ⊆ᴮ omega) :
    ∃ s : Set I, s.Countable ∧ ∀ π : I ≃ I, (∀ i ∈ s, π i = i) →
      (⊤ : Algebra I) ≤ mapName (permuteAuto π) x =ᴮ x := by
  obtain ⟨s, hsc, hs⟩ := exists_countable_nameBits_support x
  refine ⟨s, hsc, fun π hπ => ?_⟩
  exact mapName_eq_self_of_fixed_bits (permuteAuto π) hx
    (fun n => permuteAuto_eq_of_support (hs n) hπ)

end CoordinateActions

end Scotts.Cohen
end Mod_Scotts_Cohen_Automorphisms

section Mod_Scotts_Cohen_RealCatalogue
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! An actual ground-indexed catalogue of all Boolean-valued reals, and the
CH upper bound for a Cohen algebra of size at most the ground continuum.
The hypotheses concerning ground CH remain explicit. -/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Cohen

set_option backward.isDefEq.respectTransparency false

universe u
variable {β : Type u} [NontrivialCompleteBooleanAlgebra β]

/-- A ground enumeration with distinct ground domain elements is an actual
internal surjection onto the family it enumerates. -/
theorem check_surjects_family (a : PSet.{u})
    (hinj : ∀ i j : a.Type, PSet.Equiv (a.Func i) (a.Func j) → i = j)
    (e : a.Type → bSet β) : (⊤ : β) ≤ surjects_onto (check a) (familyName e) := by
  classical
  cases a with
  | mk ι d =>
    let x : bSet β := check (PSet.mk ι d)
    let y : bSet β := familyName e
    let af : x.type → y.type → β := fun i j => if i = j then ⊤ else ⊥
    have hx : ∀ i, x.bval i = ⊤ := fun _ => rfl
    have hy : ∀ i, y.bval i = ⊤ := fun _ => rfl
    have hwide : ∀ j, (⨆ i, af i j) = ⊤ := by
      intro j
      apply top_unique
      exact le_iSup_of_le j (by simp [af])
    have htall : ∀ i, (⨆ j, af i j) = ⊤ := by
      intro i
      apply top_unique
      exact le_iSup_of_le i (by simp [af])
    have hanti : ∀ i j k, j ≠ k → af i j ⊓ af i k ≤ ⊥ := by
      intro i j k h
      by_cases hij : i = j
      · subst j
        simp [af, h]
      · simp [af, hij]
    have hdistinct : ∀ i j, ⊥ < x.func i =ᴮ x.func j → i = j := by
      intro i j h
      by_contra hne
      have he : ¬ PSet.Equiv (d i) (d j) := fun he => hne (hinj i j he)
      have hb := check_bv_eq_bot_of_not_equiv (𝔹 := β) he
      change ⊥ < (check (d i) : bSet β) =ᴮ check (d j) at h
      rw [hb] at h
      exact (lt_irrefl ⊥) h
    exact le_iSup_of_le (rel_of_array x y af)
      (le_inf (rel_of_array_is_func' x y af hy htall hanti hdistinct)
        (rel_of_array_surj x y af hx hy hwide))

/-- Enumerating all coefficient sequences enumerates the actual internal powerset. -/
theorem powerset_omega_eq_family {ι : Type u} (f : ι → ℕ → β)
    (hf : Function.Surjective f) :
    (⊤ : β) ≤ bv_powerset omega =ᴮ familyName (fun i => realName (f i)) := by
  apply mem_ext
  · apply le_iInf; intro x
    rw [← deduction, mem_familyName]
    obtain ⟨i, hi⟩ := hf (nameBits x)
    apply le_iSup_of_le i
    rw [hi]
    exact eq_realName_of_subset_omega (bv_powerset_spec.mpr inf_le_right)
  · apply le_iInf; intro x
    rw [← deduction, mem_familyName, inf_iSup_eq]
    apply iSup_le; intro i
    exact subst_congr_mem_left' (bv_symm inf_le_right)
      ((realName_mem_powerset_omega (f i)).trans' le_top)

omit [NontrivialCompleteBooleanAlgebra β] in
theorem coefficient_cardinal_le_continuum
    (hβ : Cardinal.mk β ≤ Cardinal.continuum) :
    Cardinal.mk (ℕ → β) ≤ Cardinal.continuum := by
  calc
    Cardinal.mk (ℕ → β) = Cardinal.mk β ^ Cardinal.aleph0 := by
      simp only [Cardinal.mk_arrow, Cardinal.mk_nat, Cardinal.lift_id', Cardinal.lift_aleph0]
    _ ≤ Cardinal.continuum ^ Cardinal.aleph0 := Cardinal.power_le_power_right hβ
    _ = Cardinal.continuum := Cardinal.continuum_power_aleph0

/-- The catalogue gives a genuine internal cardinal upper bound, not just a
bound on the external collection of names. -/
theorem powerset_omega_at_most_ground_aleph_one
    (hCH : Cardinal.continuum.{u} = Cardinal.aleph 1)
    (hβ : Cardinal.mk β ≤ Cardinal.continuum) :
    (⊤ : β) ≤ larger_than (check (PSet.card_ex (Cardinal.aleph 1))) (bv_powerset omega) := by
  classical
  let a : PSet.{u} := PSet.card_ex (Cardinal.aleph 1)
  have hcard : Cardinal.mk (ℕ → β) ≤ Cardinal.mk a.Type := by
    rw [show Cardinal.mk a.Type = Cardinal.aleph 1 from
      PSet.mk_type_mk_eq _ (Cardinal.aleph0_le_aleph 1)]
    exact (coefficient_cardinal_le_continuum hβ).trans_eq hCH
  obtain ⟨j⟩ := (Cardinal.le_def (ℕ → β) a.Type).mp hcard
  let f : a.Type → ℕ → β := Function.invFun j
  have hf : Function.Surjective f := (Function.leftInverse_invFun j.injective).surjective
  have hi : ∀ i j : a.Type, PSet.Equiv (a.Func i) (a.Func j) → i = j := by
    intro i j h
    by_contra hn
    exact PSet.ordinalMk_inj (Cardinal.aleph 1).ord i j hn h
  have hs : (⊤ : β) ≤ larger_than (check a) (familyName (fun i => realName (f i))) :=
    larger_than_of_surjects_onto (check_surjects_family a hi (fun i => realName (f i)))
  exact bv_rw' (powerset_omega_eq_family f hf)
    (ϕ := fun x => larger_than (check a) x) (h_congr := B_ext_larger_than_right) (H_new := hs)

/-- CCC identifies the ground aleph one with the internal aleph one; the
catalogue then proves the actual upstream Boolean CH sentence. -/
theorem CH_of_CCC_of_small_algebra
    (hCH : Cardinal.continuum.{u} = Cardinal.aleph 1)
    (hβ : Cardinal.mk β ≤ Cardinal.continuum) (hccc : CCC β) : (⊤ : β) ≤ bSet.CH := by
  apply CH_true_aux
  · intro Γ
    apply bv_rw' (aleph_one_check_is_aleph_one_of_omega_lt
      (le_top.trans (aleph0_lt_aleph1_bSet_of_CCC hccc)))
    · exact B_ext_le_of_omega_lt
    · exact aleph_one_le_of_omega_lt
  · intro Γ
    simpa only [compl_compl] using
      (le_top.trans (powerset_omega_at_most_ground_aleph_one hCH hβ) : Γ ≤ _)

/-- Adding at most aleph one ordinary Cohen reals preserves CH when the ground
satisfies CH. This is the actual Boolean realization, with ground CH explicit. -/
theorem cohen_CH_of_CH {I : Type u} [Infinite I]
    (hCH : Cardinal.continuum.{u} = Cardinal.aleph 1)
    (hI : Cardinal.mk I ≤ Cardinal.aleph 1) : (⊤ : Algebra I) ≤ bSet.CH :=
  CH_of_CCC_of_small_algebra hCH (algebra_cardinal_le_continuum (hCH ▸ hI)) (ccc I)

open Fol in
/-- The same conclusion as forcing of Flypitch's literal first-order CH sentence. -/
theorem cohen_forces_CH_of_CH {I : Type} [Infinite I]
    (hCH : Cardinal.continuum.{0} = Cardinal.aleph 1)
    (hI : Cardinal.mk I ≤ Cardinal.aleph 1) :
    ⊤ ⊩[V (Algebra I)] CH_f :=
  CH_f_sound.mpr (CH_iff_CH₂.mp (cohen_CH_of_CH hCH hI))

end Scotts.Cohen
end Mod_Scotts_Cohen_RealCatalogue

section Mod_Scotts_Forcing_MemberStabilizers
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Actual name stabilizers and their quotient-cardinality bounds. -/

open bSet
open scoped Flypitch

namespace Scotts.Forcing

universe u
variable {β : Type u} [NontrivialCompleteBooleanAlgebra β]

abbrev NameClasses (β : Type u) [NontrivialCompleteBooleanAlgebra β] :=
  Quotient (b_setoid (⊤ : β))

noncomputable def mapNameClass (σ : β ≃o β) : NameClasses β → NameClasses β :=
  Quotient.map (mapName σ) (by
    intro x y h
    change (⊤ : β) ≤ mapName σ x =ᴮ mapName σ y
    rw [mapName_bv_eq]
    simpa only [map_top] using σ.monotone h)

@[simp] theorem mapNameClass_mk (σ : β ≃o β) (x : bSet β) :
    mapNameClass σ (Quotient.mk (b_setoid (⊤ : β)) x) =
      Quotient.mk (b_setoid (⊤ : β)) (mapName σ x) := rfl

noncomputable instance nameClassesAction : MulAction (β ≃o β) (NameClasses β) where
  smul := mapNameClass
  one_smul q := by
    induction q using Quotient.inductionOn with
    | h x => change Quotient.mk _ (mapName (OrderIso.refl β) x) = _; rw [mapName_refl]
  mul_smul σ τ q := by
    induction q using Quotient.inductionOn with
    | h x =>
      change Quotient.mk _ (mapName (τ.trans σ) x) =
        Quotient.mk _ (mapName σ (mapName τ x))
      rw [mapName_comp]

noncomputable def nameStabilizer (x : bSet β) : Subgroup (β ≃o β) :=
  MulAction.stabilizer (β ≃o β) (Quotient.mk (b_setoid (⊤ : β)) x)

theorem mem_nameStabilizer (x : bSet β) (σ : β ≃o β) :
    σ ∈ nameStabilizer x ↔ (⊤ : β) ≤ mapName σ x =ᴮ x := by
  change Quotient.mk (b_setoid (⊤ : β)) (mapName σ x) =
    Quotient.mk (b_setoid (⊤ : β)) x ↔ _
  exact bv_cc_mk_iff.symm

/-- A class in the orbit of a member remains a member of an invariant family. -/
noncomputable def orbitMemberEmbedding (A x : bSet β)
    (hA : ∀ σ : β ≃o β, (⊤ : β) ≤ mapName σ A =ᴮ A)
    (hx : (⊤ : β) ≤ x ∈ᴮ A) :
    MulAction.orbit (β ≃o β) (Quotient.mk (b_setoid (⊤ : β)) x) ↪
      Scotts.Cohen.MemberClasses A where
  toFun q := ⟨q.val, by
    obtain ⟨σ, hσ⟩ := q.property
    rw [← hσ]
    exact Scotts.Cohen.mapName_mem_of_family_invariant σ A x (hA σ) hx⟩
  inj' := by
    intro q r h
    exact Subtype.ext (congrArg (fun z : Scotts.Cohen.MemberClasses A => z.val) h)

/-- Cosets of the actual forced-equality stabilizer inject into the existing mixture codes. -/
noncomputable def stabilizerQuotientCodeEmbedding {ι : Type u}
    (hccc : CCC β) (e : ι → bSet β) (A x : bSet β)
    (he : (⊤ : β) ≤ A =ᴮ Scotts.Cohen.familyName e)
    (hA : ∀ σ : β ≃o β, (⊤ : β) ≤ mapName σ A =ᴮ A)
    (hx : (⊤ : β) ≤ x ∈ᴮ A) :
    ((β ≃o β) ⧸ nameStabilizer x) ↪ (ℕ → β × ι) :=
  ((MulAction.orbitEquivQuotientStabilizer (β ≃o β)
    (Quotient.mk (b_setoid (⊤ : β)) x)).symm.toEmbedding.trans
      (orbitMemberEmbedding A x hA hx)).trans
        (Scotts.Cohen.memberClassEmbedding hccc e A he)

theorem stabilizerQuotient_cardinal_le_continuum {ι : Type u}
    (hccc : CCC β) (hβ : Cardinal.mk β ≤ Cardinal.continuum)
    (hι : Cardinal.mk ι ≤ Cardinal.continuum)
    (e : ι → bSet β) (A x : bSet β)
    (he : (⊤ : β) ≤ A =ᴮ Scotts.Cohen.familyName e)
    (hA : ∀ σ : β ≃o β, (⊤ : β) ≤ mapName σ A =ᴮ A)
    (hx : (⊤ : β) ≤ x ∈ᴮ A) :
    Cardinal.mk ((β ≃o β) ⧸ nameStabilizer x) ≤ Cardinal.continuum :=
  (Cardinal.mk_le_of_injective
    (stabilizerQuotientCodeEmbedding hccc e A x he hA hx).injective).trans
      (Scotts.Cohen.sequence_code_cardinal_le_continuum hβ hι)

end Scotts.Forcing
end Mod_Scotts_Forcing_MemberStabilizers

section Mod_Scotts_Forcing_CollapseGroundFunctions
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! The closed collapse adds no functions from omega to a checked ground set.
The statements retain Boolean mixtures: an old function can be selected below
a stronger nonzero condition, not necessarily uniformly at the original one. -/

open bSet Lattice collapse_algebra
open scoped Flypitch

namespace Scotts.Forcing.CollapseGroundFunctions

universe u

theorem function_value_eq_ground_membership (A : PSet.{u}) (f : bSet 𝔹_collapse) :
    is_function omega (check A) f = f ∈ᴮ check (PSet.functions PSet.omega A) := by
  have hEq : (⊤ : 𝔹_collapse) ≤
      check (PSet.functions PSet.omega A) =ᴮ functions omega (check A) :=
    check_functions_eq_functions A
  apply le_antisymm
  · exact mem_congr bv_refl (bv_symm (le_top.trans hEq)) (mem_functions_iff.mpr le_rfl)
  · exact mem_functions_iff.mp (mem_congr bv_refl (le_top.trans hEq) le_rfl)

theorem function_value_eq_ground_join (A : PSet.{u}) (f : bSet 𝔹_collapse) :
    is_function omega (check A) f =
      ⨆ i : (PSet.functions PSet.omega A).Type,
        f =ᴮ check ((PSet.functions PSet.omega A).Func i) := by
  rw [function_value_eq_ground_membership, check_unfold]
  change (⨆ i : (PSet.functions PSet.omega A).Type,
    ⊤ ⊓ (f =ᴮ check ((PSet.functions PSet.omega A).Func i))) = _
  simp only [top_inf_eq]

theorem exists_local_ground_function (A : PSet.{u}) (f : bSet 𝔹_collapse)
    {Γ : 𝔹_collapse} (hΓ : ⊥ < Γ) (hf : Γ ≤ is_function omega (check A) f) :
    ∃ (g : PSet.{u}) (Δ : 𝔹_collapse),
      PSet.is_func PSet.omega A g ∧ ⊥ < Δ ∧ Δ ≤ Γ ∧ Δ ≤ f =ᴮ check g := by
  obtain ⟨i, Δ, hΔ, hΔΓ, hi⟩ := eq_check_of_mem_check hΓ
    (hf.trans_eq (function_value_eq_ground_membership A f))
  refine ⟨_, Δ, (PSet.mem_functions_iff _).mp ?_, hΔ, hΔΓ, hi⟩
  exact ⟨i, PSet.Equiv.refl _⟩

/-- A countable family of names taking values in a checked set is locally
represented by one old function graph. The same condition works for every n. -/
theorem exists_local_ground_sequence_graph (A : PSet.{0})
    (e : ℕ → bSet 𝔹_collapse) {Γ : 𝔹_collapse} (hΓ : ⊥ < Γ)
    (he : ∀ n, Γ ≤ e n ∈ᴮ check A) :
    ∃ (g : PSet.{0}) (Δ : 𝔹_collapse),
      PSet.is_func PSet.omega A g ∧ ⊥ < Δ ∧ Δ ≤ Γ ∧
      ∀ n, Δ ≤ pair (of_nat n) (e n) ∈ᴮ check g := by
  obtain ⟨g, Δ, hg, hΔ, hΔΓ, hEq⟩ := exists_local_ground_function A
    (DependentSequences.graph e) hΓ (DependentSequences.graph_is_function e (check A) he)
  exact ⟨g, Δ, hg, hΔ, hΔΓ, fun n => mem_congr bv_refl hEq
    (le_top.trans (DependentSequences.pair_mem_graph e n))⟩

/-- All values of a countable sequence can be grounded on the same nonzero
condition. Choosing the ground sequence uses only ambient classical choice. -/
theorem exists_local_ground_sequence (A : PSet.{0})
    (e : ℕ → bSet 𝔹_collapse) {Γ : 𝔹_collapse} (hΓ : ⊥ < Γ)
    (he : ∀ n, Γ ≤ e n ∈ᴮ check A) :
    ∃ (a : ℕ → PSet.{0}) (Δ : 𝔹_collapse),
      (∀ n, a n ∈ A) ∧ ⊥ < Δ ∧ Δ ≤ Γ ∧ ∀ n, Δ ≤ e n =ᴮ check (a n) := by
  classical
  obtain ⟨g, Δ, hg, hΔ, hΔΓ, hpair⟩ := exists_local_ground_sequence_graph A e hΓ he
  have hval : ∀ n : ℕ, ∃ a : PSet.{0}, a ∈ A ∧
      PSet.pSet_pair (PSet.ofNat n) a ∈ g := by
    intro n
    exact PSet.is_total_of_is_func hg (PSet.ofNat n) ⟨ULift.up n, PSet.Equiv.refl _⟩
  choose a ha hpa using hval
  refine ⟨a, Δ, ha, hΔ, hΔΓ, fun n => ?_⟩
  have hc : Δ ≤ pair (of_nat n) (check (a n)) ∈ᴮ check g :=
    mem_congr check_pset_pair bv_refl (check_mem (hpa n))
  exact eq_of_is_function_of_eq (check_is_func hg) bv_refl (hpair n) hc

end Scotts.Forcing.CollapseGroundFunctions
end Mod_Scotts_Forcing_CollapseGroundFunctions

section Mod_Scotts_Forcing_FunctionEnumerationGraph
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Every internally asserted function on a checked domain is equal to the
actual graph formed by its externally indexed evaluations. -/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.Enumeration

universe u
variable {β : Type u} [NontrivialCompleteBooleanAlgebra β]

theorem checkEnumeration_graph (a : PSet.{u}) (A f : bSet β) {Γ : β}
    (hf : Γ ≤ is_function (check a) A f) :
    Γ ≤ f =ᴮ Scotts.Cohen.familyName
      (fun i : a.Type => pair (check (a.Func i)) (checkEnumeration a A f hf i)) := by
  let e := checkEnumeration a A f hf
  apply mem_ext
  · apply le_iInf; intro z; rw [← _root_.deduction]
    let Δ := Γ ⊓ (z ∈ᴮ f)
    have hz : Δ ≤ z ∈ᴮ prod (check a) A :=
      mem_of_mem_subset (subset_prod_of_is_function (inf_le_left.trans hf)) inf_le_right
    obtain ⟨x, hx, y, _, hxy⟩ := mem_prod_iff₂.mp hz
    have hpair : Δ ≤ pair x y ∈ᴮ f := subst_congr_mem_left' hxy inf_le_right
    have hx' : Δ ≤ ⨆ i : a.Type, x =ᴮ check (a.Func i) := by
      cases a with
      | mk α a => simpa only [mem_unfold, check, bSet.bval, bSet.func, PSet.Func, PSet.Type,
          bSet.type, top_inf_eq] using hx
    have hcover : Δ ≤ ⨆ i : a.Type, Δ ⊓ (x =ᴮ check (a.Func i)) := by
      rw [← inf_iSup_eq]
      exact le_inf le_rfl hx'
    apply hcover.trans
    apply iSup_le; intro i
    rw [Scotts.Cohen.mem_familyName]
    apply le_iSup_of_le i
    have hy : Δ ⊓ (x =ᴮ check (a.Func i)) ≤ y =ᴮ e i :=
      eq_of_is_function_of_eq (inf_le_left.trans (inf_le_left.trans hf)) inf_le_right
        (inf_le_left.trans hpair)
        (inf_le_left.trans (inf_le_left.trans (checkEnumeration_pair_mem a A f hf i)))
    exact bv_trans (inf_le_left.trans hxy) (pair_congr inf_le_right hy)
  · apply le_iInf; intro z
    rw [← _root_.deduction, Scotts.Cohen.mem_familyName, inf_iSup_eq]
    apply iSup_le; intro i
    exact subst_congr_mem_left' (bv_symm inf_le_right)
      (inf_le_left.trans (checkEnumeration_pair_mem a A f hf i))

end Scotts.Forcing.Enumeration
end Mod_Scotts_Forcing_FunctionEnumerationGraph

section Mod_Scotts_Forcing_CodeEvaluation
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! Evaluation directly from a ground set code, by well-founded rank recursion.
Every indexing family is small. The construction never selects from a class of
raw names sharing a code. First-order presentation of the recursion is separate. -/

namespace Scotts.Forcing

open bSet
open scoped Flypitch

universe u
variable {β : Type u}

/-- A coded entry, indexed by a member position and a ground Boolean coefficient.
Its existential child witness is a proposition, so the index type remains small. -/
def CodeEntry (c : PSet.{u}) :=
  {ib : c.Type × β // ∃ a : PSet.{u},
    PSet.Equiv (c.Func ib.1) (PSet.pSet_pair a (coefficientCode ib.2))}

noncomputable def CodeEntry.child {c : PSet.{u}} (e : CodeEntry (β := β) c) : PSet.{u} :=
  e.property.choose

theorem CodeEntry.child_spec {c : PSet.{u}} (e : CodeEntry (β := β) c) :
    PSet.Equiv (c.Func e.val.1) (PSet.pSet_pair e.child (coefficientCode e.val.2)) :=
  e.property.choose_spec

theorem CodeEntry.child_rank_lt {c : PSet.{u}} (e : CodeEntry (β := β) c) :
    e.child.rank < c.rank := by
  have h₁ : e.child.rank < ({e.child} : PSet).rank :=
    PSet.rank_lt_of_mem (PSet.mem_singleton.mpr (PSet.Equiv.refl _))
  have h₂ : ({e.child} : PSet).rank <
      (PSet.pSet_pair e.child (coefficientCode e.val.2)).rank :=
    PSet.rank_lt_of_mem (PSet.mem_pair.mpr (Or.inl (PSet.Equiv.refl _)))
  have h₃ := PSet.rank_lt_of_mem (PSet.func_mem c e.val.1)
  rw [PSet.rank_congr e.child_spec] at h₃
  exact h₁.trans (h₂.trans h₃)

theorem CodeEntry.exists_matching {c d : PSet.{u}} (h : PSet.Equiv c d)
    (e : CodeEntry (β := β) c) :
    ∃ e' : CodeEntry (β := β) d,
      e.val.2 = e'.val.2 ∧ PSet.Equiv e.child e'.child := by
  obtain ⟨j, hj⟩ := h.exists_left e.val.1
  have hentry := hj.symm.trans e.child_spec
  let e' : CodeEntry (β := β) d := ⟨(j, e.val.2), ⟨e.child, hentry⟩⟩
  have hpair := hentry.symm.trans e'.child_spec
  exact ⟨e', rfl, (PSet.equiv_iff_eq_pSet_pair.mpr hpair).1⟩

variable [NontrivialCompleteBooleanAlgebra β]

/-- Interpret the ground set code itself. Malformed entries are ignored. -/
noncomputable def evalCode (H : bSet β) (c : PSet.{u}) : bSet β :=
  .mk (CodeEntry (β := β) c) (fun e => evalCode H e.child)
    (fun e => check (coefficientCode e.val.2) ∈ᴮ H)
termination_by c.rank
decreasing_by exact CodeEntry.child_rank_lt _

/-- Evaluation depends on the ground set itself, not its pre-set presentation. -/
theorem evalCode_eq_of_equiv (H : bSet β) (c d : PSet.{u})
    (h : PSet.Equiv c d) : (⊤ : β) ≤ evalCode H c =ᴮ evalCode H d := by
  rw [evalCode.eq_def H c, evalCode.eq_def H d]
  simp only [bv_eq]
  apply le_inf
  · apply le_iInf
    intro e
    obtain ⟨e', hcoeff, hchild⟩ := e.exists_matching h
    rw [← deduction]
    apply le_iSup_of_le e'
    exact le_inf (by rw [hcoeff]; exact inf_le_right)
      (inf_le_left.trans (evalCode_eq_of_equiv H e.child e'.child hchild))
  · apply le_iInf
    intro e'
    obtain ⟨e, hcoeff, hchild⟩ := e'.exists_matching h.symm
    rw [← deduction]
    apply le_iSup_of_le e
    exact le_inf (by rw [hcoeff]; exact inf_le_right)
      (inf_le_left.trans (evalCode_eq_of_equiv H e.child e'.child hchild.symm))
termination_by c.rank
decreasing_by all_goals exact CodeEntry.child_rank_lt _

/-- Local forced equality of filter names gives local forced equality of their
evaluations, so evaluation is a genuine extensional operation on Boolean sets. -/
theorem evalCode_filter_congr (H K : bSet β) (c : PSet.{u}) {Γ : β}
    (hHK : Γ ≤ H =ᴮ K) : Γ ≤ evalCode H c =ᴮ evalCode K c := by
  rw [evalCode.eq_def H c, evalCode.eq_def K c]
  simp only [bv_eq]
  apply le_inf
  · apply le_iInf
    intro e
    rw [← deduction]
    apply le_iSup_of_le e
    exact le_inf (mem_congr bv_refl (inf_le_left.trans hHK) inf_le_right)
      (inf_le_left.trans (evalCode_filter_congr H K e.child hHK))
  · apply le_iInf
    intro e
    rw [← deduction]
    apply le_iSup_of_le e
    exact le_inf (mem_congr bv_refl (inf_le_left.trans (bv_symm hHK)) inf_le_right)
      (inf_le_left.trans (evalCode_filter_congr H K e.child hHK))
termination_by c.rank
decreasing_by all_goals exact CodeEntry.child_rank_lt _

/-- The code stays a ground parameter; only the filter name transforms. -/
theorem mapName_evalCode (σ : β ≃o β) (H : bSet β) (c : PSet.{u}) :
    mapName σ (evalCode H c) = evalCode (mapName σ H) c := by
  rw [evalCode, mapName_mk, evalCode]
  congr 1
  · funext e
    exact mapName_evalCode σ H e.child
  · funext e
    simpa only [mapName_check] using
      (mapName_mem σ (check (coefficientCode e.val.2)) H).symm
termination_by c.rank
decreasing_by exact CodeEntry.child_rank_lt _

/-- Code-driven evaluation agrees with the recursive interpretation of any name
represented by that ground code, including codes with duplicate syntax removed. -/
theorem evalCode_eq_interpretName (H : bSet β) (x : bSet β)
    (c : PSet.{u}) (hc : PSet.Equiv c (nameCode x)) :
    (⊤ : β) ≤ evalCode H c =ᴮ interpretName H x := by
  induction x generalizing c with
  | mk α A B ih =>
    have hforth : ∀ e : CodeEntry (β := β) c, ∃ i : α,
        PSet.Equiv e.child (nameCode (A i)) ∧ e.val.2 = B i := by
      intro e
      obtain ⟨i, hi⟩ := hc.exists_left e.val.1
      have hpair := e.child_spec.symm.trans hi
      obtain ⟨hchild, hcoeff⟩ := PSet.equiv_iff_eq_pSet_pair.mpr hpair
      exact ⟨i, hchild, coefficientCode_equiv.mp hcoeff⟩
    have hback : ∀ i : α, ∃ e : CodeEntry (β := β) c,
        PSet.Equiv e.child (nameCode (A i)) ∧ e.val.2 = B i := by
      intro i
      obtain ⟨j, hj⟩ := hc.exists_right i
      let e : CodeEntry (β := β) c := ⟨(j, B i), ⟨nameCode (A i), hj⟩⟩
      have hpair := e.child_spec.symm.trans hj
      exact ⟨e, (PSet.equiv_iff_eq_pSet_pair.mpr hpair).1, rfl⟩
    rw [evalCode]
    simp only [interpretName, bv_eq]
    apply le_inf
    · apply le_iInf
      intro e
      obtain ⟨i, hi, hB⟩ := hforth e
      rw [← deduction]
      apply le_iSup_of_le i
      exact le_inf (by rw [hB]; exact inf_le_right) (inf_le_left.trans (ih i _ hi))
    · apply le_iInf
      intro i
      obtain ⟨e, he, hB⟩ := hback i
      rw [← deduction]
      apply le_iSup_of_le e
      exact le_inf (by rw [hB]; exact inf_le_right) (inf_le_left.trans (ih i _ he))

/-- Every actual arbitrary-rank Boolean name is the value of its ground set code
at the actual canonical generic filter. -/
theorem evalCode_generic_nameCode (x : bSet β) :
    (⊤ : β) ≤ evalCode genericFilterName (nameCode x) =ᴮ x := by
  simpa only [interpretName_generic] using
    evalCode_eq_interpretName genericFilterName x (nameCode x) (PSet.Equiv.refl _)

/-- Evaluation at an automorphic presentation of the canonical generic filter
is the corresponding actual name action. -/
theorem evalCode_mapped_generic (σ : β ≃o β) (x : bSet β) :
    (⊤ : β) ≤ evalCode (mapName σ genericFilterName) (nameCode x) =ᴮ mapName σ x := by
  simpa only [interpretName_mapped_generic] using
    evalCode_eq_interpretName (mapName σ genericFilterName) x (nameCode x) (PSet.Equiv.refl _)

/-- Invariant names therefore have the same value in every automorphic generic
presentation. Relating arbitrary same-extension presentations is a further theorem. -/
theorem evalCode_invariant_generic_orbit (x : bSet β)
    (hx : ∀ σ : β ≃o β, (⊤ : β) ≤ mapName σ x =ᴮ x) (σ : β ≃o β) :
    (⊤ : β) ≤ evalCode (mapName σ genericFilterName) (nameCode x) =ᴮ x :=
  (le_inf (evalCode_mapped_generic σ x) (hx σ)).trans bv_eq_trans

end Scotts.Forcing
end Mod_Scotts_Forcing_CodeEvaluation

section Mod_Scotts_Forcing_GroundAutomorphisms
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Automorphism covariance with an original-ground predicate

Every actual formula of the expanded language is covariant. The new atomic case
uses the proved covariance of the join over check names. Ground parameters are
fixed, while other parameters are transported by the same recursive action.
-/

open Fol bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.GroundStructure

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

private theorem args_refl {n} (xs : DVec (bSet β) n) :
    (⊤ : β) ≤ (DVec.map2 (fun x y => x =ᴮ y) xs xs).fInf := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih => exact le_inf bv_refl ih

theorem term_covariance_congr (σ : β ≃o β) :
    ∀ {n l} (v : DVec (bSet β) n) (t : bounded_preterm language n l)
      (xs ys : DVec (bSet β) l),
      (⊤ : β) ≤ (DVec.map2 (fun x y => x =ᴮ y) ys (DVec.map (mapName σ) xs)).fInf →
      (⊤ : β) ≤
        boolean_realize_bounded_term (S := model β) (DVec.map (mapName σ) v) t ys =ᴮ
          mapName σ (boolean_realize_bounded_term (S := model β) v t xs)
  | _, _, v, .bd_var k, _, _, _ => by
      change (⊤ : β) ≤ (DVec.map (mapName σ) v).nth k.val k.isLt =ᴮ
        mapName σ (v.nth k.val k.isLt)
      rw [DVec.map_nth]
      exact bv_refl
  | _, _, _, .bd_func f, xs, ys, hargs =>
      bv_trans (hargs.trans ((model β).fun_congr f ys (DVec.map (mapName σ) xs)))
        (Expanded.function_covariance σ f xs)
  | _, _, v, .bd_app t s, xs, ys, hargs =>
      term_covariance_congr σ v t
        (.cons (boolean_realize_bounded_term (S := model β) v s .nil) xs)
        (.cons (boolean_realize_bounded_term (S := model β) (DVec.map (mapName σ) v)
          s .nil) ys)
        (le_inf (term_covariance_congr σ v s .nil .nil le_rfl) hargs)

theorem term_covariance (σ : β ≃o β) {n l} (v : DVec (bSet β) n)
    (t : bounded_preterm language n l) (xs : DVec (bSet β) l) :
    (⊤ : β) ≤
      boolean_realize_bounded_term (S := model β) (DVec.map (mapName σ) v) t
        (DVec.map (mapName σ) xs) =ᴮ
      mapName σ (boolean_realize_bounded_term (S := model β) v t xs) :=
  term_covariance_congr σ v t xs _ (args_refl _)

private theorem predicate_congr {ϕ : bSet β → β} (hϕ : B_ext ϕ)
    {x y : bSet β} (h : (⊤ : β) ≤ x =ᴮ y) : ϕ x = ϕ y := by
  apply le_antisymm
  · exact (le_inf (le_top.trans h) le_rfl).trans (hϕ x y)
  · exact (le_inf (le_top.trans (bv_symm h)) le_rfl).trans (hϕ y x)

private theorem eq_value_congr {x y x' y' : bSet β}
    (hx : (⊤ : β) ≤ x =ᴮ x') (hy : (⊤ : β) ≤ y =ᴮ y') :
    (x =ᴮ y) = (x' =ᴮ y') := by
  apply le_antisymm
  · exact bv_trans (le_top.trans (bv_symm hx)) (bv_trans le_rfl (le_top.trans hy))
  · exact bv_trans (le_top.trans hx) (bv_trans le_rfl (le_top.trans (bv_symm hy)))

private theorem mem_value_congr {x y x' y' : bSet β}
    (hx : (⊤ : β) ≤ x =ᴮ x') (hy : (⊤ : β) ≤ y =ᴮ y') :
    (x ∈ᴮ y) = (x' ∈ᴮ y') := by
  apply le_antisymm
  · exact mem_congr (le_top.trans hx) (le_top.trans hy) le_rfl
  · exact mem_congr (le_top.trans (bv_symm hx)) (le_top.trans (bv_symm hy)) le_rfl

theorem formula_covariance_congr (σ : β ≃o β) :
    ∀ {n l} (v : DVec (bSet β) n) (φ : bounded_preformula language n l)
      (xs ys : DVec (bSet β) l),
      (⊤ : β) ≤ (DVec.map2 (fun x y => x =ᴮ y) ys (DVec.map (mapName σ) xs)).fInf →
      boolean_realize_bounded_formula (S := model β) (DVec.map (mapName σ) v) φ ys =
        σ (boolean_realize_bounded_formula (S := model β) v φ xs)
  | _, _, _, .bd_falsum, _, _, _ => (map_bot σ).symm
  | _, _, v, .bd_equal t s, _, _, _ =>
      (eq_value_congr (term_covariance σ v t .nil)
        (term_covariance σ v s .nil)).trans (mapName_bv_eq σ _ _)
  | _, _, _, .bd_rel R, xs, ys, hargs => by
      cases R with
      | mem =>
        match xs, ys with
        | .cons x (.cons y .nil), .cons x' (.cons y' .nil) =>
          exact (mem_value_congr (hargs.trans inf_le_left)
            ((hargs.trans inf_le_right).trans inf_le_left)).trans (mapName_mem σ x y)
      | ground =>
        match xs, ys with
        | .cons x .nil, .cons y .nil =>
          exact (predicate_congr GroundPredicate.value_ext
            (hargs.trans inf_le_left)).trans (GroundPredicate.mapName_value σ x)
  | _, _, v, .bd_apprel φ t, xs, ys, hargs =>
      formula_covariance_congr σ v φ
        (.cons (boolean_realize_bounded_term (S := model β) v t .nil) xs)
        (.cons (boolean_realize_bounded_term (S := model β) (DVec.map (mapName σ) v)
          t .nil) ys)
        (le_inf (term_covariance σ v t .nil) hargs)
  | _, _, v, .bd_imp φ ψ, xs, ys, hargs => by
      simp only [boolean_realize_bounded_formula,
        formula_covariance_congr σ v φ xs ys hargs,
        formula_covariance_congr σ v ψ xs ys hargs, map_imp]
  | _, _, v, .bd_all φ, xs, ys, hargs => by
      change (⨅ x : bSet β, boolean_realize_bounded_formula (S := model β)
        (.cons x (DVec.map (mapName σ) v)) φ ys) =
        σ (⨅ x : bSet β, boolean_realize_bounded_formula (S := model β) (.cons x v) φ xs)
      rw [OrderIso.map_iInf]
      calc
        _ = ⨅ x : bSet β, boolean_realize_bounded_formula (S := model β)
            (.cons (mapName σ x) (DVec.map (mapName σ) v)) φ ys :=
          (nameEquiv σ).iInf_comp.symm
        _ = _ := by
          apply iInf_congr
          intro x
          exact formula_covariance_congr σ (.cons x v) φ xs ys hargs

theorem formula_covariance (σ : β ≃o β) {n l} (v : DVec (bSet β) n)
    (φ : bounded_preformula language n l) (xs : DVec (bSet β) l) :
    boolean_realize_bounded_formula (S := model β) (DVec.map (mapName σ) v) φ
      (DVec.map (mapName σ) xs) =
      σ (boolean_realize_bounded_formula (S := model β) v φ xs) :=
  formula_covariance_congr σ v φ xs _ (args_refl _)

theorem realize_covariance (σ : β ≃o β) {n} (φ : bounded_formula language n)
    (v : DVec (bSet β) n) :
    realize φ (DVec.map (mapName σ) v) = σ (realize φ v) :=
  formula_covariance σ v φ .nil

end Scotts.Forcing.GroundStructure
end Mod_Scotts_Forcing_GroundAutomorphisms

section Mod_Scotts_Forcing_GroundRelativization
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Literal relativization to a set in the expanded ground language

The relativized formula has one additional, final free parameter for its domain.
Its Boolean semantics is proved by syntax induction, including the restricted
universal quantifier. This is a syntactic operation on genuine formulas.
-/

open Fol bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.GroundStructure

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

def memFormula {n} (x y : bounded_term language n) : bounded_formula language n :=
  bd_apprel (bd_apprel (bd_rel Relation.mem) x) y

def relativize : ∀ {n l}, bounded_preformula language n l →
    bounded_preformula language (n + 1) l
  | _, _, .bd_falsum => .bd_falsum
  | _, _, .bd_equal t s => .bd_equal (t.cast (Nat.le_succ _)) (s.cast (Nat.le_succ _))
  | _, _, .bd_rel r => .bd_rel r
  | _, _, .bd_apprel φ t => .bd_apprel (relativize φ) (t.cast (Nat.le_succ _))
  | _, _, .bd_imp φ ψ => .bd_imp (relativize φ) (relativize ψ)
  | n, _, .bd_all φ => .bd_all (.bd_imp
      (memFormula (bd_var ⟨0, by omega⟩) (bd_var ⟨n + 1, by omega⟩)) (relativize φ))

noncomputable def relativeValue (A : bSet β) : ∀ {n l}, DVec (bSet β) n →
    bounded_preformula language n l → DVec (bSet β) l → β
  | _, _, _, .bd_falsum, _ => ⊥
  | _, _, v, .bd_equal t s, _ =>
      boolean_realize_bounded_term (S := model β) v t .nil =ᴮ
        boolean_realize_bounded_term (S := model β) v s .nil
  | _, _, _, .bd_rel r, xs => relationMap r xs
  | _, _, v, .bd_apprel φ t, xs => relativeValue A v φ
      (.cons (boolean_realize_bounded_term (S := model β) v t .nil) xs)
  | _, _, v, .bd_imp φ ψ, xs => imp (relativeValue A v φ xs) (relativeValue A v ψ xs)
  | _, _, v, .bd_all φ, xs => ⨅ x : bSet β, imp (x ∈ᴮ A) (relativeValue A (.cons x v) φ xs)

private theorem trunc_concat {n} (v : DVec (bSet β) n) (A : bSet β) :
    (DVec.concat v A).trunc n (Nat.le_succ n) = v := by
  induction v with
  | nil => rfl
  | cons x v ih => simpa only [DVec.concat, DVec.trunc] using congrArg (DVec.cons x) ih

private theorem term_cast_concat {n} (v : DVec (bSet β) n) (A : bSet β)
    (t : bounded_term language n) :
    boolean_realize_bounded_term (S := model β) (DVec.concat v A)
      (t.cast (Nat.le_succ n)) .nil =
    boolean_realize_bounded_term (S := model β) v t .nil := by
  erw [boolean_realize_cast_bounded_term]
  erw [trunc_concat]

theorem relativize_realize (A : bSet β) :
    ∀ {n l} (v : DVec (bSet β) n) (φ : bounded_preformula language n l)
      (xs : DVec (bSet β) l),
      boolean_realize_bounded_formula (S := model β) (DVec.concat v A)
        (relativize φ) xs = relativeValue A v φ xs
  | _, _, _, .bd_falsum, _ => rfl
  | _, _, v, .bd_equal t s, _ => by
      simp only [relativize, boolean_realize_bounded_formula, term_cast_concat, relativeValue]
      rfl
  | _, _, _, .bd_rel r, _ => rfl
  | _, _, v, .bd_apprel φ t, xs => by
      simp only [relativize, boolean_realize_bounded_formula, term_cast_concat]
      exact relativize_realize A v φ _
  | _, _, v, .bd_imp φ ψ, xs => by
      simp only [relativize, boolean_realize_bounded_formula,
        relativize_realize A v φ xs, relativize_realize A v ψ xs, relativeValue]
  | _, _, v, .bd_all φ, xs => by
      cases xs
      change (⨅ x : bSet β, imp
        ((model β).rel_map Relation.mem
          (.cons x (.cons ((DVec.concat v A).nth _ _) .nil)))
        (boolean_realize_bounded_formula (S := model β)
          (.cons x (DVec.concat v A)) (relativize φ) .nil)) = _
      simp only [DVec.concat_nth_last, model, relationMap]
      apply iInf_congr
      intro x
      exact congrArg (imp (x ∈ᴮ A)) (relativize_realize A (.cons x v) φ .nil)

end Scotts.Forcing.GroundStructure
end Mod_Scotts_Forcing_GroundRelativization

section Mod_Scotts_Forcing_LocalFilterIsomorphisms
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! Local-to-global transport of Boolean ultrafilters. Equality of forcing
extensions is not an assumption substituted for a local isomorphism: extracting
that isomorphism is the separate same-extension theorem still to be proved. -/

namespace Scotts.Forcing

universe u
variable {β : Type u} [BooleanAlgebra β] {p q : β}

/-- Restrict an isomorphism of principal ideals to a smaller principal ideal. -/
def restrictPrincipalIso (e : Set.Iic p ≃o Set.Iic q) (d : Set.Iic p) :
    Set.Iic d.val ≃o Set.Iic (e d).val where
  toFun x := ⟨(e ⟨x.val, x.property.trans d.property⟩).val, e.monotone x.property⟩
  invFun y := ⟨(e.symm ⟨y.val, y.property.trans (e d).property⟩).val,
    by
      have h := e.symm.monotone
        (show (⟨y.val, y.property.trans (e d).property⟩ : Set.Iic q) ≤ e d from y.property)
      rw [e.symm_apply_apply] at h
      exact h⟩
  left_inv x := by
    apply Subtype.ext
    change (e.symm (e ⟨x.val, x.property.trans d.property⟩)).val = x.val
    rw [e.symm_apply_apply]
  right_inv y := by
    apply Subtype.ext
    change (e (e.symm ⟨y.val, y.property.trans (e d).property⟩)).val = y.val
    rw [e.apply_symm_apply]
  map_rel_iff' := by
    intro x y
    exact e.le_iff_le

/-- A local isomorphism transporting two filters becomes global whenever a
Boolean value separates those filters in opposite directions. -/
theorem exists_auto_of_separated_local_filter_iso
    (F G : Order.PFilter β) (hp : p ∈ F) (hq : q ∈ G)
    (e : Set.Iic p ≃o Set.Iic q)
    (he : ∀ x : Set.Iic p, x.val ∈ F ↔ (e x).val ∈ G)
    (r : β) (hrF : r ∈ F) (hrG : rᶜ ∈ G) :
    ∃ σ : β ≃o β, ∀ b : β, b ∈ F ↔ σ b ∈ G := by
  let v : Set.Iic q := ⟨q ⊓ rᶜ, inf_le_left⟩
  let d : Set.Iic p := ⟨(p ⊓ r) ⊓ (e.symm v).val, inf_le_left.trans inf_le_left⟩
  have hv : v.val ∈ G := Order.PFilter.inf_mem hq hrG
  have hinv : (e.symm v).val ∈ F := (he (e.symm v)).mpr (by
    simpa only [e.apply_symm_apply] using hv)
  have hd : d.val ∈ F := Order.PFilter.inf_mem (Order.PFilter.inf_mem hp hrF) hinv
  have hed : (e d).val ∈ G := (he d).mp hd
  have hd_le_r : d.val ≤ r := inf_le_left.trans inf_le_right
  have hed_le : (e d).val ≤ rᶜ := by
    have hh : e d ≤ v := by
      have hh := e.monotone (show d ≤ e.symm v from inf_le_right)
      simpa only [e.apply_symm_apply] using hh
    have hh' : (e d).val ≤ q ⊓ rᶜ := hh
    exact hh'.trans inf_le_right
  have hdisj : Disjoint d.val (e d).val :=
    disjoint_compl_right.mono hd_le_r hed_le
  let σ := swapPrincipal hdisj (restrictPrincipalIso e d)
  have hσ : ∀ x : Set.Iic d.val,
      σ x.val = (e ⟨x.val, x.property.trans d.property⟩).val :=
    swapPrincipal_apply_left hdisj (restrictPrincipalIso e d)
  have hσd : σ d.val = (e d).val := hσ ⟨d.val, le_rfl⟩
  refine ⟨σ, fun b => ?_⟩
  calc
    b ∈ F ↔ b ⊓ d.val ∈ F := by simp only [Order.PFilter.inf_mem_iff, hd, and_true]
    _ ↔ (e ⟨b ⊓ d.val, inf_le_right.trans d.property⟩).val ∈ G :=
      he ⟨b ⊓ d.val, inf_le_right.trans d.property⟩
    _ ↔ σ (b ⊓ d.val) ∈ G := by rw [hσ ⟨b ⊓ d.val, inf_le_right⟩]
    _ ↔ σ b ∈ G := by rw [map_inf, hσd]; simp only [Order.PFilter.inf_mem_iff, hed, and_true]

/-- Complement-decision, in particular for Boolean ultrafilters, suffices for
the algebraic local-to-global step. No genericity is used here. -/
theorem exists_auto_of_local_ultrafilter_iso
    (F G : Order.PFilter β)
    (hFdec : ∀ b : β, b ∈ F ∨ bᶜ ∈ F) (hGdec : ∀ b : β, b ∈ G ∨ bᶜ ∈ G)
    (hp : p ∈ F) (hq : q ∈ G) (e : Set.Iic p ≃o Set.Iic q)
    (he : ∀ x : Set.Iic p, x.val ∈ F ↔ (e x).val ∈ G) :
    ∃ σ : β ≃o β, ∀ b : β, b ∈ F ↔ σ b ∈ G := by
  classical
  by_cases hFG : F = G
  · subst G
    exact ⟨OrderIso.refl β, fun _ => Iff.rfl⟩
  have hdiff : ∃ r : β, r ∈ F ∧ rᶜ ∈ G := by
    by_contra hn
    apply hFG
    apply SetLike.ext
    intro b
    constructor
    · intro hb
      rcases hGdec b with hg | hg
      · exact hg
      · exact False.elim (hn ⟨b, hb, hg⟩)
    · intro hb
      rcases hFdec b with hf | hf
      · exact hf
      · exact False.elim (hn ⟨bᶜ, hf, by simpa only [compl_compl] using hb⟩)
  obtain ⟨r, hrF, hrG⟩ := hdiff
  exact exists_auto_of_separated_local_filter_iso F G hp hq e he r hrF hrG

end Scotts.Forcing
end Mod_Scotts_Forcing_LocalFilterIsomorphisms

section Mod_Scotts_Forcing_ProjectionTreeIso
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! Relative binary trees have the same rectangle order over their common
base. Extending this actual dense order isomorphism yields an isomorphism of
the complete algebras which agrees on the embedded base. -/

namespace Scotts.Forcing

universe u v w
variable {β : Type u} {γ : Type v} {δ : Type w}
  [CompleteBooleanAlgebra β] [CompleteBooleanAlgebra γ] [CompleteBooleanAlgebra δ]

theorem binary_suffix_le (f : List Bool → γ)
    (hjoin : ∀ l, f (true :: l) ⊔ f (false :: l) = f l)
    {l m : List Bool} (h : m <:+ l) : f l ≤ f m := by
  obtain ⟨p, rfl⟩ := h
  induction p with
  | nil => exact le_rfl
  | cons b p ih => exact (binary_child_le f hjoin b (p ++ m)).trans ih

private theorem exists_longer_suffix_ne (l m : List Bool) (h : l.length < m.length) :
    ∃ k : List Bool, l <:+ k ∧ k.length = m.length ∧ k ≠ m := by
  let p := List.replicate (m.length - l.length - 1) true ++ l
  have hp : p.length + 1 = m.length := by simp only [p, List.length_append, List.length_replicate]; omega
  have ht : l <:+ true :: p := ⟨true :: List.replicate (m.length - l.length - 1) true, rfl⟩
  have hf : l <:+ false :: p := ⟨false :: List.replicate (m.length - l.length - 1) true, rfl⟩
  by_cases he : true :: p = m
  · exact ⟨false :: p, hf, hp, by intro hn; rw [← he] at hn; cases hn⟩
  · exact ⟨true :: p, ht, hp, he⟩

/-- A positive base rectangle can lie below another precisely by refining
the binary node and reducing its base coefficient. Full base projection of
every node rules out accidental local containments. -/
theorem tree_rectangle_le_iff (j : CompleteLatticeHom β γ) (f : List Bool → γ)
    (hjoin : ∀ l, f (true :: l) ⊔ f (false :: l) = f l)
    (hdisj : ∀ l, Disjoint (f (true :: l)) (f (false :: l)))
    (hproj : ∀ l, completeProjection j (f l) = ⊤)
    (l m : List Bool) (b c : β) (hb : ⊥ < b) :
    f l ⊓ j b ≤ f m ⊓ j c ↔ m <:+ l ∧ b ≤ c := by
  constructor
  · intro h
    have hbc : b ≤ c := by
      have hp := projection_mono j h
      simpa only [projection_inf_embed, hproj, top_inf_eq] using hp
    refine ⟨?_, hbc⟩
    have hlen : m.length ≤ l.length := by
      by_contra hn
      obtain ⟨k, hlk, hkm, hne⟩ := exists_longer_suffix_ne l m (Nat.lt_of_not_ge hn)
      have hkpos := projection_rectangle_pos j (f k) (hproj k) b hb
      have hkm' := binary_level_disjoint f hjoin hdisj hkm hne
      have hk : f k ⊓ j b ≤ f m :=
        (inf_le_inf_right _ (binary_suffix_le f hjoin hlk)).trans (h.trans inf_le_left)
      exact (ne_of_gt hkpos) ((hkm'.mono_left inf_le_left).eq_bot_of_le hk)
    let k := l.drop (l.length - m.length)
    have hkl : k <:+ l := List.drop_suffix _ _
    have hklen : k.length = m.length := by simp only [k, List.length_drop]; omega
    have heq : k = m := by
      by_contra hn
      have hkm := binary_level_disjoint f hjoin hdisj hklen hn
      have hpos := projection_rectangle_pos j (f l) (hproj l) b hb
      have hlk : f l ⊓ j b ≤ f k := inf_le_left.trans (binary_suffix_le f hjoin hkl)
      have hlm : f l ⊓ j b ≤ f m := h.trans inf_le_left
      exact (ne_of_gt hpos) ((hkm.mono_left hlk).eq_bot_of_le hlm)
    exact heq ▸ hkl
  · rintro ⟨hml, hbc⟩
    exact inf_le_inf (binary_suffix_le f hjoin hml) (OrderHomClass.monotone j hbc)

theorem tree_rectangle_injective (j : CompleteLatticeHom β γ) (f : List Bool → γ)
    (hjoin : ∀ l, f (true :: l) ⊔ f (false :: l) = f l)
    (hdisj : ∀ l, Disjoint (f (true :: l)) (f (false :: l)))
    (hproj : ∀ l, completeProjection j (f l) = ⊤) :
    Function.Injective (fun p : List Bool × {b : β // ⊥ < b} => f p.1 ⊓ j p.2.val) := by
  intro p q hpq
  have hle := (tree_rectangle_le_iff j f hjoin hdisj hproj p.1 q.1 p.2.val q.2.val p.2.property).mp hpq.le
  have hge := (tree_rectangle_le_iff j f hjoin hdisj hproj q.1 p.1 q.2.val p.2.val q.2.property).mp hpq.ge
  apply Prod.ext
  · exact hge.1.eq_of_length_le hle.1.length_le
  · exact Subtype.ext (le_antisymm hle.2 hge.2)

noncomputable def treeRectangleEquiv (j : CompleteLatticeHom β γ) (f : List Bool → γ)
    (hjoin : ∀ l, f (true :: l) ⊔ f (false :: l) = f l)
    (hdisj : ∀ l, Disjoint (f (true :: l)) (f (false :: l)))
    (hproj : ∀ l, completeProjection j (f l) = ⊤) :
    (List Bool × {b : β // ⊥ < b}) ≃ treeRectangles j f :=
  Equiv.ofBijective (fun p => ⟨f p.1 ⊓ j p.2.val, p.1, p.2.val, p.2.property, rfl⟩)
    ⟨fun _ _ h => tree_rectangle_injective j f hjoin hdisj hproj (congrArg Subtype.val h),
      by rintro ⟨a, l, b, hb, rfl⟩; exact ⟨(l, ⟨b, hb⟩), rfl⟩⟩

/-- A concrete dense relative binary-tree presentation. -/
structure DenseProjectionTree (j : CompleteLatticeHom β γ) where
  value : List Bool → γ
  root : value [] = ⊤
  join : ∀ l, value (true :: l) ⊔ value (false :: l) = value l
  disjoint : ∀ l, Disjoint (value (true :: l)) (value (false :: l))
  projection : ∀ l, completeProjection j (value l) = ⊤
  dense : PositiveDense (treeRectangles j value)

namespace DenseProjectionTree

variable {j : CompleteLatticeHom β γ} {k : CompleteLatticeHom β δ}

noncomputable def rectangleEquiv (A : DenseProjectionTree j) :
    (List Bool × {b : β // ⊥ < b}) ≃ treeRectangles j A.value :=
  treeRectangleEquiv j A.value A.join A.disjoint A.projection

@[simp] theorem rectangleEquiv_apply (A : DenseProjectionTree j)
    (p : List Bool × {b : β // ⊥ < b}) :
    (A.rectangleEquiv p).val = A.value p.1 ⊓ j p.2.val := rfl

noncomputable def rectangleIso (A : DenseProjectionTree j) (B : DenseProjectionTree k) :
    treeRectangles j A.value ≃o treeRectangles k B.value where
  toEquiv := A.rectangleEquiv.symm.trans B.rectangleEquiv
  map_rel_iff' := by
    intro a b
    obtain ⟨p, rfl⟩ := A.rectangleEquiv.surjective a
    obtain ⟨q, rfl⟩ := A.rectangleEquiv.surjective b
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    change B.value p.1 ⊓ k p.2.val ≤ B.value q.1 ⊓ k q.2.val ↔
      A.value p.1 ⊓ j p.2.val ≤ A.value q.1 ⊓ j q.2.val
    rw [tree_rectangle_le_iff k B.value B.join B.disjoint B.projection _ _ _ _ p.2.property,
      tree_rectangle_le_iff j A.value A.join A.disjoint A.projection _ _ _ _ p.2.property]

@[simp] theorem rectangleIso_apply (A : DenseProjectionTree j) (B : DenseProjectionTree k)
    (p : List Bool × {b : β // ⊥ < b}) :
    A.rectangleIso B (A.rectangleEquiv p) = B.rectangleEquiv p :=
  B.rectangleEquiv.congr_arg (A.rectangleEquiv.symm_apply_apply p)

/-- Extend the explicitly matched dense rectangles to the actual Boolean
completions. -/
noncomputable def orderIso (A : DenseProjectionTree j) (B : DenseProjectionTree k) : γ ≃o δ :=
  denseOrderIso A.dense B.dense (A.rectangleIso B)

theorem orderIso_rectangle (A : DenseProjectionTree j) (B : DenseProjectionTree k)
    (l : List Bool) (b : β) (hb : ⊥ < b) :
    A.orderIso B (A.value l ⊓ j b) = B.value l ⊓ k b := by
  have h := denseOrderIso_apply A.dense B.dense (A.rectangleIso B)
    (A.rectangleEquiv (l, ⟨b, hb⟩))
  simpa only [orderIso, rectangleIso_apply, rectangleEquiv_apply] using h

/-- The completion isomorphism respects the specified embedded base,
including zero, rather than merely yielding an abstract isomorphism. -/
theorem orderIso_base (A : DenseProjectionTree j) (B : DenseProjectionTree k) (b : β) :
    A.orderIso B (j b) = k b := by
  by_cases hb : b = ⊥
  · simp only [hb, map_bot]
  · simpa only [A.root, B.root, top_inf_eq] using
      A.orderIso_rectangle B [] b (bot_lt_iff_ne_bot.mpr hb)

end DenseProjectionTree

end Scotts.Forcing
end Mod_Scotts_Forcing_ProjectionTreeIso

section Mod_Scotts_Forcing_ProductClosedCover
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! Arbitrary Boolean covers have countable local subcovers below a positive
condition in the countably closed factor of the actual closed–CCC product. -/

namespace Scotts.Forcing.ProductAlgebra

open Set Flypitch Flypitch.RegularOpens

set_option backward.isDefEq.respectTransparency false

universe u v w z
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
variable [Nonempty X] [Nonempty Y]
variable {K : Type w}

theorem exists_cover_rectangle {D : Set (RegularOpens X)} (hD : DenseOmegaClosed D)
    (U : K → Algebra X Y) (hcover : (⨆ i, U i) = ⊤)
    (a : RegularOpens X) (b : RegularOpens Y) (ha : ⊥ < a) (hb : ⊥ < b) :
    ∃ d : RegularOpens X, ∃ c : RegularOpens Y, ∃ i : K,
      d ∈ D ∧ d ≤ a ∧ ⊥ < c ∧ c ≤ b ∧ rectangle d c ≤ U i := by
  have hp : ⊥ < rectangle a b := (rectangle_pos_iff _ _).mpr ⟨ha, hb⟩
  obtain ⟨i, hi⟩ := nonzero_wit' hp (show rectangle a b ≤ ⨆ i, U i from hcover.symm ▸ le_top)
  obtain ⟨d, c, hd, hc, hdc⟩ := exists_positive_rectangle_below _ hi
  have hbounds := (rectangle_le_iff hd hc).mp (hdc.trans inf_le_right)
  obtain ⟨d', hdD, hdd⟩ := hD.1.2 d hd
  exact ⟨d', c, i, hdD, hdd.trans hbounds.1, hc, hbounds.2,
    (inf_le_inf (OrderHomClass.monotone leftHom hdd) le_rfl).trans (hdc.trans inf_le_left)⟩

namespace ClosedCover

structure Choice (D : Set (RegularOpens X)) (U : K → Algebra X Y) (a : RegularOpens X) where
  left : RegularOpens X
  mem_dense : left ∈ D
  below : left ≤ a
  right : RegularOpens Y
  positive : ⊥ < right
  index : K
  selected : rectangle left right ≤ U index

def NoSubcover (D : Set (RegularOpens X)) (U : K → Algebra X Y) (a : RegularOpens X) : Prop :=
  ∀ d : RegularOpens X, d ∈ D → d ≤ a → ∀ s : Set K, s.Countable →
    ¬ leftHom (Y := Y) d ≤ ⨆ i ∈ s, U i

theorem extend_choices {D : Set (RegularOpens X)} (hD : DenseOmegaClosed D)
    (U : K → Algebra X Y) (hcover : (⨆ i, U i) = ⊤)
    (a : RegularOpens X) (ha : a ∈ D) (hn : NoSubcover D U a)
    {J : Type z} [LinearOrder J] [Countable J]
    (prev : J → Choice D U a) (hp : Antitone (fun j => (prev j).left)) :
    ∃ t : Choice D U a, ∀ j, t.left ≤ (prev j).left ∧ Disjoint t.right (prev j).right := by
  obtain ⟨d, hdD, hdpos, hda, hd⟩ := countable_chain_lower_bound hD a ha
    (fun j => (prev j).left) (fun j => (prev j).mem_dense) (fun j => (prev j).below) hp
  let b := ⨆ j, (prev j).right
  have hnb : b ≠ ⊤ := by
    intro hb
    change (⨆ j, (prev j).right) = ⊤ at hb
    apply hn d hdD hda (Set.range (fun j => (prev j).index)) (Set.countable_range _)
    have hexp : leftHom (Y := Y) d = ⨆ j, rectangle d (prev j).right := by
      unfold rectangle
      rw [← inf_iSup_eq, ← map_iSup, hb, map_top, inf_top_eq]
    rw [hexp]
    apply iSup_le
    intro j
    apply le_iSup_of_le (prev j).index
    apply le_iSup_of_le (Set.mem_range_self j)
    exact (inf_le_inf (OrderHomClass.monotone leftHom (hd j)) le_rfl).trans (prev j).selected
  have hbpos : ⊥ < bᶜ := bot_lt_iff_ne_bot.mpr (fun he => hnb (by
    have he' := congrArg (fun z : RegularOpens Y => zᶜ) he
    simpa only [compl_compl, compl_bot] using he'))
  obtain ⟨d', c, k, hd'D, hd'd, hc, hcb, hsel⟩ := exists_cover_rectangle hD U hcover d bᶜ hdpos hbpos
  refine ⟨⟨d', hd'D, hd'd.trans hda, c, hc, k, hsel⟩, fun j => ?_⟩
  exact ⟨hd'd.trans (hd j), le_compl_iff_disjoint_right.mp
    (hcb.trans (compl_le_compl (le_iSup (fun j => (prev j).right) j)))⟩

section Recursion

variable {D : Set (RegularOpens X)} (hD : DenseOmegaClosed D)
variable (U : K → Algebra X Y) (hcover : (⨆ i, U i) = ⊤)
variable (a : RegularOpens X) (ha : a ∈ D)
variable (hn : NoSubcover D U a) (d₀ : Choice D U a)
variable {J : Type z} [LinearOrder J] [WellFoundedLT J] [∀ i : J, Countable (Set.Iio i)]

noncomputable def step (i : J) (prev : ∀ j, j < i → Choice D U a) : Choice D U a := by
  classical
  exact if hp : Antitone (fun j : Set.Iio i => (prev j.val j.property).left) then
    (extend_choices hD U hcover a ha hn (fun j : Set.Iio i => prev j.val j.property) hp).choose
  else d₀

omit [WellFoundedLT J] in
theorem step_spec (i : J) (prev : ∀ j, j < i → Choice D U a)
    (hp : Antitone (fun j : Set.Iio i => (prev j.val j.property).left)) :
    ∀ j (hj : j < i), (step hD U hcover a ha hn d₀ i prev).left ≤ (prev j hj).left ∧
      Disjoint (step hD U hcover a ha hn d₀ i prev).right (prev j hj).right := by
  classical
  unfold step
  rw [dif_pos hp]
  exact fun j hj => (extend_choices hD U hcover a ha hn
    (fun j : Set.Iio i => prev j.val j.property) hp).choose_spec ⟨j, hj⟩

noncomputable def stage : J → Choice D U a := wellFounded_lt.fix (step hD U hcover a ha hn d₀)

theorem stage_eq (i : J) : stage hD U hcover a ha hn d₀ i =
    step hD U hcover a ha hn d₀ i (fun j _ => stage hD U hcover a ha hn d₀ j) :=
  WellFounded.fix_eq _ _ _

theorem stage_spec (i : J) : ∀ j, j < i →
    (stage hD U hcover a ha hn d₀ i).left ≤ (stage hD U hcover a ha hn d₀ j).left ∧
      Disjoint (stage hD U hcover a ha hn d₀ i).right (stage hD U hcover a ha hn d₀ j).right := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have hp : Antitone (fun j : Set.Iio i => (stage hD U hcover a ha hn d₀ j.val).left) := by
      intro j k hjk
      rcases lt_or_eq_of_le hjk with hlt | heq
      · exact (ih k.val k.property j.val hlt).1
      · subst k; exact le_rfl
    have hh := step_spec hD U hcover a ha hn d₀ i
      (fun j _ => stage hD U hcover a ha hn d₀ j) hp
    rw [stage_eq hD U hcover a ha hn d₀ i]
    exact hh

end Recursion

end ClosedCover

theorem exists_countable_subcover {D : Set (RegularOpens X)} (hD : DenseOmegaClosed D)
    (hccc : CCC (RegularOpens Y)) (U : K → Algebra X Y) (hcover : (⨆ i, U i) = ⊤)
    (a : RegularOpens X) (ha : ⊥ < a) :
    ∃ d : RegularOpens X, d ∈ D ∧ ⊥ < d ∧ d ≤ a ∧ ∃ s : Set K,
      s.Countable ∧ leftHom (Y := Y) d ≤ ⨆ i ∈ s, U i := by
  classical
  by_contra hn
  obtain ⟨a₀, ha₀D, ha₀a⟩ := hD.1.2 a ha
  have ha₀ : ⊥ < a₀ := nonzero_of_mem_DenseOmegaClosed hD ha₀D
  have hn₀ : ClosedCover.NoSubcover D U a₀ := by
    intro d hdD hda s hs he
    exact hn ⟨d, hdD, nonzero_of_mem_DenseOmegaClosed hD hdD, hda.trans ha₀a, s, hs, he⟩
  obtain ⟨d, c, k, hdD, hda, hc, _, hsel⟩ := exists_cover_rectangle hD U hcover a₀ ⊤ ha₀ bot_lt_top
  let d₀ : ClosedCover.Choice D U a₀ := ⟨d, hdD, hda, c, hc, k, hsel⟩
  let O := (Cardinal.aleph 1 : Cardinal.{v}).ord.ToType
  have hcardO : Cardinal.mk O = Cardinal.aleph 1 := Cardinal.mk_ord_toType _
  let : ∀ i : O, Countable (Set.Iio i) := fun i =>
    Cardinal.mk_le_aleph0_iff.mp (Cardinal.lt_aleph_one_iff.mp (by
      have h := Cardinal.mk_Iio_lt i (by simp [O])
      simpa only [hcardO] using h))
  let t : O → ClosedCover.Choice D U a₀ := ClosedCover.stage hD U hcover a₀ ha₀D hn₀ d₀
  have hdisj (i j : O) (hij : i ≠ j) : (t i).right ⊓ (t j).right ≤ ⊥ := by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact ((ClosedCover.stage_spec hD U hcover a₀ ha₀D hn₀ d₀ j i hlt).2.symm).le_bot
    · exact (ClosedCover.stage_spec hD U hcover a₀ ha₀D hn₀ d₀ i j hgt).2.le_bot
  have hcount := hccc O (fun i => (t i).right) (fun i => (t i).positive) hdisj
  rw [hcardO] at hcount
  exact (not_le_of_gt Cardinal.aleph0_lt_aleph_one) hcount

theorem exists_simultaneous_countable_subcover {D : Set (RegularOpens X)} (hD : DenseOmegaClosed D)
    (hccc : CCC (RegularOpens Y)) (U : ℕ → K → Algebra X Y)
    (hcover : ∀ n, (⨆ i, U n i) = ⊤) (a : RegularOpens X) (ha : ⊥ < a) :
    ∃ d : RegularOpens X, d ∈ D ∧ ⊥ < d ∧ d ≤ a ∧ ∃ s : Set K,
      s.Countable ∧ ∀ n, leftHom (Y := Y) d ≤ ⨆ i ∈ s, U n i := by
  classical
  obtain ⟨a₀, ha₀D, ha₀a⟩ := hD.1.2 a ha
  let T := {d : RegularOpens X // d ∈ D ∧ d ≤ a}
  have hstep (n : ℕ) (t : T) : ∃ q : T, ∃ s : Set K,
      q.val ≤ t.val ∧ s.Countable ∧ leftHom (Y := Y) q.val ≤ ⨆ i ∈ s, U n i := by
    obtain ⟨d, hdD, _, hdt, s, hs, hc⟩ := exists_countable_subcover hD hccc (U n) (hcover n)
      t.val (nonzero_of_mem_DenseOmegaClosed hD t.property.1)
    exact ⟨⟨d, hdD, hdt.trans t.property.2⟩, s, hdt, hs, hc⟩
  choose next selected hs using hstep
  let t : ℕ → T := Nat.rec ⟨a₀, ha₀D, ha₀a⟩ (fun n p => next n p)
  have hchain (n : ℕ) : (t (n + 1)).val ≤ (t n).val := (hs n (t n)).1
  let d := ⨅ n, (t n).val
  have hdD : d ∈ D := hD.2 (fun n => (t n).val) (fun n => (t n).property.1)
    (fun n => nonzero_of_mem_DenseOmegaClosed hD (t n).property.1) hchain
  let s : Set K := ⋃ n, selected n (t n)
  have hsc : s.Countable := Set.countable_iUnion (fun n => (hs n (t n)).2.1)
  refine ⟨d, hdD, nonzero_of_mem_DenseOmegaClosed hD hdD, (iInf_le _ 0).trans ha₀a,
    s, hsc, fun n => ?_⟩
  apply (OrderHomClass.monotone (leftHom (Y := Y)) (iInf_le _ (n + 1))).trans
  apply (hs n (t n)).2.2.trans
  apply iSup_mono
  intro i
  apply iSup_le
  intro hi
  exact le_iSup_of_le (Set.mem_iUnion.mpr ⟨n, hi⟩) le_rfl

end Scotts.Forcing.ProductAlgebra
end Mod_Scotts_Forcing_ProductClosedCover


