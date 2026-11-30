-- Prove2me | Definitions.hex_b9.hex_2c.Def_definable_saturated_scotts_12
-- name    : definable_saturated_scotts_12
-- status  : Definition
-- author  : @kmehltretter82
-- created : 2026-11-30T03:21:47.932201+00:00
-- url     : https://prove2.me/theorems/b92ce9bf-771e-4861-b8a1-2002bfe5c1ce
-- title:
--   Definable saturated arithmetic: forcing and category library (part 12)
-- statement:
--   Part 12 of the Collapse-Cohen forcing, internal saturated ultrapower, and hereditary category-obstruction development proving the relative consistency of CH with a definable saturated arithmetic isomorphism type having no ordinal-definable copy.
--
--   Includes topologically ordered modules: Scotts.Forcing.HomomorphismFunctions, Scotts.Cohen.ProductParameterSupport, Scotts.Cohen.RelativeStableDensity, Scotts.Forcing.ProductRelativeOrbit, Scotts.Forcing.RelativeConditionFixers, Scotts.Forcing.GroundWitnessClosure, Scotts.Arithmetic.NaturalCode, Scotts.Arithmetic.TermEvaluation, ... (9 modules).
--
--   **Formalization Note.** Ported under Apache-2.0 from Elliot Glazer's `definable-saturated` (commit `e683bba9e758323b43dd1d6206ed2f6fc9510f06`), reusing `Def_definable_saturated_arithmetic` and `Def_CH_Cohen_Library10`.
-- source:
--   https://github.com/elliotglazer/definable-saturated/tree/e683bba9e758323b43dd1d6206ed2f6fc9510f06/Scotts

import Definitions.hex_5a.hex_8d.Def_definable_saturated_arithmetic
import Definitions.hex_da.hex_77.Def_definable_saturated_erdos501
import Definitions.hex_d6.hex_2f.Def_definable_saturated_scotts_11
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Order.Group.End
import Mathlib.Data.Countable.Defs
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.PFun
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Countable
import Mathlib.Logic.Equiv.Set
import Mathlib.Logic.Small.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.ModelTheory.Arithmetic.Presburger.Basic
import Mathlib.ModelTheory.Definability
import Mathlib.ModelTheory.ElementaryMaps
import Mathlib.ModelTheory.Encoding
import Mathlib.ModelTheory.Satisfiability
import Mathlib.ModelTheory.Semantics
import Mathlib.ModelTheory.Ultraproducts
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.GaloisConnection.Basic
import Mathlib.Order.Hom.BoundedLattice
import Mathlib.Order.Hom.CompleteLattice
import Mathlib.Order.WellFounded
import Mathlib.Order.WithBot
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
import Mathlib.SetTheory.ZFC.VonNeumann
import Mathlib.Tactic.Choose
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

section Mod_Scotts_Forcing_HomomorphismFunctions
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Complete-homomorphism covariance for actual set-valued function graphs.
The unbounded presentations of functionality and injectivity are first
bounded by the union of the union of the graph. -/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.HomomorphismFunctions

universe u
variable {β γ : Type u}
  [NontrivialCompleteBooleanAlgebra β] [NontrivialCompleteBooleanAlgebra γ]

open HomomorphismBoundedTruth

@[simp] theorem homName_empty (j : CompleteLatticeHom β γ) : homName j (∅ : bSet β) = ∅ := by
  change bSet.mk PEmpty _ _ = bSet.mk PEmpty _ _
  congr 1 <;> funext i <;> exact i.elim

@[simp] theorem homName_insert1 (j : CompleteLatticeHom β γ) (x y : bSet β) :
    homName j (bSet.insert1 x y) = bSet.insert1 (homName j x) (homName j y) := by
  cases y with
  | mk α A B =>
    simp only [bSet.insert1, bSet.insert, homName_mk]
    congr 1
    · funext i; cases i <;> rfl
    · funext i; cases i with
      | none => exact map_top j
      | some i => rfl

@[simp] theorem homName_pair (j : CompleteLatticeHom β γ) (x y : bSet β) :
    homName j (pair x y) = pair (homName j x) (homName j y) := by
  change homName j (bSet.insert1 (bSet.insert1 x ∅)
    (bSet.insert1 (bSet.insert1 x (bSet.insert1 y ∅)) ∅)) = _
  rw [homName_insert1, homName_insert1, homName_insert1, homName_insert1,
    homName_insert1, homName_empty]
  rfl

@[simp] theorem homName_prod (j : CompleteLatticeHom β γ) (x y : bSet β) :
    homName j (prod x y) = prod (homName j x) (homName j y) := by
  cases x with | mk α A B =>
  cases y with | mk δ C D =>
  simp only [prod, homName_mk, bSet.type, bSet.func, bSet.bval, homName_pair, map_inf]

@[simp] theorem homName_union (j : CompleteLatticeHom β γ) (x : bSet β) :
    homName j (bv_union x) = bv_union (homName j x) := by
  cases x with
  | mk α A B =>
    have hA : A = fun i => bSet.mk (A i).type (A i).func (A i).bval := by
      funext i; cases A i; rfl
    rw [hA]
    simp only [bv_union, homName_mk, bSet.type, bSet.func, bSet.bval]
    congr 1
    funext i
    simp only [map_iSup, map_inf]
    apply iSup_congr; intro k
    congr 1
    exact (homName_mem j ((A i.1).func i.2)
      (bSet.mk (A k).type (A k).func (A k).bval)).symm

theorem homName_pair_mem (j : CompleteLatticeHom β γ) (x y f : bSet β) :
    pair (homName j x) (homName j y) ∈ᴮ homName j f = j (pair x y ∈ᴮ f) := by
  rw [← homName_pair, homName_mem]

theorem homName_is_total (j : CompleteLatticeHom β γ) (A B f : bSet β) :
    is_total (homName j A) (homName j B) (homName j f) = j (is_total A B f) := by
  unfold is_total
  apply hom_bounded_forall j A _ _
  · exact B_ext_iSup (h := fun y => B_ext_inf B_ext_const B_ext_pair_mem_left)
  · exact B_ext_iSup (h := fun y => B_ext_inf B_ext_const B_ext_pair_mem_left)
  · intro x
    exact hom_bounded_exists j B _ _ B_ext_pair_mem_right B_ext_pair_mem_right
      (fun y => homName_pair_mem j x y f)

theorem homName_is_surj (j : CompleteLatticeHom β γ) (A B f : bSet β) :
    is_surj (homName j A) (homName j B) (homName j f) = j (is_surj A B f) := by
  unfold is_surj
  apply hom_bounded_forall j B _ _
  · exact B_ext_iSup (h := fun x => B_ext_inf B_ext_const B_ext_pair_mem_right)
  · exact B_ext_iSup (h := fun x => B_ext_inf B_ext_const B_ext_pair_mem_right)
  · intro y
    exact hom_bounded_exists j A _ _ B_ext_pair_mem_left B_ext_pair_mem_left
      (fun x => homName_pair_mem j x y f)

/-- Every component of every ordered pair occurring in a graph lies here,
whether or not the graph is known to be a function or a relation. -/
noncomputable def components (f : bSet β) : bSet β := bv_union (bv_union f)

@[simp] theorem homName_components (j : CompleteLatticeHom β γ) (f : bSet β) :
    homName j (components f) = components (homName j f) := by
  simp only [components, homName_union]

theorem pair_components_mem (f x y : bSet β) {Γ : β} (h : Γ ≤ pair x y ∈ᴮ f) :
    Γ ≤ x ∈ᴮ components f ∧ Γ ≤ y ∈ᴮ components f := by
  have hm : Γ ≤ ({x, y} : bSet β) ∈ᴮ pair x y := by
    change Γ ≤ ({x, y} : bSet β) ∈ᴮ ({ {x}, {x, y} } : bSet β)
    simp only [mem_insert1, mem_singleton_bSet]
    exact le_sup_of_le_right (le_sup_of_le_left bv_refl)
  have hu : Γ ≤ ({x, y} : bSet β) ∈ᴮ bv_union f :=
    (bv_union_spec_split f _).mpr (le_iSup_of_le (pair x y) (le_inf h hm))
  constructor
  · apply (bv_union_spec_split (bv_union f) x).mpr
    apply le_iSup_of_le ({x, y} : bSet β)
    apply le_inf hu
    simp only [mem_insert1, mem_singleton_bSet]
    exact le_sup_of_le_left bv_refl
  · apply (bv_union_spec_split (bv_union f) y).mpr
    apply le_iSup_of_le ({x, y} : bSet β)
    apply le_inf hu
    simp only [mem_insert1, mem_singleton_bSet]
    exact le_sup_of_le_right (le_sup_of_le_left bv_refl)

noncomputable def comparison (injective : Bool) (f x y z w : bSet β) : β :=
  imp ((pair x z ∈ᴮ f) ⊓ (pair y w ∈ᴮ f))
    (if injective then imp (z =ᴮ w) (x =ᴮ y) else imp (x =ᴮ y) (z =ᴮ w))

noncomputable def allFour (A : bSet β) (P : bSet β → bSet β → bSet β → bSet β → β) : β :=
  ⨅ x : bSet β, imp (x ∈ᴮ A) (⨅ y : bSet β, imp (y ∈ᴮ A)
    (⨅ z : bSet β, imp (z ∈ᴮ A) (⨅ w : bSet β, imp (w ∈ᴮ A) (P x y z w))))

theorem allFour_elim {A : bSet β} {P : bSet β → bSet β → bSet β → bSet β → β}
    {Γ : β} {x y z w : bSet β} (hp : Γ ≤ allFour A P)
    (hx : Γ ≤ x ∈ᴮ A) (hy : Γ ≤ y ∈ᴮ A) (hz : Γ ≤ z ∈ᴮ A) (hw : Γ ≤ w ∈ᴮ A) :
    Γ ≤ P x y z w := by
  have h₁ := (le_inf (hp.trans (iInf_le _ x)) hx).trans bv_imp_elim
  have h₂ := (le_inf (h₁.trans (iInf_le _ y)) hy).trans bv_imp_elim
  have h₃ := (le_inf (h₂.trans (iInf_le _ z)) hz).trans bv_imp_elim
  exact (le_inf (h₃.trans (iInf_le _ w)) hw).trans bv_imp_elim

theorem comparison_bounded (injective : Bool) (f : bSet β) :
    (⨅ x, ⨅ y, ⨅ z, ⨅ w, comparison injective f x y z w) =
      allFour (components f) (comparison injective f) := by
  apply le_antisymm
  · apply le_iInf; intro x; rw [← deduction]
    apply le_iInf; intro y; rw [← deduction]
    apply le_iInf; intro z; rw [← deduction]
    apply le_iInf; intro w; rw [← deduction]
    exact (inf_le_left.trans (inf_le_left.trans (inf_le_left.trans inf_le_left))).trans
      ((iInf_le _ x).trans ((iInf_le _ y).trans ((iInf_le _ z).trans (iInf_le _ w))))
  · apply le_iInf; intro x
    apply le_iInf; intro y
    apply le_iInf; intro z
    apply le_iInf; intro w
    change _ ≤ imp ((pair x z ∈ᴮ f) ⊓ (pair y w ∈ᴮ f)) _
    rw [← deduction]
    let Δ := allFour (components f) (comparison injective f) ⊓
      ((pair x z ∈ᴮ f) ⊓ (pair y w ∈ᴮ f))
    have hxp := pair_components_mem f x z (Γ := Δ) (inf_le_right.trans inf_le_left)
    have hyp := pair_components_mem f y w (Γ := Δ) (inf_le_right.trans inf_le_right)
    exact (le_inf (allFour_elim inf_le_left hxp.1 hyp.1 hxp.2 hyp.2) inf_le_right).trans bv_imp_elim

@[simp] theorem comparison_ext_first (injective : Bool) (f y z w : bSet β) :
    B_ext (fun x => comparison injective f x y z w) := by
  cases injective <;> simp only [comparison, Bool.false_eq_true, ↓reduceIte]
  · exact B_ext_imp (h₁ := B_ext_inf B_ext_pair_mem_left B_ext_const)
      (h₂ := B_ext_imp (h₁ := B_ext_bv_eq_left) (h₂ := B_ext_const))
  · exact B_ext_imp (h₁ := B_ext_inf B_ext_pair_mem_left B_ext_const)
      (h₂ := B_ext_imp (h₁ := B_ext_const) (h₂ := B_ext_bv_eq_left))

@[simp] theorem comparison_ext_second (injective : Bool) (f x z w : bSet β) :
    B_ext (fun y => comparison injective f x y z w) := by
  cases injective <;> simp only [comparison, Bool.false_eq_true, ↓reduceIte]
  · exact B_ext_imp (h₁ := B_ext_inf B_ext_const B_ext_pair_mem_left)
      (h₂ := B_ext_imp (h₁ := B_ext_bv_eq_right) (h₂ := B_ext_const))
  · exact B_ext_imp (h₁ := B_ext_inf B_ext_const B_ext_pair_mem_left)
      (h₂ := B_ext_imp (h₁ := B_ext_const) (h₂ := B_ext_bv_eq_right))

@[simp] theorem comparison_ext_third (injective : Bool) (f x y w : bSet β) :
    B_ext (fun z => comparison injective f x y z w) := by
  cases injective <;> simp only [comparison, Bool.false_eq_true, ↓reduceIte]
  · exact B_ext_imp (h₁ := B_ext_inf B_ext_pair_mem_right B_ext_const)
      (h₂ := B_ext_imp (h₁ := B_ext_const) (h₂ := B_ext_bv_eq_left))
  · exact B_ext_imp (h₁ := B_ext_inf B_ext_pair_mem_right B_ext_const)
      (h₂ := B_ext_imp (h₁ := B_ext_bv_eq_left) (h₂ := B_ext_const))

@[simp] theorem comparison_ext_fourth (injective : Bool) (f x y z : bSet β) :
    B_ext (fun w => comparison injective f x y z w) := by
  cases injective <;> simp only [comparison, Bool.false_eq_true, ↓reduceIte]
  · exact B_ext_imp (h₁ := B_ext_inf B_ext_const B_ext_pair_mem_right)
      (h₂ := B_ext_imp (h₁ := B_ext_const) (h₂ := B_ext_bv_eq_right))
  · exact B_ext_imp (h₁ := B_ext_inf B_ext_const B_ext_pair_mem_right)
      (h₂ := B_ext_imp (h₁ := B_ext_bv_eq_right) (h₂ := B_ext_const))

theorem comparison_hom (j : CompleteLatticeHom β γ) (injective : Bool)
    (f x y z w : bSet β) :
    comparison injective (homName j f) (homName j x) (homName j y)
      (homName j z) (homName j w) = j (comparison injective f x y z w) := by
  cases injective <;>
    simp only [comparison, Bool.false_eq_true, ↓reduceIte, hom_map_imp,
      map_inf, homName_pair_mem, homName_bv_eq]

theorem allFour_comparison_hom (j : CompleteLatticeHom β γ) (injective : Bool)
    (A f : bSet β) :
    allFour (homName j A) (comparison injective (homName j f)) =
      j (allFour A (comparison injective f)) := by
  unfold allFour
  apply hom_bounded_forall j A _ _
  · exact B_ext_iInf (h := fun y => B_ext_imp (h₁ := B_ext_const) (h₂ :=
      B_ext_iInf (h := fun z => B_ext_imp (h₁ := B_ext_const) (h₂ :=
        B_ext_iInf (h := fun w => B_ext_imp (h₁ := B_ext_const) (h₂ :=
          comparison_ext_first injective _ y z w))))))
  · exact B_ext_iInf (h := fun y => B_ext_imp (h₁ := B_ext_const) (h₂ :=
      B_ext_iInf (h := fun z => B_ext_imp (h₁ := B_ext_const) (h₂ :=
        B_ext_iInf (h := fun w => B_ext_imp (h₁ := B_ext_const) (h₂ :=
          comparison_ext_first injective _ y z w))))))
  · intro x
    apply hom_bounded_forall j A _ _
    · exact B_ext_iInf (h := fun z => B_ext_imp (h₁ := B_ext_const) (h₂ :=
        B_ext_iInf (h := fun w => B_ext_imp (h₁ := B_ext_const) (h₂ :=
          comparison_ext_second injective _ _ z w))))
    · exact B_ext_iInf (h := fun z => B_ext_imp (h₁ := B_ext_const) (h₂ :=
        B_ext_iInf (h := fun w => B_ext_imp (h₁ := B_ext_const) (h₂ :=
          comparison_ext_second injective _ _ z w))))
    · intro y
      apply hom_bounded_forall j A _ _
      · exact B_ext_iInf (h := fun w => B_ext_imp (h₁ := B_ext_const) (h₂ :=
          comparison_ext_third injective _ _ _ w))
      · exact B_ext_iInf (h := fun w => B_ext_imp (h₁ := B_ext_const) (h₂ :=
          comparison_ext_third injective _ _ _ w))
      · intro z
        exact hom_bounded_forall j A _ _ (comparison_ext_fourth injective f x y z)
          (comparison_ext_fourth injective (homName j f) (homName j x) (homName j y)
            (homName j z)) (fun w => comparison_hom j injective f x y z w)

theorem homName_is_func (j : CompleteLatticeHom β γ) (f : bSet β) :
    is_func (homName j f) = j (is_func f) := by
  change (⨅ x, ⨅ y, ⨅ z, ⨅ w, comparison false (homName j f) x y z w) =
    j (⨅ x, ⨅ y, ⨅ z, ⨅ w, comparison false f x y z w)
  rw [comparison_bounded, comparison_bounded, ← homName_components]
  exact allFour_comparison_hom j false (components f) f

theorem homName_is_inj (j : CompleteLatticeHom β γ) (f : bSet β) :
    is_inj (homName j f) = j (is_inj f) := by
  have h (g : bSet β) : is_inj g = ⨅ x, ⨅ y, ⨅ z, ⨅ w,
      comparison true g x y z w := by
    simp only [is_inj, comparison, ↓reduceIte, curry_uncurry]
  have h' (g : bSet γ) : is_inj g = ⨅ x, ⨅ y, ⨅ z, ⨅ w,
      comparison true g x y z w := by
    simp only [is_inj, comparison, ↓reduceIte, curry_uncurry]
  rw [h, h', comparison_bounded, comparison_bounded, ← homName_components]
  exact allFour_comparison_hom j true (components f) f

theorem homName_is_function (j : CompleteLatticeHom β γ) (A B f : bSet β) :
    is_function (homName j A) (homName j B) (homName j f) =
      j (is_function A B f) := by
  simp only [is_function, is_func', homName_is_func, homName_is_total,
    ← homName_prod, homName_subset, map_inf]

theorem homName_is_injective_function (j : CompleteLatticeHom β γ) (A B f : bSet β) :
    is_injective_function (homName j A) (homName j B) (homName j f) =
      j (is_injective_function A B f) := by
  simp only [is_injective_function, homName_is_function, homName_is_inj, map_inf]

theorem homName_is_surj_onto (j : CompleteLatticeHom β γ) (A B f : bSet β) :
    is_surj_onto (homName j A) (homName j B) (homName j f) =
      j (is_surj_onto A B f) := by
  simp only [is_surj_onto, is_func', homName_is_func, homName_is_total,
    homName_is_surj, map_inf]

end Scotts.Forcing.HomomorphismFunctions
end Mod_Scotts_Forcing_HomomorphismFunctions

section Mod_Scotts_Cohen_ProductParameterSupport
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Local support for real and left-factor parameters

Countably many product coefficients have a common native countable Cohen
support after refining the left condition. Actual real names consequently
have local stabilizer support. Parameters lifted from the left universe are
fixed literally, so unique definitions from them and a real inherit local
support. This is not original-ground-real definability or a category theorem.
-/

open bSet Fol Flypitch Flypitch.RegularOpens
open scoped Flypitch

namespace Scotts.Cohen.ProductParameterSupport

open Scotts.Forcing ProductAlgebra ProductRelativeAutomorphisms

variable {I X : Type} [TopologicalSpace X] [Nonempty X]
variable {J : Type*} [Countable J]

/-- Localize a countable family simultaneously, retaining actual readings
in one countable right factor. The index type may be empty. -/
theorem exists_local_coefficient_support {D : Set (RegularOpens X)}
    (hD : DenseOmegaClosed D) (U : J → ProductAlgebra.Algebra X (Set I))
    (a : RegularOpens X) (ha : ⊥ < a) :
    ∃ d : RegularOpens X, d ∈ D ∧ ⊥ < d ∧ d ≤ a ∧
      ∃ S : Set I, S.Countable ∧ ∃ b : J → coordinateFactor S,
        ∀ j, leftHom d ⊓ U j = leftHom d ⊓ rightHom (b j).val := by
  classical
  obtain ⟨e, he⟩ := exists_surjective_nat (Option J)
  choose index hindex using he
  let U' : Option J → ProductAlgebra.Algebra X (Set I) := Option.elim' ⊥ U
  obtain ⟨d, hdD, hd, hda, b, hb⟩ :=
    exists_simultaneous_localization hD (ccc I) (fun n => U' (e n)) a ha
  choose S hSc hS using fun n => exists_countable_support (b n)
  let T := ⋃ n : ℕ, S n
  have hT : T.Countable := Set.countable_iUnion hSc
  refine ⟨d, hdD, hd, hda, T, hT,
    (fun j => ⟨b (index (some j)), (hS _).mono (Set.subset_iUnion S _)⟩), ?_⟩
  intro j
  have hj := hb (index (some j))
  rw [hindex] at hj
  exact hj

/-- Realhood may hold only on `Γ`. Both this condition and all parameter
equalities are retained after refining the left condition. -/
theorem exists_local_real_parameter_support {D : Set (RegularOpens X)}
    (hD : DenseOmegaClosed D) (e : J → bSet (ProductAlgebra.Algebra X (Set I)))
    (Γ : ProductAlgebra.Algebra X (Set I)) (he : ∀ j, Γ ≤ e j ⊆ᴮ omega)
    (a : RegularOpens X) (ha : ⊥ < a) :
    ∃ d : RegularOpens X, d ∈ D ∧ ⊥ < d ∧ d ≤ a ∧
      ∃ S : Set I, S.Countable ∧ ∀ σ : leftFixer X (Set I),
        (∀ b : coordinateFactor S, σ.val (rightHom b.val) = rightHom b.val) →
        σ.val (leftHom d ⊓ Γ) = leftHom d ⊓ Γ ∧
          ∀ j, leftHom d ⊓ Γ ≤ mapName σ.val (e j) =ᴮ e j := by
  classical
  let U : Option (J × ℕ) → ProductAlgebra.Algebra X (Set I) :=
    Option.elim' Γ (fun j => nameBits (e j.1) j.2)
  obtain ⟨d, hdD, hd, hda, S, hS, b, hb⟩ := exists_local_coefficient_support hD U a ha
  refine ⟨d, hdD, hd, hda, S, hS, fun σ hσ => ?_⟩
  have hΓ : σ.val (leftHom d ⊓ Γ) = leftHom d ⊓ Γ := by
    have hn := hb none
    change leftHom d ⊓ Γ = leftHom d ⊓ rightHom (b none).val at hn
    rw [hn, map_inf, σ.property d, hσ (b none)]
  refine ⟨hΓ, fun j => ?_⟩
  let r := homName (rightHom (X := X)) (realName (fun n => (b (some (j, n))).val))
  have hr : leftHom d ⊓ Γ ≤ e j =ᴮ r := by
    apply bv_trans (eq_realName_of_subset_omega (inf_le_right.trans (he j)))
    rw [show r = realName (fun n => rightHom (b (some (j, n))).val) from
      ProductRealLocalization.homName_realName _ _]
    apply ProductRealLocalization.realName_congr_on
    intro n
    have hn := congrArg (fun z : ProductAlgebra.Algebra X (Set I) => Γ ⊓ z) (hb (some (j, n)))
    simpa only [U, Option.elim', ← inf_assoc, inf_comm Γ (leftHom d)] using hn
  have hfixed : mapName σ.val r = r := by
    unfold r
    rw [ProductRealLocalization.homName_realName, mapName_realName]
    congr 1
    funext n
    exact hσ (b (some (j, n)))
  have hm : leftHom d ⊓ Γ ≤ mapName σ.val (e j) =ᴮ mapName σ.val r := by
    rw [mapName_bv_eq, ← hΓ]
    exact σ.val.monotone hr
  rw [hfixed] at hm
  exact bv_trans hm (bv_symm hr)

omit [Countable J] in
/-- A literal unique definition from a real and any finite tuple of names
lifted from the left universe has local countable right support. The left
parameters need not be check names, small sets, or ordinal codes. -/
theorem exists_local_definition_support {D : Set (RegularOpens X)}
    (hD : DenseOmegaClosed D) {n : ℕ} (φ : bounded_formula L_ZFC (n + 2))
    (p : DVec (bSet (RegularOpens X)) n) (r x : bSet (ProductAlgebra.Algebra X (Set I)))
    (Γ : ProductAlgebra.Algebra X (Set I)) (hr : Γ ≤ r ⊆ᴮ omega)
    (hx : Γ ≤ Expanded.uniqueDefinitionValue φ (.cons r (p.map (homName leftHom))) x)
    (a : RegularOpens X) (ha : ⊥ < a) :
    ∃ d : RegularOpens X, d ∈ D ∧ ⊥ < d ∧ d ≤ a ∧
      ∃ S : Set I, S.Countable ∧ ∀ σ : leftFixer X (Set I),
        (∀ b : coordinateFactor S, σ.val (rightHom b.val) = rightHom b.val) →
        σ.val (leftHom d ⊓ Γ) = leftHom d ⊓ Γ ∧
          leftHom d ⊓ Γ ≤ mapName σ.val x =ᴮ x := by
  obtain ⟨d, hdD, hd, hda, S, hS, hfix⟩ :=
    exists_local_real_parameter_support hD (fun _ : Unit => r) Γ (fun _ => hr) a ha
  refine ⟨d, hdD, hd, hda, S, hS, fun σ hσ => ?_⟩
  obtain ⟨hΓ, hreal⟩ := hfix σ hσ
  refine ⟨hΓ, Expanded.uniquely_defined_fixed_of_forced_parameters σ.val φ
    (.cons r (p.map (homName leftHom))) x hΓ ?_ (inf_le_right.trans hx)⟩
  intro i
  refine Fin.cases (hreal ()) (fun j => ?_) i
  change leftHom d ⊓ Γ ≤ mapName σ.val ((p.map (homName leftHom)).nth j.val j.isLt) =ᴮ
    (p.map (homName leftHom)).nth j.val j.isLt
  rw [DVec.map_nth, fixes_lifted_name leftHom σ.val σ.property]
  exact bv_refl

end Scotts.Cohen.ProductParameterSupport
end Mod_Scotts_Cohen_ProductParameterSupport

section Mod_Scotts_Cohen_RelativeStableDensity
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Local eventual stability of coordinate bits gives actual dense stable
sets in the closed-factor/Cohen product. Only finite refinement and a common
upper stage are used. The bit-stability hypotheses remain explicit. -/

namespace Scotts.Cohen.RelativeStableDensity

open Flypitch Flypitch.RegularOpens Scotts.Forcing Scotts.Forcing.ProductAlgebra
open Scotts.Forcing.ProductRelativeAutomorphisms

universe u v
variable {I X : Type u} [TopologicalSpace X] [Nonempty X]
variable {K : Type v} [SemilatticeSup K] [Nonempty K]

/-- Each coordinate becomes stable locally in the left factor, with a single
stage valid for every later stage on the retained condition. -/
def LocalBitStability (σ : K → leftFixer X (Set I)) : Prop :=
  ∀ (i : I) (a : RegularOpens X), ⊥ < a →
    ∃ d : RegularOpens X, ⊥ < d ∧ d ≤ a ∧ ∃ k : K, ∀ j, k ≤ j →
      leftHom d ⊓ (σ j).val (rightHom (coordinateBit i)) =
        leftHom d ⊓ (σ k).val (rightHom (coordinateBit i))

omit [Nonempty X] in
private theorem restrict_cut {a d : RegularOpens X} (hda : d ≤ a)
    {b c : ProductAlgebra.Algebra X (Set I)}
    (h : leftHom a ⊓ b = leftHom a ⊓ c) : leftHom d ⊓ b = leftHom d ⊓ c := by
  have hh := congrArg (fun z => leftHom d ⊓ z) h
  have hle := OrderHomClass.monotone (leftHom (X := X) (Y := Set I)) hda
  simpa only [← inf_assoc, inf_eq_left.mpr hle] using hh

/-- Finitely many coordinates can be made stable on one condition and from
one stage. No intersection of infinitely many positive conditions is used. -/
theorem exists_finite_stability (σ : K → leftFixer X (Set I)) (hσ : LocalBitStability σ)
    (s : Finset I) (a : RegularOpens X) (ha : ⊥ < a) :
    ∃ d : RegularOpens X, ⊥ < d ∧ d ≤ a ∧ ∃ k : K,
      ∀ i ∈ s, ∀ j, k ≤ j →
        leftHom d ⊓ (σ j).val (rightHom (coordinateBit i)) =
          leftHom d ⊓ (σ k).val (rightHom (coordinateBit i)) := by
  classical
  induction s using Finset.induction_on generalizing a with
  | empty =>
      exact ⟨a, ha, le_rfl, Classical.choice inferInstance, fun _ h => (Finset.notMem_empty _ h).elim⟩
  | @insert i s his ih =>
      obtain ⟨d, hd, hda, k, hk⟩ := ih a ha
      obtain ⟨e, he, hed, l, hl⟩ := hσ i d hd
      refine ⟨e, he, hed.trans hda, k ⊔ l, ?_⟩
      intro t ht j hj
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact (hl j (le_sup_right.trans hj)).trans (hl (k ⊔ l) le_sup_right).symm
      · exact (restrict_cut hed (hk t ht j (le_sup_left.trans hj))).trans
          (restrict_cut hed (hk t ht (k ⊔ l) le_sup_left)).symm

private theorem cut_inf {β : Type*} [CompleteBooleanAlgebra β]
    {a b c d e : β} (hb : a ⊓ b = a ⊓ c) (hd : a ⊓ d = a ⊓ e) :
    a ⊓ (b ⊓ d) = a ⊓ (c ⊓ e) := by
  calc
    a ⊓ (b ⊓ d) = (a ⊓ b) ⊓ (a ⊓ d) := by simp [inf_left_comm, inf_comm]
    _ = (a ⊓ c) ⊓ (a ⊓ e) := congrArg₂ (fun x y => x ⊓ y) hb hd
    _ = a ⊓ (c ⊓ e) := by simp [inf_left_comm, inf_comm]

private theorem cut_iInf {β : Type*} [CompleteBooleanAlgebra β] {J : Sort*}
    (a : β) (f g : J → β) (h : ∀ j, a ⊓ f j = a ⊓ g j) :
    a ⊓ (⨅ j, f j) = a ⊓ (⨅ j, g j) := by
  apply le_antisymm
  · apply le_inf inf_le_left
    apply le_iInf
    intro j
    exact ((le_inf inf_le_left (inf_le_right.trans (iInf_le _ j))).trans_eq (h j)).trans inf_le_right
  · apply le_inf inf_le_left
    apply le_iInf
    intro j
    exact ((le_inf inf_le_left (inf_le_right.trans (iInf_le _ j))).trans_eq (h j).symm).trans inf_le_right

private theorem cut_compl {β : Type*} [CompleteBooleanAlgebra β]
    {a b c : β} (h : a ⊓ b = a ⊓ c) : a ⊓ bᶜ = a ⊓ cᶜ := by
  have hh := congrArg (fun z => a ⊓ zᶜ) h
  simpa only [compl_inf, inf_sup_left, inf_compl_eq_bot, bot_sup_eq] using hh

/-- Agreement on the finitely many bits of a condition gives agreement on its
Boolean value, including the negative literals. -/
theorem condition_cut_eq {β : Type*} [CompleteBooleanAlgebra β]
    (f g : CompleteLatticeHom (Scotts.Cohen.Algebra I) β) (a : β) (p : Condition I)
    (h : ∀ i ∈ p.positive ∪ p.negative,
      a ⊓ f (coordinateBit i) = a ⊓ g (coordinateBit i)) :
    a ⊓ f p.value = a ⊓ g p.value := by
  rw [p.value_eq_bits, map_inf, map_inf]
  apply cut_inf
  · rw [map_iInf, map_iInf]
    exact cut_iInf a _ _ (fun i : p.positive => h i.val (Finset.mem_union_left _ i.property))
  · rw [map_iInf, map_iInf]
    apply cut_iInf
    intro i
    rw [map_compl', map_compl']
    exact cut_compl (h i.val (Finset.mem_union_right _ i.property))

/-- Every finite Cohen condition has a positive left refinement whose product
rectangle is eventually stable as an actual Boolean value. -/
theorem exists_stable_rectangle (σ : K → leftFixer X (Set I)) (hσ : LocalBitStability σ)
    (a : RegularOpens X) (ha : ⊥ < a) (p : Condition I) :
    ∃ d : RegularOpens X, ⊥ < d ∧ d ≤ a ∧ ∃ k : K,
      rectangle d p.value ∈ EventualAutomorphismLimits.stable (fun j => (σ j).val) k := by
  obtain ⟨d, hd, hda, k, hk⟩ := exists_finite_stability σ hσ (p.positive ∪ p.negative) a ha
  refine ⟨d, hd, hda, k, (rectangle_pos_iff _ _).mpr ⟨hd, p.value_pos⟩, ?_⟩
  intro j hkj
  have he := condition_cut_eq
    ((CompleteLatticeHom.OrderIso.toCompleteLatticeHom (σ j).val).comp rightHom)
    ((CompleteLatticeHom.OrderIso.toCompleteLatticeHom (σ k).val).comp rightHom)
    (leftHom d) p (fun i hi => hk i hi j hkj)
  change (σ j).val (leftHom d ⊓ rightHom p.value) =
    (σ k).val (leftHom d ⊓ rightHom p.value)
  rw [map_inf, map_inf, (σ j).property d, (σ k).property d]
  exact he

/-- Finite-condition density in the right factor and rectangle density in the
product turn local bit stability into a genuinely dense stable domain. -/
theorem positiveDense_stableUnion (σ : K → leftFixer X (Set I))
    (hσ : LocalBitStability σ) :
    PositiveDense (EventualAutomorphismLimits.stableUnion (fun k => (σ k).val)) := by
  constructor
  · intro b
    exact EventualAutomorphismLimits.stableUnion_positive _ b.property
  · intro b hb
    obtain ⟨a, c, ha, hc, hac⟩ := exists_positive_rectangle_below b hb
    obtain ⟨p, hp⟩ := Scotts.Cohen.exists_condition_below hc
    obtain ⟨d, hd, hda, k, hk⟩ := exists_stable_rectangle σ hσ a ha p
    refine ⟨⟨rectangle d p.value, Set.mem_iUnion.mpr ⟨k, hk⟩⟩, ?_⟩
    apply le_trans _ hac
    exact inf_le_inf (OrderHomClass.monotone leftHom hda) (OrderHomClass.monotone rightHom hp)

/-- Forward and inverse local bit stability suffice for a full relative limit.
The conclusion retains every value already stable along the original stages. -/
theorem exists_relative_limit (σ : K → leftFixer X (Set I))
    (hσ : LocalBitStability σ) (hInv : LocalBitStability (fun k => (σ k)⁻¹)) :
    ∃ Φ : leftFixer X (Set I), ∀ k (b : ProductAlgebra.Algebra X (Set I)),
      (∀ j, k ≤ j → (σ j).val b = (σ k).val b) → Φ.val b = (σ k).val b := by
  let hs := positiveDense_stableUnion σ hσ
  have hi : PositiveDense (EventualAutomorphismLimits.stableUnion (fun k => (σ k).val.symm)) :=
    positiveDense_stableUnion (fun k => (σ k)⁻¹) hInv
  let ht := EventualAutomorphismLimits.targetUnion_dense_of_inverse (fun k => (σ k).val) hi
  let Φ := EventualAutomorphismLimits.complete (fun k => (σ k).val) hs ht
  have hfix : ∀ a, Φ (leftHom a) = leftHom a :=
    EventualAutomorphismLimits.complete_fixes_embedding _ hs ht leftHom (fun k a => (σ k).property a)
  refine ⟨⟨Φ, hfix⟩, fun k b hb => ?_⟩
  exact EventualAutomorphismLimits.complete_eq_of_stable _ hs ht k b hb

end Scotts.Cohen.RelativeStableDensity
end Mod_Scotts_Cohen_RelativeStableDensity

section Mod_Scotts_Forcing_ProductRelativeOrbit
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Equality in an orbit, valued in the fixed Boolean factor. These laws use
actual recursive actions on names and full relative automorphisms. -/

namespace Scotts.Forcing.ProductRelativeOrbit

open bSet ProductRelativeAutomorphisms
open scoped Flypitch

universe u v
variable {α β : Type u} [NontrivialCompleteBooleanAlgebra α]
  [NontrivialCompleteBooleanAlgebra β]

theorem interior_auto (L : CompleteLatticeHom α β) (σ : fixer L) (b : β) :
    completeInterior L (σ.val b) = completeInterior L b := by
  have hi (a : α) : σ.val.symm (L a) = L a := by
    apply σ.val.injective
    rw [OrderIso.apply_symm_apply, σ.property a]
  apply le_antisymm
  · apply (le_interior_iff L _ _).mpr
    have h := σ.val.symm.monotone (embed_interior_le L (σ.val b))
    simpa only [hi, OrderIso.symm_apply_apply] using h
  · apply (le_interior_iff L _ _).mpr
    have h := σ.val.monotone (embed_interior_le L b)
    rw [σ.property (completeInterior L b)] at h
    exact h

noncomputable def orbitEq (L : CompleteLatticeHom α β) (x : bSet β)
    (σ τ : fixer L) : α := completeInterior L (mapName σ.val x =ᴮ mapName τ.val x)

theorem le_orbitEq_iff (L : CompleteLatticeHom α β) (x : bSet β)
    (σ τ : fixer L) (a : α) :
    a ≤ orbitEq L x σ τ ↔ L a ≤ mapName σ.val x =ᴮ mapName τ.val x :=
  le_interior_iff L a _

@[simp] theorem orbitEq_refl (L : CompleteLatticeHom α β) (x : bSet β)
    (σ : fixer L) : orbitEq L x σ σ = ⊤ := by
  apply top_unique
  apply (le_orbitEq_iff L x σ σ ⊤).mpr
  rw [map_top]
  exact bv_refl

theorem orbitEq_symm (L : CompleteLatticeHom α β) (x : bSet β)
    (σ τ : fixer L) : orbitEq L x σ τ = orbitEq L x τ σ := by
  unfold orbitEq
  rw [bv_eq_symm]

theorem orbitEq_trans (L : CompleteLatticeHom α β) (x : bSet β)
    (σ τ ρ : fixer L) : orbitEq L x σ τ ⊓ orbitEq L x τ ρ ≤ orbitEq L x σ ρ := by
  apply (le_orbitEq_iff L x σ ρ _).mpr
  rw [map_inf]
  exact bv_trans (inf_le_left.trans (embed_interior_le L _))
    (inf_le_right.trans (embed_interior_le L _))

theorem orbitEq_mul_left (L : CompleteLatticeHom α β) (x : bSet β)
    (ρ σ τ : fixer L) : orbitEq L x (ρ * σ) (ρ * τ) = orbitEq L x σ τ := by
  change completeInterior L (mapName (σ.val.trans ρ.val) x =ᴮ mapName (τ.val.trans ρ.val) x) = _
  rw [← mapName_comp, ← mapName_comp, mapName_bv_eq, interior_auto]
  rfl

theorem glue_orbitEq {ι : Type v} (L : CompleteLatticeHom α β) (x : bSet β)
    (p : ι → α) (hd : Pairwise (fun i j => Disjoint (p i) (p j)))
    (hc : (⨆ i, p i) = ⊤) (σ : ι → fixer L) (i : ι) :
    p i ≤ orbitEq L x (glue L p hd hc σ) (σ i) :=
  (le_orbitEq_iff L x _ _ _).mpr (glue_name_cut L p hd hc σ i x)

theorem glue_orbitEq_cut {ι : Type v} (L : CompleteLatticeHom α β) (x : bSet β)
    (p : ι → α) (hd : Pairwise (fun i j => Disjoint (p i) (p j)))
    (hc : (⨆ i, p i) = ⊤) (σ : ι → fixer L) (i : ι) (τ : fixer L) :
    p i ⊓ orbitEq L x (glue L p hd hc σ) τ = p i ⊓ orbitEq L x (σ i) τ := by
  have hg := glue_orbitEq L x p hd hc σ i
  apply le_antisymm
  · apply le_inf inf_le_left
    exact (inf_le_inf (hg.trans_eq (orbitEq_symm L x _ _)) le_rfl).trans
      (orbitEq_trans L x _ _ _)
  · apply le_inf inf_le_left
    exact (inf_le_inf hg le_rfl).trans (orbitEq_trans L x _ _ _)

end Scotts.Forcing.ProductRelativeOrbit
end Mod_Scotts_Forcing_ProductRelativeOrbit

section Mod_Scotts_Forcing_RelativeConditionFixers
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Patching relative automorphisms to fix a condition

A relative automorphism which fixes a condition below an embedded base value
can be patched with the identity on the complementary base piece. The patched
automorphism fixes the condition globally and has the original action on all
Boolean values and arbitrary-rank names below the retained piece.
-/

open bSet
open scoped Flypitch

namespace Scotts.Forcing.RelativeConditionFixers

open ProductRelativeAutomorphisms

universe u
variable {α β : Type u} [NontrivialCompleteBooleanAlgebra α]
  [NontrivialCompleteBooleanAlgebra β]

def piece (d : α) : Bool → α
  | false => dᶜ
  | true => d

theorem piece_disjoint (d : α) : Pairwise (fun i j => Disjoint (piece d i) (piece d j)) := by
  intro i j hij
  cases i <;> cases j
  · exact (hij rfl).elim
  · exact disjoint_iff.mpr compl_inf_eq_bot
  · exact disjoint_iff.mpr inf_compl_eq_bot
  · exact (hij rfl).elim

theorem piece_cover (d : α) : (⨆ i, piece d i) = ⊤ := by
  simp [piece, iSup_bool_eq]

def action (L : CompleteLatticeHom α β) (σ : fixer L) : Bool → fixer L
  | false => 1
  | true => σ

noncomputable def patch (L : CompleteLatticeHom α β) (d : α) (σ : fixer L) : fixer L :=
  glue L (piece d) (piece_disjoint d) (piece_cover d) (action L σ)

theorem patch_cut (L : CompleteLatticeHom α β) (d : α) (σ : fixer L) (b : β) :
    L d ⊓ (patch L d σ).val b = L d ⊓ σ.val b :=
  glue_cut L (piece d) (piece_disjoint d) (piece_cover d) (action L σ) true b

theorem patch_compl_cut (L : CompleteLatticeHom α β) (d : α) (σ : fixer L) (b : β) :
    L dᶜ ⊓ (patch L d σ).val b = L dᶜ ⊓ b :=
  glue_cut L (piece d) (piece_disjoint d) (piece_cover d) (action L σ) false b

theorem patch_name_cut (L : CompleteLatticeHom α β) (d : α) (σ : fixer L) (x : bSet β) :
    L d ≤ mapName (patch L d σ).val x =ᴮ mapName σ.val x :=
  glue_name_cut L (piece d) (piece_disjoint d) (piece_cover d) (action L σ) true x

theorem patch_name_compl_cut (L : CompleteLatticeHom α β) (d : α) (σ : fixer L)
    (x : bSet β) : L dᶜ ≤ mapName (patch L d σ).val x =ᴮ x := by
  have h := glue_name_cut L (piece d) (piece_disjoint d) (piece_cover d) (action L σ) false x
  change L dᶜ ≤ mapName (patch L d σ).val x =ᴮ mapName (OrderIso.refl β) x at h
  simpa only [mapName_refl] using h

/-- The local condition-fixing hypothesis is sufficient for global fixing
by the patch. Neither injectivity of L nor positivity is required. -/
theorem patch_fixes_condition (L : CompleteLatticeHom α β) (d : α) (σ : fixer L)
    (Γ : β) (hΓ : L d ⊓ σ.val Γ = L d ⊓ Γ) : (patch L d σ).val Γ = Γ := by
  apply PartitionAutomorphisms.eq_of_cuts (fun i => L (piece d i))
    (image_partition_cover L (piece d) (piece_cover d))
  intro i
  cases i with
  | false => exact patch_compl_cut L d σ Γ
  | true => exact (patch_cut L d σ Γ).trans hΓ

theorem exists_condition_fixer (L : CompleteLatticeHom α β) (d : α) (σ : fixer L)
    (Γ : β) (hΓ : L d ⊓ σ.val Γ = L d ⊓ Γ) :
    ∃ τ : fixer L, τ.val Γ = Γ ∧
      (∀ b : β, L d ⊓ τ.val b = L d ⊓ σ.val b) ∧
      ∀ x : bSet β, L d ≤ mapName τ.val x =ᴮ mapName σ.val x :=
  ⟨patch L d σ, patch_fixes_condition L d σ Γ hΓ,
    patch_cut L d σ, patch_name_cut L d σ⟩

/-- Global invariance under the condition fixer implies local invariance
under every relative automorphism fixing the condition on that base piece. -/
theorem locally_fixed_name (L : CompleteLatticeHom α β) (Γ : β) (A : bSet β)
    (hA : ∀ v : fixer L, v.val Γ = Γ → (⊤ : β) ≤ mapName v.val A =ᴮ A)
    (d : α) (σ : fixer L) (hΓ : L d ⊓ σ.val Γ = L d ⊓ Γ) :
    L d ≤ mapName σ.val A =ᴮ A :=
  bv_trans (bv_symm (patch_name_cut L d σ A))
    (le_top.trans (hA (patch L d σ) (patch_fixes_condition L d σ Γ hΓ)))

/-- Equality of the two condition images on a base piece normalizes the
two images of any condition-invariant name on that same piece. -/
theorem relative_image_equality (L : CompleteLatticeHom α β) (Γ : β) (A : bSet β)
    (hA : ∀ v : fixer L, v.val Γ = Γ → (⊤ : β) ≤ mapName v.val A =ᴮ A)
    (d : α) (σ ρ : fixer L) (hΓ : L d ⊓ σ.val Γ = L d ⊓ ρ.val Γ) :
    L d ≤ mapName σ.val A =ᴮ mapName ρ.val A := by
  let v : fixer L := ρ⁻¹ * σ
  have hρ : ρ.val.symm (L d) = L d := (ρ⁻¹).property d
  have hv : L d ⊓ v.val Γ = L d ⊓ Γ := by
    change L d ⊓ ρ.val.symm (σ.val Γ) = L d ⊓ Γ
    have hh := congrArg ρ.val.symm hΓ
    simpa only [map_inf, hρ, OrderIso.symm_apply_apply] using hh
  have hlocal := locally_fixed_name L Γ A hA d v hv
  have hmap := ρ.val.monotone hlocal
  rw [ρ.property d, ← mapName_bv_eq] at hmap
  have hcomp : mapName ρ.val (mapName v.val A) = mapName σ.val A := by
    rw [mapName_comp]
    congr 1
    apply OrderIso.ext
    funext b
    change ρ.val (ρ.val.symm (σ.val b)) = σ.val b
    exact ρ.val.apply_symm_apply _
  rwa [hcomp] at hmap

/-- Actual membership transfers between orbit images with locally equal
condition images. This is an arbitrary-rank name statement. -/
theorem relative_image_membership (L : CompleteLatticeHom α β) (Γ : β) (A : bSet β)
    (hA : ∀ v : fixer L, v.val Γ = Γ → (⊤ : β) ≤ mapName v.val A =ᴮ A)
    (x : bSet β) (hx : (⊤ : β) ≤ x ∈ᴮ A)
    (d : α) (σ ρ : fixer L) (hΓ : L d ⊓ σ.val Γ = L d ⊓ ρ.val Γ) :
    L d ≤ mapName σ.val x ∈ᴮ mapName ρ.val A := by
  have hm : (⊤ : β) ≤ mapName σ.val x ∈ᴮ mapName σ.val A := by
    rw [mapName_mem, ← map_top σ.val]
    exact σ.val.monotone hx
  exact subst_congr_mem_right' (relative_image_equality L Γ A hA d σ ρ hΓ)
    (le_top.trans hm)

end Scotts.Forcing.RelativeConditionFixers
end Mod_Scotts_Forcing_RelativeConditionFixers

section Mod_Scotts_Forcing_GroundWitnessClosure
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Bounds for actual expanded-language witnesses

At each constructed rank, a small catalogue contains maximum-principle witnesses
for every formula and every finite tuple of canonical names in that rank. Local
Boolean equality reduces arbitrary tuples of members to these canonical tuples.
Thus the next rank contains witnesses for all existential statements with
parameters in the original rank, including parameters that are mixed names.
-/

open Fol bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.GroundStructure

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

theorem realize_congr_under {n} (φ : bounded_formula language n)
    (v w : DVec (bSet β) n) {Γ : β}
    (h : ∀ i : Fin n, Γ ≤ v.nth i.val i.isLt =ᴮ w.nth i.val i.isLt) :
    Γ ⊓ realize φ v ≤ realize φ w := by
  apply le_trans (b := (⨅ i : Fin n, (model β).eq
    (v.nth i.val i.isLt) (w.nth i.val i.isLt)) ⊓ realize φ v)
  · exact inf_le_inf_right _ (le_iInf h)
  · exact boolean_realize_bounded_formula_congr (inferInstance : Nonempty (model β))
      v w φ .nil

theorem exists_congr_under {n} (φ : bounded_formula language (n + 1))
    (v w : DVec (bSet β) n) {Γ : β}
    (h : ∀ i : Fin n, Γ ≤ v.nth i.val i.isLt =ᴮ w.nth i.val i.isLt) :
    Γ ⊓ (⨆ x : bSet β, realize φ (.cons x v)) ≤
      ⨆ x : bSet β, realize φ (.cons x w) := by
  rw [inf_iSup_eq]
  apply iSup_le
  intro x
  apply le_iSup_of_le x
  apply realize_congr_under
  intro i
  refine Fin.cases ?_ (fun j => h j) i
  exact bv_refl

/-- Simultaneous local representatives for a finite tuple of members. -/
theorem local_tuple_representation (A : bSet β) :
    ∀ {n} (v : DVec (bSet β) n) {Γ : β}, ⊥ < Γ →
      (∀ i : Fin n, Γ ≤ v.nth i.val i.isLt ∈ᴮ A) →
      ∃ (Δ : β) (w : DVec A.type n), ⊥ < Δ ∧ Δ ≤ Γ ∧
        ∀ i : Fin n, Δ ≤ v.nth i.val i.isLt =ᴮ
          (w.map A.func).nth i.val i.isLt
  | 0, .nil, Γ, hΓ, _ => ⟨Γ, .nil, hΓ, le_rfl, fun i => Fin.elim0 i⟩
  | n + 1, .cons x v, Γ, hΓ, hm => by
      have hx : Γ ≤ x ∈ᴮ A := hm 0
      rw [mem_unfold] at hx
      obtain ⟨i, hi⟩ := nonzero_inf_of_nonzero_le_supr hΓ hx
      obtain ⟨Δ, w, hΔ, hle, hw⟩ := local_tuple_representation A v hi
        (fun j => inf_le_left.trans (hm j.succ))
      refine ⟨Δ, .cons i w, hΔ, hle.trans inf_le_left, ?_⟩
      intro j
      refine Fin.cases ?_ (fun k => hw k) j
      exact hle.trans (inf_le_right.trans inf_le_right)

noncomputable def maximumWitness {n} (φ : bounded_formula language (n + 1))
    (v : DVec (bSet β) n) : bSet β :=
  Classical.choose (maximum_principle (fun x => realize φ (.cons x v))
    (realize_first_ext φ v))

theorem maximumWitness_spec {n} (φ : bounded_formula language (n + 1))
    (v : DVec (bSet β) n) :
    (⨆ x : bSet β, realize φ (.cons x v)) =
      realize φ (.cons (maximumWitness φ v) v) :=
  Classical.choose_spec (maximum_principle (fun x => realize φ (.cons x v))
    (realize_first_ext φ v))

def WitnessRequest (α : Ordinal) :=
  Σ n : ℕ, bounded_formula language (n + 1) × DVec (RankHierarchy.stage (β := β) α).type n

instance (α : Ordinal) : Small.{0} (WitnessRequest (β := β) α) := by
  unfold WitnessRequest
  infer_instance

noncomputable def requestedWitness (α : Ordinal) (r : WitnessRequest (β := β) α) :
    bSet β := maximumWitness r.2.1 (r.2.2.map (RankHierarchy.stage α).func)

noncomputable def witnessStep (α : Ordinal) : Ordinal :=
  max (Order.succ α)
    (⨆ r : WitnessRequest (β := β) α, Order.succ (dom (requestedWitness α r)).rank)

theorem lt_witnessStep (α : Ordinal) : α < witnessStep (β := β) α :=
  (Order.lt_succ α).trans_le (le_max_left _ _)

theorem requestedWitness_mem (α : Ordinal) (r : WitnessRequest (β := β) α) :
    (⊤ : β) ≤ requestedWitness α r ∈ᴮ RankHierarchy.stage (witnessStep (β := β) α) := by
  apply mem_of_mem_subset
    (RankHierarchy.subset_stage_of_le ((Ordinal.le_iSup _ r).trans (le_max_right _ _)))
    (RankHierarchy.name_mem_succ_rank (requestedWitness α r))

/-- The bound also works for arbitrary (possibly mixed) parameters. -/
theorem witnessStep_exists (α : Ordinal) {n}
    (φ : bounded_formula language (n + 1)) (v : DVec (bSet β) n) :
    (⨅ i : Fin n, v.nth i.val i.isLt ∈ᴮ RankHierarchy.stage α) ⊓
        (⨆ x : bSet β, realize φ (.cons x v)) ≤
      ⨆ x : bSet β, (x ∈ᴮ RankHierarchy.stage (witnessStep (β := β) α)) ⊓
        realize φ (.cons x v) := by
  apply FiniteCheck.le_of_locally_le
  intro Γ hΓ hΓle
  obtain ⟨Δ, w, hΔ, hΔΓ, hw⟩ := local_tuple_representation (RankHierarchy.stage α) v hΓ
    (fun i => (hΓle.trans inf_le_left).trans (iInf_le _ i))
  let v' := w.map (RankHierarchy.stage (β := β) α).func
  let r : WitnessRequest (β := β) α := ⟨n, φ, w⟩
  let x := requestedWitness α r
  have hex : Δ ≤ ⨆ z : bSet β, realize φ (.cons z v') :=
    (le_inf le_rfl (hΔΓ.trans (hΓle.trans inf_le_right))).trans
      (exists_congr_under φ v v' hw)
  have hx : Δ ≤ realize φ (.cons x v') := by
    exact hex.trans_eq (maximumWitness_spec φ v')
  have hv : Δ ≤ realize φ (.cons x v) := by
    apply (le_inf le_rfl hx).trans
    apply realize_congr_under
    intro i
    refine Fin.cases ?_ (fun j => bv_symm (hw j)) i
    exact bv_refl
  refine ⟨Δ, hΔ, hΔΓ, le_iSup_of_le x ?_⟩
  exact le_inf (le_top.trans (requestedWitness_mem α r)) hv

end Scotts.Forcing.GroundStructure
end Mod_Scotts_Forcing_GroundWitnessClosure

section Mod_Scotts_Arithmetic_NaturalCode
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# First-order recognition of the natural-number arithmetic structure

Total operation graphs on omega are determined by the usual recursion
equations. Thus recognition requires no additional recursion-certificate
language. The semantic identification here is with actual `ZFSet` arithmetic;
its eventual internal use still requires the corresponding model argument.
-/

open FirstOrder FirstOrder.Language

namespace Scotts.Arithmetic.NaturalCode

universe u
open SetCodes Scotts.SetTheory.SatisfactionCodes Scotts.SetTheory.AssignmentGraphs
open Erdos501.FOL

def RecursiveArithmetic (add mul : ZFSet.{u}) : Prop :=
  (∀ x ∈ ZFSet.omega, triple x ∅ x ∈ add) ∧
  (∀ x ∈ ZFSet.omega, ∀ y ∈ ZFSet.omega, ∀ z ∈ ZFSet.omega,
    triple x y z ∈ add → triple x (insert y y) (insert z z) ∈ add) ∧
  (∀ x ∈ ZFSet.omega, triple x ∅ ∅ ∈ mul) ∧
  (∀ x ∈ ZFSet.omega, ∀ y ∈ ZFSet.omega, ∀ z ∈ ZFSet.omega,
    ∀ w ∈ ZFSet.omega, triple x y z ∈ mul → triple z x w ∈ add →
      triple x (insert y y) w ∈ mul)

theorem canonical_recursive :
    RecursiveArithmetic NaturalNumbers.code.{u}.add NaturalNumbers.code.mul := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨m, rfl⟩ := mem_omega_iff_natSet.mp hx
    simpa only [← natSet_zero, Nat.add_zero] using
      (NaturalNumbers.code_add m 0 m).mpr (Nat.add_zero m).symm
  · intro x hx y hy z hz h
    obtain ⟨m, rfl⟩ := mem_omega_iff_natSet.mp hx
    obtain ⟨n, rfl⟩ := mem_omega_iff_natSet.mp hy
    obtain ⟨k, rfl⟩ := mem_omega_iff_natSet.mp hz
    have hk := (NaturalNumbers.code_add m n k).mp h
    rw [← natSet_succ, ← natSet_succ, NaturalNumbers.code_add]
    omega
  · intro x hx
    obtain ⟨m, rfl⟩ := mem_omega_iff_natSet.mp hx
    simpa only [← natSet_zero] using (NaturalNumbers.code_mul m 0 0).mpr (by omega)
  · intro x hx y hy z hz w hw hm ha
    obtain ⟨m, rfl⟩ := mem_omega_iff_natSet.mp hx
    obtain ⟨n, rfl⟩ := mem_omega_iff_natSet.mp hy
    obtain ⟨k, rfl⟩ := mem_omega_iff_natSet.mp hz
    obtain ⟨l, rfl⟩ := mem_omega_iff_natSet.mp hw
    have hk := (NaturalNumbers.code_mul m n k).mp hm
    have hl := (NaturalNumbers.code_add k m l).mp ha
    rw [← natSet_succ, NaturalNumbers.code_mul]
    simp [Nat.mul_add, hk, hl]

theorem addition_values {add mul : ZFSet.{u}} (h : RecursiveArithmetic add mul)
    (m n : ℕ) : triple (natSet m) (natSet n) (natSet (m + n)) ∈ add := by
  induction n with
  | zero => simpa only [natSet_zero, Nat.add_zero] using h.1 _ (natSet_mem_omega m)
  | succ n ih =>
    simpa only [← natSet_succ, Nat.add_succ] using
      h.2.1 _ (natSet_mem_omega m) _ (natSet_mem_omega n)
        _ (natSet_mem_omega (m + n)) ih

theorem multiplication_values {add mul : ZFSet.{u}} (h : RecursiveArithmetic add mul)
    (m n : ℕ) : triple (natSet m) (natSet n) (natSet (m * n)) ∈ mul := by
  induction n with
  | zero => simpa only [natSet_zero, Nat.mul_zero] using h.2.2.1 _ (natSet_mem_omega m)
  | succ n ih =>
    simpa only [← natSet_succ, Nat.mul_succ] using
      h.2.2.2 _ (natSet_mem_omega m) _ (natSet_mem_omega n)
        _ (natSet_mem_omega (m * n)) _ (natSet_mem_omega (m * n + m)) ih
        (addition_values h (m * n) m)

theorem operation_subset_of_values {f g : ZFSet.{u}}
    (hf : BinaryOperation ZFSet.omega f) (op : ℕ → ℕ → ℕ)
    (hv : ∀ m n, triple (natSet m) (natSet n) (natSet (op m n)) ∈ f)
    (hg : ∀ m n, triple (natSet m) (natSet n) (natSet (op m n)) ∈ g) : f ⊆ g := by
  intro t ht
  obtain ⟨x, hx, y, hy, z, hz, rfl⟩ := hf.2 t ht
  obtain ⟨m, rfl⟩ := mem_omega_iff_natSet.mp hx
  obtain ⟨n, rfl⟩ := mem_omega_iff_natSet.mp hy
  obtain ⟨v, _, _, hunique⟩ := hf.1 _ (natSet_mem_omega m) _ (natSet_mem_omega n)
  have hzv := hunique z ht
  have hov := hunique _ (hv m n)
  rw [hzv.trans hov.symm]
  exact hg m n

theorem recursive_unique {add mul : ZFSet.{u}}
    (ha : BinaryOperation ZFSet.omega add) (hm : BinaryOperation ZFSet.omega mul)
    (h : RecursiveArithmetic add mul) :
    add = NaturalNumbers.code.add ∧ mul = NaturalNumbers.code.mul := by
  constructor
  · apply le_antisymm
    · exact operation_subset_of_values ha (· + ·) (addition_values h)
        (addition_values canonical_recursive)
    · exact operation_subset_of_values NaturalNumbers.code.valid.2.2.1 (· + ·)
        (addition_values canonical_recursive) (addition_values h)
  · apply le_antisymm
    · exact operation_subset_of_values hm (· * ·) (multiplication_values h)
        (multiplication_values canonical_recursive)
    · exact operation_subset_of_values NaturalNumbers.code.valid.2.2.2 (· * ·)
        (multiplication_values canonical_recursive) (multiplication_values h)

@[simp] private theorem std_pair (v : Fin 2 → ZFSet.{0}) :
    Structure.funMap (L := L) Func.pair v = ZFSet.pair (v 0) (v 1) := rfl
@[simp] private theorem std_mem (v : Fin 2 → ZFSet.{0}) :
    Structure.RelMap (L := L) Rel.mem v ↔ v 0 ∈ v 1 := Iff.rfl
@[simp] private theorem std_omega (v : Fin 0 → ZFSet.{0}) :
    Structure.funMap (L := L) Func.omega v = ZFSet.omega := rfl
@[simp] private theorem std_empty (v : Fin 0 → ZFSet.{0}) :
    Structure.funMap (L := L) Func.emptyset v = ∅ := rfl

theorem successorFormula_realize (x y : ZFSet.{0}) :
    successorFormula.Realize default ![x, y] ↔ y = insert x x := by
  simp [successorFormula, succF, allF, iffF, memF, orF, eqF, varT,
    Relations.boundedFormula₂, Relations.boundedFormula, Term.bdEqual,
    BoundedFormula.Realize, Term.realize]
  constructor
  · intro h
    apply ZFSet.ext
    intro z
    simpa only [ZFSet.mem_insert_iff, or_comm] using h z
  · intro h
    rw [h]
    intro z
    simp only [ZFSet.mem_insert_iff, or_comm]

private theorem successorF_realize {n : ℕ} {e : Empty → ZFSet.{0}}
    (s t : Tm) (v : Fin n → ZFSet.{0}) :
    (successorF s t n).Realize e v ↔
      (t n).realize (Sum.elim e v) =
        insert ((s n).realize (Sum.elim e v)) ((s n).realize (Sum.elim e v)) := by
  rw [successorF, Scotts.FOL.Composition.predicateF_realize_env]
  have ht : (fun i : Fin 2 => (![s, t] i n).realize (Sum.elim e v)) =
      ![(s n).realize (Sum.elim e v), (t n).realize (Sum.elim e v)] := by
    funext i
    fin_cases i <;> rfl
  rw [ht, show e = (default : Empty → ZFSet.{0}) from Subsingleton.elim _ _]
  exact successorFormula_realize _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem naturalCodeFormula_realize_iff (D zero one add mul : ZFSet.{0}) :
    naturalCodeFormula.Realize default ![D, zero, one, add, mul] ↔
      D = ZFSet.omega ∧ zero = ∅ ∧ one = insert ∅ ∅ ∧
        BinaryOperation ZFSet.omega add ∧ BinaryOperation ZFSet.omega mul ∧
          RecursiveArithmetic add mul := by
  simp only [naturalCodeFormula, naturalCodeF, recursiveArithmeticF,
    andsF, andF, allIn, allF, exF, impF, BoundedFormula.realize_inf,
    BoundedFormula.realize_all, BoundedFormula.realize_ex, BoundedFormula.realize_imp,
    successorF_realize]
  simp [binaryOperationF, app2F, andF, allIn, exIn, allF, exF, impF, memF, eqF,
    varT, empT, omT, pairT, BoundedFormula.Realize, BoundedFormula.realize_inf,
    Relations.boundedFormula₂, Relations.boundedFormula, Term.bdEqual, Term.realize,
    BinaryOperation, RecursiveArithmetic, triple]

theorem naturalCodeFormula_iff (D zero one add mul : ZFSet.{0}) :
    naturalCodeFormula.Realize default ![D, zero, one, add, mul] ↔
      D = NaturalNumbers.code.domain ∧ zero = NaturalNumbers.code.zero ∧
        one = NaturalNumbers.code.one ∧ add = NaturalNumbers.code.add ∧
          mul = NaturalNumbers.code.mul := by
  rw [naturalCodeFormula_realize_iff]
  constructor
  · rintro ⟨hD, hzero, hone, ha, hm, hrec⟩
    obtain ⟨ha', hm'⟩ := recursive_unique ha hm hrec
    refine ⟨hD, ?_, ?_, ha', hm'⟩
    · simpa only [NaturalNumbers.code_zero, natSet_zero] using hzero
    · rw [NaturalNumbers.code_one, natSet_succ 0, natSet_zero]
      exact hone
  · rintro ⟨rfl, rfl, rfl, rfl, rfl⟩
    refine ⟨rfl, ?_, ?_, NaturalNumbers.code.valid.2.2.1,
      NaturalNumbers.code.valid.2.2.2, canonical_recursive⟩
    · rw [NaturalNumbers.code_zero, natSet_zero]
    · rw [NaturalNumbers.code_one, natSet_succ 0, natSet_zero]

end Scotts.Arithmetic.NaturalCode
end Mod_Scotts_Arithmetic_NaturalCode

section Mod_Scotts_Arithmetic_TermEvaluation
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! A uniform first-order certificate predicate for arithmetic term evaluation.
The parameters are actual set codes of the structure and finite assignments. -/

open FirstOrder FirstOrder.Language Erdos501.FOL

namespace Scotts.Arithmetic.TermEvaluation

open SetCodes SyntaxTrees Scotts.SetTheory.SatisfactionCodes
open Scotts.SetTheory.AssignmentGraphs Scotts.SetTheory.FormulaTrees

namespace Sem

noncomputable def var (i : ZFSet.{0}) := ZFSet.pair (tag 0) i
noncomputable def zero : ZFSet.{0} := TermTree.zero.code
noncomputable def one : ZFSet.{0} := TermTree.one.code
noncomputable def add (t s : ZFSet.{0}) := ZFSet.pair (tag 3) (ZFSet.pair t s)
noncomputable def mul (t s : ZFSet.{0}) := ZFSet.pair (tag 4) (ZFSet.pair t s)

def value (E t n v z : ZFSet.{0}) : Prop :=
  ZFSet.pair t (ZFSet.pair n (ZFSet.pair v z)) ∈ E

def closed (T : ZFSet.{0}) : Prop :=
  (∀ t s, add t s ∈ T → t ∈ T ∧ s ∈ T) ∧
  (∀ t s, mul t s ∈ T → t ∈ T ∧ s ∈ T)

def binaryClause (E t s n v f z D : ZFSet.{0}) : Prop :=
  ∃ x ∈ D, ∃ y ∈ D, value E t n v x ∧ value E s n v y ∧ triple x y z ∈ f

def recursion (D z₀ z₁ plus times T E : ZFSet.{0}) : Prop := closed T ∧
  ∀ n ∈ ZFSet.omega, ∀ v, Scotts.FOL.Satisfaction.Sem.assignment n D v →
    ∀ z ∈ D,
    (∀ i ∈ ZFSet.omega, var i ∈ T →
      (value E (var i) n v z ↔ ZFSet.pair i z ∈ v ∨ (i ∉ n ∧ z = z₀))) ∧
    (zero ∈ T → (value E zero n v z ↔ z = z₀)) ∧
    (one ∈ T → (value E one n v z ↔ z = z₁)) ∧
    (∀ t s, add t s ∈ T → (value E (add t s) n v z ↔ binaryClause E t s n v plus z D)) ∧
    (∀ t s, mul t s ∈ T → (value E (mul t s) n v z ↔ binaryClause E t s n v times z D))

end Sem

open Scotts.FOL.Satisfaction (tagT assignmentF)

@[simp] private theorem std_pair (v : Fin 2 → ZFSet.{0}) :
    Structure.funMap (L := L) Func.pair v = ZFSet.pair (v 0) (v 1) := rfl
@[simp] private theorem std_mem (v : Fin 2 → ZFSet.{0}) :
    Structure.RelMap (L := L) Rel.mem v ↔ v 0 ∈ v 1 := Iff.rfl
@[simp] private theorem std_empty (v : Fin 0 → ZFSet.{0}) :
    Structure.funMap (L := L) Func.emptyset v = ∅ := rfl
@[simp] private theorem std_omega (v : Fin 0 → ZFSet.{0}) :
    Structure.funMap (L := L) Func.omega v = ZFSet.omega := rfl
@[simp] private theorem std_pow (v : Fin 1 → ZFSet.{0}) :
    Structure.funMap (L := L) Func.powerset v = ZFSet.powerset (v 0) := rfl

private theorem realize_tagT (k n : ℕ) (v : Empty ⊕ Fin n → ZFSet.{0}) :
    (tagT k n).realize v = tag k := by
  induction k with
  | zero => simp [tagT, empT, tag]
  | succ k ih =>
    change ZFSet.powerset ((tagT k n).realize v) = tag (k + 1)
    rw [ih]
    simp [tag, Nat.cast_add, ZFSet.vonNeumann_add_one]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem recursionFormula_realize_iff (D z₀ z₁ plus times T E : ZFSet.{0}) :
    recursionFormula.Realize default ![D, z₀, z₁, plus, times, T, E] ↔
      Sem.recursion D z₀ z₁ plus times T E := by
  simp [recursionFormula, recursionF, closedF, binaryClauseF, valueF, varT', zeroT, oneT,
    addT, mulT, assignmentF, appF, isFunF, andsF, allIn, exIn, allF, exF,
    andF, orF, impF, iffF, notF, memF, eqF, varT, pairT, omT, empT,
    BoundedFormula.Realize, BoundedFormula.realize_inf, BoundedFormula.realize_sup,
    BoundedFormula.realize_iff, Relations.boundedFormula₂, Relations.boundedFormula,
    Term.bdEqual, Term.realize, Sem.recursion, Sem.closed, Sem.binaryClause, Sem.value,
    Sem.var, Sem.zero, Sem.one, Sem.add, Sem.mul, TermTree.code, triple,
    Scotts.FOL.Satisfaction.Sem.assignment, realize_tagT]

private theorem pair_graph_iff {D : ZFSet.{0}} {n : ℕ} (v : Fin n → D) (i : ℕ) (z : ZFSet.{0}) :
    ZFSet.pair (natSet i) z ∈ assignmentGraph (fun k => (v k).val) ↔
      ∃ hi : i < n, z = (v ⟨i, hi⟩).val := by
  constructor
  · intro h
    obtain ⟨j, hj⟩ := ZFSet.mem_range.mp h
    obtain ⟨hji, hx⟩ := ZFSet.pair_inj.mp hj
    have hidx : j.val = i := natSet_injective hji
    refine ⟨hidx ▸ j.isLt, ?_⟩
    have hfin : j = ⟨i, hidx ▸ j.isLt⟩ := Fin.ext hidx
    exact hx.symm.trans (congrArg (fun k => (v k).val) hfin)
  · rintro ⟨hi, rfl⟩
    exact ZFSet.mem_range_self (f := fun j : Fin n => ZFSet.pair (natSet j.val) (v j).val) ⟨i, hi⟩

theorem variable_clause_iff (c : Code.{0}) {n : ℕ} (v : Fin n → c.domain) (i : ℕ) (z : c.domain) :
    (ZFSet.pair (natSet i) z.val ∈ assignmentGraph (fun k => (v k).val) ∨
      (natSet i ∉ natSet n ∧ z.val = c.zero)) ↔ z = (TermTree.var i).eval c v := by
  rw [pair_graph_iff, natSet_mem_natSet]
  by_cases hi : i < n
  · simp only [TermTree.eval, dif_pos hi]
    constructor
    · rintro (⟨_, hz⟩ | ⟨hni, _⟩)
      · exact Subtype.ext hz
      · exact (hni hi).elim
    · intro hz
      exact Or.inl ⟨hi, congrArg Subtype.val hz⟩
  · simp only [TermTree.eval, dif_neg hi]
    constructor
    · rintro (⟨hni, _⟩ | ⟨_, hz⟩)
      · exact (hi hni).elim
      · exact Subtype.ext hz
    · intro hz
      exact Or.inr ⟨hi, congrArg Subtype.val hz⟩

theorem binary_clause_iff {D f E t s n v : ZFSet.{0}}
    (h : BinaryOperation D f) (x y z : D)
    (ht : ∀ a : D, Sem.value E t n v a.val ↔ a = x)
    (hs : ∀ a : D, Sem.value E s n v a.val ↔ a = y) :
    Sem.binaryClause E t s n v f z.val D ↔ z = h.eval x y := by
  constructor
  · rintro ⟨a, ha, b, hb, hta, hsb, hab⟩
    have hax : a = x.val := congrArg Subtype.val ((ht ⟨a, ha⟩).mp hta)
    have hby : b = y.val := congrArg Subtype.val ((hs ⟨b, hb⟩).mp hsb)
    rw [hax, hby] at hab
    exact Subtype.ext ((h.graph_iff x y z.val).mp hab)
  · intro hz
    refine ⟨x.val, x.property, y.val, y.property, (ht x).mpr rfl, (hs y).mpr rfl, ?_⟩
    exact (h.graph_iff x y z.val).mpr (congrArg Subtype.val hz)

/-- Any actual recursion certificate gives the unique correct value for
each genuine arithmetic term code in its domain. -/
theorem recursion_value_iff {c : Code.{0}} {T E : ZFSet.{0}}
    (h : Sem.recursion c.domain c.zero c.one c.add c.mul T E) (t : TermTree) :
    ∀ {n : ℕ} (v : Fin n → c.domain), t.code ∈ T → ∀ z : c.domain,
      Sem.value E t.code (natSet n) (assignmentGraph fun i => (v i).val) z.val ↔ z = t.eval c v := by
  induction t with
  | var i =>
    intro n v ht z
    exact ((h.2 _ (natSet_mem_omega n) _ (assignmentGraph_total v) z.val z.property).1
      (natSet i) (natSet_mem_omega i) ht).trans (variable_clause_iff c v i z)
  | zero =>
    intro n v ht z
    exact ((h.2 _ (natSet_mem_omega n) _ (assignmentGraph_total v) z.val z.property).2.1 ht).trans
      (by simp [TermTree.eval, Code.zeroElement, Subtype.ext_iff])
  | one =>
    intro n v ht z
    exact ((h.2 _ (natSet_mem_omega n) _ (assignmentGraph_total v) z.val z.property).2.2.1 ht).trans
      (by simp [TermTree.eval, Code.oneElement, Subtype.ext_iff])
  | add t s iht ihs =>
    intro n v ht z
    have hc := h.1.1 t.code s.code ht
    exact ((h.2 _ (natSet_mem_omega n) _ (assignmentGraph_total v) z.val z.property).2.2.2.1
      t.code s.code ht).trans (binary_clause_iff c.valid.2.2.1 _ _ z
        (iht v hc.1) (ihs v hc.2))
  | mul t s iht ihs =>
    intro n v ht z
    have hc := h.1.2 t.code s.code ht
    exact ((h.2 _ (natSet_mem_omega n) _ (assignmentGraph_total v) z.val z.property).2.2.2.2
      t.code s.code ht).trans (binary_clause_iff c.valid.2.2.2 _ _ z
        (iht v hc.1) (ihs v hc.2))

noncomputable def allTermCodes : ZFSet.{0} := ZFSet.range TermTree.code

@[simp] theorem code_mem_allTermCodes (t : TermTree) : t.code ∈ allTermCodes :=
  ZFSet.mem_range_self t

theorem add_mem_allTermCodes {t s : ZFSet.{0}} (h : Sem.add t s ∈ allTermCodes) :
    ∃ p q : TermTree, p.code = t ∧ q.code = s := by
  obtain ⟨r, hr⟩ := ZFSet.mem_range.mp h
  cases r with
  | add p q => exact ⟨p, q, ZFSet.pair_inj.mp (ZFSet.pair_inj.mp hr).2⟩
  | var i => simp [TermTree.code, Sem.add, ZFSet.pair_inj] at hr
  | zero => simp [TermTree.code, Sem.add, ZFSet.pair_inj] at hr
  | one => simp [TermTree.code, Sem.add, ZFSet.pair_inj] at hr
  | mul p q => simp [TermTree.code, Sem.add, ZFSet.pair_inj] at hr

theorem mul_mem_allTermCodes {t s : ZFSet.{0}} (h : Sem.mul t s ∈ allTermCodes) :
    ∃ p q : TermTree, p.code = t ∧ q.code = s := by
  obtain ⟨r, hr⟩ := ZFSet.mem_range.mp h
  cases r with
  | mul p q => exact ⟨p, q, ZFSet.pair_inj.mp (ZFSet.pair_inj.mp hr).2⟩
  | var i => simp [TermTree.code, Sem.mul, ZFSet.pair_inj] at hr
  | zero => simp [TermTree.code, Sem.mul, ZFSet.pair_inj] at hr
  | one => simp [TermTree.code, Sem.mul, ZFSet.pair_inj] at hr
  | add p q => simp [TermTree.code, Sem.mul, ZFSet.pair_inj] at hr

theorem allTermCodes_closed : Sem.closed allTermCodes := by
  constructor
  · intro t s h
    obtain ⟨p, q, rfl, rfl⟩ := add_mem_allTermCodes h
    exact ⟨code_mem_allTermCodes p, code_mem_allTermCodes q⟩
  · intro t s h
    obtain ⟨p, q, rfl, rfl⟩ := mul_mem_allTermCodes h
    exact ⟨code_mem_allTermCodes p, code_mem_allTermCodes q⟩

abbrev Entry (D : ZFSet.{0}) := Σ _ : TermTree, Σ n : ℕ, Fin n → D

noncomputable def entryCode (c : Code.{0}) (e : Entry c.domain) : ZFSet.{0} :=
  ZFSet.pair e.1.code (ZFSet.pair (natSet e.2.1)
    (ZFSet.pair (assignmentGraph fun i => (e.2.2 i).val) (e.1.eval c e.2.2).val))

noncomputable def evaluationSet (c : Code.{0}) : ZFSet.{0} := ZFSet.range (entryCode c)

theorem evaluationSet_value_iff (c : Code.{0}) (t : TermTree) {n : ℕ}
    (v : Fin n → c.domain) (z : c.domain) :
    Sem.value (evaluationSet c) t.code (natSet n) (assignmentGraph fun i => (v i).val) z.val ↔
      z = t.eval c v := by
  constructor
  · intro h
    obtain ⟨⟨s, m, w⟩, he⟩ := ZFSet.mem_range.mp h
    obtain ⟨hst, hn, hg, hz⟩ :=
      (ZFSet.pair_inj.mp he).imp_right (fun h => (ZFSet.pair_inj.mp h).imp_right ZFSet.pair_inj.mp)
    have hst' : s = t := TermTree.code_injective hst
    have hmn : m = n := natSet_injective hn
    subst s
    subst m
    have hwv : w = v := by
      have hvals := assignmentGraph_injective hg
      funext i
      exact Subtype.ext (congrFun hvals i)
    subst w
    exact Subtype.ext hz.symm
  · rintro rfl
    exact ZFSet.mem_range_self (f := entryCode c) ⟨t, n, v⟩

/-- An actual set of correct term values witnesses the uniform recursion
clauses for every finite assignment. -/
theorem evaluationSet_recursion (c : Code.{0}) :
    Sem.recursion c.domain c.zero c.one c.add c.mul allTermCodes (evaluationSet c) := by
  refine ⟨allTermCodes_closed, ?_⟩
  intro n hn g hg z hz
  obtain ⟨k, rfl⟩ := mem_omega_iff_natSet.mp hn
  obtain ⟨v, rfl⟩ := totalFunctionGraph_iff_exists_assignment.mp hg
  let a : c.domain := ⟨z, hz⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i hi _
    obtain ⟨i, rfl⟩ := mem_omega_iff_natSet.mp hi
    exact (evaluationSet_value_iff c (.var i) v a).trans (variable_clause_iff c v i a).symm
  · intro _
    exact (evaluationSet_value_iff c .zero v a).trans
      (by simp [TermTree.eval, Code.zeroElement, Subtype.ext_iff, a])
  · intro _
    exact (evaluationSet_value_iff c .one v a).trans
      (by simp [TermTree.eval, Code.oneElement, Subtype.ext_iff, a])
  · intro t s hts
    obtain ⟨p, q, rfl, rfl⟩ := add_mem_allTermCodes hts
    exact (evaluationSet_value_iff c (.add p q) v a).trans
      (binary_clause_iff c.valid.2.2.1 _ _ a (evaluationSet_value_iff c p v)
        (evaluationSet_value_iff c q v)).symm
  · intro t s hts
    obtain ⟨p, q, rfl, rfl⟩ := mul_mem_allTermCodes hts
    exact (evaluationSet_value_iff c (.mul p q) v a).trans
      (binary_clause_iff c.valid.2.2.2 _ _ a (evaluationSet_value_iff c p v)
        (evaluationSet_value_iff c q v)).symm

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem evaluationFormula_realize_iff (D z₀ z₁ plus times t n v z : ZFSet.{0}) :
    evaluationFormula.Realize default ![D, z₀, z₁, plus, times, t, n, v, z] ↔
      ∃ T E, Sem.recursion D z₀ z₁ plus times T E ∧ t ∈ T ∧ Sem.value E t n v z := by
  simp [evaluationFormula, evaluationF, recursionF, closedF, binaryClauseF, valueF, varT', zeroT, oneT,
    addT, mulT, assignmentF, appF, isFunF, andsF, allIn, exIn, allF, exF,
    andF, orF, impF, iffF, notF, memF, eqF, varT, pairT, omT, empT,
    BoundedFormula.Realize, BoundedFormula.realize_inf, BoundedFormula.realize_sup,
    BoundedFormula.realize_iff, Relations.boundedFormula₂, Relations.boundedFormula,
    Term.bdEqual, Term.realize, Sem.recursion, Sem.closed, Sem.binaryClause, Sem.value,
    Sem.var, Sem.zero, Sem.one, Sem.add, Sem.mul, TermTree.code, triple,
    Scotts.FOL.Satisfaction.Sem.assignment, realize_tagT, and_assoc, exists_and_left]

/-- The uniform first-order predicate computes the actual value of every
genuine arithmetic term tree, in the decoded arithmetic structure. -/
theorem evaluationFormula_tree_iff (c : Code.{0}) (t : TermTree) {n : ℕ}
    (v : Fin n → c.domain) (z : c.domain) :
    evaluationFormula.Realize default ![c.domain, c.zero, c.one, c.add, c.mul,
      t.code, natSet n, assignmentGraph fun i => (v i).val, z.val] ↔ z = t.eval c v := by
  rw [evaluationFormula_realize_iff]
  constructor
  · rintro ⟨T, E, h, ht, hv⟩
    exact (recursion_value_iff h t v ht z).mp hv
  · intro hz
    exact ⟨allTermCodes, evaluationSet c, evaluationSet_recursion c, code_mem_allTermCodes t,
      (evaluationSet_value_iff c t v z).mpr hz⟩

def Sem.constructorClosed (T : ZFSet.{0}) : Prop :=
  (∀ i ∈ ZFSet.omega, Sem.var i ∈ T) ∧ Sem.zero ∈ T ∧ Sem.one ∈ T ∧
  (∀ t ∈ T, ∀ s ∈ T, Sem.add t s ∈ T) ∧
  (∀ t ∈ T, ∀ s ∈ T, Sem.mul t s ∈ T)

theorem allTermCodes_constructorClosed : Sem.constructorClosed allTermCodes := by
  refine ⟨?_, code_mem_allTermCodes .zero, code_mem_allTermCodes .one, ?_, ?_⟩
  · intro i hi
    obtain ⟨i, rfl⟩ := mem_omega_iff_natSet.mp hi
    exact code_mem_allTermCodes (.var i)
  · intro t ht s hs
    obtain ⟨p, rfl⟩ := ZFSet.mem_range.mp ht
    obtain ⟨q, rfl⟩ := ZFSet.mem_range.mp hs
    exact code_mem_allTermCodes (.add p q)
  · intro t ht s hs
    obtain ⟨p, rfl⟩ := ZFSet.mem_range.mp ht
    obtain ⟨q, rfl⟩ := ZFSet.mem_range.mp hs
    exact code_mem_allTermCodes (.mul p q)

theorem code_mem_of_constructorClosed {T : ZFSet.{0}} (h : Sem.constructorClosed T)
    (t : TermTree) : t.code ∈ T := by
  induction t with
  | var i => exact h.1 (natSet i) (natSet_mem_omega i)
  | zero => exact h.2.1
  | one => exact h.2.2.1
  | add t s iht ihs => exact h.2.2.2.1 t.code iht s.code ihs
  | mul t s iht ihs => exact h.2.2.2.2 t.code iht s.code ihs

set_option maxRecDepth 100000 in
theorem constructorClosedFormula_realize_iff (T : ZFSet.{0}) :
    constructorClosedFormula.Realize default ![T] ↔ Sem.constructorClosed T := by
  simp [constructorClosedFormula, constructorClosedF, varT', zeroT, oneT, addT, mulT,
    andsF, allIn, allF, andF, impF, memF, varT, pairT, omT, empT,
    BoundedFormula.Realize, BoundedFormula.realize_inf, Relations.boundedFormula₂,
    Relations.boundedFormula, Sem.constructorClosed, Sem.var, Sem.zero,
    Sem.one, Sem.add, Sem.mul, TermTree.code, realize_tagT]

end Scotts.Arithmetic.TermEvaluation
end Mod_Scotts_Arithmetic_TermEvaluation

section Mod_Scotts_FOL_OrdinalDefinitionEquivalence
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Ambient ordinal definitions and the actual first-order OD predicate

Finite tree codes, natural indices, and finite assignment graphs are definable in pure membership.
Consequently a unique definition over a rank set with finite ordinal parameters gives an actual
ambient pure-membership definition, using the height as one additional ordinal parameter.
-/

open FirstOrder FirstOrder.Language

namespace Scotts.FOL.OrdinalDefinitionEquivalence

open Scotts.SetTheory Scotts.SetTheory.FormulaTrees Scotts.SetTheory.SatisfactionCodes
open PureDefinability Satisfaction RankLevels OrdinalDefinitions

/-- The object occupies `none`; the height is parameter `0`; the remaining parameters are
the formula's ordinal parameters. -/
def values (n : ℕ) (v : Option (Fin (n + 1)) → ZFSet.{0}) : Fin (n + 1) → ZFSet.{0} :=
  Fin.snoc (fun i => v (some i.succ)) (v none)

theorem values_definable (n : ℕ) :
    (∅ : Set ZFSet.{0}).DefinableMap membershipLanguage (values n) := by
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa [values] using membershipLanguage.definableFun_var (none : Option (Fin (n + 1)))
  · simpa [values] using membershipLanguage.definableFun_var (some j.succ)

theorem valuesGraph_definable (n : ℕ) :
    (∅ : Set ZFSet.{0}).DefinableFun membershipLanguage
      (fun v => assignmentGraph (values n v)) :=
  (assignmentGraph_definable (n + 1)).comp (values_definable n)

def localPredicate (φ : Tree) (n : ℕ) (v : Option (Fin (n + 1)) → ZFSet.{0}) : Prop :=
  ∃ A, rankLevelFormula.Realize default ![v (some 0), A] ∧ v none ∈ A ∧
    satisfactionFormula.Realize default ![A, φ.code, natSet (n + 1), assignmentGraph (values n v)]

/-- The fixed finite syntax is absorbed into the defining formula, so no nonordinal parameter
is needed for the syntax or for its assignment graph. -/
theorem localPredicate_definable (φ : Tree) (n : ℕ) : PureDefinable (localPredicate φ n) := by
  have hproj : (∅ : Set ZFSet.{0}).DefinableMap membershipLanguage
      (fun w : Option (Fin (n + 1)) ⊕ Unit → ZFSet.{0} => w ∘ Sum.inl) :=
    fun i => membershipLanguage.definableFun_var (Sum.inl i)
  have hgraph := (valuesGraph_definable n).comp hproj
  have hrankMap : (∅ : Set ZFSet.{0}).DefinableMap membershipLanguage
      (fun w : Option (Fin (n + 1)) ⊕ Unit → ZFSet.{0} =>
        ![w (Sum.inl (some 0)), w (Sum.inr ())]) := by
    intro i
    fin_cases i
    · exact membershipLanguage.definableFun_var (Sum.inl (some 0))
    · exact membershipLanguage.definableFun_var (Sum.inr ())
  have hrank := (boundedFormula_definable rankLevelFormula).preimage_map hrankMap
  have hsatMap : (∅ : Set ZFSet.{0}).DefinableMap membershipLanguage
      (fun w : Option (Fin (n + 1)) ⊕ Unit → ZFSet.{0} =>
        ![w (Sum.inr ()), φ.code, natSet (n + 1), assignmentGraph (values n (w ∘ Sum.inl))]) := by
    intro i
    fin_cases i
    · exact membershipLanguage.definableFun_var (Sum.inr ())
    · exact constant_treeCode_definable φ
    · exact constant_natSet_definable (n + 1)
    · exact hgraph
  have hsat := (boundedFormula_definable satisfactionFormula).preimage_map hsatMap
  exact PureDefinable.ex (PureDefinable.and hrank
    (PureDefinable.and (mem_definable (Sum.inl none) (Sum.inr ())) hsat))

noncomputable def environment (c : TreeDefinitionCode.{0}) (x : ZFSet.{0}) :
    Option (Fin (c.arity + 1)) → ZFSet.{0}
  | none => x
  | some i => (Fin.cons c.height.toZFSet (fun j => (c.parameters j).val.toZFSet) :
      Fin (c.arity + 1) → ZFSet.{0}) i

theorem environment_values (c : TreeDefinitionCode.{0}) (x : RankSegment c.height) :
    values c.arity (environment c x.val) = fun i => (c.assignment x i).val := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;>
    simp [values, environment, TreeDefinitionCode.assignment, TreeDefinitionCode.parameterValues]

theorem localPredicate_environment_iff (c : TreeDefinitionCode.{0}) (x : ZFSet.{0}) :
    localPredicate c.tree c.arity (environment c x) ↔
      ∃ hx : x ∈ ZFSet.vonNeumann c.height, c.Realizes ⟨x, hx⟩ := by
  constructor
  · rintro ⟨A, hA, hx, hsat⟩
    have hA' := (rankLevelFormula_defines_vonNeumann c.height A).mp hA
    subst A
    rw [environment_values c ⟨x, hx⟩] at hsat
    exact ⟨hx, (satisfactionFormula_tree_iff c.tree (c.assignment ⟨x, hx⟩)).mp hsat⟩
  · rintro ⟨hx, htrue⟩
    refine ⟨ZFSet.vonNeumann c.height,
      (rankLevelFormula_defines_vonNeumann _ _).mpr rfl, hx, ?_⟩
    rw [environment_values c ⟨x, hx⟩]
    exact (satisfactionFormula_tree_iff c.tree (c.assignment ⟨x, hx⟩)).mpr htrue

/-- The reverse direction uses actual pure-membership syntax, with the height and the original
ordinal parameters as its only parameters. -/
theorem treeCode_implies_externalOD {c : TreeDefinitionCode.{0}} {x : ZFSet.{0}}
    (hx : c.Defines x) : ExternallyOrdinalDefinable x := by
  obtain ⟨hxMem, hxReal, hxUnique⟩ := hx
  obtain ⟨ψ, hψ⟩ := Set.empty_definable_iff.mp (localPredicate_definable c.tree c.arity)
  let reindex : Option (Fin (c.arity + 1)) → Fin ((c.arity + 1) + 1) :=
    fun i => match i with | none => 0 | some j => j.succ
  let p : Fin (c.arity + 1) → Ordinal.{0} :=
    Fin.cons c.height (fun i => (c.parameters i).val)
  refine ⟨c.arity + 1, ψ.relabel reindex, p, ?_⟩
  intro y
  rw [Formula.realize_relabel]
  have henv : Fin.cons y (fun i => (p i).toZFSet) ∘ reindex = environment c y := by
    funext i
    cases i with
    | none => rfl
    | some j =>
      refine Fin.cases ?_ (fun k => ?_) j <;> simp [reindex, p, environment]
  rw [henv]
  have hsem := (Set.ext_iff.mp hψ (environment c y)).symm
  refine hsem.trans ((localPredicate_environment_iff c y).trans ?_)
  constructor
  · rintro ⟨hy, hr⟩
    exact hxUnique ⟨y, hy⟩ hr
  · rintro rfl
    exact ⟨hxMem, hxReal⟩

theorem reflectedCode_implies_externalOD {c : ReflectedDefinitionCode.{0}} {x : ZFSet.{0}}
    (hx : c.Defines x) : ExternallyOrdinalDefinable x :=
  treeCode_implies_externalOD ((c.toTree_defines x).mpr hx)

/-- Full external semantic identification with ambient ordinal definability, using proved
reflection in one direction and actual syntax/function elimination in the other. -/
theorem definitionFormula_iff_externalOD (x : ZFSet.{0}) :
    definitionFormula.Realize default ![x] ↔ ExternallyOrdinalDefinable x := by
  rw [definitionFormula_iff_reflectedCode]
  exact ⟨fun ⟨_, h⟩ => reflectedCode_implies_externalOD h,
    ExternallyOrdinalDefinable.has_reflectedCode⟩

/-- An actual parameter-free formula of pure membership defining ordinal definability. -/
noncomputable def ordinalDefinabilityFormula : membershipLanguage.Formula (Fin 1) :=
  pureFormula (Scotts.FOL.Composition.freeFormula definitionFormula)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Full semantic faithfulness of the pure-membership OD formula in standard `ZFSet`. -/
theorem ordinalDefinabilityFormula_realize (x : ZFSet.{0}) :
    ordinalDefinabilityFormula.Realize ![x] ↔ ExternallyOrdinalDefinable x :=
  (pureFormula_realize (Scotts.FOL.Composition.freeFormula definitionFormula) ![x]).trans
    ((Scotts.FOL.Composition.freeFormula_realize definitionFormula ![x]).trans
      (definitionFormula_iff_externalOD x))

end Scotts.FOL.OrdinalDefinitionEquivalence
end Mod_Scotts_FOL_OrdinalDefinitionEquivalence


