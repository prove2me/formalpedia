-- Prove2me | Definitions.hex_62.hex_ea.Def_definable_saturated_scotts_28
-- name    : definable_saturated_scotts_28
-- status  : Definition
-- author  : @kmehltretter82
-- created : 2026-11-30T04:07:13.092055+00:00
-- url     : https://prove2.me/theorems/62ea51bc-a455-58c0-8568-5661950b6998
-- title:
--   Definable saturated arithmetic: forcing and category library (part 28)
-- statement:
--   Part 28 of the Collapse-Cohen forcing, internal saturated ultrapower, and hereditary category-obstruction development proving the relative consistency of CH with a definable saturated arithmetic isomorphism type having no ordinal-definable copy.
--
--   Includes topologically ordered modules: Scotts.Cohen.CollapsedTemplateSelections, Scotts.Forcing.CollapseCountableOperations, Scotts.Forcing.BooleanArithmeticSemantics, Scotts.Forcing.BooleanArithmeticTermSoundness, Scotts.Forcing.BooleanSyntaxReindexing, Scotts.Forcing.ArithmeticFormulaCertificates, Scotts.Forcing.HereditaryAxioms, Scotts.Cohen.ProductGenericity, ... (13 modules).
--
--   **Formalization Note.** Ported under Apache-2.0 from Elliot Glazer's `definable-saturated` (commit `e683bba9e758323b43dd1d6206ed2f6fc9510f06`), reusing `Def_definable_saturated_arithmetic` and `Def_CH_Cohen_Library10`.
-- source:
--   https://github.com/elliotglazer/definable-saturated/tree/e683bba9e758323b43dd1d6206ed2f6fc9510f06/Scotts

import Definitions.hex_5a.hex_8d.Def_definable_saturated_arithmetic
import Definitions.hex_da.hex_77.Def_definable_saturated_erdos501
import Definitions.hex_ab.hex_7b.Def_definable_saturated_scotts_27
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Order.Group.End
import Mathlib.Data.Countable.Defs
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Order
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.PFun
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Countable
import Mathlib.Logic.Equiv.Set
import Mathlib.Logic.Small.Basic
import Mathlib.MeasureTheory.Measure.AEDisjoint
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.ModelTheory.Arithmetic.Presburger.Basic
import Mathlib.ModelTheory.Definability
import Mathlib.ModelTheory.ElementaryMaps
import Mathlib.ModelTheory.Encoding
import Mathlib.ModelTheory.Satisfiability
import Mathlib.ModelTheory.Semantics
import Mathlib.ModelTheory.Ultraproducts
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.FixedPoints
import Mathlib.Order.GaloisConnection.Basic
import Mathlib.Order.Hom.BoundedLattice
import Mathlib.Order.Hom.CompleteLattice
import Mathlib.Order.PFilter
import Mathlib.Order.WellFounded
import Mathlib.Order.WithBot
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
import Mathlib.SetTheory.ZFC.VonNeumann
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ring
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Topology.Constructions
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.LocallyClosed
import Mathlib.Topology.Sets.Opens

/-!
Ported from Elliot Glazer's Apache-2.0 formalization `definable-saturated`
(commit `e683bba9e758323b43dd1d6206ed2f6fc9510f06`) and `erdos501` / `Flypitch4`
(Jesse Han and Floris van Doorn, Lean 4 port by Ian Klatzco, Apache-2.0).
-/

section Mod_Scotts_Cohen_CollapsedTemplateSelections
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Catalogue-valued column selections of a relative generic matrix

A column label is an actual collapse name forced into the checked native
catalogue. Its equality values form a partition, over which the actual
relative column automorphisms are glued. Countable local decoding of these
labels proves genericity of the selected family. No global native selector
or identification of arbitrary internal sequences is used.
-/

open bSet collapse_algebra
open scoped Flypitch

namespace Scotts.Cohen.CollapsedTemplateSelections

open Scotts.Forcing ProductRelativeAutomorphisms CollapsedRequirementSchedule

universe v
variable {I C : Type} {R : Type v}

local instance collapseTopology :
    TopologicalSpace (CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals) :=
  Flypitch.collapseSpace CollapseCohen.GroundOmegaOne CollapseCohen.GroundReals

noncomputable abbrev RelativeGroup (I : Type) := fixer (CollapseCohen.collapseEmbedding I)

noncomputable def label (hC : Cardinal.mk C ≤ Cardinal.continuum)
    (x : bSet 𝔹_collapse.{0}) (c : C) : 𝔹_collapse.{0} :=
  x =ᴮ check (code hC c)

theorem labels_disjoint (hC : Cardinal.mk C ≤ Cardinal.continuum)
    (x : bSet 𝔹_collapse.{0}) :
    Pairwise (fun c d : C => Disjoint (label hC x c) (label hC x d)) := by
  intro c d hcd
  apply disjoint_iff.mpr
  apply bot_unique
  have he : label hC x c ⊓ label hC x d ≤
      check (code hC c) =ᴮ check (code hC d) :=
    bv_trans (bv_symm inf_le_left) inf_le_right
  exact he.trans_eq (check_code_distinct hC hcd)

theorem labels_cover (hC : Cardinal.mk C ≤ Cardinal.continuum)
    (x : bSet 𝔹_collapse.{0})
    (hx : (⊤ : 𝔹_collapse.{0}) ≤ x ∈ᴮ check (catalogue hC)) :
    (⨆ c, label hC x c) = ⊤ := by
  apply top_unique
  simpa only [label, catalogue, mem_unfold, check, bSet.bval, bSet.func,
    bSet.type, top_inf_eq] using hx

/-- Choose a relative automorphism by an actual collapse catalogue label. -/
noncomputable def select (hC : Cardinal.mk C ≤ Cardinal.continuum)
    (Q : C → RelativeGroup I) (x : bSet 𝔹_collapse.{0})
    (hx : (⊤ : 𝔹_collapse.{0}) ≤ x ∈ᴮ check (catalogue hC)) : RelativeGroup I :=
  glue (CollapseCohen.collapseEmbedding I) (label hC x)
    (labels_disjoint hC x) (labels_cover hC x hx) Q

/-- On a decoded branch, the selected map agrees on the entire product
algebra with the corresponding native-indexed relative map. -/
theorem select_cut (hC : Cardinal.mk C ≤ Cardinal.continuum)
    (Q : C → RelativeGroup I) (x : bSet 𝔹_collapse.{0})
    (hx : (⊤ : 𝔹_collapse.{0}) ≤ x ∈ᴮ check (catalogue hC))
    (c : C) {a : 𝔹_collapse.{0}} (ha : a ≤ x =ᴮ check (code hC c))
    (b : CollapseCohen.Algebra I) :
    CollapseCohen.collapseEmbedding I a ⊓ (select hC Q x hx).val b =
      CollapseCohen.collapseEmbedding I a ⊓ (Q c).val b := by
  have he := glue_cut (CollapseCohen.collapseEmbedding I) (label hC x)
    (labels_disjoint hC x) (labels_cover hC x hx) Q c b
  exact GenericRequirement.restrict_relative_cut ha he

/-- Catalogue-valued columns may vary arbitrarily with the collapse generic.
Their selected family is locally generic because each requirement mentions
only countably many rows, whose labels can be decoded together locally. -/
theorem generic_selection (hC : Cardinal.mk C ≤ Cardinal.continuum)
    (Q : R → C → RelativeGroup I) (g : R → RelativeGroup I)
    (h : LocallySatisfiesMatrix Q g)
    (e : R → bSet 𝔹_collapse.{0})
    (he : ∀ r, (⊤ : 𝔹_collapse.{0}) ≤ e r ∈ᴮ check (catalogue hC)) :
    IsLocallyGenericFamily (fun r => g r * select hC (Q r) (e r) (he r)) := by
  apply h.generic_local_selection
  intro s hs a ha
  let : Countable s := hs.to_subtype
  obtain ⟨f, δ, hδ, hδa, hf⟩ :=
    CollapsedRequirementPrefixes.exists_local_decode_countable hC
      (fun k : s => e k.val) ha (fun k => le_top.trans (he k.val))
  refine ⟨δ, hδ, hδa, f, ?_⟩
  intro k b
  exact GenericRequirement.apply_relative_cut (g k.val) δ
    (select_cut hC (Q k.val) (e k.val) (he k.val) (f k) (hf k)
      (CollapseCohen.cohenEmbedding I b))

end Scotts.Cohen.CollapsedTemplateSelections
end Mod_Scotts_Cohen_CollapsedTemplateSelections

section Mod_Scotts_Forcing_CollapseCountableOperations
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Evaluating native countable operations in the collapse Boolean universe

The input names need only take values in a checked ground catalogue. Their
simultaneous grounding branches cover the Boolean universe and different native
inputs have disjoint branches. The proved maximum principle therefore supplies
one actual output name for any native operation. Every local computation agrees
with the native operation, and this property determines the output up to top
Boolean equality. There is no globally chosen ground input.
-/

open bSet Lattice collapse_algebra
open scoped Flypitch

namespace Scotts.Forcing.CollapseCountableOperations

open Scotts.Cohen.CollapsedRequirementSchedule
open Scotts.Cohen.CollapsedRequirementPrefixes

universe v
variable {J : Type v} {α δ : Type}

/-- The exact condition on which all inputs agree with one native family. -/
noncomputable def branch (hα : Cardinal.mk α ≤ Cardinal.continuum)
    (e : J → bSet 𝔹_collapse.{0}) (a : J → α) : 𝔹_collapse.{0} :=
  ⨅ j, e j =ᴮ check (code hα (a j))

theorem le_branch_iff (hα : Cardinal.mk α ≤ Cardinal.continuum)
    (e : J → bSet 𝔹_collapse.{0}) (a : J → α) (Γ : 𝔹_collapse.{0}) :
    Γ ≤ branch hα e a ↔ ∀ j, Γ ≤ e j =ᴮ check (code hα (a j)) :=
  le_iInf_iff

theorem branch_disjoint (hα : Cardinal.mk α ≤ Cardinal.continuum)
    (e : J → bSet 𝔹_collapse.{0}) {a b : J → α} (hab : a ≠ b) :
    branch hα e a ⊓ branch hα e b ≤ ⊥ := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hab
  have he := bv_trans
    (bv_symm (inf_le_left.trans (iInf_le (fun j => e j =ᴮ check (code hα (a j))) j)))
    (inf_le_right.trans (iInf_le (fun j => e j =ᴮ check (code hα (b j))) j))
  exact he.trans_eq (check_code_distinct hα hj)

/-- Countable simultaneous grounding gives full coverage, including an empty
input family. No inhabitedness premise on either catalogue is introduced. -/
theorem branches_cover [Countable J] (hα : Cardinal.mk α ≤ Cardinal.continuum)
    (e : J → bSet 𝔹_collapse.{0})
    (he : ∀ j, (⊤ : 𝔹_collapse.{0}) ≤ e j ∈ᴮ check (catalogue hα)) :
    (⊤ : 𝔹_collapse.{0}) ≤ ⨆ a : J → α, branch hα e a := by
  apply FiniteCheck.le_of_locally_le
  intro Γ hΓ _
  obtain ⟨a, Δ, hΔ, hΔΓ, ha⟩ := exists_local_decode_countable hα e hΓ
    (fun j => le_top.trans (he j))
  exact ⟨Δ, hΔ, hΔΓ, le_iSup_of_le a (le_iInf ha)⟩

/-- A concrete Boolean relation specifying the operation's output. -/
noncomputable def outputValue
    (hα : Cardinal.mk α ≤ Cardinal.continuum) (hδ : Cardinal.mk δ ≤ Cardinal.continuum)
    (F : (J → α) → δ) (e : J → bSet 𝔹_collapse.{0}) (y : bSet 𝔹_collapse.{0}) :
    𝔹_collapse.{0} :=
  ⨆ a : J → α, branch hα e a ⊓ (y =ᴮ check (code hδ (F a)))

theorem outputValue_ext
    (hα : Cardinal.mk α ≤ Cardinal.continuum) (hδ : Cardinal.mk δ ≤ Cardinal.continuum)
    (F : (J → α) → δ) (e : J → bSet 𝔹_collapse.{0}) : B_ext (outputValue hα hδ F e) :=
  B_ext_iSup (h := fun _ => B_ext_inf B_ext_const B_ext_bv_eq_left)

theorem outputValue_member
    (hα : Cardinal.mk α ≤ Cardinal.continuum) (hδ : Cardinal.mk δ ≤ Cardinal.continuum)
    (F : (J → α) → δ) (e : J → bSet 𝔹_collapse.{0}) (y : bSet 𝔹_collapse.{0}) :
    outputValue hα hδ F e y ≤ y ∈ᴮ check (catalogue hδ) := by
  apply iSup_le
  intro a
  exact subst_congr_mem_left' (bv_symm inf_le_right) (le_top.trans (check_code_mem hδ (F a)))

theorem outputValue_on_branch
    (hα : Cardinal.mk α ≤ Cardinal.continuum) (hδ : Cardinal.mk δ ≤ Cardinal.continuum)
    (F : (J → α) → δ) (e : J → bSet 𝔹_collapse.{0}) (y : bSet 𝔹_collapse.{0})
    (a : J → α) :
    branch hα e a ⊓ outputValue hα hδ F e y ≤ y =ᴮ check (code hδ (F a)) := by
  unfold outputValue
  rw [inf_iSup_eq]
  apply iSup_le
  intro b
  by_cases hab : a = b
  · subst b
    exact inf_le_right.trans inf_le_right
  · exact ((le_inf inf_le_left (inf_le_right.trans inf_le_left)).trans
      (branch_disjoint hα e hab)).trans bot_le

/-- The existential witness is obtained from the proved maximum principle for
the explicit extensional relation above. -/
theorem exists_output [Countable J]
    (hα : Cardinal.mk α ≤ Cardinal.continuum) (hδ : Cardinal.mk δ ≤ Cardinal.continuum)
    (F : (J → α) → δ) (e : J → bSet 𝔹_collapse.{0})
    (he : ∀ j, (⊤ : 𝔹_collapse.{0}) ≤ e j ∈ᴮ check (catalogue hα)) :
    ∃ y : bSet 𝔹_collapse.{0}, (⊤ : 𝔹_collapse.{0}) ≤ outputValue hα hδ F e y := by
  apply exists_convert ?_ (outputValue_ext hα hδ F e)
  apply (branches_cover hα e he).trans
  apply iSup_le
  intro a
  exact le_iSup_of_le (check (code hδ (F a)))
    (le_iSup_of_le a (le_inf le_rfl bv_refl))

/-- The actual output name. It may be a nontrivial Boolean mixture. -/
noncomputable def resultName [Countable J]
    (hα : Cardinal.mk α ≤ Cardinal.continuum) (hδ : Cardinal.mk δ ≤ Cardinal.continuum)
    (F : (J → α) → δ) (e : J → bSet 𝔹_collapse.{0})
    (he : ∀ j, (⊤ : 𝔹_collapse.{0}) ≤ e j ∈ᴮ check (catalogue hα)) : bSet 𝔹_collapse.{0} :=
  (exists_output hα hδ F e he).choose

theorem resultName_value [Countable J]
    (hα : Cardinal.mk α ≤ Cardinal.continuum) (hδ : Cardinal.mk δ ≤ Cardinal.continuum)
    (F : (J → α) → δ) (e : J → bSet 𝔹_collapse.{0})
    (he : ∀ j, (⊤ : 𝔹_collapse.{0}) ≤ e j ∈ᴮ check (catalogue hα)) :
    (⊤ : 𝔹_collapse.{0}) ≤ outputValue hα hδ F e (resultName hα hδ F e he) :=
  (exists_output hα hδ F e he).choose_spec

theorem resultName_mem [Countable J]
    (hα : Cardinal.mk α ≤ Cardinal.continuum) (hδ : Cardinal.mk δ ≤ Cardinal.continuum)
    (F : (J → α) → δ) (e : J → bSet 𝔹_collapse.{0})
    (he : ∀ j, (⊤ : 𝔹_collapse.{0}) ≤ e j ∈ᴮ check (catalogue hα)) :
    (⊤ : 𝔹_collapse.{0}) ≤ resultName hα hδ F e he ∈ᴮ check (catalogue hδ) :=
  (resultName_value hα hδ F e he).trans (outputValue_member hα hδ F e _)

/-- Exact native computation on every grounding condition, with no positivity
or maximality requirement on that condition. -/
theorem resultName_computes [Countable J]
    (hα : Cardinal.mk α ≤ Cardinal.continuum) (hδ : Cardinal.mk δ ≤ Cardinal.continuum)
    (F : (J → α) → δ) (e : J → bSet 𝔹_collapse.{0})
    (he : ∀ j, (⊤ : 𝔹_collapse.{0}) ≤ e j ∈ᴮ check (catalogue hα))
    (a : J → α) {Γ : 𝔹_collapse.{0}}
    (ha : ∀ j, Γ ≤ e j =ᴮ check (code hα (a j))) :
    Γ ≤ resultName hα hδ F e he =ᴮ check (code hδ (F a)) :=
  (le_inf (le_iInf ha) (le_top.trans (resultName_value hα hδ F e he))).trans
    (outputValue_on_branch hα hδ F e _ a)

theorem output_unique [Countable J]
    (hα : Cardinal.mk α ≤ Cardinal.continuum) (hδ : Cardinal.mk δ ≤ Cardinal.continuum)
    (F : (J → α) → δ) (e : J → bSet 𝔹_collapse.{0})
    (he : ∀ j, (⊤ : 𝔹_collapse.{0}) ≤ e j ∈ᴮ check (catalogue hα))
    (y z : bSet 𝔹_collapse.{0})
    (hy : ∀ a, branch hα e a ≤ y =ᴮ check (code hδ (F a)))
    (hz : ∀ a, branch hα e a ≤ z =ᴮ check (code hδ (F a))) :
    (⊤ : 𝔹_collapse.{0}) ≤ y =ᴮ z := by
  apply (branches_cover hα e he).trans
  apply iSup_le
  intro a
  exact bv_trans (hy a) (bv_symm (hz a))

/-- Any other name with the same computation rule is the constructed output
at top Boolean equality. -/
theorem resultName_unique [Countable J]
    (hα : Cardinal.mk α ≤ Cardinal.continuum) (hδ : Cardinal.mk δ ≤ Cardinal.continuum)
    (F : (J → α) → δ) (e : J → bSet 𝔹_collapse.{0})
    (he : ∀ j, (⊤ : 𝔹_collapse.{0}) ≤ e j ∈ᴮ check (catalogue hα))
    (z : bSet 𝔹_collapse.{0})
    (hz : ∀ (a : J → α) (Γ : 𝔹_collapse.{0}),
      (∀ j, Γ ≤ e j =ᴮ check (code hα (a j))) → Γ ≤ z =ᴮ check (code hδ (F a))) :
    (⊤ : 𝔹_collapse.{0}) ≤ z =ᴮ resultName hα hδ F e he := by
  apply output_unique hα hδ F e he z (resultName hα hδ F e he)
  · intro a
    exact hz a _ (fun j => iInf_le _ j)
  · intro a
    exact resultName_computes hα hδ F e he a (fun j => iInf_le _ j)

end Scotts.Forcing.CollapseCountableOperations
end Mod_Scotts_Forcing_CollapseCountableOperations

section Mod_Scotts_Forcing_BooleanArithmeticSemantics
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Terms in an actual Boolean arithmetic structure are total and single-valued.
The value theorem quantifies over all names, including outputs outside the domain. -/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.BooleanArithmeticSemantics

open BooleanArithmeticTruth ArithmeticOperations NaturalArithmeticUniqueness
open Scotts.Arithmetic.SyntaxTrees
variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

private theorem local_iSup {ι : Type*} (f : ι → β) {Γ : β} (hΓ : ⊥ < Γ)
    (h : Γ ≤ ⨆ i, f i) : ∃ i Δ, ⊥ < Δ ∧ Δ ≤ Γ ∧ Δ ≤ f i := by
  obtain ⟨i, hi⟩ := nonzero_inf_of_nonzero_le_supr hΓ h
  exact ⟨i, Γ ⊓ f i, hi, inf_le_left, inf_le_right⟩

theorem binary_witness {D op i j : bSet β} {Γ : β} (hop : Γ ≤ binaryValue D op)
    (hi : Γ ≤ i ∈ᴮ D) (hj : Γ ≤ j ∈ᴮ D) :
    ∃ k : bSet β, Γ ≤ k ∈ᴮ D ∧ Γ ≤ triple i j k ∈ᴮ op := by
  have ht := hop.trans (inf_le_left.trans (iInf_le _ i))
  have ht' := (le_inf ht hi).trans bv_imp_elim
  have ht'' := (le_inf (ht'.trans (iInf_le _ j)) hj).trans bv_imp_elim
  have hex : Γ ≤ ⨆ k : bSet β, (k ∈ᴮ D) ⊓ (triple i j k ∈ᴮ op) := by
    apply ht''.trans
    apply iSup_le; intro k
    exact le_iSup_of_le k (le_inf inf_le_left (inf_le_right.trans inf_le_left))
  obtain ⟨k, hk⟩ := exists_convert hex (B_ext_inf B_ext_mem_left B_ext_pair_mem_right)
  exact ⟨k, hk.trans inf_le_left, hk.trans inf_le_right⟩

theorem binary_composition {D op i j k : bSet β} {Γ : β}
    (hop : Γ ≤ binaryValue D op) (hi : Γ ≤ i ∈ᴮ D) (hj : Γ ≤ j ∈ᴮ D)
    (hk : Γ ≤ triple i j k ∈ᴮ op) (P Q : bSet β → β)
    (hP : ∀ a, Γ ⊓ P a = Γ ⊓ (a =ᴮ i)) (hQ : ∀ b, Γ ⊓ Q b = Γ ⊓ (b =ᴮ j)) (z : bSet β) :
    Γ ⊓ (⨆ a : bSet β, (a ∈ᴮ D) ⊓ ⨆ b : bSet β, (b ∈ᴮ D) ⊓
      (P a ⊓ (Q b ⊓ (triple a b z ∈ᴮ op)))) = Γ ⊓ (z =ᴮ k) := by
  apply le_antisymm
  · apply le_inf inf_le_left
    apply FiniteCheck.le_of_locally_le; intro Δ hΔ hle
    obtain ⟨a, Θ, hΘ, hΘΔ, ha⟩ := local_iSup _ hΔ (hle.trans inf_le_right)
    obtain ⟨b, Λ, hΛ, hΛΘ, hb⟩ := local_iSup _ hΘ (ha.trans inf_le_right)
    have hΛΓ := hΛΘ.trans (hΘΔ.trans (hle.trans inf_le_left))
    have hai : Λ ≤ a =ᴮ i :=
      ((le_inf hΛΓ (hb.trans (inf_le_right.trans inf_le_left))).trans_eq (hP a)).trans inf_le_right
    have hbj : Λ ≤ b =ᴮ j :=
      ((le_inf hΛΓ (hb.trans (inf_le_right.trans (inf_le_right.trans inf_le_left)))).trans_eq (hQ b)).trans inf_le_right
    have hentry := subst_congr_mem_left' (pair_congr (pair_congr hai hbj) bv_refl)
      (hb.trans (inf_le_right.trans (inf_le_right.trans inf_le_right)))
    exact ⟨Λ, hΛ, hΛΘ.trans hΘΔ, binary_unique (hΛΓ.trans hop) (hΛΓ.trans hi) (hΛΓ.trans hj)
      hentry (hΛΓ.trans hk)⟩
  · apply le_inf inf_le_left
    have hPi : Γ ≤ P i := ((le_inf le_rfl bv_refl).trans_eq (hP i).symm).trans inf_le_right
    have hQj : Γ ≤ Q j := ((le_inf le_rfl bv_refl).trans_eq (hQ j).symm).trans inf_le_right
    apply le_iSup_of_le i; apply le_inf (inf_le_left.trans hi)
    apply le_iSup_of_le j; apply le_inf (inf_le_left.trans hj)
    exact le_inf (inf_le_left.trans hPi) (le_inf (inf_le_left.trans hQj)
      (subst_congr_mem_left' (pair_congr bv_refl (bv_symm inf_le_right)) (inf_le_left.trans hk)))

/-- Actual semantic term evaluation has a named output in the domain and is
equal, under the current condition, to equality with that output. -/
theorem term_witness (C : Code β) (t : TermTree) {n : ℕ} (v : Fin n → bSet β) {Γ : β}
    (hC : Γ ≤ valid C) (hv : ∀ i, Γ ≤ v i ∈ᴮ C.domain) :
    ∃ r : bSet β, Γ ≤ r ∈ᴮ C.domain ∧ ∀ z : bSet β, Γ ⊓ termValue C t v z = Γ ⊓ (z =ᴮ r) := by
  induction t with
  | var i =>
    by_cases hi : i < n
    · exact ⟨v ⟨i, hi⟩, hv _, fun z => by simp only [termValue, dif_pos hi]⟩
    · exact ⟨C.zero, hC.trans inf_le_left, fun z => by simp only [termValue, dif_neg hi]⟩
  | zero => exact ⟨C.zero, hC.trans inf_le_left, fun _ => rfl⟩
  | one => exact ⟨C.one, hC.trans (inf_le_right.trans inf_le_left), fun _ => rfl⟩
  | add t s iht ihs =>
    obtain ⟨i, hi, hti⟩ := iht
    obtain ⟨j, hj, hsj⟩ := ihs
    have hop := hC.trans (inf_le_right.trans (inf_le_right.trans inf_le_left))
    obtain ⟨k, hk, hijk⟩ := binary_witness hop hi hj
    exact ⟨k, hk, fun z => binary_composition hop hi hj hijk (termValue C t v) (termValue C s v) hti hsj z⟩
  | mul t s iht ihs =>
    obtain ⟨i, hi, hti⟩ := iht
    obtain ⟨j, hj, hsj⟩ := ihs
    have hop := hC.trans (inf_le_right.trans (inf_le_right.trans inf_le_right))
    obtain ⟨k, hk, hijk⟩ := binary_witness hop hi hj
    exact ⟨k, hk, fun z => binary_composition hop hi hj hijk (termValue C t v) (termValue C s v) hti hsj z⟩

theorem term_total (C : Code β) (t : TermTree) {n : ℕ} (v : Fin n → bSet β) {Γ : β}
    (hC : Γ ≤ valid C) (hv : ∀ i, Γ ≤ v i ∈ᴮ C.domain) :
    Γ ≤ ⨆ z : bSet β, (z ∈ᴮ C.domain) ⊓ termValue C t v z := by
  obtain ⟨r, hr, he⟩ := term_witness C t v hC hv
  exact le_iSup_of_le r (le_inf hr (((le_inf le_rfl bv_refl).trans_eq (he r).symm).trans inf_le_right))

theorem term_unique (C : Code β) (t : TermTree) {n : ℕ} (v : Fin n → bSet β) {Γ : β}
    (hC : Γ ≤ valid C) (hv : ∀ i, Γ ≤ v i ∈ᴮ C.domain) {a b : bSet β}
    (ha : Γ ≤ termValue C t v a) (hb : Γ ≤ termValue C t v b) : Γ ≤ a =ᴮ b := by
  obtain ⟨r, _, he⟩ := term_witness C t v hC hv
  exact bv_trans (((le_inf le_rfl ha).trans_eq (he a)).trans inf_le_right)
    (bv_symm (((le_inf le_rfl hb).trans_eq (he b)).trans inf_le_right))

end Scotts.Forcing.BooleanArithmeticSemantics
end Mod_Scotts_Forcing_BooleanArithmeticSemantics

section Mod_Scotts_Forcing_BooleanArithmeticTermSoundness
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Structural soundness of term certificates for arbitrary Boolean arithmetic
codes. No checked-domain hypothesis and no semantic transfer is used. -/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.BooleanArithmeticTermSoundness

open ArithmeticCheckSets ArithmeticCertificateValues ArithmeticTermCertificates ArithmeticTermSoundness
open AssignmentLocalization SyntaxGrounding TupleAssignments FiniteCheck TreeCertificateTruth
open Scotts.Arithmetic.SyntaxTrees

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]
theorem variable_clause {n : ℕ} (C : BooleanArithmeticTruth.Code β)
    (v : Fin n → bSet β) (i : ℕ) (z : bSet β) :
    ((pair (check (PSet.ofNat i)) z ∈ᴮ tupleGraph v) ⊔
      (((check (PSet.ofNat i) : bSet β) ∈ᴮ check (domainP n))ᶜ ⊓ (z =ᴮ C.zero))) =
      BooleanArithmeticTruth.termValue C (.var i) v z := by
  classical
  rw [numeral_mem_domain]
  by_cases hi : i < n
  · rw [show pair (check (PSet.ofNat i)) z ∈ᴮ tupleGraph v = z =ᴮ v ⟨i, hi⟩ from
        tupleGraph_pair_value v ⟨i, hi⟩ z]
    simp [BooleanArithmeticTruth.termValue, truth, hi]
  · rw [tupleGraph_pair_outside v (Nat.le_of_not_gt hi) z]
    simp [BooleanArithmeticTruth.termValue, truth, hi]

/-- Any certificate satisfying the actual recursion clauses computes genuine term values.
The certificate and its term-domain names are arbitrary. -/
theorem recursion_termValue (C : BooleanArithmeticTruth.Code β) (t : TermTree) :
    ∀ {n : ℕ} (v : Fin n → bSet β) (T E : bSet β) (Γ : β),
      Γ ≤ termRecursion C.domain C.zero C.one C.add C.mul T E →
      (∀ i, Γ ≤ v i ∈ᴮ C.domain) → Γ ≤ termName t ∈ᴮ T →
      ∀ z, Γ ≤ z ∈ᴮ C.domain →
        Γ ⊓ value E (termName t) (check (domainP n)) (tupleGraph v) z = Γ ⊓ BooleanArithmeticTruth.termValue C t v z := by
  induction t with
  | var i =>
    intro n v T E Γ hr hv ht z hz
    have hc := clauses_of_recursion hr (le_top.trans (domainP_mem_omega n)) (tupleGraph_assignment _ v hv) hz
    have hi : Γ ≤ check (PSet.ofNat i) ∈ᴮ omega := le_top.trans (ArithmeticOperations.numeral_mem_omega i)
    have hvv := (le_inf (hc.trans (inf_le_left.trans (iInf_le _ (check (PSet.ofNat i))))) hi).trans bv_imp_elim
    exact (restricted_of_biimp ((le_inf hvv ht).trans bv_imp_elim)).trans
      (congrArg (fun b => Γ ⊓ b) (variable_clause C v i z))
  | zero =>
    intro n v T E Γ hr hv ht z hz
    have hc := clauses_of_recursion hr (le_top.trans (domainP_mem_omega n)) (tupleGraph_assignment _ v hv) hz
    exact restricted_of_biimp ((le_inf (hc.trans (inf_le_right.trans inf_le_left)) ht).trans bv_imp_elim)
  | one =>
    intro n v T E Γ hr hv ht z hz
    have hc := clauses_of_recursion hr (le_top.trans (domainP_mem_omega n)) (tupleGraph_assignment _ v hv) hz
    exact restricted_of_biimp ((le_inf (hc.trans (inf_le_right.trans (inf_le_right.trans inf_le_left))) ht).trans bv_imp_elim)
  | add t s iht ihs =>
    intro n v T E Γ hr hv ht z hz
    have hs := (le_inf (hr.trans (inf_le_left.trans (inf_le_left.trans
      ((iInf_le _ (termName t)).trans (iInf_le _ (termName s)))))) ht).trans bv_imp_elim
    have hc := clauses_of_recursion hr (le_top.trans (domainP_mem_omega n)) (tupleGraph_assignment _ v hv) hz
    have he := restricted_of_biimp ((le_inf (hc.trans (inf_le_right.trans (inf_le_right.trans
      (inf_le_right.trans (inf_le_left.trans ((iInf_le _ (termName t)).trans (iInf_le _ (termName s)))))))) ht).trans bv_imp_elim)
    apply he.trans
    apply bounded_exists_restricted; intro x
    apply bounded_exists_restricted; intro y
    apply restricted_and
    · exact iht v T E _ (inf_le_left.trans (inf_le_left.trans hr))
        (fun i => inf_le_left.trans (inf_le_left.trans (hv i)))
        (inf_le_left.trans (inf_le_left.trans (hs.trans inf_le_left)))
        x (inf_le_left.trans inf_le_right)
    · apply restricted_and
      · exact ihs v T E _ (inf_le_left.trans (inf_le_left.trans hr))
          (fun i => inf_le_left.trans (inf_le_left.trans (hv i)))
          (inf_le_left.trans (inf_le_left.trans (hs.trans inf_le_right))) y inf_le_right
      · rfl
  | mul t s iht ihs =>
    intro n v T E Γ hr hv ht z hz
    have hs := (le_inf (hr.trans (inf_le_left.trans (inf_le_right.trans
      ((iInf_le _ (termName t)).trans (iInf_le _ (termName s)))))) ht).trans bv_imp_elim
    have hc := clauses_of_recursion hr (le_top.trans (domainP_mem_omega n)) (tupleGraph_assignment _ v hv) hz
    have he := restricted_of_biimp ((le_inf (hc.trans (inf_le_right.trans (inf_le_right.trans
      (inf_le_right.trans (inf_le_right.trans ((iInf_le _ (termName t)).trans (iInf_le _ (termName s)))))))) ht).trans bv_imp_elim)
    apply he.trans
    apply bounded_exists_restricted; intro x
    apply bounded_exists_restricted; intro y
    apply restricted_and
    · exact iht v T E _ (inf_le_left.trans (inf_le_left.trans hr))
        (fun i => inf_le_left.trans (inf_le_left.trans (hv i)))
        (inf_le_left.trans (inf_le_left.trans (hs.trans inf_le_left)))
        x (inf_le_left.trans inf_le_right)
    · apply restricted_and
      · exact ihs v T E _ (inf_le_left.trans (inf_le_left.trans hr))
          (fun i => inf_le_left.trans (inf_le_left.trans (hv i)))
          (inf_le_left.trans (inf_le_left.trans (hs.trans inf_le_right))) y inf_le_right
      · rfl

end Scotts.Forcing.BooleanArithmeticTermSoundness
end Mod_Scotts_Forcing_BooleanArithmeticTermSoundness

section Mod_Scotts_Forcing_BooleanSyntaxReindexing
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Capture-free reindexing of finite arithmetic contexts, with exact Boolean
semantics. Out-of-context variables retain the syntax library's zero value. -/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.BooleanSyntaxReindexing

set_option backward.isDefEq.respectTransparency false

open Scotts.Arithmetic.SyntaxTrees BooleanArithmeticTruth

def lift {n m : ℕ} (ρ : Fin n → Fin m) : Fin (n + 1) → Fin (m + 1) :=
  Fin.snoc (fun i => (ρ i).castSucc) (Fin.last m)

def term {n m : ℕ} (ρ : Fin n → Fin m) : TermTree → TermTree
  | .var k => if h : k < n then .var (ρ ⟨k, h⟩).val else .zero
  | .zero => .zero
  | .one => .one
  | .add t s => .add (term ρ t) (term ρ s)
  | .mul t s => .mul (term ρ t) (term ρ s)

def formula {n m : ℕ} (ρ : Fin n → Fin m) : FormulaTree → FormulaTree
  | .falsum => .falsum
  | .equal t s => .equal (term ρ t) (term ρ s)
  | .imp p q => .imp (formula ρ p) (formula ρ q)
  | .all p => .all (formula (lift ρ) p)

theorem snoc_comp_lift {α : Type*} {n m : ℕ} (ρ : Fin n → Fin m)
    (v : Fin m → α) (x : α) :
    Fin.snoc v x ∘ lift ρ = Fin.snoc (v ∘ ρ) x := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [lift]
  · simp [lift]

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

theorem term_truth (C : Code β) (t : TermTree) {n m : ℕ}
    (ρ : Fin n → Fin m) (v : Fin m → bSet β) (z : bSet β) :
    termValue C (term ρ t) v z = termValue C t (v ∘ ρ) z := by
  induction t generalizing z with
  | var k =>
    by_cases h : k < n
    · simp only [term, h, dite_true, termValue, (ρ ⟨k, h⟩).isLt, Function.comp_apply]
    · simp only [term, h, dite_false, termValue]
  | zero => rfl
  | one => rfl
  | add t s iht ihs => simp only [term, termValue, iht, ihs]
  | mul t s iht ihs => simp only [term, termValue, iht, ihs]

theorem formula_truth (C : Code β) (p : FormulaTree) {n m : ℕ}
    (ρ : Fin n → Fin m) (v : Fin m → bSet β) :
    formulaTruth C (formula ρ p) v = formulaTruth C p (v ∘ ρ) := by
  induction p generalizing n m with
  | falsum => rfl
  | equal t s => simp only [formula, formulaTruth, term_truth]
  | imp p q ihp ihq => simp only [formula, formulaTruth, ihp, ihq]
  | all p ih => simp only [formula, formulaTruth, ih, snoc_comp_lift]

theorem term_eval (c : Scotts.Arithmetic.SetCodes.Code.{0}) (t : TermTree) {n m : ℕ}
    (ρ : Fin n → Fin m) (v : Fin m → c.domain) :
    (term ρ t).eval c v = t.eval c (v ∘ ρ) := by
  induction t with
  | var k =>
    by_cases h : k < n
    · simp only [term, h, dite_true, TermTree.eval, (ρ ⟨k, h⟩).isLt, Function.comp_apply]
    · simp only [term, h, dite_false, TermTree.eval]
  | zero => rfl
  | one => rfl
  | add t s iht ihs => simp only [term, TermTree.eval, iht, ihs]
  | mul t s iht ihs => simp only [term, TermTree.eval, iht, ihs]

theorem formula_realize (c : Scotts.Arithmetic.SetCodes.Code.{0}) (p : FormulaTree) {n m : ℕ}
    (ρ : Fin n → Fin m) (v : Fin m → c.domain) :
    (formula ρ p).Realize c v ↔ p.Realize c (v ∘ ρ) := by
  induction p generalizing n m with
  | falsum => rfl
  | equal t s => simp only [formula, FormulaTree.Realize, term_eval]
  | imp p q ihp ihq => simp only [formula, FormulaTree.Realize, ihp, ihq]
  | all p ih => simp only [formula, FormulaTree.Realize, ih, snoc_comp_lift]

end Scotts.Forcing.BooleanSyntaxReindexing
end Mod_Scotts_Forcing_BooleanSyntaxReindexing

section Mod_Scotts_Forcing_ArithmeticFormulaCertificates
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Concrete checked truth certificates and genuine arithmetic formula-code grounding. -/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.ArithmeticFormulaCertificates

open ArithmeticCheckSets ArithmeticCertificateValues ArithmeticTermCertificates ArithmeticTermSoundness
open ArithmeticTermConstruction ArithmeticSatisfaction ArithmeticFormulaValues
open AssignmentLocalization SyntaxGrounding TupleAssignments FiniteCheck SatisfactionClauses
open TreeCertificateTruth FullTreeCertificateTruth Scotts.Arithmetic.SyntaxTrees

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

noncomputable def formulaName : FormulaTree → bSet β
  | .falsum => botCode
  | .equal t s => binaryB 6 (termName t) (termName s)
  | .imp p q => binaryB 7 (formulaName p) (formulaName q)
  | .all p => allCode (formulaName p)

theorem formulaName_code (p : FormulaTree) : (⊤ : β) ≤ formulaName p =ᴮ name p.code := by
  induction p with
  | falsum => exact bv_trans (pair_congr (tagB_name 5) empty_name) (name_pair _ _)
  | equal t s => exact bv_trans (pair_congr (tagB_name 6)
      (bv_trans (pair_congr (termName_code t) (termName_code s)) (name_pair _ _))) (name_pair _ _)
  | imp p q hp hq => exact bv_trans (pair_congr (tagB_name 7)
      (bv_trans (pair_congr hp hq) (name_pair _ _))) (name_pair _ _)
  | all p hp => exact bv_trans (pair_congr (tagB_name 8) hp) (name_pair _ _)

theorem checked_holds (S N p g : ZFSet.{0}) :
    holdsValue (name S : bSet β) (name N) (name p) (name g) =
      truth (Scotts.Arithmetic.Satisfaction.Sem.holds S N p g) := by
  have he := bv_trans (pair_congr bv_refl (name_pair (β := β) N g)) (name_pair p (ZFSet.pair N g))
  exact (extensional_top B_ext_mem_left he).trans (name_mem _ _)

theorem satisfactionSet_holds (c : Scotts.Arithmetic.SetCodes.Code.{0}) (p : FormulaTree)
    {n : ℕ} (v : Fin n → c.domain) :
    holdsValue (name (Scotts.Arithmetic.Satisfaction.satisfactionSet c) : bSet β)
      (check (domainP n)) (formulaName p) (tupleGraph (fun i => name (v i).val)) = truth (p.Realize c v) := by
  have he := holds_restricted_congr (name (Scotts.Arithmetic.Satisfaction.satisfactionSet c))
    (domain_name (β := β) n) (formulaName_code p) (tupleGraph_name (fun i => (v i).val))
  have he' := (by simpa only [top_inf_eq] using he :
    holdsValue (name (Scotts.Arithmetic.Satisfaction.satisfactionSet c) : bSet β)
      (check (domainP n)) (formulaName p) (tupleGraph (fun i => name (v i).val)) =
    holdsValue (name (Scotts.Arithmetic.Satisfaction.satisfactionSet c))
      (name (Scotts.SetTheory.SatisfactionCodes.natSet n)) (name p.code)
      (name (Scotts.SetTheory.SatisfactionCodes.assignmentGraph (fun i => (v i).val))))
  exact (he'.trans (checked_holds _ _ _ _)).trans
    (truth_iff (Scotts.Arithmetic.Satisfaction.satisfactionSet_holds_iff c p v))

/-- The actual checked truth set computes every mixed finite assignment locally. -/
theorem candidate_holds (c : Scotts.Arithmetic.SetCodes.Code.{0}) (p : FormulaTree)
    {n : ℕ} (v : Fin n → bSet β) {Γ : β} (hv : ∀ i, Γ ≤ v i ∈ᴮ name c.domain) :
    Γ ⊓ holdsValue (name (Scotts.Arithmetic.Satisfaction.satisfactionSet c))
      (check (domainP n)) (formulaName p) (tupleGraph v) = Γ ⊓ formulaTruth c p v := by
  apply eq_of_local
  intro Δ hΔ hΔΓ
  obtain ⟨w, Θ, hΘ, hΘΔ, hw⟩ := exists_local_tuple c.domain v hΔ (fun i => hΔΓ.trans (hv i))
  have he := holds_restricted_congr (name (Scotts.Arithmetic.Satisfaction.satisfactionSet c))
    (n := check (domainP n)) (p := formulaName p) bv_refl bv_refl (tupleGraph_congr hw)
  exact ⟨Θ, hΘ, hΘΔ, (he.trans (congrArg (fun b => Θ ⊓ b) (satisfactionSet_holds c p w))).trans
    (formulaTruth_ground c p v w Θ hw).symm⟩

theorem formulaName_mem_catalogue (p : FormulaTree) :
    (⊤ : β) ≤ formulaName p ∈ᴮ name Scotts.Arithmetic.Satisfaction.allFormulaCodes :=
  subst_congr_mem_left' (bv_symm (formulaName_code p))
    (name_mem_of_mem (Scotts.Arithmetic.Satisfaction.code_mem_allFormulaCodes p))

theorem exists_local_equal (t s : bSet β) {Γ : β} (hΓ : ⊥ < Γ)
    (h : Γ ≤ binaryB 6 t s ∈ᴮ name Scotts.Arithmetic.Satisfaction.allFormulaCodes) :
    ∃ (p q : TermTree) (Δ : β), ⊥ < Δ ∧ Δ ≤ Γ ∧
      (Δ ≤ t =ᴮ termName p) ∧ (Δ ≤ s =ᴮ termName q) := by
  obtain ⟨r, Δ, hΔ, hΔΓ, hr⟩ := exists_local_name Scotts.Arithmetic.Satisfaction.allFormulaCodes
    (binaryB 6 t s) hΓ h
  obtain ⟨p, hp⟩ := ZFSet.mem_range.mp r.property
  have he : Δ ≤ binaryB 6 t s =ᴮ formulaName p := by
    rw [← hp] at hr
    exact bv_trans hr (le_top.trans (bv_symm (formulaName_code p)))
  cases p with
  | falsum => have ht := SyntaxDecomposition.tagB_reflect hΔ (he.trans eq_of_eq_pair_left); omega
  | imp p q => have ht := SyntaxDecomposition.tagB_reflect hΔ (he.trans eq_of_eq_pair_left); omega
  | all p => have ht := SyntaxDecomposition.tagB_reflect hΔ (he.trans eq_of_eq_pair_left); omega
  | equal p q => exact ⟨p, q, Δ, hΔ, hΔΓ,
      he.trans (eq_of_eq_pair_right.trans eq_of_eq_pair_left),
      he.trans (eq_of_eq_pair_right.trans eq_of_eq_pair_right)⟩

theorem exists_local_imp (t s : bSet β) {Γ : β} (hΓ : ⊥ < Γ)
    (h : Γ ≤ binaryB 7 t s ∈ᴮ name Scotts.Arithmetic.Satisfaction.allFormulaCodes) :
    ∃ (p q : FormulaTree) (Δ : β), ⊥ < Δ ∧ Δ ≤ Γ ∧
      (Δ ≤ t =ᴮ formulaName p) ∧ (Δ ≤ s =ᴮ formulaName q) := by
  obtain ⟨r, Δ, hΔ, hΔΓ, hr⟩ := exists_local_name Scotts.Arithmetic.Satisfaction.allFormulaCodes
    (binaryB 7 t s) hΓ h
  obtain ⟨p, hp⟩ := ZFSet.mem_range.mp r.property
  have he : Δ ≤ binaryB 7 t s =ᴮ formulaName p := by
    rw [← hp] at hr
    exact bv_trans hr (le_top.trans (bv_symm (formulaName_code p)))
  cases p with
  | falsum => have ht := SyntaxDecomposition.tagB_reflect hΔ (he.trans eq_of_eq_pair_left); omega
  | equal p q => have ht := SyntaxDecomposition.tagB_reflect hΔ (he.trans eq_of_eq_pair_left); omega
  | all p => have ht := SyntaxDecomposition.tagB_reflect hΔ (he.trans eq_of_eq_pair_left); omega
  | imp p q => exact ⟨p, q, Δ, hΔ, hΔΓ,
      he.trans (eq_of_eq_pair_right.trans eq_of_eq_pair_left),
      he.trans (eq_of_eq_pair_right.trans eq_of_eq_pair_right)⟩

theorem exists_local_all (t : bSet β) {Γ : β} (hΓ : ⊥ < Γ)
    (h : Γ ≤ allCode t ∈ᴮ name Scotts.Arithmetic.Satisfaction.allFormulaCodes) :
    ∃ (p : FormulaTree) (Δ : β), ⊥ < Δ ∧ Δ ≤ Γ ∧ Δ ≤ t =ᴮ formulaName p := by
  obtain ⟨r, Δ, hΔ, hΔΓ, hr⟩ := exists_local_name Scotts.Arithmetic.Satisfaction.allFormulaCodes
    (allCode t) hΓ h
  obtain ⟨p, hp⟩ := ZFSet.mem_range.mp r.property
  have he : Δ ≤ allCode t =ᴮ formulaName p := by
    rw [← hp] at hr
    exact bv_trans hr (le_top.trans (bv_symm (formulaName_code p)))
  cases p with
  | falsum => have ht := SyntaxDecomposition.tagB_reflect hΔ (he.trans eq_of_eq_pair_left); omega
  | equal p q => have ht := SyntaxDecomposition.tagB_reflect hΔ (he.trans eq_of_eq_pair_left); omega
  | imp p q => have ht := SyntaxDecomposition.tagB_reflect hΔ (he.trans eq_of_eq_pair_left); omega
  | all p => exact ⟨p, Δ, hΔ, hΔΓ, he.trans eq_of_eq_pair_right⟩

theorem catalogue_formulaClosed : (⊤ : β) ≤ formulaClosed
    (name Scotts.Arithmetic.TermEvaluation.allTermCodes) (name Scotts.Arithmetic.Satisfaction.allFormulaCodes) := by
  apply le_inf
  · apply le_iInf; intro t; apply le_iInf; intro s; rw [← deduction]
    apply le_of_locally_le; intro Γ hΓ hle
    obtain ⟨p, q, Δ, hΔ, hΔΓ, hp, hq⟩ := exists_local_equal t s hΓ (hle.trans inf_le_right)
    exact ⟨Δ, hΔ, hΔΓ, le_inf
      (subst_congr_mem_left' (bv_symm hp) (le_top.trans (termName_mem_catalogue p)))
      (subst_congr_mem_left' (bv_symm hq) (le_top.trans (termName_mem_catalogue q)))⟩
  · apply le_inf
    · apply le_iInf; intro t; apply le_iInf; intro s; rw [← deduction]
      apply le_of_locally_le; intro Γ hΓ hle
      obtain ⟨p, q, Δ, hΔ, hΔΓ, hp, hq⟩ := exists_local_imp t s hΓ (hle.trans inf_le_right)
      exact ⟨Δ, hΔ, hΔΓ, le_inf
        (subst_congr_mem_left' (bv_symm hp) (le_top.trans (formulaName_mem_catalogue p)))
        (subst_congr_mem_left' (bv_symm hq) (le_top.trans (formulaName_mem_catalogue q)))⟩
    · apply le_iInf; intro t; rw [← deduction]
      apply le_of_locally_le; intro Γ hΓ hle
      obtain ⟨p, Δ, hΔ, hΔΓ, hp⟩ := exists_local_all t hΓ (hle.trans inf_le_right)
      exact ⟨Δ, hΔ, hΔΓ, subst_congr_mem_left' (bv_symm hp)
        (le_top.trans (formulaName_mem_catalogue p))⟩

end Scotts.Forcing.ArithmeticFormulaCertificates
end Mod_Scotts_Forcing_ArithmeticFormulaCertificates

section Mod_Scotts_Forcing_HereditaryAxioms
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Concrete set-operation axioms for the actual hereditary ground-real class.
In particular its powerset is the set of hereditary subsets, not the ambient
powerset. No separation, collection or choice schema is asserted here. -/

open Fol bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.HereditaryAxioms

open GroundStructure GroundRealHereditary

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

def operationDefinition {n} (φ : bounded_formula language (n + 1))
    (ψ : bounded_formula language 2) : bounded_formula language (n + 1) :=
  bd_ex (bd_and (NativeRenaming.formula φ keepCandidate)
    (NativeRenaming.formula ψ ![1, 0]))

theorem operationDefinition_realize {n} (φ : bounded_formula language (n + 1))
    (ψ : bounded_formula language 2) (p : DVec (bSet β) n) (y : bSet β) :
    GroundStructure.definitionValue (operationDefinition φ ψ) p y =
      ⨆ w, GroundStructure.definitionValue φ p w ⊓ realize ψ (.cons y (.cons w .nil)) := by
  unfold GroundStructure.definitionValue operationDefinition realize
  erw [boolean_realize_bounded_formula_ex]
  apply iSup_congr; intro w
  erw [boolean_realize_bounded_formula_and]
  have hφ := NativeRenaming.formula_realize (S := model β) φ keepCandidate
    (.cons w (.cons y p)) (.cons w p) .nil
    (fun i => Fin.cases rfl (fun _ => rfl) i)
  have hψ := NativeRenaming.formula_realize (S := model β) ψ ![1, 0]
    (.cons w (.cons y p)) (.cons y (.cons w .nil)) .nil
    (fun i => by fin_cases i <;> rfl)
  erw [hφ, hψ]
  rfl

theorem operation_congr (ψ : bounded_formula language 2) (F : bSet β → bSet β)
    (hψ : ∀ y x, realize ψ (.cons y (.cons x .nil)) = y =ᴮ F x) (a b : bSet β) :
    a =ᴮ b ≤ F a =ᴮ F b := by
  have h := realize_second_ext ψ .nil (F a) a b
  change (a =ᴮ b) ⊓ realize ψ (.cons (F a) (.cons a .nil)) ≤
    realize ψ (.cons (F a) (.cons b .nil)) at h
  rw [hψ, hψ, bv_eq_refl, inf_top_eq] at h
  exact h

theorem uniqueDefinition_operation {n} (φ : bounded_formula language (n + 1))
    (ψ : bounded_formula language 2) (F : bSet β → bSet β)
    (hψ : ∀ y x, realize ψ (.cons y (.cons x .nil)) = y =ᴮ F x)
    (p : DVec (bSet β) n) (x : bSet β) :
    GroundStructure.uniqueDefinitionValue φ p x ≤ GroundStructure.uniqueDefinitionValue (operationDefinition φ ψ) p (F x) := by
  let Γ := GroundStructure.uniqueDefinitionValue φ p x
  change Γ ≤ _
  apply le_inf
  · rw [operationDefinition_realize]
    apply le_iSup_of_le x
    rw [hψ]
    exact le_inf inf_le_left bv_refl
  · apply le_iInf; intro y
    rw [operationDefinition_realize, ← _root_.deduction, inf_iSup_eq]
    apply iSup_le; intro w
    rw [hψ]
    have hw : Γ ⊓ (GroundStructure.definitionValue φ p w ⊓ (y =ᴮ F w)) ≤ w =ᴮ x :=
      (le_inf (inf_le_left.trans (inf_le_right.trans (iInf_le _ w)))
        (inf_le_right.trans inf_le_left)).trans bv_imp_elim
    exact bv_trans (inf_le_right.trans inf_le_right) (hw.trans (operation_congr ψ F hψ w x))

/-- Closure under any actual parameter-free unary definition in the expanded
ground language. This is a syntactic substitution theorem, with graph semantics
as its explicit reusable input. -/
theorem pureGroundReal_operation (ψ : bounded_formula language 2) (F : bSet β → bSet β)
    (hψ : ∀ y x, realize ψ (.cons y (.cons x .nil)) = y =ᴮ F x) (r x : bSet β) :
    pureGroundRealValue r x ≤ pureGroundRealValue r (F x) := by
  rw [← expandedGroundReal_eq_pure, ← expandedGroundReal_eq_pure]
  apply iSup_le; intro n
  apply iSup_le; intro p
  apply iSup_le; intro φ
  apply le_iSup_of_le n
  apply le_iSup_of_le p
  apply le_iSup_of_le (operationDefinition φ ψ)
  exact uniqueDefinition_operation φ ψ F hψ (.cons r (p.map check)) x

theorem definable_operation (ψ : bounded_formula language 2) (F : bSet β → bSet β)
    (hψ : ∀ y x, realize ψ (.cons y (.cons x .nil)) = y =ᴮ F x) (x : bSet β) :
    definable x ≤ definable (F x) := by
  apply iSup_mono; intro r
  exact inf_le_inf_left _ (pureGroundReal_operation ψ F hψ r x)

theorem hereditary_operation (ψ : bounded_formula language 2) (F : bSet β → bSet β)
    (hψ : ∀ y x, realize ψ (.cons y (.cons x .nil)) = y =ᴮ F x) (x : bSet β)
    (hmembers : ∀ y, hereditary x ⊓ (y ∈ᴮ F x) ≤ hereditary y) :
    hereditary x ≤ hereditary (F x) :=
  HereditaryPredicates.adjoin_le_value definable hereditary definable_ext hereditary_ext
    hereditary_transitive hereditary_le_definable (F x)
    ((hereditary_le_definable x).trans (definable_operation ψ F hψ x)) hmembers

def unionFormula : bounded_formula language 2 :=
  .bd_equal (.bd_var 0) (.bd_app (.bd_func .Union) (.bd_var 1))

theorem unionFormula_realize (y x : bSet β) :
    realize unionFormula (.cons y (.cons x .nil)) = y =ᴮ bv_union x := rfl

theorem hereditary_union (x : bSet β) : hereditary x ≤ hereditary (bv_union x) := by
  apply hereditary_operation unionFormula bv_union unionFormula_realize x
  intro y
  have hm : y ∈ᴮ bv_union x = ⨆ z, (z ∈ᴮ x) ⊓ (y ∈ᴮ z) :=
    le_antisymm ((bv_union_spec_split _ _).mp le_rfl) ((bv_union_spec_split _ _).mpr le_rfl)
  rw [hm, inf_iSup_eq]
  apply iSup_le; intro z
  exact (le_inf ((le_inf inf_le_left (inf_le_right.trans inf_le_left)).trans
    (hereditary_transitive x z)) (inf_le_right.trans inf_le_right)).trans
      (hereditary_transitive z y)

noncomputable def internalPowerset (x : bSet β) : bSet β := comprehend hereditary (bv_powerset x)

theorem mem_internalPowerset (x z : bSet β) :
    z ∈ᴮ internalPowerset x = (z ⊆ᴮ x) ⊓ hereditary z := by
  rw [internalPowerset, BooleanRelations.mem_comprehend_eq hereditary hereditary_ext]
  congr 1
  exact le_antisymm (bv_powerset_spec.mpr le_rfl) (bv_powerset_spec.mp le_rfl)

def internalPowersetFormula : bounded_formula language 2 :=
  bd_all (bd_biimp (memFormula (bd_var 0) (bd_var 1))
    (bd_and (embedPureFormula (subset'' (bd_var 0) (bd_var 2)))
      (NativeRenaming.formula HereditaryStructure.hereditaryFormula ![0])))

theorem internalPowersetFormula_realize (y x : bSet β) :
    realize internalPowersetFormula (.cons y (.cons x .nil)) = y =ᴮ internalPowerset x := by
  unfold internalPowersetFormula realize
  change (⨅ z : bSet β, boolean_realize_bounded_formula (S := model β)
    (.cons z (.cons y (.cons x .nil))) _ .nil) = _
  have hh (z : bSet β) : boolean_realize_bounded_formula (S := model β)
      (.cons z (.cons y (.cons x .nil)))
      (bd_biimp (memFormula (bd_var 0) (bd_var 1))
        (bd_and (embedPureFormula (subset'' (bd_var 0) (bd_var 2)))
          (NativeRenaming.formula HereditaryStructure.hereditaryFormula ![0]))) .nil =
      ((z ∈ᴮ y) ⇔ (z ⊆ᴮ x) ⊓ hereditary z) := by
    erw [boolean_realize_bounded_formula_biimp, boolean_realize_bounded_formula_and,
      embedPureFormula_realize, boolean_realize_bounded_formula_subset']
    have hr := NativeRenaming.formula_realize (S := model β)
      HereditaryStructure.hereditaryFormula ![0] (.cons z (.cons y (.cons x .nil)))
      (.cons z .nil) .nil (fun i => by fin_cases i; rfl)
    have hH := HereditaryStructure.hereditaryFormula_realize (β := β) z
    unfold realize at hH
    erw [hr, hH]
    change bihimp (z ∈ᴮ y) ((z ⊆ᴮ x) ⊓ hereditary z) = _
    simp only [_root_.biimp, bihimp, himp_eq, imp, sup_comm, inf_comm]
  simp only [hh, ← mem_internalPowerset]
  exact PureFunctionGraphs.equality_by_membership y (internalPowerset x)

theorem hereditary_internalPowerset (x : bSet β) :
    hereditary x ≤ hereditary (internalPowerset x) := by
  apply hereditary_operation internalPowersetFormula internalPowerset internalPowersetFormula_realize x
  intro z
  rw [mem_internalPowerset]
  exact inf_le_right.trans inf_le_right

/-- The actual powerset axiom restricted to the hereditary class. -/
theorem powerset_axiom (x : bSet β) : hereditary x ≤
    ⨆ y : bSet β, hereditary y ⊓
      ⨅ z : bSet β, (z ∈ᴮ y ⇔ (hereditary z ⊓ (z ⊆ᴮ x))) := by
  apply le_iSup_of_le (internalPowerset x)
  refine le_inf (hereditary_internalPowerset x) ?_
  apply le_iInf; intro z
  rw [mem_internalPowerset, inf_comm (z ⊆ᴮ x), _root_.biimp]
  simp only [ba_imp_self, inf_top_eq, le_top]

end Scotts.Forcing.HereditaryAxioms
end Mod_Scotts_Forcing_HereditaryAxioms

section Mod_Scotts_Cohen_ProductGenericity
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! The complementary Cohen real is genuinely generic over its base in a
rectangle presentation. The coefficient proof includes every base condition
and is preserved by subsequent complete homomorphisms. -/

namespace Scotts.Cohen

open Set bSet Scotts.Forcing OpenReading
open scoped Flypitch

variable {α β γ : Type} [NontrivialCompleteBooleanAlgebra α]
  [NontrivialCompleteBooleanAlgebra β] [NontrivialCompleteBooleanAlgebra γ]

theorem rectangle_meets_dense_coefficients (L : CompleteLatticeHom α β)
    (R : CompleteLatticeHom (Algebra ℕ) β) (hP : CohenRectanglePresentation L R)
    (d : Condition ℕ → α)
    (hd : ∀ p : Condition ℕ, (⨆ q : {q : Condition ℕ // q.value ≤ p.value}, d q.val) = ⊤) :
    (⨆ q : Condition ℕ, L (d q) ⊓ R q.value) = ⊤ := by
  let v := ⨆ q : Condition ℕ, L (d q) ⊓ R q.value
  apply top_unique
  by_contra hn
  have hv : v ≠ ⊤ := fun h => hn h.ge
  have hvp : ⊥ < vᶜ := bot_lt_iff_ne_bot.mpr (fun h => hv (compl_eq_bot.mp h))
  obtain ⟨a, p, ha, hap⟩ := hP.dense _ hvp
  have hex : ∃ q : {q : Condition ℕ // q.value ≤ p.value}, ⊥ < a ⊓ d q.val := by
    by_contra hno
    have hz : ∀ q : {q : Condition ℕ // q.value ≤ p.value}, a ⊓ d q.val = ⊥ := by
      intro q
      apply not_ne_iff.mp
      intro hne
      exact hno ⟨q, bot_lt_iff_ne_bot.mpr hne⟩
    have haz : a = ⊥ := by
      calc
        a = a ⊓ (⨆ q : {q : Condition ℕ // q.value ≤ p.value}, d q.val) := by rw [hd, inf_top_eq]
        _ = ⨆ q : {q : Condition ℕ // q.value ≤ p.value}, a ⊓ d q.val := inf_iSup_eq _ _
        _ = ⊥ := by simp only [hz, iSup_bot]
    exact (ne_of_gt ha) haz
  obtain ⟨q, hq⟩ := hex
  have hpos := hP.positive (a ⊓ d q.val) hq q.val
  have hle : productCondition L R (a ⊓ d q.val) q.val ≤ v :=
    (productCondition_mono L R inf_le_right le_rfl).trans
      (le_iSup (fun q : Condition ℕ => L (d q) ⊓ R q.value) q.val)
  have hcomp : productCondition L R (a ⊓ d q.val) q.val ≤ vᶜ :=
    (productCondition_mono L R inf_le_left q.property).trans hap
  exact (not_le_of_gt hpos) ((le_inf hle hcomp).trans_eq inf_compl_eq_bot)

theorem rectangle_meets_dense_coefficients_below (L : CompleteLatticeHom α β)
    (R : CompleteLatticeHom (Algebra ℕ) β) (hP : CohenRectanglePresentation L R)
    (d : Condition ℕ → α) (Γ : α)
    (hd : ∀ p : Condition ℕ, Γ ≤ ⨆ q : {q : Condition ℕ // q.value ≤ p.value}, d q.val) :
    L Γ ≤ ⨆ q : Condition ℕ, L (d q) ⊓ R q.value := by
  let d' := fun q => Γᶜ ⊔ d q
  have hd' : ∀ p : Condition ℕ,
      (⨆ q : {q : Condition ℕ // q.value ≤ p.value}, d' q.val) = ⊤ := by
    intro p
    apply top_unique
    have hΓc : Γᶜ ≤ ⨆ q : {q : Condition ℕ // q.value ≤ p.value}, d' q.val :=
      le_iSup_of_le ⟨p, le_rfl⟩ le_sup_left
    have hΓ : Γ ≤ ⨆ q : {q : Condition ℕ // q.value ≤ p.value}, d' q.val :=
      (hd p).trans (iSup_mono fun _ => le_sup_right)
    exact (sup_compl_eq_top (x := Γ)).symm.le.trans (sup_le hΓ hΓc)
  have hhit := rectangle_meets_dense_coefficients L R hP d' hd'
  calc
    L Γ = L Γ ⊓ (⨆ q : Condition ℕ, L (d' q) ⊓ R q.value) := by rw [hhit, inf_top_eq]
    _ = ⨆ q : Condition ℕ, L Γ ⊓ (L (d' q) ⊓ R q.value) := inf_iSup_eq _ _
    _ ≤ ⨆ q : Condition ℕ, L (d q) ⊓ R q.value := by
      apply iSup_mono
      intro q
      change L Γ ⊓ (L (Γᶜ ⊔ d q) ⊓ R q.value) ≤ _
      rw [map_sup, map_compl', ← inf_assoc, inf_sup_left, inf_compl_eq_bot, bot_sup_eq]
      exact inf_le_inf_right _ inf_le_right

/-- The actual lifted complementary real meets every dense name over the
base, including names whose density is only forced below a base condition. -/
theorem product_real_meets_base_dense_names (L : CompleteLatticeHom α β)
    (R : CompleteLatticeHom (Algebra ℕ) β) (hP : CohenRectanglePresentation L R)
    (k : CompleteLatticeHom β γ) :
    MeetsBaseDenseNames (k.comp L) (realName (fun n => k (R (coordinateBit n)))) := by
  intro D
  let d := fun q : Condition ℕ => (check (conditionCode q) : bSet α) ∈ᴮ D
  let Γ := densityValue (check refinementTable) D
  have hd : ∀ p : Condition ℕ, Γ ≤ ⨆ q : {q : Condition ℕ // q.value ≤ p.value}, d q.val := by
    intro p
    change densityValue (check refinementTable) D ≤ _
    rw [densityValue_check]
    exact iInf_le _ p
  have hhit := OrderHomClass.monotone k (rectangle_meets_dense_coefficients_below L R hP d Γ hd)
  rw [map_iSup] at hhit
  apply hhit.trans
  apply iSup_le
  intro q
  rw [map_inf]
  have hmem : k (L (d q)) = check (conditionCode q) ∈ᴮ homName (k.comp L) D := by
    rw [← homName_check (k.comp L) (conditionCode q), homName_mem]
    rfl
  have hp : k (R q.value) = patternValue (check (finiteCode q.positive))
      (check (finiteCode q.negative)) (realName (fun n => k (R (coordinateBit n)))) := by
    symm
    exact patternValue_of_hom_bits (k.comp R) _ (fun n => nameBits_realName _ n) q
  rw [hmem, hp]
  apply le_iSup_of_le (check (finiteCode q.positive))
  apply le_iSup_of_le (check (finiteCode q.negative))
  apply inf_le_inf_right
  exact mem_congr check_pset_pair bv_refl le_rfl

end Scotts.Cohen
end Mod_Scotts_Cohen_ProductGenericity

section Mod_Scotts_Cohen_RelativeAllGenericTruth
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! A single open-code name in the base reads the same formula at every
real generic over that base. This combines the actual joint homomorphism with
dense local automorphism comparison. Arbitrary-rank parameters are retained
by their proved base-fixer invariance; no intermediate-universe membership
is inferred. The faithful reference presentation supplies the initial Boolean
reading value, which relative homogeneity obtains for coordinate presentations. -/

namespace Scotts.Cohen

open Set bSet Fol Scotts.Forcing Scotts.Forcing.GroundStructure OpenReading
open scoped Flypitch

variable {I J : Type} [Uncountable I] [Countable J]

/-- Once a reference reading is fixed, its base open code works uniformly
for every real generic over the actual base Boolean universe. -/
theorem relative_all_generic_open_reading
    (s : Set J) (ρ : Algebra ℕ ≃o Algebra {i : J // i ∉ s})
    (k : CompleteLatticeHom (Algebra J) (Algebra I)) (hk : Function.Injective k)
    {n : ℕ} (φ : bounded_formula language (n + 1)) (w : DVec (bSet (Algebra I)) n)
    (hw : ∀ σ : Algebra I ≃o Algebra I,
      (∀ a : Algebra s, σ (k (coordinateHom s a)) = k (coordinateHom s a)) →
      ∀ i : Fin n, (⊤ : Algebra I) ≤ mapName σ (w.nth i.val i.isLt) =ᴮ w.nth i.val i.isLt)
    (b : Algebra J)
    (hb : realize φ (.cons (homName k
      (realName (fun n => complementCohenHom s ρ (coordinateBit n)))) w) = k b) :
    ∀ r : bSet (Algebra I), (⊤ : Algebra I) ≤ r ⊆ᴮ omega →
      MeetsBaseDenseNames (k.comp (coordinateHom s)) r →
      realize φ (.cons r w) = openValue
        (homName (k.comp (coordinateHom s))
          (productOpenName (coordinateHom s) (complementCohenHom s ρ) b)) r := by
  intro r hreal hr
  let l := k.comp (coordinateHom s)
  let j := relativeJointHom s ρ l r hr
  let x := realName (fun n => complementCohenHom s ρ (coordinateBit n))
  obtain ⟨u, hu, hju⟩ := exists_countable_completeHom_range_support j
  obtain ⟨v, hv, hkv⟩ := exists_countable_completeHom_range_support k
  have hw' : ∀ σ : Algebra I ≃o Algebra I,
      (∀ a, j a = k a → σ (k a) = k a) → ∀ i : Fin n,
      (⊤ : Algebra I) ≤ mapName σ (w.nth i.val i.isLt) =ᴮ w.nth i.val i.isLt := by
    intro σ hcommon
    apply hw σ
    intro a
    apply hcommon (coordinateHom s a)
    exact relativeJointHom_base s ρ l r hr a
  have ht := ground_truth_transfer_of_common_base_invariance j k hk u v hu hv hju hkv
    φ x w hw' b hb
  have hname : (⊤ : Algebra I) ≤ homName j x =ᴮ r :=
    relativeJointHom_real_name s ρ l r hr hreal
  have he := ext_inf_eq_of_eq (realize_first_ext φ w) (homName j x) r ⊤ hname
  simp only [top_inf_eq] at he
  exact he.symm.trans (ht.trans (relativeJointHom_open_reading s ρ l r hr b))

end Scotts.Cohen
end Mod_Scotts_Cohen_RelativeAllGenericTruth

section Mod_Scotts_Cohen_RelativeCoordinateIntertwiners
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Local intertwiners on common coordinate factors

A coordinate partial automorphism is accompanied by ground readings of both
relative tuples on its factor, all below the same left condition.
-/

namespace Scotts.Cohen

open Flypitch Flypitch.RegularOpens Scotts.Forcing
open ProductAlgebra ProductRelativeAutomorphisms

variable {I X : Type} {J : Type*} [TopologicalSpace X] [Nonempty X]

structure RelativeCoordinateIntertwiner
    (g h : J → leftFixer X (Set I)) (a : RegularOpens X)
    extends CoordinatePartialAuto I where
  gAction : J → coordinateFactor coordinates ≃o coordinateFactor coordinates
  hAction : J → coordinateFactor coordinates ≃o coordinateFactor coordinates
  g_read : ∀ j (b : coordinateFactor coordinates),
    leftHom a ⊓ (g j).val (rightHom b.val) = leftHom a ⊓ rightHom (gAction j b).val
  h_read : ∀ j (b : coordinateFactor coordinates),
    leftHom a ⊓ (h j).val (rightHom b.val) = leftHom a ⊓ rightHom (hAction j b).val
  intertwines : ∀ j b, iso (gAction j b) = hAction j (iso b)

namespace RelativeCoordinateIntertwiner

variable {g h : J → leftFixer X (Set I)} {a : RegularOpens X}

/-- The same local map, with its equations restricted to a smaller condition. -/
def restrict (p : RelativeCoordinateIntertwiner g h a) {d : RegularOpens X} (hda : d ≤ a) :
    RelativeCoordinateIntertwiner g h d where
  toCoordinatePartialAuto := p.toCoordinatePartialAuto
  gAction := p.gAction
  hAction := p.hAction
  g_read := fun j b => GenericRequirement.restrict_relative_cut hda (p.g_read j b)
  h_read := fun j b => GenericRequirement.restrict_relative_cut hda (p.h_read j b)
  intertwines := p.intertwines

/-- Regard a coordinate intertwiner as an intertwiner of two presented
factors. Both presentations here are the identity. -/
noncomputable def toFactor (p : RelativeCoordinateIntertwiner g h a) :
    RelativeFactorIntertwiner g h a := by
  let C : PresentedFactor I := ⟨p.coordinates, p.countable_coordinates, OrderIso.refl _⟩
  let e := C.coordinatePresentation
  exact {
    source := C
    target := C
    iso := e.symm.trans (p.iso.trans e)
    sourceAction := fun j => e.symm.trans ((p.gAction j).trans e)
    targetAction := fun j => e.symm.trans ((p.hAction j).trans e)
    source_read := fun j b => p.g_read j (e.symm b)
    target_read := fun j b => p.h_read j (e.symm b)
    intertwines := by
      intro j b
      simpa only [OrderIso.trans_apply, OrderIso.symm_apply_apply] using
        congrArg e (p.intertwines j (e.symm b)) }

@[simp] theorem toFactor_source (p : RelativeCoordinateIntertwiner g h a) :
    p.toFactor.source.carrier = coordinateFactor p.coordinates := by
  ext b
  simp [toFactor, PresentedFactor.carrier]

@[simp] theorem toFactor_target (p : RelativeCoordinateIntertwiner g h a) :
    p.toFactor.target.carrier = coordinateFactor p.coordinates := by
  ext b
  simp [toFactor, PresentedFactor.carrier]

theorem toFactor_iso_val (p : RelativeCoordinateIntertwiner g h a)
    (b : p.toFactor.source.carrier) (hb : b.val ∈ coordinateFactor p.coordinates) :
    (p.toFactor.iso b).val = (p.iso ⟨b.val, hb⟩).val := rfl

end RelativeCoordinateIntertwiner

end Scotts.Cohen
end Mod_Scotts_Cohen_RelativeCoordinateIntertwiners

section Mod_Scotts_Cohen_RelativeIntertwinerEnvelopes
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Local invariant envelopes for relative intertwiners

A countable ground coordinate factor contains the two presented carriers and
admits invariant readings of both relative families below one positive left
condition. The readings of the ground presentations are included in the same
fusion, so containment of their images is a proved ground fact.
-/

namespace Scotts.Cohen.RelativeIntertwinerEnvelopes

open Set Flypitch Flypitch.RegularOpens Scotts.Forcing
open ProductRelativeAutomorphisms ProductRelativeInvariantReadings

variable {I X : Type} {J : Type*} [TopologicalSpace X] [Nonempty X]
  [Uncountable I] [Countable J]

/-- Read two relative families on a common invariant countable coordinate
factor containing two presented carriers and a prescribed countable seed. -/
theorem exists_common_envelope
    {D : Set (RegularOpens X)} (hD : DenseOmegaClosed D)
    (g h : J → leftFixer X (Set I)) (C B : PresentedFactor I)
    (s : Set I) (hs : s.Countable) (a : RegularOpens X) (ha : ⊥ < a) :
    ∃ d : RegularOpens X, d ∈ D ∧ ⊥ < d ∧ d ≤ a ∧
      ∃ E : Set I, E.Countable ∧ s ⊆ E ∧
        C.carrier ⊆ coordinateFactor E ∧ B.carrier ⊆ coordinateFactor E ∧
        ∃ u v : J → coordinateFactor E ≃o coordinateFactor E,
          (∀ j (b : coordinateFactor E),
            ProductAlgebra.leftHom d ⊓ (g j).val (ProductAlgebra.rightHom b.val) =
              ProductAlgebra.leftHom d ⊓ ProductAlgebra.rightHom (u j b).val) ∧
          ∀ j (b : coordinateFactor E),
            ProductAlgebra.leftHom d ⊓ (h j).val (ProductAlgebra.rightHom b.val) =
              ProductAlgebra.leftHom d ⊓ ProductAlgebra.rightHom (v j b).val := by
  classical
  let P : Bool → PresentedFactor I := fun b => if b then C else B
  let Q : J ⊕ (J ⊕ Bool) → leftFixer X (Set I) :=
    Sum.elim g (Sum.elim h (fun b => groundLift (P b).presentation))
  obtain ⟨d, hdD, hd, hda, E, hE, hseed, z, hread⟩ :=
    exists_local_invariant_factor hD Q (s ∪ (C.coordinates ∪ B.coordinates))
      (hs.union (C.countable_coordinates.union B.countable_coordinates)) a ha
  have hpres (b : Bool) (x : coordinateFactor E) :
      (P b).presentation x.val = (z (Sum.inr (Sum.inr b)) x).val := by
    apply ProductAlgebra.cut_right_injective d hd
    have hr := hread (Sum.inr (Sum.inr b)) x
    change ProductAlgebra.leftHom d ⊓
      ProductAlgebra.rightAuto (P b).presentation (ProductAlgebra.rightHom x.val) = _ at hr
    rw [ProductAlgebra.rightAuto_rightHom] at hr
    exact hr
  have hcoords (b : Bool) : (P b).coordinates ⊆ E := by
    cases b
    · exact Set.subset_union_right.trans (Set.subset_union_right.trans hseed)
    · exact Set.subset_union_left.trans (Set.subset_union_right.trans hseed)
  have hcontain (b : Bool) : (P b).carrier ⊆ coordinateFactor E := by
    change (P b).presentation '' coordinateFactor (P b).coordinates ⊆ _
    calc
      _ ⊆ (P b).presentation '' coordinateFactor E :=
        Set.image_mono (fun _ hc => hc.mono (hcoords b))
      _ = coordinateFactor E := extension_image _ _ (hpres b)
  exact ⟨d, hdD, hd, hda, E, hE, Set.subset_union_left.trans hseed,
    hcontain true, hcontain false, (fun j => z (Sum.inl j)),
    (fun j => z (Sum.inr (Sum.inl j))),
    (fun j b => hread (Sum.inl j) b), (fun j b => hread (Sum.inr (Sum.inl j)) b)⟩

end Scotts.Cohen.RelativeIntertwinerEnvelopes

namespace Scotts.Cohen

open Set Flypitch Flypitch.RegularOpens Scotts.Forcing
open ProductRelativeAutomorphisms

variable {I X : Type} {J : Type*} [TopologicalSpace X] [Nonempty X]

/-- A local intertwiner together with one ground countable coordinate
envelope on which both relative families have invariant readings. -/
structure RelativeEnvelopedIntertwiner
    (g h : J → leftFixer X (Set I)) (a : RegularOpens X) where
  core : RelativeFactorIntertwiner g h a
  coordinates : Set I
  countable_coordinates : coordinates.Countable
  source_subset : core.source.carrier ⊆ coordinateFactor coordinates
  target_subset : core.target.carrier ⊆ coordinateFactor coordinates
  gAction : J → coordinateFactor coordinates ≃o coordinateFactor coordinates
  hAction : J → coordinateFactor coordinates ≃o coordinateFactor coordinates
  g_read : ∀ j (b : coordinateFactor coordinates),
    ProductAlgebra.leftHom a ⊓ (g j).val (ProductAlgebra.rightHom b.val) =
      ProductAlgebra.leftHom a ⊓ ProductAlgebra.rightHom (gAction j b).val
  h_read : ∀ j (b : coordinateFactor coordinates),
    ProductAlgebra.leftHom a ⊓ (h j).val (ProductAlgebra.rightHom b.val) =
      ProductAlgebra.leftHom a ⊓ ProductAlgebra.rightHom (hAction j b).val

namespace RelativeFactorIntertwiner

variable {g h : J → leftFixer X (Set I)} {a : RegularOpens X}

/-- Retain an intertwiner on a positive refinement and place both of its
ground carriers inside a single invariant coordinate envelope. -/
theorem exists_envelope [Uncountable I] [Countable J]
    {D : Set (RegularOpens X)} (p : RelativeFactorIntertwiner g h a)
    (hD : DenseOmegaClosed D) (ha : ⊥ < a) (s : Set I) (hs : s.Countable) :
    ∃ d : RegularOpens X, d ∈ D ∧ ⊥ < d ∧ d ≤ a ∧
      ∃ e : RelativeEnvelopedIntertwiner g h d,
        e.core.Extends p ∧ s ⊆ e.coordinates := by
  obtain ⟨d, hdD, hd, hda, E, hE, hsE, hsource, htarget, u, v, hu, hv⟩ :=
    RelativeIntertwinerEnvelopes.exists_common_envelope hD g h p.source p.target s hs a ha
  let e : RelativeEnvelopedIntertwiner g h d := {
    core := p.restrict hda
    coordinates := E
    countable_coordinates := hE
    source_subset := hsource
    target_subset := htarget
    gAction := u
    hAction := v
    g_read := hu
    h_read := hv }
  exact ⟨d, hdD, hd, hda, e, p.restrict_extends hda, hsE⟩

end RelativeFactorIntertwiner

namespace RelativeEnvelopedIntertwiner

variable {g h : J → leftFixer X (Set I)} {a : RegularOpens X}

/-- One forth-and-back step contains the whole old coordinate envelope in
both new carriers; a further positive refinement envelopes the new core. -/
theorem exists_next [Uncountable I] [Countable J]
    {D : Set (RegularOpens X)} (e : RelativeEnvelopedIntertwiner g h a)
    (hD : DenseOmegaClosed D) (ha : ⊥ < a)
    (hg : IsLocallyGenericFamily g) (hh : IsLocallyGenericFamily h) :
    ∃ d : RegularOpens X, d ∈ D ∧ ⊥ < d ∧ d ≤ a ∧
      ∃ f : RelativeEnvelopedIntertwiner g h d,
        f.core.Extends e.core ∧ e.coordinates ⊆ f.coordinates ∧
          coordinateFactor e.coordinates ⊆ f.core.source.carrier ∧
          coordinateFactor e.coordinates ⊆ f.core.target.carrier := by
  obtain ⟨δ, _, hδ, hδa, q, hqe, hsource, htarget⟩ :=
    e.core.exists_forth_back hD ha hg hh e.coordinates e.countable_coordinates
  obtain ⟨d, hdD, hd, hdδ, f, hfq, hef⟩ :=
    q.exists_envelope hD hδ e.coordinates e.countable_coordinates
  exact ⟨d, hdD, hd, hdδ.trans hδa, f, hfq.trans hqe, hef,
    hsource.trans hfq.1, htarget.trans hfq.2.1⟩

end RelativeEnvelopedIntertwiner
end Scotts.Cohen
end Mod_Scotts_Cohen_RelativeIntertwinerEnvelopes

section Mod_Scotts_Cohen_CountableDefinability
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Countable closure of the relative-definability and hereditary predicates,
proved using the equivalence with countable stabilizer support. -/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Cohen

open Scotts.Forcing GroundRealHereditary

variable {I J : Type}

/-- Any actual operation covariant under all Boolean automorphisms preserves
relative definability when its family of parameters is countable. -/
theorem definable_of_countable_parameters [Countable J]
    (e : J → bSet (Algebra I)) (y : bSet (Algebra I)) {Γ : Algebra I}
    (he : ∀ j, Γ ≤ definable (e j))
    (hy : ∀ σ : Algebra I ≃o Algebra I, σ Γ = Γ →
      (∀ j, Γ ≤ mapName σ (e j) =ᴮ e j) → Γ ≤ mapName σ y =ᴮ y) :
    Γ ≤ definable y := by
  classical
  choose s hs hfix using fun j => definable_has_countable_support (e j) (he j)
  obtain ⟨g, hgc, hg⟩ := exists_countable_support Γ
  let S : Set I := g ∪ ⋃ j, s j
  apply factor_invariant_locally_definable S (hgc.union (Set.countable_iUnion hs)) y
  intro σ hσ
  have hΓ : σ Γ = Γ := hσ ⟨Γ, hg.mono Set.subset_union_left⟩
  refine ⟨hΓ, hy σ hΓ ?_⟩
  intro j
  apply (hfix j σ _).2
  intro b
  exact hσ ⟨b.val, b.property.mono (fun i hi => Or.inr (Set.mem_iUnion.mpr ⟨j, hi⟩))⟩

theorem mapName_familyName_eq (σ : Algebra I ≃o Algebra I)
    (e : J → bSet (Algebra I)) {Γ : Algebra I}
    (he : ∀ j, Γ ≤ mapName σ (e j) =ᴮ e j) :
    Γ ≤ mapName σ (familyName e) =ᴮ familyName e := by
  change Γ ≤ (⨅ i, imp (σ ⊤) (⨆ j, ⊤ ⊓ (mapName σ (e i) =ᴮ e j))) ⊓
    (⨅ j, imp ⊤ (⨆ i, σ ⊤ ⊓ (mapName σ (e i) =ᴮ e j)))
  simp only [map_top, top_inf_eq, imp, compl_top, bot_sup_eq]
  exact le_inf (le_iInf fun i => le_iSup_of_le i (he i))
    (le_iInf fun i => le_iSup_of_le i (he i))

theorem definable_family [Countable J] (e : J → bSet (Algebra I)) {Γ : Algebra I}
    (he : ∀ j, Γ ≤ definable (e j)) : Γ ≤ definable (familyName e) :=
  definable_of_countable_parameters e (familyName e) he
    (fun σ _ h => mapName_familyName_eq σ e h)

theorem hereditary_family [Countable J] (e : J → bSet (Algebra I)) {Γ : Algebra I}
    (he : ∀ j, Γ ≤ hereditary (e j)) : Γ ≤ hereditary (familyName e) := by
  rw [hereditary_recursion]
  refine le_inf (definable_family e (fun j => (he j).trans (hereditary_le_definable _))) ?_
  apply le_iInf; intro z; rw [← _root_.deduction, mem_familyName, inf_iSup_eq]
  apply iSup_le; intro j
  exact (le_inf (inf_le_right.trans_eq bv_eq_symm) (inf_le_left.trans (he j))).trans
    (hereditary_ext (e j) z)

end Scotts.Cohen
end Mod_Scotts_Cohen_CountableDefinability

section Mod_Scotts_Cohen_ProductLocalConjugacy
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Local conjugacy over a retained product factor

A complete presentation of a countable right-coordinate product, fixing its
entire left factor, is locally obtained from the canonical presentation by a
full relative automorphism. The presentation need not be injective. Equality
is proved on the whole product algebra and consequently on arbitrary-rank
names; common smaller product bases can be fixed globally.
-/

namespace Scotts.Cohen.ProductLocalConjugacy

set_option backward.isDefEq.respectTransparency false

open Set bSet Flypitch Flypitch.RegularOpens Scotts.Forcing
open ProductAlgebra ProductRelativeAutomorphisms ProductCoordinateFactors
open scoped Flypitch

variable {X Y β : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [NontrivialCompleteBooleanAlgebra β]

theorem cut_eq_of_factor_agreement
    (f g : CompleteLatticeHom (ProductAlgebra.Algebra X Y) β) (q : β)
    (hleft : ∀ a : RegularOpens X, q ⊓ f (leftHom a) = q ⊓ g (leftHom a))
    (hright : ∀ b : RegularOpens Y, q ⊓ f (rightHom b) = q ⊓ g (rightHom b))
    (c : ProductAlgebra.Algebra X Y) : q ⊓ f c = q ⊓ g c := by
  conv_lhs => rw [eq_iSup_rectangles c]
  conv_rhs => rw [eq_iSup_rectangles c]
  simp only [map_iSup, inf_iSup_eq]
  apply iSup_congr
  intro p
  change q ⊓ f (leftHom p.val.1 ⊓ rightHom p.val.2) =
    q ⊓ g (leftHom p.val.1 ⊓ rightHom p.val.2)
  rw [map_inf, map_inf]
  calc
    q ⊓ (f (leftHom p.val.1) ⊓ f (rightHom p.val.2)) =
        (q ⊓ f (leftHom p.val.1)) ⊓ (q ⊓ f (rightHom p.val.2)) := by ac_rfl
    _ = (q ⊓ g (leftHom p.val.1)) ⊓ (q ⊓ g (rightHom p.val.2)) := by
      rw [hleft, hright]
    _ = q ⊓ (g (leftHom p.val.1) ⊓ g (rightHom p.val.2)) := by ac_rfl

variable {I : Type} [Nonempty X]

theorem fixes_embedding_of_right (σ : leftFixer X (Set I)) (S : Set I)
    (hσ : ∀ b : Scotts.Cohen.Algebra S,
      σ.val (rightHom (coordinateHom S b)) = rightHom (coordinateHom S b))
    (c : ProductAlgebra.Algebra X (Set S)) : σ.val (embedding S c) = embedding S c := by
  have h := cut_eq_of_factor_agreement
    ((CompleteLatticeHom.OrderIso.toCompleteLatticeHom σ.val).comp (embedding S))
    (embedding S) ⊤ (fun a => by
      change ⊤ ⊓ σ.val (embedding S (leftHom a)) = ⊤ ⊓ embedding S (leftHom a)
      simp only [embedding_leftHom, top_inf_eq]
      exact σ.property a) (fun b => by
      change ⊤ ⊓ σ.val (embedding S (rightHom b)) = ⊤ ⊓ embedding S (rightHom b)
      simpa only [embedding_rightHom, top_inf_eq] using hσ b) c
  change ⊤ ⊓ σ.val (embedding S c) = ⊤ ⊓ embedding S c at h
  simpa only [top_inf_eq] using h

variable [Uncountable I]

/-- Local comparison with the canonical product embedding. The automorphism
fixes the whole left factor, and globally fixes every common right value. -/
theorem exists_local_conjugacy {D : Set (RegularOpens X)} (hD : DenseOmegaClosed D)
    (S : Set I) (hS : S.Countable)
    (j : CompleteLatticeHom (ProductAlgebra.Algebra X (Set S)) (ProductAlgebra.Algebra X (Set I)))
    (hj : ∀ a : RegularOpens X, j (leftHom a) = leftHom a)
    (Γ : ProductAlgebra.Algebra X (Set I)) (hΓ : ⊥ < Γ) :
    ∃ (q : ProductAlgebra.Algebra X (Set I)) (σ : leftFixer X (Set I)),
      ⊥ < q ∧ q ≤ Γ ∧
      (∀ b, q ⊓ σ.val (embedding S b) = q ⊓ j b) ∧
      (∀ b : Scotts.Cohen.Algebra S,
        j (rightHom b) = rightHom (coordinateHom S b) →
        σ.val (rightHom (coordinateHom S b)) = rightHom (coordinateHom S b)) := by
  classical
  let : Countable S := hS.to_subtype
  obtain ⟨a, b, ha, hb, hab⟩ := exists_positive_rectangle_below Γ hΓ
  obtain ⟨p, hp⟩ := exists_condition_enumeration (I := S)
  have he (c : Scotts.Cohen.Algebra S) :
      c = ⨆ n : {n : ℕ // (p n).value ≤ c}, (p n.val).value :=
    ProductRelativeReadings.condition_enumeration_join p hp c
  obtain ⟨d, _, hd, hda, k, hk⟩ := exists_local_hom hD (ccc I)
    (fun n => (p n).value) he (j.comp rightHom) a ha
  obtain ⟨T, hT, hkT⟩ := ProductRelativeReadings.completeHom_countable_support
    (fun n => (p n).value) he k
  obtain ⟨c, τ, hc, hcb, hτ, hcommon⟩ := exists_local_embedding_conjugacy
    k (coordinateHom S) (coordinateHom_injective S) T S hT hS hkT
    (fun z => coordinateProjection_preimage_supported S z.val) b hb
  let σ : leftFixer X (Set I) := groundLift τ
  let q : ProductAlgebra.Algebra X (Set I) := rectangle d c
  have hright (z : Scotts.Cohen.Algebra S) :
      q ⊓ σ.val (rightHom (coordinateHom S z)) = q ⊓ j (rightHom z) := by
    change (leftHom d ⊓ rightHom c) ⊓ rightAuto τ (rightHom (coordinateHom S z)) = _
    rw [rightAuto_rightHom]
    calc
      (leftHom d ⊓ rightHom c) ⊓ rightHom (τ (coordinateHom S z)) =
          leftHom d ⊓ rightHom (c ⊓ τ (coordinateHom S z)) := by rw [map_inf]; ac_rfl
      _ = leftHom d ⊓ rightHom (c ⊓ k z) := by rw [hτ z]
      _ = rightHom c ⊓ (leftHom d ⊓ rightHom (k z)) := by rw [map_inf]; ac_rfl
      _ = rightHom c ⊓ (leftHom d ⊓ j (rightHom z)) := by rw [← hk z]; rfl
      _ = q ⊓ j (rightHom z) := by change _ = (leftHom d ⊓ rightHom c) ⊓ _; ac_rfl
  refine ⟨q, σ, (rectangle_pos_iff d c).mpr ⟨hd, hc⟩,
    (inf_le_inf (OrderHomClass.monotone leftHom hda)
      (OrderHomClass.monotone rightHom hcb)).trans hab, ?_, ?_⟩
  · apply cut_eq_of_factor_agreement
      ((CompleteLatticeHom.OrderIso.toCompleteLatticeHom σ.val).comp (embedding S)) j q
    · intro z
      change q ⊓ σ.val (embedding S (leftHom z)) = q ⊓ j (leftHom z)
      rw [embedding_leftHom, σ.property, hj]
    · intro z
      change q ⊓ σ.val (embedding S (rightHom z)) = q ⊓ j (rightHom z)
      simpa only [embedding_rightHom] using hright z
  · intro z hz
    have heq : k z = coordinateHom S z := by
      apply cut_right_injective d hd
      exact (hk z).symm.trans (congrArg (fun w => leftHom d ⊓ w) hz)
    change rightAuto τ (rightHom (coordinateHom S z)) = _
    rw [rightAuto_rightHom, hcommon z heq]

/-- If the presentation agrees with the canonical embedding on a smaller
product base, the local comparison fixes that entire base globally. -/
theorem exists_local_conjugacy_over_subbase {D : Set (RegularOpens X)} (hD : DenseOmegaClosed D)
    {T S : Set I} (hTS : T ⊆ S) (hS : S.Countable)
    (j : CompleteLatticeHom (ProductAlgebra.Algebra X (Set S)) (ProductAlgebra.Algebra X (Set I)))
    (hbase : ∀ a : ProductAlgebra.Algebra X (Set T), j (inclusion hTS a) = embedding T a)
    (Γ : ProductAlgebra.Algebra X (Set I)) (hΓ : ⊥ < Γ) :
    ∃ (q : ProductAlgebra.Algebra X (Set I)) (σ : leftFixer X (Set I)),
      ⊥ < q ∧ q ≤ Γ ∧
      (∀ b, q ⊓ σ.val (embedding S b) = q ⊓ j b) ∧
      (∀ a : ProductAlgebra.Algebra X (Set T), σ.val (embedding T a) = embedding T a) := by
  have hj (a : RegularOpens X) : j (leftHom a) = leftHom a := by
    simpa only [inclusion_leftHom, embedding_leftHom] using hbase (leftHom a)
  obtain ⟨q, σ, hq, hqΓ, hread, hcommon⟩ := exists_local_conjugacy hD S hS j hj Γ hΓ
  refine ⟨q, σ, hq, hqΓ, hread, fixes_embedding_of_right σ T ?_⟩
  intro b
  have heq : coordinateHom S (restrictionHom hTS b) = coordinateHom T b :=
    DFunLike.congr_fun (coordinateHom_comp_restrictionHom hTS) b
  have hb := hbase (rightHom b)
  simp only [inclusion_rightHom, embedding_rightHom] at hb
  have hσ := hcommon (restrictionHom hTS b) (hb.trans (congrArg rightHom heq.symm))
  simpa only [heq] using hσ

end Scotts.Cohen.ProductLocalConjugacy
end Mod_Scotts_Cohen_ProductLocalConjugacy


