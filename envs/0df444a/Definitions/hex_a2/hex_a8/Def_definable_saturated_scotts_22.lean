-- Prove2me | Definitions.hex_a2.hex_a8.Def_definable_saturated_scotts_22
-- name    : definable_saturated_scotts_22
-- status  : Definition
-- author  : @kmehltretter82
-- created : 2026-11-30T03:35:25.236725+00:00
-- url     : https://prove2.me/theorems/a2a8b0b4-581a-54fc-a1c2-a3fe1158592c
-- title:
--   Definable saturated arithmetic: forcing and category library (part 22)
-- statement:
--   Part 22 of the Collapse-Cohen forcing, internal saturated ultrapower, and hereditary category-obstruction development proving the relative consistency of CH with a definable saturated arithmetic isomorphism type having no ordinal-definable copy.
--
--   Includes topologically ordered modules: Scotts.Forcing.InternalFilterExtensions, Scotts.Forcing.PartialUniformizationLocality, Scotts.Forcing.ArithmeticSatisfaction, Scotts.Forcing.RelativeDefinitionUniform, Scotts.Cohen.CosetRichFamilies, Scotts.Cohen.IntertwinerEnvelopes, Scotts.Cohen.CompleteEmbeddingConjugacy, Scotts.Cohen.CohenProductPresentation, ... (11 modules).
--
--   **Formalization Note.** Ported under Apache-2.0 from Elliot Glazer's `definable-saturated` (commit `e683bba9e758323b43dd1d6206ed2f6fc9510f06`), reusing `Def_definable_saturated_arithmetic` and `Def_CH_Cohen_Library10`.
-- source:
--   https://github.com/elliotglazer/definable-saturated/tree/e683bba9e758323b43dd1d6206ed2f6fc9510f06/Scotts

import Definitions.hex_5a.hex_8d.Def_definable_saturated_arithmetic
import Definitions.hex_da.hex_77.Def_definable_saturated_erdos501
import Definitions.hex_d2.hex_c9.Def_definable_saturated_scotts_21
import Mathlib.Algebra.Order.Group.End
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Order
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.PFun
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Countable
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.Logic.Equiv.Set
import Mathlib.Logic.Small.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.ModelTheory.Arithmetic.Presburger.Basic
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
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Topology.Constructions
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.LocallyClosed
import Mathlib.Topology.Sets.Opens

/-!
Ported from Elliot Glazer's Apache-2.0 formalization `definable-saturated`
(commit `e683bba9e758323b43dd1d6206ed2f6fc9510f06`) and `erdos501` / `Flypitch4`
(Jesse Han and Floris van Doorn, Lean 4 port by Ian Klatzco, Apache-2.0).
-/

section Mod_Scotts_Forcing_InternalFilterExtensions
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Adjoining an arbitrary internal subset of omega to an actual Boolean free
filter. Maximality produces explicit finite-bound obstructions to an extension. -/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.InternalFilterExtensions

open InternalFreeFilters
universe u
variable {β : Type u} [NontrivialCompleteBooleanAlgebra β]

private theorem local_iSup {ι : Type*} (f : ι → β) {Γ : β} (hΓ : ⊥ < Γ)
    (h : Γ ≤ ⨆ i, f i) : ∃ i Δ, ⊥ < Δ ∧ Δ ≤ Γ ∧ Δ ≤ f i := by
  obtain ⟨i, hi⟩ := nonzero_inf_of_nonzero_le_supr hΓ h
  exact ⟨i, Γ ⊓ f i, hi, inf_le_left, inf_le_right⟩

theorem maximal_eq {U W : bSet β} {Γ : β} (hmax : Γ ≤ maximal U)
    (hW : Γ ≤ free W) (hUW : Γ ≤ U ⊆ᴮ W) : Γ ≤ U =ᴮ W := by
  have h := hmax.trans (inf_le_right.trans (iInf_le _ W))
  exact (le_inf ((le_inf h hW).trans bv_imp_elim) hUW).trans bv_imp_elim

theorem mem_singleton_eq (x y : bSet β) : x ∈ᴮ ({y} : bSet β) = x =ᴮ y := by
  rw [mem_singleton_bSet, le_antisymm (bot_of_mem_empty (x := x) le_rfl) bot_le, sup_bot_eq]

theorem free_omega_singleton : (⊤ : β) ≤ free ({omega} : bSet β) := by
  apply le_inf
  · rw [subset_unfold']; apply le_iInf; intro a; rw [← deduction, mem_singleton_eq]
    apply mem_powerset_iff.mpr
    exact subset_of_eq inf_le_right
  · apply le_inf
    · unfold upward
      apply le_iInf; intro a; apply le_iInf; intro b
      rw [← deduction, ← deduction, ← deduction]
      simp only [mem_singleton_eq]
      apply subset_ext
      · exact inf_le_left.trans inf_le_right
      · exact subset_trans' (subset_of_eq (bv_symm (inf_le_left.trans (inf_le_left.trans inf_le_right)))) inf_le_right
    · apply le_inf
      · unfold intersectionClosed
        apply le_iInf; intro a; apply le_iInf; intro b; rw [← deduction]
        simp only [mem_singleton_eq]
        apply subset_ext
        · exact subset_trans' binary_inter_subset_left (subset_of_eq (inf_le_right.trans inf_le_left))
        · apply subset_binary_inter_iff.mpr
          constructor
          · exact subset_of_eq (bv_symm (inf_le_right.trans inf_le_left))
          · exact subset_of_eq (bv_symm (inf_le_right.trans inf_le_right))
      · unfold avoidsInitialSegments
        apply le_iInf; intro n; rw [← deduction, mem_singleton_eq]
        apply le_compl_iff_disjoint_left.mpr
        apply disjoint_iff_inf_le.mpr
        exact bot_of_mem_self' (subst_congr_mem_left' inf_le_left (inf_le_right.trans inf_le_right))

/-- A maximal free family is nonempty: its top set belongs to it. -/
theorem omega_mem_of_maximal {U : bSet β} {Γ : β} (hmax : Γ ≤ maximal U) : Γ ≤ omega ∈ᴮ U := by
  have hz : Γ ⊓ (omega ∈ᴮ U)ᶜ ≤ ⊥ := by
    let Δ := Γ ⊓ (omega ∈ᴮ U)ᶜ
    have hf : Δ ≤ free U := inf_le_left.trans (hmax.trans inf_le_left)
    have he : Δ ≤ U =ᴮ ∅ := by
      apply (empty_iff_forall_not_mem).mpr
      apply le_iInf; intro a
      apply le_compl_iff_disjoint_left.mpr
      apply disjoint_iff_inf_le.mpr
      have ha : (a ∈ᴮ U) ⊓ Δ ≤ a ⊆ᴮ omega :=
        mem_powerset_iff.mp (mem_of_mem_subset (inf_le_right.trans (hf.trans inf_le_left)) inf_le_left)
      exact bv_absurd _ (upward_of_free (inf_le_right.trans hf) inf_le_left subset_self ha)
        (inf_le_right.trans inf_le_right)
    have hs : Δ ≤ U ⊆ᴮ ({omega} : bSet β) :=
      bv_rw' he (h_congr := B_ext_subset_left) (H_new := empty_subset)
    have heq := maximal_eq (inf_le_left.trans hmax) (le_top.trans (free_omega_singleton (β := β))) hs
    have hm : Δ ≤ omega ∈ᴮ U := subst_congr_mem_right' (bv_symm heq)
      (by rw [mem_singleton_eq]; exact bv_refl)
    exact bv_absurd _ hm inf_le_right
  calc
    Γ = (Γ ⊓ (omega ∈ᴮ U)) ⊔ (Γ ⊓ (omega ∈ᴮ U)ᶜ) := sup_inf_inf_compl.symm
    _ ≤ omega ∈ᴮ U := sup_le inf_le_right (hz.trans bot_le)

noncomputable def generatedValue (U A b : bSet β) : β :=
  (b ⊆ᴮ omega) ⊓ ⨆ a : bSet β, (a ∈ᴮ U) ⊓ (a ∩ᴮ A ⊆ᴮ b)

theorem generatedValue_ext (U A : bSet β) : B_ext (generatedValue U A) :=
  B_ext_inf B_ext_subset_left (B_ext_iSup (h := fun _ => B_ext_inf B_ext_const B_ext_subset_right))

noncomputable def generated (U A : bSet β) : bSet β :=
  comprehend (generatedValue U A) (bv_powerset omega)

theorem mem_generated (U A b : bSet β) : b ∈ᴮ generated U A = generatedValue U A b := by
  rw [generated, BooleanRelations.mem_comprehend_eq _ (generatedValue_ext U A)]
  have h : b ∈ᴮ bv_powerset omega = b ⊆ᴮ omega :=
    le_antisymm (mem_powerset_iff.mp le_rfl) (mem_powerset_iff.mpr le_rfl)
  rw [h, generatedValue, ← inf_assoc, inf_idem]

theorem generated_intro {U A a b : bSet β} {Γ : β} (hb : Γ ≤ b ⊆ᴮ omega)
    (ha : Γ ≤ a ∈ᴮ U) (hab : Γ ≤ a ∩ᴮ A ⊆ᴮ b) : Γ ≤ b ∈ᴮ generated U A := by
  rw [mem_generated]
  exact le_inf hb (le_iSup_of_le a (le_inf ha hab))

theorem subset_generated {U A : bSet β} {Γ : β} (hf : Γ ≤ free U) : Γ ≤ U ⊆ᴮ generated U A := by
  rw [subset_unfold']; apply le_iInf; intro b; rw [← deduction]
  exact generated_intro
    (mem_powerset_iff.mp (mem_of_mem_subset (inf_le_left.trans (hf.trans inf_le_left)) inf_le_right))
    inf_le_right binary_inter_subset_left

theorem adjoined_mem {U A : bSet β} {Γ : β} (hU : Γ ≤ omega ∈ᴮ U)
    (hA : Γ ≤ A ⊆ᴮ omega) : Γ ≤ A ∈ᴮ generated U A :=
  generated_intro hA hU binary_inter_subset_right

theorem generated_domain (U A : bSet β) : (⊤ : β) ≤ generated U A ⊆ᴮ bv_powerset omega :=
  comprehend_subset _

theorem generated_upward (U A : bSet β) : (⊤ : β) ≤ upward (generated U A) := by
  unfold upward
  apply le_iInf; intro b; apply le_iInf; intro c
  rw [← deduction, ← deduction, ← deduction]
  apply FiniteCheck.le_of_locally_le; intro Γ hΓ hle
  have hb := hle.trans (inf_le_left.trans (inf_le_left.trans inf_le_right))
  rw [mem_generated] at hb
  obtain ⟨a, Δ, hΔ, hΔΓ, ha⟩ := local_iSup _ hΓ (hb.trans inf_le_right)
  exact ⟨Δ, hΔ, hΔΓ, generated_intro
    (hΔΓ.trans (hle.trans (inf_le_left.trans inf_le_right))) (ha.trans inf_le_left)
    (subset_trans' (ha.trans inf_le_right) (hΔΓ.trans (hle.trans inf_le_right)))⟩

theorem inter_generator_subset {a b A c d : bSet β} {Γ : β}
    (hac : Γ ≤ a ∩ᴮ A ⊆ᴮ c) (hbd : Γ ≤ b ∩ᴮ A ⊆ᴮ d) :
    Γ ≤ (a ∩ᴮ b) ∩ᴮ A ⊆ᴮ c ∩ᴮ d := by
  rw [subset_unfold']; apply le_iInf; intro x; rw [← deduction]
  obtain ⟨hab, hA⟩ := mem_binary_inter_iff.mp (show Γ ⊓ (x ∈ᴮ (a ∩ᴮ b) ∩ᴮ A) ≤ x ∈ᴮ (a ∩ᴮ b) ∩ᴮ A from inf_le_right)
  obtain ⟨ha, hb⟩ := mem_binary_inter_iff.mp hab
  exact mem_binary_inter_iff.mpr
    ⟨mem_of_mem_subset (inf_le_left.trans hac) (mem_binary_inter_iff.mpr ⟨ha, hA⟩),
      mem_of_mem_subset (inf_le_left.trans hbd) (mem_binary_inter_iff.mpr ⟨hb, hA⟩)⟩

theorem generated_intersection {U A : bSet β} {Γ : β} (hf : Γ ≤ free U) :
    Γ ≤ intersectionClosed (generated U A) := by
  unfold intersectionClosed
  apply le_iInf; intro b; apply le_iInf; intro c; rw [← deduction]
  apply FiniteCheck.le_of_locally_le; intro Δ hΔ hle
  have hb := hle.trans (inf_le_right.trans inf_le_left)
  have hc := hle.trans (inf_le_right.trans inf_le_right)
  rw [mem_generated] at hb hc
  obtain ⟨a, Θ, hΘ, hΘΔ, ha⟩ := local_iSup _ hΔ (hb.trans inf_le_right)
  obtain ⟨a', Λ, hΛ, hΛΘ, ha'⟩ := local_iSup _ hΘ (hΘΔ.trans (hc.trans inf_le_right))
  exact ⟨Λ, hΛ, hΛΘ.trans hΘΔ, generated_intro
    (subset_trans' binary_inter_subset_left (hΛΘ.trans (hΘΔ.trans (hb.trans inf_le_left))))
    (intersection_of_free (hΛΘ.trans (hΘΔ.trans (hle.trans (inf_le_left.trans hf))))
      (hΛΘ.trans (ha.trans inf_le_left)) (ha'.trans inf_le_left))
    (inter_generator_subset (hΛΘ.trans (ha.trans inf_le_right)) (ha'.trans inf_le_right))⟩

theorem generated_free {U A : bSet β} {Γ : β} (hf : Γ ≤ free U)
    (havoid : Γ ≤ avoidsInitialSegments (generated U A)) : Γ ≤ free (generated U A) :=
  le_inf (le_top.trans (generated_domain U A))
    (le_inf (le_top.trans (generated_upward U A)) (le_inf (generated_intersection hf) havoid))

/-- If adjoining A to a maximal free filter fails to add A, an old filter member
meets A only inside a finite initial segment. The witnesses are genuine names. -/
theorem obstruction {U A : bSet β} {Γ : β} (hmax : Γ ≤ maximal U) (hA : Γ ≤ A ⊆ᴮ omega) :
    Γ ⊓ (A ∈ᴮ U)ᶜ ≤ ⨆ n : bSet β, (n ∈ᴮ omega) ⊓
      ⨆ a : bSet β, (a ∈ᴮ U) ⊓ (a ∩ᴮ A ⊆ᴮ n) := by
  have hbad : Γ ⊓ (A ∈ᴮ U)ᶜ ≤ (avoidsInitialSegments (generated U A))ᶜ := by
    apply le_compl_iff_disjoint_left.mpr
    apply disjoint_iff_inf_le.mpr
    have hm : avoidsInitialSegments (generated U A) ⊓ (Γ ⊓ (A ∈ᴮ U)ᶜ) ≤ maximal U :=
      inf_le_right.trans (inf_le_left.trans hmax)
    have hnew := generated_free (hm.trans inf_le_left) inf_le_left
    have he := maximal_eq hm hnew (subset_generated (hm.trans inf_le_left))
    have ha := adjoined_mem (omega_mem_of_maximal hm)
      (inf_le_right.trans (inf_le_left.trans hA))
    exact bv_absurd _ (subst_congr_mem_right' (bv_symm he) ha) (inf_le_right.trans inf_le_right)
  have he : (avoidsInitialSegments (generated U A))ᶜ =
      ⨆ n : bSet β, (n ∈ᴮ omega) ⊓ (n ∈ᴮ generated U A) := by
    simp only [avoidsInitialSegments, imp, compl_iInf, compl_sup, compl_compl]
  apply hbad.trans
  rw [he]
  apply iSup_le; intro n; apply le_iSup_of_le n
  rw [mem_generated]
  exact le_inf inf_le_left (inf_le_right.trans inf_le_right)

end Scotts.Forcing.InternalFilterExtensions
end Mod_Scotts_Forcing_InternalFilterExtensions

section Mod_Scotts_Forcing_PartialUniformizationLocality
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Locality of the actual first-active uniformization graph

Boolean equality of the recipes on an arbitrary condition propagates through
availability, the first-active rule, and the actual set graph. Consequently
conditional recipe covariance and local invariance of the bounding relation
give local invariance of the graph. These are actual Boolean calculations;
no global recipe invariance or external choice of witnesses is assumed.
-/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.PartialUniformizationLocality

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

private theorem cut_inf {Γ a a' b b' : β}
    (ha : Γ ⊓ a = Γ ⊓ a') (hb : Γ ⊓ b = Γ ⊓ b') :
    Γ ⊓ (a ⊓ b) = Γ ⊓ (a' ⊓ b') := by
  calc
    Γ ⊓ (a ⊓ b) = (Γ ⊓ a) ⊓ b := (inf_assoc _ _ _).symm
    _ = (Γ ⊓ a') ⊓ b := congrArg (· ⊓ b) ha
    _ = a' ⊓ (Γ ⊓ b) := by ac_rfl
    _ = a' ⊓ (Γ ⊓ b') := congrArg (a' ⊓ ·) hb
    _ = Γ ⊓ (a' ⊓ b') := by ac_rfl

private theorem cut_compl {Γ a b : β} (h : Γ ⊓ a = Γ ⊓ b) :
    Γ ⊓ aᶜ = Γ ⊓ bᶜ := by
  calc
    Γ ⊓ aᶜ = Γ ⊓ (Γ ⊓ a)ᶜ := by
      simp only [compl_inf, inf_sup_left, inf_compl_eq_bot, bot_sup_eq]
    _ = Γ ⊓ (Γ ⊓ b)ᶜ := congrArg (fun c => Γ ⊓ cᶜ) h
    _ = Γ ⊓ bᶜ := by
      simp only [compl_inf, inf_sup_left, inf_compl_eq_bot, bot_sup_eq]

private theorem cut_iSup {ι : Sort*} {Γ : β} (f g : ι → β)
    (h : ∀ i, Γ ⊓ f i = Γ ⊓ g i) : Γ ⊓ (⨆ i, f i) = Γ ⊓ (⨆ i, g i) := by
  simp only [inf_iSup_eq]
  exact iSup_congr h

private theorem cut_iInf {ι : Sort*} {Γ : β} (f g : ι → β)
    (h : ∀ i, Γ ⊓ f i = Γ ⊓ g i) : Γ ⊓ (⨅ i, f i) = Γ ⊓ (⨅ i, g i) := by
  apply le_antisymm
  · apply le_inf inf_le_left
    apply le_iInf; intro i
    exact ((le_inf inf_le_left (inf_le_right.trans (iInf_le _ i))).trans_eq (h i)).trans inf_le_right
  · apply le_inf inf_le_left
    apply le_iInf; intro i
    exact ((le_inf inf_le_left (inf_le_right.trans (iInf_le _ i))).trans_eq (h i).symm).trans inf_le_right

private theorem cut_ext {F : bSet β → β} (hF : B_ext F) {x y : bSet β} {Γ : β}
    (he : Γ ≤ x =ᴮ y) : Γ ⊓ F x = Γ ⊓ F y :=
  le_antisymm (le_inf inf_le_left
    ((le_inf (inf_le_left.trans he) inf_le_right).trans (hF x y)))
    (le_inf inf_le_left
      ((le_inf (bv_symm (inf_le_left.trans he)) inf_le_right).trans (hF y x)))

private theorem name_eq_of_mem_cut (A B : bSet β) {Γ : β}
    (h : ∀ z : bSet β, Γ ⊓ (z ∈ᴮ A) = Γ ⊓ (z ∈ᴮ B)) : Γ ≤ A =ᴮ B := by
  apply le_trans _ (bSet_axiom_of_extensionality A B)
  apply le_iInf; intro z
  change Γ ≤ imp (z ∈ᴮ A) (z ∈ᴮ B) ⊓ imp (z ∈ᴮ B) (z ∈ᴮ A)
  exact le_inf (_root_.deduction.mp ((h z).le.trans inf_le_right))
    (_root_.deduction.mp ((h z).symm.le.trans inf_le_right))

theorem firstActive_congr_below (a b : ℕ → β) {Γ : β}
    (h : ∀ n, Γ ⊓ a n = Γ ⊓ b n) (n : ℕ) :
    Γ ⊓ FirstActive.value a n = Γ ⊓ FirstActive.value b n := by
  unfold FirstActive.value
  exact cut_inf (h n) (cut_iInf _ _ (fun i : Fin n => cut_compl (h i.val)))

theorem available_congr_below (W W' : ℕ → bSet β → bSet β → β) {Γ : β}
    (hW : ∀ n x y, Γ ⊓ W n x y = Γ ⊓ W' n x y) (n : ℕ) (x : bSet β) :
    Γ ⊓ FirstWitness.available W n x = Γ ⊓ FirstWitness.available W' n x :=
  cut_iSup _ _ (fun y => hW n x y)

theorem selected_congr_below (W W' : ℕ → bSet β → bSet β → β) {Γ : β}
    (hW : ∀ n x y, Γ ⊓ W n x y = Γ ⊓ W' n x y) (x y : bSet β) :
    Γ ⊓ FirstWitness.selected W x y = Γ ⊓ FirstWitness.selected W' x y := by
  unfold FirstWitness.selected
  apply cut_iSup
  intro n
  exact cut_inf (firstActive_congr_below _ _
    (fun m => available_congr_below W W' hW m x) n) (hW n x y)

theorem available_covariance_below (σ : β ≃o β)
    (W : ℕ → bSet β → bSet β → β) {Γ : β}
    (hW : ∀ n x y, Γ ⊓ W n (mapName σ x) (mapName σ y) = Γ ⊓ σ (W n x y))
    (n : ℕ) (x : bSet β) :
    Γ ⊓ FirstWitness.available W n (mapName σ x) = Γ ⊓ σ (FirstWitness.available W n x) := by
  unfold FirstWitness.available
  rw [← (nameEquiv σ).iSup_comp, OrderIso.map_iSup]
  exact cut_iSup _ _ (fun y => hW n x y)

theorem selected_covariance_below (σ : β ≃o β)
    (W : ℕ → bSet β → bSet β → β) {Γ : β}
    (hW : ∀ n x y, Γ ⊓ W n (mapName σ x) (mapName σ y) = Γ ⊓ σ (W n x y))
    (x y : bSet β) :
    Γ ⊓ FirstWitness.selected W (mapName σ x) (mapName σ y) =
      Γ ⊓ σ (FirstWitness.selected W x y) := by
  unfold FirstWitness.selected
  rw [OrderIso.map_iSup]
  apply cut_iSup
  intro n
  rw [map_inf]
  apply cut_inf _ (hW n x y)
  have h := firstActive_congr_below (fun m => FirstWitness.available W m (mapName σ x))
    (σ ∘ fun m => FirstWitness.available W m x)
    (fun m => available_covariance_below σ W hW m x) n
  simpa only [FirstActive.map_value] using h

theorem predicate_congr_below (W W' : ℕ → bSet β → bSet β → β) {Γ : β}
    (hW : ∀ n x y, Γ ⊓ W n x y = Γ ⊓ W' n x y) (x y : bSet β) :
    Γ ⊓ PartialUniformizationGraph.predicate W x y =
      Γ ⊓ PartialUniformizationGraph.predicate W' x y :=
  cut_inf rfl (selected_congr_below W W' hW x y)

theorem predicate_covariance_below (σ : β ≃o β)
    (W : ℕ → bSet β → bSet β → β) {Γ : β}
    (hW : ∀ n x y, Γ ⊓ W n (mapName σ x) (mapName σ y) = Γ ⊓ σ (W n x y))
    (x y : bSet β) :
    Γ ⊓ PartialUniformizationGraph.predicate W (mapName σ x) (mapName σ y) =
      Γ ⊓ σ (PartialUniformizationGraph.predicate W x y) := by
  unfold PartialUniformizationGraph.predicate
  rw [← mapName_omega σ, mapName_subset, mapName_omega, map_inf]
  exact cut_inf rfl (selected_covariance_below σ W hW x y)

theorem graphPredicate_congr_below (W W' : ℕ → bSet β → bSet β → β) {Γ : β}
    (hW : ∀ n x y, Γ ⊓ W n x y = Γ ⊓ W' n x y) (z : bSet β) :
    Γ ⊓ BooleanRelations.graphPredicate (PartialUniformizationGraph.predicate W) z =
      Γ ⊓ BooleanRelations.graphPredicate (PartialUniformizationGraph.predicate W') z := by
  unfold BooleanRelations.graphPredicate
  apply cut_iSup
  intro x
  apply cut_iSup
  intro y
  exact cut_inf rfl (predicate_congr_below W W' hW x y)

theorem graphPredicate_covariance_below (σ : β ≃o β)
    (W : ℕ → bSet β → bSet β → β) {Γ : β}
    (hW : ∀ n x y, Γ ⊓ W n (mapName σ x) (mapName σ y) = Γ ⊓ σ (W n x y))
    (z : bSet β) :
    Γ ⊓ BooleanRelations.graphPredicate (PartialUniformizationGraph.predicate W) (mapName σ z) =
      Γ ⊓ σ (BooleanRelations.graphPredicate (PartialUniformizationGraph.predicate W) z) := by
  unfold BooleanRelations.graphPredicate
  rw [← (nameEquiv σ).iSup_comp, OrderIso.map_iSup]
  apply cut_iSup
  intro x
  rw [← (nameEquiv σ).iSup_comp, OrderIso.map_iSup]
  apply cut_iSup
  intro y
  change Γ ⊓ ((mapName σ z =ᴮ pair (mapName σ x) (mapName σ y)) ⊓
    PartialUniformizationGraph.predicate W (mapName σ x) (mapName σ y)) = _
  rw [← Expanded.mapName_pair, mapName_bv_eq, map_inf]
  exact cut_inf rfl (predicate_covariance_below σ W hW x y)

theorem graph_congr_below (R R' : bSet β) (W W' : ℕ → bSet β → bSet β → β) {Γ : β}
    (hR : Γ ≤ R =ᴮ R') (hW : ∀ n x y, Γ ⊓ W n x y = Γ ⊓ W' n x y) :
    Γ ≤ PartialUniformizationGraph.graph R W =ᴮ PartialUniformizationGraph.graph R' W' := by
  apply name_eq_of_mem_cut
  intro z
  simp only [PartialUniformizationGraph.graph,
    BooleanRelations.mem_comprehend_eq _ (BooleanRelations.graphPredicate_ext _)]
  exact cut_inf (cut_ext (B_ext_mem_right (x := z)) hR)
    (graphPredicate_congr_below W W' hW z)

/-- Local relation invariance and the exact conditional recipe covariance
already imply the result; once supplied, these cut hypotheses do not require
an additional assumption that the automorphism fixes the condition itself. -/
theorem graph_fixed_below (σ : β ≃o β) (R : bSet β)
    (W : ℕ → bSet β → bSet β → β) {Γ : β}
    (hR : Γ ≤ mapName σ R =ᴮ R)
    (hW : ∀ n x y, Γ ⊓ W n (mapName σ x) (mapName σ y) = Γ ⊓ σ (W n x y)) :
    Γ ≤ mapName σ (PartialUniformizationGraph.graph R W) =ᴮ
      PartialUniformizationGraph.graph R W := by
  have hm (z : bSet β) : Γ ⊓ (mapName σ z ∈ᴮ PartialUniformizationGraph.graph R W) =
      Γ ⊓ σ (z ∈ᴮ PartialUniformizationGraph.graph R W) := by
    have hr := cut_ext (B_ext_mem_right (x := mapName σ z)) (bv_symm hR)
    rw [mapName_mem] at hr
    simp only [PartialUniformizationGraph.graph,
      BooleanRelations.mem_comprehend_eq _ (BooleanRelations.graphPredicate_ext _), map_inf]
    exact cut_inf hr (graphPredicate_covariance_below σ W hW z)
  apply name_eq_of_mem_cut
  intro z
  obtain ⟨w, rfl⟩ := (nameEquiv σ).surjective z
  change Γ ⊓ (mapName σ w ∈ᴮ mapName σ (PartialUniformizationGraph.graph R W)) =
    Γ ⊓ (mapName σ w ∈ᴮ PartialUniformizationGraph.graph R W)
  rw [mapName_mem]
  exact (hm w).symm

end Scotts.Forcing.PartialUniformizationLocality
end Mod_Scotts_Forcing_PartialUniformizationLocality

section Mod_Scotts_Forcing_ArithmeticSatisfaction
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Recursive arithmetic truth in checked structures. The recursion uses actual
Boolean graph membership and quantification over all names in the domain.
Its identification with the literal certificate predicate is a separate bridge. -/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.ArithmeticSatisfaction

open ArithmeticCheckSets ArithmeticOperations FiniteCheck
open Scotts.Arithmetic.SyntaxTrees

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

theorem triple_name (x y z : ZFSet.{0}) :
    (⊤ : β) ≤ triple (name x) (name y) (name z) =ᴮ
      name (Scotts.Arithmetic.SetCodes.triple x y z) :=
  bv_trans (pair_congr (name_pair x y) bv_refl) (name_pair (ZFSet.pair x y) z)

/-- A checked genuine operation graph gives its exact value, including for a mixed output name. -/
theorem checked_operation {D f : ZFSet.{0}} (hf : Scotts.Arithmetic.SetCodes.BinaryOperation D f)
    (x y : D) (z : bSet β) :
    triple (name x.val) (name y.val) z ∈ᴮ name f = z =ᴮ name (hf.eval x y).val := by
  apply le_antisymm
  · apply le_of_locally_le
    intro Γ hΓ hle
    obtain ⟨a, Δ, hΔ, hΔΓ, ha⟩ := exists_local_name f
      (triple (name x.val) (name y.val) z) hΓ hle
    obtain ⟨u, hu, v, hv, w, hw, he⟩ := hf.2 a.val a.property
    have heq : Δ ≤ triple (name x.val) (name y.val) z =ᴮ triple (name u) (name v) (name w) := by
      rw [he] at ha
      exact bv_trans ha (le_top.trans (bv_symm (triple_name u v w)))
    have hxu : x.val = u := name_eq_reflect hΔ
      (heq.trans (eq_of_eq_pair_left.trans eq_of_eq_pair_left))
    have hyv : y.val = v := name_eq_reflect hΔ
      (heq.trans (eq_of_eq_pair_left.trans eq_of_eq_pair_right))
    have hmem : Scotts.Arithmetic.SetCodes.triple x.val y.val w ∈ f := by
      rw [hxu, hyv, ← he]
      exact a.property
    have hwv := (hf.graph_iff x y w).mp hmem
    refine ⟨Δ, hΔ, hΔΓ, ?_⟩
    rw [← hwv]
    exact heq.trans eq_of_eq_pair_right
  · have hmem : (⊤ : β) ≤ triple (name x.val) (name y.val) (name (hf.eval x y).val) ∈ᴮ name f :=
      subst_congr_mem_left' (bv_symm (triple_name _ _ _)) (name_mem_of_mem (hf.eval_mem x y))
    exact subst_congr_mem_left' (pair_congr bv_refl (bv_symm le_rfl)) (le_top.trans hmem)

noncomputable def termValue (c : Scotts.Arithmetic.SetCodes.Code.{0}) :
    TermTree → {n : ℕ} → (Fin n → bSet β) → bSet β → β
  | .var i, n, v, z => if hi : i < n then z =ᴮ v ⟨i, hi⟩ else z =ᴮ name c.zero
  | .zero, _, _, z => z =ᴮ name c.zero
  | .one, _, _, z => z =ᴮ name c.one
  | .add t s, _, v, z => ⨆ x : bSet β, (x ∈ᴮ name c.domain) ⊓
      ⨆ y : bSet β, (y ∈ᴮ name c.domain) ⊓
        (termValue c t v x ⊓ (termValue c s v y ⊓ (triple x y z ∈ᴮ name c.add)))
  | .mul t s, _, v, z => ⨆ x : bSet β, (x ∈ᴮ name c.domain) ⊓
      ⨆ y : bSet β, (y ∈ᴮ name c.domain) ⊓
        (termValue c t v x ⊓ (termValue c s v y ⊓ (triple x y z ∈ᴮ name c.mul)))

noncomputable def formulaTruth (c : Scotts.Arithmetic.SetCodes.Code.{0}) :
    FormulaTree → {n : ℕ} → (Fin n → bSet β) → β
  | .falsum, _, _ => ⊥
  | .equal t s, _, v => ⨆ z : bSet β, (z ∈ᴮ name c.domain) ⊓
      (termValue c t v z ⊓ termValue c s v z)
  | .imp p q, _, v => imp (formulaTruth c p v) (formulaTruth c q v)
  | .all p, _, v => ⨅ x : bSet β, imp (x ∈ᴮ name c.domain) (formulaTruth c p (Fin.snoc v x))

private theorem equality_restricted {Γ : β} {x y z : bSet β} (h : Γ ≤ x =ᴮ y) :
    Γ ⊓ (z =ᴮ x) = Γ ⊓ (z =ᴮ y) := by
  apply le_antisymm
  · exact le_inf inf_le_left (bv_trans inf_le_right (inf_le_left.trans h))
  · exact le_inf inf_le_left (bv_trans inf_le_right (bv_symm (inf_le_left.trans h)))

private theorem binary_restricted {D f : ZFSet.{0}}
    (hf : Scotts.Arithmetic.SetCodes.BinaryOperation D f) (a b : D)
    (P Q : bSet β → β) {Γ : β}
    (hP : ∀ x, Γ ⊓ P x = Γ ⊓ (x =ᴮ name a.val))
    (hQ : ∀ y, Γ ⊓ Q y = Γ ⊓ (y =ᴮ name b.val)) (z : bSet β) :
    Γ ⊓ (⨆ x : bSet β, (x ∈ᴮ name D) ⊓ ⨆ y : bSet β, (y ∈ᴮ name D) ⊓
      (P x ⊓ (Q y ⊓ (triple x y z ∈ᴮ name f)))) = Γ ⊓ (z =ᴮ name (hf.eval a b).val) := by
  apply le_antisymm
  · rw [inf_iSup_eq]
    apply iSup_le; intro x
    rw [← inf_assoc, inf_iSup_eq]
    apply iSup_le; intro y
    apply le_inf (inf_le_left.trans inf_le_left)
    have hΓ : Γ ⊓ (x ∈ᴮ name D) ⊓ ((y ∈ᴮ name D) ⊓ (P x ⊓ (Q y ⊓ (triple x y z ∈ᴮ name f)))) ≤ Γ :=
      inf_le_left.trans inf_le_left
    have hx := ((le_inf hΓ (inf_le_right.trans (inf_le_right.trans inf_le_left))).trans_eq (hP x)).trans inf_le_right
    have hy := ((le_inf hΓ (inf_le_right.trans (inf_le_right.trans (inf_le_right.trans inf_le_left)))).trans_eq (hQ y)).trans inf_le_right
    exact (subst_congr_mem_left' (pair_congr (pair_congr hx hy) bv_refl)
      (inf_le_right.trans (inf_le_right.trans (inf_le_right.trans inf_le_right)))).trans_eq
        (checked_operation hf a b z)
  · apply le_inf inf_le_left
    apply le_iSup_of_le (name a.val)
    apply le_inf (le_top.trans (name_mem_of_mem a.property))
    apply le_iSup_of_le (name b.val)
    apply le_inf (le_top.trans (name_mem_of_mem b.property))
    apply le_inf
    · exact ((le_inf inf_le_left bv_refl).trans_eq (hP (name a.val)).symm).trans inf_le_right
    · apply le_inf
      · exact ((le_inf inf_le_left bv_refl).trans_eq (hQ (name b.val)).symm).trans inf_le_right
      · exact inf_le_right.trans_eq (checked_operation hf a b z).symm

/-- Term evaluation is exact below any condition deciding the finite input tuple. -/
theorem termValue_ground (c : Scotts.Arithmetic.SetCodes.Code.{0}) (t : TermTree) :
    ∀ {n : ℕ} (v : Fin n → bSet β) (w : Fin n → c.domain) (Γ : β),
      (∀ i, Γ ≤ v i =ᴮ name (w i).val) → ∀ z,
      Γ ⊓ termValue c t v z = Γ ⊓ (z =ᴮ name (t.eval c w).val) := by
  induction t with
  | var i =>
    intro n v w Γ h z
    by_cases hi : i < n
    · simp only [termValue, TermTree.eval, dif_pos hi]
      exact equality_restricted (h ⟨i, hi⟩)
    · simp only [termValue, TermTree.eval, dif_neg hi]
      rfl
  | zero => intros; rfl
  | one => intros; rfl
  | add t s iht ihs =>
    intro n v w Γ h z
    exact binary_restricted c.valid.2.2.1 (t.eval c w) (s.eval c w)
      (termValue c t v) (termValue c s v) (iht v w Γ h) (ihs v w Γ h) z
  | mul t s iht ihs =>
    intro n v w Γ h z
    exact binary_restricted c.valid.2.2.2 (t.eval c w) (s.eval c w)
      (termValue c t v) (termValue c s v) (iht v w Γ h) (ihs v w Γ h) z

private theorem equal_restricted {D : ZFSet.{0}} (a b : D)
    (P Q : bSet β → β) {Γ : β}
    (hP : ∀ z, Γ ⊓ P z = Γ ⊓ (z =ᴮ name a.val))
    (hQ : ∀ z, Γ ⊓ Q z = Γ ⊓ (z =ᴮ name b.val)) :
    Γ ⊓ (⨆ z : bSet β, (z ∈ᴮ name D) ⊓ (P z ⊓ Q z)) = Γ ⊓ truth (a = b) := by
  have he : (name a.val : bSet β) =ᴮ name b.val = truth (a = b) :=
    (name_eq _ _).trans (truth_iff Subtype.ext_iff.symm)
  rw [← he]
  apply le_antisymm
  · rw [inf_iSup_eq]
    apply iSup_le; intro z
    apply le_inf inf_le_left
    have ha : Γ ⊓ ((z ∈ᴮ name D) ⊓ (P z ⊓ Q z)) ≤ z =ᴮ name a.val :=
      ((le_inf inf_le_left (inf_le_right.trans (inf_le_right.trans inf_le_left))).trans_eq (hP z)).trans inf_le_right
    have hb : Γ ⊓ ((z ∈ᴮ name D) ⊓ (P z ⊓ Q z)) ≤ z =ᴮ name b.val :=
      ((le_inf inf_le_left (inf_le_right.trans (inf_le_right.trans inf_le_right))).trans_eq (hQ z)).trans inf_le_right
    exact bv_trans (bv_symm ha) hb
  · apply le_inf inf_le_left
    apply le_iSup_of_le (name a.val)
    apply le_inf (le_top.trans (name_mem_of_mem a.property))
    apply le_inf
    · exact ((le_inf inf_le_left bv_refl).trans_eq (hP (name a.val)).symm).trans inf_le_right
    · exact (le_rfl.trans_eq (hQ (name a.val)).symm).trans inf_le_right

private theorem restricted_imp_le {Γ a a' b b' : β}
    (ha : Γ ⊓ a = Γ ⊓ a') (hb : Γ ⊓ b = Γ ⊓ b') :
    Γ ⊓ imp a b ≤ Γ ⊓ imp a' b' := by
  apply le_inf inf_le_left
  rw [← deduction]
  have hΓ : Γ ⊓ imp a b ⊓ a' ≤ Γ := inf_le_left.trans inf_le_left
  have ha' : Γ ⊓ imp a b ⊓ a' ≤ a :=
    ((le_inf hΓ inf_le_right).trans_eq ha.symm).trans inf_le_right
  have hb₀ : Γ ⊓ imp a b ⊓ a' ≤ b :=
    (le_inf (inf_le_left.trans inf_le_right) ha').trans bv_imp_elim
  exact ((le_inf hΓ hb₀).trans_eq hb).trans inf_le_right

private theorem restricted_imp_congr {Γ a a' b b' : β}
    (ha : Γ ⊓ a = Γ ⊓ a') (hb : Γ ⊓ b = Γ ⊓ b') :
    Γ ⊓ imp a b = Γ ⊓ imp a' b' :=
  le_antisymm (restricted_imp_le ha hb) (restricted_imp_le ha.symm hb.symm)

/-- Full arithmetic truth over a checked domain agrees locally with genuine
ground truth. The universal case includes every mixed name belonging to the domain. -/
theorem formulaTruth_ground (c : Scotts.Arithmetic.SetCodes.Code.{0}) (p : FormulaTree) :
    ∀ {n : ℕ} (v : Fin n → bSet β) (w : Fin n → c.domain) (Γ : β),
      (∀ i, Γ ≤ v i =ᴮ name (w i).val) →
      Γ ⊓ formulaTruth c p v = Γ ⊓ truth (p.Realize c w) := by
  classical
  induction p with
  | falsum => intros; simp only [formulaTruth, FormulaTree.Realize, truth_false]
  | equal t s =>
    intro n v w Γ h
    exact equal_restricted (t.eval c w) (s.eval c w) (termValue c t v) (termValue c s v)
      (termValue_ground c t v w Γ h) (termValue_ground c s v w Γ h)
  | imp p q ihp ihq =>
    intro n v w Γ h
    exact (restricted_imp_congr (ihp v w Γ h) (ihq v w Γ h)).trans
      (congrArg (fun b => Γ ⊓ b) (truth_imp (p.Realize c w) (q.Realize c w)).symm)
  | all p ih =>
    intro n v w Γ h
    by_cases hall : ∀ a : c.domain, p.Realize c (Fin.snoc w a)
    · have hr : truth (β := β) ((FormulaTree.all p).Realize c w) = ⊤ := by
        change truth (∀ a : c.domain, p.Realize c (Fin.snoc w a)) = ⊤
        simp [truth, hall]
      rw [hr, inf_top_eq]
      apply le_antisymm inf_le_left
      apply le_inf le_rfl
      apply le_iInf; intro x; rw [← deduction]
      apply le_of_locally_le
      intro Δ hΔ hle
      obtain ⟨a, Θ, hΘ, hΘΔ, ha⟩ := exists_local_name c.domain x hΔ (hle.trans inf_le_right)
      have hv : ∀ i, Θ ≤ (Fin.snoc v x : Fin (n + 1) → bSet β) i =ᴮ name ((Fin.snoc w a : Fin (n + 1) → c.domain) i).val := by
        intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simpa only [Fin.snoc_last] using ha
        · simpa only [Fin.snoc_castSucc] using hΘΔ.trans (hle.trans (inf_le_left.trans (h j)))
      have ht := ih (Fin.snoc v x) (Fin.snoc w a) Θ hv
      have ht' : Θ ⊓ formulaTruth c p (Fin.snoc v x) = Θ := by
        simpa only [truth, if_pos (hall a), inf_top_eq] using ht
      exact ⟨Θ, hΘ, hΘΔ, ht'.ge.trans inf_le_right⟩
    · obtain ⟨a, ha⟩ := not_forall.mp hall
      have hr : truth (β := β) ((FormulaTree.all p).Realize c w) = ⊥ := by
        change (if (∀ a : c.domain, p.Realize c (Fin.snoc w a)) then (⊤ : β) else ⊥) = ⊥
        exact if_neg hall
      rw [hr, inf_bot_eq]
      apply le_antisymm _ bot_le
      have hx : Γ ⊓ formulaTruth c (.all p) v ≤ formulaTruth c p (Fin.snoc v (name a.val)) :=
        (le_inf (inf_le_right.trans (iInf_le _ (name a.val)))
          (le_top.trans (name_mem_of_mem a.property))).trans bv_imp_elim
      have hv : ∀ i, Γ ≤ (Fin.snoc v (name a.val) : Fin (n + 1) → bSet β) i =ᴮ
          name ((Fin.snoc w a : Fin (n + 1) → c.domain) i).val := by
        intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simpa only [Fin.snoc_last] using (show Γ ≤ name a.val =ᴮ name a.val from bv_refl)
        · simpa only [Fin.snoc_castSucc] using h j
      have ht := ih (Fin.snoc v (name a.val)) (Fin.snoc w a) Γ hv
      have ht' : Γ ⊓ formulaTruth c p (Fin.snoc v (name a.val)) = ⊥ := by
        simpa only [truth, if_neg ha, inf_bot_eq] using ht
      exact (le_inf inf_le_left hx).trans_eq ht'

theorem formulaTruth_check (c : Scotts.Arithmetic.SetCodes.Code.{0}) (p : FormulaTree)
    {n : ℕ} (v : Fin n → c.domain) :
    formulaTruth (β := β) c p (fun i => name (v i).val) = truth (p.Realize c v) := by
  simpa only [top_inf_eq] using formulaTruth_ground (β := β) c p
    (fun i => name (v i).val) v ⊤ (fun _ => bv_refl)

/-- Internally given finite assignments are locally actual ground tuples, with their
full arithmetic truth computed by the preceding theorem. -/
theorem exists_local_formulaTruth (c : Scotts.Arithmetic.SetCodes.Code.{0}) (p : FormulaTree)
    {n : ℕ} (v : Fin n → bSet β) {Γ : β} (hΓ : ⊥ < Γ)
    (hv : ∀ i, Γ ≤ v i ∈ᴮ name c.domain) :
    ∃ (w : Fin n → c.domain) (Δ : β), ⊥ < Δ ∧ Δ ≤ Γ ∧
      (∀ i, Δ ≤ v i =ᴮ name (w i).val) ∧
      Δ ⊓ formulaTruth c p v = Δ ⊓ truth (p.Realize c w) := by
  obtain ⟨w, Δ, hΔ, hΔΓ, hw⟩ := exists_local_tuple c.domain v hΓ hv
  exact ⟨w, Δ, hΔ, hΔΓ, hw, formulaTruth_ground c p v w Δ hw⟩

end Scotts.Forcing.ArithmeticSatisfaction
end Mod_Scotts_Forcing_ArithmeticSatisfaction

section Mod_Scotts_Forcing_RelativeDefinitionUniform
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# An internally uniform search for relative definitions

Formula codes, tuple lengths, assignment graphs, and satisfaction certificates
are all quantified by genuine first-order formulas. Ground parameters are drawn
from an explicit check catalogue; the catalogue reduction is proved below.
-/

open Fol bSet Lattice Erdos501.FOL
open scoped Flypitch

namespace Scotts.Forcing.RelativeDefinitionUniform

open SyntaxGrounding AssignmentLocalization RelativeDefinitionCatalogue
open RelativeDefinitionCodes Scotts.SetTheory.FormulaTrees

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

def relativeUniqueFormula : bounded_formula L_ZFC 6 :=
  Expanded.uniqueDefinitionFormula
    (BoundedDefinitions.boundedPredicateFormula relativeBodyFormula (4 : Fin 5))

noncomputable def relativeUniqueValue (A c N g r x : bSet β) : β :=
  ((x ∈ᴮ A) ⊓ relativeBodyValue A c N g r x) ⊓
    ⨅ y : bSet β, imp ((y ∈ᴮ A) ⊓ relativeBodyValue A c N g r y) (y =ᴮ x)

theorem relativeUniqueFormula_realize (A c N g r x : bSet β) :
    boolean_realize_bounded_formula (S := V β) (parameters A c N g r x)
      relativeUniqueFormula .nil = relativeUniqueValue A c N g r x := by
  let p : DVec (bSet β) 5 := .cons r (.cons g (.cons N (.cons c (.cons A .nil))))
  have hv (y : bSet β) : Expanded.definitionValue
      (BoundedDefinitions.boundedPredicateFormula relativeBodyFormula (4 : Fin 5)) p y =
        (y ∈ᴮ A) ⊓ relativeBodyValue A c N g r y := by
    rw [BoundedDefinitions.boundedPredicateFormula_realize]
    exact congrArg ((y ∈ᴮ A) ⊓ ·) (relativeBodyFormula_realize A c N g r y)
  change boolean_realize_bounded_formula (S := V β) (.cons x p)
    (Expanded.uniqueDefinitionFormula _) .nil = _
  erw [Expanded.uniqueDefinitionFormula_realize]
  unfold Expanded.uniqueDefinitionValue relativeUniqueValue
  rw [hv]
  congr 1
  apply iInf_congr
  intro y
  rw [hv]

def definitionClauseFormula : bounded_formula L_ZFC 6 :=
  bd_and (NativeRenaming.formula (tr assignmentFormula) ![2, 5, 3])
    (bd_and (mem' (bd_var 1) (bd_var 5)) relativeUniqueFormula)

noncomputable def definitionClauseValue (A c N g r x : bSet β) : β :=
  assignmentValue N A g ⊓ ((r ∈ᴮ A) ⊓ relativeUniqueValue A c N g r x)

theorem definitionClauseFormula_realize (A c N g r x : bSet β) :
    boolean_realize_bounded_formula (S := V β) (parameters A c N g r x)
      definitionClauseFormula .nil = definitionClauseValue A c N g r x := by
  unfold definitionClauseFormula
  erw [boolean_realize_bounded_formula_and]
  have ha := NativeRenaming.formula_realize (S := V β) (tr assignmentFormula) ![2, 5, 3]
    (parameters A c N g r x) (.cons g (.cons A (.cons N .nil))) .nil
    (fun i => by fin_cases i <;> rfl)
  erw [ha, assignmentFormula_realize, boolean_realize_bounded_formula_and,
    relativeUniqueFormula_realize]
  rfl

/-- Free context: candidate, distinguished name, parameter catalogue, domain. -/
def uniformFormula : bounded_formula L_ZFC 4 :=
  bd_ex (bd_ex (bd_ex (bd_and
    (NativeRenaming.formula (tr Scotts.FOL.Satisfaction.treeCodeFormula) ![2])
    (bd_and (mem' (pair' (bd_var 1) (bd_var 0)) (bd_var 5))
      (NativeRenaming.formula definitionClauseFormula ![3, 4, 0, 1, 2, 6])))))

noncomputable def uniformValue (A C r x : bSet β) : β :=
  ⨆ c : bSet β, ⨆ N : bSet β, ⨆ g : bSet β,
    treeValue c ⊓ ((pair N g ∈ᴮ C) ⊓ definitionClauseValue A c N g r x)

theorem uniformFormula_realize (A C r x : bSet β) :
    boolean_realize_bounded_formula (S := V β) (.cons x (.cons r (.cons C (.cons A .nil))))
      uniformFormula .nil = uniformValue A C r x := by
  unfold uniformFormula
  erw [boolean_realize_bounded_formula_ex]
  unfold uniformValue
  apply iSup_congr; intro c
  erw [boolean_realize_bounded_formula_ex]
  apply iSup_congr; intro N
  erw [boolean_realize_bounded_formula_ex]
  apply iSup_congr; intro g
  erw [boolean_realize_bounded_formula_and, boolean_realize_bounded_formula_and]
  let v : DVec (bSet β) 7 := .cons g (.cons N (.cons c (.cons x (.cons r (.cons C (.cons A .nil))))))
  have ht := NativeRenaming.formula_realize (S := V β) (tr Scotts.FOL.Satisfaction.treeCodeFormula) ![2]
    v (.cons c .nil) .nil (fun i => by fin_cases i; rfl)
  have hd := NativeRenaming.formula_realize (S := V β) definitionClauseFormula ![3, 4, 0, 1, 2, 6]
    v (parameters A c N g r x) .nil (fun i => by fin_cases i <;> rfl)
  erw [ht, hd, treeCodeFormula_realize, definitionClauseFormula_realize]
  rfl

theorem definitionClause_congr (A c c' N N' g g' r x : bSet β) {Γ : β}
    (hc : Γ ≤ c =ᴮ c') (hN : Γ ≤ N =ᴮ N') (hg : Γ ≤ g =ᴮ g') :
    Γ ⊓ definitionClauseValue A c N g r x ≤ definitionClauseValue A c' N' g' r x := by
  rw [← definitionClauseFormula_realize, ← definitionClauseFormula_realize]
  apply le_trans (b := (⨅ i : Fin 6, (V β).eq
    ((parameters A c N g r x).nth i.val i.isLt)
    ((parameters A c' N' g' r x).nth i.val i.isLt)) ⊓
    boolean_realize_bounded_formula (S := V β) (parameters A c N g r x) definitionClauseFormula .nil)
  · apply inf_le_inf_right
    apply le_iInf
    intro i
    fin_cases i
    · exact bv_refl
    · exact bv_refl
    · exact hg
    · exact hN
    · exact hc
    · exact bv_refl
  · exact boolean_realize_bounded_formula_congr (inferInstance : Nonempty (V β)) _ _ _ .nil

theorem tree_exists (P : bSet β → β) (hP : B_ext P) :
    (⨆ c : bSet β, treeValue c ⊓ P c) = ⨆ p : Tree, P (check p.code.out) := by
  apply le_antisymm
  · apply iSup_le
    intro c
    rw [treeValue_eq_iSup, iSup_inf_eq]
    apply iSup_le
    intro p
    apply le_iSup_of_le p
    have he : (c =ᴮ check (codeP p)) ⊓ P c ≤ c =ᴮ check p.code.out :=
      bv_trans inf_le_left (le_top.trans (check_codeP p))
    exact (le_inf he inf_le_right).trans (hP _ _)
  · apply iSup_le
    intro p
    apply le_iSup_of_le (check p.code.out)
    apply le_inf _ le_rfl
    rw [treeValue_eq_iSup]
    exact le_iSup_of_le p (le_top.trans (bv_symm (check_codeP p)))

noncomputable def groundTreeJoin (A : bSet β) (B : PSet) (r x : bSet β) : β :=
  ⨆ n : ℕ, ⨆ v : Fin n → B.Type, ⨆ p : Tree,
    definitionClauseValue A (check p.code.out) (check (domainP n))
      (tupleGraph (fun i => check (B.Func (v i)))) r x

/-- Exact reduction of the internally quantified formula search to genuine ground
formula trees and finite ground parameter tuples. -/
theorem uniformValue_eq_groundTreeJoin (A : bSet β) (B : PSet) (r x : bSet β) :
    uniformValue A (check (parameterCatalogue B)) r x = groundTreeJoin A B r x := by
  unfold uniformValue groundTreeJoin
  simp_rw [← inf_iSup_eq]
  have hcat (c : bSet β) := catalogue_exists B
    (fun N g => definitionClauseValue A c N g r x)
    (fun g N N' => definitionClause_congr A c c N N' g g r x bv_refl le_rfl bv_refl)
    (fun N g g' => definitionClause_congr A c c N N g g' r x bv_refl bv_refl le_rfl)
  simp_rw [hcat, inf_iSup_eq]
  rw [iSup_comm]
  apply iSup_congr
  intro n
  rw [iSup_comm]
  apply iSup_congr
  intro v
  exact tree_exists _ (fun c c' =>
    definitionClause_congr A c c' _ _ _ _ r x le_rfl bv_refl bv_refl)

theorem uniformFormula_eq_groundTreeJoin (A : bSet β) (B : PSet) (r x : bSet β) :
    boolean_realize_bounded_formula (S := V β)
      (.cons x (.cons r (.cons (check (parameterCatalogue B)) (.cons A .nil))))
      uniformFormula .nil = groundTreeJoin A B r x := by
  rw [uniformFormula_realize, uniformValue_eq_groundTreeJoin]

end Scotts.Forcing.RelativeDefinitionUniform
end Mod_Scotts_Forcing_RelativeDefinitionUniform

section Mod_Scotts_Cohen_CosetRichFamilies
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Generic families with many entries in a subgroup and many outside it
extending every local automorphism. No normality of the subgroup is used. -/

namespace Scotts.Cohen

universe u
variable {I : Type u}

def LocalAuto (I : Type u) := Σ C : SmallFactor I, C.val ≃o C.val

def LocalAuto.toLocalIso (p : LocalAuto I) : LocalIso I := ⟨p.1, p.1, p.2⟩

theorem LocalAuto.toLocalIso_injective : Function.Injective
    (toLocalIso : LocalAuto I → LocalIso I) := by
  rintro ⟨C, p⟩ ⟨D, q⟩ h
  have hC : C = D := congrArg Sigma.fst h
  subst D
  have h₁ := eq_of_heq (Sigma.mk.inj h).2
  have h₂ := eq_of_heq (Sigma.mk.inj h₁).2
  change p = q at h₂
  subst q
  rfl

theorem localAuto_cardinal_le_continuum [Uncountable I]
    (hI : Cardinal.mk I ≤ Cardinal.continuum) :
    Cardinal.mk (LocalAuto I) ≤ Cardinal.continuum :=
  (Cardinal.mk_le_of_injective LocalAuto.toLocalIso_injective).trans
    (localIso_cardinal_le_continuum hI)

theorem SmallFactor.exists_enclosing_coordinates (C : SmallFactor I) :
    ∃ s : Set I, s.Countable ∧ C.val ⊆ coordinateFactor s := by
  obtain ⟨s, hs, _, _, hp⟩ := PresentedFactor.exists_countable_coordinate_enlargement
    (fun _ : Unit => C.presentation) ∅ Set.countable_empty ∅ Set.countable_empty
  refine ⟨s, hs, ?_⟩
  rw [← C.presentation_carrier]
  change C.presentation.presentation '' coordinateFactor C.presentation.coordinates ⊆ _
  calc
    C.presentation.presentation '' coordinateFactor C.presentation.coordinates ⊆
        C.presentation.presentation '' coordinateFactor s :=
      Set.image_mono (fun _ hb => hb.mono (hp ()).1)
    _ = coordinateFactor s := (hp ()).2

theorem SmallFactor.exists_outside_fixer (C : SmallFactor I)
    (H : Subgroup (Algebra I ≃o Algebra I))
    (hno : ∀ s : Set I, s.Countable → ∃ a : Algebra I ≃o Algebra I,
      a ∉ H ∧ ∀ b : coordinateFactor s, a b.val = b.val) :
    ∃ a : Algebra I ≃o Algebra I, a ∉ H ∧ ∀ b : C.val, a b.val = b.val := by
  obtain ⟨s, hs, hCs⟩ := C.exists_enclosing_coordinates
  obtain ⟨a, ha, hfix⟩ := hno s hs
  exact ⟨a, ha, fun b => hfix ⟨b.val, hCs b.property⟩⟩

theorem exists_image_outside_countable {J K : Type*} [Uncountable J]
    (f : J → K) (hf : Function.Injective f) (A : Set K) (hA : A.Countable) :
    ∃ j : J, f j ∉ A := by
  classical
  by_contra hn
  have hall : ∀ j, f j ∈ A := by
    intro j
    by_contra hj
    exact hn ⟨j, hj⟩
  have heq : f ⁻¹' A = Set.univ := Set.eq_univ_iff_forall.mpr hall
  exact Set.not_countable_univ (heq ▸ hA.preimage hf)

private theorem one_of_two_outside {G : Type*} [Group G]
    (H : Subgroup G) (u q v : G) (hv : v ∉ H) :
    ∃ b : Bool, u * (if b then q * v else q) ∉ H := by
  classical
  by_cases hq : u * q ∈ H
  · refine ⟨true, ?_⟩
    simp only [ite_true]
    intro hqv
    apply hv
    have h := H.mul_mem (H.inv_mem hq) hqv
    rwa [← mul_assoc u q v, inv_mul_cancel_left] at h
  · exact ⟨false, hq⟩

private theorem quotient_representative_product_mem {G : Type*} [Group G]
    (H : Subgroup G) (u : G) : ∃ c : G ⧸ H, u * c.out ∈ H := by
  refine ⟨QuotientGroup.mk u⁻¹, ?_⟩
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul H u⁻¹
  rw [hh, ← mul_assoc, mul_inv_cancel, one_mul]
  exact h.property

/-- The coset-rich generic family, indexed by the original aleph-one set.
Freshness is expressed by avoiding any prescribed countable set of indices. -/
theorem exists_coset_rich_generic_family [Uncountable I]
    (hCH : Cardinal.continuum.{u} = Cardinal.aleph 1)
    (hI : Cardinal.mk I ≤ Cardinal.aleph 1)
    (H : Subgroup (Algebra I ≃o Algebra I))
    (hindex : Cardinal.mk ((Algebra I ≃o Algebra I) ⧸ H) ≤ Cardinal.aleph 1)
    (hno : ∀ s : Set I, s.Countable → ∃ a : Algebra I ≃o Algebra I,
      a ∉ H ∧ ∀ b : coordinateFactor s, a b.val = b.val) :
    ∃ f : I → Algebra I ≃o Algebra I, IsGenericFamily f ∧
      (∀ A : Set I, A.Countable → ∃ i, i ∉ A ∧ f i ∈ H) ∧
      (∀ C : SmallFactor I, ∀ p : C.val ≃o C.val,
        ∀ A : Set I, A.Countable → ∃ i, i ∉ A ∧ f i ∉ H ∧
          ∀ b : C.val, f i b.val = (p b).val) := by
  classical
  let G := Algebra I ≃o Algebra I
  let R := I ⊕ (LocalAuto I × I)
  let L := (G ⧸ H) × ULift.{u} Bool
  have hIc : Cardinal.mk I ≤ Cardinal.continuum.{u} := hI.trans_eq hCH.symm
  have hpc : Cardinal.mk (LocalAuto I) ≤ Cardinal.continuum.{u} :=
    localAuto_cardinal_le_continuum hIc
  have hRc : Cardinal.mk R ≤ Cardinal.continuum.{u} := by
    have hp := prod_cardinal_le_continuum hpc hIc
    change Cardinal.mk (I ⊕ (LocalAuto I × I)) ≤ _
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact (add_le_add hIc hp).trans_eq Cardinal.continuum_add_self
  have hLc : Cardinal.mk L ≤ Cardinal.continuum.{u} :=
    prod_cardinal_le_continuum (hindex.trans_eq hCH.symm)
      (Cardinal.mk_le_aleph0.trans Cardinal.aleph0_le_continuum)
  have hRI : Cardinal.mk R = Cardinal.mk I := by
    have hIlower : Cardinal.aleph 1 ≤ Cardinal.mk I :=
      Cardinal.aleph_one_le_iff.mpr Cardinal.aleph0_lt_mk
    exact le_antisymm (hRc.trans (hCH.le.trans hIlower))
      (Cardinal.mk_le_of_injective (Sum.inl_injective : Function.Injective
        (Sum.inl : I → R)))
  let e : I ≃ R := Classical.choice (Cardinal.eq.mp hRI.symm)
  have hq : ∀ p : LocalAuto I, ∃ q : G, ∀ b : p.1.val, q b.val = (p.2 b).val :=
    fun p => p.1.exists_extension p.1 p.2
  choose q hq using hq
  have hv : ∀ p : LocalAuto I, ∃ v : G, v ∉ H ∧ ∀ b : p.1.val, v b.val = b.val :=
    fun p => p.1.exists_outside_fixer H hno
  choose v hv hfixv using hv
  let C : R → PresentedFactor I := Sum.elim
    (fun _ => ⟨∅, Set.countable_empty, OrderIso.refl _⟩)
    (fun p => p.1.1.presentation)
  let Q : R → L → G := fun r l => match r with
    | .inl _ => l.1.out
    | .inr p => if l.2.down then q p.1 * v p.1 else q p.1
  obtain ⟨u, hfixu, hgeneric⟩ := exists_simultaneous_multipliers_CH hCH hI
    (hRc.trans_eq hCH) (hLc.trans_eq hCH) C Q
  have hsel : ∀ r : R, ∃ l : L,
      match r with
      | .inl _ => u r * Q r l ∈ H
      | .inr _ => u r * Q r l ∉ H := by
    intro r
    cases r with
    | inl i =>
      obtain ⟨c, hc⟩ := quotient_representative_product_mem H (u (.inl i))
      exact ⟨⟨c, ⟨false⟩⟩, hc⟩
    | inr p =>
      obtain ⟨b, hb⟩ := one_of_two_outside H (u (.inr p)) (q p.1) (v p.1) (hv p.1)
      exact ⟨⟨QuotientGroup.mk (1 : G), ⟨b⟩⟩, hb⟩
  choose select hselect using hsel
  let F : R → G := fun r => u r * Q r (select r)
  have hFgeneric : IsGenericFamily F := hgeneric select
  have hFinside (i : I) : F (.inl i) ∈ H := hselect (.inl i)
  have hFoutside (p : LocalAuto I) (i : I) : F (.inr (p, i)) ∉ H := hselect (.inr (p, i))
  have hFextends (p : LocalAuto I) (i : I) (b : p.1.val) :
      F (.inr (p, i)) b.val = (p.2 b).val := by
    have hQ : Q (.inr (p, i)) (select (.inr (p, i))) b.val = (p.2 b).val := by
      dsimp only [Q]
      split
      · change q p (v p b.val) = _
        rw [hfixv p b, hq p b]
      · exact hq p b
    change u (.inr (p, i)) (Q (.inr (p, i)) (select (.inr (p, i))) b.val) = _
    rw [hQ]
    have hbC : (p.2 b).val ∈ (C (.inr (p, i))).carrier := by
      change (p.2 b).val ∈ p.1.presentation.carrier
      rw [p.1.presentation_carrier]
      exact (p.2 b).property
    exact hfixu (.inr (p, i)) ⟨(p.2 b).val, hbC⟩
  let f : I → G := fun i => F (e i)
  refine ⟨f, hFgeneric.restrict e e.injective, ?_, ?_⟩
  · intro A hA
    let rep : I → I := fun j => e.symm (.inl j)
    have hrep : Function.Injective rep := e.symm.injective.comp Sum.inl_injective
    obtain ⟨j, hj⟩ := exists_image_outside_countable rep hrep A hA
    refine ⟨rep j, hj, ?_⟩
    change F (e (e.symm (.inl j))) ∈ H
    rw [e.apply_symm_apply]
    exact hFinside j
  · intro C₀ p A hA
    let k : LocalAuto I := ⟨C₀, p⟩
    let rep : I → I := fun j => e.symm (.inr (k, j))
    have hrep : Function.Injective rep := by
      intro j l h
      have he := Sum.inr_injective (e.symm.injective h)
      exact congrArg Prod.snd he
    obtain ⟨j, hj⟩ := exists_image_outside_countable rep hrep A hA
    refine ⟨rep j, hj, ?_, ?_⟩
    · change F (e (e.symm (.inr (k, j)))) ∉ H
      rw [e.apply_symm_apply]
      exact hFoutside k j
    · intro b
      change F (e (e.symm (.inr (k, j)))) b.val = (p b).val
      rw [e.apply_symm_apply]
      exact hFextends k j b

/-- Presented-factor interface for the binary coset-tree construction. -/
theorem exists_coset_rich_generic_family_presented [Uncountable I]
    (hCH : Cardinal.continuum.{u} = Cardinal.aleph 1)
    (hI : Cardinal.mk I ≤ Cardinal.aleph 1)
    (H : Subgroup (Algebra I ≃o Algebra I))
    (hindex : Cardinal.mk ((Algebra I ≃o Algebra I) ⧸ H) ≤ Cardinal.aleph 1)
    (hno : ∀ s : Set I, s.Countable → ∃ a : Algebra I ≃o Algebra I,
      a ∉ H ∧ ∀ b : coordinateFactor s, a b.val = b.val) :
    ∃ f : I → Algebra I ≃o Algebra I, IsGenericFamily f ∧
      (∀ A : Set I, A.Countable → ∃ i, i ∉ A ∧ f i ∈ H) ∧
      (∀ C : PresentedFactor I, ∀ p : C.carrier ≃o C.carrier,
        ∀ A : Set I, A.Countable → ∃ i, i ∉ A ∧ f i ∉ H ∧
          ∀ b : C.carrier, f i b.val = (p b).val) := by
  obtain ⟨f, hgen, hin, hout⟩ := exists_coset_rich_generic_family hCH hI H hindex hno
  exact ⟨f, hgen, hin, fun C p A hA => hout ⟨C.carrier, ⟨C, rfl⟩⟩ p A hA⟩

end Scotts.Cohen
end Mod_Scotts_Cohen_CosetRichFamilies

section Mod_Scotts_Cohen_IntertwinerEnvelopes
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! Countable invariant coordinate envelopes for two-sided generic back-and-forth. -/

namespace Scotts.Cohen

universe u v
variable {I : Type u} {J : Type v}

structure EnvelopedIntertwiner (g h : J → Algebra I ≃o Algebra I) where
  core : FactorIntertwiner g h
  coordinates : Set I
  countable_coordinates : coordinates.Countable
  source_subset : core.source.carrier ⊆ coordinateFactor coordinates
  target_subset : core.target.carrier ⊆ coordinateFactor coordinates
  g_invariant : ∀ j, g j '' coordinateFactor coordinates = coordinateFactor coordinates
  h_invariant : ∀ j, h j '' coordinateFactor coordinates = coordinateFactor coordinates

namespace FactorIntertwiner

variable {g h : J → Algebra I ≃o Algebra I}

/-- A single countable invariant coordinate factor contains both sides of an intertwiner
and any additional requested coordinates. -/
theorem exists_envelope [Countable J] (p : FactorIntertwiner g h) (s : Set I)
    (hs : s.Countable) :
    ∃ e : EnvelopedIntertwiner g h, e.core = p ∧ s ⊆ e.coordinates := by
  let C := fun b : Bool => if b then p.source else p.target
  let Γ := Set.range g ∪ Set.range h
  have hΓ : Γ.Countable := (Set.countable_range g).union (Set.countable_range h)
  obtain ⟨S, hS, hsS, hinv, hpres⟩ :=
    PresentedFactor.exists_countable_coordinate_enlargement C Γ hΓ s hs
  have hcontain (b : Bool) : (C b).carrier ⊆ coordinateFactor S := by
    change (C b).presentation '' coordinateFactor (C b).coordinates ⊆ _
    calc
      (C b).presentation '' coordinateFactor (C b).coordinates ⊆
          (C b).presentation '' coordinateFactor S :=
        Set.image_mono (fun _ hc => hc.mono (hpres b).1)
      _ = coordinateFactor S := (hpres b).2
  exact ⟨⟨p, S, hS, hcontain true, hcontain false,
    fun j => hinv (g j) (Or.inl ⟨j, rfl⟩),
    fun j => hinv (h j) (Or.inr ⟨j, rfl⟩)⟩, rfl, hsS⟩

end FactorIntertwiner

namespace EnvelopedIntertwiner

variable {g h : J → Algebra I ≃o Algebra I}

/-- One full forth-and-back step includes the whole old coordinate envelope on both sides. -/
theorem exists_next [Uncountable I] [Countable J] (e : EnvelopedIntertwiner g h)
    (hg : IsGenericFamily g) (hh : IsGenericFamily h) :
    ∃ f : EnvelopedIntertwiner g h,
      f.core.Extends e.core ∧ e.coordinates ⊆ f.coordinates ∧
      coordinateFactor e.coordinates ⊆ f.core.source.carrier ∧
      coordinateFactor e.coordinates ⊆ f.core.target.carrier := by
  obtain ⟨q, hqp, hsource, htarget⟩ :=
    e.core.exists_forth_back hg hh e.coordinates e.countable_coordinates
  obtain ⟨f, hcore, hef⟩ := q.exists_envelope e.coordinates e.countable_coordinates
  exact ⟨f, hcore ▸ hqp, hef, hcore ▸ hsource, hcore ▸ htarget⟩

noncomputable def next [Uncountable I] [Countable J]
    (hg : IsGenericFamily g) (hh : IsGenericFamily h) (e : EnvelopedIntertwiner g h) :
    EnvelopedIntertwiner g h := (e.exists_next hg hh).choose

theorem next_spec [Uncountable I] [Countable J]
    (hg : IsGenericFamily g) (hh : IsGenericFamily h) (e : EnvelopedIntertwiner g h) :
    (next hg hh e).core.Extends e.core ∧ e.coordinates ⊆ (next hg hh e).coordinates ∧
      coordinateFactor e.coordinates ⊆ (next hg hh e).core.source.carrier ∧
      coordinateFactor e.coordinates ⊆ (next hg hh e).core.target.carrier :=
  (e.exists_next hg hh).choose_spec

noncomputable def stage [Uncountable I] [Countable J]
    (hg : IsGenericFamily g) (hh : IsGenericFamily h) (e : EnvelopedIntertwiner g h) :
    ℕ → EnvelopedIntertwiner g h
  | 0 => e
  | n + 1 => next hg hh (stage hg hh e n)

theorem stage_monotone [Uncountable I] [Countable J]
    (hg : IsGenericFamily g) (hh : IsGenericFamily h) (e : EnvelopedIntertwiner g h)
    {m n : ℕ} (hmn : m ≤ n) :
    (stage hg hh e n).core.Extends (stage hg hh e m).core ∧
      (stage hg hh e m).coordinates ⊆ (stage hg hh e n).coordinates := by
  induction n, hmn using Nat.le_induction with
  | base => exact ⟨(stage hg hh e m).core.extends_refl, Set.Subset.rfl⟩
  | succ n _ ih =>
    have hn := next_spec hg hh (stage hg hh e n)
    exact ⟨hn.1.trans ih.1, ih.2.trans hn.2.1⟩

end EnvelopedIntertwiner

/-- Setwise invariance of all coordinate stages passes to their complete coordinate union. -/
theorem invariant_coordinate_iUnion {K : Type*} (S : K → Set I) (g : Algebra I ≃o Algebra I)
    (hg : ∀ k, g '' coordinateFactor (S k) = coordinateFactor (S k)) :
    g '' coordinateFactor (⋃ k, S k) = coordinateFactor (⋃ k, S k) := by
  have hf : ∀ i ∈ ⋃ k, S k, Supports (⋃ k, S k) (g (coordinateBit i)).val := by
    intro i hi
    obtain ⟨k, hik⟩ := Set.mem_iUnion.mp hi
    have hb : g (coordinateBit i) ∈ coordinateFactor (S k) :=
      ((image_eq_self_iff_mem _ _).mp (hg k) _).mpr (coordinateBit_supported hik)
    exact hb.mono (Set.subset_iUnion S k)
  have hb : ∀ i ∈ ⋃ k, S k, Supports (⋃ k, S k) (g.symm (coordinateBit i)).val := by
    intro i hi
    obtain ⟨k, hik⟩ := Set.mem_iUnion.mp hi
    have hbk : g.symm (coordinateBit i) ∈ coordinateFactor (S k) :=
      ((image_eq_self_iff_mem _ _).mp (hg k) (g.symm (coordinateBit i))).mp (by
        rw [OrderIso.apply_symm_apply]
        exact coordinateBit_supported hik)
    exact hbk.mono (Set.subset_iUnion S k)
  apply (image_eq_self_iff_mem _ _).mpr
  intro b
  constructor
  · intro h
    have h' := supports_image_of_coordinateBits g.symm hb h
    rw [OrderIso.symm_apply_apply] at h'
    exact h'
  · exact supports_image_of_coordinateBits g hf

end Scotts.Cohen
end Mod_Scotts_Cohen_IntertwinerEnvelopes

section Mod_Scotts_Cohen_CompleteEmbeddingConjugacy
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! Countably supported complete embeddings into an uncountable Cohen
algebra are conjugate by an actual automorphism. The construction enlarges
their combined coordinate support by a fresh countable set, applies relative
absorption there, and extends by the identity on all remaining coordinates.
Injectivity is explicit; generic presentations with a nontrivial kernel still
require a local version. -/

namespace Scotts.Cohen

open Set Scotts.Forcing

variable {I β : Type} [Uncountable I] [NontrivialCompleteBooleanAlgebra β]

theorem exists_complete_embedding_conjugacy
    (j k : CompleteLatticeHom β (Algebra I))
    (hj : Function.Injective j) (hk : Function.Injective k)
    (s t : Set I) (hs : s.Countable) (ht : t.Countable)
    (hjs : ∀ b, Supports s (j b).val) (hkt : ∀ b, Supports t (k b).val) :
    ∃ (T : Set I) (σ : Algebra I ≃o Algebra I),
      T.Countable ∧ s ∪ t ⊆ T ∧
      (∀ b, σ (j b) = k b) ∧
      (∀ b : coordinateFactor Tᶜ, σ b.val = b.val) := by
  obtain ⟨e, he, _, _⟩ := exists_fresh_coordinateReal (s ∪ t) (hs.union ht)
  let T := (s ∪ t) ∪ Set.range e
  have hT : T.Countable := (hs.union ht).union (Set.countable_range e)
  let : Countable T := hT.to_subtype
  have huT : s ∪ t ⊆ T := Set.subset_union_left
  have hjT := fun b => (hjs b).mono (Set.subset_union_left.trans huT)
  have hkT := fun b => (hkt b).mono (Set.subset_union_right.trans huT)
  let j' := supportedHom T j hjT
  let k' := supportedHom T k hkT
  let v : Set T := Subtype.val ⁻¹' (s ∪ t)
  let e' : ℕ → T := fun n => ⟨e n, Or.inr (Set.mem_range_self n)⟩
  have he' : Function.Injective e' := by
    intro m n h
    exact e.injective (congrArg Subtype.val h)
  have hv : vᶜ.Infinite := Set.infinite_of_injective_forall_mem he' (fun n => he n)
  have hjv : ∀ b, Supports v (j' b).val :=
    supportedHom_support T (s ∪ t) j hjT (fun b => (hjs b).mono Set.subset_union_left)
  have hkv : ∀ b, Supports v (k' b).val :=
    supportedHom_support T (s ∪ t) k hkT (fun b => (hkt b).mono Set.subset_union_right)
  obtain ⟨ρ, hρ⟩ := exists_relative_cohen_iso j' k'
    (supportedHom_injective T j hjT hj) (supportedHom_injective T k hkT hk)
    v v hv hv hjv hkv
  let σ := productIso T T ρ (OrderIso.refl _)
  refine ⟨T, σ, hT, huT, ?_, ?_⟩
  · intro b
    calc
      σ (j b) = σ (coordinateEmbed T (j' b)) := by rw [coordinateEmbed_supportedHom]
      _ = coordinateEmbed T (ρ (j' b)) := productIso_left T T ρ (OrderIso.refl _) _
      _ = coordinateEmbed T (k' b) := congrArg (coordinateEmbed T) (hρ b)
      _ = k b := coordinateEmbed_supportedHom T k hkT b
  · intro b
    have h := productIso_right T T ρ (OrderIso.refl _) ((coordinateFactorIso Tᶜ).symm b)
    simpa only [OrderIso.refl_apply, coordinateEmbed_factorIso_symm] using h

theorem exists_conjugating_auto_of_countable_support
    (j k : CompleteLatticeHom β (Algebra I))
    (hj : Function.Injective j) (hk : Function.Injective k)
    (s t : Set I) (hs : s.Countable) (ht : t.Countable)
    (hjs : ∀ b, Supports s (j b).val) (hkt : ∀ b, Supports t (k b).val) :
    ∃ σ : Algebra I ≃o Algebra I, ∀ b, σ (j b) = k b := by
  obtain ⟨_, σ, _, _, hσ, _⟩ := exists_complete_embedding_conjugacy j k hj hk s t hs ht hjs hkt
  exact ⟨σ, hσ⟩

end Scotts.Cohen
end Mod_Scotts_Cohen_CompleteEmbeddingConjugacy

section Mod_Scotts_Cohen_CohenProductPresentation
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! The abstract rectangle presentation is supplied by the actual regular-open
Cohen product. The complementary coordinate factor is identified with the
one-Cohen algebra by the specified isomorphism. -/

namespace Scotts.Cohen

open Set Scotts.Forcing

variable {I : Type}

noncomputable def complementCohenHom (s : Set I)
    (ρ : Algebra ℕ ≃o Algebra {i : I // i ∉ s}) : CompleteLatticeHom (Algebra ℕ) (Algebra I) :=
  (coordinateHom sᶜ).comp (CompleteLatticeHom.OrderIso.toCompleteLatticeHom ρ)

theorem cohenRectanglePresentation (s : Set I) (ρ : Algebra ℕ ≃o Algebra {i : I // i ∉ s}) :
    CohenRectanglePresentation (coordinateHom s) (complementCohenHom s ρ) := by
  have hpos (q : Condition ℕ) : ⊥ < ρ q.value := by
    simpa only [map_bot] using ρ.strictMono q.value_pos
  constructor
  · intro a ha q
    exact coordinateRectangle_pos s ha (hpos q)
  · intro c hc
    obtain ⟨⟨_, ⟨ab, rfl⟩⟩, hab⟩ := (positiveDense_rectangles s).dense c hc
    have hb : ⊥ < ρ.symm ab.2.val := by
      simpa only [map_bot] using ρ.symm.strictMono ab.2.property
    obtain ⟨q, hq⟩ := exists_condition_below hb
    refine ⟨ab.1.val, q, ab.1.property, ?_⟩
    have hq' : ρ q.value ≤ ab.2.val := (ρ.monotone hq).trans_eq (ρ.apply_symm_apply _)
    exact (inf_le_inf_left _ (coordinateEmbed_mono sᶜ hq')).trans hab
  · intro a b ha _ p q
    change coordinateRectangle s a (ρ p.value) ≤ coordinateRectangle s b (ρ q.value) ↔ _
    rw [coordinateRectangle_le_iff s ha (hpos p), ρ.le_iff_le]

end Scotts.Cohen
end Mod_Scotts_Cohen_CohenProductPresentation

section Mod_Scotts_Cohen_ProductReadingHom
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! The actual joint homomorphism of a base presentation and a relatively
generic real. Finite meets follow by merging finite real patterns and meeting
their base coefficients. The verified cover law then supplies complements and
arbitrary joins. -/

namespace Scotts.Cohen

open Set Scotts.Forcing OpenReading

variable {α γ δ : Type} [NontrivialCompleteBooleanAlgebra α]
  [NontrivialCompleteBooleanAlgebra γ] [NontrivialCompleteBooleanAlgebra δ]

theorem productCondition_mono (L : CompleteLatticeHom α γ)
    (R : CompleteLatticeHom (Algebra ℕ) γ) {a b : α} (hab : a ≤ b)
    {p q : Condition ℕ} (hpq : p.value ≤ q.value) :
    productCondition L R a p ≤ productCondition L R b q :=
  inf_le_inf (OrderHomClass.monotone L hab) (OrderHomClass.monotone R hpq)

theorem productReading_mono (L : CompleteLatticeHom α γ)
    (R : CompleteLatticeHom (Algebra ℕ) γ) (j : CompleteLatticeHom α δ) (bits : ℕ → δ) :
    Monotone (productReading L R j bits) := by
  intro b c hbc
  apply iSup_le
  intro a
  apply iSup_le
  intro q
  apply iSup_le
  intro haq
  exact le_iSup_of_le a (le_iSup_of_le q (le_iSup_of_le (haq.trans hbc) le_rfl))

theorem productReading_bot (L : CompleteLatticeHom α γ)
    (R : CompleteLatticeHom (Algebra ℕ) γ) (hP : CohenRectanglePresentation L R)
    (j : CompleteLatticeHom α δ) (bits : ℕ → δ) :
    productReading L R j bits ⊥ = ⊥ := by
  apply le_antisymm _ bot_le
  apply iSup_le
  intro a
  apply iSup_le
  intro q
  apply iSup_le
  intro haq
  by_cases ha : a = ⊥
  · simp only [ha, map_bot, bot_inf_eq, le_refl]
  · exact False.elim ((not_le_of_gt (hP.positive a (bot_lt_iff_ne_bot.mpr ha) q)) haq)

theorem productReading_inf (L : CompleteLatticeHom α γ)
    (R : CompleteLatticeHom (Algebra ℕ) γ) (j : CompleteLatticeHom α δ)
    (bits : ℕ → δ) (b c : γ) :
    productReading L R j bits (b ⊓ c) =
      productReading L R j bits b ⊓ productReading L R j bits c := by
  apply le_antisymm
  · exact le_inf (productReading_mono L R j bits inf_le_left)
      (productReading_mono L R j bits inf_le_right)
  · change (⨆ a : α, ⨆ p : Condition ℕ, ⨆ (_ : productCondition L R a p ≤ b), j a ⊓ bitPattern bits p) ⊓
        (⨆ a : α, ⨆ q : Condition ℕ, ⨆ (_ : productCondition L R a q ≤ c), j a ⊓ bitPattern bits q) ≤ _
    simp_rw [iSup_inf_eq, inf_iSup_eq]
    apply iSup_le; intro a
    apply iSup_le; intro p
    apply iSup_le; intro hap
    apply iSup_le; intro a'
    apply iSup_le; intro q
    apply iSup_le; intro ha'q
    have hval : (j a ⊓ bitPattern bits p) ⊓ (j a' ⊓ bitPattern bits q) =
        j (a ⊓ a') ⊓ (bitPattern bits p ⊓ bitPattern bits q) := by rw [map_inf]; ac_rfl
    rw [hval]
    rcases bitPattern_inf bits p q with hz | ⟨u, hup, huq, hu⟩
    · rw [hz, inf_bot_eq]
      exact bot_le
    · rw [hu]
      have htarget : productCondition L R (a ⊓ a') u ≤ b ⊓ c :=
        le_inf ((productCondition_mono L R inf_le_left hup).trans hap)
          ((productCondition_mono L R inf_le_right huq).trans ha'q)
      exact le_iSup_of_le (a ⊓ a') (le_iSup_of_le u (le_iSup_of_le htarget le_rfl))

theorem productReading_base (L : CompleteLatticeHom α γ)
    (R : CompleteLatticeHom (Algebra ℕ) γ) (hP : CohenRectanglePresentation L R)
    (j : CompleteLatticeHom α δ) (bits : ℕ → δ) (a : α) :
    productReading L R j bits (L a) = j a := by
  let p : Condition ℕ := ⟨∅, ∅, Finset.disjoint_empty_left _⟩
  have hp : p.value = ⊤ := by
    apply top_unique
    intro x _
    change x ∈ p.cylinder
    rw [p.mem_cylinder]
    simp [p]
  have hpattern : bitPattern bits p = ⊤ := by simp [bitPattern, p]
  have hrect : productCondition L R a p = L a := by
    simp only [productCondition, hp, map_top, inf_top_eq]
  apply le_antisymm
  · by_cases ha : a = ⊥
    · rw [ha, map_bot, productReading_bot L R hP, map_bot]
    · apply iSup_le; intro b
      apply iSup_le; intro q
      apply iSup_le; intro hbq
      by_cases hb : b = ⊥
      · simp only [hb, map_bot, bot_inf_eq, bot_le]
      · have hle := (hP.order b a (bot_lt_iff_ne_bot.mpr hb)
          (bot_lt_iff_ne_bot.mpr ha) q p).mp (hbq.trans_eq hrect.symm)
        exact inf_le_left.trans (OrderHomClass.monotone j hle.1)
  · calc
      j a = j a ⊓ bitPattern bits p := by rw [hpattern, inf_top_eq]
      _ ≤ productReading L R j bits (L a) :=
        le_iSup_of_le a (le_iSup_of_le p (le_iSup_of_le hrect.le le_rfl))

theorem productReading_real_bit (L : CompleteLatticeHom α γ)
    (R : CompleteLatticeHom (Algebra ℕ) γ) (hP : CohenRectanglePresentation L R)
    (j : CompleteLatticeHom α δ) (bits : ℕ → δ) (n : ℕ) :
    productReading L R j bits (R (coordinateBit n)) = bits n := by
  let p : Condition ℕ := ⟨{n}, ∅, Finset.disjoint_empty_right _⟩
  have hp : p.value = coordinateBit n := by
    apply Subtype.ext
    ext x
    change x ∈ p.cylinder ↔ n ∈ x
    rw [p.mem_cylinder]
    simp [p]
  have hpattern : bitPattern bits p = bits n := by simp [bitPattern, p]
  have hrect : productCondition L R ⊤ p = R (coordinateBit n) := by
    simp only [productCondition, hp, map_top, top_inf_eq]
  apply le_antisymm
  · apply iSup_le; intro a
    apply iSup_le; intro q
    apply iSup_le; intro haq
    by_cases ha : a = ⊥
    · simp only [ha, map_bot, bot_inf_eq, bot_le]
    · have hle := (hP.order a ⊤ (bot_lt_iff_ne_bot.mpr ha) bot_lt_top q p).mp
        (haq.trans_eq hrect.symm)
      have hx : (↑q.positive : Set ℕ) ∈ q.cylinder :=
        ⟨Set.Subset.rfl, fun i hi hpos => Finset.disjoint_left.mp q.disjoint hpos hi⟩
      have hn : n ∈ q.positive := by
        rw [hp] at hle
        exact hle.2 hx
      exact inf_le_right.trans (bitPattern_le_pos bits q hn)
  · calc
      bits n = j ⊤ ⊓ bitPattern bits p := by rw [map_top, hpattern, top_inf_eq]
      _ ≤ productReading L R j bits (R (coordinateBit n)) :=
        le_iSup_of_le ⊤ (le_iSup_of_le p (le_iSup_of_le hrect.le le_rfl))

theorem productReading_compl (L : CompleteLatticeHom α γ)
    (R : CompleteLatticeHom (Algebra ℕ) γ) (hP : CohenRectanglePresentation L R)
    (j : CompleteLatticeHom α δ) (bits : ℕ → δ)
    (hgeneric : ∀ d : Condition ℕ → α,
      (∀ p : Condition ℕ, (⨆ q : {q : Condition ℕ // q.value ≤ p.value}, d q.val) = ⊤) →
      (⨆ q : Condition ℕ, j (d q) ⊓ bitPattern bits q) = ⊤)
    (c : γ) : productReading L R j bits cᶜ = (productReading L R j bits c)ᶜ := by
  have hd : Disjoint (productReading L R j bits cᶜ) (productReading L R j bits c) := by
    apply disjoint_iff.mpr
    rw [← productReading_inf, compl_inf_eq_bot, productReading_bot L R hP]
  have hc : (⊤ : δ) ≤ productReading L R j bits cᶜ ⊔ productReading L R j bits c := by
    rw [← productReading_meets_covers L R hP j bits hgeneric {cᶜ, c} (by simp)]
    apply iSup_le
    intro a
    rcases a.property with ha | ha
    · rw [ha]
      exact le_sup_left
    · rw [Set.mem_singleton_iff.mp ha]
      exact le_sup_right
  exact IsCompl.eq_compl ⟨hd, codisjoint_iff.mpr (top_unique hc)⟩

noncomputable def productReadingHom (L : CompleteLatticeHom α γ)
    (R : CompleteLatticeHom (Algebra ℕ) γ) (hP : CohenRectanglePresentation L R)
    (j : CompleteLatticeHom α δ) (bits : ℕ → δ)
    (hgeneric : ∀ d : Condition ℕ → α,
      (∀ p : Condition ℕ, (⨆ q : {q : Condition ℕ // q.value ≤ p.value}, d q.val) = ⊤) →
      (⨆ q : Condition ℕ, j (d q) ⊓ bitPattern bits q) = ⊤) :
    CompleteLatticeHom γ δ :=
  completeHomOfMeetsCovers (productReading L R j bits)
    (productReading_inf L R j bits) (productReading_compl L R hP j bits hgeneric)
    (productReading_meets_covers L R hP j bits hgeneric)

end Scotts.Cohen
end Mod_Scotts_Cohen_ProductReadingHom

section Mod_Scotts_Forcing_DefinablePreimages
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Actual preimage sets and their unique definitions from a distinguished
parameter and ground graphs. This is used to decode countably many reals from
one real without assuming that external coding maps are internally definable. -/

open Fol bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.DefinablePreimages

set_option backward.isDefEq.respectTransparency false

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

noncomputable def lookup (f r x : bSet β) : β :=
  ⨆ y : bSet β, (pair x y ∈ᴮ f) ⊓ (y ∈ᴮ r)

theorem lookup_ext (f r : bSet β) : B_ext (lookup f r) :=
  B_ext_iSup (h := fun _ => B_ext_inf B_ext_pair_mem_left B_ext_const)

noncomputable def preimage (A f r : bSet β) : bSet β := comprehend (lookup f r) A

theorem mem_preimage (A f r x : bSet β) :
    x ∈ᴮ preimage A f r = (x ∈ᴮ A) ⊓ lookup f r x :=
  BooleanRelations.mem_comprehend_eq _ (lookup_ext f r) A x

/-- Context: member, candidate, distinguished set, graph, domain. -/
def memberFormula : bounded_formula L_ZFC 5 :=
  bd_and (mem' (bd_var 0) (bd_var 4))
    (bd_ex (bd_and (mem' (pair' (bd_var 1) (bd_var 0)) (bd_var 4))
      (mem' (bd_var 0) (bd_var 3))))

/-- Context: candidate, distinguished set, graph, domain. -/
def preimageFormula : bounded_formula L_ZFC 4 :=
  bd_and (bd_all (bd_imp (mem' (bd_var 0) (bd_var 1)) memberFormula))
    (bd_all (bd_imp memberFormula (mem' (bd_var 0) (bd_var 1))))

theorem memberFormula_realize (A f r z x : bSet β) :
    boolean_realize_bounded_formula (S := V β) (.cons x (.cons z (.cons r (.cons f (.cons A .nil)))))
      memberFormula .nil = (x ∈ᴮ A) ⊓ lookup f r x := by
  unfold memberFormula
  erw [boolean_realize_bounded_formula_and, boolean_realize_bounded_formula_ex]
  congr 1
  apply iSup_congr; intro y
  erw [boolean_realize_bounded_formula_and]
  rfl

theorem preimageFormula_realize (A f r z : bSet β) :
    boolean_realize_bounded_formula (S := V β) (.cons z (.cons r (.cons f (.cons A .nil))))
      preimageFormula .nil = z =ᴮ preimage A f r := by
  unfold preimageFormula
  erw [boolean_realize_bounded_formula_and]
  change (⨅ x : bSet β, imp (x ∈ᴮ z)
    (boolean_realize_bounded_formula (S := V β)
      (.cons x (.cons z (.cons r (.cons f (.cons A .nil))))) memberFormula .nil)) ⊓
    (⨅ x : bSet β, imp
    (boolean_realize_bounded_formula (S := V β)
      (.cons x (.cons z (.cons r (.cons f (.cons A .nil))))) memberFormula .nil) (x ∈ᴮ z)) = _
  simp only [memberFormula_realize, bv_eq_unfold', mem_preimage]

theorem preimage_uniquely_defined (A f r : bSet β) :
    GroundStructure.pureUniqueDefinitionValue preimageFormula
      (.cons r (.cons f (.cons A .nil))) (preimage A f r) = ⊤ := by
  unfold GroundStructure.pureUniqueDefinitionValue
  erw [preimageFormula_realize]
  rw [bv_eq_refl, top_inf_eq]
  apply iInf_eq_top.mpr; intro y
  erw [preimageFormula_realize]
  exact ba_imp_self

theorem preimage_groundReal_definable (r : bSet β) (A f : PSet) :
    (⊤ : β) ≤ GroundStructure.pureGroundRealValue r (preimage (check A) (check f) r) := by
  apply le_iSup_of_le 2
  apply le_iSup_of_le (.cons f (.cons A .nil))
  apply le_iSup_of_le preimageFormula
  exact (preimage_uniquely_defined (check A) (check f) r).ge

end Scotts.Forcing.DefinablePreimages
end Mod_Scotts_Forcing_DefinablePreimages

section Mod_Scotts_Forcing_GroundRealHereditary
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! The actual Boolean predicates for definitions from a real and finitely
many ground parameters, and for their hereditary part. The basic containments
are proved here; this file does not claim the ZF or DC axioms for that class. -/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.GroundRealHereditary

open GroundStructure

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

noncomputable def definable (x : bSet β) : β :=
  ⨆ r : bSet β, (r ⊆ᴮ omega) ⊓ pureGroundRealValue r x

noncomputable def hereditary (x : bSet β) : β := HereditaryPredicates.value definable x

theorem definable_ext : B_ext (definable : bSet β → β) :=
  B_ext_iSup (h := fun r => B_ext_inf B_ext_const (pureGroundRealValue_ext r))

theorem hereditary_ext : B_ext (hereditary : bSet β → β) :=
  HereditaryPredicates.value_ext definable

theorem ground_le_definable (x : bSet β) : GroundPredicate.value x ≤ definable x := by
  unfold GroundPredicate.value
  apply iSup_le; intro a
  let r : bSet β := Scotts.Cohen.realName (fun _ => ⊥)
  apply le_iSup_of_le r
  refine le_inf (le_top.trans (Scotts.Cohen.realName_subset_omega _)) ?_
  exact bv_rw' le_rfl (h_congr := pureGroundRealValue_ext r)
    (H_new := le_top.trans_eq (pureGroundRealValue_check r a).symm)

theorem real_le_definable (x : bSet β) : (x ⊆ᴮ omega) ≤ definable x := by
  apply le_iSup_of_le x
  exact le_inf le_rfl (le_top.trans_eq (pureGroundRealValue_parameter x).symm)

theorem hereditary_le_definable (x : bSet β) : hereditary x ≤ definable x :=
  HereditaryPredicates.value_le definable x

theorem hereditary_transitive (x y : bSet β) : hereditary x ⊓ (y ∈ᴮ x) ≤ hereditary y :=
  HereditaryPredicates.value_transitive definable x y

theorem hereditary_recursion (x : bSet β) :
    hereditary x = definable x ⊓ HereditaryPredicates.allValue hereditary x :=
  HereditaryPredicates.value_eq definable definable_ext x

theorem ground_le_hereditary (x : bSet β) : GroundPredicate.value x ≤ hereditary x :=
  HereditaryPredicates.ground_le_value definable ground_le_definable x

theorem real_le_hereditary (x : bSet β) : (x ⊆ᴮ omega) ≤ hereditary x := by
  apply HereditaryPredicates.value_of_ground_members definable definable_ext ground_le_definable x
    (real_le_definable x)
  intro y
  exact (mem_of_mem_subset inf_le_left inf_le_right).trans
    (GroundPredicate.mem_check_le_value PSet.omega y)

theorem check_hereditary (a : PSet) : hereditary (check a : bSet β) = ⊤ := by
  apply top_unique
  exact (ground_le_hereditary (check a)).trans' (GroundPredicate.value_check a).ge

theorem definable_powerset (x : bSet β) : definable x ≤ definable (bv_powerset x) := by
  apply iSup_mono; intro r
  exact inf_le_inf_left _ (pureGroundRealValue_powerset r x)

theorem definable_covariance (σ : β ≃o β) (x : bSet β) :
    definable (mapName σ x) = σ (definable x) := by
  unfold definable
  rw [OrderIso.map_iSup, ← (nameEquiv σ).iSup_comp]
  apply iSup_congr; intro r
  change (mapName σ r ⊆ᴮ omega) ⊓ pureGroundRealValue (mapName σ r) (mapName σ x) = _
  rw [pureGroundRealValue_covariance, ← mapName_omega σ, mapName_subset, map_inf]
  simp only [mapName_omega]

theorem hereditary_covariance (σ : β ≃o β) (x : bSet β) :
    hereditary (mapName σ x) = σ (hereditary x) :=
  HereditaryPredicates.value_covariance σ definable (definable_covariance σ) x

end Scotts.Forcing.GroundRealHereditary
end Mod_Scotts_Forcing_GroundRealHereditary


