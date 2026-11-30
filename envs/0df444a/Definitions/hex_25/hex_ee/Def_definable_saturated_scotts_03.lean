-- Prove2me | Definitions.hex_25.hex_ee.Def_definable_saturated_scotts_03
-- name    : definable_saturated_scotts_03
-- status  : Definition
-- author  : @kmehltretter82
-- created : 2026-11-30T03:01:23.560135+00:00
-- url     : https://prove2.me/theorems/25eed6f4-02e7-5c6d-a5b4-6772fe7fc383
-- title:
--   Definable saturated arithmetic: forcing and category library (part 03)
-- statement:
--   Part 03 of the Collapse-Cohen forcing, internal saturated ultrapower, and hereditary category-obstruction development proving the relative consistency of CH with a definable saturated arithmetic isomorphism type having no ordinal-definable copy.
--
--   Includes topologically ordered modules: Scotts.Forcing.GroundPredicate, Scotts.Forcing.LocalAutomorphisms, Scotts.Forcing.RankHierarchy, Scotts.Forcing.CoherentLimits, Scotts.Forcing.CompleteProjection, Scotts.Forcing.ClosedDistributivity, Scotts.Forcing.FirstActive, Scotts.Cohen.CollapseProduct, ... (11 modules).
--
--   **Formalization Note.** Ported under Apache-2.0 from Elliot Glazer's `definable-saturated` (commit `e683bba9e758323b43dd1d6206ed2f6fc9510f06`), reusing `Def_definable_saturated_arithmetic` and `Def_CH_Cohen_Library10`.
-- source:
--   https://github.com/elliotglazer/definable-saturated/tree/e683bba9e758323b43dd1d6206ed2f6fc9510f06/Scotts

import Definitions.hex_5a.hex_8d.Def_definable_saturated_arithmetic
import Definitions.hex_da.hex_77.Def_definable_saturated_erdos501
import Definitions.hex_51.hex_d5.Def_definable_saturated_scotts_02
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.PFun
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Countable
import Mathlib.ModelTheory.Arithmetic.Presburger.Basic
import Mathlib.ModelTheory.ElementaryMaps
import Mathlib.ModelTheory.Encoding
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.GaloisConnection.Basic
import Mathlib.Order.Hom.BoundedLattice
import Mathlib.Order.Hom.CompleteLattice
import Mathlib.Order.Zorn
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Cardinal.Basic
import Mathlib.SetTheory.Cardinal.Cofinality
import Mathlib.SetTheory.Cardinal.Order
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
import Mathlib.Topology.Sets.Opens

/-!
Ported from Elliot Glazer's Apache-2.0 formalization `definable-saturated`
(commit `e683bba9e758323b43dd1d6206ed2f6fc9510f06`) and `erdos501` / `Flypitch4`
(Jesse Han and Floris van Doorn, Lean 4 port by Ian Klatzco, Apache-2.0).
-/

section Mod_Scotts_Forcing_GroundPredicate
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# The actual ground predicate in the Boolean-valued universe

`value x` is the join of the equalities of `x` with all check names. This is an
extra Boolean-valued predicate, not a claim that the ground is definable in the
pure membership language. A set-sized catalogue of check names gives exactly
the same value for each fixed `x`.
-/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.GroundPredicate

universe u
variable {β : Type u} [NontrivialCompleteBooleanAlgebra β]

/-- Boolean truth value of membership in the original ground. -/
noncomputable def value (x : bSet β) : β := ⨆ a : PSet.{u}, x =ᴮ check a

theorem value_ext : B_ext (value : bSet β → β) :=
  B_ext_iSup (h := fun _ => B_ext_bv_eq_left)

theorem equality_le_value (x : bSet β) (a : PSet.{u}) :
    (x =ᴮ check a) ≤ value x := le_iSup (fun a => x =ᴮ check a) a

@[simp] theorem value_check (a : PSet.{u}) : value (check a : bSet β) = ⊤ := by
  apply top_unique
  exact (show (⊤ : β) ≤ check a =ᴮ check a from bv_refl).trans
    (equality_le_value (check a) a)

/-- The extra predicate is preserved by the actual recursive automorphism action. -/
theorem mapName_value (σ : β ≃o β) (x : bSet β) :
    value (mapName σ x) = σ (value x) := by
  simp only [value, OrderIso.map_iSup]
  congr 1
  funext a
  simpa only [mapName_check] using mapName_bv_eq σ x (check a)

/-- Only a set of Boolean values occurs, even though the displayed definition
quantifies over all ground sets. -/
def valueSet (x : bSet β) : Set β := {b | ∃ a : PSet.{u}, (x =ᴮ check a) = b}

noncomputable def representative (x : bSet β) (b : valueSet x) : PSet.{u} :=
  Classical.choose b.property

theorem representative_spec (x : bSet β) (b : valueSet x) :
    (x =ᴮ check (representative x b)) = b.val := Classical.choose_spec b.property

/-- A genuine ground set, indexed by a subtype of the Boolean algebra. -/
noncomputable def catalogue (x : bSet β) : PSet.{u} :=
  .mk (valueSet x) (representative x)

theorem value_eq_catalogue_join (x : bSet β) :
    value x = ⨆ b : valueSet x, x =ᴮ check (representative x b) := by
  apply le_antisymm
  · apply iSup_le
    intro a
    let b : valueSet x := ⟨x =ᴮ check a, a, rfl⟩
    apply le_iSup_of_le b
    rw [representative_spec]
  · exact iSup_le fun b => equality_le_value x (representative x b)

/-- Membership in one check set is exactly the entire ground predicate at `x`.
This catalogue depends on the name; it is not a set of all ground sets. -/
theorem value_eq_mem_catalogue (x : bSet β) :
    value x = x ∈ᴮ check (catalogue x) := by
  rw [value_eq_catalogue_join]
  simp only [catalogue, check, bSet.mem, top_inf_eq]

/-- Positive ground membership can always be strengthened to a particular check value. -/
theorem exists_local_check (x : bSet β) {Γ : β} (hΓ : ⊥ < Γ)
    (hx : Γ ≤ value x) :
    ∃ (a : PSet.{u}) (Δ : β), ⊥ < Δ ∧ Δ ≤ Γ ∧ Δ ≤ x =ᴮ check a := by
  obtain ⟨a, ha⟩ := nonzero_inf_of_nonzero_le_supr hΓ hx
  exact ⟨a, Γ ⊓ (x =ᴮ check a), ha, inf_le_left, inf_le_right⟩

/-- Existential quantification restricted to the ground reduces exactly to check names. -/
theorem exists_value (ϕ : bSet β → β) (hϕ : B_ext ϕ) :
    (⨆ x : bSet β, value x ⊓ ϕ x) = ⨆ a : PSet.{u}, ϕ (check a) := by
  apply le_antisymm
  · apply iSup_le
    intro x
    rw [value, iSup_inf_eq]
    exact iSup_le fun a => le_iSup_of_le a (hϕ x (check a))
  · apply iSup_le
    intro a
    apply le_iSup_of_le (check a)
    simp only [value_check, top_inf_eq, le_refl]

theorem exists_local_witness (ϕ : bSet β → β) (hϕ : B_ext ϕ) {Γ : β}
    (hΓ : ⊥ < Γ) (h : Γ ≤ ⨆ x : bSet β, value x ⊓ ϕ x) :
    ∃ (a : PSet.{u}) (Δ : β), ⊥ < Δ ∧ Δ ≤ Γ ∧ Δ ≤ ϕ (check a) := by
  rw [exists_value ϕ hϕ] at h
  obtain ⟨a, ha⟩ := nonzero_inf_of_nonzero_le_supr hΓ h
  exact ⟨a, Γ ⊓ ϕ (check a), ha, inf_le_left, inf_le_right⟩

theorem mem_check_le_value (a : PSet.{u}) (x : bSet β) :
    (x ∈ᴮ check a) ≤ value x := by
  cases a with
  | mk ι A =>
    simp only [check, bSet.mem, top_inf_eq]
    exact iSup_le fun i => equality_le_value x (A i)

/-- The actual ground predicate is transitive, with no absoluteness assumption. -/
theorem transitive (x y : bSet β) : value x ⊓ (y ∈ᴮ x) ≤ value y := by
  rw [value, iSup_inf_eq]
  apply iSup_le
  intro a
  exact (B_ext_mem_right x (check a)).trans (mem_check_le_value a y)

end Scotts.Forcing.GroundPredicate
end Mod_Scotts_Forcing_GroundPredicate

section Mod_Scotts_Forcing_LocalAutomorphisms
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! Locality of the action on actual arbitrary-rank forcing names. These results do
not assert that an invariant name is a name over a smaller Boolean algebra. -/

namespace Scotts.Forcing

open bSet
open scoped Flypitch

universe u
variable {β : Type u} [NontrivialCompleteBooleanAlgebra β]

/-- Agreement of all Boolean coefficients below a condition gives forced equality
of the two recursively transformed names below that condition. -/
theorem mapName_eq_of_local_agreement (σ τ : β ≃o β) (p : β)
    (h : ∀ b : β, p ⊓ σ b = p ⊓ τ b) (x : bSet β) :
    p ≤ mapName σ x =ᴮ mapName τ x := by
  induction x with
  | mk α A B ih =>
    simp only [mapName_mk, bv_eq]
    apply le_inf
    · apply le_iInf
      intro i
      rw [← deduction]
      apply le_iSup_of_le i
      exact le_inf ((h (B i)).le.trans inf_le_right) (inf_le_left.trans (ih i))
    · apply le_iInf
      intro i
      rw [← deduction]
      apply le_iSup_of_le i
      exact le_inf ((h (B i)).symm.le.trans inf_le_right) (inf_le_left.trans (ih i))

/-- Two ambient extensions of the same principal-ideal isomorphism have the
same action on names below the common image of the unit. -/
theorem mapName_eq_of_principal_agreement (σ τ : β ≃o β) (p : β)
    (h : ∀ b : β, b ≤ p → σ b = τ b) (x : bSet β) :
    σ p ≤ mapName σ x =ᴮ mapName τ x := by
  apply mapName_eq_of_local_agreement σ τ (σ p) _ x
  intro b
  calc
    σ p ⊓ σ b = σ (p ⊓ b) := (map_inf σ p b).symm
    _ = τ (p ⊓ b) := h _ inf_le_left
    _ = τ p ⊓ τ b := map_inf τ p b
    _ = σ p ⊓ τ b := by rw [h p le_rfl]

/-- An automorphism which is pointwise the identity on a principal ideal fixes
every name below its unit, irrespective of the rank of the name. -/
theorem mapName_eq_of_principal_fixed (σ : β ≃o β) (p : β)
    (h : ∀ b : β, b ≤ p → σ b = b) (x : bSet β) :
    p ≤ mapName σ x =ᴮ x := by
  have hcoeff : ∀ b : β, p ⊓ σ b = p ⊓ b := by
    intro b
    calc
      p ⊓ σ b = σ (p ⊓ b) := by rw [map_inf, h p le_rfl]
      _ = p ⊓ b := h _ inf_le_left
  simpa only [mapName_refl] using
    mapName_eq_of_local_agreement σ (OrderIso.refl β) p hcoeff x

end Scotts.Forcing
end Mod_Scotts_Forcing_LocalAutomorphisms

section Mod_Scotts_Forcing_RankHierarchy
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Actual cumulative rank names

The hierarchy is constructed in the Boolean-valued universe by taking the union
of the powersets of all previous stages. Its membership recursion is a proved
Boolean equality, and the rank of each name's unweighted tree bounds its stage.
No internal rank-level existence or reflection theorem is assumed.
-/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.RankHierarchy

universe u v
variable {β : Type u} [NontrivialCompleteBooleanAlgebra β]

/-- Union of a small indexed family of actual names. -/
noncomputable def unionFamily {ι : Type v} [Small.{u} ι] (a : ι → bSet β) : bSet β :=
  .mk (Σ i : Shrink.{u} ι, (a ((equivShrink ι).symm i)).type)
    (fun i => (a ((equivShrink ι).symm i.1)).func i.2)
    (fun i => (a ((equivShrink ι).symm i.1)).bval i.2)

theorem mem_unionFamily {ι : Type v} [Small.{u} ι] (a : ι → bSet β) (x : bSet β) :
    (x ∈ᴮ unionFamily a) = ⨆ i, x ∈ᴮ a i := by
  change (⨆ i : Σ j : Shrink.{u} ι, (a ((equivShrink ι).symm j)).type,
    (a ((equivShrink ι).symm i.1)).bval i.2 ⊓
      (x =ᴮ (a ((equivShrink ι).symm i.1)).func i.2)) = _
  rw [iSup_sigma]
  simpa only [mem_unfold] using
    (equivShrink ι).symm.iSup_comp (g := fun i : ι => x ∈ᴮ a i)

/-- The actual Boolean cumulative hierarchy. -/
noncomputable def stage (α : Ordinal.{u}) : bSet β :=
  unionFamily (fun γ : Set.Iio α => bv_powerset (stage γ.val))
termination_by α
decreasing_by exact γ.property

theorem mem_stage (α : Ordinal.{u}) (x : bSet β) :
    (x ∈ᴮ stage α) = ⨆ γ : Set.Iio α, x ⊆ᴮ stage γ.val := by
  rw [stage, mem_unionFamily]
  apply iSup_congr
  intro γ
  exact le_antisymm (bv_powerset_spec.mpr le_rfl) (bv_powerset_spec.mp le_rfl)

theorem subset_stage_of_le {α δ : Ordinal.{u}} (h : α ≤ δ) :
    (⊤ : β) ≤ stage α ⊆ᴮ stage δ := by
  rw [subset_unfold']
  apply le_iInf
  intro x
  rw [← deduction, top_inf_eq, mem_stage, mem_stage]
  exact iSup_le fun γ => le_iSup_of_le ⟨γ.val, γ.property.trans_le h⟩ le_rfl

theorem mem_stage_of_subset {α δ : Ordinal.{u}} (h : α < δ)
    {x : bSet β} {Γ : β} (hx : Γ ≤ x ⊆ᴮ stage α) : Γ ≤ x ∈ᴮ stage δ := by
  rw [mem_stage]
  exact le_iSup_of_le ⟨α, h⟩ hx

/-- Each name is a subset of the stage given by its actual unweighted-tree rank. -/
theorem name_subset_rank (x : bSet β) : (⊤ : β) ≤ x ⊆ᴮ stage (dom x).rank := by
  induction x with
  | mk ι A B ih =>
    rw [subset_unfold]
    apply le_iInf
    intro i
    rw [← deduction, top_inf_eq]
    apply mem_stage_of_subset
    · exact PSet.rank_lt_of_mem (PSet.func_mem (dom (.mk ι A B)) i)
    · exact le_top.trans (ih i)

/-- In particular every actual name belongs to some constructed rank stage. -/
theorem name_mem_succ_rank (x : bSet β) :
    (⊤ : β) ≤ x ∈ᴮ stage (Order.succ (dom x).rank) :=
  mem_stage_of_subset (Order.lt_succ _) (name_subset_rank x)

/-- Every stage is transitive in actual Boolean semantics. -/
theorem stage_transitive (α : Ordinal.{u}) (x : bSet β) :
    (x ∈ᴮ stage α) ≤ x ⊆ᴮ stage α := by
  rw [mem_stage]
  apply iSup_le
  intro γ
  exact (le_inf le_rfl (le_top.trans (subset_stage_of_le γ.property.le))).trans subset_trans

private theorem equal_of_members (a b : bSet β)
    (h : ∀ x : bSet β, (x ∈ᴮ a) = (x ∈ᴮ b)) : (⊤ : β) ≤ a =ᴮ b := by
  apply mem_ext
  · apply le_iInf
    intro x
    rw [h x, ← deduction]
    exact inf_le_right
  · apply le_iInf
    intro x
    rw [h x, ← deduction]
    exact inf_le_right

theorem stage_zero : (⊤ : β) ≤ stage 0 =ᴮ (∅ : bSet β) := by
  apply equal_of_members
  intro x
  rw [mem_stage]
  have : IsEmpty (Set.Iio (0 : Ordinal.{u})) := ⟨fun i => by simpa using i.property⟩
  simp only [iSup_of_empty, bSet.mem]
  exact (iSup_of_empty _).symm

theorem stage_succ (α : Ordinal.{u}) :
    (⊤ : β) ≤ stage (Order.succ α) =ᴮ bv_powerset (stage α) := by
  apply equal_of_members
  intro x
  have hp : (x ∈ᴮ bv_powerset (stage α)) = (x ⊆ᴮ stage α) :=
    le_antisymm (bv_powerset_spec.mpr le_rfl) (bv_powerset_spec.mp le_rfl)
  rw [mem_stage, hp]
  apply le_antisymm
  · apply iSup_le
    intro γ
    have hg : γ.val ≤ α := Order.lt_succ_iff.mp γ.property
    exact (le_inf le_rfl (le_top.trans (subset_stage_of_le hg))).trans subset_trans
  · exact le_iSup_of_le ⟨α, Order.lt_succ α⟩ le_rfl

end Scotts.Forcing.RankHierarchy
end Mod_Scotts_Forcing_RankHierarchy

section Mod_Scotts_Forcing_CoherentLimits
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Coherent limits of Boolean partial isomorphisms

Coherent isomorphisms of increasing subsets glue to an order isomorphism of their unions.
When those unions are positive and order dense, the glued map extends uniquely to the
complete Boolean algebras. A semilattice of indices suffices; in particular, chains qualify.
-/

namespace Scotts.Forcing

universe u v w
variable {β : Type u} {γ : Type v} {κ : Type w}
  [CompleteBooleanAlgebra β] [CompleteBooleanAlgebra γ] [SemilatticeSup κ]

/-- An increasing system of partial order isomorphisms, coherent on earlier domains. -/
structure CoherentSystem (β : Type u) (γ : Type v) (κ : Type w)
    [CompleteBooleanAlgebra β] [CompleteBooleanAlgebra γ] [SemilatticeSup κ] where
  source : κ → Set β
  target : κ → Set γ
  source_mono : Monotone source
  target_mono : Monotone target
  iso : ∀ i, source i ≃o target i
  coherent : ∀ i j (h : i ≤ j) (a : source i),
    (iso j ⟨a.val, source_mono h a.property⟩).val = (iso i a).val

namespace CoherentSystem

variable (F : CoherentSystem β γ κ)

abbrev sourceUnion : Set β := ⋃ i, F.source i
abbrev targetUnion : Set γ := ⋃ i, F.target i

/-- Coherence at a common upper stage identifies images from any two presentations. -/
theorem iso_agree (i j : κ) (a : F.source i) (b : F.source j) (hab : a.val = b.val) :
    (F.iso i a).val = (F.iso j b).val := by
  rw [← F.coherent i (i ⊔ j) le_sup_left a, ← F.coherent j (i ⊔ j) le_sup_right b]
  exact congrArg (fun z : F.source (i ⊔ j) => (F.iso (i ⊔ j) z).val) (Subtype.ext hab)

/-- The union map chooses one stage containing its argument; coherence makes the choice
irrelevant. Its values belong to the target union. -/
noncomputable def unionMap (a : F.sourceUnion) : F.targetUnion := by
  let i := (Set.mem_iUnion.mp a.property).choose
  have hai : a.val ∈ F.source i := (Set.mem_iUnion.mp a.property).choose_spec
  exact ⟨(F.iso i ⟨a.val, hai⟩).val,
    Set.mem_iUnion.mpr ⟨i, (F.iso i ⟨a.val, hai⟩).property⟩⟩

theorem unionMap_eq (i : κ) (a : F.source i) :
    (F.unionMap ⟨a.val, Set.mem_iUnion.mpr ⟨i, a.property⟩⟩).val = (F.iso i a).val := by
  exact F.iso_agree _ i _ a rfl

theorem unionMap_eq_of_mem (a : F.sourceUnion) (i : κ) (hai : a.val ∈ F.source i) :
    (F.unionMap a).val = (F.iso i ⟨a.val, hai⟩).val := by
  exact F.iso_agree _ i _ ⟨a.val, hai⟩ rfl

theorem unionMap_le_iff (a b : F.sourceUnion) :
    F.unionMap a ≤ F.unionMap b ↔ a ≤ b := by
  obtain ⟨i, hai⟩ := Set.mem_iUnion.mp a.property
  obtain ⟨j, hbj⟩ := Set.mem_iUnion.mp b.property
  have hak : a.val ∈ F.source (i ⊔ j) := F.source_mono le_sup_left hai
  have hbk : b.val ∈ F.source (i ⊔ j) := F.source_mono le_sup_right hbj
  change (F.unionMap a).val ≤ (F.unionMap b).val ↔ a.val ≤ b.val
  have ha := F.unionMap_eq_of_mem a (i ⊔ j) hak
  have hb := F.unionMap_eq_of_mem b (i ⊔ j) hbk
  rw [ha, hb]
  exact (F.iso (i ⊔ j)).le_iff_le

theorem unionMap_injective : Function.Injective F.unionMap := by
  intro a b hab
  exact le_antisymm ((F.unionMap_le_iff a b).mp hab.le)
    ((F.unionMap_le_iff b a).mp hab.symm.le)

theorem unionMap_surjective : Function.Surjective F.unionMap := by
  intro b
  obtain ⟨i, hbi⟩ := Set.mem_iUnion.mp b.property
  let a := (F.iso i).symm ⟨b.val, hbi⟩
  refine ⟨⟨a.val, Set.mem_iUnion.mpr ⟨i, a.property⟩⟩, ?_⟩
  apply Subtype.ext
  rw [F.unionMap_eq]
  exact congrArg Subtype.val ((F.iso i).apply_symm_apply ⟨b.val, hbi⟩)

/-- An actual isomorphism of the unions, obtained from coherence rather than assumed. -/
noncomputable def unionIso : F.sourceUnion ≃o F.targetUnion where
  toEquiv := Equiv.ofBijective F.unionMap ⟨F.unionMap_injective, F.unionMap_surjective⟩
  map_rel_iff' := by
    intro a b
    change F.unionMap a ≤ F.unionMap b ↔ a ≤ b
    exact F.unionMap_le_iff a b

@[simp] theorem unionIso_apply (i : κ) (a : F.source i) :
    (F.unionIso ⟨a.val, Set.mem_iUnion.mpr ⟨i, a.property⟩⟩).val = (F.iso i a).val := by
  change (F.unionMap ⟨a.val, Set.mem_iUnion.mpr ⟨i, a.property⟩⟩).val = (F.iso i a).val
  exact F.unionMap_eq i a

/-- Complete the coherent union when both sides are dense sets of positive Boolean values. -/
noncomputable def completeIso (hs : PositiveDense F.sourceUnion)
    (ht : PositiveDense F.targetUnion) : β ≃o γ := denseOrderIso hs ht F.unionIso

theorem completeIso_apply (hs : PositiveDense F.sourceUnion)
    (ht : PositiveDense F.targetUnion) (i : κ) (a : F.source i) :
    F.completeIso hs ht a.val = (F.iso i a).val := by
  exact (denseOrderIso_apply hs ht F.unionIso
    ⟨a.val, Set.mem_iUnion.mpr ⟨i, a.property⟩⟩).trans (F.unionIso_apply i a)

theorem completeIso_unique (hs : PositiveDense F.sourceUnion)
    (ht : PositiveDense F.targetUnion) (f : β ≃o γ)
    (hf : ∀ i (a : F.source i), f a.val = (F.iso i a).val) : f = F.completeIso hs ht := by
  apply denseOrderIso_unique hs ht F.unionIso f
  intro a
  obtain ⟨i, hai⟩ := Set.mem_iUnion.mp a.property
  exact (hf i ⟨a.val, hai⟩).trans (F.unionIso_apply i ⟨a.val, hai⟩).symm

end CoherentSystem
end Scotts.Forcing
end Mod_Scotts_Forcing_CoherentLimits

section Mod_Scotts_Forcing_CompleteProjection
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! The actual adjoint projection of a complete Boolean embedding. Projection
preserves arbitrary joins and expresses every value as the join of projections
of dense conditions below it. This is the algebraic density calculation for
quotient forcing, rather than an assumed intermediate-model theorem. -/

namespace Scotts.Forcing

universe u v
variable {β : Type u} {γ : Type v}
  [CompleteBooleanAlgebra β] [CompleteBooleanAlgebra γ]

noncomputable def completeProjection (j : CompleteLatticeHom β γ) (a : γ) : β :=
  sInf {b : β | a ≤ j b}

theorem le_embed_projection (j : CompleteLatticeHom β γ) (a : γ) :
    a ≤ j (completeProjection j a) := by
  rw [completeProjection, map_sInf]
  apply le_sInf
  rintro _ ⟨b, hb, rfl⟩
  exact hb

theorem projection_gc (j : CompleteLatticeHom β γ) :
    GaloisConnection (completeProjection j) j := by
  intro a b
  constructor
  · intro h
    exact (le_embed_projection j a).trans (OrderHomClass.monotone j h)
  · intro h
    exact sInf_le h

theorem projection_mono (j : CompleteLatticeHom β γ) : Monotone (completeProjection j) :=
  (projection_gc j).monotone_l

theorem projection_iSup (j : CompleteLatticeHom β γ) {A : Sort*} (f : A → γ) :
    completeProjection j (⨆ a, f a) = ⨆ a, completeProjection j (f a) :=
  (projection_gc j).l_iSup

theorem projection_sSup (j : CompleteLatticeHom β γ) (S : Set γ) :
    completeProjection j (sSup S) = sSup (completeProjection j '' S) := by
  rw [sSup_image]
  exact (projection_gc j).l_sSup

@[simp] theorem projection_bot (j : CompleteLatticeHom β γ) : completeProjection j ⊥ = ⊥ := by
  apply bot_unique
  exact (projection_gc j ⊥ ⊥).mpr bot_le

theorem projection_eq_bot_iff (j : CompleteLatticeHom β γ) (a : γ) :
    completeProjection j a = ⊥ ↔ a = ⊥ := by
  constructor
  · intro h
    have hu := le_embed_projection j a
    rw [h, map_bot] at hu
    exact bot_unique hu
  · rintro rfl
    exact projection_bot j

theorem projection_pos_iff (j : CompleteLatticeHom β γ) (a : γ) :
    ⊥ < completeProjection j a ↔ ⊥ < a := by
  rw [bot_lt_iff_ne_bot, bot_lt_iff_ne_bot]
  exact not_congr (projection_eq_bot_iff j a)

theorem completeHom_le_reflects (j : CompleteLatticeHom β γ) (hj : Function.Injective j)
    {a b : β} (h : j a ≤ j b) : a ≤ b := by
  have he : j (a ⊓ b) = j a := by rw [map_inf, inf_eq_left.mpr h]
  exact inf_eq_left.mp (hj he)

@[simp] theorem projection_embed (j : CompleteLatticeHom β γ) (hj : Function.Injective j)
    (b : β) : completeProjection j (j b) = b := by
  apply le_antisymm
  · exact (projection_gc j (j b) b).mpr le_rfl
  · exact completeHom_le_reflects j hj (le_embed_projection j (j b))

/-- Projection commutes with restriction by a value from the smaller algebra. -/
theorem projection_inf_embed (j : CompleteLatticeHom β γ) (a : γ) (b : β) :
    completeProjection j (a ⊓ j b) = completeProjection j a ⊓ b := by
  apply le_antisymm
  · exact le_inf (projection_mono j inf_le_left)
      ((projection_gc j _ _).mpr inf_le_right)
  · let c := completeProjection j (a ⊓ j b)
    have ha : a ≤ j (bᶜ ⊔ c) := by
      rw [map_sup, map_compl']
      calc
        a = (a ⊓ j b) ⊔ (a ⊓ (j b)ᶜ) := sup_inf_inf_compl.symm
        _ ≤ j c ⊔ (j b)ᶜ := sup_le_sup (le_embed_projection j _) inf_le_right
        _ = (j b)ᶜ ⊔ j c := sup_comm _ _
    have hp : completeProjection j a ≤ bᶜ ⊔ c := (projection_gc j _ _).mpr ha
    calc
      completeProjection j a ⊓ b ≤ (bᶜ ⊔ c) ⊓ b := inf_le_inf_right _ hp
      _ = c ⊓ b := by rw [inf_sup_right, compl_inf_eq_bot, bot_sup_eq]
      _ ≤ c := inf_le_left

/-- The exact projected-cover identity used to obtain countable density of
the quotient. It includes only dense conditions actually below the given value. -/
theorem projection_dense_cover (j : CompleteLatticeHom β γ) {D : Set γ}
    (hD : PositiveDense D) (b : γ) :
    completeProjection j b =
      ⨆ d : D, ⨆ (_ : d.val ≤ b), completeProjection j d.val := by
  calc
    completeProjection j b = completeProjection j (⨆ d : D, ⨆ (_ : d.val ≤ b), d.val) :=
      congrArg (completeProjection j) (hD.eq_iSup b)
    _ = _ := by simp only [projection_iSup]

/-- The projections of an actual dense set form a dense set in the smaller
algebra. Thus a complete subalgebra inherits countable density. -/
theorem positiveDense_projection (j : CompleteLatticeHom β γ) (hj : Function.Injective j)
    {D : Set γ} (hD : PositiveDense D) : PositiveDense (completeProjection j '' D) := by
  constructor
  · rintro ⟨_, ⟨d, hd, rfl⟩⟩
    exact (projection_pos_iff j d).mpr (hD.positive ⟨d, hd⟩)
  · intro b hb
    have hjb : ⊥ < j b := by
      apply bot_lt_iff_ne_bot.mpr
      intro hz
      exact (ne_of_gt hb) (hj (hz.trans (map_bot j).symm))
    obtain ⟨d, hd⟩ := hD.dense (j b) hjb
    refine ⟨⟨completeProjection j d.val, Set.mem_image_of_mem _ d.property⟩, ?_⟩
    exact (projection_mono j hd).trans_eq (projection_embed j hj b)

theorem exists_countable_dense_projection (j : CompleteLatticeHom β γ)
    (hj : Function.Injective j) {D : Set γ} (hD : PositiveDense D) (hc : D.Countable) :
    ∃ E : Set β, E.Countable ∧ PositiveDense E :=
  ⟨completeProjection j '' D, hc.image _, positiveDense_projection j hj hD⟩

end Scotts.Forcing
end Mod_Scotts_Forcing_CompleteProjection

section Mod_Scotts_Forcing_ClosedDistributivity
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Countable distributivity from an actual dense countably closed set.
The local selection retains one common positive lower bound. -/

open bSet Lattice Flypitch
open scoped Flypitch

namespace Scotts.Forcing.ClosedDistributivity

universe u v
variable {β : Type u} [NontrivialCompleteBooleanAlgebra β]

theorem exists_simultaneous_selection {D : Set β} (hD : DenseOmegaClosed D)
    {α : ℕ → Type v} (s : (n : ℕ) → α n → β) {Γ : β} (hΓ : ⊥ < Γ)
    (hcover : ∀ n, Γ ≤ ⨆ i, s n i) :
    ∃ (f : (n : ℕ) → α n) (Δ : β), Δ ∈ D ∧ ⊥ < Δ ∧ Δ ≤ Γ ∧
      ∀ n, Δ ≤ s n (f n) := by
  classical
  obtain ⟨p, hpD, hpΓ⟩ := hD.1.2 Γ hΓ
  let T := {p : β // p ∈ D ∧ p ≤ Γ}
  have hstep : ∀ (n : ℕ) (t : T),
      ∃ (i : α n) (q : T), q.val ≤ t.val ∧ q.val ≤ s n i := by
    intro n t
    obtain ⟨i, q, _hq, hq, hqD⟩ := collapse_algebra.nonzero_wit'' hD
      (nonzero_of_mem_DenseOmegaClosed hD t.property.1)
      (t.property.2.trans (hcover n))
    exact ⟨i, ⟨q, hqD, (hq.trans inf_le_right).trans t.property.2⟩,
      hq.trans inf_le_right, hq.trans inf_le_left⟩
  choose pick next hnext using hstep
  let e : ℕ → T := Nat.rec ⟨p, hpD, hpΓ⟩ (fun n t => next n t)
  have hchain : ∀ n, (e (n + 1)).val ≤ (e n).val := fun n => (hnext n (e n)).1
  let Δ : β := ⨅ n, (e n).val
  have hΔD : Δ ∈ D := hD.2 (fun n => (e n).val)
    (fun n => (e n).property.1)
    (fun n => nonzero_of_mem_DenseOmegaClosed hD (e n).property.1) hchain
  refine ⟨fun n => pick n (e n), Δ, hΔD,
    nonzero_of_mem_DenseOmegaClosed hD hΔD, (iInf_le _ 0).trans hpΓ, ?_⟩
  intro n
  exact (iInf_le _ (n + 1)).trans (hnext n (e n)).2

theorem countable_iInf_iSup {D : Set β} (hD : DenseOmegaClosed D)
    {α : ℕ → Type v} (s : (n : ℕ) → α n → β) :
    (⨅ n, ⨆ i, s n i) = ⨆ f : (n : ℕ) → α n, ⨅ n, s n (f n) := by
  apply le_antisymm
  · apply FiniteCheck.le_of_locally_le
    intro Γ hΓ hle
    obtain ⟨f, Δ, _hD, hΔ, hΔΓ, hf⟩ := exists_simultaneous_selection hD s hΓ
      (fun n => hle.trans (iInf_le _ n))
    exact ⟨Δ, hΔ, hΔΓ, le_iSup_of_le f (le_iInf hf)⟩
  · apply iSup_le; intro f
    apply le_iInf; intro n
    exact (iInf_le _ n).trans (le_iSup (s n) (f n))

theorem collapse_countable_iInf_iSup {α : ℕ → Type v}
    (s : (n : ℕ) → α n → collapse_algebra.𝔹_collapse.{u}) :
    (⨅ n, ⨆ i, s n i) = ⨆ f : (n : ℕ) → α n, ⨅ n, s n (f n) :=
  countable_iInf_iSup principalOpens_denseOmegaClosed s

end Scotts.Forcing.ClosedDistributivity
end Mod_Scotts_Forcing_ClosedDistributivity

section Mod_Scotts_Forcing_FirstActive
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Boolean selection of the first active natural-number index. No actual
pointwise choice of values or generic filters enters the construction. -/

open Lattice

namespace Scotts.Forcing.FirstActive

variable {β : Type*} [CompleteBooleanAlgebra β]

noncomputable def value (b : ℕ → β) (n : ℕ) : β :=
  b n ⊓ ⨅ i : Fin n, (b i.val)ᶜ

theorem value_le (b : ℕ → β) (n : ℕ) : value b n ≤ b n := inf_le_left

theorem value_le_compl (b : ℕ → β) {n m : ℕ} (hm : m < n) :
    value b n ≤ (b m)ᶜ := inf_le_right.trans (iInf_le _ (⟨m, hm⟩ : Fin n))

theorem disjoint_value (b : ℕ → β) {n m : ℕ} (hnm : n ≠ m) :
    value b n ⊓ value b m ≤ ⊥ := by
  rcases lt_or_gt_of_ne hnm with h | h
  · exact (inf_le_inf (value_le b n) (value_le_compl b h)).trans_eq inf_compl_eq_bot
  · exact (inf_le_inf (value_le_compl b h) (value_le b m)).trans_eq compl_inf_eq_bot

theorem iSup_value (b : ℕ → β) : (⨆ n, value b n) = ⨆ n, b n := by
  apply le_antisymm (iSup_mono (value_le b))
  apply iSup_le
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let p := ⨆ i : Fin n, b i.val
    have hp : p ≤ ⨆ m, value b m := iSup_le fun i => ih i.val i.isLt
    calc
      b n = (b n ⊓ p) ⊔ (b n ⊓ pᶜ) := (sup_inf_inf_compl (x := b n) (y := p)).symm
      _ ≤ ⨆ m, value b m := sup_le (inf_le_right.trans hp) (by
        apply le_iSup_of_le n
        change b n ⊓ (⨆ i : Fin n, b i.val)ᶜ ≤ value b n
        rw [compl_iSup]
        exact le_rfl)

theorem map_value {γ : Type*} [CompleteBooleanAlgebra γ]
    (σ : β ≃o γ) (b : ℕ → β) (n : ℕ) :
    value (σ ∘ b) n = σ (value b n) := by
  simp only [value, Function.comp_apply, map_inf, OrderIso.map_iInf, map_compl']

end Scotts.Forcing.FirstActive
end Mod_Scotts_Forcing_FirstActive

section Mod_Scotts_Cohen_CollapseProduct
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! The genuine product of the countably closed collapse topology with Cohen
space. This file establishes the complete factor embeddings and dense product
conditions; it makes no claim of elementary transfer along those embeddings. -/

namespace Scotts.Cohen.CollapseProduct

open Set Flypitch Flypitch.Regular Flypitch.RegularOpens

universe u v
variable (X Y : Type u) (I : Type v)
variable [Nonempty (X → Y)]

local instance collapseTopology : TopologicalSpace (X → Y) := collapseSpace X Y

abbrev Algebra := Scotts.Forcing.ProductAlgebra.Algebra (X → Y) (Set I)

noncomputable def collapseHom : CompleteLatticeHom (CollapseAlgebra X Y) (Algebra X Y I) :=
  Scotts.Forcing.ProductAlgebra.leftHom

noncomputable def cohenHom : CompleteLatticeHom (Scotts.Cohen.Algebra I) (Algebra X Y I) :=
  Scotts.Forcing.ProductAlgebra.rightHom

theorem collapseHom_injective : Function.Injective (collapseHom X Y I) :=
  Scotts.Forcing.ProductAlgebra.leftHom_injective

theorem cohenHom_injective : Function.Injective (cohenHom X Y I) :=
  Scotts.Forcing.ProductAlgebra.rightHom_injective

@[simp] theorem collapseHom_val (b : CollapseAlgebra X Y) :
    (collapseHom X Y I b).val = Prod.fst ⁻¹' b.val := rfl

omit [Nonempty (X → Y)] in
@[simp] theorem cohenHom_val (b : Scotts.Cohen.Algebra I) :
    (cohenHom X Y I b).val = Prod.snd ⁻¹' b.val := rfl

@[simp] theorem collapseHom_compl (b : CollapseAlgebra X Y) :
    collapseHom X Y I bᶜ = (collapseHom X Y I b)ᶜ :=
  Scotts.Forcing.ProductAlgebra.leftHom_compl b

omit [Nonempty (X → Y)] in
@[simp] theorem cohenHom_compl (b : Scotts.Cohen.Algebra I) :
    cohenHom X Y I bᶜ = (cohenHom X Y I b)ᶜ :=
  Scotts.Forcing.ProductAlgebra.rightHom_compl b

variable {X Y I}

theorem factors_inf_pos_iff (b : CollapseAlgebra X Y) (c : Scotts.Cohen.Algebra I) :
    ⊥ < collapseHom X Y I b ⊓ cohenHom X Y I c ↔ ⊥ < b ∧ ⊥ < c :=
  Scotts.Forcing.ProductAlgebra.rectangle_pos_iff b c

noncomputable def conditionValue (p : CollapsePoset X Y (Order.succ Cardinal.aleph0))
    (q : Condition I) : Algebra X Y I :=
  Scotts.Forcing.ProductAlgebra.rectangle (collapseInclusion p) q.value

omit [Nonempty (X → Y)] in
@[simp] theorem conditionValue_val (p : CollapsePoset X Y (Order.succ Cardinal.aleph0))
    (q : Condition I) :
    (conditionValue p q).val = CollapsePoset.principalOpen p ×ˢ q.cylinder := rfl

theorem conditionValue_pos
    (p : CollapsePoset X Y (Order.succ Cardinal.aleph0)) (q : Condition I) :
    ⊥ < conditionValue p q := by
  apply (Scotts.Forcing.ProductAlgebra.rectangle_pos_iff _ _).mpr
  exact ⟨nonzero_of_mem_DenseOmegaClosed principalOpens_denseOmegaClosed (Set.mem_range_self p),
    q.value_pos⟩

theorem exists_condition_below (b : Algebra X Y I) (hb : ⊥ < b) :
    ∃ p : CollapsePoset X Y (Order.succ Cardinal.aleph0),
      ∃ q : Condition I, conditionValue p q ≤ b := by
  obtain ⟨U, V, hU, hV, hUV⟩ :=
    Scotts.Forcing.ProductAlgebra.exists_positive_rectangle_below b hb
  obtain ⟨p, hp⟩ := collapsePoset_dense (b := U) hU
  obtain ⟨q, hq⟩ := Scotts.Cohen.exists_condition_below hV
  refine ⟨p, q, le_trans ?_ hUV⟩
  exact inf_le_inf (OrderHomClass.monotone (collapseHom X Y I) hp)
    (OrderHomClass.monotone (cohenHom X Y I) hq)

theorem eq_iSup_conditions (b : Algebra X Y I) :
    b = ⨆ p : {p : CollapsePoset X Y (Order.succ Cardinal.aleph0) × Condition I //
      conditionValue p.1 p.2 ≤ b}, conditionValue p.val.1 p.val.2 := by
  apply le_antisymm
  · by_contra h
    have hpos : ⊥ < b ⊓ (⨆ p : {p : CollapsePoset X Y (Order.succ Cardinal.aleph0) × Condition I //
        conditionValue p.1 p.2 ≤ b}, conditionValue p.val.1 p.val.2)ᶜ := by
      exact bot_lt_iff_ne_bot.mpr (fun he => h ((le_compl_iff_disjoint_right.mpr
        (disjoint_iff_inf_le.mpr he.le)).trans_eq (compl_compl _)))
    obtain ⟨p, q, hpq⟩ := exists_condition_below _ hpos
    have hmem : conditionValue p q ≤ b := hpq.trans inf_le_left
    have hs := le_iSup (fun a : {a : CollapsePoset X Y (Order.succ Cardinal.aleph0) × Condition I //
      conditionValue a.1 a.2 ≤ b} => conditionValue a.val.1 a.val.2) ⟨(p, q), hmem⟩
    have hz : conditionValue p q ≤ ⊥ :=
      (le_inf hs (hpq.trans inf_le_right)).trans_eq inf_compl_eq_bot
    exact not_le_of_gt (conditionValue_pos p q) hz
  · exact iSup_le fun p => p.property

end Scotts.Cohen.CollapseProduct
end Mod_Scotts_Cohen_CollapseProduct

section Mod_Scotts_Forcing_ProductAutomorphisms
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! Full Boolean automorphisms of either factor lift to the actual product
completion. The construction uses the order-dense positive rectangles, without
assuming that the factor automorphisms are induced by point homeomorphisms. -/

namespace Scotts.Forcing.ProductAlgebra

open Set Flypitch Flypitch.RegularOpens

universe u v
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
variable [Nonempty X] [Nonempty Y]

theorem rectangle_le_iff {a c : RegularOpens X} {b d : RegularOpens Y}
    (ha : ⊥ < a) (hb : ⊥ < b) : rectangle a b ≤ rectangle c d ↔ a ≤ c ∧ b ≤ d :=
  Set.prod_subset_prod_iff' (Set.prod_nonempty_iff.mpr ⟨bot_lt_iff.mp ha, bot_lt_iff.mp hb⟩)

abbrev PositiveFactors (X : Type u) (Y : Type v)
    [TopologicalSpace X] [TopologicalSpace Y] :=
  {a : RegularOpens X // ⊥ < a} × {b : RegularOpens Y // ⊥ < b}

noncomputable def positiveRectangle (p : PositiveFactors X Y) : Algebra X Y :=
  rectangle p.1.val p.2.val

theorem positiveRectangle_le_iff (p q : PositiveFactors X Y) :
    positiveRectangle p ≤ positiveRectangle q ↔ p ≤ q :=
  rectangle_le_iff p.1.property p.2.property

theorem positiveRectangle_injective : Function.Injective (positiveRectangle (X := X) (Y := Y)) := by
  intro p q he
  exact le_antisymm ((positiveRectangle_le_iff p q).mp he.le)
    ((positiveRectangle_le_iff q p).mp he.ge)

theorem positiveDense_rectangles :
    PositiveDense (Set.range (positiveRectangle (X := X) (Y := Y))) := by
  constructor
  · rintro ⟨_, p, rfl⟩
    exact (rectangle_pos_iff _ _).mpr ⟨p.1.property, p.2.property⟩
  · intro b hb
    obtain ⟨a, c, ha, hc, hbc⟩ := exists_positive_rectangle_below b hb
    exact ⟨⟨rectangle a c, ⟨(⟨a, ha⟩, ⟨c, hc⟩), rfl⟩⟩, hbc⟩

noncomputable def positiveRectangleIso :
    PositiveFactors X Y ≃o Set.range (positiveRectangle (X := X) (Y := Y)) where
  toEquiv := Equiv.ofInjective _ positiveRectangle_injective
  map_rel_iff' := positiveRectangle_le_iff _ _

private noncomputable def positiveAuto {β : Type*} [CompleteBooleanAlgebra β]
    (σ : β ≃o β) : {a : β // ⊥ < a} ≃o {a : β // ⊥ < a} where
  toFun a := ⟨σ a.val, by simpa only [map_bot] using σ.strictMono a.property⟩
  invFun a := ⟨σ.symm a.val, by simpa only [map_bot] using σ.symm.strictMono a.property⟩
  left_inv a := Subtype.ext (σ.symm_apply_apply a.val)
  right_inv a := Subtype.ext (σ.apply_symm_apply a.val)
  map_rel_iff' := σ.le_iff_le

private noncomputable def factorAuto (σ : RegularOpens X ≃o RegularOpens X)
    (τ : RegularOpens Y ≃o RegularOpens Y) : PositiveFactors X Y ≃o PositiveFactors X Y where
  toFun p := (positiveAuto σ p.1, positiveAuto τ p.2)
  invFun p := ((positiveAuto σ).symm p.1, (positiveAuto τ).symm p.2)
  left_inv p := Prod.ext ((positiveAuto σ).symm_apply_apply p.1)
    ((positiveAuto τ).symm_apply_apply p.2)
  right_inv p := Prod.ext ((positiveAuto σ).apply_symm_apply p.1)
    ((positiveAuto τ).apply_symm_apply p.2)
  map_rel_iff' := by
    intro p q
    exact and_congr (positiveAuto σ).le_iff_le (positiveAuto τ).le_iff_le

noncomputable def productAuto (σ : RegularOpens X ≃o RegularOpens X)
    (τ : RegularOpens Y ≃o RegularOpens Y) : Algebra X Y ≃o Algebra X Y :=
  denseOrderIso positiveDense_rectangles positiveDense_rectangles
    (positiveRectangleIso.symm.trans ((factorAuto σ τ).trans positiveRectangleIso))

theorem productAuto_positive_rectangle (σ : RegularOpens X ≃o RegularOpens X)
    (τ : RegularOpens Y ≃o RegularOpens Y) (a : RegularOpens X) (b : RegularOpens Y)
    (ha : ⊥ < a) (hb : ⊥ < b) :
    productAuto σ τ (rectangle a b) = rectangle (σ a) (τ b) := by
  let p : PositiveFactors X Y := (⟨a, ha⟩, ⟨b, hb⟩)
  have he := denseOrderIso_apply positiveDense_rectangles positiveDense_rectangles
    (positiveRectangleIso.symm.trans ((factorAuto σ τ).trans positiveRectangleIso))
    (positiveRectangleIso p)
  simp only [OrderIso.trans_apply, OrderIso.symm_apply_apply] at he
  exact he

omit [Nonempty X] [Nonempty Y] in
@[simp] theorem rectangle_bot_left (b : RegularOpens Y) : rectangle (⊥ : RegularOpens X) b = ⊥ := by
  unfold rectangle
  rw [map_bot, bot_inf_eq]

omit [Nonempty X] [Nonempty Y] in
@[simp] theorem rectangle_bot_right (a : RegularOpens X) : rectangle a (⊥ : RegularOpens Y) = ⊥ := by
  unfold rectangle
  rw [map_bot, inf_bot_eq]

omit [Nonempty X] [Nonempty Y] in
@[simp] theorem rectangle_top_left (b : RegularOpens Y) :
    rectangle (⊤ : RegularOpens X) b = rightHom (X := X) b := by
  unfold rectangle
  rw [map_top, top_inf_eq]

omit [Nonempty X] [Nonempty Y] in
@[simp] theorem rectangle_top_right (a : RegularOpens X) :
    rectangle a (⊤ : RegularOpens Y) = leftHom (Y := Y) a := by
  unfold rectangle
  rw [map_top, inf_top_eq]

@[simp] theorem productAuto_rectangle (σ : RegularOpens X ≃o RegularOpens X)
    (τ : RegularOpens Y ≃o RegularOpens Y) (a : RegularOpens X) (b : RegularOpens Y) :
    productAuto σ τ (rectangle a b) = rectangle (σ a) (τ b) := by
  by_cases ha : a = ⊥
  · subst a; simp only [rectangle_bot_left, map_bot]
  by_cases hb : b = ⊥
  · subst b; simp only [rectangle_bot_right, map_bot]
  exact productAuto_positive_rectangle σ τ a b (bot_lt_iff_ne_bot.mpr ha) (bot_lt_iff_ne_bot.mpr hb)

@[simp] theorem productAuto_leftHom (σ : RegularOpens X ≃o RegularOpens X)
    (τ : RegularOpens Y ≃o RegularOpens Y) (a : RegularOpens X) :
    productAuto σ τ (leftHom (Y := Y) a) = leftHom (Y := Y) (σ a) := by
  simpa only [map_top, rectangle_top_right] using productAuto_rectangle σ τ a ⊤

@[simp] theorem productAuto_rightHom (σ : RegularOpens X ≃o RegularOpens X)
    (τ : RegularOpens Y ≃o RegularOpens Y) (b : RegularOpens Y) :
    productAuto σ τ (rightHom (X := X) b) = rightHom (X := X) (τ b) := by
  simpa only [map_top, rectangle_top_left] using productAuto_rectangle σ τ ⊤ b

omit [Nonempty X] [Nonempty Y] in
/-- The factor actions determine the completed automorphism uniquely. -/
theorem orderIso_ext_factors (σ τ : Algebra X Y ≃o Algebra X Y)
    (hl : ∀ a, σ (leftHom a) = τ (leftHom a))
    (hr : ∀ b, σ (rightHom b) = τ (rightHom b)) : σ = τ := by
  apply OrderIso.ext
  funext b
  conv_lhs => rw [eq_iSup_rectangles b]
  conv_rhs => rw [eq_iSup_rectangles b]
  simp only [OrderIso.map_iSup, rectangle, map_inf, hl, hr]

@[simp] theorem productAuto_refl :
    productAuto (OrderIso.refl (RegularOpens X)) (OrderIso.refl (RegularOpens Y)) =
      OrderIso.refl (Algebra X Y) := by
  apply orderIso_ext_factors <;> intro a <;> simp only [productAuto_leftHom,
    productAuto_rightHom, OrderIso.refl_apply]

theorem productAuto_trans (σ₁ σ₂ : RegularOpens X ≃o RegularOpens X)
    (τ₁ τ₂ : RegularOpens Y ≃o RegularOpens Y) :
    (productAuto σ₁ τ₁).trans (productAuto σ₂ τ₂) = productAuto (σ₁.trans σ₂) (τ₁.trans τ₂) := by
  apply orderIso_ext_factors <;> intro a <;>
    simp only [OrderIso.trans_apply, productAuto_leftHom, productAuto_rightHom]

@[simp] theorem productAuto_symm (σ : RegularOpens X ≃o RegularOpens X)
    (τ : RegularOpens Y ≃o RegularOpens Y) :
    (productAuto σ τ).symm = productAuto σ.symm τ.symm := by
  apply orderIso_ext_factors
  · intro a
    apply (productAuto σ τ).injective
    simp only [OrderIso.apply_symm_apply, productAuto_leftHom, OrderIso.apply_symm_apply]
  · intro b
    apply (productAuto σ τ).injective
    simp only [OrderIso.apply_symm_apply, productAuto_rightHom, OrderIso.apply_symm_apply]

noncomputable def leftAuto (σ : RegularOpens X ≃o RegularOpens X) : Algebra X Y ≃o Algebra X Y :=
  productAuto σ (OrderIso.refl (RegularOpens Y))

noncomputable def rightAuto (τ : RegularOpens Y ≃o RegularOpens Y) : Algebra X Y ≃o Algebra X Y :=
  productAuto (OrderIso.refl (RegularOpens X)) τ

@[simp] theorem leftAuto_leftHom (σ : RegularOpens X ≃o RegularOpens X) (a : RegularOpens X) :
    leftAuto (Y := Y) σ (leftHom a) = leftHom (σ a) := productAuto_leftHom _ _ _

@[simp] theorem leftAuto_rightHom (σ : RegularOpens X ≃o RegularOpens X) (b : RegularOpens Y) :
    leftAuto (Y := Y) σ (rightHom b) = rightHom b := productAuto_rightHom _ _ _

@[simp] theorem rightAuto_leftHom (τ : RegularOpens Y ≃o RegularOpens Y) (a : RegularOpens X) :
    rightAuto (X := X) τ (leftHom a) = leftHom a := productAuto_leftHom _ _ _

@[simp] theorem rightAuto_rightHom (τ : RegularOpens Y ≃o RegularOpens Y) (b : RegularOpens Y) :
    rightAuto (X := X) τ (rightHom b) = rightHom (τ b) := productAuto_rightHom _ _ _

theorem leftAuto_injective :
    Function.Injective (leftAuto (X := X) (Y := Y)) := by
  intro σ τ he
  apply OrderIso.ext
  funext a
  apply leftHom_injective (Y := Y)
  have h := congrArg (fun g : Algebra X Y ≃o Algebra X Y => g (leftHom a)) he
  simpa only [leftAuto_leftHom] using h

theorem rightAuto_injective :
    Function.Injective (rightAuto (X := X) (Y := Y)) := by
  intro σ τ he
  apply OrderIso.ext
  funext a
  apply rightHom_injective (X := X)
  have h := congrArg (fun g : Algebra X Y ≃o Algebra X Y => g (rightHom a)) he
  simpa only [rightAuto_rightHom] using h

theorem leftAuto_trans (σ τ : RegularOpens X ≃o RegularOpens X) :
    (leftAuto (Y := Y) σ).trans (leftAuto (Y := Y) τ) = leftAuto (Y := Y) (σ.trans τ) := by
  apply orderIso_ext_factors <;> intro a <;>
    simp only [OrderIso.trans_apply, leftAuto_leftHom, leftAuto_rightHom]

theorem rightAuto_trans (σ τ : RegularOpens Y ≃o RegularOpens Y) :
    (rightAuto (X := X) σ).trans (rightAuto (X := X) τ) = rightAuto (X := X) (σ.trans τ) := by
  apply orderIso_ext_factors <;> intro a <;>
    simp only [OrderIso.trans_apply, rightAuto_leftHom, rightAuto_rightHom]

@[simp] theorem leftAuto_symm (σ : RegularOpens X ≃o RegularOpens X) :
    (leftAuto (Y := Y) σ).symm = leftAuto (Y := Y) σ.symm := by
  exact productAuto_symm σ (OrderIso.refl _)

@[simp] theorem rightAuto_symm (τ : RegularOpens Y ≃o RegularOpens Y) :
    (rightAuto (X := X) τ).symm = rightAuto (X := X) τ.symm := by
  exact productAuto_symm (OrderIso.refl _) τ

theorem leftAuto_rightAuto_commute (σ : RegularOpens X ≃o RegularOpens X)
    (τ : RegularOpens Y ≃o RegularOpens Y) :
    (leftAuto σ).trans (rightAuto τ) = (rightAuto τ).trans (leftAuto σ) := by
  apply orderIso_ext_factors <;> intro a <;>
    simp only [OrderIso.trans_apply, leftAuto_leftHom, leftAuto_rightHom,
      rightAuto_leftHom, rightAuto_rightHom]

end Scotts.Forcing.ProductAlgebra
end Mod_Scotts_Forcing_ProductAutomorphisms

section Mod_Scotts_Arithmetic_StandardSystem
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Saturation and binary standard systems

Every finite binary pattern is represented by a natural number. The standard
`n`-th binary digit is expressed by an actual first-order formula: a finite
disjunction of `∃ q, x = 2^(n+1) • q + (2^n + r)` for `r < 2^n`.
This uses only `(0, 1, +)`, and all multiplication by a fixed numeral is
repeated addition in the syntax.

The final theorem proves that a countably saturated elementary extension
realizes every subset of the standard naturals. No saturation-existence,
forcing, ordinal-definability, or relative-consistency result is asserted.
-/

open FirstOrder FirstOrder.Language

namespace Scotts.Arithmetic

open Scotts.ModelTheory

/-- Every finite set is exactly the set of nonzero bits of a natural number. -/
theorem exists_nat_bits (s : Finset ℕ) :
    ∃ m : ℕ, ∀ n, m.testBit n = true ↔ n ∈ s := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨m, hm⟩ := ih
    refine ⟨m ||| 2 ^ a, ?_⟩
    intro n
    rw [Nat.testBit_lor, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq, hm]
    constructor
    · rintro (h | h)
      · exact Finset.mem_insert_of_mem h
      · exact Finset.mem_insert.mpr (Or.inl h.symm)
    · intro h
      rcases Finset.mem_insert.mp h with h | h
      · exact Or.inr h.symm
      · exact Or.inl h

/-- Every finite part of every real is realized by the ordinary binary digits
of a standard natural number. -/
theorem finite_binary_patterns_nat (r : Set ℕ) (s : Finset ℕ) :
    ∃ m : ℕ, ∀ n ∈ s, (m.testBit n = true ↔ n ∈ r) := by
  classical
  obtain ⟨m, hm⟩ := exists_nat_bits (s.filter (fun n => n ∈ r))
  exact ⟨m, fun n hn => by simpa [hn] using hm n⟩

/-- A concrete first-order formula for the standard `n`-th binary digit. -/
noncomputable def digitFormula (n : ℕ) : Language.presburger.Formula Unit :=
  Formula.iSup fun r : Fin (2 ^ n) =>
    ((Term.var (Sum.inl ()) : Language.presburger.Term (Unit ⊕ Fin 1)).bdEqual
      ((2 ^ (n + 1)) • Term.var (Sum.inr 0) +
        ((2 ^ n + r.val : ℕ) : Language.presburger.Term (Unit ⊕ Fin 1)))).ex

/-- The arithmetic meaning of the displayed digit formula in `ℕ`. -/
theorem realize_digitFormula_exists (n m : ℕ) :
    (digitFormula n).Realize (fun _ => m) ↔
      ∃ r : Fin (2 ^ n), ∃ q : ℕ, m = 2 ^ (n + 1) * q + (2 ^ n + r.val) := by
  simp [digitFormula, Formula.iSup, Formula.Realize, Fin.snoc]

/-- Euclidean division identifies the concrete formula with Lean's binary
digit operation on the standard naturals. -/
theorem realize_digitFormula_nat (n m : ℕ) :
    (digitFormula n).Realize (fun _ => m) ↔ m.testBit n = true := by
  rw [realize_digitFormula_exists, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
  have hp : 0 < 2 ^ n := Nat.two_pow_pos n
  constructor
  · rintro ⟨r, q, rfl⟩
    have heq : 2 ^ (n + 1) * q + (2 ^ n + r.val) =
        2 ^ n * (2 * q + 1) + r.val := by
      rw [pow_succ]
      ring
    rw [heq, Nat.mul_add_div hp, Nat.div_eq_of_lt r.isLt]
    simp
  · intro h
    refine ⟨⟨m % 2 ^ n, Nat.mod_lt m hp⟩, (m / 2 ^ n) / 2, ?_⟩
    have hquot := Nat.mod_add_div (m / 2 ^ n) 2
    rw [h] at hquot
    have hdiv := Nat.mod_add_div m (2 ^ n)
    calc
      m = m % 2 ^ n + 2 ^ n * (m / 2 ^ n) := hdiv.symm
      _ = m % 2 ^ n + 2 ^ n * (1 + 2 * ((m / 2 ^ n) / 2)) :=
        congrArg (fun x => m % 2 ^ n + 2 ^ n * x) hquot.symm
      _ = 2 ^ (n + 1) * ((m / 2 ^ n) / 2) +
          (2 ^ n + (⟨m % 2 ^ n, Nat.mod_lt m hp⟩ : Fin (2 ^ n)).val) := by
        rw [pow_succ]
        ring

/-- The concrete digit formulas have all finite binary patterns in `ℕ`. -/
theorem finite_digitFormula_patterns_nat (r : Set ℕ) (s : Finset ℕ) :
    ∃ m : ℕ, ∀ n ∈ s,
      ((digitFormula n).Realize (fun _ => m) ↔ n ∈ r) := by
  obtain ⟨m, hm⟩ := finite_binary_patterns_nat r s
  exact ⟨m, fun n hn => (realize_digitFormula_nat n m).trans (hm n hn)⟩

universe u v w

/-- The external standard system read by a sequence of actual unary formulas.
For a binary digit sequence, this is precisely its binary standard system. -/
def standardSystem {L : Language.{u, v}} (M : Type w) [L.Structure M]
    (φ : ℕ → L.Formula Unit) : Set (Set ℕ) :=
  Set.range (fun m : M => {n | (φ n).Realize (fun _ => m)})

/-- Generic arithmetic transfer: if actual unary formulas agree with the
standard binary digits in `ℕ`, then saturation of an elementary extension
makes their external standard system full. -/
theorem full_standardSystem_of_nat_digits
    {L : Language.{u, v}} {M : Type w} [L.Structure ℕ] [L.Structure M]
    (φ : ℕ → L.Formula Unit)
    (hdigits : ∀ n m : ℕ, (φ n).Realize (fun _ => m) ↔ m.testBit n = true)
    (e : ℕ ↪ₑ[L] M) (hM : CountablySaturated L M) :
    standardSystem M φ = Set.univ := by
  apply Set.eq_univ_of_forall
  intro r
  have hf : ∀ s : Finset ℕ, ∃ a : ℕ,
      ∀ n ∈ s, ((φ n).Realize (fun _ => a) ↔ n ∈ r) := by
    intro s
    obtain ⟨a, ha⟩ := finite_binary_patterns_nat r s
    exact ⟨a, fun n hn => (hdigits n a).trans (ha n hn)⟩
  obtain ⟨m, hm⟩ := hM.realize_binary_pattern φ r
    (finite_binary_patterns_of_elementaryEmbedding e φ r hf)
  exact ⟨m, Set.ext hm⟩

/-- The full binary standard-system theorem for the explicitly constructed
digit formulas in the Presburger reduct of arithmetic. -/
theorem full_standardSystem_of_countablySaturated
    {M : Type w} [Language.presburger.Structure M]
    (e : ℕ ↪ₑ[Language.presburger] M)
    (hM : CountablySaturated Language.presburger M) :
    standardSystem M digitFormula = Set.univ :=
  full_standardSystem_of_nat_digits digitFormula realize_digitFormula_nat e hM

end Scotts.Arithmetic
end Mod_Scotts_Arithmetic_StandardSystem

section Mod_Scotts_ModelTheory_CountableParameterSaturation
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Saturation over countable parameter sets. In a countable language this
is the customary partial-one-type formulation of aleph-one saturation.
Unlike merely realizing parameter-free types, it fixes every named parameter.
The theorem below proves equivalence to the predicate used in the project. -/

open FirstOrder FirstOrder.Language

namespace Scotts.ModelTheory

universe u v w z

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

def RealizesOver {A : Type z} (a : A → M) (x : M) (φ : L.Formula (A ⊕ Unit)) : Prop :=
  φ.Realize (Sum.elim a (fun _ => x))

def FinitelySatisfiableOver {A : Type z} (a : A → M)
    (p : Set (L.Formula (A ⊕ Unit))) : Prop :=
  ∀ s : Finset (L.Formula (A ⊕ Unit)), (↑s : Set _) ⊆ p →
    ∃ x : M, ∀ φ ∈ s, RealizesOver a x φ

theorem CountablySaturated.realize_over (h : CountablySaturated L M)
    {A : Type z} (a : A → M) (p : Set (L.Formula (A ⊕ Unit))) (hp : p.Countable)
    (hf : FinitelySatisfiableOver a p) : ∃ x : M, ∀ φ ∈ p, RealizesOver a x φ := by
  classical
  let f : L.Formula (A ⊕ Unit) → L.Formula (M ⊕ Unit) :=
    fun φ => φ.relabel (Sum.map a id)
  have hr (φ : L.Formula (A ⊕ Unit)) (x : M) :
      RealizesWithParameters x (f φ) ↔ RealizesOver a x φ := by
    simp only [RealizesWithParameters, RealizesOver, f, Formula.realize_relabel]
    apply Iff.of_eq
    apply congrArg φ.Realize
    funext i
    cases i <;> rfl
  have hfin : FinitelySatisfiableIn (f '' p) := by
    intro s hs
    have hpre : ∀ ψ : s, ∃ φ, φ ∈ p ∧ f φ = ψ.val := fun ψ => hs ψ.property
    choose g hgp hgf using hpre
    obtain ⟨x, hx⟩ := hf (Finset.univ.image g) (by
      intro φ hφ
      obtain ⟨ψ, _, rfl⟩ := Finset.mem_image.mp hφ
      exact hgp ψ)
    refine ⟨x, ?_⟩
    intro ψ hψ
    let ψ' : s := ⟨ψ, hψ⟩
    have hreal := (hr (g ψ') x).mpr (hx (g ψ')
      (Finset.mem_image.mpr ⟨ψ', Finset.mem_univ _, rfl⟩))
    simpa only [hgf ψ'] using hreal
  obtain ⟨x, hx⟩ := h (f '' p) (hp.image f) hfin
  exact ⟨x, fun φ hφ => (hr φ x).mp (hx (f φ) ⟨φ, hφ, rfl⟩)⟩

/-- All finitely satisfiable one-types over every countable parameter subset.
There is deliberately no separate countability assumption on the type. -/
def CountableParameterSaturated (L : Language.{u, v}) (M : Type w) [L.Structure M] : Prop :=
  ∀ A : Set M, A.Countable → ∀ p : Set (L.Formula (A ⊕ Unit)),
    FinitelySatisfiableOver (Subtype.val : A → M) p →
      ∃ x : M, ∀ φ ∈ p, RealizesOver (Subtype.val : A → M) x φ

theorem CountablySaturated.countableParameterSaturated [Countable L.Symbols]
    (h : CountablySaturated L M) : CountableParameterSaturated L M := by
  intro A hA p hf
  let := hA.to_subtype
  exact h.realize_over Subtype.val p (Set.to_countable p) hf

theorem CountableParameterSaturated.countablySaturated
    (h : CountableParameterSaturated L M) : CountablySaturated L M := by
  classical
  intro p hp hf
  let := hp.to_subtype
  let A : Set M := ⋃ φ : p, (↑φ.val.freeVarFinset.toLeft : Set M)
  have hA : A.Countable := Set.countable_iUnion fun φ : p => φ.val.freeVarFinset.toLeft.countable_toSet
  have hmem (φ : p) (m : M) (hm : Sum.inl m ∈ φ.val.freeVarFinset) : m ∈ A :=
    Set.mem_iUnion.mpr ⟨φ, Finset.mem_toLeft.mpr hm⟩
  let label (φ : p) : φ.val.freeVarFinset → A ⊕ Unit := fun a => match ha : a.val with
    | .inl m => .inl ⟨m, hmem φ m (ha ▸ a.property)⟩
    | .inr u => .inr u
  let f (φ : p) : L.Formula (A ⊕ Unit) := φ.val.restrictFreeVar (label φ)
  have hr (φ : p) (x : M) : RealizesOver Subtype.val x (f φ) ↔
      RealizesWithParameters x φ.val := by
    apply BoundedFormula.realize_restrictFreeVar _
    rintro ⟨a, ha⟩
    cases a with
    | inl m => simp [label]
    | inr u => simp [label]
  have hfin : FinitelySatisfiableOver (Subtype.val : A → M) (Set.range f) := by
    intro s hs
    have hpre : ∀ ψ : s, ∃ φ : p, f φ = ψ.val := fun ψ => hs ψ.property
    choose g hg using hpre
    obtain ⟨x, hx⟩ := hf (Finset.univ.image fun ψ : s => (g ψ).val) (by
      intro φ hφ
      obtain ⟨ψ, _, rfl⟩ := Finset.mem_image.mp hφ
      exact (g ψ).property)
    refine ⟨x, ?_⟩
    intro ψ hψ
    let ψ' : s := ⟨ψ, hψ⟩
    have hreal := (hr (g ψ') x).mpr (hx (g ψ').val
      (Finset.mem_image.mpr ⟨ψ', Finset.mem_univ _, rfl⟩))
    simpa only [hg ψ'] using hreal
  obtain ⟨x, hx⟩ := h A hA (Set.range f) hfin
  exact ⟨x, fun φ hφ => (hr ⟨φ, hφ⟩ x).mp (hx (f ⟨φ, hφ⟩) ⟨⟨φ, hφ⟩, rfl⟩)⟩

theorem countablySaturated_iff_countableParameterSaturated [Countable L.Symbols] :
    CountablySaturated L M ↔ CountableParameterSaturated L M :=
  ⟨CountablySaturated.countableParameterSaturated, CountableParameterSaturated.countablySaturated⟩

end Scotts.ModelTheory
end Mod_Scotts_ModelTheory_CountableParameterSaturation


