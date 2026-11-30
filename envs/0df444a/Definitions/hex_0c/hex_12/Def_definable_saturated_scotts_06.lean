-- Prove2me | Definitions.hex_0c.hex_12.Def_definable_saturated_scotts_06
-- name    : definable_saturated_scotts_06
-- status  : Definition
-- author  : @kmehltretter82
-- created : 2026-11-30T03:08:49.579919+00:00
-- url     : https://prove2.me/theorems/0c1213cd-e9d7-4dc4-a3a4-0a322526d576
-- title:
--   Definable saturated arithmetic: forcing and category library (part 06)
-- statement:
--   Part 06 of the Collapse-Cohen forcing, internal saturated ultrapower, and hereditary category-obstruction development proving the relative consistency of CH with a definable saturated arithmetic isomorphism type having no ordinal-definable copy.
--
--   Includes topologically ordered modules: Scotts.Forcing.EventualAutomorphismLimits, Scotts.Forcing.BalancedSplit, Scotts.Forcing.CompleteInterior, Scotts.Forcing.ProjectionTreeDensity, Scotts.Forcing.LocalCertificateFusion, Scotts.Forcing.FirstWitness, Scotts.Forcing.ProductClosedCCC, Scotts.Arithmetic.Reduct, ... (13 modules).
--
--   **Formalization Note.** Ported under Apache-2.0 from Elliot Glazer's `definable-saturated` (commit `e683bba9e758323b43dd1d6206ed2f6fc9510f06`), reusing `Def_definable_saturated_arithmetic` and `Def_CH_Cohen_Library10`.
-- source:
--   https://github.com/elliotglazer/definable-saturated/tree/e683bba9e758323b43dd1d6206ed2f6fc9510f06/Scotts

import Definitions.hex_5a.hex_8d.Def_definable_saturated_arithmetic
import Definitions.hex_da.hex_77.Def_definable_saturated_erdos501
import Definitions.hex_d8.hex_40.Def_definable_saturated_scotts_05
import Mathlib.Data.Countable.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.PFun
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Countable
import Mathlib.Data.Set.Prod
import Mathlib.ModelTheory.Arithmetic.Presburger.Basic
import Mathlib.ModelTheory.ElementaryMaps
import Mathlib.ModelTheory.Encoding
import Mathlib.ModelTheory.Semantics
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.GaloisConnection.Basic
import Mathlib.Order.Hom.BoundedLattice
import Mathlib.Order.Hom.CompleteLattice
import Mathlib.Order.SetNotation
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
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.Sets.Opens

/-!
Ported from Elliot Glazer's Apache-2.0 formalization `definable-saturated`
(commit `e683bba9e758323b43dd1d6206ed2f6fc9510f06`) and `erdos501` / `Flypitch4`
(Jesse Han and Floris van Doorn, Lean 4 port by Ian Klatzco, Apache-2.0).
-/

section Mod_Scotts_Forcing_EventualAutomorphismLimits
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Completing actual automorphisms on their eventually stable positive values.
The source and image unions must be dense; these hypotheses are explicit.
No stage labels, forcing closure, or coordinate-coverage theorem is assumed. -/

namespace Scotts.Forcing.EventualAutomorphismLimits

universe u v w
variable {β : Type u} [CompleteBooleanAlgebra β]
variable {K : Type v} [SemilatticeSup K]

/-- Positive values on which every later automorphism agrees with this stage. -/
def stable (σ : K → β ≃o β) (k : K) : Set β :=
  {b | ⊥ < b ∧ ∀ j, k ≤ j → σ j b = σ k b}

def target (σ : K → β ≃o β) (k : K) : Set β := σ k '' stable σ k

def stableUnion (σ : K → β ≃o β) : Set β := ⋃ k, stable σ k

def targetUnion (σ : K → β ≃o β) : Set β := ⋃ k, target σ k

theorem stable_mono (σ : K → β ≃o β) : Monotone (stable σ) := by
  intro k l hkl b hb
  exact ⟨hb.1, fun j hlj => (hb.2 j (hkl.trans hlj)).trans (hb.2 l hkl).symm⟩

theorem target_mono (σ : K → β ≃o β) : Monotone (target σ) := by
  intro k l hkl b hb
  obtain ⟨a, ha, rfl⟩ := hb
  exact ⟨a, stable_mono σ hkl ha, ha.2 l hkl⟩

noncomputable def stageIso (σ : K → β ≃o β) (k : K) : stable σ k ≃o target σ k where
  toFun a := ⟨σ k a.val, Set.mem_image_of_mem (σ k) a.property⟩
  invFun b := ⟨(σ k).symm b.val, by
    obtain ⟨a, ha, he⟩ := b.property
    rw [← he, OrderIso.symm_apply_apply]
    exact ha⟩
  left_inv a := Subtype.ext ((σ k).symm_apply_apply a.val)
  right_inv b := Subtype.ext ((σ k).apply_symm_apply b.val)
  map_rel_iff' := by
    intro a b
    exact (σ k).le_iff_le

/-- An actual coherent system of subsets of the original Boolean algebra. -/
noncomputable def system (σ : K → β ≃o β) : CoherentSystem β β K where
  source := stable σ
  target := target σ
  source_mono := stable_mono σ
  target_mono := target_mono σ
  iso := stageIso σ
  coherent := fun _i j hij a => a.property.2 j hij

theorem stableUnion_positive (σ : K → β ≃o β) {b : β}
    (hb : b ∈ stableUnion σ) : ⊥ < b := by
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hb
  exact hk.1

theorem targetUnion_positive (σ : K → β ≃o β) {b : β}
    (hb : b ∈ targetUnion σ) : ⊥ < b := by
  obtain ⟨k, a, ha, rfl⟩ := Set.mem_iUnion.mp hb
  simpa only [map_bot] using (σ k).strictMono ha.1

/-- Inverse-stable values belong to the forward image system. -/
theorem inverseStable_subset_target (σ : K → β ≃o β) (k : K) :
    stable (fun j => (σ j).symm) k ⊆ target σ k := by
  intro b hb
  refine ⟨(σ k).symm b, ⟨?_, ?_⟩, (σ k).apply_symm_apply b⟩
  · simpa only [map_bot] using (σ k).symm.strictMono hb.1
  · intro j hkj
    calc
      σ j ((σ k).symm b) = σ j ((σ j).symm b) := congrArg (σ j) (hb.2 j hkj).symm
      _ = b := (σ j).apply_symm_apply b
      _ = σ k ((σ k).symm b) := ((σ k).apply_symm_apply b).symm

theorem targetUnion_dense_of_inverse (σ : K → β ≃o β)
    (hInv : PositiveDense (stableUnion (fun k => (σ k).symm))) :
    PositiveDense (targetUnion σ) := by
  constructor
  · intro b
    exact targetUnion_positive σ b.property
  · intro b hb
    obtain ⟨a, hab⟩ := hInv.dense b hb
    obtain ⟨k, hak⟩ := Set.mem_iUnion.mp a.property
    exact ⟨⟨a.val, Set.mem_iUnion.mpr ⟨k, inverseStable_subset_target σ k hak⟩⟩, hab⟩

/-- A completed Boolean order automorphism. Both density inputs remain visible. -/
noncomputable def complete (σ : K → β ≃o β)
    (hs : PositiveDense (stableUnion σ)) (ht : PositiveDense (targetUnion σ)) : β ≃o β :=
  (system σ).completeIso hs ht

theorem complete_apply (σ : K → β ≃o β)
    (hs : PositiveDense (stableUnion σ)) (ht : PositiveDense (targetUnion σ))
    (k : K) (b : β) (hb : b ∈ stable σ k) : complete σ hs ht b = σ k b :=
  (system σ).completeIso_apply hs ht k ⟨b, hb⟩

/-- Zero values are included in the usable agreement endpoint. -/
theorem complete_eq_of_stable (σ : K → β ≃o β)
    (hs : PositiveDense (stableUnion σ)) (ht : PositiveDense (targetUnion σ))
    (k : K) (b : β) (hb : ∀ j, k ≤ j → σ j b = σ k b) :
    complete σ hs ht b = σ k b := by
  by_cases hzero : b = ⊥
  · rw [hzero, map_bot, map_bot]
  · exact complete_apply σ hs ht k b ⟨bot_lt_iff_ne_bot.mpr hzero, hb⟩

theorem complete_unique (σ : K → β ≃o β)
    (hs : PositiveDense (stableUnion σ)) (ht : PositiveDense (targetUnion σ))
    (f : β ≃o β) (hf : ∀ k b, b ∈ stable σ k → f b = σ k b) :
    f = complete σ hs ht :=
  (system σ).completeIso_unique hs ht f (fun k b => hf k b.val b.property)

/-- Any value fixed by every stage is fixed by the completed automorphism. -/
theorem complete_fixed [Nonempty K] (σ : K → β ≃o β)
    (hs : PositiveDense (stableUnion σ)) (ht : PositiveDense (targetUnion σ))
    (b : β) (hb : ∀ k, σ k b = b) : complete σ hs ht b = b := by
  let k : K := Classical.choice inferInstance
  exact (complete_eq_of_stable σ hs ht k b
    (fun j _ => (hb j).trans (hb k).symm)).trans (hb k)

theorem complete_fixes_embedding [Nonempty K] {α : Type w} [CompleteBooleanAlgebra α]
    (σ : K → β ≃o β)
    (hs : PositiveDense (stableUnion σ)) (ht : PositiveDense (targetUnion σ))
    (L : CompleteLatticeHom α β) (hfix : ∀ k a, σ k (L a) = L a) (a : α) :
    complete σ hs ht (L a) = L a :=
  complete_fixed σ hs ht (L a) (fun k => hfix k a)

end Scotts.Forcing.EventualAutomorphismLimits
end Mod_Scotts_Forcing_EventualAutomorphismLimits

section Mod_Scotts_Forcing_BalancedSplit
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! A relative binary splitting calculation. Two disjoint pieces can be
replaced by a partition with equal full projection onto the base, provided an
independent split is available on their nonoverlapping projected parts. The
original piece remains expressible using the two new pieces and base values.
This is the finite step in the direct relative Cohen absorption construction. -/

namespace Scotts.Forcing

universe u v
variable {β : Type u} {γ : Type v}
  [CompleteBooleanAlgebra β] [CompleteBooleanAlgebra γ]

private theorem restrict_partition {a b c : γ} (ha : a ≤ c) (hb : b ≤ cᶜ) :
    (a ⊔ b) ⊓ c = a := by
  rw [inf_sup_right, inf_eq_left.mpr ha]
  have hbc : b ⊓ c = ⊥ := by
    apply le_antisymm _ bot_le
    exact (inf_le_inf_right c hb).trans_eq compl_inf_eq_bot
  rw [hbc, sup_bot_eq]

private theorem projected_three_parts (u v : β) :
    (u ⊓ v) ⊔ ((u ⊓ vᶜ) ⊔ (v ⊓ uᶜ)) = u ⊔ v := by
  rw [← sup_assoc, sup_inf_inf_compl, sup_inf_left, sup_compl_eq_top, inf_top_eq]

noncomputable def unsharedPiece (j : CompleteLatticeHom β γ) (a b : γ) : γ :=
  (a ⊓ (j (completeProjection j b))ᶜ) ⊔ (b ⊓ (j (completeProjection j a))ᶜ)

/-- The source pieces need only be disjoint. Fresh-coordinate projection
preservation will discharge the two explicit splitting hypotheses in Cohen
space. No atomlessness or absorption conclusion is assumed. -/
theorem exists_balanced_projection_split (j : CompleteLatticeHom β γ) (a b z : γ)
    (hab : Disjoint a b)
    (hz : completeProjection j (unsharedPiece j a b ⊓ z) =
      completeProjection j (unsharedPiece j a b))
    (hzc : completeProjection j (unsharedPiece j a b ⊓ zᶜ) =
      completeProjection j (unsharedPiece j a b)) :
    ∃ x y : γ, Disjoint x y ∧ x ⊔ y = a ⊔ b ∧
      completeProjection j x = completeProjection j (a ⊔ b) ∧
      completeProjection j y = completeProjection j (a ⊔ b) ∧
      a = (x ⊓ j (completeProjection j a)) ⊔ (y ⊓ (j (completeProjection j b))ᶜ) ∧
      x = (a ⊓ j (completeProjection j b)) ⊔ (unsharedPiece j a b ⊓ z) ∧
      y = (b ⊓ j (completeProjection j a)) ⊔ (unsharedPiece j a b ⊓ zᶜ) := by
  let u := completeProjection j a
  let v := completeProjection j b
  let A := a ⊓ j v
  let B := b ⊓ j u
  let C₀ := a ⊓ (j v)ᶜ
  let C₁ := b ⊓ (j u)ᶜ
  let C := C₀ ⊔ C₁
  let x := A ⊔ (C ⊓ z)
  let y := B ⊔ (C ⊓ zᶜ)
  have hAa : A ≤ a := inf_le_left
  have hBb : B ≤ b := inf_le_left
  have hAu : A ≤ j u := hAa.trans (le_embed_projection j a)
  have hBv : B ≤ j v := hBb.trans (le_embed_projection j b)
  have hC₀u : C₀ ≤ j u := inf_le_left.trans (le_embed_projection j a)
  have hC₁v : C₁ ≤ j v := inf_le_left.trans (le_embed_projection j b)
  have hAB : Disjoint A B := hab.mono inf_le_left inf_le_left
  have hAC : Disjoint A C := by
    apply disjoint_sup_right.mpr
    exact ⟨(disjoint_compl_right : Disjoint (j v) (j v)ᶜ).mono inf_le_right inf_le_right,
      hab.mono inf_le_left inf_le_left⟩
  have hBC : Disjoint B C := by
    apply disjoint_sup_right.mpr
    exact ⟨hab.symm.mono inf_le_left inf_le_left,
      (disjoint_compl_right : Disjoint (j u) (j u)ᶜ).mono inf_le_right inf_le_right⟩
  have hxy : Disjoint x y := by
    apply disjoint_sup_left.mpr
    refine ⟨disjoint_sup_right.mpr ⟨hAB, hAC.mono_right inf_le_left⟩,
      disjoint_sup_right.mpr ⟨hBC.symm.mono_left inf_le_left, ?_⟩⟩
    exact (disjoint_compl_right : Disjoint z zᶜ).mono inf_le_right inf_le_right
  have hjoin : x ⊔ y = a ⊔ b := by
    calc
      x ⊔ y = (A ⊔ B) ⊔ ((C ⊓ z) ⊔ (C ⊓ zᶜ)) := by dsimp [x, y]; ac_rfl
      _ = (A ⊔ B) ⊔ C := by rw [sup_inf_inf_compl]
      _ = (A ⊔ C₀) ⊔ (B ⊔ C₁) := by dsimp [C]; ac_rfl
      _ = a ⊔ b := by dsimp [A, B, C₀, C₁]; rw [sup_inf_inf_compl, sup_inf_inf_compl]
  have hCproj : completeProjection j C = (u ⊓ vᶜ) ⊔ (v ⊓ uᶜ) := by
    change completeProjection j ((a ⊓ (j v)ᶜ) ⊔ (b ⊓ (j u)ᶜ)) = _
    rw [(projection_gc j).l_sup, ← map_compl', ← map_compl', projection_inf_embed,
      projection_inf_embed]
  have hxp : completeProjection j x = u ⊔ v := by
    change completeProjection j (A ⊔ (C ⊓ z)) = _
    rw [(projection_gc j).l_sup]
    have hc : completeProjection j (C ⊓ z) = completeProjection j C := hz
    rw [hc, hCproj, show completeProjection j A = u ⊓ v from projection_inf_embed j a v]
    exact projected_three_parts u v
  have hyp : completeProjection j y = u ⊔ v := by
    change completeProjection j (B ⊔ (C ⊓ zᶜ)) = _
    rw [(projection_gc j).l_sup]
    have hc : completeProjection j (C ⊓ zᶜ) = completeProjection j C := hzc
    rw [hc, hCproj, show completeProjection j B = v ⊓ u from projection_inf_embed j b u]
    calc
      (v ⊓ u) ⊔ ((u ⊓ vᶜ) ⊔ (v ⊓ uᶜ)) =
          (v ⊓ u) ⊔ ((v ⊓ uᶜ) ⊔ (u ⊓ vᶜ)) := by ac_rfl
      _ = v ⊔ u := projected_three_parts v u
      _ = u ⊔ v := sup_comm _ _
  have hxr : x ⊓ j u = A ⊔ (C₀ ⊓ z) := by
    have he : x = (A ⊔ (C₀ ⊓ z)) ⊔ (C₁ ⊓ z) := by
      dsimp [x, C]
      rw [inf_sup_right]
      ac_rfl
    rw [he]
    exact restrict_partition (sup_le hAu (inf_le_left.trans hC₀u))
      (inf_le_left.trans inf_le_right)
  have hyr : y ⊓ (j v)ᶜ = C₀ ⊓ zᶜ := by
    have he : y = (C₀ ⊓ zᶜ) ⊔ (B ⊔ (C₁ ⊓ zᶜ)) := by
      dsimp [y, C]
      rw [inf_sup_right]
      ac_rfl
    rw [he]
    apply restrict_partition (inf_le_left.trans inf_le_right)
    rw [compl_compl]
    exact sup_le hBv (inf_le_left.trans hC₁v)
  refine ⟨x, y, hxy, hjoin, ?_, ?_, ?_, rfl, rfl⟩
  · exact hxp.trans ((projection_gc j).l_sup).symm
  · exact hyp.trans ((projection_gc j).l_sup).symm
  · change a = (x ⊓ j u) ⊔ (y ⊓ (j v)ᶜ)
    rw [hxr, hyr, sup_assoc, sup_inf_inf_compl]
    exact sup_inf_inf_compl.symm

end Scotts.Forcing
end Mod_Scotts_Forcing_BalancedSplit

section Mod_Scotts_Forcing_CompleteInterior
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! The right adjoint of a complete Boolean embedding. It records the largest
base condition whose entire image lies below a given product condition. -/

namespace Scotts.Forcing

universe u v
variable {α : Type u} {β : Type v} [CompleteBooleanAlgebra α]
  [CompleteBooleanAlgebra β]

noncomputable def completeInterior (j : CompleteLatticeHom α β) (b : β) : α :=
  sSup {a : α | j a ≤ b}

theorem embed_interior_le (j : CompleteLatticeHom α β) (b : β) :
    j (completeInterior j b) ≤ b := by
  rw [completeInterior, map_sSup]
  apply sSup_le
  rintro _ ⟨a, ha, rfl⟩
  exact ha

theorem le_interior_iff (j : CompleteLatticeHom α β) (a : α) (b : β) :
    a ≤ completeInterior j b ↔ j a ≤ b := by
  constructor
  · intro h
    exact (OrderHomClass.monotone j h).trans (embed_interior_le j b)
  · intro h
    exact le_sSup h

theorem interior_gc (j : CompleteLatticeHom α β) :
    GaloisConnection j (completeInterior j) :=
  fun a b => (le_interior_iff j a b).symm

theorem interior_mono (j : CompleteLatticeHom α β) : Monotone (completeInterior j) :=
  (interior_gc j).monotone_u

theorem interior_iInf (j : CompleteLatticeHom α β) {ι : Sort*} (f : ι → β) :
    completeInterior j (⨅ i, f i) = ⨅ i, completeInterior j (f i) :=
  (interior_gc j).u_iInf

@[simp] theorem interior_top (j : CompleteLatticeHom α β) : completeInterior j ⊤ = ⊤ := by
  apply top_unique
  exact (le_interior_iff j ⊤ ⊤).mpr le_top

@[simp] theorem interior_embed (j : CompleteLatticeHom α β) (hj : Function.Injective j)
    (a : α) : completeInterior j (j a) = a := by
  apply le_antisymm
  · exact completeHom_le_reflects j hj (embed_interior_le j (j a))
  · exact (le_interior_iff j a (j a)).mpr le_rfl

/-- This right adjoint is the complement dual of the usual forcing projection. -/
theorem interior_eq_compl_projection (j : CompleteLatticeHom α β) (b : β) :
    completeInterior j b = (completeProjection j bᶜ)ᶜ := by
  apply le_antisymm
  · apply le_compl_iff_le_compl.mpr
    apply (projection_gc j _ _).mpr
    rw [map_compl']
    exact compl_le_compl (embed_interior_le j b)
  · apply (le_interior_iff j _ b).mpr
    rw [map_compl']
    simpa only [compl_compl] using compl_le_compl (le_embed_projection j bᶜ)

end Scotts.Forcing
end Mod_Scotts_Forcing_CompleteInterior

section Mod_Scotts_Forcing_ProjectionTreeDensity
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! Dense rectangles from a binary projection tree. The hypotheses describe
the concrete tree constructed by balanced splitting: levels partition one and
each scheduled dense value is represented on its level by children and base
coefficients. This proves density of the actual rectangle set needed by the
completion theorem. -/

namespace Scotts.Forcing

universe u v
variable {β : Type u} {γ : Type v}
  [CompleteBooleanAlgebra β] [CompleteBooleanAlgebra γ]

def binaryLevel (n : ℕ) := {l : List Bool // l.length = n}

theorem binary_level_cover (f : List Bool → γ) (hroot : f [] = ⊤)
    (hjoin : ∀ l, f (true :: l) ⊔ f (false :: l) = f l) (n : ℕ) :
    (⨆ l : binaryLevel n, f l.val) = ⊤ := by
  induction n with
  | zero =>
      apply top_unique
      rw [← hroot]
      exact le_iSup_of_le ⟨[], rfl⟩ le_rfl
  | succ n ih =>
      apply top_unique
      rw [← ih]
      apply iSup_le
      intro l
      rw [← hjoin l.val]
      apply sup_le
      · exact le_iSup_of_le ⟨true :: l.val, by simp [l.property]⟩ le_rfl
      · exact le_iSup_of_le ⟨false :: l.val, by simp [l.property]⟩ le_rfl

theorem binary_child_le (f : List Bool → γ)
    (hjoin : ∀ l, f (true :: l) ⊔ f (false :: l) = f l) (b : Bool) (l : List Bool) :
    f (b :: l) ≤ f l := by
  cases b
  · exact le_sup_right.trans_eq (hjoin l)
  · exact le_sup_left.trans_eq (hjoin l)

/-- Distinct nodes on one level are disjoint, proved directly from the
recursive partition property. -/
theorem binary_level_disjoint (f : List Bool → γ)
    (hjoin : ∀ l, f (true :: l) ⊔ f (false :: l) = f l)
    (hdisj : ∀ l, Disjoint (f (true :: l)) (f (false :: l)))
    {l m : List Bool} (hlen : l.length = m.length) (hne : l ≠ m) : Disjoint (f l) (f m) := by
  induction l generalizing m with
  | nil =>
      have hm : m = [] := List.length_eq_zero_iff.mp hlen.symm
      exact False.elim (hne hm.symm)
  | cons b l ih =>
      cases m with
      | nil => simp at hlen
      | cons c m =>
          have hlen' : l.length = m.length := Nat.succ.inj hlen
          by_cases hlm : l = m
          · subst m
            have hbc : b ≠ c := fun h => hne (h ▸ rfl)
            cases b <;> cases c
            · exact False.elim (hbc rfl)
            · exact (hdisj l).symm
            · exact hdisj l
            · exact False.elim (hbc rfl)
          · exact (ih hlen' hlm).mono (binary_child_le f hjoin b l) (binary_child_le f hjoin c m)

theorem projection_rectangle_pos (j : CompleteLatticeHom β γ) (c : γ)
    (hc : completeProjection j c = ⊤) (b : β) (hb : ⊥ < b) : ⊥ < c ⊓ j b := by
  apply (projection_pos_iff j _).mp
  rw [projection_inf_embed, hc, top_inf_eq]
  exact hb

def treeRectangles (j : CompleteLatticeHom β γ) (f : List Bool → γ) : Set γ :=
  {c | ∃ l : List Bool, ∃ b : β, ⊥ < b ∧ c = f l ⊓ j b}

/-- Scheduling a genuinely dense family in the entire target, rather than
only in its original factor, makes the base-times-tree rectangles dense. -/
theorem positiveDense_treeRectangles (j : CompleteLatticeHom β γ)
    (f : List Bool → γ) (d : ℕ → γ)
    (hroot : f [] = ⊤)
    (hjoin : ∀ l, f (true :: l) ⊔ f (false :: l) = f l)
    (hproj : ∀ l, completeProjection j (f l) = ⊤)
    (hrep : ∀ l, ∃ u v : β, f l ⊓ d l.length =
      (f (true :: l) ⊓ j u) ⊔ (f (false :: l) ⊓ j v))
    (hdense : PositiveDense (Set.range d)) : PositiveDense (treeRectangles j f) := by
  classical
  constructor
  · rintro ⟨_, ⟨l, b, hb, rfl⟩⟩
    exact projection_rectangle_pos j _ (hproj l) b hb
  · intro a ha
    obtain ⟨⟨_, ⟨n, rfl⟩⟩, hda⟩ := hdense.dense a ha
    have hdpos := hdense.positive ⟨d n, Set.mem_range_self n⟩
    have hex : ∃ l : binaryLevel n, ⊥ < f l.val ⊓ d n := by
      by_contra hn
      have hz : ∀ l : binaryLevel n, f l.val ⊓ d n = ⊥ := by
        intro l
        apply not_ne_iff.mp
        intro hne
        exact hn ⟨l, bot_lt_iff_ne_bot.mpr hne⟩
      have he : d n = ⊥ := by
        calc
          d n = (⨆ l : binaryLevel n, f l.val) ⊓ d n := by rw [binary_level_cover f hroot hjoin, top_inf_eq]
          _ = ⨆ l : binaryLevel n, f l.val ⊓ d n := iSup_inf_eq _ _
          _ = ⊥ := by simp only [hz, iSup_bot]
      exact (ne_of_gt hdpos) he
    obtain ⟨l, hl⟩ := hex
    obtain ⟨u, v, huv⟩ := hrep l.val
    rw [l.property] at huv
    have hone : ⊥ < f (true :: l.val) ⊓ j u ∨ ⊥ < f (false :: l.val) ⊓ j v := by
      by_contra hn
      have hzero : f (true :: l.val) ⊓ j u = ⊥ ∧ f (false :: l.val) ⊓ j v = ⊥ := by
        constructor
        · apply not_ne_iff.mp
          intro h
          exact hn (Or.inl (bot_lt_iff_ne_bot.mpr h))
        · apply not_ne_iff.mp
          intro h
          exact hn (Or.inr (bot_lt_iff_ne_bot.mpr h))
      rw [hzero.1, hzero.2, sup_bot_eq] at huv
      exact (ne_of_gt hl) huv
    rcases hone with hu | hv
    · have hup : ⊥ < u := by
        have hp := (projection_pos_iff j _).mpr hu
        simpa only [projection_inf_embed, hproj, top_inf_eq] using hp
      refine ⟨⟨_, ⟨true :: l.val, u, hup, rfl⟩⟩, ?_⟩
      exact (le_sup_left.trans_eq huv.symm).trans (inf_le_right.trans hda)
    · have hvp : ⊥ < v := by
        have hp := (projection_pos_iff j _).mpr hv
        simpa only [projection_inf_embed, hproj, top_inf_eq] using hp
      refine ⟨⟨_, ⟨false :: l.val, v, hvp, rfl⟩⟩, ?_⟩
      exact (le_sup_right.trans_eq huv.symm).trans (inf_le_right.trans hda)

end Scotts.Forcing
end Mod_Scotts_Forcing_ProjectionTreeDensity

section Mod_Scotts_Forcing_LocalCertificateFusion
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Simultaneous positive local certificates

Countably many hereditary local properties, each dense below a fixed positive
condition, can hold on one common positive refinement in a dense countably
closed set. No single certificate on the entire starting condition is assumed.
-/

namespace Scotts.Forcing.LocalCertificateFusion

open Flypitch

universe u v
variable {β : Type u} [NontrivialCompleteBooleanAlgebra β]
variable {K : Type v} [Countable K]

/-- Fuse countably many dense local certificates, including an empty family.
Hereditary means preservation under a further positive refinement. -/
theorem exists_common_refinement {D : Set β} (hD : DenseOmegaClosed D)
    (P : K → β → Prop) (Γ : β) (hΓ : ⊥ < Γ)
    (hmono : ∀ k a d, d ≤ a → ⊥ < d → P k a → P k d)
    (hdense : ∀ k a, ⊥ < a → a ≤ Γ → ∃ d, ⊥ < d ∧ d ≤ a ∧ P k d) :
    ∃ d, d ∈ D ∧ ⊥ < d ∧ d ≤ Γ ∧ ∀ k, P k d := by
  classical
  cases isEmpty_or_nonempty K with
  | inl hK =>
    obtain ⟨d, hdD, hdΓ⟩ := hD.1.2 Γ hΓ
    exact ⟨d, hdD, nonzero_of_mem_DenseOmegaClosed hD hdD, hdΓ,
      fun k => isEmptyElim k⟩
  | inr hK =>
    obtain ⟨e, he⟩ := exists_surjective_nat K
    have hcover (k : K) : Γ ≤ ⨆ d : {d : β // P k d}, d.val := by
      apply FiniteCheck.le_of_locally_le
      intro a ha haΓ
      obtain ⟨d, hd, hda, hPd⟩ := hdense k a ha haΓ
      exact ⟨d, hd, hda, le_iSup_of_le ⟨d, hPd⟩ le_rfl⟩
    obtain ⟨f, d, hdD, hd, hdΓ, hf⟩ :=
      ClosedDistributivity.exists_simultaneous_selection hD
        (fun n (a : {a : β // P (e n) a}) => a.val) hΓ (fun n => hcover (e n))
    refine ⟨d, hdD, hd, hdΓ, ?_⟩
    intro k
    obtain ⟨n, rfl⟩ := he k
    exact hmono (e n) (f n).val d (hf n) hd (f n).property

end Scotts.Forcing.LocalCertificateFusion
end Mod_Scotts_Forcing_LocalCertificateFusion

section Mod_Scotts_Forcing_FirstWitness
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! A countable family of functional Boolean witness relations has a canonical
functional union, by choosing its first active index internally. -/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.FirstWitness

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

noncomputable def available (W : ℕ → bSet β → bSet β → β) (n : ℕ) (x : bSet β) : β :=
  ⨆ y : bSet β, W n x y

noncomputable def selected (W : ℕ → bSet β → bSet β → β) (x y : bSet β) : β :=
  ⨆ n : ℕ, FirstActive.value (fun m => available W m x) n ⊓ W n x y

theorem available_ext (W : ℕ → bSet β → bSet β → β)
    (hW : ∀ n y, B_ext (fun x => W n x y)) (n : ℕ) : B_ext (available W n) :=
  B_ext_iSup (h := hW n)

theorem first_ext (W : ℕ → bSet β → bSet β → β)
    (hW : ∀ n y, B_ext (fun x => W n x y)) (n : ℕ) :
    B_ext (fun x => FirstActive.value (fun m => available W m x) n) :=
  B_ext_inf (available_ext W hW n)
    (B_ext_iInf (h := fun m : Fin n => B_ext_neg (h := available_ext W hW m.val)))

theorem selected_ext_left (W : ℕ → bSet β → bSet β → β)
    (hW : ∀ n y, B_ext (fun x => W n x y)) (y : bSet β) :
    B_ext (fun x => selected W x y) :=
  B_ext_iSup (h := fun n => B_ext_inf (first_ext W hW n) (hW n y))

theorem selected_ext_right (W : ℕ → bSet β → bSet β → β)
    (hW : ∀ n x, B_ext (W n x)) (x : bSet β) : B_ext (selected W x) :=
  B_ext_iSup (h := fun n => B_ext_inf B_ext_const (hW n x))

theorem selected_unique (W : ℕ → bSet β → bSet β → β)
    (hW : ∀ n x y z, W n x y ⊓ W n x z ≤ y =ᴮ z) (x y z : bSet β) :
    selected W x y ⊓ selected W x z ≤ y =ᴮ z := by
  unfold selected
  rw [iSup_inf_eq]
  apply iSup_le; intro n
  rw [inf_iSup_eq]
  apply iSup_le; intro m
  by_cases hnm : n = m
  · subst m
    exact (inf_le_inf inf_le_right inf_le_right).trans (hW n x y z)
  · exact ((inf_le_inf inf_le_left inf_le_left).trans
      (FirstActive.disjoint_value (fun m => available W m x) hnm)).trans bot_le

theorem selected_le_relation (W : ℕ → bSet β → bSet β → β) (R : bSet β)
    (hW : ∀ n x y, W n x y ≤ pair x y ∈ᴮ R) (x y : bSet β) :
    selected W x y ≤ pair x y ∈ᴮ R :=
  iSup_le fun n => inf_le_right.trans (hW n x y)

theorem selected_domain (W : ℕ → bSet β → bSet β → β) (x : bSet β) :
    (⨆ y : bSet β, selected W x y) = ⨆ n : ℕ, available W n x := by
  unfold selected
  rw [iSup_comm]
  simp only [← inf_iSup_eq]
  change (⨆ n : ℕ, FirstActive.value (fun m => available W m x) n ⊓ available W n x) = _
  simp only [inf_eq_left.mpr (FirstActive.value_le (fun m => available W m x) _)]
  exact FirstActive.iSup_value _

theorem available_covariance (σ : β ≃o β) (W : ℕ → bSet β → bSet β → β)
    (hW : ∀ n x y, W n (mapName σ x) (mapName σ y) = σ (W n x y)) (n : ℕ) (x : bSet β) :
    available W n (mapName σ x) = σ (available W n x) := by
  unfold available
  rw [← (nameEquiv σ).iSup_comp, OrderIso.map_iSup]
  exact iSup_congr (fun y => hW n x y)

theorem selected_covariance (σ : β ≃o β) (W : ℕ → bSet β → bSet β → β)
    (hW : ∀ n x y, W n (mapName σ x) (mapName σ y) = σ (W n x y)) (x y : bSet β) :
    selected W (mapName σ x) (mapName σ y) = σ (selected W x y) := by
  have ha : (fun n => available W n (mapName σ x)) = σ ∘ (fun n => available W n x) :=
    funext (fun n => available_covariance σ W hW n x)
  simp only [selected, ha, FirstActive.map_value, hW, map_inf, OrderIso.map_iSup]

end Scotts.Forcing.FirstWitness
end Mod_Scotts_Forcing_FirstWitness

section Mod_Scotts_Forcing_ProductClosedCCC
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! Local reading of product Boolean values through a countably closed left
factor and a CCC right factor. All statements concern the actual product
regular-open completion. -/

namespace Scotts.Forcing.ProductAlgebra

set_option backward.isDefEq.respectTransparency false

open Set Flypitch Flypitch.RegularOpens

universe u v w

theorem countable_chain_lower_bound {β : Type u} [NontrivialCompleteBooleanAlgebra β]
    {D : Set β} (hD : DenseOmegaClosed D) {J : Type w} [LinearOrder J] [Countable J]
    (a : β) (ha : a ∈ D) (s : J → β) (hsD : ∀ j, s j ∈ D)
    (hsa : ∀ j, s j ≤ a) (hs : Antitone s) :
    ∃ d : β, d ∈ D ∧ ⊥ < d ∧ d ≤ a ∧ ∀ j, d ≤ s j := by
  classical
  cases isEmpty_or_nonempty J with
  | inl hi => exact ⟨a, ha, nonzero_of_mem_DenseOmegaClosed hD ha, le_rfl, fun j => isEmptyElim j⟩
  | inr hi =>
    obtain ⟨e, he⟩ := exists_surjective_nat J
    let t : ℕ → J := Nat.rec (e 0) (fun n j => max j (e (n + 1)))
    have ht (n : ℕ) : t n ≤ t (n + 1) := le_max_left _ _
    have het (n : ℕ) : e n ≤ t n := by
      cases n with
      | zero => exact le_rfl
      | succ n => exact le_max_right _ _
    let d : β := ⨅ n, s (t n)
    have hd : d ∈ D := hD.2 (fun n => s (t n)) (fun _ => hsD _)
      (fun _ => nonzero_of_mem_DenseOmegaClosed hD (hsD _)) (fun n => hs (ht n))
    refine ⟨d, hd, nonzero_of_mem_DenseOmegaClosed hD hd, (iInf_le _ 0).trans (hsa _), ?_⟩
    intro j
    obtain ⟨n, rfl⟩ := he j
    exact (iInf_le _ n).trans (hs (het n))

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
variable [Nonempty X] [Nonempty Y]

theorem exists_deciding_rectangle {D : Set (RegularOpens X)} (hD : DenseOmegaClosed D)
    (U : Algebra X Y) (a : RegularOpens X) (b : RegularOpens Y)
    (ha : ⊥ < a) (hb : ⊥ < b) :
    ∃ d : RegularOpens X, ∃ c : RegularOpens Y, ∃ k : Bool,
      d ∈ D ∧ d ≤ a ∧ ⊥ < c ∧ c ≤ b ∧ rectangle d c ≤ if k then U else Uᶜ := by
  have hp : ⊥ < rectangle a b := (rectangle_pos_iff _ _).mpr ⟨ha, hb⟩
  have hsplit : ∃ k : Bool, ⊥ < rectangle a b ⊓ (if k then U else Uᶜ) := by
    by_cases h : rectangle a b ⊓ U = ⊥
    · refine ⟨false, ?_⟩
      have he : rectangle a b ⊓ Uᶜ = rectangle a b := by
        have hdisj : Disjoint (rectangle a b) U := disjoint_iff_inf_le.mpr h.le
        exact inf_eq_left.mpr (le_compl_iff_disjoint_right.mpr hdisj)
      simpa only [Bool.false_eq_true, ite_false, he] using hp
    · exact ⟨true, bot_lt_iff_ne_bot.mpr h⟩
  obtain ⟨k, hk⟩ := hsplit
  obtain ⟨d, c, hd, hc, hdc⟩ := exists_positive_rectangle_below _ hk
  have hbounds := (rectangle_le_iff hd hc).mp (hdc.trans inf_le_left)
  obtain ⟨d', hdD, hdd⟩ := hD.1.2 d hd
  exact ⟨d', c, k, hdD, hdd.trans hbounds.1, hc, hbounds.2,
    (inf_le_inf (OrderHomClass.monotone leftHom hdd) le_rfl).trans (hdc.trans inf_le_right)⟩

omit [Nonempty X] [Nonempty Y] in
theorem decided_cover_localizes {J : Type w} (U : Algebra X Y) (a : RegularOpens X)
    (b : J → RegularOpens Y) (k : J → Bool) (hcover : (⨆ j, b j) = ⊤)
    (hdec : ∀ j, rectangle a (b j) ≤ if k j then U else Uᶜ) :
    leftHom (Y := Y) a ⊓ U = leftHom a ⊓ rightHom (⨆ j, if k j then b j else ⊥) := by
  let c := ⨆ j, if k j then b j else ⊥
  apply le_antisymm
  · have hexp : leftHom (Y := Y) a = ⨆ j, rectangle a (b j) := by
      unfold rectangle
      rw [← inf_iSup_eq, ← map_iSup, hcover, map_top, inf_top_eq]
    conv_lhs => rw [hexp, iSup_inf_eq]
    apply iSup_le
    intro j
    by_cases hk : k j = true
    · have hj : b j ≤ c := le_iSup_of_le j (by rw [if_pos hk])
      exact le_inf (inf_le_left.trans inf_le_left)
        (inf_le_left.trans (inf_le_right.trans (OrderHomClass.monotone rightHom hj)))
    · have hbad : rectangle a (b j) ≤ Uᶜ := by simpa only [if_neg hk] using hdec j
      exact ((inf_le_inf_right U hbad).trans_eq compl_inf_eq_bot).trans bot_le
  · apply le_inf inf_le_left
    change leftHom a ⊓ rightHom c ≤ U
    dsimp only [c]
    rw [map_iSup, inf_iSup_eq]
    apply iSup_le
    intro j
    by_cases hk : k j = true
    · simpa only [if_pos hk, rectangle] using hdec j
    · simp only [if_neg hk, map_bot, inf_bot_eq, bot_le]

namespace ClosedCCC

structure Decision (D : Set (RegularOpens X)) (U : Algebra X Y) (a : RegularOpens X) where
  left : RegularOpens X
  mem_dense : left ∈ D
  below : left ≤ a
  right : RegularOpens Y
  positive : ⊥ < right
  bit : Bool
  decides : rectangle left right ≤ if bit then U else Uᶜ

def NoLocalization (D : Set (RegularOpens X)) (U : Algebra X Y) (a : RegularOpens X) : Prop :=
  ∀ d : RegularOpens X, d ∈ D → d ≤ a → ∀ b : RegularOpens Y,
    leftHom d ⊓ U ≠ leftHom d ⊓ rightHom b

theorem extend_decisions {D : Set (RegularOpens X)} (hD : DenseOmegaClosed D)
    (U : Algebra X Y) (a : RegularOpens X) (ha : a ∈ D)
    (hn : NoLocalization D U a) {J : Type w} [LinearOrder J] [Countable J]
    (prev : J → Decision D U a) (hp : Antitone (fun j => (prev j).left)) :
    ∃ t : Decision D U a, ∀ j, t.left ≤ (prev j).left ∧ Disjoint t.right (prev j).right := by
  obtain ⟨d, hdD, hdpos, hda, hd⟩ := countable_chain_lower_bound hD a ha
    (fun j => (prev j).left) (fun j => (prev j).mem_dense) (fun j => (prev j).below) hp
  let b := ⨆ j, (prev j).right
  have hnb : b ≠ ⊤ := by
    intro hb
    apply hn d hdD hda (⨆ j, if (prev j).bit then (prev j).right else ⊥)
    apply decided_cover_localizes U d (fun j => (prev j).right) (fun j => (prev j).bit) hb
    intro j
    exact (inf_le_inf (OrderHomClass.monotone leftHom (hd j)) le_rfl).trans (prev j).decides
  have hbpos : ⊥ < bᶜ := bot_lt_iff_ne_bot.mpr (fun he => hnb (by
    have he' := congrArg (fun z : RegularOpens Y => zᶜ) he
    simpa only [compl_compl, compl_bot] using he'))
  obtain ⟨d', c, k, hd'D, hd'd, hc, hcb, hdec⟩ := exists_deciding_rectangle hD U d bᶜ hdpos hbpos
  refine ⟨⟨d', hd'D, hd'd.trans hda, c, hc, k, hdec⟩, fun j => ?_⟩
  exact ⟨hd'd.trans (hd j), le_compl_iff_disjoint_right.mp
    (hcb.trans (compl_le_compl (le_iSup (fun j => (prev j).right) j)))⟩

section Recursion

variable {D : Set (RegularOpens X)} (hD : DenseOmegaClosed D)
variable (U : Algebra X Y) (a : RegularOpens X) (ha : a ∈ D)
variable (hn : NoLocalization D U a) (d₀ : Decision D U a)
variable {J : Type w} [LinearOrder J] [WellFoundedLT J] [∀ i : J, Countable (Set.Iio i)]

noncomputable def step (i : J) (prev : ∀ j, j < i → Decision D U a) : Decision D U a := by
  classical
  exact if hp : Antitone (fun j : Set.Iio i => (prev j.val j.property).left) then
    (extend_decisions hD U a ha hn (fun j : Set.Iio i => prev j.val j.property) hp).choose
  else d₀

omit [WellFoundedLT J] in
theorem step_spec (i : J) (prev : ∀ j, j < i → Decision D U a)
    (hp : Antitone (fun j : Set.Iio i => (prev j.val j.property).left)) :
    ∀ j (hj : j < i), (step hD U a ha hn d₀ i prev).left ≤ (prev j hj).left ∧
      Disjoint (step hD U a ha hn d₀ i prev).right (prev j hj).right := by
  classical
  unfold step
  rw [dif_pos hp]
  exact fun j hj => (extend_decisions hD U a ha hn
    (fun j : Set.Iio i => prev j.val j.property) hp).choose_spec ⟨j, hj⟩

noncomputable def stage : J → Decision D U a := wellFounded_lt.fix (step hD U a ha hn d₀)

theorem stage_eq (i : J) : stage hD U a ha hn d₀ i =
    step hD U a ha hn d₀ i (fun j _ => stage hD U a ha hn d₀ j) :=
  WellFounded.fix_eq _ _ _

theorem stage_spec (i : J) : ∀ j, j < i →
    (stage hD U a ha hn d₀ i).left ≤ (stage hD U a ha hn d₀ j).left ∧
      Disjoint (stage hD U a ha hn d₀ i).right (stage hD U a ha hn d₀ j).right := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have hp : Antitone (fun j : Set.Iio i => (stage hD U a ha hn d₀ j.val).left) := by
      intro j k hjk
      rcases lt_or_eq_of_le hjk with hlt | heq
      · exact (ih k.val k.property j.val hlt).1
      · subst k; exact le_rfl
    have hh := step_spec hD U a ha hn d₀ i (fun j _ => stage hD U a ha hn d₀ j) hp
    rw [stage_eq hD U a ha hn d₀ i]
    exact hh

end Recursion

end ClosedCCC

theorem exists_localization {D : Set (RegularOpens X)} (hD : DenseOmegaClosed D)
    (hccc : CCC (RegularOpens Y)) (U : Algebra X Y) (a : RegularOpens X) (ha : ⊥ < a) :
    ∃ d : RegularOpens X, d ∈ D ∧ ⊥ < d ∧ d ≤ a ∧ ∃ b : RegularOpens Y,
      leftHom d ⊓ U = leftHom d ⊓ rightHom b := by
  classical
  by_contra hn
  obtain ⟨a₀, ha₀D, ha₀a⟩ := hD.1.2 a ha
  have ha₀ : ⊥ < a₀ := nonzero_of_mem_DenseOmegaClosed hD ha₀D
  have hn₀ : ClosedCCC.NoLocalization D U a₀ := by
    intro d hdD hda b he
    exact hn ⟨d, hdD, nonzero_of_mem_DenseOmegaClosed hD hdD, hda.trans ha₀a, b, he⟩
  obtain ⟨d, c, k, hdD, hda, hc, _, hdec⟩ := exists_deciding_rectangle hD U a₀ ⊤ ha₀ bot_lt_top
  let d₀ : ClosedCCC.Decision D U a₀ := ⟨d, hdD, hda, c, hc, k, hdec⟩
  let O := (Cardinal.aleph 1 : Cardinal.{v}).ord.ToType
  have hcardO : Cardinal.mk O = Cardinal.aleph 1 := Cardinal.mk_ord_toType _
  let : ∀ i : O, Countable (Set.Iio i) := fun i =>
    Cardinal.mk_le_aleph0_iff.mp (Cardinal.lt_aleph_one_iff.mp (by
      have h := Cardinal.mk_Iio_lt i (by simp [O])
      simpa only [hcardO] using h))
  let t : O → ClosedCCC.Decision D U a₀ := ClosedCCC.stage hD U a₀ ha₀D hn₀ d₀
  have hdisj (i j : O) (hij : i ≠ j) : (t i).right ⊓ (t j).right ≤ ⊥ := by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact ((ClosedCCC.stage_spec hD U a₀ ha₀D hn₀ d₀ j i hlt).2.symm).le_bot
    · exact (ClosedCCC.stage_spec hD U a₀ ha₀D hn₀ d₀ i j hgt).2.le_bot
  have hcount := hccc O (fun i => (t i).right) (fun i => (t i).positive) hdisj
  rw [hcardO] at hcount
  exact (not_le_of_gt Cardinal.aleph0_lt_aleph_one) hcount

omit [Nonempty X] [Nonempty Y] in
theorem localization_mono (U : Algebra X Y) {a d : RegularOpens X} (b : RegularOpens Y)
    (hda : d ≤ a) (he : leftHom a ⊓ U = leftHom a ⊓ rightHom b) :
    leftHom d ⊓ U = leftHom d ⊓ rightHom b := by
  have h := congrArg (fun z : Algebra X Y => leftHom d ⊓ z) he
  simpa only [← inf_assoc, inf_eq_left.mpr (OrderHomClass.monotone leftHom hda)] using h

/-- Countably many product coefficients can be read in the old right factor
below one common positive left condition. -/
theorem exists_simultaneous_localization {D : Set (RegularOpens X)} (hD : DenseOmegaClosed D)
    (hccc : CCC (RegularOpens Y)) (U : ℕ → Algebra X Y) (a : RegularOpens X) (ha : ⊥ < a) :
    ∃ d : RegularOpens X, d ∈ D ∧ ⊥ < d ∧ d ≤ a ∧ ∃ b : ℕ → RegularOpens Y,
      ∀ n, leftHom d ⊓ U n = leftHom d ⊓ rightHom (b n) := by
  classical
  obtain ⟨a₀, ha₀D, ha₀a⟩ := hD.1.2 a ha
  let T := {d : RegularOpens X // d ∈ D ∧ d ≤ a}
  have hstep (n : ℕ) (t : T) : ∃ q : T, ∃ b : RegularOpens Y,
      q.val ≤ t.val ∧ leftHom q.val ⊓ U n = leftHom q.val ⊓ rightHom b := by
    obtain ⟨d, hdD, _, hdt, b, he⟩ := exists_localization hD hccc (U n) t.val
      (nonzero_of_mem_DenseOmegaClosed hD t.property.1)
    exact ⟨⟨d, hdD, hdt.trans t.property.2⟩, b, hdt, he⟩
  choose next value hs using hstep
  let t : ℕ → T := Nat.rec ⟨a₀, ha₀D, ha₀a⟩ (fun n p => next n p)
  have hchain (n : ℕ) : (t (n + 1)).val ≤ (t n).val := (hs n (t n)).1
  let d := ⨅ n, (t n).val
  have hdD : d ∈ D := hD.2 (fun n => (t n).val) (fun n => (t n).property.1)
    (fun n => nonzero_of_mem_DenseOmegaClosed hD (t n).property.1) hchain
  refine ⟨d, hdD, nonzero_of_mem_DenseOmegaClosed hD hdD,
    (iInf_le _ 0).trans ha₀a, fun n => value n (t n), fun n => ?_⟩
  exact localization_mono (U n) (value n (t n)) (iInf_le _ (n + 1)) (hs n (t n)).2

end Scotts.Forcing.ProductAlgebra
end Mod_Scotts_Forcing_ProductClosedCCC

section Mod_Scotts_Arithmetic_Reduct
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Reducts and the language of full arithmetic

Countable partial-type saturation and elementary embeddings pass to reducts.
We prove both assertions with actual language translations, and then apply
the explicit digit formulas to the arithmetic language `(0, 1, +, ×)`.
No hypothesis about arbitrary digit predicates is used in the final theorem.
-/

open FirstOrder FirstOrder.Language

namespace Scotts.ModelTheory

universe u v u' v' w

variable {L : Language.{u, v}} {L' : Language.{u', v'}}
variable {M : Type w} [L.Structure M] [L'.Structure M]

/-- Translating a formula along a language expansion preserves realization
with named parameters, including the distinguished variable. -/
theorem realizesWithParameters_onFormula (g : L →ᴸ L') [g.IsExpansionOn M]
    (m : M) (φ : L.Formula (M ⊕ Unit)) :
    RealizesWithParameters m (g.onFormula φ) ↔ RealizesWithParameters m φ :=
  g.realize_onFormula φ

/-- Countable partial-type saturation passes from a structure to any reduct.
The compatibility hypothesis is the standard Mathlib expansion condition. -/
theorem CountablySaturated.reduct (hM : CountablySaturated L' M)
    (g : L →ᴸ L') [g.IsExpansionOn M] : CountablySaturated L M := by
  classical
  intro p hp hfin
  have hf : FinitelySatisfiableIn (g.onFormula '' p) := by
    intro s hs
    have hpre : ∀ ψ : s, ∃ φ, φ ∈ p ∧ g.onFormula φ = ψ.val :=
      fun ψ => hs ψ.property
    choose f hfmem hfeq using hpre
    have hsub : (↑(Finset.univ.image f) : Set (L.Formula (M ⊕ Unit))) ⊆ p := by
      intro φ hφ
      rcases Finset.mem_image.mp hφ with ⟨ψ, _, rfl⟩
      exact hfmem ψ
    obtain ⟨m, hm⟩ := hfin (Finset.univ.image f) hsub
    refine ⟨m, ?_⟩
    intro ψ hψ
    let ψ' : s := ⟨ψ, hψ⟩
    have h := hm (f ψ') (Finset.mem_image.mpr ⟨ψ', Finset.mem_univ _, rfl⟩)
    have h' := (realizesWithParameters_onFormula g m (f ψ')).mpr h
    simpa only [hfeq ψ'] using h'
  obtain ⟨m, hm⟩ := hM (g.onFormula '' p) (hp.image _) hf
  exact ⟨m, fun φ hφ =>
    (realizesWithParameters_onFormula g m φ).mp
      (hm (g.onFormula φ) ⟨φ, hφ, rfl⟩)⟩

/-- An elementary embedding in an expanded language is elementary in the
reduct, as witnessed by translation of every first-order formula. -/
def elementaryEmbeddingReduct {N : Type*} [L.Structure N] [L'.Structure N]
    (g : L →ᴸ L') [g.IsExpansionOn M] [g.IsExpansionOn N]
    (e : N ↪ₑ[L'] M) : N ↪ₑ[L] M where
  toFun := e
  map_formula' := by
    intro n φ x
    exact (g.realize_onFormula φ).symm.trans
      ((e.map_formula (g.onFormula φ) x).trans (g.realize_onFormula φ))

end Scotts.ModelTheory

namespace Scotts.Arithmetic

open Scotts.ModelTheory

/-- The extra function symbol needed to enlarge Presburger arithmetic to
the usual language of arithmetic. -/
inductive multiplicationFunction : ℕ → Type
  | mul : multiplicationFunction 2

/-- The language with the single binary multiplication function. -/
def multiplicationLanguage : Language where
  Functions := multiplicationFunction
  Relations := fun _ => Empty

/-- Interpret the extra symbol by the actual multiplication operation. -/
instance multiplicationStructure (M : Type*) [Mul M] : multiplicationLanguage.Structure M where
  funMap
    | .mul, xs => xs 0 * xs 1
  RelMap r _ := Empty.elim r

/-- The full arithmetic language `(0, 1, +, ×)`. The standard natural-number
structure is inherited from its actual zero, one, addition, and multiplication. -/
def language : Language := Language.sum Language.presburger multiplicationLanguage

/-- The arithmetic language has only its four familiar function symbols. -/
instance countableLanguageSymbols : Countable language.Symbols := by
  let : ∀ n, Countable (presburgerFunc n) := fun n => by
    let code : presburgerFunc n → ℕ
      | .zero => 0
      | .one => 1
      | .add => 2
    exact Function.Injective.countable (f := code) (by
      intro a b h
      cases a <;> cases b <;> simp_all [code])
  let : ∀ n, Countable (multiplicationFunction n) := fun n => by
    have : Subsingleton (multiplicationFunction n) := ⟨by
      intro a b
      cases a
      cases b
      rfl⟩
    infer_instance
  change Countable ((Σ n, presburgerFunc n ⊕ multiplicationFunction n) ⊕
    (Σ _ : ℕ, Empty ⊕ Empty))
  infer_instance

/-- The arithmetic structure associated to actual arithmetic operations. -/
instance arithmeticStructure (M : Type*) [Zero M] [One M] [Add M] [Mul M] :
    language.Structure M :=
  inferInstanceAs ((Language.sum Language.presburger multiplicationLanguage).Structure M)

/-- Inclusion of the actual Presburger symbols in the arithmetic language. -/
def presburgerInclusion : Language.presburger →ᴸ language := LHom.sumInl

instance presburgerExpansion (M : Type*) [Zero M] [One M] [Add M] [Mul M] :
    presburgerInclusion.IsExpansionOn M :=
  inferInstanceAs ((LHom.sumInl : Language.presburger →ᴸ
    Language.sum Language.presburger multiplicationLanguage).IsExpansionOn M)

/-- Explicit digit formulas, now viewed as formulas of full arithmetic. -/
noncomputable def arithmeticDigitFormula (n : ℕ) : language.Formula Unit :=
  presburgerInclusion.onFormula (digitFormula n)

/-- The translated formulas still express the actual standard binary digits. -/
theorem realize_arithmeticDigitFormula_nat (n m : ℕ) :
    (arithmeticDigitFormula n).Realize (fun _ => m) ↔ m.testBit n = true :=
  (presburgerInclusion.realize_onFormula (digitFormula n)).trans
    (realize_digitFormula_nat n m)

/-- A countably saturated elementary extension of the standard naturals in
the full arithmetic language has the full binary standard system, read by
the explicit arithmetic digit formulas. -/
theorem full_arithmetic_standardSystem_of_countablySaturated
    {M : Type*} [language.Structure M]
    (e : ℕ ↪ₑ[language] M) (hM : CountablySaturated language M) :
    standardSystem M arithmeticDigitFormula = Set.univ :=
  full_standardSystem_of_nat_digits arithmeticDigitFormula
    realize_arithmeticDigitFormula_nat e hM

end Scotts.Arithmetic
end Mod_Scotts_Arithmetic_Reduct

section Mod_Scotts_SetTheory_OrdinalDefinability
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# External ordinal definitions and their reflected codes

This file uses actual first-order truth in `ZFSet`, externally in Lean's
metatheory. It proves the reflection direction of the usual equivalence
between ambient ordinal definitions and unique definitions over rank
segments. The reverse direction requires the internal syntax/satisfaction
and rank-definition work; it is not assumed here.
-/

open FirstOrder FirstOrder.Language

namespace Scotts.SetTheory

universe u

/-- Actual ambient ordinal definability, expressed externally using first-order syntax. -/
def ExternallyOrdinalDefinable (x : ZFSet.{u}) : Prop :=
  ∃ n : ℕ, ∃ φ : membershipLanguage.Formula (Fin (n + 1)),
    ∃ p : Fin n → Ordinal.{u}, ∀ y : ZFSet.{u},
      φ.Realize (Fin.cons y (fun i => (p i).toZFSet)) ↔ y = x

/-- Every ambient ordinal definition reflects to an actual unique-definition code. -/
theorem ExternallyOrdinalDefinable.has_reflectedCode {x : ZFSet.{u}}
    (hx : ExternallyOrdinalDefinable x) : ∃ c : ReflectedDefinitionCode.{u}, c.Defines x := by
  obtain ⟨n, φ, p, hφ⟩ := hx
  let base := max x.rank (⨆ i, p i)
  let θ := Reflection.height base
  have hbase : base < θ := Reflection.base_lt_height base
  have hparams : ∀ i, p i < θ := fun i =>
    (Ordinal.le_iSup p i).trans_lt ((le_max_right _ _).trans_lt hbase)
  have hxθ : x ∈ ZFSet.vonNeumann θ :=
    ZFSet.mem_vonNeumann.mpr ((le_max_left _ _).trans_lt hbase)
  let c : ReflectedDefinitionCode.{u} :=
    ⟨θ, n, φ, fun i => ⟨p i, hparams i⟩⟩
  have hfaith : ∀ z : RankSegment θ, c.Realizes z ↔ z.val = x := by
    intro z
    have ha : (fun i => (c.assignment z i).val) = Fin.cons z.val (fun i => (p i).toZFSet) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> rfl
    have hr := reflection_height_elementary base φ (c.assignment z)
    rw [ha] at hr
    exact hr.symm.trans (hφ z.val)
  refine ⟨c, hxθ, (hfaith ⟨x, hxθ⟩).mpr rfl, ?_⟩
  intro y hy
  exact (hfaith y).mp hy

end Scotts.SetTheory
end Mod_Scotts_SetTheory_OrdinalDefinability

section Mod_Scotts_SetTheory_AssignmentGraphs
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Faithful finite assignments as ordinary set-theoretic function graphs. -/

namespace Scotts.SetTheory.AssignmentGraphs

universe u
open SatisfactionCodes

@[simp] theorem natSet_zero : (natSet 0 : ZFSet.{u}) = ∅ := by
  simp [natSet]

theorem natSet_succ (n : ℕ) : (natSet (n + 1) : ZFSet.{u}) = insert (natSet n) (natSet n) := by
  simp only [natSet, Nat.cast_add, Nat.cast_one, Ordinal.toZFSet_add_one]

theorem natSet_eq_mk_ofNat (n : ℕ) : (natSet n : ZFSet.{u}) = ZFSet.mk (PSet.ofNat n) := by
  induction n with
  | zero => rw [natSet_zero]; rfl
  | succ n ih => rw [natSet_succ, ih]; rfl

theorem natSet_mem_omega (n : ℕ) : (natSet n : ZFSet.{u}) ∈ ZFSet.omega := by
  induction n with
  | zero => simp [ZFSet.omega_zero]
  | succ n ih => rw [natSet_succ]; exact ZFSet.omega_succ ih

theorem mem_omega_iff_natSet {x : ZFSet.{u}} : x ∈ ZFSet.omega ↔ ∃ n : ℕ, x = natSet n := by
  simp only [natSet_eq_mk_ofNat]
  refine Quotient.inductionOn x fun y => ?_
  change ZFSet.mk y ∈ ZFSet.mk PSet.omega ↔ _
  rw [ZFSet.mk_mem_iff, PSet.mem_def]
  constructor
  · rintro ⟨⟨n⟩, h⟩
    exact ⟨n, ZFSet.sound h⟩
  · rintro ⟨n, h⟩
    exact ⟨⟨n⟩, ZFSet.exact h⟩

/-- A total function graph from `D` to `A`, expressed using membership and ordered pairs. -/
def TotalFunctionGraph (D A g : ZFSet.{u}) : Prop :=
  (∀ i ∈ D, ∃ x ∈ A, ZFSet.pair i x ∈ g ∧
    ∀ y, ZFSet.pair i y ∈ g → y = x) ∧
  (∀ z ∈ g, ∃ i ∈ D, ∃ x ∈ A, z = ZFSet.pair i x)

theorem mem_natSet_iff_fin {n : ℕ} {x : ZFSet.{u}} :
    x ∈ natSet n ↔ ∃ i : Fin n, natSet i.val = x := by
  rw [natSet, Ordinal.mem_toZFSet_iff]
  constructor
  · rintro ⟨α, hα, hax⟩
    obtain ⟨i, rfl⟩ := Ordinal.eq_natCast_of_le_natCast hα.le
    have hin : i < n := by exact_mod_cast hα
    exact ⟨⟨i, hin⟩, hax⟩
  · rintro ⟨i, hi⟩
    exact ⟨i.val, by exact_mod_cast i.isLt, hi⟩

theorem natSet_mem_natSet {i n : ℕ} :
    (natSet i : ZFSet.{u}) ∈ natSet n ↔ i < n := by
  simp only [natSet, Ordinal.toZFSet_mem_toZFSet_iff, Nat.cast_lt]

theorem pair_mem_assignmentGraph_iff {n : ℕ} (v : Fin n → ZFSet.{u})
    (i : Fin n) (x : ZFSet.{u}) :
    ZFSet.pair (natSet i.val) x ∈ assignmentGraph v ↔ x = v i := by
  constructor
  · intro h
    obtain ⟨j, hj⟩ := ZFSet.mem_range.mp h
    obtain ⟨hji, hjx⟩ := ZFSet.pair_inj.mp hj
    have heq : j = i := Fin.ext (natSet_injective hji)
    subst j
    exact hjx.symm
  · rintro rfl
    exact ZFSet.mem_range_self (f := fun j : Fin n => ZFSet.pair (natSet.{u} j.val) (v j)) i

theorem assignmentGraph_total {A : ZFSet.{u}} {n : ℕ} (v : Fin n → A) :
    TotalFunctionGraph (natSet n) A (assignmentGraph (fun i => (v i).val)) := by
  constructor
  · intro i hi
    obtain ⟨j, rfl⟩ := mem_natSet_iff_fin.mp hi
    refine ⟨(v j).val, (v j).property,
      ZFSet.mem_range_self (f := fun i : Fin n => ZFSet.pair (natSet.{u} i.val) (v i).val) j, ?_⟩
    intro y hy
    exact (pair_mem_assignmentGraph_iff _ j y).mp hy
  · intro z hz
    obtain ⟨i, rfl⟩ := ZFSet.mem_range.mp hz
    exact ⟨natSet i.val, natSet_mem_natSet.mpr i.isLt, (v i).val, (v i).property, rfl⟩

theorem totalFunctionGraph_iff_exists_assignment {A : ZFSet.{u}} {n : ℕ} {g : ZFSet.{u}} :
    TotalFunctionGraph (natSet n) A g ↔
      ∃ v : Fin n → A, assignmentGraph (fun i => (v i).val) = g := by
  classical
  constructor
  · rintro ⟨ht, hshape⟩
    have ht' : ∀ i : Fin n, ∃ x : ZFSet.{u}, x ∈ A ∧ ZFSet.pair (natSet i.val) x ∈ g ∧
        ∀ y, ZFSet.pair (natSet i.val) y ∈ g → y = x :=
      fun i => ht _ (natSet_mem_natSet.mpr i.isLt)
    choose f hfA hfg hfun using ht'
    let v : Fin n → A := fun i => ⟨f i, hfA i⟩
    refine ⟨v, ZFSet.ext fun z => ?_⟩
    constructor
    · intro hz
      obtain ⟨i, rfl⟩ := ZFSet.mem_range.mp hz
      exact hfg i
    · intro hz
      obtain ⟨i, hi, x, hx, rfl⟩ := hshape z hz
      obtain ⟨j, rfl⟩ := mem_natSet_iff_fin.mp hi
      have hxf : x = f j := hfun j x hz
      subst x
      exact ZFSet.mem_range_self
        (f := fun i : Fin n => ZFSet.pair (natSet.{u} i.val) (v i).val) j
  · rintro ⟨v, rfl⟩
    exact assignmentGraph_total v

/-- Appending a bound-variable value is ordinary insertion of the new final graph pair. -/
theorem assignmentGraph_snoc {n : ℕ} (v : Fin n → ZFSet.{u}) (x : ZFSet.{u}) :
    assignmentGraph (Fin.snoc v x) =
      insert (ZFSet.pair (natSet n) x) (assignmentGraph v) := by
  apply ZFSet.ext
  intro z
  simp only [assignmentGraph, ZFSet.mem_insert_iff, ZFSet.mem_range]
  constructor
  · rintro ⟨i, rfl⟩
    refine Fin.lastCases ?_ (fun j => ?_) i
    · left
      simp
    · right
      exact ⟨j, by simp⟩
  · rintro (rfl | hz)
    · exact ⟨Fin.last n, by simp⟩
    · obtain ⟨i, rfl⟩ := hz
      exact ⟨i.castSucc, by simp⟩

end Scotts.SetTheory.AssignmentGraphs
end Mod_Scotts_SetTheory_AssignmentGraphs

section Mod_Scotts_SetTheory_FormulaTrees
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Finite membership-formula trees

The constructors below have literal finite-set codes, so their definitions do not require an
unproved arithmetization theorem for a natural-number parser. Translation from Mathlib's actual
pure-membership formulas preserves actual satisfaction. The raw trees may mention variables
outside a given context; those atomic instances are false. Translated well-scoped formulas never
use that fallback.
-/

universe u

open FirstOrder FirstOrder.Language

namespace Scotts.SetTheory.FormulaTrees

open SatisfactionCodes

inductive Tree
  | falsum
  | equal (i j : ℕ)
  | mem (i j : ℕ)
  | imp (φ ψ : Tree)
  | all (φ : Tree)
  deriving DecidableEq

/-- Every term in the pure membership language is a variable. -/
def variableIndex {n : ℕ} : membershipLanguage.Term (Empty ⊕ Fin n) → Fin n
  | .var (.inl e) => Empty.elim e
  | .var (.inr i) => i
  | .func f _ => Empty.elim f

theorem variableIndex_realize {A : ZFSet.{u}} {n : ℕ}
    (t : membershipLanguage.Term (Empty ⊕ Fin n)) (v : Fin n → A) (e : Empty → A) :
    t.realize (Sum.elim e v) = v (variableIndex t) := by
  cases t with
  | var i => cases i with
    | inl e => exact Empty.elim e
    | inr i => rfl
  | func f _ => exact Empty.elim f

/-- Translation of actual bounded formulas to finite syntax trees. -/
def ofFormula : {n : ℕ} → membershipLanguage.BoundedFormula Empty n → Tree
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => .equal (variableIndex t₁).val (variableIndex t₂).val
  | _, .rel .mem ts => .mem (variableIndex (ts 0)).val (variableIndex (ts 1)).val
  | _, .imp φ ψ => .imp (ofFormula φ) (ofFormula ψ)
  | _, .all φ => .all (ofFormula φ)

/-- Actual interpretation of a tree in a finite assignment over `(A, ∈)`. -/
def Tree.Realize (A : ZFSet.{u}) : Tree → {n : ℕ} → (Fin n → A) → Prop
  | .falsum, _, _ => False
  | .equal i j, n, v => ∃ hi : i < n, ∃ hj : j < n, v ⟨i, hi⟩ = v ⟨j, hj⟩
  | .mem i j, n, v => ∃ hi : i < n, ∃ hj : j < n, (v ⟨i, hi⟩).val ∈ (v ⟨j, hj⟩).val
  | .imp φ ψ, _, v => Tree.Realize A φ v → Tree.Realize A ψ v
  | .all φ, _, v => ∀ x : A, Tree.Realize A φ (Fin.snoc v x)

/-- The finite-tree syntax is semantically faithful to Mathlib's actual formulas. -/
theorem ofFormula_realize_iff {A : ZFSet.{u}} {n : ℕ}
    (φ : membershipLanguage.BoundedFormula Empty n) (v : Fin n → A) :
    (ofFormula φ).Realize A v ↔ φ.Realize default v := by
  induction φ with
  | falsum => rfl
  | equal t₁ t₂ =>
    simp [ofFormula, Tree.Realize, BoundedFormula.Realize, variableIndex_realize]
  | rel r ts =>
    cases r
    simp [ofFormula, Tree.Realize, BoundedFormula.Realize,
      variableIndex_realize]
    rfl
  | imp φ ψ ihφ ihψ => exact imp_congr (ihφ v) (ihψ v)
  | all φ ih => exact forall_congr' fun x => ih (Fin.snoc v x)

/-- Five closed finite-set tags can be rendered by iterating the powerset symbol on `∅`. -/
noncomputable def tag (n : ℕ) : ZFSet.{u} := ZFSet.vonNeumann (n : Ordinal.{u})

theorem tag_injective : Function.Injective (tag : ℕ → ZFSet.{u}) := by
  intro m n h
  exact_mod_cast (ZFSet.vonNeumann_injective h)

@[simp] theorem tag_eq_iff {m n : ℕ} : (tag m : ZFSet.{u}) = tag n ↔ m = n :=
  tag_injective.eq_iff

@[simp] theorem natSet_eq_iff {m n : ℕ} : (natSet m : ZFSet.{u}) = natSet n ↔ m = n :=
  natSet_injective.eq_iff

/-- A literal hereditary finite set code, with ordered-pair constructors. -/
noncomputable def Tree.code : Tree → ZFSet.{u}
  | .falsum => ZFSet.pair (tag 0) ∅
  | .equal i j => ZFSet.pair (tag 1) (ZFSet.pair (natSet i) (natSet j))
  | .mem i j => ZFSet.pair (tag 2) (ZFSet.pair (natSet i) (natSet j))
  | .imp φ ψ => ZFSet.pair (tag 3) (ZFSet.pair φ.code ψ.code)
  | .all φ => ZFSet.pair (tag 4) φ.code

theorem Tree.code_injective : Function.Injective (Tree.code : Tree → ZFSet.{u}) := by
  intro φ
  induction φ with
  | falsum =>
    intro ψ h
    cases ψ <;> simp_all [Tree.code, ZFSet.pair_inj]
  | equal i j =>
    intro ψ h
    cases ψ <;> simp_all [Tree.code, ZFSet.pair_inj]
  | mem i j =>
    intro ψ h
    cases ψ <;> simp_all [Tree.code, ZFSet.pair_inj]
  | imp φ ψ ihφ ihψ =>
    intro χ h
    cases χ <;> simp_all [Tree.code, ZFSet.pair_inj]
    exact ⟨ihφ rfl, ihψ rfl⟩
  | all φ ih =>
    intro ψ h
    cases ψ <;> simp_all [Tree.code, ZFSet.pair_inj]
    exact ih rfl

/-- Free-variable Mathlib formulas are translated by their standard context conversion. -/
theorem formula_tree_realize_iff {A : ZFSet.{u}} {n : ℕ}
    (φ : membershipLanguage.Formula (Fin n)) (v : Fin n → A) :
    (ofFormula (BoundedFormula.relabel Sum.inr φ)).Realize A v ↔ φ.Realize v :=
  (ofFormula_realize_iff _ v).trans (Formula.realize_relabel_sumInr φ)

/-- Every raw tree has a genuine formula at each finite arity. Out-of-context atoms become
falsum, exactly as in `Tree.Realize`. -/
def Tree.toFormula : Tree → (n : ℕ) → membershipLanguage.BoundedFormula Empty n
  | .falsum, _ => .falsum
  | .equal i j, n =>
    if hi : i < n then
      if hj : j < n then .equal (.var (.inr ⟨i, hi⟩)) (.var (.inr ⟨j, hj⟩))
      else .falsum
    else .falsum
  | .mem i j, n =>
    if hi : i < n then
      if hj : j < n then
        .rel MembershipRelation.mem ![.var (.inr ⟨i, hi⟩), .var (.inr ⟨j, hj⟩)]
      else .falsum
    else .falsum
  | .imp φ ψ, n => (φ.toFormula n).imp (ψ.toFormula n)
  | .all φ, n => (φ.toFormula (n + 1)).all

/-- Recognized codes always describe actual first-order formulas, including the harmless
out-of-context-atom convention. -/
theorem Tree.toFormula_realize_iff {A : ZFSet.{u}} (φ : Tree) :
    ∀ {n : ℕ} (v : Fin n → A), (φ.toFormula n).Realize default v ↔ φ.Realize A v := by
  induction φ with
  | falsum => intros; rfl
  | equal i j =>
    intro n v
    by_cases hi : i < n <;> by_cases hj : j < n <;>
      simp [Tree.toFormula, Tree.Realize, hi, hj, BoundedFormula.Realize]
  | mem i j =>
    intro n v
    by_cases hi : i < n <;> by_cases hj : j < n <;>
      simp [Tree.toFormula, Tree.Realize, hi, hj, BoundedFormula.Realize]
    rfl
  | imp φ ψ ihφ ihψ => intro n v; exact imp_congr (ihφ v) (ihψ v)
  | all φ ih => intro n v; exact forall_congr' fun x => ih (Fin.snoc v x)

/-- The same actual formula with its finite context treated as free variables. -/
def Tree.toFreeFormula (φ : Tree) (n : ℕ) : membershipLanguage.Formula (Fin n) :=
  (φ.toFormula n).toFormula.relabel (Sum.elim Empty.elim id)

theorem Tree.toFreeFormula_realize_iff {A : ZFSet.{u}} (φ : Tree) {n : ℕ}
    (v : Fin n → A) : (φ.toFreeFormula n).Realize v ↔ φ.Realize A v := by
  rw [Tree.toFreeFormula, Formula.realize_relabel, BoundedFormula.realize_toFormula]
  have he : (v ∘ Sum.elim Empty.elim id) ∘ Sum.inl = (default : Empty → A) :=
    Subsingleton.elim _ _
  rw [he]
  exact φ.toFormula_realize_iff v

end Scotts.SetTheory.FormulaTrees
end Mod_Scotts_SetTheory_FormulaTrees

section Mod_Scotts_Category_CantorFlips
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! The actual Cantor-space translations used in the coinitiality proof. -/

namespace Scotts.Category.CantorFlips

open Scotts.Cohen

abbrev Space := Set ℕ

def finiteMask (n : ℕ) : Set ℕ := {i | 0 < i ∧ i ≤ n}
def infiniteMask : Set ℕ := {i | 0 < i}
def tailMask (n : ℕ) : Set ℕ := {i | n < i}

noncomputable def finiteFlip (n : ℕ) : Space → Space := toggle (finiteMask n)
noncomputable def infiniteFlip : Space → Space := toggle infiniteMask
noncomputable def tail (n : ℕ) : Space → Space := toggle (tailMask n)

theorem tail_comp (n : ℕ) (x : Space) : infiniteFlip (tail n x) = finiteFlip n x := by
  classical
  ext i
  by_cases hi : 0 < i <;> by_cases hn : i ≤ n <;>
    simp [finiteFlip, infiniteFlip, tail, toggle, finiteMask, infiniteMask, tailMask,
      hi, hn, show (n < i ↔ ¬ i ≤ n) from not_le.symm]
  omega

/-- The ordinary nonempty finite-condition cylinders form a countable family. -/
def basic : Set (Set Space) := Set.range (Condition.cylinder (I := ℕ))

private theorem condition_code_injective : Function.Injective
    (fun p : Condition ℕ => (p.positive, p.negative)) := by
  intro p q h
  cases p
  cases q
  cases h
  rfl

theorem basic_countable : basic.Countable := by
  let : Countable (Condition ℕ) := condition_code_injective.countable
  exact Set.countable_range _

theorem basic_nonempty {U : Set Space} (hU : U ∈ basic) : U.Nonempty := by
  obtain ⟨p, rfl⟩ := hU
  exact p.cylinder_nonempty

theorem condition_tail_fixed (p : Condition ℕ) :
    ∃ n, ∀ x, tail n x ∈ p.cylinder ↔ x ∈ p.cylinder := by
  classical
  let n := (p.positive ∪ p.negative).sup id
  refine ⟨n, fun x => p.cylinder_agreement ?_⟩
  intro i hi
  have hin : i ≤ n := Finset.le_sup (f := id) (Finset.mem_union.mpr hi)
  simp only [tail, toggle, Set.mem_ofPred_eq, tailMask]
  simp [not_lt.mpr hin]

theorem tail_stabilizes {U : Set Space} (hU : U ∈ basic) :
    ∃ n, ∀ x ∈ U, tail n x ∈ U := by
  obtain ⟨p, rfl⟩ := hU
  obtain ⟨n, hn⟩ := condition_tail_fixed p
  exact ⟨n, fun x hx => (hn x).mpr hx⟩

theorem tail_involutive (n : ℕ) : Function.Involutive (tail n) :=
  toggle_involutive _

/-- Package an arbitrary extension of the digit map with the concrete
translations. All topological combinatorics above are thereby discharged. -/
noncomputable def data {M : Type*} (bit : Space → M → Bool) : FlipData Space M where
  bit := bit
  finiteFlip := finiteFlip
  infiniteFlip := infiniteFlip
  tail := tail
  tail_comp := tail_comp

end Scotts.Category.CantorFlips
end Mod_Scotts_Category_CantorFlips

section Mod_Scotts_Cohen_CoordinateLimits
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Ordinary Cohen limits through coordinate factors

Finite conditions use only finitely many coordinates. In an increasing cover of the
coordinate set, all coordinates of each condition therefore appear together at one stage.
Consequently coherent isomorphisms of the positive coordinate factors extend uniquely to
the full Cohen completions. No assumption on the cofinality of the indexing chain is needed.
-/

open Set
open Scotts.Forcing

namespace Scotts.Cohen

universe u v w
variable {I : Type u} {J : Type v} {κ : Type w}
  [SemilatticeSup κ] [Nonempty κ]

/-- The nonzero part of the specified coordinate factor. -/
def positiveCoordinateFactor (s : Set I) : Set (Algebra I) :=
  {b | Supports s b.val ∧ ⊥ < b}

theorem finite_coordinates_in_one_stage (S : κ → Set I) (hS : Monotone S)
    (hcover : ∀ i : I, ∃ k, i ∈ S k) (p : Finset I) :
    ∃ k, (↑p : Set I) ⊆ S k := by
  classical
  induction p using Finset.induction_on with
  | empty => exact ⟨Classical.arbitrary κ, by simp⟩
  | @insert i p _ ih =>
    obtain ⟨k, hik⟩ := hcover i
    obtain ⟨l, hpl⟩ := ih
    refine ⟨k ⊔ l, ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hS le_sup_left hik
    · exact hS le_sup_right (hpl hj)

/-- The union of positive coordinate factors in an increasing coordinate cover is genuinely
order dense in the full Cohen algebra; this is proved from finite-condition density. -/
theorem positiveDense_iUnion_coordinateFactors (S : κ → Set I) (hS : Monotone S)
    (hcover : ∀ i : I, ∃ k, i ∈ S k) :
    PositiveDense (⋃ k, positiveCoordinateFactor (S k)) := by
  classical
  constructor
  · intro a
    obtain ⟨k, hak⟩ := Set.mem_iUnion.mp a.property
    exact hak.2
  · intro b hb
    obtain ⟨p, hp⟩ := exists_condition_below hb
    obtain ⟨k, hk⟩ := finite_coordinates_in_one_stage S hS hcover (p.positive ∪ p.negative)
    have hsupport : Supports (S k) p.value.val := by
      apply p.supports_cylinder.mono
      simpa only [Finset.coe_union] using hk
    exact ⟨⟨p.value, Set.mem_iUnion.mpr ⟨k, hsupport, p.value_pos⟩⟩, hp⟩

/-- Actual coherent stage isomorphisms extend uniquely to the full ordinary Cohen algebras.
The source and target stage sets are required to be the indicated positive coordinate factors;
the density of their unions is discharged here rather than assumed. -/
theorem exists_unique_coordinate_limit_iso
    (S : κ → Set I) (T : κ → Set J) (hS : Monotone S) (hT : Monotone T)
    (hcoverS : ∀ i : I, ∃ k, i ∈ S k) (hcoverT : ∀ j : J, ∃ k, j ∈ T k)
    (F : CoherentSystem (Algebra I) (Algebra J) κ)
    (hsource : ∀ k, F.source k = positiveCoordinateFactor (S k))
    (htarget : ∀ k, F.target k = positiveCoordinateFactor (T k)) :
    ∃! Φ : Algebra I ≃o Algebra J, ∀ k (a : F.source k), Φ a.val = (F.iso k a).val := by
  have hs : PositiveDense F.sourceUnion := by
    change PositiveDense (⋃ k, F.source k)
    simp_rw [hsource]
    exact positiveDense_iUnion_coordinateFactors S hS hcoverS
  have ht : PositiveDense F.targetUnion := by
    change PositiveDense (⋃ k, F.target k)
    simp_rw [htarget]
    exact positiveDense_iUnion_coordinateFactors T hT hcoverT
  exact ⟨F.completeIso hs ht, F.completeIso_apply hs ht,
    fun Φ hΦ => F.completeIso_unique hs ht Φ hΦ⟩

end Scotts.Cohen
end Mod_Scotts_Cohen_CoordinateLimits


