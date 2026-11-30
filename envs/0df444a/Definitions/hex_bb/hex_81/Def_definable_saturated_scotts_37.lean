-- Prove2me | Definitions.hex_bb.hex_81.Def_definable_saturated_scotts_37
-- name    : definable_saturated_scotts_37
-- status  : Definition
-- author  : @kmehltretter82
-- created : 2026-11-30T04:28:13.843944+00:00
-- url     : https://prove2.me/theorems/bb813d72-d99b-5613-9dfe-059e8a659c0c
-- title:
--   Definable saturated arithmetic: forcing and category library (part 37)
-- statement:
--   Part 37 of the Collapse-Cohen forcing, internal saturated ultrapower, and hereditary category-obstruction development proving the relative consistency of CH with a definable saturated arithmetic isomorphism type having no ordinal-definable copy.
--
--   Includes topologically ordered modules: Scotts.Cohen.RealPairCodes, Scotts.Cohen.ProductLocalDecision, Scotts.Cohen.RelativeCosetTreeStep, Scotts.Forcing.GraphQueryEvaluation, Scotts.Forcing.InternalArithmeticDiagonal, Scotts.Forcing.InternalUltrapowerLowerBound, Scotts.Cohen.HereditaryNativeModel, Scotts.Cohen.BooleanCategoryLocality, ... (15 modules).
--
--   **Formalization Note.** Ported under Apache-2.0 from Elliot Glazer's `definable-saturated` (commit `e683bba9e758323b43dd1d6206ed2f6fc9510f06`), reusing `Def_definable_saturated_arithmetic` and `Def_CH_Cohen_Library10`.
-- source:
--   https://github.com/elliotglazer/definable-saturated/tree/e683bba9e758323b43dd1d6206ed2f6fc9510f06/Scotts

import Definitions.hex_5a.hex_8d.Def_definable_saturated_arithmetic
import Definitions.hex_da.hex_77.Def_definable_saturated_erdos501
import Definitions.hex_29.hex_97.Def_definable_saturated_scotts_36
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Order.Group.End
import Mathlib.Data.Countable.Defs
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Preimage
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Order
import Mathlib.Data.List.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.PFun
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Countable
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.Logic.Denumerable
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

section Mod_Scotts_Cohen_RealPairCodes
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! Actual Boolean real names coding two real names. The coordinate bijection
is ground data. Decoding is extensional below every condition and commutes
with every full Boolean automorphism. These are semantic operations on `bSet`,
not an assumed ordinary real space or an unproved syntax substitution. -/

namespace Scotts.Cohen

open Set bSet Scotts.Forcing
open scoped Flypitch

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

theorem realName_subset_below {a b : ℕ → β} {Γ : β}
    (h : ∀ n, Γ ⊓ a n ≤ b n) : Γ ≤ realName a ⊆ᴮ realName b := by
  rw [subset_unfold]
  apply le_iInf
  intro i
  rw [← _root_.deduction]
  change Γ ⊓ a i.down ≤ nameBits (realName b) i.down
  rw [nameBits_realName]
  exact h i.down

theorem realName_eq_below {a b : ℕ → β} {Γ : β}
    (h : ∀ n, Γ ⊓ a n = Γ ⊓ b n) : Γ ≤ realName a =ᴮ realName b := by
  rw [bv_eq_unfold]
  exact le_inf (realName_subset_below (fun n => (h n).le.trans inf_le_right))
    (realName_subset_below (fun n => (h n).symm.le.trans inf_le_right))

noncomputable def reindexReal (f : ℕ → ℕ) (r : bSet β) : bSet β :=
  realName (fun n => nameBits r (f n))

theorem reindexReal_congr (f : ℕ → ℕ) {r t : bSet β} {Γ : β}
    (h : Γ ≤ r =ᴮ t) : Γ ≤ reindexReal f r =ᴮ reindexReal f t := by
  apply realName_eq_below
  intro n
  exact OpenReading.ext_inf_eq_of_eq B_ext_mem_right r t Γ h

theorem reindexReal_covariance (f : ℕ → ℕ) (σ : β ≃o β) (r : bSet β) :
    reindexReal f (mapName σ r) = mapName σ (reindexReal f r) := by
  simp only [reindexReal, nameBits_mapName, mapName_realName]

noncomputable def realPairIndex : (Bool × ℕ) ≃ ℕ := Classical.choice inferInstance

noncomputable def realPairCode (r : Bool → bSet β) : bSet β :=
  realName (fun k => nameBits (r (realPairIndex.symm k).1) (realPairIndex.symm k).2)

noncomputable def realPairRow (b : Bool) (r : bSet β) : bSet β :=
  reindexReal (fun n => realPairIndex (b, n)) r

theorem realPairCode_real (r : Bool → bSet β) : (⊤ : β) ≤ realPairCode r ⊆ᴮ omega :=
  realName_subset_omega _

theorem realPairRow_real (b : Bool) (r : bSet β) : (⊤ : β) ≤ realPairRow b r ⊆ᴮ omega := by
  unfold realPairRow reindexReal
  exact realName_subset_omega _

@[simp] theorem realPairRow_bits (b : Bool) (r : bSet β) (n : ℕ) :
    nameBits (realPairRow b r) n = nameBits r (realPairIndex (b, n)) := by
  unfold realPairRow reindexReal
  exact nameBits_realName _ _

@[simp] theorem realPairCode_bits (r : Bool → bSet β) (b : Bool) (n : ℕ) :
    nameBits (realPairCode r) (realPairIndex (b, n)) = nameBits (r b) n := by
  simp only [realPairCode, nameBits_realName, Equiv.symm_apply_apply]

theorem realPairRow_code (r : Bool → bSet β) {Γ : β}
    (hr : ∀ b, Γ ≤ r b ⊆ᴮ omega) (b : Bool) :
    Γ ≤ realPairRow b (realPairCode r) =ᴮ r b := by
  have he : realPairRow b (realPairCode r) = realName (nameBits (r b)) := by
    unfold realPairRow reindexReal
    simp only [realPairCode_bits]
  rw [he]
  exact bv_symm (eq_realName_of_subset_omega (hr b))

theorem realPairCode_rows (r : bSet β) {Γ : β} (hr : Γ ≤ r ⊆ᴮ omega) :
    Γ ≤ realPairCode (fun b => realPairRow b r) =ᴮ r := by
  have he : realPairCode (fun b => realPairRow b r) = realName (nameBits r) := by
    unfold realPairCode
    congr 1
    funext n
    rw [realPairRow_bits]
    exact congrArg (nameBits r) (realPairIndex.apply_symm_apply n)
  rw [he]
  exact bv_symm (eq_realName_of_subset_omega hr)

theorem realPairRow_covariance (b : Bool) (σ : β ≃o β) (r : bSet β) :
    realPairRow b (mapName σ r) = mapName σ (realPairRow b r) :=
  reindexReal_covariance _ σ r

theorem realPairCode_covariance (σ : β ≃o β) (r : Bool → bSet β) :
    realPairCode (fun b => mapName σ (r b)) = mapName σ (realPairCode r) := by
  simp only [realPairCode, nameBits_mapName, mapName_realName]

end Scotts.Cohen
end Mod_Scotts_Cohen_RealPairCodes

section Mod_Scotts_Cohen_ProductLocalDecision
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Conditional local decision from actual enlarged-base readings. All
forcing conditions remain arbitrary full-product conditions. The theorem
isolates the category consequence of a reading without assuming that the
reading has already been constructed for every predicate. -/

namespace Scotts.Cohen.ProductCategoryIdeal

set_option backward.isDefEq.respectTransparency false

open Set bSet Lattice Flypitch Flypitch.RegularOpens Scotts.Forcing
open ProductAlgebra ProductCoordinateFactors OpenReading
open scoped Flypitch

variable {I X : Type} [TopologicalSpace X] [Nonempty X] [Uncountable I]

theorem coefficient_le_nullValue_below (S : Set I) (hS : S.Countable)
    (E : bSet (ProductAlgebra.Algebra X (Set I)) → ProductAlgebra.Algebra X (Set I))
    (hE : B_ext E) (Δ : ProductAlgebra.Algebra X (Set I))
    (a : ProductAlgebra.Algebra X (Set S)) (q : Condition ℕ)
    (hread : ∀ r : bSet (ProductAlgebra.Algebra X (Set I)),
      (⊤ : ProductAlgebra.Algebra X (Set I)) ≤ r ⊆ᴮ omega →
      MeetsBaseDenseNames (embedding S) r →
      (Δ ⊓ embedding S a) ⊓ bitPattern (nameBits r) q ≤ E r) :
    Δ ⊓ embedding S a ≤ nullValue (fun r => bitPattern (nameBits r) q ⊓ (E r)ᶜ) := by
  obtain ⟨e, _, he⟩ := ProductFreshGenerics.exists_fresh_real (X := X) S hS
  apply le_trans ?_ (nullOverValue_le_nullValue S hS _)
  apply le_nullOverValue_of_top_tests (embedding S) _
    (B_ext_inf (bitPattern_ext_real q) (B_ext_neg (h := hE)))
    (realName (fun n => rightHom (coordinateBit (e n)))) (realName_subset_omega _) he
  intro r hr hg
  apply le_compl_iff_disjoint_right.mpr
  apply disjoint_iff_inf_le.mpr
  rw [← inf_assoc]
  exact (inf_le_inf_right _ (hread r hr hg)).trans_eq inf_compl_eq_bot

/-- Below the retained condition, nonnullity yields a finite cylinder on
which the predicate is conull. This conclusion is a Boolean existential. -/
theorem local_decision_of_reading_below (S : Set I) (hS : S.Countable)
    (E : bSet (ProductAlgebra.Algebra X (Set I)) → ProductAlgebra.Algebra X (Set I))
    (hE : B_ext E) (d : Condition ℕ → ProductAlgebra.Algebra X (Set S))
    (Δ : ProductAlgebra.Algebra X (Set I))
    (hread : ∀ r : bSet (ProductAlgebra.Algebra X (Set I)),
      (⊤ : ProductAlgebra.Algebra X (Set I)) ≤ r ⊆ᴮ omega →
      MeetsBaseDenseNames (embedding S) r →
      Δ ⊓ E r = Δ ⊓ ⨆ q, embedding S (d q) ⊓ bitPattern (nameBits r) q) :
    Δ ⊓ (nullValue E)ᶜ ≤ ⨆ q : Condition ℕ,
      nullValue (fun r => bitPattern (nameBits r) q ⊓ (E r)ᶜ) := by
  have hn := nullValue_eq_compl_of_reading_below S hS E hE d Δ hread
  have hc := congrArg (fun z => Δ ⊓ zᶜ) hn
  simp only [compl_inf, compl_compl, inf_sup_left, inf_compl_eq_bot, bot_sup_eq] at hc
  rw [hc, inf_iSup_eq]
  apply iSup_mono
  intro q
  apply coefficient_le_nullValue_below S hS E hE Δ (d q) q
  intro r hr hg
  have hh : (Δ ⊓ embedding S (d q)) ⊓ bitPattern (nameBits r) q ≤
      Δ ⊓ ⨆ p, embedding S (d p) ⊓ bitPattern (nameBits r) p :=
    le_inf (inf_le_left.trans inf_le_left)
      (le_iSup_of_le q (le_inf (inf_le_left.trans inf_le_right) inf_le_right))
  rw [← hread r hr hg] at hh
  exact hh.trans inf_le_right

theorem local_decision_of_reading (S : Set I) (hS : S.Countable)
    (E : bSet (ProductAlgebra.Algebra X (Set I)) → ProductAlgebra.Algebra X (Set I))
    (hE : B_ext E) (d : Condition ℕ → ProductAlgebra.Algebra X (Set S))
    (hread : ∀ r : bSet (ProductAlgebra.Algebra X (Set I)),
      (⊤ : ProductAlgebra.Algebra X (Set I)) ≤ r ⊆ᴮ omega →
      MeetsBaseDenseNames (embedding S) r →
      E r = ⨆ q, embedding S (d q) ⊓ bitPattern (nameBits r) q) :
    (nullValue E)ᶜ ≤ ⨆ q : Condition ℕ,
      nullValue (fun r => bitPattern (nameBits r) q ⊓ (E r)ᶜ) := by
  simpa only [top_inf_eq] using
    local_decision_of_reading_below S hS E hE d ⊤
      (fun r hr hg => by simpa only [top_inf_eq] using hread r hr hg)

end Scotts.Cohen.ProductCategoryIdeal
end Mod_Scotts_Cohen_ProductLocalDecision

section Mod_Scotts_Cohen_RelativeCosetTreeStep
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# The total step for a native relative-tree history

Coherent histories with injective row lists use their exact completed union.
The guarded split kernel preserves algebraic requirements on every output
label, while semantic validity is propagated only on the retained region.
A syntactically invalid history has an explicit checked fallback node.
-/

open bSet collapse_algebra
open scoped Flypitch

namespace Scotts.Cohen.RelativeCosetTree

open Scotts.Forcing ProductRelativeOrbit RelativeConjugacyKernels
open CollapsedRequirementSchedule CollapseCountableRecursion

variable {I T : Type} {K : Type*}

def defaultNode (t₀ : T) (x : I) : NodeData I T :=
  ⟨⟨{x}, Set.countable_singleton x, OrderIso.refl _⟩, fun _ => t₀, t₀⟩

local instance cosetTreeStepTopology : TopologicalSpace (CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals) :=
  Flypitch.collapseSpace CollapseCohen.GroundOmegaOne CollapseCohen.GroundReals

variable [Uncountable I] [LinearOrder K] [Countable K]
  (hI : Cardinal.mk I ≤ Cardinal.continuum) (hT : Cardinal.mk T ≤ Cardinal.continuum)
  (t₀ : T) (F : T → RelativeGroup I) (hF : IsLocallyGenericFamily F)
  (name : bSet (CollapseCohen.Algebra I)) (a : 𝔹_collapse.{0})
  (hinside : ∀ s : Set T, s.Countable → ∃ i, i ∉ s ∧
    a ≤ orbitEq (CollapseCohen.collapseEmbedding I) name (F i) 1)
  (houtside : ∀ C : SmallFactor I, ∀ r : C.val ≃o C.val,
    ∀ s : Set T, s.Countable → ∃ i, i ∉ s ∧
      a ⊓ orbitEq (CollapseCohen.collapseEmbedding I) name (F i) 1 = ⊥ ∧
      ∀ b : C.val, (F i).val (CollapseCohen.cohenEmbedding I b.val) =
        CollapseCohen.cohenEmbedding I (r b).val)
  (bits : K → Bool) (prev : K → NodeData I T) (x : I)

noncomputable def nativeStep : TotalName (nodeBound hI hT) := by
  classical
  exact if hg : GoodHistory prev bits then
    ⟨kernel hI F hF name a hinside houtside
        (historySource prev bits) (historyTarget prev) hg.source_injective hg.target_injective
        (historyUnion prev hg.coherent) x hT,
      kernel_mem hI F hF name a hinside houtside
        (historySource prev bits) (historyTarget prev) hg.source_injective hg.target_injective
        (historyUnion prev hg.coherent) x hT⟩
  else ⟨check (code (nodeBound hI hT) (defaultNode t₀ x)), check_code_mem _ _⟩

theorem nativeStep_properties (hg : GoodHistory prev bits) (n : NodeData I T)
    {Γ : 𝔹_collapse.{0}} (hΓ : ⊥ < Γ)
    (hn : Γ ≤ (nativeStep hI hT t₀ F hF name a hinside houtside bits prev x).val =ᴮ
      check (code (nodeBound hI hT) n)) :
    Algebraic (historyUnion prev hg.coherent) (historySource prev bits) (historyTarget prev) x n := by
  classical
  apply kernel_properties hI F hF name a hinside houtside
    (historySource prev bits) (historyTarget prev) hg.source_injective hg.target_injective
    (historyUnion prev hg.coherent) x hT n hΓ
  simpa only [nativeStep, dif_pos hg] using hn

/-- Every labelled map extends every predecessor, with no semantic validity
assumption on that label. Freshness and task capture are equally unconditional. -/
theorem nativeStep_extends (hg : GoodHistory prev bits) (n : NodeData I T)
    {Γ : 𝔹_collapse.{0}} (hΓ : ⊥ < Γ)
    (hn : Γ ≤ (nativeStep hI hT t₀ F hF name a hinside houtside bits prev x).val =ᴮ
      check (code (nodeBound hI hT) n)) :
    (∀ k, n.map.Extends (prev k).map) ∧ x ∈ n.map.coordinates ∧
      (∀ ε, n.edge ε ∉ Set.range (historySource prev bits)) ∧
      n.target ∉ Set.range (historyTarget prev) := by
  have hs := nativeStep_properties hI hT t₀ F hF name a hinside houtside bits prev x hg n hΓ hn
  exact ⟨fun k => hs.1.trans (historyUnion_extends prev hg.coherent k), hs.2⟩

/-- Eventual validity of every old pair passes through the completed union
and the shared split. This does not demand readings of a row before insertion. -/
theorem nativeStep_label_validity (hg : GoodHistory prev bits) (n : NodeData I T)
    (Γ : 𝔹_collapse.{0}) (hΓa : Γ ≤ a)
    (hpair : ∀ β γ : K, β ≤ γ → Γ ≤
      validityValue (fun _ : Unit => F (historySource prev bits β))
        (fun _ : Unit => F (historyTarget prev β)) (prev γ).map)
    (hn : Γ ≤ (nativeStep hI hT t₀ F hF name a hinside houtside bits prev x).val =ᴮ
      check (code (nodeBound hI hT) n)) :
    Γ ≤ validityValue (fun k => F (historySource prev bits k))
      (fun k => F (historyTarget prev k)) n.map ⊓ nodeValidity F name n := by
  classical
  have hu := validity_historyUnion prev hg.coherent F bits Γ hpair
  have hk : Γ ≤ kernel hI F hF name a hinside houtside
      (historySource prev bits) (historyTarget prev) hg.source_injective hg.target_injective
      (historyUnion prev hg.coherent) x hT =ᴮ check (code (nodeBound hI hT) n) := by
    simpa only [nativeStep, dif_pos hg] using hn
  exact (le_inf (le_inf hΓa hu) hk).trans
    (kernel_label_validity hI F hF name a hinside houtside
      (historySource prev bits) (historyTarget prev) hg.source_injective hg.target_injective
      (historyUnion prev hg.coherent) x hT n)

/-- A positive output label has one common positive refinement carrying
the old tuple and both new pairs, with their opposite stabilizer signs. -/
theorem nativeStep_local_good (hg : GoodHistory prev bits) (n : NodeData I T)
    {Γ : 𝔹_collapse.{0}} (hΓ : ⊥ < Γ) (hΓa : Γ ≤ a)
    (hpair : ∀ β γ : K, β ≤ γ → Γ ≤
      validityValue (fun _ : Unit => F (historySource prev bits β))
        (fun _ : Unit => F (historyTarget prev β)) (prev γ).map)
    (hn : Γ ≤ (nativeStep hI hT t₀ F hF name a hinside houtside bits prev x).val =ᴮ
      check (code (nodeBound hI hT) n)) :
    ∃ d : 𝔹_collapse.{0}, ⊥ < d ∧ d ≤ Γ ∧
      Good (fun k => F (historySource prev bits k))
        (fun k => F (historyTarget prev k)) n.map d ∧ Certified F name n d := by
  classical
  apply kernel_local_good hI F hF name a hinside houtside
    (historySource prev bits) (historyTarget prev) hg.source_injective hg.target_injective
    (historyUnion prev hg.coherent) x hT n hΓ
  · simpa only [nativeStep, dif_pos hg] using hn
  · exact le_inf hΓa (validity_historyUnion prev hg.coherent F bits Γ hpair)

end Scotts.Cohen.RelativeCosetTree
end Mod_Scotts_Cohen_RelativeCosetTreeStep

section Mod_Scotts_Forcing_GraphQueryEvaluation
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! Evaluation of actual unary and binary graph queries at given outputs.
All assertions hold below an arbitrary condition. Only the genuine Boolean
function predicate and membership of the displayed pairs are assumed. -/

namespace Scotts.Forcing.BooleanArithmeticGuardedCovariance

open bSet Lattice BooleanArithmeticTruth
open Scotts.Arithmetic.SyntaxTrees
open scoped Flypitch

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

theorem graph_function_output_eq {F r a b : bSet β} {Γ : β}
    (hf : Γ ≤ is_func F) (ha : Γ ≤ pair r a ∈ᴮ F) (hb : Γ ≤ pair r b ∈ᴮ F) :
    Γ ≤ a =ᴮ b := by
  have h := hf.trans (iInf_le _ r |>.trans (iInf_le _ r) |>.trans
    (iInf_le _ a) |>.trans (iInf_le _ b))
  exact (le_inf ((le_inf h (le_inf ha hb)).trans bv_imp_elim) bv_refl).trans bv_imp_elim

theorem functional_graph_evaluation (F r a : bSet β) (E : bSet β → β) (hE : B_ext E)
    {Γ : β} (hf : Γ ≤ is_func F) (ha : Γ ≤ pair r a ∈ᴮ F) :
    Γ ⊓ (⨆ x : bSet β, (pair r x ∈ᴮ F) ⊓ E x) = Γ ⊓ E a := by
  apply le_antisymm
  · rw [inf_iSup_eq]
    apply iSup_le
    intro x
    apply le_inf inf_le_left
    have he : Γ ⊓ ((pair r x ∈ᴮ F) ⊓ E x) ≤ x =ᴮ a :=
      graph_function_output_eq (inf_le_left.trans hf) (inf_le_right.trans inf_le_left)
        (inf_le_left.trans ha)
    exact (le_inf he (inf_le_right.trans inf_le_right)).trans (hE x a)
  · apply le_inf inf_le_left
    apply le_iSup_of_le a
    exact le_inf (inf_le_left.trans ha) inf_le_right

theorem guardedTruth_snoc_ext (C : Code β) (p : FormulaTree)
    {n : ℕ} (v : Fin n → bSet β) : B_ext (fun x => guardedTruth C p (Fin.snoc v x)) := by
  intro x y
  have h := guardedTruth_congr C p (Fin.snoc v x) (Fin.snoc v y) (Γ := x =ᴮ y) (by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.snoc_last]; exact le_rfl
    · simp only [Fin.snoc_castSucc]; exact bv_refl)
  exact h.le.trans inf_le_right

theorem graphQuery_snoc_ext (C : Code β) (F : bSet β) (p : FormulaTree)
    {n : ℕ} (v : Fin n → bSet β) (r : bSet β) :
    B_ext (fun x => graphQuery C F p (Fin.snoc v x) r) := by
  intro x y
  have h := graphQuery_congr C C F F p (Fin.snoc v x) (Fin.snoc v y) r
    (Γ := x =ᴮ y) ⟨bv_refl, bv_refl, bv_refl, bv_refl, bv_refl⟩ bv_refl (by
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [Fin.snoc_last]; exact le_rfl
      · simp only [Fin.snoc_castSucc]; exact bv_refl)
  exact h.le.trans inf_le_right

theorem graphQuery_eq_guardedTruth (C : Code β) (F : bSet β) (p : FormulaTree)
    {n : ℕ} (v : Fin n → bSet β) (r a : bSet β) {Γ : β}
    (hf : Γ ≤ is_func F) (ha : Γ ≤ pair r a ∈ᴮ F) :
    Γ ⊓ graphQuery C F p v r = Γ ⊓ guardedTruth C p (Fin.snoc v a) :=
  functional_graph_evaluation F r a _ (guardedTruth_snoc_ext C p v) hf ha

theorem binaryGraphQuery_eq_guardedTruth (C : Code β) (F : bSet β) (p : FormulaTree)
    {n : ℕ} (v : Fin n → bSet β) (r t a b : bSet β) {Γ : β}
    (hf : Γ ≤ is_func F) (ha : Γ ≤ pair r a ∈ᴮ F) (hb : Γ ≤ pair t b ∈ᴮ F) :
    Γ ⊓ binaryGraphQuery C F p v r t =
      Γ ⊓ guardedTruth C p (Fin.snoc (Fin.snoc v a) b) :=
  (functional_graph_evaluation F r a _ (graphQuery_snoc_ext C F p v t) hf ha).trans
    (graphQuery_eq_guardedTruth C F p (Fin.snoc v a) t b hf hb)

theorem graphQuery_eq_formulaTruth (C : Code β) (F : bSet β) (p : FormulaTree)
    {n : ℕ} (v : Fin n → bSet β) (r a : bSet β) {Γ : β}
    (hf : Γ ≤ is_func F) (ha : Γ ≤ pair r a ∈ᴮ F)
    (hv : ∀ i, Γ ≤ v i ∈ᴮ C.domain) (ham : Γ ≤ a ∈ᴮ C.domain) :
    Γ ⊓ graphQuery C F p v r = Γ ⊓ formulaTruth C p (Fin.snoc v a) :=
  (graphQuery_eq_guardedTruth C F p v r a hf ha).trans
    (guardedTruth_eq_below C p _ (fun i => Fin.lastCases
      (by simpa only [Fin.snoc_last] using ham)
      (fun j => by simpa only [Fin.snoc_castSucc] using hv j) i))

theorem binaryGraphQuery_eq_formulaTruth (C : Code β) (F : bSet β) (p : FormulaTree)
    {n : ℕ} (v : Fin n → bSet β) (r t a b : bSet β) {Γ : β}
    (hf : Γ ≤ is_func F) (ha : Γ ≤ pair r a ∈ᴮ F) (hb : Γ ≤ pair t b ∈ᴮ F)
    (hv : ∀ i, Γ ≤ v i ∈ᴮ C.domain)
    (ham : Γ ≤ a ∈ᴮ C.domain) (hbm : Γ ≤ b ∈ᴮ C.domain) :
    Γ ⊓ binaryGraphQuery C F p v r t = Γ ⊓ formulaTruth C p (Fin.snoc (Fin.snoc v a) b) :=
  (functional_graph_evaluation F r a _ (graphQuery_snoc_ext C F p v t) hf ha).trans
    (graphQuery_eq_formulaTruth C F p (Fin.snoc v a) t b hf hb
      (fun i => Fin.lastCases (by simpa only [Fin.snoc_last] using ham)
        (fun j => by simpa only [Fin.snoc_castSucc] using hv j) i) hbm)

end Scotts.Forcing.BooleanArithmeticGuardedCovariance
end Mod_Scotts_Forcing_GraphQueryEvaluation

section Mod_Scotts_Forcing_InternalArithmeticDiagonal
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Countable arithmetic rows with arbitrary internal parameter sequences are
realized in the actual internal ultrapower. Internally mixed syntax is handled
separately by the uniform row-normalization bridge; no identification with that
internally quantified predicate is assumed here. -/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.InternalArithmeticDiagonal

open ArithmeticOperations InternalUltrapowerRelations InternalUltrapowerCode
open InternalUltrapowerCoordinates InternalUltrapowerTruthSets InternalLos
open BooleanArithmeticTruth BooleanArithmeticCongruence BooleanDiagonalSaturation
open Scotts.Arithmetic.SyntaxTrees
variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

structure Row (β : Type) [NontrivialCompleteBooleanAlgebra β] where
  tree : FormulaTree
  arity : ℕ
  parameters : Fin arity → bSet β

noncomputable def coordinateTruth (r : Row β) (m : ℕ) (x : bSet β) : β :=
  formulaTruth canonical r.tree (Fin.snoc (fun i => coordinate (r.parameters i) m) x)

noncomputable def rowTruth (U : bSet β) (r : Row β) (x : bSet β) : β :=
  formulaTruth (ultrapower U) r.tree (Fin.snoc (fun i => className U (r.parameters i)) x)

theorem coordinateTruth_ext (r : Row β) (m : ℕ) : B_ext (coordinateTruth r m) :=
  formula_last_ext canonical r.tree _

theorem rowTruth_ext (U : bSet β) (r : Row β) : B_ext (rowTruth U r) :=
  formula_last_ext (ultrapower U) r.tree _

theorem row_los {U : bSet β} (r : Row β) {f : bSet β} {Γ : β}
    (hU : Γ ≤ InternalUltrafilter.value U)
    (hv : ∀ i, Γ ≤ is_function omega omega (r.parameters i))
    (hf : Γ ≤ is_function omega omega f) :
    Γ ⊓ rowTruth U r (className U f) =
      Γ ⊓ (truthName (fun m => coordinateTruth r m (coordinate f m)) ∈ᴮ U) := by
  have h := los U r.tree (Fin.snoc r.parameters f) hU (snoc_functions hv hf)
  rw [class_snoc] at h
  have he : formulaSet r.tree (Fin.snoc r.parameters f) =
      truthName (fun m => coordinateTruth r m (coordinate f m)) := by
    apply congrArg truthName
    funext m
    unfold fiber coordinateTruth
    rw [coordinate_snoc]
  exact h.trans (congrArg (fun z : bSet β => Γ ⊓ (z ∈ᴮ U)) he)

/-- Realization of a countable family of genuine arithmetic rows, with no
groundness assumption on its parameter sequences or finite witnesses. -/
theorem realize_rows (r : ℕ → Row β) {U : bSet β} {Γ : β}
    (hU : Γ ≤ InternalUltrafilter.value U)
    (hr : ∀ i j, Γ ≤ is_function omega omega ((r i).parameters j))
    (hfin : ∀ k : ℕ, ∃ x : bSet β, Γ ≤ x ∈ᴮ quotientDomain U ∧
      ∀ i ≤ k, Γ ≤ rowTruth U (r i) x) :
    ∃ x : bSet β, Γ ≤ x ∈ᴮ quotientDomain U ∧ ∀ i, Γ ≤ rowTruth U (r i) x := by
  have hfinit : ∀ k : ℕ, ∃ f : bSet β, Γ ≤ is_function omega omega f ∧
      ∀ i ≤ k, Γ ≤ truthName (fun m => coordinateTruth (r i) m (coordinate f m)) ∈ᴮ U := by
    intro k
    obtain ⟨x, hx, hrows⟩ := hfin k
    obtain ⟨f, hf, he⟩ := quotient_representative hx
    have hff := mem_functions_iff.mp hf
    refine ⟨f, hff, ?_⟩
    intro i hi
    have hrow : Γ ≤ rowTruth U (r i) (className U f) :=
      bv_rw' (bv_symm he) (h_congr := rowTruth_ext U (r i)) (H_new := hrows i hi)
    exact ((le_inf le_rfl hrow).trans_eq (row_los (r i) hU (hr i) hff)).trans inf_le_right
  obtain ⟨f, hf, hp⟩ := realize_coordinates (fun i => coordinateTruth (r i))
    (fun i => coordinateTruth_ext (r i)) hU hfinit
  refine ⟨className U f, class_mem_quotient hf, ?_⟩
  intro i
  exact ((le_inf le_rfl (hp i)).trans_eq (row_los (r i) hU (hr i) hf).symm).trans inf_le_right

end Scotts.Forcing.InternalArithmeticDiagonal
end Mod_Scotts_Forcing_InternalArithmeticDiagonal

section Mod_Scotts_Forcing_InternalUltrapowerLowerBound
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Eventually distinct ground sequences remain distinct in the actual internal
nonprincipal quotient, giving its genuine internal aleph-one lower bound. -/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.InternalUltrapowerCardinality

open InternalUltrapowerRelations InternalSequenceChoice ArithmeticOperations
open InternalFreeFilters TupleAssignments Scotts.Cohen

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

noncomputable def groundSequence (f : ℕ → ℕ) : bSet β :=
  sequenceName (fun n => numeral (f n))

theorem groundSequence_function (f : ℕ → ℕ) :
    (⊤ : β) ≤ is_function omega omega (groundSequence f) :=
  sequenceName_function (fun n => numeral_mem_omega (f n))

theorem groundSequence_entry (f : ℕ → ℕ) (n : ℕ) :
    (⊤ : β) ≤ pair (numeral n) (numeral (f n)) ∈ᴮ groundSequence f :=
  sequenceName_entry (β := β) (fun m => numeral (β := β) (f m)) n

theorem groundSequence_value (f : ℕ → ℕ) (n : ℕ) (x : bSet β) :
    (pair (numeral n) x ∈ᴮ groundSequence f) ≤ x =ᴮ numeral (f n) :=
  eq_of_is_function_of_eq (le_top.trans (groundSequence_function f)) bv_refl le_rfl
    (le_top.trans (groundSequence_entry f n))

theorem groundSequence_pointAgreement_zero {f g : ℕ → ℕ} {n : ℕ} (hne : f n ≠ g n) :
    pointAgreement (groundSequence f : bSet β) (groundSequence g) (numeral n) ≤ ⊥ := by
  apply iSup_le; intro x
  exact (bv_trans (bv_symm (inf_le_right.trans (inf_le_left.trans (groundSequence_value f n x))))
    (inf_le_right.trans (inf_le_right.trans (groundSequence_value g n x)))).trans_eq (check_nat_ne hne)

theorem groundSequence_agreement_bounded {f g : ℕ → ℕ} {K : ℕ}
    (hfg : ∀ n, K ≤ n → f n ≠ g n) :
    (⊤ : β) ≤ agreement (groundSequence f) (groundSequence g) ⊆ᴮ numeral K := by
  apply BooleanDiagonalSaturation.subset_by_coordinates (agreement_subset _ _)
  intro n
  by_cases hn : n < K
  · exact check_mem (PSet.ofNat_mem_of_lt hn)
  · rw [mem_agreement]
    exact (inf_le_right.trans (inf_le_right.trans
      (groundSequence_pointAgreement_zero (hfg n (Nat.le_of_not_gt hn))))).trans bot_le

theorem groundSequence_classes_distinct {U : bSet β}
    (hU : (⊤ : β) ≤ InternalUltrafilter.value U) {f g : ℕ → ℕ}
    (hfg : ∃ K, ∀ n, K ≤ n → f n ≠ g n) :
    className U (groundSequence f) =ᴮ className U (groundSequence g) ≤ ⊥ := by
  obtain ⟨K, hK⟩ := hfg
  let Γ : β := className U (groundSequence f) =ᴮ className U (groundSequence g)
  have hf : Γ ≤ free U := le_top.trans (hU.trans inf_le_left)
  have hr : Γ ≤ agreement (groundSequence f) (groundSequence g) ∈ᴮ U :=
    related_of_class_eq (le_top.trans hU) (le_top.trans (groundSequence_function f)) le_rfl
  have hmem : Γ ≤ numeral K ∈ᴮ U := upward_of_free hf hr
    (subset_of_mem_Ord (le_top.trans (numeral_mem_omega K)) (le_top.trans Ord_omega))
    (le_top.trans (groundSequence_agreement_bounded hK))
  exact bv_absurd _ hmem (avoids_of_free hf (le_top.trans (numeral_mem_omega K)))

noncomputable def prefixCode (r : ℕ → Bool) (n : ℕ) : ℕ :=
  Encodable.encode (List.ofFn (fun i : Fin n => r i.val))

theorem prefixCode_eventually_distinct {r s : ℕ → Bool} (hne : r ≠ s) :
    ∃ K, ∀ n, K ≤ n → prefixCode r n ≠ prefixCode s n := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hne
  refine ⟨k + 1, fun n hn he => hk ?_⟩
  have ht := List.ofFn_injective (Encodable.encode_injective he)
  exact congrFun ht (⟨k, by omega⟩ : Fin n)

theorem ground_aleph_one_injects_quotient (U : bSet β)
    (hU : (⊤ : β) ≤ InternalUltrafilter.value U) :
    (⊤ : β) ≤ injects_into (check (PSet.card_ex (Cardinal.aleph 1))) (quotientDomain U) := by
  classical
  let a : PSet := PSet.card_ex (Cardinal.aleph 1)
  have hcard : Cardinal.mk a.Type ≤ Cardinal.mk (ℕ → Bool) := by
    rw [show Cardinal.mk a.Type = Cardinal.aleph 1 from
      PSet.mk_type_mk_eq _ (Cardinal.aleph0_le_aleph 1)]
    simpa only [Cardinal.mk_arrow, Cardinal.mk_nat, Cardinal.mk_bool, Cardinal.lift_id',
      Cardinal.lift_aleph0, Cardinal.two_power_aleph0] using Cardinal.aleph_one_le_continuum
  obtain ⟨j⟩ := (Cardinal.le_def a.Type (ℕ → Bool)).mp hcard
  apply FamilyInjections.check_injects_of_distinct a
    (fun i k h => by
      by_contra hn
      exact PSet.ordinalMk_inj (Cardinal.aleph 1).ord i k hn h)
    (fun i => className U (groundSequence (prefixCode (j i)))) (quotientDomain U)
  · intro i; exact class_mem_quotient (groundSequence_function _)
  · intro i k hik
    exact groundSequence_classes_distinct hU (prefixCode_eventually_distinct (fun h => hik (j.injective h)))

end Scotts.Forcing.InternalUltrapowerCardinality
end Mod_Scotts_Forcing_InternalUltrapowerLowerBound

section Mod_Scotts_Cohen_HereditaryNativeModel
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! The genuine five-function set-theoretic expansion of the hereditary Boolean
model. Powerset means its internal powerset. In particular this is not the
restriction of the ambient five-function structure. -/

open Fol bSet Lattice
open scoped Flypitch

namespace Scotts.Cohen.HereditaryNativeModel

set_option backward.isDefEq.respectTransparency false

open Scotts.Forcing GroundRealHereditary HereditaryBooleanModel HereditaryZFBase
open PureBooleanSyntax PureFunctionGraphs HereditaryFunctionGraphs

variable {I : Type} {n : ℕ}

@[simp] theorem powersetF_truth (i j : Fin n) (v : Fin n → Carrier (Algebra I)) :
    truth (powersetF i j) v = (v j).val =ᴮ (powerset (v i)).val := by
  simp only [powersetF, truth, truth_iff, subsetF_truth, Fin.cons_zero, Fin.cons_succ]
  have h := equality_by_membership (v j) (powerset (v i))
  simpa only [mem_powerset] using h

@[simp] theorem unionF_truth (i j : Fin n) (v : Fin n → Carrier (Algebra I)) :
    truth (unionF i j) v = (v j).val =ᴮ (union (v i)).val := by
  simp only [unionF, truth, truth_iff, truth_ex, truth_conj,
    Fin.cons_zero, Fin.cons_one, Fin.cons_succ]
  have h := equality_by_membership (v j) (union (v i))
  simpa only [mem_union] using h

noncomputable def functionMap : ∀ {n}, L_ZFC.functions n → DVec (Carrier (Algebra I)) n →
    Carrier (Algebra I)
  | _, .emptyset, .nil => HereditaryBooleanModel.empty
  | _, .ω, .nil => HereditaryZF.omega
  | _, .pr, .cons x (.cons y .nil) => orderedPair x y
  | _, .P, .cons x .nil => powerset x
  | _, .Union, .cons x .nil => union x

noncomputable def model (I : Type) : bStructure L_ZFC (Algebra I) where
  carrier := Carrier (Algebra I)
  fun_map := functionMap
  rel_map := HereditaryBooleanModel.relationMap
  eq := fun x y => x.val =ᴮ y.val
  eq_refl := fun x => bv_eq_refl x.val
  eq_symm := fun _ _ => bv_eq_symm
  eq_trans := (HereditaryBooleanModel.model (Algebra I)).eq_trans
  fun_congr := by
    intro n f xs ys
    cases f <;> cases xs <;> cases ys
    case pr.cons.cons x xs y ys =>
      cases xs with | cons x' xs => cases ys with | cons y' ys =>
        cases xs; cases ys
        simp only [DVec.map2, DVec.fInf_cons, DVec.fInf_nil, inf_top_eq, functionMap]
        exact pair_congr inf_le_left inf_le_right
    case P.cons.cons x xs y ys =>
      cases xs; cases ys
      simp only [DVec.map2, DVec.fInf_cons, DVec.fInf_nil, inf_top_eq, functionMap]
      exact HereditaryAxioms.operation_congr HereditaryAxioms.internalPowersetFormula
        HereditaryAxioms.internalPowerset HereditaryAxioms.internalPowersetFormula_realize _ _
    case Union.cons.cons x xs y ys =>
      cases xs; cases ys
      simp only [DVec.map2, DVec.fInf_cons, DVec.fInf_nil, inf_top_eq, functionMap]
      exact HereditaryAxioms.operation_congr HereditaryAxioms.unionFormula
        bv_union HereditaryAxioms.unionFormula_realize _ _
    all_goals exact bv_refl
  rel_congr := (HereditaryBooleanModel.model (Algebra I)).rel_congr

instance : Nonempty (model I) := ⟨HereditaryBooleanModel.empty⟩

theorem functionGraph_truth {n l} (f : L_ZFC.functions l) (xs : DVec (Fin n) l)
    (y : Fin n) (v : Fin n → Carrier (Algebra I)) :
    truth (NativeFunctionElimination.functionGraph f xs y) v =
      (v y).val =ᴮ (functionMap f (xs.map v)).val := by
  cases f <;> cases xs
  case pr.cons x xs => cases xs with | cons z xs => cases xs; simp only [NativeFunctionElimination.functionGraph, pairF_truth]; rfl
  case P.cons x xs => cases xs; simp [NativeFunctionElimination.functionGraph, functionMap]
  case Union.cons x xs => cases xs; simp [NativeFunctionElimination.functionGraph, functionMap]
  all_goals (simp [NativeFunctionElimination.functionGraph, functionMap]; rfl)

/-- Finite checked sets have their full ambient powerset inside the hereditary
class. This restricted fact suffices for the closed syntax tags. -/
theorem internalPowerset_check (a : PSet) [Finite a.Type] :
    (⊤ : Algebra I) ≤ HereditaryAxioms.internalPowerset (check a) =ᴮ bv_powerset (check a) := by
  rw [← PureFunctionGraphs.equality_by_membership]
  apply le_iInf
  intro z
  rw [HereditaryAxioms.mem_internalPowerset]
  apply le_inf
  · rw [← _root_.deduction]
    exact bv_powerset_spec.mp (inf_le_right.trans inf_le_left)
  · rw [← _root_.deduction]
    apply le_inf (bv_powerset_spec.mpr inf_le_right)
    have hp : (⊤ : Algebra I) ≤ hereditary (bv_powerset (check a)) :=
      (le_inf (bv_symm (Forcing.FiniteCheck.powerset_check a))
        (le_of_eq (check_hereditary (PSet.powerset a)).symm)).trans
          (hereditary_ext (check (PSet.powerset a)) (bv_powerset (check a)))
    exact (le_inf (le_top.trans hp) inf_le_right).trans
      (hereditary_transitive (bv_powerset (check a)) z)

end Scotts.Cohen.HereditaryNativeModel
end Mod_Scotts_Cohen_HereditaryNativeModel

section Mod_Scotts_Cohen_BooleanCategoryLocality
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Localization and finite unions for the actual Boolean category ideal.
The coefficients are arbitrary Boolean conditions, not just top or bottom. -/

namespace Scotts.Cohen

open Set bSet Lattice Scotts.Forcing OpenReading
open scoped Flypitch

variable {I : Type}

theorem categoryNullValue_sup (E F : bSet (Algebra I) → Algebra I) :
    categoryNullValue (fun r => E r ⊔ F r) = categoryNullValue E ⊓ categoryNullValue F := by
  simpa only [iSup_bool_eq, iInf_bool_eq, Bool.false_eq_true, ite_false, ite_true] using
    (categoryNullValue_iSup (fun b : Bool => if b then E else F))

theorem categoryNullValue_const_inf (Γ : Algebra I) (E : bSet (Algebra I) → Algebra I) :
    categoryNullValue (fun r => Γ ⊓ E r) = imp Γ (categoryNullValue E) := by
  apply le_antisymm
  · rw [← _root_.deduction]
    rw [inf_comm]
    exact categoryNullValue_mono_below (fun r => Γ ⊓ E r) E Γ (fun _ => le_rfl)
  · have h₁ : categoryNullValue E ≤ categoryNullValue (fun r => Γ ⊓ E r) :=
      categoryNullValue_antitone (fun _ => inf_le_right)
    have h₂ : Γᶜ ≤ categoryNullValue (fun r => Γ ⊓ E r) := by
      have h := categoryNullValue_mono_below (fun _ => ⊥) (fun r => Γ ⊓ E r) Γᶜ
        (fun r => by simp only [← inf_assoc, compl_inf_eq_bot, bot_inf_eq, le_refl])
      simpa only [categoryNullValue_bot, inf_top_eq] using h
    exact sup_le h₂ h₁

theorem categoryNullValue_congr_below (Γ : Algebra I)
    (E F : bSet (Algebra I) → Algebra I) (h : ∀ r, Γ ⊓ E r = Γ ⊓ F r) :
    Γ ⊓ categoryNullValue E = Γ ⊓ categoryNullValue F := by
  apply le_antisymm
  · exact le_inf inf_le_left (categoryNullValue_mono_below E F Γ
      (fun r => (h r).symm.le.trans inf_le_right))
  · exact le_inf inf_le_left (categoryNullValue_mono_below F E Γ
      (fun r => (h r).le.trans inf_le_right))

theorem categoryNullValue_of_cover (Γ : Algebra I)
    (B E F : bSet (Algebra I) → Algebra I) (h : ∀ r, Γ ⊓ B r ≤ E r ⊔ F r) :
    Γ ⊓ (categoryNullValue E ⊓ categoryNullValue F) ≤ categoryNullValue B := by
  rw [← categoryNullValue_sup]
  exact categoryNullValue_mono_below _ _ Γ h

/-- A property conull on a positive subdomain is positive on every containing
domain. The containment and all nullity assertions may be conditional. -/
theorem positive_of_local_conull_value (Γ : Algebra I)
    (U W P : bSet (Algebra I) → Algebra I)
    (hWU : ∀ r, Γ ⊓ W r ≤ U r) :
    Γ ⊓ (categoryNullValue W)ᶜ ⊓
      categoryNullValue (fun r => W r ⊓ (P r)ᶜ) ≤
      (categoryNullValue (fun r => U r ⊓ P r))ᶜ := by
  apply le_compl_iff_disjoint_right.mpr
  apply disjoint_iff_inf_le.mpr
  have hcover : ∀ r, Γ ⊓ W r ≤ (U r ⊓ P r) ⊔ (W r ⊓ (P r)ᶜ) := by
    intro r
    calc
      Γ ⊓ W r = (Γ ⊓ W r) ⊓ (P r ⊔ (P r)ᶜ) := by
        rw [sup_compl_eq_top, inf_top_eq]
      _ = ((Γ ⊓ W r) ⊓ P r) ⊔ ((Γ ⊓ W r) ⊓ (P r)ᶜ) := inf_sup_left _ _ _
      _ ≤ _ := sup_le_sup (inf_le_inf_right _ (hWU r)) (inf_le_inf_right _ inf_le_right)
  have hn : ((Γ ⊓ (categoryNullValue W)ᶜ) ⊓
      categoryNullValue (fun r => W r ⊓ (P r)ᶜ)) ⊓
      categoryNullValue (fun r => U r ⊓ P r) ≤ categoryNullValue W :=
    (le_inf (inf_le_left.trans (inf_le_left.trans inf_le_left))
      (le_inf inf_le_right (inf_le_left.trans inf_le_right))).trans
      (categoryNullValue_of_cover Γ _ _ _ hcover)
  exact (le_inf hn (inf_le_left.trans (inf_le_left.trans inf_le_right))).trans_eq inf_compl_eq_bot

end Scotts.Cohen
end Mod_Scotts_Cohen_BooleanCategoryLocality

section Mod_Scotts_Cohen_GenericRealTransform
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! Ground transformations of finite conditions preserve actual relative
genericity. The proof transports each actual base dense-family name through
its Boolean membership coefficients, including below a proper density value. -/

namespace Scotts.Cohen

open Set bSet Lattice Scotts.Forcing OpenReading
open scoped Flypitch

variable {α β : Type} [NontrivialCompleteBooleanAlgebra α]
  [NontrivialCompleteBooleanAlgebra β]

theorem MeetsBaseDenseNames.meets_coefficients_below (j : CompleteLatticeHom α β)
    {r : bSet β} (hr : MeetsBaseDenseNames j r) (d : Condition ℕ → α) (δ : α)
    (hd : ∀ p : Condition ℕ, δ ≤ ⨆ q : {q : Condition ℕ // q.value ≤ p.value}, d q.val) :
    j δ ≤ ⨆ q : Condition ℕ, j (d q) ⊓ bitPattern (nameBits r) q := by
  have hden : δ ≤ densityValue (check refinementTable) (conditionFamilyName d) := by
    rw [densityValue_check]
    apply le_iInf
    intro p
    exact (hd p).trans (iSup_mono fun q => coefficient_le_conditionFamilyName d q.val)
  have h := (OrderHomClass.monotone j hden).trans (hr (conditionFamilyName d))
  simpa only [homName_conditionFamilyName, openValue_conditionFamilyName,
    patternValue_eq_bitPattern] using h

theorem relative_generic_transform (j : CompleteLatticeHom α β)
    (C : Condition ℕ ≃ Condition ℕ)
    (hC : ∀ p q, (C p).value ≤ (C q).value ↔ p.value ≤ q.value)
    (r t : bSet β) (hr : MeetsBaseDenseNames j r)
    (hpattern : ∀ q, bitPattern (nameBits r) q = bitPattern (nameBits t) (C q)) :
    MeetsBaseDenseNames j t := by
  intro D
  let d := fun q => check (conditionCode (C q)) ∈ᴮ D
  let δ := densityValue (check refinementTable) D
  have hd : ∀ p : Condition ℕ, δ ≤ ⨆ q : {q : Condition ℕ // q.value ≤ p.value}, d q.val := by
    intro p
    have hden : δ ≤ ⨆ u : {u : Condition ℕ // u.value ≤ (C p).value},
        check (conditionCode u.val) ∈ᴮ D := by
      dsimp [δ]
      rw [densityValue_check]
      exact iInf_le _ (C p)
    apply hden.trans
    apply iSup_le
    intro u
    have hu : (C.symm u.val).value ≤ p.value :=
      (hC (C.symm u.val) p).mp (by simpa only [C.apply_symm_apply] using u.property)
    apply le_iSup_of_le ⟨C.symm u.val, hu⟩
    simp only [d, C.apply_symm_apply, le_refl]
  apply (hr.meets_coefficients_below j d δ hd).trans
  apply iSup_le
  intro q
  rw [hpattern q]
  have hmem : j (d q) = check (conditionCode (C q)) ∈ᴮ homName j D := by
    rw [← homName_check j (conditionCode (C q)), homName_mem]
  rw [hmem]
  apply le_iSup_of_le (check (finiteCode (C q).positive))
  apply le_iSup_of_le (check (finiteCode (C q).negative))
  rw [patternValue_eq_bitPattern]
  apply inf_le_inf_right
  exact mem_congr check_pset_pair bv_refl le_rfl

variable {I : Type} [Uncountable I]

/-- A transformation preserving the relative generic real names over every
countable coordinate base takes null predicates to null predicates. -/
theorem categoryNullValue_transform_le
    (T : bSet (Algebra I) → bSet (Algebra I))
    (hT : ∀ r t : bSet (Algebra I), r =ᴮ t ≤ T r =ᴮ T t)
    (hreal : ∀ r, (⊤ : Algebra I) ≤ T r ⊆ᴮ omega)
    (hgen : ∀ s : Set I, s.Countable → ∀ r : bSet (Algebra I),
      MeetsBaseDenseNames (coordinateHom s) r → MeetsBaseDenseNames (coordinateHom s) (T r))
    (E : bSet (Algebra I) → Algebra I) (hE : B_ext E) :
    categoryNullValue E ≤ categoryNullValue (fun r => E (T r)) := by
  have hTE : B_ext (fun r => E (T r)) := fun r t =>
    (inf_le_inf_right _ (hT r t)).trans (hE (T r) (T t))
  apply iSup_le
  intro s
  obtain ⟨e, he, hcr, _⟩ := exists_fresh_coordinateReal s.val s.property
  apply le_trans _ (nullOverValue_le_categoryNullValue s.val s.property _)
  apply le_nullOverValue_of_top_tests (coordinateHom s.val) _ hTE (coordinateReal e) hcr
    (relativeGenericOver_coordinateReal s.val e he)
  intro r _ hr
  have htg : (⊤ : Algebra I) ≤ baseGenericValue (coordinateHom s.val) (T r) :=
    (baseGenericValue_top_iff _ _).mpr (hgen s.val s.property r hr)
  exact (le_inf le_rfl (le_top.trans (le_inf (hreal r) htg))).trans
    ((le_nullOverValue_iff (coordinateHom s.val) E _).mp le_rfl (T r))

end Scotts.Cohen
end Mod_Scotts_Cohen_GenericRealTransform

section Mod_Scotts_Cohen_ProductUniformizationReading
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Frozen open-table readings over a full product base

Each output bit is described by an actual open-code name over the entire
left factor and the retained right coordinates. Evaluating these fixed
tables gives a real at every input. At genuinely base-generic inputs the
result is exactly the real-name image under the actual joint homomorphism.
At the original reference generic it recovers the original source real.
Only explicit bit and open-table computations are used; no transfer of
unrestricted truth through complete homomorphisms is asserted.
-/

namespace Scotts.Cohen.ProductUniformizationReading

open bSet Lattice Scotts.Forcing OpenReading ProductAlgebra
open ProductCoordinateFactors ProductAllGenericTruth
open scoped Flypitch

variable {J X γ : Type} [TopologicalSpace X] [Nonempty X]
  [NontrivialCompleteBooleanAlgebra γ]

private theorem bits_realName (b : ℕ → γ) : nameBits (realName b) = b :=
  funext (nameBits_realName b)

noncomputable def referenceHom (s : Set J)
    (ρ : Scotts.Cohen.Algebra ℕ ≃o Scotts.Cohen.Algebra {i : J // i ∉ s}) :
    CompleteLatticeHom (Scotts.Cohen.Algebra ℕ) (ProductAlgebra.Algebra X (Set J)) :=
  rightHom.comp (complementCohenHom s ρ)

/-- The left factor remains part of the source of every frozen table. -/
noncomputable def tables (s : Set J)
    (ρ : Scotts.Cohen.Algebra ℕ ≃o Scotts.Cohen.Algebra {i : J // i ∉ s})
    (b : ℕ → ProductAlgebra.Algebra X (Set J)) (n : ℕ) :
    bSet (ProductAlgebra.Algebra X (Set s)) :=
  productOpenName (embedding s) (referenceHom s ρ) (b n)

noncomputable def read (s : Set J)
    (ρ : Scotts.Cohen.Algebra ℕ ≃o Scotts.Cohen.Algebra {i : J // i ∉ s})
    (j : CompleteLatticeHom (ProductAlgebra.Algebra X (Set s)) γ)
    (b : ℕ → ProductAlgebra.Algebra X (Set J)) (r : bSet γ) : bSet γ :=
  realName (fun n => openValue (homName j (tables s ρ b n)) r)

theorem read_real (s : Set J)
    (ρ : Scotts.Cohen.Algebra ℕ ≃o Scotts.Cohen.Algebra {i : J // i ∉ s})
    (j : CompleteLatticeHom (ProductAlgebra.Algebra X (Set s)) γ)
    (b : ℕ → ProductAlgebra.Algebra X (Set J)) (r : bSet γ) :
    (⊤ : γ) ≤ read s ρ j b r ⊆ᴮ omega := realName_subset_omega _

theorem read_bit (s : Set J)
    (ρ : Scotts.Cohen.Algebra ℕ ≃o Scotts.Cohen.Algebra {i : J // i ∉ s})
    (j : CompleteLatticeHom (ProductAlgebra.Algebra X (Set s)) γ)
    (b : ℕ → ProductAlgebra.Algebra X (Set J)) (r : bSet γ) (n : ℕ) :
    nameBits (read s ρ j b r) n = openValue (homName j (tables s ρ b n)) r :=
  nameBits_realName _ n

/-- Equality of inputs on a condition gives equality of the output real on
the same condition, without a genericity assumption. -/
theorem read_congr (s : Set J)
    (ρ : Scotts.Cohen.Algebra ℕ ≃o Scotts.Cohen.Algebra {i : J // i ∉ s})
    (j : CompleteLatticeHom (ProductAlgebra.Algebra X (Set s)) γ)
    (b : ℕ → ProductAlgebra.Algebra X (Set J)) {r t : bSet γ} {Γ : γ}
    (h : Γ ≤ r =ᴮ t) : Γ ≤ read s ρ j b r =ᴮ read s ρ j b t := by
  apply realName_eq_below
  intro n
  exact ext_inf_eq_of_eq (openValue_ext_real _) r t Γ h

theorem read_tables_congr (s : Set J)
    (ρ : Scotts.Cohen.Algebra ℕ ≃o Scotts.Cohen.Algebra {i : J // i ∉ s})
    (j k : CompleteLatticeHom (ProductAlgebra.Algebra X (Set s)) γ)
    (b c : ℕ → ProductAlgebra.Algebra X (Set J)) (r : bSet γ) {Γ : γ}
    (h : ∀ n, Γ ≤ homName j (tables s ρ b n) =ᴮ homName k (tables s ρ c n)) :
    Γ ≤ read s ρ j b r =ᴮ read s ρ k c r := by
  apply realName_eq_below
  intro n
  exact ext_inf_eq_of_eq (openValue_ext_code r) _ _ Γ (h n)

/-- Changing the target by a genuine automorphism commutes with evaluating
the fixed source tables. -/
theorem read_covariance (s : Set J)
    (ρ : Scotts.Cohen.Algebra ℕ ≃o Scotts.Cohen.Algebra {i : J // i ∉ s})
    (j : CompleteLatticeHom (ProductAlgebra.Algebra X (Set s)) γ)
    (b : ℕ → ProductAlgebra.Algebra X (Set J)) (r : bSet γ) (σ : γ ≃o γ) :
    read s ρ ((CompleteLatticeHom.OrderIso.toCompleteLatticeHom σ).comp j) b (mapName σ r) =
      mapName σ (read s ρ j b r) := by
  simp only [read, mapName_realName, ← homName_comp, homName_orderIso, openValue_mapName]

/-- The existing product joint homomorphism gives exactly these readings
for each real generic over the retained enlarged base. -/
theorem read_eq_joint {I : Type} (S : Set I) (t : Set S)
    (ρ : Scotts.Cohen.Algebra ℕ ≃o Scotts.Cohen.Algebra {i : S // i ∉ t})
    (b : ℕ → ProductAlgebra.Algebra X (Set S))
    (r : bSet (ProductAlgebra.Algebra X (Set I)))
    (hr : MeetsBaseDenseNames (baseHom S t) r) :
    read t ρ (baseHom S t) b r = homName (jointHom S t ρ r hr) (realName b) := by
  rw [homName_realName]
  unfold read tables
  congr 1
  funext n
  simpa only [referenceHom, ProductAllGenericTruth.realHom] using
    (jointHom_open_reading (X := X) S t ρ r hr (b n)).symm

/-- Reference correctness holds for every complete map out of the source
product, without genericity or any chain-condition hypothesis. -/
theorem read_reference (s : Set J)
    (ρ : Scotts.Cohen.Algebra ℕ ≃o Scotts.Cohen.Algebra {i : J // i ∉ s})
    (k : CompleteLatticeHom (ProductAlgebra.Algebra X (Set J)) γ)
    (b : ℕ → ProductAlgebra.Algebra X (Set J)) :
    read s ρ (k.comp (embedding s)) b
      (realName (fun n => k (referenceHom s ρ (coordinateBit n)))) = homName k (realName b) := by
  rw [homName_realName]
  unfold read tables
  congr 1
  funext n
  rw [productOpenName_reading, bits_realName]
  exact UniformizationReading.productReading_reference (embedding (X := X) s)
    (referenceHom (X := X) s ρ)
    (ProductFreshGenerics.rectanglePresentation (X := X) s ρ) k (b n)

end Scotts.Cohen.ProductUniformizationReading
end Mod_Scotts_Cohen_ProductUniformizationReading

section Mod_Scotts_Cohen_RealPairPatterns
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! Finite rectangles and fresh joint generic reals for actual pair coding. -/

namespace Scotts.Cohen

open Set bSet Scotts.Forcing OpenReading
open scoped Flypitch

noncomputable def realPairCoordinate (b : Bool) : ℕ ↪ ℕ :=
  ⟨fun n => realPairIndex (b, n), fun _ _ h => (Prod.mk.inj (realPairIndex.injective h)).2⟩

noncomputable def realPairCondition (q : Condition ℕ) (b : Bool) : Condition ℕ where
  positive := q.positive.preimage (realPairCoordinate b) (realPairCoordinate b).injective.injOn
  negative := q.negative.preimage (realPairCoordinate b) (realPairCoordinate b).injective.injOn
  disjoint := by
    apply Finset.disjoint_left.mpr
    intro n hn hm
    have hp := (Finset.mem_preimage (f := realPairCoordinate b)
      (hf := (realPairCoordinate b).injective.injOn)).mp hn
    have hn' := (Finset.mem_preimage (f := realPairCoordinate b)
      (hf := (realPairCoordinate b).injective.injOn)).mp hm
    exact Finset.disjoint_left.mp q.disjoint hp hn'

@[simp] theorem mem_realPairCondition_positive (q : Condition ℕ) (b : Bool) (n : ℕ) :
    n ∈ (realPairCondition q b).positive ↔ realPairIndex (b, n) ∈ q.positive := by
  exact Finset.mem_preimage (f := realPairCoordinate b) (hf := (realPairCoordinate b).injective.injOn)

@[simp] theorem mem_realPairCondition_negative (q : Condition ℕ) (b : Bool) (n : ℕ) :
    n ∈ (realPairCondition q b).negative ↔ realPairIndex (b, n) ∈ q.negative := by
  exact Finset.mem_preimage (f := realPairCoordinate b) (hf := (realPairCoordinate b).injective.injOn)

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

theorem bitPattern_pair_rows_le (r : Bool → bSet β) (q : Condition ℕ) :
    bitPattern (nameBits (r false)) (realPairCondition q false) ⊓
      bitPattern (nameBits (r true)) (realPairCondition q true) ≤
        bitPattern (nameBits (realPairCode r)) q := by
  apply le_inf
  · apply Finset.le_inf
    intro k hk
    obtain ⟨⟨b, n⟩, rfl⟩ := realPairIndex.surjective k
    rw [realPairCode_bits]
    cases b with
    | false => exact inf_le_left.trans (bitPattern_le_pos _ _ ((mem_realPairCondition_positive _ _ _).mpr hk))
    | true => exact inf_le_right.trans (bitPattern_le_pos _ _ ((mem_realPairCondition_positive _ _ _).mpr hk))
  · apply Finset.le_inf
    intro k hk
    obtain ⟨⟨b, n⟩, rfl⟩ := realPairIndex.surjective k
    rw [realPairCode_bits]
    cases b with
    | false => exact inf_le_left.trans (bitPattern_le_neg _ _ ((mem_realPairCondition_negative _ _ _).mpr hk))
    | true => exact inf_le_right.trans (bitPattern_le_neg _ _ ((mem_realPairCondition_negative _ _ _).mpr hk))

variable {I : Type}

noncomputable def pairCoordinateEmbedding (e f : ℕ ↪ I) (h : Disjoint (Set.range e) (Set.range f)) : ℕ ↪ I where
  toFun k := if (realPairIndex.symm k).1 then f (realPairIndex.symm k).2 else e (realPairIndex.symm k).2
  inj' := by
    intro k l hkl
    obtain ⟨⟨b, n⟩, rfl⟩ := realPairIndex.surjective k
    obtain ⟨⟨c, m⟩, rfl⟩ := realPairIndex.surjective l
    simp only [Equiv.symm_apply_apply] at hkl
    cases b <;> cases c
    · simp only [Bool.false_eq_true, ↓reduceIte] at hkl
      exact congrArg (fun n => realPairIndex (false, n)) (e.injective hkl)
    · simp only [Bool.false_eq_true, ↓reduceIte] at hkl
      exact False.elim (Set.disjoint_left.mp h ⟨n, hkl⟩ ⟨m, rfl⟩)
    · simp only [Bool.false_eq_true, ↓reduceIte] at hkl
      exact False.elim (Set.disjoint_left.mp h ⟨m, rfl⟩ ⟨n, hkl⟩)
    · simp only [↓reduceIte] at hkl
      exact congrArg (fun n => realPairIndex (true, n)) (f.injective hkl)

theorem realPairCode_coordinateReals (e f : ℕ ↪ I) (h : Disjoint (Set.range e) (Set.range f)) :
    realPairCode (fun b => if b then coordinateReal f else coordinateReal e) =
      coordinateReal (pairCoordinateEmbedding e f h) := by
  unfold realPairCode coordinateReal
  congr 1
  funext k
  change nameBits (if (realPairIndex.symm k).1 then realName (fun n => coordinateBit (f n))
    else realName (fun n => coordinateBit (e n))) (realPairIndex.symm k).2 =
      coordinateBit (if (realPairIndex.symm k).1 then f (realPairIndex.symm k).2 else e (realPairIndex.symm k).2)
  cases hc : (realPairIndex.symm k).1 <;>
    simp only [Bool.false_eq_true, ↓reduceIte, nameBits_realName]

theorem pairCoordinateEmbedding_fresh (s : Set I) (e f : ℕ ↪ I)
    (h : Disjoint (Set.range e) (Set.range f))
    (he : ∀ n, e n ∉ s) (hf : ∀ n, f n ∉ s) :
    ∀ n, pairCoordinateEmbedding e f h n ∉ s := by
  intro k
  change (if (realPairIndex.symm k).1 then f (realPairIndex.symm k).2 else e (realPairIndex.symm k).2) ∉ s
  split <;> simp only [he, hf, not_false_eq_true]

theorem realPairCode_coordinate_generic (s : Set I) (e f : ℕ ↪ I)
    (h : Disjoint (Set.range e) (Set.range f))
    (he : ∀ n, e n ∉ s) (hf : ∀ n, f n ∉ s) :
    MeetsBaseDenseNames (coordinateHom s)
      (realPairCode (fun b => if b then coordinateReal f else coordinateReal e)) := by
  rw [realPairCode_coordinateReals e f h]
  exact relativeGenericOver_coordinateReal s _ (pairCoordinateEmbedding_fresh s e f h he hf)

end Scotts.Cohen
end Mod_Scotts_Cohen_RealPairPatterns

section Mod_Scotts_Cohen_ProductFactorCategoryReading
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Readings over any complete base map factoring through an enlarged
countable product factor compute category nullity. In particular this handles
nested coordinate bases directly, without identifying their source types. -/

namespace Scotts.Cohen.ProductCategoryIdeal

set_option backward.isDefEq.respectTransparency false

open Set bSet Flypitch Flypitch.RegularOpens Scotts.Forcing
open ProductAlgebra ProductCoordinateFactors OpenReading
open scoped Flypitch

variable {I X α : Type} [TopologicalSpace X] [Nonempty X] [Uncountable I]
  [NontrivialCompleteBooleanAlgebra α]

theorem nullValue_eq_compl_of_factor_reading_below
    (S : Set I) (hS : S.Countable)
    (k : CompleteLatticeHom α (ProductAlgebra.Algebra X (Set S)))
    (E : bSet (ProductAlgebra.Algebra X (Set I)) → ProductAlgebra.Algebra X (Set I))
    (hE : B_ext E) (d : Condition ℕ → α) (Δ : ProductAlgebra.Algebra X (Set I))
    (hread : ∀ r : bSet (ProductAlgebra.Algebra X (Set I)),
      (⊤ : ProductAlgebra.Algebra X (Set I)) ≤ r ⊆ᴮ omega →
      MeetsBaseDenseNames ((embedding S).comp k) r →
      Δ ⊓ E r = Δ ⊓ ⨆ q, embedding S (k (d q)) ⊓ bitPattern (nameBits r) q) :
    Δ ⊓ nullValue E = Δ ⊓ (⨆ q, embedding S (k (d q)))ᶜ := by
  apply nullValue_eq_compl_of_reading_below S hS E hE (fun q => k (d q)) Δ
  intro r hr hg
  apply hread r hr
  apply (baseGenericValue_top_iff _ _).mp
  exact ((baseGenericValue_top_iff _ _).mpr hg).trans
    (baseGenericValue_comp_le k (embedding (X := X) S) r)

theorem local_decision_of_factor_reading_below
    (S : Set I) (hS : S.Countable)
    (k : CompleteLatticeHom α (ProductAlgebra.Algebra X (Set S)))
    (E : bSet (ProductAlgebra.Algebra X (Set I)) → ProductAlgebra.Algebra X (Set I))
    (hE : B_ext E) (d : Condition ℕ → α) (Δ : ProductAlgebra.Algebra X (Set I))
    (hread : ∀ r : bSet (ProductAlgebra.Algebra X (Set I)),
      (⊤ : ProductAlgebra.Algebra X (Set I)) ≤ r ⊆ᴮ omega →
      MeetsBaseDenseNames ((embedding S).comp k) r →
      Δ ⊓ E r = Δ ⊓ ⨆ q, embedding S (k (d q)) ⊓ bitPattern (nameBits r) q) :
    Δ ⊓ (nullValue E)ᶜ ≤ ⨆ q : Condition ℕ,
      nullValue (fun r => bitPattern (nameBits r) q ⊓ (E r)ᶜ) := by
  apply local_decision_of_reading_below S hS E hE (fun q => k (d q)) Δ
  intro r hr hg
  apply hread r hr
  apply (baseGenericValue_top_iff _ _).mp
  exact ((baseGenericValue_top_iff _ _).mpr hg).trans
    (baseGenericValue_comp_le k (embedding (X := X) S) r)

end Scotts.Cohen.ProductCategoryIdeal
end Mod_Scotts_Cohen_ProductFactorCategoryReading

section Mod_Scotts_Cohen_RelativeCosetTreeMixedStep
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# A shared coset-tree step on actual collapse names

The task and every predecessor are retagged into one checked catalogue.
One countable-name kernel produces the output, retaining the possibly mixed
native-step value on each simultaneous grounding of the inputs. No coherent
history or semantic certificate is needed for this computation rule.
-/

open bSet collapse_algebra
open scoped Flypitch

namespace Scotts.Cohen.RelativeCosetTreeMixedStep

open Scotts.Forcing RelativeCosetTree ProductRelativeOrbit RelativeConjugacyKernels
open CollapsedRequirementSchedule CollapseCountableRecursion

variable {I T : Type} {K : Type*}

abbrev Alphabet (I T : Type) := I ⊕ NodeData I T

theorem alphabetBound [Uncountable I]
    (hI : Cardinal.mk I ≤ Cardinal.continuum) (hT : Cardinal.mk T ≤ Cardinal.continuum) :
    Cardinal.mk (Alphabet I T) ≤ Cardinal.continuum := by
  rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
  exact (add_le_add hI (nodeBound hI hT)).trans_eq Cardinal.continuum_add_self

def taskOf (x₀ : I) : Alphabet I T → I := Sum.elim id (fun _ => x₀)

def nodeOf (x₀ : I) (t₀ : T) : Alphabet I T → NodeData I T :=
  Sum.elim (fun _ => defaultNode t₀ x₀) id

variable [Uncountable I]
  (hI : Cardinal.mk I ≤ Cardinal.continuum) (hT : Cardinal.mk T ≤ Cardinal.continuum)

section Inputs

variable
  (u : bSet 𝔹_collapse.{0}) (hu : (⊤ : 𝔹_collapse.{0}) ≤ u ∈ᴮ check (catalogue hI))
  (prev : K → bSet 𝔹_collapse.{0})
  (hprev : ∀ k, (⊤ : 𝔹_collapse.{0}) ≤ prev k ∈ᴮ check (catalogue (nodeBound hI hT)))

noncomputable def taggedInputs : Option K → bSet 𝔹_collapse.{0}
  | none => CollapseCatalogueMaps.map hI (alphabetBound hI hT) Sum.inl u hu
  | some k => CollapseCatalogueMaps.map (nodeBound hI hT) (alphabetBound hI hT)
      Sum.inr (prev k) (hprev k)

theorem taggedInputs_mem (j : Option K) :
    (⊤ : 𝔹_collapse.{0}) ≤ taggedInputs hI hT u hu prev hprev j ∈ᴮ
      check (catalogue (alphabetBound hI hT)) := by
  cases j with
  | none => exact CollapseCatalogueMaps.map_mem _ _ _ _ _
  | some k => exact CollapseCatalogueMaps.map_mem _ _ _ _ _

theorem taggedInputs_computes (x : I) (n : K → NodeData I T)
    {Γ : 𝔹_collapse.{0}} (hx : Γ ≤ u =ᴮ check (code hI x))
    (hn : ∀ k, Γ ≤ prev k =ᴮ check (code (nodeBound hI hT) (n k))) (j : Option K) :
    Γ ≤ taggedInputs hI hT u hu prev hprev j =ᴮ
      check (code (alphabetBound hI hT) (j.elim (Sum.inl x) (fun k => Sum.inr (n k)))) := by
  cases j with
  | none => exact CollapseCatalogueMaps.map_computes _ _ _ _ _ x hx
  | some k => exact CollapseCatalogueMaps.map_computes _ _ _ _ _ (n k) (hn k)

end Inputs

local instance cosetTreeMixedStepTopology :
    TopologicalSpace (CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals) :=
  Flypitch.collapseSpace CollapseCohen.GroundOmegaOne CollapseCohen.GroundReals

variable [LinearOrder K] [Countable K]
  (x₀ : I) (t₀ : T) (F : T → RelativeGroup I) (hF : IsLocallyGenericFamily F)
  (name : bSet (CollapseCohen.Algebra I)) (a : 𝔹_collapse.{0})
  (hinside : ∀ s : Set T, s.Countable → ∃ i, i ∉ s ∧
    a ≤ orbitEq (CollapseCohen.collapseEmbedding I) name (F i) 1)
  (houtside : ∀ C : SmallFactor I, ∀ r : C.val ≃o C.val,
    ∀ s : Set T, s.Countable → ∃ i, i ∉ s ∧
      a ⊓ orbitEq (CollapseCohen.collapseEmbedding I) name (F i) 1 = ⊥ ∧
      ∀ b : C.val, (F i).val (CollapseCohen.cohenEmbedding I b.val) =
        CollapseCohen.cohenEmbedding I (r b).val)
  (bits : K → Bool)

/-- Explicit defaults make the kernel total on off-tag inputs as well. -/
noncomputable def decodedKernel (b : Option K → Alphabet I T) :
    TotalName (nodeBound hI hT) :=
  nativeStep hI hT t₀ F hF name a hinside houtside bits
    (fun k => nodeOf x₀ t₀ (b (some k))) (taskOf x₀ (b none))

variable (u : bSet 𝔹_collapse.{0})
  (hu : (⊤ : 𝔹_collapse.{0}) ≤ u ∈ᴮ check (catalogue hI))
  (prev : K → bSet 𝔹_collapse.{0})
  (hprev : ∀ k, (⊤ : 𝔹_collapse.{0}) ≤ prev k ∈ᴮ check (catalogue (nodeBound hI hT)))

/-- One actual output name, with totality in the native node catalogue. -/
noncomputable def mixedStep : TotalName (nodeBound hI hT) :=
  ⟨CollapseCountableKernels.resultName (alphabetBound hI hT)
      (fun b => (decodedKernel hI hT x₀ t₀ F hF name a hinside houtside bits b).val)
      (taggedInputs hI hT u hu prev hprev) (taggedInputs_mem hI hT u hu prev hprev),
    CollapseCountableKernels.resultName_mem (alphabetBound hI hT) (nodeBound hI hT)
      (fun b => (decodedKernel hI hT x₀ t₀ F hF name a hinside houtside bits b).val)
      (fun b => (decodedKernel hI hT x₀ t₀ F hF name a hinside houtside bits b).property)
      (taggedInputs hI hT u hu prev hprev) (taggedInputs_mem hI hT u hu prev hprev)⟩

theorem mixedStep_mem :
    (⊤ : 𝔹_collapse.{0}) ≤
      (mixedStep hI hT x₀ t₀ F hF name a hinside houtside bits u hu prev hprev).val ∈ᴮ
        check (catalogue (nodeBound hI hT)) :=
  (mixedStep hI hT x₀ t₀ F hF name a hinside houtside bits u hu prev hprev).property

/-- Exact computation holds even for histories failing `GoodHistory`. -/
theorem mixedStep_computes (x : I) (n : K → NodeData I T)
    {Γ : 𝔹_collapse.{0}} (hx : Γ ≤ u =ᴮ check (code hI x))
    (hn : ∀ k, Γ ≤ prev k =ᴮ check (code (nodeBound hI hT) (n k))) :
    Γ ≤ (mixedStep hI hT x₀ t₀ F hF name a hinside houtside bits u hu prev hprev).val =ᴮ
      (nativeStep hI hT t₀ F hF name a hinside houtside bits n x).val := by
  exact CollapseCountableKernels.resultName_computes (alphabetBound hI hT)
    (fun b => (decodedKernel hI hT x₀ t₀ F hF name a hinside houtside bits b).val)
    (taggedInputs hI hT u hu prev hprev) (taggedInputs_mem hI hT u hu prev hprev)
    (fun j => j.elim (Sum.inl x) (fun k => Sum.inr (n k)))
    (taggedInputs_computes hI hT u hu prev hprev x n hx hn)

/-- A labelled mixed output inherits extension, capture, and freshness
from any coherent grounded history. -/
theorem mixedStep_extends (x : I) (n : K → NodeData I T)
    {Γ : 𝔹_collapse.{0}} (hx : Γ ≤ u =ᴮ check (code hI x))
    (hn : ∀ k, Γ ≤ prev k =ᴮ check (code (nodeBound hI hT) (n k)))
    (hg : GoodHistory n bits) (z : NodeData I T) (hΓ : ⊥ < Γ)
    (hz : Γ ≤
      (mixedStep hI hT x₀ t₀ F hF name a hinside houtside bits u hu prev hprev).val =ᴮ
        check (code (nodeBound hI hT) z)) :
    (∀ k, z.map.Extends (n k).map) ∧ x ∈ z.map.coordinates ∧
      (∀ ε, z.edge ε ∉ Set.range (historySource n bits)) ∧
      z.target ∉ Set.range (historyTarget n) := by
  exact nativeStep_extends hI hT t₀ F hF name a hinside houtside bits n x hg z hΓ
    (bv_trans (bv_symm (mixedStep_computes hI hT x₀ t₀ F hF name a hinside houtside
      bits u hu prev hprev x n hx hn)) hz)

/-- Semantic validity is inherited on the retained region, with the
eventual singleton validity assumptions stated for the grounded history. -/
theorem mixedStep_label_validity (x : I) (n : K → NodeData I T)
    {Γ : 𝔹_collapse.{0}} (hx : Γ ≤ u =ᴮ check (code hI x))
    (hn : ∀ k, Γ ≤ prev k =ᴮ check (code (nodeBound hI hT) (n k)))
    (hg : GoodHistory n bits) (z : NodeData I T) (hΓa : Γ ≤ a)
    (hpair : ∀ β γ : K, β ≤ γ → Γ ≤
      validityValue (fun _ : Unit => F (historySource n bits β))
        (fun _ : Unit => F (historyTarget n β)) (n γ).map)
    (hz : Γ ≤
      (mixedStep hI hT x₀ t₀ F hF name a hinside houtside bits u hu prev hprev).val =ᴮ
        check (code (nodeBound hI hT) z)) :
    Γ ≤ validityValue (fun k => F (historySource n bits k))
      (fun k => F (historyTarget n k)) z.map ⊓ nodeValidity F name z := by
  exact nativeStep_label_validity hI hT t₀ F hF name a hinside houtside bits n x hg z
    Γ hΓa hpair
    (bv_trans (bv_symm (mixedStep_computes hI hT x₀ t₀ F hF name a hinside houtside
      bits u hu prev hprev x n hx hn)) hz)

/-- Actual common positive certificates, rather than a certificate at a
join of conditions, are obtained by refinement. -/
theorem mixedStep_local_good (x : I) (n : K → NodeData I T)
    {Γ : 𝔹_collapse.{0}} (hx : Γ ≤ u =ᴮ check (code hI x))
    (hn : ∀ k, Γ ≤ prev k =ᴮ check (code (nodeBound hI hT) (n k)))
    (hg : GoodHistory n bits) (z : NodeData I T) (hΓ : ⊥ < Γ) (hΓa : Γ ≤ a)
    (hpair : ∀ β γ : K, β ≤ γ → Γ ≤
      validityValue (fun _ : Unit => F (historySource n bits β))
        (fun _ : Unit => F (historyTarget n β)) (n γ).map)
    (hz : Γ ≤
      (mixedStep hI hT x₀ t₀ F hF name a hinside houtside bits u hu prev hprev).val =ᴮ
        check (code (nodeBound hI hT) z)) :
    ∃ d : 𝔹_collapse.{0}, ⊥ < d ∧ d ≤ Γ ∧
      Good (fun k => F (historySource n bits k))
        (fun k => F (historyTarget n k)) z.map d ∧ Certified F name z d := by
  exact nativeStep_local_good hI hT t₀ F hF name a hinside houtside bits n x hg z
    hΓ hΓa hpair
    (bv_trans (bv_symm (mixedStep_computes hI hT x₀ t₀ F hF name a hinside houtside
      bits u hu prev hprev x n hx hn)) hz)

end Scotts.Cohen.RelativeCosetTreeMixedStep
end Mod_Scotts_Cohen_RelativeCosetTreeMixedStep

section Mod_Scotts_Forcing_GraphImageRelation
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! Transporting an actual Boolean relation through two values of a graph.
Extensionality, covariance and evaluation are proved at the level of names. -/

namespace Scotts.Forcing.GraphImageRelation

open bSet Lattice BooleanArithmeticGuardedCovariance
open scoped Flypitch

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

noncomputable def value (F : bSet β) (R : bSet β → bSet β → β) (r t : bSet β) : β :=
  ⨆ x : bSet β, (pair r x ∈ᴮ F) ⊓ ⨆ y : bSet β, (pair t y ∈ᴮ F) ⊓ R x y

theorem ext_left (F : bSet β) (R : bSet β → bSet β → β) (t : bSet β) :
    B_ext (fun r => value F R r t) :=
  B_ext_iSup (h := fun _ => B_ext_inf B_ext_pair_mem_left B_ext_const)

theorem ext_right (F : bSet β) (R : bSet β → bSet β → β) (r : bSet β) :
    B_ext (value F R r) :=
  B_ext_iSup (h := fun _ => B_ext_inf B_ext_const
    (B_ext_iSup (h := fun _ => B_ext_inf B_ext_pair_mem_left B_ext_const)))

theorem left_evaluation (F : bSet β) (R : bSet β → bSet β → β)
    (hl : ∀ y, B_ext (fun x => R x y)) (r t a : bSet β) {Γ : β}
    (hf : Γ ≤ is_func F) (ha : Γ ≤ pair r a ∈ᴮ F) :
    Γ ⊓ value F R r t = Γ ⊓ (⨆ y : bSet β, (pair t y ∈ᴮ F) ⊓ R a y) :=
  functional_graph_evaluation F r a _
    (B_ext_iSup (h := fun y => B_ext_inf B_ext_const (hl y))) hf ha

theorem evaluation (F : bSet β) (R : bSet β → bSet β → β)
    (hl : ∀ y, B_ext (fun x => R x y)) (hr : ∀ x, B_ext (R x))
    (r t a b : bSet β) {Γ : β}
    (hf : Γ ≤ is_func F) (ha : Γ ≤ pair r a ∈ᴮ F) (hb : Γ ≤ pair t b ∈ᴮ F) :
    Γ ⊓ value F R r t = Γ ⊓ R a b :=
  (left_evaluation F R hl r t a hf ha).trans
    (functional_graph_evaluation F t b (R a) (hr a) hf hb)

theorem mapName_covariance (σ : β ≃o β) (F : bSet β)
    (R T : bSet β → bSet β → β)
    (hR : ∀ x y, T (mapName σ x) (mapName σ y) = σ (R x y)) (r t : bSet β) :
    value (mapName σ F) T (mapName σ r) (mapName σ t) = σ (value F R r t) := by
  unfold value
  rw [map_iSup, ← (nameEquiv σ).iSup_comp]
  apply iSup_congr
  intro x
  rw [map_inf, map_iSup, ← (nameEquiv σ).iSup_comp]
  have hname (y : bSet β) : (nameEquiv σ) y = mapName σ y := rfl
  simp only [hname]
  rw [← Expanded.mapName_pair, mapName_mem]
  congr 1
  apply iSup_congr
  intro y
  rw [← Expanded.mapName_pair, mapName_mem, hR, map_inf]

theorem congr_graph (F G : bSet β) (R : bSet β → bSet β → β)
    (r t : bSet β) {Γ : β} (hF : Γ ≤ F =ᴮ G) :
    Γ ⊓ value F R r t = Γ ⊓ value G R r t := by
  unfold value
  rw [inf_iSup_eq, inf_iSup_eq]
  apply iSup_congr
  intro x
  apply ArithmeticTermSoundness.restricted_and
    (ArithmeticCheckSets.restricted_extensional B_ext_mem_right hF)
  rw [inf_iSup_eq, inf_iSup_eq]
  apply iSup_congr
  intro y
  exact ArithmeticTermSoundness.restricted_and
    (ArithmeticCheckSets.restricted_extensional B_ext_mem_right hF) rfl

theorem fixed_covariance (σ : β ≃o β) (F : bSet β)
    (R : bSet β → bSet β → β) (hF : (⊤ : β) ≤ mapName σ F =ᴮ F)
    (hR : ∀ x y, R (mapName σ x) (mapName σ y) = σ (R x y)) (r t : bSet β) :
    value F R (mapName σ r) (mapName σ t) = σ (value F R r t) := by
  have he := congr_graph (mapName σ F) F R (mapName σ r) (mapName σ t) hF
  simp only [top_inf_eq] at he
  exact he.symm.trans (mapName_covariance σ F R R hR r t)

end Scotts.Forcing.GraphImageRelation
end Mod_Scotts_Forcing_GraphImageRelation

section Mod_Scotts_Forcing_GraphTotalization
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! Completing an actual Boolean graph by a fixed default outside its
domain. The identities apply to all mixed input and output names. -/

namespace Scotts.Forcing.GraphTotalization

open bSet Lattice BooleanArithmeticGuardedCovariance
open scoped Flypitch

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

noncomputable def domainValue (F r : bSet β) : β := ⨆ y : bSet β, pair r y ∈ᴮ F

theorem domainValue_ext (F : bSet β) : B_ext (domainValue F) :=
  B_ext_iSup (h := fun _ => B_ext_pair_mem_left)

theorem domainValue_mapName (σ : β ≃o β) (F r : bSet β) :
    domainValue (mapName σ F) (mapName σ r) = σ (domainValue F r) := by
  unfold domainValue
  rw [map_iSup]
  calc
    _ = ⨆ y : bSet β, pair (mapName σ r) (mapName σ y) ∈ᴮ mapName σ F :=
      (nameEquiv σ).iSup_comp.symm
    _ = _ := by
      apply iSup_congr
      intro y
      rw [← Expanded.mapName_pair, mapName_mem]

theorem domainValue_fixed (σ : β ≃o β) (F r : bSet β)
    (hF : (⊤ : β) ≤ mapName σ F =ᴮ F) :
    domainValue F (mapName σ r) = σ (domainValue F r) := by
  have he : domainValue (mapName σ F) (mapName σ r) = domainValue F (mapName σ r) := by
    apply iSup_congr
    intro y
    exact ArithmeticCheckSets.extensional_top B_ext_mem_right hF
  exact he.symm.trans (domainValue_mapName σ F r)

noncomputable def missing (F : bSet β) : bSet β :=
  comprehend (fun r => (domainValue F r)ᶜ) (bv_powerset omega)

theorem mem_missing (F r : bSet β) :
    r ∈ᴮ missing F = (r ⊆ᴮ omega) ⊓ (domainValue F r)ᶜ := by
  rw [missing, BooleanRelations.mem_comprehend_eq _ (B_ext_neg (h := domainValue_ext F))]
  congr 1
  exact le_antisymm (bv_powerset_spec.mpr le_rfl) (bv_powerset_spec.mp le_rfl)

theorem mem_binary_union_value (A B z : bSet β) :
    z ∈ᴮ binary_union A B = (z ∈ᴮ A) ⊔ (z ∈ᴮ B) := by
  have he : z ∈ᴮ binary_union A B = ⨆ U : bSet β,
      (U ∈ᴮ ({A, B} : bSet β)) ⊓ (z ∈ᴮ U) :=
    le_antisymm ((bv_union_spec_split _ _).mp le_rfl) ((bv_union_spec_split _ _).mpr le_rfl)
  rw [he]
  have hmem (U : bSet β) : U ∈ᴮ ({A, B} : bSet β) = (U =ᴮ A) ⊔ (U =ᴮ B) := by
    have hempty : U ∈ᴮ (∅ : bSet β) = ⊥ := bot_unique (bot_of_mem_empty le_rfl)
    simp only [mem_insert1, mem_singleton_bSet, hempty, sup_bot_eq]
  apply le_antisymm
  · apply iSup_le
    intro U
    rw [hmem, inf_sup_right]
    exact sup_le (subst_congr_mem_right' inf_le_left inf_le_right |>.trans le_sup_left)
      (subst_congr_mem_right' inf_le_left inf_le_right |>.trans le_sup_right)
  · apply sup_le
    · apply le_iSup_of_le A
      exact le_inf ((le_top.trans bv_refl).trans (hmem A ▸ le_sup_left)) le_rfl
    · apply le_iSup_of_le B
      exact le_inf ((le_top.trans bv_refl).trans (hmem B ▸ le_sup_right)) le_rfl

noncomputable def graph (F a₀ : bSet β) : bSet β :=
  binary_union F (prod (missing F) (bSet.insert1 a₀ ∅))

theorem pair_mem_graph (F a₀ r y : bSet β) :
    pair r y ∈ᴮ graph F a₀ = (pair r y ∈ᴮ F) ⊔
      (((r ⊆ᴮ omega) ⊓ (domainValue F r)ᶜ) ⊓ (y =ᴮ a₀)) := by
  rw [graph, mem_binary_union_value]
  congr 1
  have hp : pair r y ∈ᴮ prod (missing F) (bSet.insert1 a₀ ∅) =
      (r ∈ᴮ missing F) ⊓ (y ∈ᴮ bSet.insert1 a₀ ∅) :=
    le_antisymm (le_inf (mem_prod_iff.mp le_rfl).1 (mem_prod_iff.mp le_rfl).2)
      (mem_prod_iff.mpr ⟨inf_le_left, inf_le_right⟩)
  have hempty : y ∈ᴮ (∅ : bSet β) = ⊥ := bot_unique (bot_of_mem_empty le_rfl)
  have hs : y ∈ᴮ bSet.insert1 a₀ ∅ = (y =ᴮ a₀) ⊔ (y ∈ᴮ (∅ : bSet β)) := mem_insert1
  rw [hp, mem_missing, hs, hempty, sup_bot_eq]

theorem original_pair (F a₀ r y : bSet β) :
    pair r y ∈ᴮ F ≤ pair r y ∈ᴮ graph F a₀ := by
  rw [pair_mem_graph]
  exact le_sup_left

theorem pair_mem_on_domain (F a₀ r y : bSet β) :
    domainValue F r ⊓ (pair r y ∈ᴮ graph F a₀) = pair r y ∈ᴮ F := by
  rw [pair_mem_graph, inf_sup_left]
  have he : domainValue F r ⊓ (((r ⊆ᴮ omega) ⊓ (domainValue F r)ᶜ) ⊓ (y =ᴮ a₀)) = ⊥ := by
    apply bot_unique
    exact (le_inf inf_le_left (inf_le_right.trans (inf_le_left.trans inf_le_right))).trans_eq
      inf_compl_eq_bot
  rw [he, sup_bot_eq]
  exact inf_eq_right.mpr (le_iSup (fun y : bSet β => pair r y ∈ᴮ F) y)

theorem query_on_domain (F a₀ r : bSet β) (P : bSet β → β) :
    domainValue F r ⊓ (⨆ y : bSet β, (pair r y ∈ᴮ graph F a₀) ⊓ P y) =
      ⨆ y : bSet β, (pair r y ∈ᴮ F) ⊓ P y := by
  rw [inf_iSup_eq]
  apply iSup_congr
  intro y
  rw [← inf_assoc, pair_mem_on_domain]

theorem query_agreement_on_domain (F a₀ r : bSet β) (P : bSet β → β) :
    domainValue F r ≤ _root_.biimp
      (⨆ y : bSet β, (pair r y ∈ᴮ graph F a₀) ⊓ P y)
      (⨆ y : bSet β, (pair r y ∈ᴮ F) ⊓ P y) := by
  apply ArithmeticCheckSets.biimp_of_restricted
  rw [query_on_domain]
  apply (inf_eq_right.mpr ?_).symm
  exact iSup_le (fun y => inf_le_left.trans (le_iSup (fun y : bSet β => pair r y ∈ᴮ F) y))

theorem total_on_reals (F a₀ r : bSet β) : r ⊆ᴮ omega ≤ domainValue (graph F a₀) r := by
  have hdom : domainValue F r ≤ domainValue (graph F a₀) r :=
    iSup_mono (fun y => original_pair F a₀ r y)
  have hdef : (r ⊆ᴮ omega) ⊓ (domainValue F r)ᶜ ≤ domainValue (graph F a₀) r := by
    apply le_iSup_of_le a₀
    rw [pair_mem_graph]
    exact (le_inf le_rfl bv_refl).trans le_sup_right
  calc
    r ⊆ᴮ omega = ((r ⊆ᴮ omega) ⊓ domainValue F r) ⊔
        ((r ⊆ᴮ omega) ⊓ (domainValue F r)ᶜ) := (sup_inf_inf_compl).symm
    _ ≤ _ := sup_le (inf_le_right.trans hdom) hdef

theorem same_input_unique (F a₀ r y z : bSet β) (hf : (⊤ : β) ≤ is_func F) :
    (pair r y ∈ᴮ graph F a₀) ⊓ (pair r z ∈ᴮ graph F a₀) ≤ y =ᴮ z := by
  rw [pair_mem_graph, pair_mem_graph, inf_sup_right, inf_sup_left, inf_sup_left]
  apply sup_le
  · apply sup_le
    · exact graph_function_output_eq (le_top.trans hf) inf_le_left inf_le_right
    · apply bot_le.trans'
      exact (le_inf (inf_le_left.trans (le_iSup (fun y : bSet β => pair r y ∈ᴮ F) y))
        (inf_le_right.trans (inf_le_left.trans inf_le_right))).trans_eq inf_compl_eq_bot
  · apply sup_le
    · apply bot_le.trans'
      exact (le_inf (inf_le_right.trans (le_iSup (fun z : bSet β => pair r z ∈ᴮ F) z))
        (inf_le_left.trans (inf_le_left.trans inf_le_right))).trans_eq inf_compl_eq_bot
    · exact bv_trans (inf_le_left.trans inf_le_right) (bv_symm (inf_le_right.trans inf_le_right))

theorem functional (F a₀ : bSet β) (hf : (⊤ : β) ≤ is_func F) :
    (⊤ : β) ≤ is_func (graph F a₀) := by
  apply le_iInf; intro r
  apply le_iInf; intro t
  apply le_iInf; intro y
  apply le_iInf; intro z
  rw [← _root_.deduction, ← _root_.deduction]
  apply le_trans _ (same_input_unique F a₀ r y z hf)
  apply le_inf (inf_le_left.trans (inf_le_right.trans inf_le_left))
  exact subst_congr_mem_left' (pair_congr (bv_symm inf_le_right) bv_refl)
    (inf_le_left.trans (inf_le_right.trans inf_le_right))

theorem new_pair_le_missing (F a₀ r y : bSet β) :
    (pair r y ∈ᴮ graph F a₀) ⊓ (pair r y ∈ᴮ F)ᶜ ≤ (domainValue F r)ᶜ := by
  rw [pair_mem_graph, inf_sup_right, inf_compl_eq_bot, bot_sup_eq]
  exact inf_le_left.trans (inf_le_left.trans inf_le_right)

theorem outputs_in (F a₀ Y : bSet β) {Γ : β}
    (hF : ∀ r y : bSet β, Γ ⊓ (pair r y ∈ᴮ F) ≤ y ∈ᴮ Y)
    (ha₀ : Γ ≤ a₀ ∈ᴮ Y) (r y : bSet β) :
    Γ ⊓ (pair r y ∈ᴮ graph F a₀) ≤ y ∈ᴮ Y := by
  rw [pair_mem_graph, inf_sup_left]
  apply sup_le (hF r y)
  exact subst_congr_mem_left' (bv_symm (inf_le_right.trans inf_le_right))
    (inf_le_left.trans ha₀)

end Scotts.Forcing.GraphTotalization
end Mod_Scotts_Forcing_GraphTotalization


