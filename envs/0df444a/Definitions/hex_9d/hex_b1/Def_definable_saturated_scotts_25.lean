-- Prove2me | Definitions.hex_9d.hex_b1.Def_definable_saturated_scotts_25
-- name    : definable_saturated_scotts_25
-- status  : Definition
-- author  : @kmehltretter82
-- created : 2026-11-30T04:04:34.609317+00:00
-- url     : https://prove2.me/theorems/9db14b32-e358-5deb-bf39-c0d6769af614
-- title:
--   Definable saturated arithmetic: forcing and category library (part 25)
-- statement:
--   Part 25 of the Collapse-Cohen forcing, internal saturated ultrapower, and hereditary category-obstruction development proving the relative consistency of CH with a definable saturated arithmetic isomorphism type having no ordinal-definable copy.
--
--   Includes topologically ordered modules: Scotts.Forcing.RelativeDefinitionEquivalence, Scotts.Cohen.GenericConjugacy, Scotts.Cohen.AllGenericOpenReading, Scotts.Cohen.ProductRelativeInvariantReadings, Scotts.Forcing.CountableGenericCodes, Scotts.Forcing.GroundDefinabilityComposition, Scotts.Cohen.CollapsedRequirementSchedule, Scotts.Forcing.InternalSequenceRealCodes, ... (9 modules).
--
--   **Formalization Note.** Ported under Apache-2.0 from Elliot Glazer's `definable-saturated` (commit `e683bba9e758323b43dd1d6206ed2f6fc9510f06`), reusing `Def_definable_saturated_arithmetic` and `Def_CH_Cohen_Library10`.
-- source:
--   https://github.com/elliotglazer/definable-saturated/tree/e683bba9e758323b43dd1d6206ed2f6fc9510f06/Scotts

import Definitions.hex_5a.hex_8d.Def_definable_saturated_arithmetic
import Definitions.hex_da.hex_77.Def_definable_saturated_erdos501
import Definitions.hex_b3.hex_22.Def_definable_saturated_scotts_24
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

section Mod_Scotts_Forcing_RelativeDefinitionEquivalence
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Compare the external native-language definability join with the actual
uniform formula for coded definitions over ranks and ground tuple catalogues. -/

open Fol bSet Lattice Erdos501.FOL
open scoped Flypitch

namespace Scotts.Forcing.RelativeDefinitionEquivalence

open RelativeDefinitionUniform RelativeDefinitionTruth RelativeDefinitionCodes
open RelativeDefinitionCatalogue RelativeDefinitionRanks
open AssignmentLocalization TupleAssignments Scotts.SetTheory.FormulaTrees

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

/-- Free context: candidate, distinguished name, tuple graph, length, tree, height. -/
def rankClauseFormula : bounded_formula L_ZFC 6 :=
  bd_ex (bd_and
    (NativeRenaming.formula (tr Scotts.FOL.RankLevels.rankLevelFormula) ![0, 6])
    (NativeRenaming.formula definitionClauseFormula ![1, 2, 3, 4, 5, 0]))

noncomputable def rankClauseValue (θ c N g r x : bSet β) : β :=
  ⨆ A, RankLevelUniqueness.rankLevelValue θ A ⊓ definitionClauseValue A c N g r x

theorem rankClauseFormula_realize (θ c N g r x : bSet β) :
    boolean_realize_bounded_formula (S := V β)
      (.cons x (.cons r (.cons g (.cons N (.cons c (.cons θ .nil))))))
      rankClauseFormula .nil = rankClauseValue θ c N g r x := by
  unfold rankClauseFormula
  erw [boolean_realize_bounded_formula_ex]
  unfold rankClauseValue
  apply iSup_congr
  intro A
  erw [boolean_realize_bounded_formula_and]
  let v : DVec (bSet β) 7 :=
    .cons A (.cons x (.cons r (.cons g (.cons N (.cons c (.cons θ .nil))))))
  have hr := NativeRenaming.formula_realize (S := V β)
    (tr Scotts.FOL.RankLevels.rankLevelFormula) ![0, 6] v (.cons A (.cons θ .nil)) .nil
    (fun i => by fin_cases i <;> rfl)
  have hc := NativeRenaming.formula_realize (S := V β) definitionClauseFormula
    ![1, 2, 3, 4, 5, 0] v (parameters A c N g r x) .nil
    (fun i => by fin_cases i <;> rfl)
  erw [hr, hc, RankLevelUniqueness.rankLevelFormula_realize, definitionClauseFormula_realize]

theorem definitionClause_domain_congr (A A' c N g r x : bSet β) {Γ : β}
    (hA : Γ ≤ A =ᴮ A') :
    Γ ⊓ definitionClauseValue A c N g r x ≤ definitionClauseValue A' c N g r x := by
  rw [← definitionClauseFormula_realize, ← definitionClauseFormula_realize]
  apply le_trans (b := (⨅ i : Fin 6, (V β).eq
    ((parameters A c N g r x).nth i.val i.isLt)
    ((parameters A' c N g r x).nth i.val i.isLt)) ⊓
    boolean_realize_bounded_formula (S := V β) (parameters A c N g r x)
      definitionClauseFormula .nil)
  · apply inf_le_inf_right
    apply le_iInf
    intro i
    fin_cases i
    all_goals first | exact bv_refl | exact hA
  · exact boolean_realize_bounded_formula_congr (inferInstance : Nonempty (V β)) _ _ _ .nil

theorem rankClauseValue_check (θ : Ordinal) (c N g r x : bSet β) :
    rankClauseValue (check θ.toPSet) c N g r x =
      definitionClauseValue (RankHierarchy.stage θ) c N g r x := by
  apply le_antisymm
  · apply iSup_le
    intro A
    have hA : RankLevelUniqueness.rankLevelValue (check θ.toPSet) A ≤
        A =ᴮ RankHierarchy.stage θ :=
      (le_inf le_rfl (le_top.trans (RankHierarchy.stage_rankLevel θ))).trans
        (RankLevelUniqueness.rankLevel_unique θ A (RankHierarchy.stage θ))
    exact definitionClause_domain_congr A (RankHierarchy.stage θ) c N g r x hA
  · exact le_iSup_of_le (RankHierarchy.stage θ)
      (le_inf (le_top.trans (RankHierarchy.stage_rankLevel θ)) le_rfl)

theorem definitionClause_unique (A c N g r x y : bSet β) :
    definitionClauseValue A c N g r x ⊓ definitionClauseValue A c N g r y ≤ y =ᴮ x := by
  have hx : definitionClauseValue A c N g r x ⊓ definitionClauseValue A c N g r y ≤
      imp ((y ∈ᴮ A) ⊓ relativeBodyValue A c N g r y) (y =ᴮ x) :=
    inf_le_left.trans (inf_le_right.trans (inf_le_right.trans (inf_le_right.trans (iInf_le _ y))))
  have hy : definitionClauseValue A c N g r x ⊓ definitionClauseValue A c N g r y ≤
      (y ∈ᴮ A) ⊓ relativeBodyValue A c N g r y :=
    inf_le_right.trans (inf_le_right.trans (inf_le_right.trans inf_le_left))
  exact (le_inf hx hy).trans bv_imp_elim

/-- A unique tree definition at a rank is an actual native unique definition
using only four check-ground parameters in addition to the distinguished name. -/
theorem treeDefinition_le_pure (θ : Ordinal) (p : Tree) {n}
    (v : Fin n → PSet) (r x : bSet β) :
    treeDefinitionValue (RankHierarchy.stage θ) p (fun i => check (v i)) r x ≤
      GroundStructure.pureGroundRealValue r x := by
  let A : bSet β := RankHierarchy.stage θ
  let g : bSet β := check (graphP v)
  let N : bSet β := check (domainP n)
  let c : bSet β := check p.code.out
  let Γ := treeDefinitionValue A p (fun i => check (v i)) r x
  have hx : Γ ≤ definitionClauseValue A c N g r x := by
    have hh : Γ ≤ definitionClauseValue A c N (tupleGraph (fun i => check (v i))) r x :=
      (definitionClause_eq_treeDefinition A p _ r x).ge
    exact (le_inf (le_refl Γ) hh).trans
      (definitionClause_congr A c c N N _ g r x bv_refl bv_refl
        (le_top.trans (tupleGraph_check v)))
  let q : DVec PSet 4 := .cons (graphP v) (.cons (domainP n) (.cons p.code.out (.cons θ.toPSet .nil)))
  have hv (y : bSet β) :
      boolean_realize_bounded_formula (S := V β) (.cons y (.cons r (q.map check)))
        rankClauseFormula .nil = definitionClauseValue A c N g r y := by
    erw [rankClauseFormula_realize, rankClauseValue_check]
  apply le_iSup_of_le 4
  apply le_iSup_of_le q
  apply le_iSup_of_le rankClauseFormula
  unfold GroundStructure.pureUniqueDefinitionValue
  erw [hv]
  apply le_inf hx
  apply le_iInf
  intro y
  erw [hv]
  rw [← _root_.deduction]
  exact (inf_le_inf_right _ hx).trans (definitionClause_unique A c N g r x y)

theorem groundTruthJoin_le_pure (θ : Ordinal) (B : PSet) (r x : bSet β) :
    groundTruthJoin (RankHierarchy.stage θ) B r x ≤ GroundStructure.pureGroundRealValue r x := by
  apply iSup_le; intro n
  apply iSup_le; intro v
  apply iSup_le; intro p
  exact treeDefinition_le_pure θ p (fun i => B.Func (v i)) r x

def reverseValues {α : Type*} {n} (v : DVec α n) : Fin n → α :=
  (fun i => v.nth i.val i.isLt) ∘ Fin.rev

theorem reverseValues_cons {α : Type*} {n} (a : α) (v : DVec α n) :
    reverseValues (.cons a v) = Fin.snoc (reverseValues v) a := by
  unfold reverseValues
  rw [← Fin.cons_comp_rev]
  congr 1
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  rfl

theorem reverseValues_map {α γ : Type*} {n} (f : α → γ) (v : DVec α n) :
    reverseValues (v.map f) = f ∘ reverseValues v := by
  funext i
  exact DVec.map_nth f v i.rev.val i.rev.isLt

/-- Each genuine native unique definition is witnessed in one actual reflected
rank by a genuine tree and the same original finite ground parameters. -/
theorem pureUnique_le_groundTruthJoin {n} (p : DVec PSet n)
    (φ : bounded_formula L_ZFC (n + 2)) (r x : bSet β) :
    GroundStructure.pureUniqueDefinitionValue φ (.cons r (p.map check)) x ≤
      ⨆ B : PSet, ⨆ θ : Ordinal, groundTruthJoin (RankHierarchy.stage θ) B r x := by
  let w : DVec (bSet β) (n + 2) := .cons x (.cons r (p.map check))
  let α := GroundStructure.tupleRank w
  let θ := GroundStructure.reflectionOrdinal (β := β) α
  let A : bSet β := RankHierarchy.stage θ
  let t := PureTreeBridge.toTree (NativeFunctionElimination.formula φ id .nil)
  let v : Fin n → PSet := reverseValues p
  let B : PSet := .mk (Fin n) v
  let Γ := GroundStructure.pureUniqueDefinitionValue φ (.cons r (p.map check)) x
  have hm (i : Fin (n + 2)) : (⊤ : β) ≤ w.nth i.val i.isLt ∈ᴮ A :=
    GroundStructure.tuple_mem_reflection w i
  have hw (y : bSet β) : reverseValues (.cons y (.cons r (p.map check))) =
      Fin.snoc (Fin.snoc (fun i => check (v i)) r) y := by
    rw [reverseValues_cons, reverseValues_cons, reverseValues_map]
    rfl
  have ht (y : bSet β) : Γ ⊓ (y ∈ᴮ A) ≤
      (boolean_realize_bounded_formula (S := V β) (.cons y (.cons r (p.map check))) φ .nil ⇔
        TreeCertificateTruth.treeTruth A t (Fin.snoc (Fin.snoc (fun i => check (v i)) r) y)) := by
    have h := PureTreeBridge.reflection_tree α φ (.cons y (.cons r (p.map check)))
      (Γ := Γ ⊓ (y ∈ᴮ A)) (fun i => Fin.cases inf_le_right
        (fun j => le_top.trans (hm j.succ)) i)
    change Γ ⊓ (y ∈ᴮ A) ≤ (_ ⇔ TreeCertificateTruth.treeTruth A t
      (reverseValues (.cons y (.cons r (p.map check))))) at h
    rw [hw] at h
    exact h
  have hv (i : Fin n) : Γ ≤ check (v i) ∈ᴮ A := by
    have h : Γ ≤ w.nth i.rev.succ.succ.val i.rev.succ.succ.isLt ∈ᴮ A :=
      le_top.trans (hm i.rev.succ.succ)
    simpa only [w, Fin.val_succ, DVec.nth, DVec.map_nth, v, reverseValues,
      Function.comp_apply] using h
  have hx : Γ ≤ x ∈ᴮ A := le_top.trans (hm 0)
  have hr : Γ ≤ r ∈ᴮ A := le_top.trans (hm 1)
  have hdef : Γ ≤ treeDefinitionValue A t (fun i => check (v i)) r x := by
    refine le_inf (le_iInf hv) (le_inf hr (le_inf (le_inf hx ?_) ?_))
    · exact (bv_biimp_iff.mp (ht x) (le_inf le_rfl hx)).mp inf_le_left
    · apply le_iInf
      intro y
      rw [← _root_.deduction]
      have hh := (bv_biimp_iff.mp (ht y)
        (le_inf inf_le_left (inf_le_right.trans inf_le_left))).mpr
        (inf_le_right.trans inf_le_right)
      exact (le_inf (inf_le_left.trans (inf_le_right.trans (iInf_le _ y))) hh).trans bv_imp_elim
  apply le_iSup_of_le B
  apply le_iSup_of_le θ
  apply le_iSup_of_le n
  apply le_iSup_of_le (id : Fin n → B.Type)
  apply le_iSup_of_le t
  exact hdef

/-- The entire earlier native-language join agrees with the genuine coded
ground-tree/rank join. The ground bound may depend on the defining tuple. -/
theorem pureGroundReal_eq_groundTruthJoin (r x : bSet β) :
    GroundStructure.pureGroundRealValue r x =
      ⨆ B : PSet, ⨆ θ : Ordinal, groundTruthJoin (RankHierarchy.stage θ) B r x := by
  apply le_antisymm
  · apply iSup_le; intro n
    apply iSup_le; intro p
    apply iSup_le; intro φ
    exact pureUnique_le_groundTruthJoin p φ r x
  · apply iSup_le; intro B
    apply iSup_le; intro θ
    exact groundTruthJoin_le_pure θ B r x

theorem pureGroundReal_eq_uniformFormula (r x : bSet β) :
    GroundStructure.pureGroundRealValue r x =
      ⨆ B : PSet, boolean_realize_bounded_formula (S := V β)
        (.cons x (.cons r (.cons (check (parameterCatalogue B)) .nil)))
        relativeDefinabilityFormula .nil := by
  simp only [relativeDefinabilityFormula_realize]
  exact pureGroundReal_eq_groundTruthJoin r x

end Scotts.Forcing.RelativeDefinitionEquivalence
end Mod_Scotts_Forcing_RelativeDefinitionEquivalence

section Mod_Scotts_Cohen_GenericConjugacy
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Conjugacy of countable generic Cohen tuples

Each outer step enlarges a coordinate intertwiner to cover a scheduled coordinate. The
countable predecessor completion preserves intertwining. An omega-one coordinate schedule
then yields a full ambient conjugating automorphism extending the initial local map.
-/

namespace Scotts.Cohen

universe u v w
variable {I : Type u} {J : Type v} {ι : Type w}

namespace GenericConjugacy

variable [Uncountable I] [Countable J] [LinearOrder ι] [WellFoundedLT ι]
variable [∀ i : ι, Countable (Set.Iio i)]
variable {g h : J → Algebra I ≃o Algebra I}
variable (hg : IsGenericFamily g) (hh : IsGenericFamily h)
variable (p₀ : CoordinateIntertwiner g h) (tasks : ι → I)

def InitialGood (i : ι) (prev : ∀ j, j < i → CoordinateIntertwiner g h) : Prop :=
  (∀ j : Set.Iio i, (prev j.val j.property).toCoordinatePartialAuto.Extends p₀.toCoordinatePartialAuto) ∧
    ∀ j k : Set.Iio i, j ≤ k →
      (prev k.val k.property).toCoordinatePartialAuto.Extends
        (prev j.val j.property).toCoordinatePartialAuto

noncomputable def scheduledStep (i : ι)
    (prev : ∀ j, j < i → CoordinateIntertwiner g h) : CoordinateIntertwiner g h := by
  classical
  exact if hi : InitialGood p₀ i prev then
    let p := CoordinateIntertwiner.unionWithBase p₀ (fun j : Set.Iio i => prev j.val j.property)
      hi.1 (fun {j k} hjk => hi.2 j k hjk)
    (p.exists_extension_covering hg hh {tasks i} (Set.countable_singleton _)).choose
  else p₀

omit [WellFoundedLT ι] in
theorem scheduledStep_spec (i : ι) (prev : ∀ j, j < i → CoordinateIntertwiner g h)
    (hi : InitialGood p₀ i prev) :
    let p := scheduledStep hg hh p₀ tasks i prev
    p.toCoordinatePartialAuto.Extends p₀.toCoordinatePartialAuto ∧ tasks i ∈ p.coordinates ∧
      ∀ j : Set.Iio i, p.toCoordinatePartialAuto.Extends (prev j.val j.property).toCoordinatePartialAuto := by
  classical
  let p := CoordinateIntertwiner.unionWithBase p₀ (fun j : Set.Iio i => prev j.val j.property)
    hi.1 (fun {j k} hjk => hi.2 j k hjk)
  have hs := (p.exists_extension_covering hg hh {tasks i} (Set.countable_singleton _)).choose_spec
  dsimp only [scheduledStep]
  rw [dif_pos hi]
  exact ⟨hs.1.trans (CoordinateIntertwiner.unionWithBase_extends_base _ _ _ _),
    hs.2 (Set.mem_singleton _),
    fun j => hs.1.trans (CoordinateIntertwiner.unionWithBase_extends _ _ _ _ j)⟩

noncomputable def scheduledStage : ι → CoordinateIntertwiner g h :=
  wellFounded_lt.fix (scheduledStep hg hh p₀ tasks)

theorem scheduledStage_eq (i : ι) : scheduledStage hg hh p₀ tasks i =
    scheduledStep hg hh p₀ tasks i (fun j _ => scheduledStage hg hh p₀ tasks j) :=
  WellFounded.fix_eq _ _ _

theorem scheduledStage_properties (i : ι) :
    let p := scheduledStage hg hh p₀ tasks i
    p.toCoordinatePartialAuto.Extends p₀.toCoordinatePartialAuto ∧ tasks i ∈ p.coordinates ∧
      ∀ j, j < i → p.toCoordinatePartialAuto.Extends
        (scheduledStage hg hh p₀ tasks j).toCoordinatePartialAuto := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have hi : InitialGood p₀ i (fun j _ => scheduledStage hg hh p₀ tasks j) := by
      refine ⟨fun j => (ih j.val j.property).1, ?_⟩
      intro j k hjk
      rcases lt_or_eq_of_le hjk with hjk | hjk
      · exact (ih k.val k.property).2.2 j.val hjk
      · subst k
        exact (scheduledStage hg hh p₀ tasks j.val).toCoordinatePartialAuto.extends_refl
    have hs := scheduledStep_spec hg hh p₀ tasks i _ hi
    rw [scheduledStage_eq hg hh p₀ tasks i]
    exact ⟨hs.1, hs.2.1, fun j hj => hs.2.2 ⟨j, hj⟩⟩

theorem scheduledStage_monotone : ∀ ⦃i j : ι⦄, i ≤ j →
    (scheduledStage hg hh p₀ tasks j).toCoordinatePartialAuto.Extends
      (scheduledStage hg hh p₀ tasks i).toCoordinatePartialAuto := by
  intro i j hij
  rcases lt_or_eq_of_le hij with hij | hij
  · exact (scheduledStage_properties hg hh p₀ tasks j).2.2 i hij
  · subst j
    exact (scheduledStage hg hh p₀ tasks i).toCoordinatePartialAuto.extends_refl

include hg hh in
/-- A surjective coordinate schedule produces a full conjugating automorphism. -/
theorem exists_conjugacy_of_schedule [Nonempty ι] (htasks : Function.Surjective tasks) :
    ∃ a : Algebra I ≃o Algebra I,
      (∀ b : coordinateFactor p₀.coordinates, a b.val = (p₀.iso b).val) ∧
      ∀ j, transportAuto a (g j) = h j := by
  classical
  let p := scheduledStage hg hh p₀ tasks
  obtain ⟨a, ha⟩ := CoordinatePartialAuto.exists_full_extension
    (fun i => (p i).toCoordinatePartialAuto) (scheduledStage_monotone hg hh p₀ tasks)
  have hainter : ∀ j (b : Algebra I), a (g j b) = h j (a b) := by
    intro j b
    have hbits : ∀ i ∈ (Set.univ : Set I),
        ((g j).trans a) (coordinateBit i) = (a.trans (h j)) (coordinateBit i) := by
      intro i _
      obtain ⟨k, rfl⟩ := htasks i
      have hib : coordinateBit (tasks k) ∈ coordinateFactor (p k).coordinates :=
        coordinateBit_supported (scheduledStage_properties hg hh p₀ tasks k).2.1
      have hgib : g j (coordinateBit (tasks k)) ∈ coordinateFactor (p k).coordinates :=
        ((image_eq_self_iff_mem _ _).mp ((p k).g_invariant j) _).mpr hib
      change a (g j (coordinateBit (tasks k))) = h j (a (coordinateBit (tasks k)))
      rw [ha k ⟨_, hgib⟩, ha k ⟨_, hib⟩]
      exact (p k).intertwines j ⟨_, hib⟩ hgib
    have hb : Supports Set.univ b.val := by
      intro x y hxy
      have heq : x = y := Set.ext (fun i => hxy i (Set.mem_univ i))
      rw [heq]
    exact eq_on_coordinateFactor_of_bits Set.univ ((g j).trans a) (a.trans (h j)) hbits ⟨b, hb⟩
  refine ⟨a, ?_, ?_⟩
  · intro b
    let i := Classical.arbitrary ι
    have hi := (scheduledStage_properties hg hh p₀ tasks i).1
    exact (ha i ⟨b.val, b.property.mono hi.coordinates⟩).trans
      (hi.apply b (b.property.mono hi.coordinates))
  · intro j
    apply OrderIso.ext
    funext b
    change a (g j (a.symm b)) = h j b
    rw [hainter, OrderIso.apply_symm_apply]

end GenericConjugacy

/-- Countable generic tuples in the aleph-one Cohen algebra are conjugate over any
prescribed complete intertwiner between countable presented invariant factors. CH is not
needed for this implication; it is used separately to construct the generic families. -/
theorem exists_generic_conjugacy [Uncountable I] [Countable J]
    (hI : Cardinal.mk I ≤ Cardinal.aleph 1)
    {g h : J → Algebra I ≃o Algebra I}
    (hg : IsGenericFamily g) (hh : IsGenericFamily h) (p : FactorIntertwiner g h) :
    ∃ a : Algebra I ≃o Algebra I,
      (∀ b : p.source.carrier, a b.val = (p.iso b).val) ∧
      ∀ j, transportAuto a (g j) = h j := by
  classical
  obtain ⟨p₀, _hseed, hext⟩ := p.exists_coordinate_extension hg hh ∅ Set.countable_empty
  let O := (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType
  have hcardO : Cardinal.mk O = Cardinal.aleph 1 := Cardinal.mk_ord_toType _
  let : Nonempty O := Cardinal.mk_ne_zero_iff.mp
    (by rw [hcardO]; exact ne_of_gt (Cardinal.aleph_pos 1))
  let : ∀ i : O, Countable (Set.Iio i) := fun i =>
    Cardinal.mk_le_aleph0_iff.mp (Cardinal.lt_aleph_one_iff.mp (by
      have h := Cardinal.mk_Iio_lt i (by simp [O])
      simpa only [hcardO] using h))
  obtain ⟨e⟩ := (Cardinal.le_def I O).mp (hI.trans_eq hcardO.symm)
  let tasks : O → I := Function.invFun e
  have htasks : Function.Surjective tasks := (Function.leftInverse_invFun e.injective).surjective
  obtain ⟨a, ha, hconj⟩ := GenericConjugacy.exists_conjugacy_of_schedule hg hh p₀ tasks htasks
  refine ⟨a, ?_, hconj⟩
  intro b
  have hbC := hext.1 b.property
  have hb : b.val ∈ coordinateFactor p₀.coordinates := p₀.toFactor_source.le hbC
  have hmap := hext.2.2 b hbC
  rw [p₀.toFactor_iso_val _ hb] at hmap
  exact (ha ⟨b.val, hb⟩).trans hmap

end Scotts.Cohen
end Mod_Scotts_Cohen_GenericConjugacy

section Mod_Scotts_Cohen_AllGenericOpenReading
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! One ground open code reads a formula at every ground-cover-generic real
in the full uncountable Cohen extension. This concerns actual subset-of-omega
names and the literal expanded-ground semantics, including all quantifiers.
The same code is used for every such name, not just a canonical coordinate real.
The relative-base version needs the joint presentation of that base and the
varying real; the transfer theorem itself already permits invariant parameters. -/

namespace Scotts.Cohen

open Set bSet Fol Scotts.Forcing Scotts.Forcing.GroundStructure OpenReading
open scoped Flypitch

variable {I : Type}

theorem homName_realName {β γ : Type} [NontrivialCompleteBooleanAlgebra β]
    [NontrivialCompleteBooleanAlgebra γ] (j : CompleteLatticeHom β γ) (b : ℕ → β) :
    homName j (realName b) = realName (fun n => j (b n)) := by
  simp only [realName, set_of_indicator, homName_mk]
  congr 1; funext i
  rw [show (omega (𝔹 := β)).func i = of_nat i.down from omega_func, show (omega (𝔹 := γ)).func i = of_nat i.down from omega_func, of_nat, homName_check]

theorem homName_canonicalReal_coordinate (e : ℕ ↪ I) :
    homName (coordinateRealHom e) canonicalReal = coordinateReal e := by
  rw [canonicalReal, homName_realName]
  simp only [coordinateRealHom_coordinateBit, coordinateReal]

theorem homName_canonicalReal_generic (r : bSet (Algebra I))
    (hr : MeetsGroundCohenCovers r) (hreal : (⊤ : Algebra I) ≤ r ⊆ᴮ omega) :
    (⊤ : Algebra I) ≤ homName (genericRealHom r hr) canonicalReal =ᴮ r := by
  rw [canonicalReal, homName_realName]
  simp only [genericRealHom_coordinateBit]
  exact bv_symm (eq_realName_of_subset_omega hreal)

theorem coordinateRealHom_range_of_support (e : ℕ ↪ I) (a : Algebra I)
    (ha : Supports (Set.range e) a.val) :
    ∃ b : Algebra ℕ, coordinateRealHom e b = a := by
  let d := (coordinateFactorIso (Set.range e)).symm ⟨a, ha⟩
  let ρ := cohenReindex (Equiv.ofInjective e e.injective)
  refine ⟨ρ.symm d, ?_⟩
  change coordinateEmbed (Set.range e) (ρ (ρ.symm d)) = a
  rw [OrderIso.apply_symm_apply]
  exact coordinateEmbed_factorIso_symm _ _

theorem check_parameter_formula_coordinate_reading {n : ℕ}
    (φ : bounded_formula language (n + 1)) (w : DVec PSet n) (e : ℕ ↪ I) :
    ∃ b : Algebra ℕ, realize φ (.cons (coordinateReal e) (DVec.map check w)) =
      coordinateRealHom e b := by
  suffices hsupport : Supports (Set.range e)
      (realize φ (.cons (coordinateReal e) (DVec.map check w))).val by
    obtain ⟨b, hb⟩ := coordinateRealHom_range_of_support e _ hsupport
    exact ⟨b, hb.symm⟩
  apply ground_formula_value_support
  intro a ha ⟨i, hi⟩
  cases i with
  | zero =>
      change (⊤ : Algebra I) ≤ mapName (toggleAuto a) (coordinateReal e) =ᴮ coordinateReal e
      have hfixed : mapName (toggleAuto a) (coordinateReal e) = coordinateReal e :=
        toggle_realName_fixed (fun n => coordinateBit_supported (Set.mem_range_self n)) ha
      rw [hfixed]
      exact bv_refl
  | succ i =>
      change (⊤ : Algebra I) ≤ mapName (toggleAuto a)
        ((DVec.map check w).nth i (by omega)) =ᴮ (DVec.map check w).nth i (by omega)
      rw [DVec.map_nth, mapName_check]
      exact bv_refl

/-- A single actual ground open code reads the formula at every name forced
to be a real meeting all original-ground Cohen covers. -/
theorem exists_all_generic_open_reading [Uncountable I] {n : ℕ}
    (φ : bounded_formula language (n + 1)) (w : DVec PSet n) :
    ∃ O : PSet, ∀ r : bSet (Algebra I),
      (⊤ : Algebra I) ≤ r ⊆ᴮ omega → MeetsGroundCohenCovers r →
      realize φ (.cons r (DVec.map check w)) = openValue (check O) r := by
  obtain ⟨e, _, _, _⟩ := exists_fresh_coordinateReal (∅ : Set I) Set.countable_empty
  obtain ⟨b, hb⟩ := check_parameter_formula_coordinate_reading φ w e
  refine ⟨openCode b, fun r hreal hr => ?_⟩
  let j := genericRealHom r hr
  let k := coordinateRealHom e
  obtain ⟨s, hs, hjs⟩ := exists_countable_completeHom_range_support j
  have hks : ∀ a, Supports (Set.range e) (k a).val :=
    fun a => coordinateProjection_preimage_supported _ _
  have hb' : realize φ (.cons (homName k canonicalReal) (DVec.map check w)) = k b := by
    rw [homName_canonicalReal_coordinate]
    exact hb
  have ht := ground_truth_transfer_with_check_parameters j k (coordinateRealHom_injective e)
    s (Set.range e) hs (Set.countable_range e) hjs hks φ canonicalReal w b hb'
  have heq := homName_canonicalReal_generic r hr hreal
  have henv : ∀ i : Fin (n + 1), (⊤ : Algebra I) ≤
      (DVec.cons (homName j canonicalReal) (DVec.map check w)).nth i.val i.isLt =ᴮ
      (DVec.cons r (DVec.map check w)).nth i.val i.isLt := by
    intro ⟨i, hi⟩
    cases i with
    | zero => exact heq
    | succ i => exact bv_refl
  have hc := realize_congr_below φ _ _ ⊤ henv
  simp only [top_inf_eq] at hc
  exact hc.symm.trans (ht.trans (genericRealHom_apply r hr b))

end Scotts.Cohen
end Mod_Scotts_Cohen_AllGenericOpenReading

section Mod_Scotts_Cohen_ProductRelativeInvariantReadings
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Local invariant-factor readings of a countable relative family

Countable fusion enlarges the coordinate support to contain the images of all
its generators. Reading both the relative maps and their inverses then gives
mutually inverse ground maps on the resulting factor. Complement-fixing alone
is never used to infer factor invariance.
-/

namespace Scotts.Cohen.ProductRelativeInvariantReadings

open Set bSet Flypitch Flypitch.RegularOpens Scotts.Forcing
open scoped Flypitch

variable {I : Type} {K : Type*} [Countable K]

/-- A common countable support for the images of an entire countable factor
under countably many ground automorphisms. -/
theorem exists_ground_image_support (σ : K → Algebra I ≃o Algebra I)
    (S : Set I) (hS : S.Countable) :
    ∃ T : Set I, T.Countable ∧ S ⊆ T ∧
      ∀ k (b : coordinateFactor S), Supports T (σ k b.val).val := by
  classical
  let : Countable S := hS.to_subtype
  obtain ⟨p, hp⟩ := exists_condition_enumeration (I := S)
  let e : ℕ → Algebra S := fun n => (p n).value
  have he (b : Algebra S) : b = ⨆ n : {n : ℕ // e n ≤ b}, e n.val :=
    ProductRelativeReadings.condition_enumeration_join p hp b
  choose U hUc hU using fun k => ProductRelativeReadings.completeHom_countable_support e he
    ((CompleteLatticeHom.OrderIso.toCompleteLatticeHom (σ k)).comp (coordinateHom S))
  refine ⟨S ∪ ⋃ k, U k, hS.union (Set.countable_iUnion hUc), Set.subset_union_left, ?_⟩
  intro k b
  have hh := hU k ((coordinateFactorIso S).symm b)
  change Supports (U k) (σ k (coordinateEmbed S ((coordinateFactorIso S).symm b))).val at hh
  rw [coordinateEmbed_factorIso_symm] at hh
  exact hh.mono ((Set.subset_iUnion U k).trans Set.subset_union_right)

variable {X : Type} [TopologicalSpace X] [Nonempty X] [Uncountable I]

private structure FusionState (D : Set (RegularOpens X)) (a : RegularOpens X) where
  condition : RegularOpens X
  mem_dense : condition ∈ D
  below : condition ≤ a
  coordinates : Set I
  countable_coordinates : coordinates.Countable

/-- Forward invariance is obtained by closing under the actual images of
coordinate generators, while retaining all readings by countable fusion. -/
theorem exists_local_preserving_readings {D : Set (RegularOpens X)} (hD : DenseOmegaClosed D)
    (Q : K → ProductRelativeAutomorphisms.leftFixer X (Set I))
    (S : Set I) (hS : S.Countable) (a : RegularOpens X) (ha : ⊥ < a) :
    ∃ d : RegularOpens X, d ∈ D ∧ ⊥ < d ∧ d ≤ a ∧
      ∃ E : Set I, E.Countable ∧ S ⊆ E ∧
        ∃ σ : K → Algebra I ≃o Algebra I,
          (∀ k (b : coordinateFactor E),
            ProductAlgebra.leftHom d ⊓ (Q k).val (ProductAlgebra.rightHom b.val) =
              ProductAlgebra.leftHom d ⊓ ProductAlgebra.rightHom (σ k b.val)) ∧
          ∀ k (b : coordinateFactor E), Supports E (σ k b.val).val := by
  classical
  obtain ⟨a₀, ha₀D, ha₀a⟩ := hD.1.2 a ha
  have hstep (c : FusionState (I := I) D a) :
      ∃ (c' : FusionState (I := I) D a) (σ : K → Algebra I ≃o Algebra I),
        c'.condition ≤ c.condition ∧ c.coordinates ⊆ c'.coordinates ∧
        (∀ k (b : coordinateFactor c.coordinates),
          ProductAlgebra.leftHom c'.condition ⊓ (Q k).val (ProductAlgebra.rightHom b.val) =
            ProductAlgebra.leftHom c'.condition ⊓ ProductAlgebra.rightHom (σ k b.val)) ∧
        ∀ k (b : coordinateFactor c.coordinates), Supports c'.coordinates (σ k b.val).val := by
    obtain ⟨d, hdD, _, hdc, σ, hread⟩ :=
      ProductRelativeFamilyReadings.exists_simultaneous_reading hD Q
        c.coordinates c.countable_coordinates c.condition
        (nonzero_of_mem_DenseOmegaClosed hD c.mem_dense)
    obtain ⟨T, hT, hcT, himage⟩ := exists_ground_image_support σ c.coordinates c.countable_coordinates
    exact ⟨⟨d, hdD, hdc.trans c.below, T, hT⟩, σ, hdc, hcT, hread, himage⟩
  choose next auto hs using hstep
  let c : ℕ → FusionState (I := I) D a :=
    Nat.rec ⟨a₀, ha₀D, ha₀a, S, hS⟩ (fun _ t => next t)
  have hchain (n : ℕ) : (c (n + 1)).condition ≤ (c n).condition := (hs (c n)).1
  let d₀ := ⨅ n, (c n).condition
  have hd₀D : d₀ ∈ D := hD.2 (fun n => (c n).condition) (fun n => (c n).mem_dense)
    (fun n => nonzero_of_mem_DenseOmegaClosed hD (c n).mem_dense) hchain
  let E := ⋃ n, (c n).coordinates
  have hE : E.Countable := Set.countable_iUnion (fun n => (c n).countable_coordinates)
  have hSE : S ⊆ E := Set.subset_iUnion (fun n => (c n).coordinates) 0
  obtain ⟨d, hdD, hd, hdd₀, σ, hread⟩ :=
    ProductRelativeFamilyReadings.exists_simultaneous_reading hD Q E hE d₀
      (nonzero_of_mem_DenseOmegaClosed hD hd₀D)
  have hbits (k : K) (i : I) (hi : i ∈ E) : Supports E (σ k (coordinateBit i)).val := by
    obtain ⟨n, hin⟩ := Set.mem_iUnion.mp hi
    let b : coordinateFactor (c n).coordinates := ⟨coordinateBit i, coordinateBit_supported hin⟩
    have hold := ProductAlgebra.localization_mono
      ((Q k).val (ProductAlgebra.rightHom b.val)) (auto (c n) k b.val)
      (hdd₀.trans (iInf_le _ (n + 1))) ((hs (c n)).2.2.1 k b)
    have hnew := hread k ⟨coordinateBit i, coordinateBit_supported hi⟩
    have heq : σ k (coordinateBit i) = auto (c n) k (coordinateBit i) :=
      ProductAlgebra.cut_right_injective d hd (hnew.symm.trans hold)
    rw [heq]
    exact ((hs (c n)).2.2.2 k b).mono (Set.subset_iUnion (fun n => (c n).coordinates) (n + 1))
  exact ⟨d, hdD, hd, hdd₀.trans ((iInf_le _ 0).trans ha₀a), E, hE, hSE, σ, hread,
    fun k b => supports_image_of_coordinateBits (σ k) (hbits k) b.property⟩

omit [Uncountable I] in
private theorem inverse_reading_comp
    (Q : ProductRelativeAutomorphisms.leftFixer X (Set I))
    (E : Set I) (d : RegularOpens X) (hd : ⊥ < d)
    (σ ρ : Algebra I ≃o Algebra I)
    (hσ : ∀ b : coordinateFactor E,
      ProductAlgebra.leftHom d ⊓ Q.val (ProductAlgebra.rightHom b.val) =
        ProductAlgebra.leftHom d ⊓ ProductAlgebra.rightHom (σ b.val))
    (hρ : ∀ b : coordinateFactor E,
      ProductAlgebra.leftHom d ⊓ Q.val.symm (ProductAlgebra.rightHom b.val) =
        ProductAlgebra.leftHom d ⊓ ProductAlgebra.rightHom (ρ b.val))
    (hρE : ∀ b : coordinateFactor E, Supports E (ρ b.val).val)
    (b : coordinateFactor E) : σ (ρ b.val) = b.val := by
  apply ProductAlgebra.cut_right_injective d hd
  calc
    ProductAlgebra.leftHom d ⊓ ProductAlgebra.rightHom (σ (ρ b.val)) =
        ProductAlgebra.leftHom d ⊓ Q.val (ProductAlgebra.rightHom (ρ b.val)) :=
      (hσ ⟨ρ b.val, hρE b⟩).symm
    _ = Q.val (ProductAlgebra.leftHom d ⊓ ProductAlgebra.rightHom (ρ b.val)) := by
      rw [map_inf, Q.property d]
    _ = Q.val (ProductAlgebra.leftHom d ⊓ Q.val.symm (ProductAlgebra.rightHom b.val)) :=
      congrArg Q.val (hρ b).symm
    _ = ProductAlgebra.leftHom d ⊓ ProductAlgebra.rightHom b.val := by
      rw [map_inf, Q.property d, OrderIso.apply_symm_apply]

/-- One positive left condition reads a countable relative family as actual
automorphisms of a common ground countable coordinate factor containing the
specified seed. The inverse laws follow from the genuine relative inverse
actions below that same condition. -/
theorem exists_local_invariant_factor {D : Set (RegularOpens X)} (hD : DenseOmegaClosed D)
    (Q : K → ProductRelativeAutomorphisms.leftFixer X (Set I))
    (S : Set I) (hS : S.Countable) (a : RegularOpens X) (ha : ⊥ < a) :
    ∃ d : RegularOpens X, d ∈ D ∧ ⊥ < d ∧ d ≤ a ∧
      ∃ E : Set I, E.Countable ∧ S ⊆ E ∧
        ∃ u : K → coordinateFactor E ≃o coordinateFactor E,
          ∀ k (b : coordinateFactor E),
            ProductAlgebra.leftHom d ⊓ (Q k).val (ProductAlgebra.rightHom b.val) =
              ProductAlgebra.leftHom d ⊓ ProductAlgebra.rightHom (u k b).val := by
  classical
  let Q' : Sum K K → ProductRelativeAutomorphisms.leftFixer X (Set I) :=
    Sum.elim Q (fun k => (Q k)⁻¹)
  obtain ⟨d, hdD, hd, hda, E, hE, hSE, σ, hread, hpres⟩ :=
    exists_local_preserving_readings hD Q' S hS a ha
  have hright (k : K) (b : coordinateFactor E) :
      σ (Sum.inl k) (σ (Sum.inr k) b.val) = b.val :=
    inverse_reading_comp (Q k) E d hd (σ (Sum.inl k)) (σ (Sum.inr k))
      (hread (Sum.inl k)) (hread (Sum.inr k)) (hpres (Sum.inr k)) b
  have hleft (k : K) (b : coordinateFactor E) :
      σ (Sum.inr k) (σ (Sum.inl k) b.val) = b.val :=
    inverse_reading_comp ((Q k)⁻¹) E d hd (σ (Sum.inr k)) (σ (Sum.inl k))
      (hread (Sum.inr k)) (hread (Sum.inl k)) (hpres (Sum.inl k)) b
  let u (k : K) : coordinateFactor E ≃o coordinateFactor E := {
    toFun := fun b => ⟨σ (Sum.inl k) b.val, hpres (Sum.inl k) b⟩
    invFun := fun b => ⟨σ (Sum.inr k) b.val, hpres (Sum.inr k) b⟩
    left_inv := fun b => Subtype.ext (hleft k b)
    right_inv := fun b => Subtype.ext (hright k b)
    map_rel_iff' := by
      intro b c
      exact (σ (Sum.inl k)).le_iff_le }
  exact ⟨d, hdD, hd, hda, E, hE, hSE, u, fun k b => hread (Sum.inl k) b⟩

end Scotts.Cohen.ProductRelativeInvariantReadings
end Mod_Scotts_Cohen_ProductRelativeInvariantReadings

section Mod_Scotts_Forcing_CountableGenericCodes
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Decoding the generic on a countably dense family from one actual real.
The decoder is a ground set relation, so the final definability assertion uses
literal first-order substitution rather than an external coding convention. -/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.CountableGenericCodes

open Scotts.Cohen DefinablePreimages GroundStructure

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

noncomputable def carrier (S : Set β) : PSet :=
  .mk S (fun c => coefficientCode c.val)

noncomputable def graph (S : Set β) (b : ℕ → β) : PSet :=
  .mk (Σ c : S, {n : ℕ // b n ≤ c.val})
    (fun i => PSet.pSet_pair (coefficientCode i.1.val) (PSet.ofNat i.2.val))

theorem code_mem_carrier (S : Set β) (c : S) :
    (⊤ : β) ≤ check (coefficientCode c.val) ∈ᴮ check (carrier S) := by
  change (⊤ : β) ≤ ⨆ d : S, ⊤ ⊓
    ((check (coefficientCode c.val) : bSet β) =ᴮ check (coefficientCode d.val))
  exact le_iSup_of_le c (by rw [bv_eq_refl, top_inf_eq])

theorem pair_mem_graph (S : Set β) (b : ℕ → β) (c : S) (y : bSet β) :
    pair (check (coefficientCode c.val)) y ∈ᴮ check (graph S b) =
      ⨆ n : {n : ℕ // b n ≤ c.val}, y =ᴮ of_nat n.val := by
  classical
  change (⨆ i : Σ d : S, {n : ℕ // b n ≤ d.val}, (⊤ : β) ⊓
    (pair (check (coefficientCode c.val)) y =ᴮ
      check (PSet.pSet_pair (coefficientCode i.1.val) (PSet.ofNat i.2.val)))) = _
  simp only [top_inf_eq]
  apply le_antisymm
  · apply iSup_le; intro i
    have he : (pair (check (coefficientCode c.val)) y =ᴮ
        check (PSet.pSet_pair (coefficientCode i.1.val) (PSet.ofNat i.2.val))) ≤
        pair (check (coefficientCode c.val)) y =ᴮ
          pair (check (coefficientCode i.1.val)) (of_nat i.2.val) :=
      bv_trans le_rfl check_pset_pair
    by_cases hc : c = i.1
    · subst c
      apply le_iSup_of_le i.2
      exact he.trans eq_of_eq_pair_right
    · have hne : c.val ≠ i.1.val := fun h => hc (Subtype.ext h)
      have hz := he.trans eq_of_eq_pair_left
      rw [check_bv_eq_bot_of_not_equiv (coefficientCode_equiv.not.mpr hne)] at hz
      exact hz.trans bot_le
  · apply iSup_le; intro n
    apply le_iSup_of_le ⟨c, n⟩
    exact bv_trans (pair_congr bv_refl le_rfl) (bv_symm check_pset_pair)

theorem lookup_graph (S : Set β) (b : ℕ → β) (c : S) (r : bSet β) :
    lookup (check (graph S b)) r (check (coefficientCode c.val)) =
      ⨆ n : {n : ℕ // b n ≤ c.val}, of_nat n.val ∈ᴮ r := by
  unfold lookup
  simp only [pair_mem_graph, iSup_inf_eq]
  rw [iSup_comm]
  apply iSup_congr; intro n
  apply le_antisymm
  · apply iSup_le; intro y
    exact B_ext_mem_left y (of_nat n.val)
  · exact le_iSup_of_le (of_nat n.val) (le_inf bv_refl le_rfl)

noncomputable def decoded (S : Set β) (b : ℕ → β) : bSet β :=
  DefinablePreimages.preimage (check (carrier S)) (check (graph S b)) (realName b)

theorem code_mem_decoded (S : Set β) (b : ℕ → β)
    (hd : ∀ c : S, (⨆ n : {n : ℕ // b n ≤ c.val}, b n.val) = c.val) (c : S) :
    check (coefficientCode c.val) ∈ᴮ decoded S b = c.val := by
  rw [decoded, DefinablePreimages.mem_preimage, top_le_iff.mp (code_mem_carrier S c),
    top_inf_eq, lookup_graph]
  change (⨆ n : {n : ℕ // b n ≤ c.val}, nameBits (realName b) n.val) = c.val
  simp only [nameBits_realName]
  exact hd c

/-- Relative automorphism invariance over a countably dense factor gives a
literal unique definition from one real and finitely many ground parameters. -/
theorem invariant_definable_from_real (S : Set β) (b : ℕ → β)
    (hd : ∀ c : S, (⨆ n : {n : ℕ // b n ≤ c.val}, b n.val) = c.val)
    (x : bSet β)
    (hx : ∀ σ : β ≃o β, (∀ c : S, σ c.val = c.val) → (⊤ : β) ≤ mapName σ x =ᴮ x) :
    (⊤ : β) ≤ pureGroundRealValue (realName b) x :=
  (RelativeInvariantDefinition.relative_invariant_pureGroundRealValue S (decoded S b) x
    (code_mem_decoded S b hd) hx).trans
    (PreimageDefinitions.groundReal_preimage (carrier S) (graph S b) (realName b) x)

end Scotts.Forcing.CountableGenericCodes
end Mod_Scotts_Forcing_CountableGenericCodes

section Mod_Scotts_Forcing_GroundDefinabilityComposition
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Composition of actual relative unique definitions

An existentially bound intermediate set composes two pure formulas. Their
finite ground parameter tuples are explicitly concatenated. The resulting
Boolean inequality applies without choosing a common defining witness.
-/

open Fol bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.GroundDefinabilityComposition

private theorem append_nth_left {A : Type*} {n m : ℕ}
    (p : DVec A n) (q : DVec A m) (i : ℕ) (hi : i < n) :
    (p.append q).nth i (by omega) = p.nth i hi := by
  induction p generalizing i with
  | nil => omega
  | cons a p ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i (by omega)

private theorem append_nth_right {A : Type*} {n m : ℕ}
    (p : DVec A n) (q : DVec A m) (i : ℕ) (hi : i < m) :
    (p.append q).nth (n + i) (by omega) = q.nth i hi := by
  induction p with
  | nil => simp only [DVec.append, Nat.zero_add]
  | cons a p ih => simpa only [DVec.append, Nat.succ_add, DVec.nth] using ih

private theorem map_append {A B : Type*} (f : A → B) {n m : ℕ}
    (p : DVec A n) (q : DVec A m) :
    (p.append q).map f = (p.map f).append (q.map f) := by
  induction p with
  | nil => rfl
  | cons a p ih => simp only [DVec.append, DVec.map, ih]

def leftVariables (n m : ℕ) : Fin (n + 2) → Fin (m + n + 3) :=
  Fin.cases 0 (fun j => Fin.cases 2 (fun i => ⟨i.val + 3, by omega⟩) j)

def rightVariables (n m : ℕ) : Fin (m + 2) → Fin (m + n + 3) :=
  Fin.cases 1 (fun j => Fin.cases 0 (fun i => ⟨n + i.val + 3, by omega⟩) j)

/-- Context: final candidate, original distinguished parameter, first
ground tuple, second ground tuple. The new witness is the intermediate set. -/
def compose {n m : ℕ} (φ : bounded_formula L_ZFC (n + 2))
    (ψ : bounded_formula L_ZFC (m + 2)) : bounded_formula L_ZFC (m + n + 2) :=
  bd_ex (bd_and (NativeRenaming.formula φ (leftVariables n m))
    (NativeRenaming.formula ψ (rightVariables n m)))

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

set_option backward.isDefEq.respectTransparency false in
theorem compose_realize {n m : ℕ} (φ : bounded_formula L_ZFC (n + 2))
    (ψ : bounded_formula L_ZFC (m + 2)) (p : DVec (bSet β) n) (q : DVec (bSet β) m)
    (r x : bSet β) :
    boolean_realize_bounded_formula (S := V β) (.cons x (.cons r (p.append q)))
      (compose φ ψ) .nil =
      ⨆ z : bSet β,
        boolean_realize_bounded_formula (S := V β) (.cons z (.cons r p)) φ .nil ⊓
        boolean_realize_bounded_formula (S := V β) (.cons x (.cons z q)) ψ .nil := by
  unfold compose
  erw [boolean_realize_bounded_formula_ex]
  apply iSup_congr; intro z
  erw [boolean_realize_bounded_formula_and]
  have hφ := NativeRenaming.formula_realize (S := V β) φ (leftVariables n m)
    (.cons z (.cons x (.cons r (p.append q)))) (.cons z (.cons r p)) .nil
    (fun i => by
      refine Fin.cases rfl (fun j => Fin.cases rfl (fun k => ?_) j) i
      exact append_nth_left p q k.val k.isLt)
  have hψ := NativeRenaming.formula_realize (S := V β) ψ (rightVariables n m)
    (.cons z (.cons x (.cons r (p.append q)))) (.cons x (.cons z q)) .nil
    (fun i => by
      refine Fin.cases rfl (fun j => Fin.cases rfl (fun k => ?_) j) i
      exact append_nth_right p q k.val k.isLt)
  rw [hφ, hψ]

open GroundStructure

set_option backward.isDefEq.respectTransparency false in
theorem compose_unique {n m : ℕ} (φ : bounded_formula L_ZFC (n + 2))
    (ψ : bounded_formula L_ZFC (m + 2)) (p : DVec (bSet β) n) (q : DVec (bSet β) m)
    (r z x : bSet β) :
    pureUniqueDefinitionValue φ (.cons r p) z ⊓ pureUniqueDefinitionValue ψ (.cons z q) x ≤
      pureUniqueDefinitionValue (compose φ ψ) (.cons r (p.append q)) x := by
  let Γ := pureUniqueDefinitionValue φ (.cons r p) z ⊓
    pureUniqueDefinitionValue ψ (.cons z q) x
  change Γ ≤ _
  apply le_inf
  · erw [compose_realize]
    exact le_iSup_of_le z (le_inf (inf_le_left.trans inf_le_left)
      (inf_le_right.trans inf_le_left))
  · apply le_iInf; intro y
    erw [compose_realize]
    rw [← _root_.deduction, inf_iSup_eq]
    apply iSup_le; intro w
    have hw : Γ ⊓
        (boolean_realize_bounded_formula (S := V β) (.cons w (.cons r p)) φ .nil ⊓
          boolean_realize_bounded_formula (S := V β) (.cons y (.cons w q)) ψ .nil) ≤ w =ᴮ z :=
      (le_inf (inf_le_left.trans (inf_le_left.trans (inf_le_right.trans (iInf_le _ w))))
        (inf_le_right.trans inf_le_left)).trans bv_imp_elim
    have hψ := (le_inf hw (inf_le_right.trans inf_le_right)).trans
      (PreimageDefinitions.parameter_ext ψ q y w z)
    exact (le_inf (inf_le_left.trans (inf_le_right.trans (inf_le_right.trans (iInf_le _ y))))
      hψ).trans bv_imp_elim

end Scotts.Forcing.GroundDefinabilityComposition

namespace Scotts.Forcing.GroundStructure

open GroundDefinabilityComposition

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

/-- Transitivity of actual pure first-order definability with finite ground
parameters. The Boolean joins of witnesses are distributed, not selected. -/
theorem pureGroundRealValue_trans (r p x : bSet β) :
    pureGroundRealValue r p ⊓ pureGroundRealValue p x ≤ pureGroundRealValue r x := by
  unfold pureGroundRealValue
  rw [iSup_inf_eq]
  apply iSup_le; intro n
  rw [iSup_inf_eq]
  apply iSup_le; intro q
  rw [iSup_inf_eq]
  apply iSup_le; intro φ
  rw [inf_iSup_eq]
  apply iSup_le; intro m
  rw [inf_iSup_eq]
  apply iSup_le; intro s
  rw [inf_iSup_eq]
  apply iSup_le; intro ψ
  apply le_iSup_of_le (m + n)
  apply le_iSup_of_le (q.append s)
  apply le_iSup_of_le (compose φ ψ)
  simpa only [GroundDefinabilityComposition.map_append] using
    compose_unique φ ψ (q.map check) (s.map check) r p x

end Scotts.Forcing.GroundStructure
end Mod_Scotts_Forcing_GroundDefinabilityComposition

section Mod_Scotts_Cohen_CollapsedRequirementSchedule
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# A ground requirement catalogue scheduled inside the collapse model

The ground requirements have size at most the ground continuum without CH.
We assign distinct real set-codes to them and prove that the collapse model
contains an actual surjection from checked ground omega-one onto their checked
catalogue. Values of this function are mixed names; they are only locally equal
to individual ground codes. Nothing here constructs a native omega-one schedule
or a family of native automorphisms from internally forced CH.

The real labels are chosen encodings of the ground requirement objects. Decoding
their factor and action data inside a subsequent recursion is a separate task.
-/

open bSet Lattice collapse_algebra
open scoped Flypitch

namespace Scotts.Cohen.CollapsedRequirementSchedule

variable {α I R L : Type}

/-- An actual ground subset of omega, with the indicated natural numbers. -/
def realP (r : Set ℕ) : PSet :=
  .mk r (fun n => PSet.ofNat n.val)

theorem realP_subset_omega (r : Set ℕ) : realP r ⊆ PSet.omega := by
  intro n
  exact ⟨ULift.up n.val, PSet.Equiv.refl _⟩

theorem numeral_mem_realP (r : Set ℕ) (n : ℕ) :
    PSet.ofNat n ∈ realP r ↔ n ∈ r := by
  constructor
  · rintro ⟨k, hk⟩
    have he : n = k.val := by
      by_contra hn
      exact PSet.ofNat_inj hn hk
    exact he ▸ k.property
  · intro hn
    exact ⟨⟨n, hn⟩, PSet.Equiv.refl _⟩

theorem realP_equiv_iff (r s : Set ℕ) : PSet.Equiv (realP r) (realP s) ↔ r = s := by
  constructor
  · intro h
    apply Set.ext
    intro n
    exact (numeral_mem_realP r n).symm.trans
      ((PSet.Mem.congr_right h).trans (numeral_mem_realP s n))
  · rintro rfl
    exact PSet.Equiv.refl _

noncomputable def realEmbedding (hα : Cardinal.mk α ≤ Cardinal.continuum) : α ↪ Set ℕ :=
  Classical.choice ((Cardinal.le_def α (Set ℕ)).mp (by simpa using hα))

/-- Distinct labels, with equality understood extensionally as equality of sets. -/
noncomputable def code (hα : Cardinal.mk α ≤ Cardinal.continuum) (a : α) : PSet :=
  realP (realEmbedding hα a)

theorem code_equiv_iff (hα : Cardinal.mk α ≤ Cardinal.continuum) (a b : α) :
    PSet.Equiv (code hα a) (code hα b) ↔ a = b := by
  rw [code, code, realP_equiv_iff]
  exact (realEmbedding hα).injective.eq_iff

noncomputable def catalogue (hα : Cardinal.mk α ≤ Cardinal.continuum) : PSet :=
  .mk α (code hα)

theorem catalogue_subset_reals (hα : Cardinal.mk α ≤ Cardinal.continuum) :
    catalogue hα ⊆ PSet.powerset PSet.omega := by
  intro a
  exact PSet.mem_powerset.mpr (realP_subset_omega (realEmbedding hα a))

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

theorem check_code_mem (hα : Cardinal.mk α ≤ Cardinal.continuum) (a : α) :
    (⊤ : β) ≤ check (code hα a) ∈ᴮ check (catalogue hα) :=
  check_mem (PSet.Mem.mk (code hα) a)

theorem check_code_distinct (hα : Cardinal.mk α ≤ Cardinal.continuum) {a b : α}
    (hab : a ≠ b) : (check (code hα a) : bSet β) =ᴮ check (code hα b) = ⊥ :=
  check_bv_eq_bot_of_not_equiv (fun h => hab ((code_equiv_iff hα a b).mp h))

/-- An internally recognized catalogue entry decides a genuine ground object
on a stronger positive condition. -/
theorem exists_local_decode (hα : Cardinal.mk α ≤ Cardinal.continuum)
    (x : bSet β) {Γ : β} (hΓ : ⊥ < Γ)
    (hx : Γ ≤ x ∈ᴮ check (catalogue hα)) :
    ∃ (a : α) (Δ : β), ⊥ < Δ ∧ Δ ≤ Γ ∧ Δ ≤ x =ᴮ check (code hα a) := by
  obtain ⟨a, Δ, hΔ, hΔΓ, ha⟩ := eq_check_of_mem_check hΓ hx
  exact ⟨a, Δ, hΔ, hΔΓ, ha⟩

theorem local_decode_unique (hα : Cardinal.mk α ≤ Cardinal.continuum)
    (x : bSet β) {Γ : β} (hΓ : ⊥ < Γ) {a b : α}
    (ha : Γ ≤ x =ᴮ check (code hα a)) (hb : Γ ≤ x =ᴮ check (code hα b)) : a = b := by
  by_contra hab
  have he := bv_trans (bv_symm ha) hb
  rw [check_code_distinct hα hab] at he
  exact (not_lt_of_ge he) hΓ

/-- Local decoding applies to the output of the actual schedule even when the
input is an arbitrary mixed ordinal name. -/
theorem exists_local_scheduled_value (hα : Cardinal.mk α ≤ Cardinal.continuum)
    (D schedule x : bSet β) {Γ : β} (hΓ : ⊥ < Γ)
    (hf : Γ ≤ is_function D (check (catalogue hα)) schedule)
    (hx : Γ ≤ x ∈ᴮ D) :
    ∃ (a : α) (Δ : β), ⊥ < Δ ∧ Δ ≤ Γ ∧
      Δ ≤ pair x (check (code hα a)) ∈ᴮ schedule := by
  let y := function_eval hf x hx
  have hy : Γ ≤ y ∈ᴮ check (catalogue hα) := function_eval_mem_codomain
  have hp : Γ ≤ pair x y ∈ᴮ schedule := function_eval_pair_mem
  obtain ⟨a, Δ, hΔ, hΔΓ, ha⟩ := exists_local_decode hα y hΓ hy
  exact ⟨a, Δ, hΔ, hΔΓ,
    subst_congr_mem_left' (pair_congr bv_refl ha) (hΔΓ.trans hp)⟩

/-- Surjectivity is actual Boolean coverage of every ground requirement by
the value names. It does not assert that these value names are globally check. -/
theorem scheduled_values_cover (hα : Cardinal.mk α ≤ Cardinal.continuum)
    (D : PSet) (schedule : bSet β) {Γ : β}
    (hf : Γ ≤ is_function (check D) (check (catalogue hα)) schedule)
    (hs : Γ ≤ is_surj (check D) (check (catalogue hα)) schedule) (a : α) :
    Γ ≤ ⨆ i : D.Type, check (code hα a) =ᴮ
      Scotts.Forcing.Enumeration.checkEnumeration D (check (catalogue hα)) schedule hf i := by
  have he := Scotts.Forcing.Enumeration.checkEnumeration_range D _ schedule hf hs
  have hm := subst_congr_mem_right' he (le_top.trans (check_code_mem hα a))
  simpa only [Scotts.Cohen.mem_familyName] using hm

theorem catalogue_subset_internal_reals (hα : Cardinal.mk α ≤ Cardinal.continuum) :
    (⊤ : β) ≤ check (catalogue hα) ⊆ᴮ bv_powerset omega :=
  subset_trans' (check_subset (catalogue_subset_reals hα))
    (check_powerset_subset_powerset PSet.omega)

private theorem surj_ext (A B : bSet β) : B_ext (fun f => is_surj A B f) :=
  B_ext_iInf (h := fun _ => B_ext_imp (h₁ := B_ext_const)
    (h₂ := B_ext_iSup (h := fun _ => B_ext_inf B_ext_const B_ext_mem_right)))

theorem exists_schedule [Nonempty α] (hα : Cardinal.mk α ≤ Cardinal.continuum) :
    ∃ schedule : bSet 𝔹_collapse,
      (⊤ : 𝔹_collapse) ≤
        is_function (check (PSet.card_ex (Cardinal.aleph 1))) (check (catalogue hα)) schedule ⊓
        is_surj (check (PSet.card_ex (Cardinal.aleph 1))) (check (catalogue hα)) schedule := by
  have hupper : (⊤ : 𝔹_collapse) ≤
      larger_than (check (PSet.card_ex (Cardinal.aleph 1))) (bv_powerset omega) := by
    simpa only [compl_compl] using
      (aleph_one_not_lt_powerset_omega (Γ := (⊤ : 𝔹_collapse)))
  have hinj : (⊤ : 𝔹_collapse) ≤ injects_into (check (catalogue hα))
      (check (PSet.card_ex (Cardinal.aleph 1))) :=
    injects_into_trans (injects_into_of_subset (catalogue_subset_internal_reals hα))
      (InternalCH.reals_inject_ground_aleph_one_of_upper_bound hupper)
  have hsurj := surjects_onto_of_injects_into' hinj
    (le_iSup_of_le (check (code hα (Classical.choice ‹Nonempty α›)))
      (check_code_mem hα _))
  exact exists_convert (exists_surjection_of_surjects_onto hsurj)
    (B_ext_inf B_ext_is_function_right (surj_ext _ _))

variable [Uncountable I]

noncomputable def requirementCatalogue
    (hI : Cardinal.mk I ≤ Cardinal.continuum)
    (hR : Cardinal.mk R ≤ Cardinal.continuum)
    (hL : Cardinal.mk L ≤ Cardinal.continuum) : PSet :=
  catalogue (genericRequirement_cardinal_le_continuum hI hR hL)

/-- The actual internally total and surjective requirement schedule. Its length
is checked ground omega-one, with no native CH assumption. -/
theorem exists_requirement_schedule
    (hI : Cardinal.mk I ≤ Cardinal.continuum)
    (hR : Cardinal.mk R ≤ Cardinal.continuum)
    (hL : Cardinal.mk L ≤ Cardinal.continuum) :
    ∃ schedule : bSet 𝔹_collapse,
      (⊤ : 𝔹_collapse) ≤
        is_function (check (PSet.card_ex (Cardinal.aleph 1)))
          (check (requirementCatalogue hI hR hL)) schedule ⊓
        is_surj (check (PSet.card_ex (Cardinal.aleph 1)))
          (check (requirementCatalogue hI hR hL)) schedule := by
  let : Nonempty (GenericRequirement I R L) := ⟨GenericRequirement.empty⟩
  exact exists_schedule (genericRequirement_cardinal_le_continuum hI hR hL)

/-- The intended omega-one index and countable row/parameter case. -/
theorem exists_requirement_schedule_of_countable [Countable R] [Countable L]
    (hI : Cardinal.mk I ≤ Cardinal.aleph 1) :
    ∃ schedule : bSet 𝔹_collapse,
      (⊤ : 𝔹_collapse) ≤
        is_function (check (PSet.card_ex (Cardinal.aleph 1)))
          (check (requirementCatalogue (I := I) (R := R) (L := L) (hI.trans Cardinal.aleph_one_le_continuum)
            (Cardinal.mk_le_aleph0.trans Cardinal.aleph0_le_continuum)
            (Cardinal.mk_le_aleph0.trans Cardinal.aleph0_le_continuum))) schedule ⊓
        is_surj (check (PSet.card_ex (Cardinal.aleph 1)))
          (check (requirementCatalogue (I := I) (R := R) (L := L) (hI.trans Cardinal.aleph_one_le_continuum)
            (Cardinal.mk_le_aleph0.trans Cardinal.aleph0_le_continuum)
            (Cardinal.mk_le_aleph0.trans Cardinal.aleph0_le_continuum))) schedule :=
  exists_requirement_schedule _ _ _

end Scotts.Cohen.CollapsedRequirementSchedule
end Mod_Scotts_Cohen_CollapsedRequirementSchedule

section Mod_Scotts_Forcing_InternalSequenceRealCodes
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Coding actual internal omega-sequence graphs by actual internal reals.
This removes the native size-of-the-Boolean-algebra assumption from the
ultrapower upper bound when an internal real-cardinality bound is available. -/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.InternalSequenceRealCodes

open Scotts.Cohen InternalUltrapowerRelations

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

noncomputable def encode (f : bSet β) : bSet β :=
  realName (fun k => pair (of_nat (Nat.unpair k).1) (of_nat (Nat.unpair k).2) ∈ᴮ f)

noncomputable def decode (r : bSet β) : bSet β :=
  set_of_indicator (u := prod omega omega)
    (fun i => nameBits r (Nat.pair i.1.down i.2.down))

theorem encode_mem_reals (f : bSet β) : (⊤ : β) ≤ encode f ∈ᴮ bv_powerset omega :=
  realName_mem_powerset_omega _

theorem encode_bit (f : bSet β) (n m : ℕ) :
    nameBits (encode f) (Nat.pair n m) = pair (of_nat n) (of_nat m) ∈ᴮ f := by
  simp only [encode, nameBits_realName, Nat.unpair_pair]

theorem decode_congr {r s : bSet β} {Γ : β} (h : Γ ≤ r =ᴮ s) :
    Γ ≤ decode r =ᴮ decode s := by
  have hsub : ∀ {r s : bSet β}, Γ ≤ r =ᴮ s → Γ ≤ decode r ⊆ᴮ decode s := by
    intro r s hrs
    rw [subset_unfold]
    apply le_iInf; intro i; rw [← _root_.deduction]
    change Γ ⊓ nameBits r (Nat.pair i.1.down i.2.down) ≤
      pair (of_nat i.1.down) (of_nat i.2.down) ∈ᴮ decode s
    apply le_iSup_of_le i
    exact le_inf (mem_congr bv_refl (inf_le_left.trans hrs) inf_le_right) bv_refl
  exact subset_ext (hsub h) (hsub (bv_symm h))

theorem decode_encode {f : bSet β} {Γ : β} (hf : Γ ≤ f ⊆ᴮ prod omega omega) :
    Γ ≤ f =ᴮ decode (encode f) := by
  apply subset_ext
  · rw [subset_unfold']
    apply le_iInf; intro z; rw [← _root_.deduction]
    have hz := mem_of_mem_subset (inf_le_left.trans hf)
      (show Γ ⊓ (z ∈ᴮ f) ≤ z ∈ᴮ f from inf_le_right)
    have hp : Γ ⊓ (z ∈ᴮ f) ≤
        ⨆ i : ULift ℕ × ULift ℕ, z =ᴮ pair (of_nat i.1.down) (of_nat i.2.down) := by
      change Γ ⊓ (z ∈ᴮ f) ≤ ⨆ i : ULift ℕ × ULift ℕ,
        ((⊤ : β) ⊓ ⊤) ⊓ (z =ᴮ pair (of_nat i.1.down) (of_nat i.2.down)) at hz
      simpa only [top_inf_eq] using hz
    apply (le_inf le_rfl hp).trans
    rw [inf_iSup_eq]
    apply iSup_le; intro i
    apply le_iSup_of_le i
    change (Γ ⊓ (z ∈ᴮ f)) ⊓ (z =ᴮ pair (of_nat i.1.down) (of_nat i.2.down)) ≤
      nameBits (encode f) (Nat.pair i.1.down i.2.down) ⊓
        (z =ᴮ pair (of_nat i.1.down) (of_nat i.2.down))
    rw [encode_bit]
    exact le_inf (mem_congr inf_le_right bv_refl (inf_le_left.trans inf_le_right)) inf_le_right
  · rw [subset_unfold]
    apply le_iInf; intro i; rw [← _root_.deduction]
    change Γ ⊓ nameBits (encode f) (Nat.pair i.1.down i.2.down) ≤
      pair (of_nat i.1.down) (of_nat i.2.down) ∈ᴮ f
    rw [encode_bit]
    exact inf_le_right

theorem quotient_subset_real_enumeration (U : bSet β) {ι : Type}
    (e : ι → bSet β) {Γ : β} (he : Γ ≤ bv_powerset omega =ᴮ familyName e) :
    Γ ≤ quotientDomain U ⊆ᴮ familyName (fun i => className U (decode (e i))) := by
  rw [subset_unfold']
  apply le_iInf; intro c; rw [← _root_.deduction, mem_quotient, quotientPredicate, inf_iSup_eq]
  apply iSup_le; intro f
  let Δ := Γ ⊓ ((f ∈ᴮ sequences) ⊓ (c =ᴮ className U f))
  have hreal : Δ ≤ encode f ∈ᴮ familyName e :=
    mem_congr bv_refl (inf_le_left.trans he) (le_top.trans (encode_mem_reals f))
  rw [mem_familyName] at hreal
  apply (le_inf le_rfl hreal).trans
  rw [inf_iSup_eq]
  apply iSup_le; intro i
  rw [mem_familyName]
  apply le_iSup_of_le i
  apply bv_trans (inf_le_left.trans (inf_le_right.trans inf_le_right))
  apply class_congr U
  apply bv_trans (decode_encode ?_) (decode_congr inf_le_right)
  exact subset_prod_of_is_function (mem_functions_iff.mp
    (inf_le_left.trans (inf_le_right.trans inf_le_left)))

theorem quotient_injects_ground_aleph_one_of_real_bound (U : bSet β)
    (hreal : (⊤ : β) ≤ injects_into (bv_powerset omega)
      (check (PSet.card_ex (Cardinal.aleph 1)))) :
    (⊤ : β) ≤ injects_into (quotientDomain U) (check (PSet.card_ex (Cardinal.aleph 1))) := by
  obtain ⟨e, he⟩ := Enumeration.exists_familyName_of_injects_into _ (bv_powerset omega)
    (realName (fun _ => ⊥)) hreal (realName_mem_powerset_omega _)
  apply injects_into_trans (injects_into_of_subset (quotient_subset_real_enumeration U e he))
  apply FamilyInjections.family_injects_check (PSet.card_ex (Cardinal.aleph 1))
  intro i j hij
  by_contra hn
  exact PSet.ordinalMk_inj (Cardinal.aleph 1).ord i j hn hij

end Scotts.Forcing.InternalSequenceRealCodes
end Mod_Scotts_Forcing_InternalSequenceRealCodes

section Mod_Scotts_Forcing_InternalUltrapowerCode
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Actual arithmetic operation graphs and constants on the internal ultrapower
domain. The graphs descend the proved pointwise operations through the actual
set-valued quotient; no representative-independent behavior is assumed. -/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.InternalUltrapowerCode

open InternalUltrapowerRelations InternalUltrapowerOperations ArithmeticOperations
variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

private theorem local_iSup {ι : Type*} (f : ι → β) {Γ : β} (hΓ : ⊥ < Γ)
    (h : Γ ≤ ⨆ i, f i) : ∃ i Δ, ⊥ < Δ ∧ Δ ≤ Γ ∧ Δ ≤ f i := by
  obtain ⟨i, hi⟩ := nonzero_inf_of_nonzero_le_supr hΓ h
  exact ⟨i, Γ ⊓ f i, hi, inf_le_left, inf_le_right⟩

theorem quotient_representative {U c : bSet β} {Γ : β} (hc : Γ ≤ c ∈ᴮ quotientDomain U) :
    ∃ f : bSet β, Γ ≤ f ∈ᴮ sequences ∧ Γ ≤ c =ᴮ className U f := by
  have h := hc.trans_eq (mem_quotient U c)
  obtain ⟨f, hf⟩ := exists_convert h (B_ext_inf B_ext_mem_left (classRelation_ext_left U c))
  exact ⟨f, hf.trans inf_le_left, hf.trans inf_le_right⟩

noncomputable def operationRelation (U op p c : bSet β) : β :=
  ⨆ f : bSet β, (f ∈ᴮ sequences) ⊓ ⨆ g : bSet β, (g ∈ᴮ sequences) ⊓
    ((p =ᴮ pair (className U f) (className U g)) ⊓ (c =ᴮ className U (pointwise op f g)))

theorem operationRelation_ext_left (U op c : bSet β) : B_ext (fun p => operationRelation U op p c) :=
  B_ext_iSup (h := fun _ => B_ext_inf B_ext_const (B_ext_iSup (h := fun _ =>
    B_ext_inf B_ext_const (B_ext_inf B_ext_bv_eq_left B_ext_const))))

theorem operationRelation_ext_right (U op p : bSet β) : B_ext (operationRelation U op p) :=
  B_ext_iSup (h := fun _ => B_ext_inf B_ext_const (B_ext_iSup (h := fun _ =>
    B_ext_inf B_ext_const (B_ext_inf B_ext_const B_ext_bv_eq_left))))

noncomputable def descended (U op : bSet β) : bSet β :=
  BooleanRelations.graph (prod (quotientDomain U) (quotientDomain U)) (quotientDomain U)
    (operationRelation U op)

theorem descended_function {U op : bSet β} {Γ : β} (hU : Γ ≤ InternalUltrafilter.value U)
    (hop : Γ ≤ binaryValue omega op) :
    Γ ≤ is_function (prod (quotientDomain U) (quotientDomain U)) (quotientDomain U) (descended U op) := by
  apply BooleanRelations.graph_is_function _ _ _ (operationRelation_ext_left U op) (operationRelation_ext_right U op)
  · intro p
    obtain ⟨a, ha, b, hb, hp⟩ := mem_prod_iff₂.mp
      (show Γ ⊓ (p ∈ᴮ prod (quotientDomain U) (quotientDomain U)) ≤
        p ∈ᴮ prod (quotientDomain U) (quotientDomain U) from inf_le_right)
    obtain ⟨f, hf, hefa⟩ := quotient_representative ha
    obtain ⟨g, hg, hegb⟩ := quotient_representative hb
    have hfg := pointwise_function (inf_le_left.trans hop) (mem_functions_iff.mp hf) (mem_functions_iff.mp hg)
    apply le_iSup_of_le (className U (pointwise op f g))
    apply le_inf (class_mem_quotient hfg)
    exact le_iSup_of_le f (le_inf hf (le_iSup_of_le g
      (le_inf hg (le_inf (bv_trans hp (pair_congr hefa hegb)) bv_refl))))
  · intro p c d
    apply FiniteCheck.le_of_locally_le; intro Δ hΔ hle
    obtain ⟨f, Θ, hΘ, hΘΔ, hf⟩ := local_iSup _ hΔ (hle.trans (inf_le_right.trans inf_le_left))
    obtain ⟨g, Λ, hΛ, hΛΘ, hg⟩ := local_iSup _ hΘ (hf.trans inf_le_right)
    obtain ⟨f', Ξ, hΞ, hΞΛ, hf'⟩ := local_iSup _ hΛ
      (hΛΘ.trans (hΘΔ.trans (hle.trans (inf_le_right.trans inf_le_right))))
    obtain ⟨g', Ω, hΩ, hΩΞ, hg'⟩ := local_iSup _ hΞ (hf'.trans inf_le_right)
    have hctx := hΩΞ.trans (hΞΛ.trans (hΛΘ.trans hΘΔ))
    have hUΩ := hctx.trans (hle.trans (inf_le_left.trans hU))
    have hopΩ := hctx.trans (hle.trans (inf_le_left.trans hop))
    have hff : Ω ≤ is_function omega omega f := mem_functions_iff.mp
      (hΩΞ.trans (hΞΛ.trans (hΛΘ.trans (hf.trans inf_le_left))))
    have hgg : Ω ≤ is_function omega omega g := mem_functions_iff.mp
      (hΩΞ.trans (hΞΛ.trans (hg.trans inf_le_left)))
    have hff' : Ω ≤ is_function omega omega f' := mem_functions_iff.mp (hΩΞ.trans (hf'.trans inf_le_left))
    have hgg' : Ω ≤ is_function omega omega g' := mem_functions_iff.mp (hg'.trans inf_le_left)
    have hpairs := bv_trans (bv_symm (hΩΞ.trans (hΞΛ.trans (hg.trans (inf_le_right.trans inf_le_left)))))
      (hg'.trans (inf_le_right.trans inf_le_left))
    have hr := pointwise_respects hUΩ hopΩ
      (related_of_class_eq hUΩ hff (hpairs.trans eq_of_eq_pair_left))
      (related_of_class_eq hUΩ hgg (hpairs.trans eq_of_eq_pair_right))
    have hclasses := class_eq_of_related hUΩ (pointwise_function hopΩ hff hgg)
      (pointwise_function hopΩ hff' hgg') hr
    exact ⟨Ω, hΩ, hctx, bv_trans (hΩΞ.trans (hΞΛ.trans (hg.trans (inf_le_right.trans inf_le_right))))
      (bv_trans hclasses (bv_symm (hg'.trans (inf_le_right.trans inf_le_right))))⟩

/-- A function graph on `D×D` is exactly the binary-operation representation
used by the literal arithmetic coding, including the no-junk clause. -/
theorem binaryValue_of_function {D op : bSet β} {Γ : β}
    (hf : Γ ≤ is_function (prod D D) D op) : Γ ≤ binaryValue D op := by
  apply le_inf
  · apply le_iInf; intro a; rw [← deduction]
    apply le_iInf; intro b; rw [← deduction]
    have hab : (Γ ⊓ (a ∈ᴮ D)) ⊓ (b ∈ᴮ D) ≤ pair a b ∈ᴮ prod D D :=
      mem_prod (inf_le_left.trans inf_le_right) inf_le_right
    let c := function_eval (inf_le_left.trans (inf_le_left.trans hf)) (pair a b) hab
    apply le_iSup_of_le c
    apply le_inf function_eval_mem_codomain
    apply le_inf function_eval_pair_mem
    apply le_iInf; intro d; rw [← deduction]
    exact eq_of_is_function_of_eq (inf_le_left.trans (inf_le_left.trans (inf_le_left.trans hf))) bv_refl
      inf_le_right (inf_le_left.trans function_eval_pair_mem)
  · apply le_iInf; intro t; rw [← deduction]
    have ht : Γ ⊓ (t ∈ᴮ op) ≤ t ∈ᴮ prod (prod D D) D :=
      mem_of_mem_subset (inf_le_left.trans (subset_prod_of_is_function hf)) inf_le_right
    obtain ⟨p, hp, c, hc, he⟩ := mem_prod_iff₂.mp ht
    obtain ⟨a, ha, b, hb, hp'⟩ := mem_prod_iff₂.mp hp
    exact le_iSup_of_le a (le_inf ha (le_iSup_of_le b (le_inf hb (le_iSup_of_le c
      (le_inf hc (bv_trans he (pair_congr hp' bv_refl)))))))

theorem descended_binary {U op : bSet β} {Γ : β} (hU : Γ ≤ InternalUltrafilter.value U)
    (hop : Γ ≤ binaryValue omega op) : Γ ≤ binaryValue (quotientDomain U) (descended U op) :=
  binaryValue_of_function (descended_function hU hop)

noncomputable def constantSequence (k : bSet β) : bSet β :=
  BooleanRelations.graph omega omega (fun _ x => x =ᴮ k)

theorem constantSequence_function {k : bSet β} {Γ : β} (hk : Γ ≤ k ∈ᴮ omega) :
    Γ ≤ is_function omega omega (constantSequence k) := by
  apply BooleanRelations.graph_is_function omega omega (fun (_ : bSet β) x => x =ᴮ k)
    (fun _ => B_ext_const) (fun _ => B_ext_bv_eq_left)
  · intro n
    exact le_iSup_of_le k (le_inf (inf_le_left.trans hk) bv_refl)
  · intro n x y
    exact bv_trans (inf_le_right.trans inf_le_left) (bv_symm (inf_le_right.trans inf_le_right))

noncomputable def constantClass (U : bSet β) (n : ℕ) : bSet β :=
  className U (constantSequence (numeral n))

theorem constantClass_mem (U : bSet β) (n : ℕ) : (⊤ : β) ≤ constantClass U n ∈ᴮ quotientDomain U :=
  class_mem_quotient (constantSequence_function (numeral_mem_omega n))

/-- The actual internal quotient carries total, single-valued addition and
multiplication and the two standard constants. Elementarity and saturation
remain separate theorems, not assumptions hidden in this construction. -/
theorem arithmetic_code {U : bSet β} {Γ : β} (hU : Γ ≤ InternalUltrafilter.value U) :
    Γ ≤ (constantClass U 0 ∈ᴮ quotientDomain U) ⊓
      ((constantClass U 1 ∈ᴮ quotientDomain U) ⊓
        (binaryValue (quotientDomain U) (descended U (operation (· + ·))) ⊓
          binaryValue (quotientDomain U) (descended U (operation (· * ·))))) :=
  le_inf (le_top.trans (constantClass_mem U 0)) (le_inf (le_top.trans (constantClass_mem U 1))
    (le_inf (descended_binary hU (le_top.trans (operation_binary (· + ·))))
      (descended_binary hU (le_top.trans (operation_binary (· * ·))))))

open Fol Erdos501.FOL Scotts.Arithmetic.SetCodes

set_option backward.isDefEq.respectTransparency false

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem validFormula_realize (D z₀ z₁ plus times : bSet β) :
    boolean_realize_bounded_formula (S := V β)
      (.cons times (.cons plus (.cons z₁ (.cons z₀ (.cons D .nil)))))
      (tr validFormula) .nil =
      (z₀ ∈ᴮ D) ⊓ ((z₁ ∈ᴮ D) ⊓ (binaryValue D plus ⊓ binaryValue D times)) := by
  simp only [validFormula, andsF, binaryOperationF, andF, allIn, exIn, allF, exF,
    impF, memF, eqF, varT, pairT, tr_inf, tr_equal, tr, trT,
    FirstOrder.Language.Relations.boundedFormula₂, FirstOrder.Language.Relations.boundedFormula,
    Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, dif_pos,
    Matrix.cons_val_zero, Matrix.cons_val_one,
    boolean_realize_bounded_formula_and, boolean_realize_bounded_formula_mem',
    boolean_realize_bounded_formula, boolean_realize_bounded_term, DVec.nth, V_forall,
    imp_bot, compl_iInf, compl_compl]
  rfl

/-- The new internal ultrapower code is recognized by the actual literal
first-order arithmetic-structure formula. -/
theorem arithmetic_validFormula {U : bSet β} {Γ : β} (hU : Γ ≤ InternalUltrafilter.value U) :
    Γ ≤ boolean_realize_bounded_formula (S := V β)
      (.cons (descended U (operation (· * ·))) (.cons (descended U (operation (· + ·)))
        (.cons (constantClass U 1) (.cons (constantClass U 0) (.cons (quotientDomain U) .nil)))))
      (tr validFormula) .nil := by
  rw [validFormula_realize]
  exact arithmetic_code hU

end Scotts.Forcing.InternalUltrapowerCode
end Mod_Scotts_Forcing_InternalUltrapowerCode


