-- Prove2me | Definitions.hex_b2.hex_28.Def_definable_saturated_scotts_43
-- name    : definable_saturated_scotts_43
-- status  : Definition
-- author  : @kmehltretter82
-- created : 2026-11-30T04:33:52.188927+00:00
-- url     : https://prove2.me/theorems/b2288540-8c64-5985-8993-cd141fa91fa5
-- title:
--   Definable saturated arithmetic: forcing and category library (part 43)
-- statement:
--   Part 43 of the Collapse-Cohen forcing, internal saturated ultrapower, and hereditary category-obstruction development proving the relative consistency of CH with a definable saturated arithmetic isomorphism type having no ordinal-definable copy.
--
--   Includes topologically ordered modules: Scotts.Forcing.BooleanStandardInitialSegments, Scotts.Cohen.RelativeSmallIndex, Scotts.Forcing.InternalCHExistence, Scotts.Forcing.BooleanPowerTwoPositions, Scotts.Forcing.BooleanOrderLaws, Scotts.Cohen.RelativeMemberSupport, Scotts.Cohen.CollapseCohenCH, Scotts.Forcing.BooleanFinalCoverObstruction, ... (13 modules).
--
--   **Formalization Note.** Ported under Apache-2.0 from Elliot Glazer's `definable-saturated` (commit `e683bba9e758323b43dd1d6206ed2f6fc9510f06`), reusing `Def_definable_saturated_arithmetic` and `Def_CH_Cohen_Library10`.
-- source:
--   https://github.com/elliotglazer/definable-saturated/tree/e683bba9e758323b43dd1d6206ed2f6fc9510f06/Scotts

import Definitions.hex_5a.hex_8d.Def_definable_saturated_arithmetic
import Definitions.hex_da.hex_77.Def_definable_saturated_erdos501
import Definitions.hex_37.hex_c2.Def_definable_saturated_scotts_42
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Order.Group.End
import Mathlib.Data.Countable.Defs
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Order
import Mathlib.Data.List.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.PFun
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Countable
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.GroupTheory.GroupAction.Quotient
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
import Mathlib.Tactic.DeriveCountable
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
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

section Mod_Scotts_Forcing_BooleanStandardInitialSegments
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Elements below a named standard natural are Boolean mixtures of the
finitely many smaller standard elements. This is proved from actual finite
arithmetic elementarity, including at arbitrary mixed names. -/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.BooleanStandardInitialSegments

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open BooleanArithmeticTruth BooleanArithmeticCongruence BooleanOrderTypes
open ElementaryMapExtraction Scotts.Arithmetic.SyntaxTrees Scotts.Arithmetic

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]
attribute [local instance] SetCodes.Code.decodedStructure

def either (p q : FormulaTree) : FormulaTree := .imp (neg p) q

def disjunction : {n : ℕ} → (Fin n → FormulaTree) → FormulaTree
  | 0, _ => .falsum
  | n + 1, p => either (p 0) (disjunction (fun i : Fin n => p i.succ))

theorem disjunction_truth (C : Code β) {k n : ℕ} (p : Fin k → FormulaTree)
    (v : Fin n → bSet β) :
    formulaTruth C (disjunction p) v = ⨆ i, formulaTruth C (p i) v := by
  induction k with
  | zero => exact (iSup_of_empty _).symm
  | succ k ih =>
    simp only [disjunction, either, neg, formulaTruth, imp, sup_bot_eq, compl_compl,
      ih]
    apply le_antisymm
    · exact sup_le (le_iSup (fun i : Fin (k + 1) => formulaTruth C (p i) v) 0)
        (iSup_le (fun i => le_iSup (fun j : Fin (k + 1) => formulaTruth C (p j) v) i.succ))
    · apply iSup_le
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact le_sup_left
      · exact (le_iSup (fun i : Fin k => formulaTruth C (p i.succ) v) j).trans le_sup_right

theorem disjunction_realize (c : SetCodes.Code.{0}) {k n : ℕ} (p : Fin k → FormulaTree)
    (v : Fin n → c.domain) :
    (disjunction p).Realize c v ↔ ∃ i, (p i).Realize c v := by
  classical
  induction k with
  | zero => simp [disjunction, FormulaTree.Realize]
  | succ k ih =>
    simp only [disjunction, either, neg, FormulaTree.Realize, ih, Fin.exists_fin_succ]
    tauto

def equalityAt {n : ℕ} (i j : Fin n) : FormulaTree := .equal (.var i.val) (.var j.val)

theorem equalityAt_le (C : Code β) {n : ℕ} (i j : Fin n) (v : Fin n → bSet β) :
    formulaTruth C (equalityAt i j) v ≤ v i =ᴮ v j := by
  simp only [equalityAt, formulaTruth, termValue, i.isLt, j.isLt, dite_true]
  apply iSup_le
  intro z
  exact bv_trans (bv_symm (inf_le_right.trans inf_le_left)) (inf_le_right.trans inf_le_right)

theorem equalityAt_realize (c : SetCodes.Code.{0}) {n : ℕ} (i j : Fin n) (v : Fin n → c.domain) :
    (equalityAt i j).Realize c v ↔ v i = v j := by
  simp only [equalityAt, FormulaTree.Realize, TermTree.eval, i.isLt, j.isLt, dite_true]

theorem naturalImages_truth {C : Code β} {f : bSet β} {Γ : β}
    (hf : Γ ≤ ElementaryMapValues.value canonical C f) {n : ℕ}
    (p : FormulaTree) (a : Fin n → ℕ)
    (hp : p.Realize NaturalNumbers.code.{0} (fun i => NaturalNumbers.structureEquiv (a i))) :
    Γ ≤ formulaTruth C p (naturalImage C f hf ∘ a) := by
  have ht := BooleanNaturalTheory.canonical_tree (β := β) p (fun i => NaturalNumbers.structureEquiv (a i))
  have he := formula_congr (canonical : Code β) p (ArithmeticOperations.numeral ∘ a)
    (fun i => ArithmeticCheckSets.name (NaturalNumbers.structureEquiv (a i)).val)
    (Γ := (⊤ : β)) (fun i => ArithmeticTermCertificates.numeral_name (a i))
  simp only [top_inf_eq] at he
  have hs : (⊤ : β) ≤ formulaTruth canonical p (ArithmeticOperations.numeral ∘ a) := by
    rw [he, ht]
    simp only [ArithmeticCheckSets.truth, if_pos hp, le_refl]
  have hmap := tuples_preserved hf p (ArithmeticOperations.numeral ∘ a) (naturalImage C f hf ∘ a)
    (fun i => le_top.trans (ArithmeticOperations.numeral_mem_omega (a i)))
    (fun i => naturalImage_mem C f hf (a i)) (fun i => naturalImage_pair C f hf (a i))
  exact ((le_inf le_rfl (le_top.trans hs)).trans_eq hmap).trans inf_le_right

def lowerEnumeration (n : ℕ) : FormulaTree :=
  .all (.imp (lessAt (Fin.last (n + 1)) (Fin.last n).castSucc)
    (disjunction (fun i : Fin n => equalityAt (Fin.last (n + 1)) i.castSucc.castSucc)))

theorem lowerEnumeration_realize (n : ℕ) :
    (lowerEnumeration n).Realize NaturalNumbers.code.{0}
      (fun i : Fin (n + 1) => NaturalNumbers.structureEquiv i.val) := by
  intro x hx
  have hlt := (lessAt_realize _ _ _).mp hx
  simp only [Fin.snoc_last, Fin.snoc_castSucc, Fin.val_last,
    FirstOrder.Language.Equiv.symm_apply_apply] at hlt
  apply (disjunction_realize _ _ _).mpr
  refine ⟨⟨NaturalNumbers.structureEquiv.symm x, hlt⟩, ?_⟩
  rw [equalityAt_realize]
  simp only [Fin.snoc_last, Fin.snoc_castSucc, Fin.val_castSucc]
  exact (NaturalNumbers.structureEquiv.apply_symm_apply x).symm

theorem below_naturalImage_of_le {C : Code β} {f : bSet β} {Γ Δ : β}
    (hf : Γ ≤ ElementaryMapValues.value canonical C f) (hΔ : Δ ≤ Γ) (n : ℕ) (x : bSet β)
    (hx : Δ ≤ x ∈ᴮ C.domain) (hlt : Δ ≤ less C x (naturalImage C f hf n)) :
    Δ ≤ ⨆ i : Fin n, x =ᴮ naturalImage C f hf i.val := by
  let e := naturalImage C f hf
  have ht := naturalImages_truth hf (lowerEnumeration n) (fun i : Fin (n + 1) => i.val)
    (lowerEnumeration_realize n)
  have hu := (le_inf (hΔ.trans (ht.trans (iInf_le _ x))) hx).trans bv_imp_elim
  change Δ ≤ imp (formulaTruth C (lessAt (Fin.last (n + 1)) (Fin.last n).castSucc)
      (Fin.snoc (fun i : Fin (n + 1) => e i.val) x))
    (formulaTruth C (disjunction (fun i : Fin n => equalityAt (Fin.last (n + 1)) i.castSucc.castSucc))
      (Fin.snoc (fun i : Fin (n + 1) => e i.val) x)) at hu
  rw [lessAt_truth] at hu
  simp only [Fin.snoc_last, Fin.snoc_castSucc, Fin.val_last] at hu
  have hd := (le_inf hu hlt).trans bv_imp_elim
  rw [disjunction_truth] at hd
  apply hd.trans
  apply iSup_mono
  intro i
  simpa only [Fin.snoc_last, Fin.snoc_castSucc, Fin.val_castSucc] using
    equalityAt_le C (Fin.last (n + 1)) i.castSucc.castSucc (Fin.snoc (fun i : Fin (n + 1) => e i.val) x)

theorem below_naturalImage {C : Code β} {f : bSet β} {Γ : β}
    (hf : Γ ≤ ElementaryMapValues.value canonical C f) (n : ℕ) (x : bSet β)
    (hx : Γ ≤ x ∈ᴮ C.domain) (hlt : Γ ≤ less C x (naturalImage C f hf n)) :
    Γ ≤ ⨆ i : Fin n, x =ᴮ naturalImage C f hf i.val :=
  below_naturalImage_of_le hf le_rfl n x hx hlt

end Scotts.Forcing.BooleanStandardInitialSegments
end Mod_Scotts_Forcing_BooleanStandardInitialSegments

section Mod_Scotts_Cohen_RelativeSmallIndex
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Local countable support from a relative omega-one orbit cover

The actual collapse-valued coordinate schedule and coset tree produce an
isometry on all Boolean branches. The Boolean diagonal then excludes a
zero mover for every countable coordinate factor. Thus any positive retained
collapse condition has a positive subcondition supporting the name on one
ground countable coordinate factor. Neither ambient CH nor a bound on the
native orbit quotient is assumed.
-/

open bSet collapse_algebra
open scoped Flypitch

namespace Scotts.Cohen.RelativeSmallIndex

open Scotts.Forcing ProductRelativeAutomorphisms ProductRelativeOrbit
open CollapsedRequirementSchedule CollapsedRequirementPrefixes CollapsedOmegaOneSchedule
open RelativeCosetRichFamilies RelativeCosetTreeBranchCompletion RelativeCosetTreeIsometry

variable {I : Type} [Uncountable I]

local instance relativeSmallIndexCollapseTopology :
    TopologicalSpace (CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals) :=
  Flypitch.collapseSpace CollapseCohen.GroundOmegaOne CollapseCohen.GroundReals

/-- An actual relative orbit cover rules out zero movers for every ground
countable factor on a positive retained collapse condition. -/
theorem no_zero_movers
    (hI : Cardinal.mk I ≤ Cardinal.continuum)
    (name : bSet (CollapseCohen.Algebra I)) (a : 𝔹_collapse.{0}) (ha : ⊥ < a)
    (ρ : CollapseCohen.GroundOmegaOne → fixer (CollapseCohen.collapseEmbedding I))
    (hcover : ∀ σ : fixer (CollapseCohen.collapseEmbedding I),
      a ≤ ⨆ i, orbitEq (CollapseCohen.collapseEmbedding I) name σ (ρ i)) :
    ¬ (∀ S : Set I, S.Countable →
      ∃ v : fixer (CollapseCohen.collapseEmbedding I),
        a ⊓ orbitEq (CollapseCohen.collapseEmbedding I) name v 1 = ⊥ ∧
        ∀ b : coordinateFactor S,
          v.val (CollapseCohen.cohenEmbedding I b.val) =
            CollapseCohen.cohenEmbedding I b.val) := by
  classical
  intro hno
  let : ∀ i : OmegaOne, Countable (Set.Iio i) := initialSegment_countable
  let : Nonempty OmegaOne := Cardinal.mk_ne_zero_iff.mp (by
    change Cardinal.mk ((Cardinal.aleph 1 : Cardinal.{0}).ord.ToType) ≠ 0
    rw [Cardinal.mk_ord_toType]
    exact ne_of_gt (Cardinal.aleph_pos 1))
  have hO : Cardinal.mk OmegaOne ≤ Cardinal.continuum := by
    change Cardinal.mk ((Cardinal.aleph 1 : Cardinal.{0}).ord.ToType) ≤ _
    rw [Cardinal.mk_ord_toType]
    exact Cardinal.aleph_one_le_continuum
  let reps : OmegaOne → fixer (CollapseCohen.collapseEmbedding I) :=
    fun i => ρ (omegaOneIndex i)
  have hreps (σ : fixer (CollapseCohen.collapseEmbedding I)) :
      a ≤ ⨆ i, orbitEq (CollapseCohen.collapseEmbedding I) name σ (reps i) := by
    apply (hcover σ).trans
    apply iSup_le
    intro j
    obtain ⟨i, rfl⟩ := omegaOneIndex_surjective j
    exact le_iSup_of_le i le_rfl
  obtain ⟨F, hF, hin, hout⟩ :=
    exists_coset_rich_family_fresh hI hO name a reps hreps hno
  let x₀ : I := Classical.choice inferInstance
  let t₀ : Rows I := Sum.inl x₀
  obtain ⟨u, hu, htasks⟩ := exists_schedule_values hI
  let tasks : OmegaOne → CollapseCountableRecursion.TotalName hI :=
    fun i => ⟨u i, hu i⟩
  exact ProductRelativeOrbitDiagonal.no_isometric_cover_below
    (CollapseCohen.collapseEmbedding I) name reps ha
    (branchAuto hI (rowsBound hI) x₀ t₀ F hF name a hin hout tasks)
    hreps (branchAuto_isometry hI (rowsBound hI) x₀ t₀ F hF name a hin hout tasks htasks)

/-- A small relative orbit has countable-coordinate support locally on
every positive collapse condition retained by its actual Boolean cover. -/
theorem exists_local_countable_support
    (hI : Cardinal.mk I ≤ Cardinal.continuum)
    (name : bSet (CollapseCohen.Algebra I)) (a : 𝔹_collapse.{0}) (ha : ⊥ < a)
    (ρ : CollapseCohen.GroundOmegaOne → fixer (CollapseCohen.collapseEmbedding I))
    (hcover : ∀ σ : fixer (CollapseCohen.collapseEmbedding I),
      a ≤ ⨆ i, orbitEq (CollapseCohen.collapseEmbedding I) name σ (ρ i)) :
    ∃ d : 𝔹_collapse.{0}, ⊥ < d ∧ d ≤ a ∧
      ∃ S : Set I, S.Countable ∧
        ∀ v : fixer (CollapseCohen.collapseEmbedding I),
          (∀ b : coordinateFactor S,
            v.val (CollapseCohen.cohenEmbedding I b.val) =
              CollapseCohen.cohenEmbedding I b.val) →
          d ≤ orbitEq (CollapseCohen.collapseEmbedding I) name v 1 :=
  RelativeCountableSupportReduction.exists_local_support_of_no_zero_movers name a
    (no_zero_movers hI name a ha ρ hcover)

end Scotts.Cohen.RelativeSmallIndex
end Mod_Scotts_Cohen_RelativeSmallIndex

section Mod_Scotts_Forcing_InternalCHExistence
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Literal saturated-model existence from internal cardinal bounds

The internal ultrapower construction, elementary diagonal map, and countable
saturation work in an arbitrary nontrivial complete Boolean algebra. Its size
is aleph one when the checked ground aleph one is internally omega-one and all
internal reals inject into it. These are actual Boolean bounds, not native CH
or cardinal restrictions on the Boolean algebra.

In particular the closed-collapse Boolean universe satisfies the original
existence and uniqueness sentences. No transfer of saturation along an
embedding of Boolean algebras is used.
-/

open Fol bSet Lattice Erdos501.FOL
open scoped Flypitch

namespace Scotts.Forcing.InternalCHExistence

open BooleanArithmeticTruth InternalUltrapowerRelations InternalUltrapowerCardinality
open Scotts.Arithmetic.Isomorphisms Scotts.Arithmetic.SaturatedExtensions
open Scotts.FOL.ScottStatement

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

set_option backward.isDefEq.respectTransparency false

theorem quotient_sizeAlephOneFormula (U : bSet β)
    (hU : (⊤ : β) ≤ InternalUltrafilter.value U)
    (hω : (⊤ : β) ≤ CardinalityPredicates.omegaOneValue
      (check (PSet.card_ex (Cardinal.aleph 1))))
    (hreal : (⊤ : β) ≤ injects_into (bv_powerset omega)
      (check (PSet.card_ex (Cardinal.aleph 1)))) :
    (⊤ : β) ≤ boolean_realize_bounded_formula (S := V β)
      (.cons (quotientDomain U) .nil) (tr Scotts.FOL.SetCardinality.sizeAlephOneFormula) .nil := by
  rw [CardinalityPredicates.sizeAlephOneFormula_realize]
  apply le_iSup_of_le (check (PSet.card_ex (Cardinal.aleph 1)))
  exact le_inf hω (SchroederBernstein.exists_bijection
    (InternalSequenceRealCodes.quotient_injects_ground_aleph_one_of_real_bound U hreal)
    (ground_aleph_one_injects_quotient U hU))

/-- The full original five-field candidate formula, with internal saturation
proved for this actual ultrapower. -/
theorem ultrapower_saturatedAlephOneFormula (U : bSet β)
    (hU : (⊤ : β) ≤ InternalUltrafilter.value U)
    (hω : (⊤ : β) ≤ CardinalityPredicates.omegaOneValue
      (check (PSet.card_ex (Cardinal.aleph 1))))
    (hreal : (⊤ : β) ≤ injects_into (bv_powerset omega)
      (check (PSet.card_ex (Cardinal.aleph 1)))) :
    (⊤ : β) ≤ boolean_realize_bounded_formula (S := V β)
      (.cons (ultrapower U).mul (.cons (ultrapower U).add (.cons (ultrapower U).one
        (.cons (ultrapower U).zero (.cons (ultrapower U).domain .nil)))))
      (tr saturatedAlephOneFormula) .nil := by
  rw [saturatedAlephOneFormula, tr_inf, boolean_realize_bounded_formula_and]
  apply le_inf
  · rw [saturatedExtensionFormula, tr_inf, tr_inf,
      boolean_realize_bounded_formula_and, boolean_realize_bounded_formula_and]
    exact le_inf ((ultrapower_valid hU).trans_eq (validFormula_realize (ultrapower U)).symm)
      (le_inf (InternalUltrapowerExistence.ultrapower_naturalEmbeddingFormula hU)
        (InternalSaturatedUltrapower.saturatedFormula_value hU))
  · change (⊤ : β) ≤ boolean_realize_bounded_formula (S := V β)
      (dvecOfCtx ![(ultrapower U).domain, (ultrapower U).zero, (ultrapower U).one,
        (ultrapower U).add, (ultrapower U).mul])
      (tr (Scotts.FOL.Composition.predicateF Scotts.FOL.SetCardinality.sizeAlephOneFormula
        ![varT 0] 5)) .nil
    rw [BooleanComposition.predicateF_one_realize]
    exact quotient_sizeAlephOneFormula U hU hω hreal

/-- Internal bounds suffice for the original fully quantified existence
sentence in any complete Boolean universe. -/
theorem forces_existsSentence
    (hω : (⊤ : β) ≤ CardinalityPredicates.omegaOneValue
      (check (PSet.card_ex (Cardinal.aleph 1))))
    (hreal : (⊤ : β) ≤ injects_into (bv_powerset omega)
      (check (PSet.card_ex (Cardinal.aleph 1)))) :
    ⊤ ⊩[V β] tr existsSentence := by
  obtain ⟨U, hU⟩ := InternalUltrafilter.exists_internal (β := β)
  change (⊤ : β) ≤ boolean_realize_bounded_formula (S := V β) .nil
    (tr existsSentence) .nil
  simp only [existsSentence, FirstOrder.Language.BoundedFormula.exs,
    tr_ex, boolean_realize_bounded_formula_ex, V_exists]
  apply le_iSup_of_le (ultrapower U).domain
  apply le_iSup_of_le (ultrapower U).zero
  apply le_iSup_of_le (ultrapower U).one
  apply le_iSup_of_le (ultrapower U).add
  apply le_iSup_of_le (ultrapower U).mul
  exact ultrapower_saturatedAlephOneFormula U hU hω hreal

open collapse_algebra

theorem collapse_omegaOne :
    (⊤ : 𝔹_collapse.{0}) ≤ CardinalityPredicates.omegaOneValue
      (check (PSet.card_ex (Cardinal.aleph 1))) :=
  CardinalityPredicates.check_omegaOneValue_of_preserved omega_lt_aleph_one_collapse

theorem collapse_reals_inject_ground_aleph_one :
    (⊤ : 𝔹_collapse.{0}) ≤ injects_into (bv_powerset omega)
      (check (PSet.card_ex (Cardinal.aleph 1))) := by
  apply Scotts.Cohen.InternalCH.reals_inject_ground_aleph_one_of_upper_bound
  simpa only [compl_compl] using
    (aleph_one_not_lt_powerset_omega (Γ := (⊤ : 𝔹_collapse.{0})))

/-- No ground-model CH hypothesis is required for collapse existence. -/
theorem collapse_forces_existsSentence :
    ⊤ ⊩[V 𝔹_collapse.{0}] tr existsSentence :=
  forces_existsSentence collapse_omegaOne collapse_reals_inject_ground_aleph_one

/-- The same collapse Boolean universe satisfies actual internal uniqueness;
its algebra is not assumed CCC. -/
theorem collapse_forces_uniquenessSentence :
    ⊤ ⊩[V 𝔹_collapse.{0}] tr uniquenessSentence :=
  InternalUniqueness.forces_uniquenessSentence_of_omegaOne collapse_omegaOne

end Scotts.Forcing.InternalCHExistence
end Mod_Scotts_Forcing_InternalCHExistence

section Mod_Scotts_Forcing_BooleanPowerTwoPositions
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! The actual definable power-of-two position sort inside a Boolean arithmetic
structure, and its saturation obstruction. No quotient-model transfer is used. -/

open bSet Lattice FirstOrder FirstOrder.Language
open scoped Flypitch

namespace Scotts.Forcing.BooleanPowerTwoPositions

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open BooleanArithmeticTruth BooleanOrderTypes BooleanNonstandardCoinitiality
open ElementaryMapExtraction Scotts.Arithmetic.SyntaxTrees Scotts.Arithmetic

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]
attribute [local instance] SetCodes.Code.decodedStructure

def powerTree : FormulaTree :=
  ofFormula (BoundedFormula.relabel Sum.inr (PowerTwoPositions.powerAt (0 : Fin 1)))

def powerAt {n : ℕ} (i : Fin n) : FormulaTree :=
  BooleanSyntaxReindexing.formula (fun _ : Fin 1 => i) powerTree

noncomputable def power (C : Code β) (x : bSet β) : β := formulaTruth C powerTree ![x]

theorem powerAt_truth (C : Code β) {n : ℕ} (i : Fin n) (v : Fin n → bSet β) :
    formulaTruth C (powerAt i) v = power C (v i) := by
  rw [powerAt, BooleanSyntaxReindexing.formula_truth]
  have he : v ∘ (fun _ : Fin 1 => i) = ![v i] := by funext j; fin_cases j; rfl
  rw [he]
  rfl

theorem powerTree_nat (k : ℕ) :
    powerTree.Realize NaturalNumbers.code.{0} ![NaturalNumbers.structureEquiv k] ↔
      ∃ n : ℕ, k = 2 ^ n := by
  rw [powerTree, formula_tree_realize_iff, PowerTwoPositions.powerAt_realize]
  change PowerTwoPositions.IsPowerTwo (NaturalNumbers.structureEquiv k) ↔ _
  have he := StrongHomClass.realize_formula NaturalNumbers.structureEquiv.{0}
    PowerTwoPositions.powerTwoFormula (v := fun _ : Unit => k)
  exact he.trans (PowerTwoPositions.powerTwo_nat_iff k)

theorem canonical_power (k : ℕ) (h : ∃ n : ℕ, k = 2 ^ n) :
    (⊤ : β) ≤ power canonical (ArithmeticOperations.numeral k) := by
  have ht := BooleanNaturalTheory.canonical_tree (β := β) powerTree ![NaturalNumbers.structureEquiv k]
  have he := BooleanArithmeticCongruence.formula_congr (canonical : Code β) powerTree
    ![ArithmeticOperations.numeral k] (fun i => ArithmeticCheckSets.name
      ((![NaturalNumbers.structureEquiv k] : Fin 1 → NaturalNumbers.code.{0}.domain) i).val)
    (Γ := (⊤ : β)) (by intro i; fin_cases i; exact ArithmeticTermCertificates.numeral_name k)
  simp only [top_inf_eq] at he
  change (⊤ : β) ≤ formulaTruth canonical powerTree _
  rw [he, ht]
  simp only [ArithmeticCheckSets.truth, if_pos ((powerTree_nat k).mpr h), le_refl]

theorem naturalImage_power {C : Code β} {f : bSet β} {Γ : β}
    (hf : Γ ≤ ElementaryMapValues.value canonical C f) (k : ℕ) (h : ∃ n : ℕ, k = 2 ^ n) :
    Γ ≤ power C (naturalImage C f hf k) := by
  have he := tuples_preserved hf powerTree ![ArithmeticOperations.numeral k]
    ![naturalImage C f hf k]
    (by intro i; fin_cases i; exact le_top.trans (ArithmeticOperations.numeral_mem_omega k))
    (by intro i; fin_cases i; exact naturalImage_mem C f hf k)
    (by intro i; fin_cases i; exact naturalImage_pair C f hf k)
  exact ((le_inf le_rfl (le_top.trans (canonical_power k h))).trans_eq he).trans inf_le_right

noncomputable def position (C : Code β) (e : ℕ → bSet β) (x : bSet β) : β :=
  (x ∈ᴮ C.domain) ⊓ (power C x ⊓ nonstandard C e x)

theorem power_ext (C : Code β) : B_ext (power C) := by
  intro x y
  have he := BooleanArithmeticCongruence.formula_congr C powerTree ![x] ![y]
    (Γ := x =ᴮ y) (by intro i; fin_cases i; exact le_rfl)
  exact he.le.trans inf_le_right

theorem less_right_ext (C : Code β) (a : bSet β) : B_ext (less C a) := by
  intro x y
  have he := BooleanArithmeticCongruence.formula_congr C (lessAt (0 : Fin 2) 1)
    ![a, x] ![a, y] (Γ := x =ᴮ y) (by
      intro i; fin_cases i; exact bv_refl; exact le_rfl)
  exact he.le.trans inf_le_right

theorem position_ext (C : Code β) (e : ℕ → bSet β) : B_ext (position C e) :=
  B_ext_inf B_ext_mem_left (B_ext_inf (power_ext C)
    (B_ext_iInf (h := fun n => less_right_ext C (e n))))

def powerAbove : FormulaTree := both (powerAt (1 : Fin 2)) (lessAt (0 : Fin 2) 1)

theorem powerAbove_truth (C : Code β) (a x : bSet β) :
    formulaTruth C powerAbove (Fin.snoc ![a] x) = power C x ⊓ less C a x := by
  simp only [powerAbove, both_truth, powerAt_truth, lessAt_truth]
  simp [Fin.snoc]

theorem exists_position {C : Code β} {f : bSet β} {Γ : β}
    (hf : Γ ≤ ElementaryMapValues.value canonical C f)
    (hsat : Γ ≤ ArithmeticRowValues.saturated C) :
    ∃ x : bSet β, Γ ≤ position C (naturalImage C f hf) x := by
  let e := naturalImage C f hf
  have hv (i : ℕ) (j : Fin 1) : Γ ≤ (![e i] j) ∈ᴮ C.domain := by
    fin_cases j
    exact naturalImage_mem C f hf i
  have hfin (k : ℕ) : ∃ x : bSet β, Γ ≤ x ∈ᴮ C.domain ∧
      ∀ i ≤ k, Γ ⊓ formulaTruth C powerAbove (Fin.snoc ![e i] x) = Γ ⊓ ⊤ := by
    refine ⟨e (2 ^ (k + 1)), naturalImage_mem C f hf _, ?_⟩
    intro i hi
    rw [powerAbove_truth, inf_top_eq]
    exact inf_eq_left.mpr (le_inf (naturalImage_power hf _ ⟨k + 1, rfl⟩)
      (naturalImage_less hf _ _
        ((Nat.lt_succ_of_le hi).trans (Nat.lt_two_pow_self : k + 1 < 2 ^ (k + 1)))))
  obtain ⟨x, hx, hr⟩ := SignedSaturation.realize_signed_witnesses C (fun _ => 1)
    (fun _ => powerAbove) (fun i => ![e i]) (fun _ => ⊤) hsat hv hfin
  have hh (i : ℕ) : Γ ≤ power C x ⊓ less C (e i) x := by
    have h := hr i
    rw [powerAbove_truth, inf_top_eq] at h
    exact inf_eq_left.mp h
  exact ⟨x, le_inf hx (le_inf ((hh 0).trans inf_le_left)
    (le_iInf (fun i => (hh i).trans inf_le_right)))⟩

def positionInterval : FormulaTree := both (powerAt (2 : Fin 3)) interval

theorem positionInterval_truth (C : Code β) (a b x : bSet β) :
    formulaTruth C positionInterval (Fin.snoc ![a, b] x) =
      power C x ⊓ (less C a x ⊓ less C x b) := by
  simp only [positionInterval, both_truth, powerAt_truth, interval_truth]
  rw [show Fin.snoc (α := fun _ => bSet β) ![a, b] x (2 : Fin 3) = x from
    snoc_nat_last ![a, b] x (by omega)]

/-- Saturation finds a nonstandard power of two below every member of an
externally countable sequence above all named standard naturals. -/
theorem exists_position_below_sequence_of_standard (C : Code β) (e c : ℕ → bSet β) {Γ : β}
    (hsat : Γ ≤ ArithmeticRowValues.saturated C)
    (he : ∀ n, Γ ≤ e n ∈ᴮ C.domain)
    (hinc : ∀ m n, m < n → Γ ≤ less C (e m) (e n))
    (hpow : ∀ n, Γ ≤ power C (e (2 ^ n)))
    (hc : ∀ i, Γ ≤ c i ∈ᴮ C.domain)
    (habove : ∀ i n, Γ ≤ less C (e n) (c i)) :
    ∃ x : bSet β, Γ ≤ position C e x ∧
      ∀ i, Γ ≤ less C x (c i) := by
  have hv (i : ℕ) (j : Fin 2) : Γ ≤ (![e i, c i] j) ∈ᴮ C.domain := by
    fin_cases j
    · exact he i
    · exact hc i
  have hfin (k : ℕ) : ∃ x : bSet β, Γ ≤ x ∈ᴮ C.domain ∧
      ∀ i ≤ k, Γ ⊓ formulaTruth C positionInterval (Fin.snoc ![e i, c i] x) = Γ ⊓ ⊤ := by
    refine ⟨e (2 ^ (k + 1)), he _, ?_⟩
    intro i hi
    rw [positionInterval_truth, inf_top_eq]
    apply inf_eq_left.mpr
    exact le_inf (hpow (k + 1))
      (le_inf (hinc _ _
        ((Nat.lt_succ_of_le hi).trans (Nat.lt_two_pow_self : k + 1 < 2 ^ (k + 1))))
        (habove i _))
  obtain ⟨x, hx, hr⟩ := SignedSaturation.realize_signed_witnesses C (fun _ => 2)
    (fun _ => positionInterval) (fun i => ![e i, c i]) (fun _ => ⊤) hsat hv hfin
  have hh (i : ℕ) : Γ ≤ power C x ⊓ (less C (e i) x ⊓ less C x (c i)) := by
    have h := hr i
    rw [positionInterval_truth, inf_top_eq] at h
    exact inf_eq_left.mp h
  exact ⟨x, le_inf hx (le_inf ((hh 0).trans inf_le_left)
    (le_iInf (fun i => (hh i).trans (inf_le_right.trans inf_le_left)))),
    fun i => (hh i).trans (inf_le_right.trans inf_le_right)⟩

theorem exists_position_below_sequence {C : Code β} {f : bSet β} {Γ : β}
    (hf : Γ ≤ ElementaryMapValues.value canonical C f)
    (hsat : Γ ≤ ArithmeticRowValues.saturated C) (c : ℕ → bSet β)
    (hc : ∀ i, Γ ≤ c i ∈ᴮ C.domain)
    (habove : ∀ i n, Γ ≤ less C (naturalImage C f hf n) (c i)) :
    ∃ x : bSet β, Γ ≤ position C (naturalImage C f hf) x ∧
      ∀ i, Γ ≤ less C x (c i) :=
  exists_position_below_sequence_of_standard C (naturalImage C f hf) c hsat
    (naturalImage_mem C f hf) (naturalImage_less hf)
    (fun n => naturalImage_power hf _ ⟨n, rfl⟩) hc habove

noncomputable def coinitialValue (C : Code β) (e c : ℕ → bSet β) : β :=
  ⨅ x : bSet β, imp (position C e x) (⨆ i : ℕ, less C (c i) x)

theorem not_countably_coinitial {C : Code β} {f : bSet β} {Γ : β}
    (hf : Γ ≤ ElementaryMapValues.value canonical C f)
    (hsat : Γ ≤ ArithmeticRowValues.saturated C) (c : ℕ → bSet β)
    (hc : ∀ i, Γ ≤ position C (naturalImage C f hf) (c i)) :
    Γ ⊓ coinitialValue C (naturalImage C f hf) c ≤ ⊥ := by
  let e := naturalImage C f hf
  let Δ := Γ ⊓ coinitialValue C e c
  have hΔ : Δ ≤ Γ := inf_le_left
  obtain ⟨x, hx, hbelow⟩ := exists_position_below_sequence_of_standard C e c
    (hΔ.trans hsat) (fun n => hΔ.trans (naturalImage_mem C f hf n))
    (fun m n h => hΔ.trans (naturalImage_less hf m n h))
    (fun n => hΔ.trans (naturalImage_power hf _ ⟨n, rfl⟩))
    (fun i => hΔ.trans ((hc i).trans inf_le_left))
    (fun i n => hΔ.trans ((hc i).trans (inf_le_right.trans (inf_le_right.trans (iInf_le _ n)))))
  have hco : Δ ≤ ⨆ i : ℕ, less C (c i) x :=
    (le_inf ((show Δ ≤ coinitialValue C e c from inf_le_right).trans (iInf_le _ x)) hx).trans bv_imp_elim
  have hz : Δ ⊓ (⨆ i : ℕ, less C (c i) x) ≤ ⊥ := by
    rw [inf_iSup_eq]
    apply iSup_le
    intro i
    exact less_cycle (inf_le_left.trans (hΔ.trans hf)) x (c i)
      (inf_le_left.trans (hx.trans inf_le_left))
      (inf_le_left.trans (hΔ.trans ((hc i).trans inf_le_left)))
      (inf_le_left.trans (hbelow i)) inf_le_right
  exact (le_inf le_rfl hco).trans hz

theorem no_countable_coinitial_family {C : Code β} {f : bSet β} {Γ : β}
    (hf : Γ ≤ ElementaryMapValues.value canonical C f)
    (hsat : Γ ≤ ArithmeticRowValues.saturated C) {K : Type*} [Countable K]
    (c : K → bSet β) (hc : ∀ k, Γ ≤ position C (naturalImage C f hf) (c k))
    (hco : ∀ x, Γ ⊓ position C (naturalImage C f hf) x ≤ ⨆ k, less C (c k) x) :
    Γ ≤ ⊥ := by
  classical
  cases isEmpty_or_nonempty K with
  | inl hK =>
    let := hK
    obtain ⟨x, hx⟩ := exists_position hf hsat
    simpa only [iSup_of_empty] using (le_inf le_rfl hx).trans (hco x)
  | inr hK =>
    let := hK
    obtain ⟨a, ha⟩ := exists_surjective_nat K
    have hco' : Γ ≤ coinitialValue C (naturalImage C f hf) (c ∘ a) := by
      apply le_iInf
      intro x
      rw [← deduction]
      apply (hco x).trans
      apply iSup_le
      intro k
      obtain ⟨n, rfl⟩ := ha k
      exact le_iSup (fun n => less C (c (a n)) x) n
    exact (le_inf le_rfl hco').trans (not_countably_coinitial hf hsat (c ∘ a) (fun n => hc (a n)))

end Scotts.Forcing.BooleanPowerTwoPositions
end Mod_Scotts_Forcing_BooleanPowerTwoPositions

section Mod_Scotts_Forcing_BooleanOrderLaws
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Strict linear-order laws at actual Boolean arithmetic truth values. -/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.BooleanOrderLaws

set_option backward.isDefEq.respectTransparency false

open BooleanArithmeticTruth BooleanOrderTypes BooleanNonstandardCoinitiality
open BooleanStandardInitialSegments Scotts.Arithmetic.SyntaxTrees Scotts.Arithmetic

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]
attribute [local instance] SetCodes.Code.decodedStructure

def transitivity : FormulaTree :=
  .imp (both (lessAt (0 : Fin 3) 1) (lessAt (1 : Fin 3) 2)) (lessAt (0 : Fin 3) 2)

theorem less_trans {C : Code β} {f : bSet β} {Γ : β}
    (hf : Γ ≤ ElementaryMapValues.value canonical C f) (x y z : bSet β)
    (hx : Γ ≤ x ∈ᴮ C.domain) (hy : Γ ≤ y ∈ᴮ C.domain) (hz : Γ ≤ z ∈ᴮ C.domain)
    (hxy : Γ ≤ less C x y) (hyz : Γ ≤ less C y z) : Γ ≤ less C x z := by
  have hg (v : Fin 3 → NaturalNumbers.code.{0}.domain) :
      transitivity.Realize NaturalNumbers.code v := by
    simp only [transitivity, both, neg, FormulaTree.Realize, lessAt_realize]
    intro h
    have hh : NaturalNumbers.structureEquiv.symm (v 0) < NaturalNumbers.structureEquiv.symm (v 1) ∧
        NaturalNumbers.structureEquiv.symm (v 1) < NaturalNumbers.structureEquiv.symm (v 2) := by tauto
    exact Nat.lt_trans hh.1 hh.2
  have ht := BooleanNaturalTheory.transfer_universal hf transitivity hg ![x, y, z]
    (by intro i; fin_cases i; exact hx; exact hy; exact hz)
  have he : formulaTruth C transitivity ![x, y, z] =
      imp (less C x y ⊓ less C y z) (less C x z) := by
    simp only [transitivity, formulaTruth, both_truth, lessAt_truth,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    rfl
  rw [he] at ht
  exact (le_inf ht (le_inf hxy hyz)).trans bv_imp_elim

def trichotomy : FormulaTree :=
  either (lessAt (0 : Fin 2) 1) (either (lessAt (1 : Fin 2) 0) (equalityAt (0 : Fin 2) 1))

theorem less_trichotomy {C : Code β} {f : bSet β} {Γ : β}
    (hf : Γ ≤ ElementaryMapValues.value canonical C f) (x y : bSet β)
    (hx : Γ ≤ x ∈ᴮ C.domain) (hy : Γ ≤ y ∈ᴮ C.domain) :
    Γ ≤ less C x y ⊔ (less C y x ⊔ (x =ᴮ y)) := by
  have hg (v : Fin 2 → NaturalNumbers.code.{0}.domain) :
      trichotomy.Realize NaturalNumbers.code v := by
    simp only [trichotomy, either, neg, FormulaTree.Realize, lessAt_realize, equalityAt_realize]
    intro hn hrev
    apply NaturalNumbers.structureEquiv.symm.injective
    exact Nat.le_antisymm (Nat.le_of_not_gt hrev) (Nat.le_of_not_gt hn)
  have ht := BooleanNaturalTheory.transfer_universal hf trichotomy hg ![x, y]
    (by intro i; fin_cases i; exact hx; exact hy)
  have he : formulaTruth C trichotomy ![x, y] =
      less C x y ⊔ (less C y x ⊔ formulaTruth C (equalityAt (0 : Fin 2) 1) ![x, y]) := by
    simp only [trichotomy, either, neg, formulaTruth, imp, sup_bot_eq, compl_compl,
      lessAt_truth, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [he] at ht
  exact ht.trans (sup_le_sup_left (sup_le_sup_left (equalityAt_le C (0 : Fin 2) 1 ![x, y]) _) _)

end Scotts.Forcing.BooleanOrderLaws
end Mod_Scotts_Forcing_BooleanOrderLaws

section Mod_Scotts_Cohen_RelativeMemberSupport
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Relative supports for members of small invariant families

Local membership on a collapse condition is sufficient for an actual
ground-omega-one orbit cover. Patching the names by the empty set outside
that condition turns the local assertion into top-valued membership, without
changing the name on the retained condition. The group throughout is the
full relative automorphism group of the product.
-/

open Fol bSet collapse_algebra
open scoped Flypitch

namespace Scotts.Cohen.RelativeMemberSupport

open Scotts.Forcing ProductRelativeAutomorphisms ProductRelativeOrbit Expanded
open CollapseCohenOrbitCover

variable {I ι : Type}

local instance relativeMemberSupportTopology :
    TopologicalSpace (CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals) :=
  Flypitch.collapseSpace CollapseCohen.GroundOmegaOne CollapseCohen.GroundReals

private noncomputable def patchEmpty (a : 𝔹_collapse.{0})
    (x : bSet (CollapseCohen.Algebra I)) : bSet (CollapseCohen.Algebra I) :=
  two_term_mixture (CollapseCohen.collapseEmbedding I a)
    (CollapseCohen.collapseEmbedding I a)ᶜ inf_compl_eq_bot x ∅

private theorem patch_left (a : 𝔹_collapse.{0}) (x : bSet (CollapseCohen.Algebra I)) :
    CollapseCohen.collapseEmbedding I a ≤ patchEmpty a x =ᴮ x :=
  (mixing_lemma_two_term _ _ inf_compl_eq_bot x ∅).1

private theorem patch_right (a : 𝔹_collapse.{0}) (x : bSet (CollapseCohen.Algebra I)) :
    (CollapseCohen.collapseEmbedding I a)ᶜ ≤
      patchEmpty a x =ᴮ (∅ : bSet (CollapseCohen.Algebra I)) :=
  (mixing_lemma_two_term _ _ inf_compl_eq_bot x ∅).2

private theorem mapped_patch_left (a : 𝔹_collapse.{0})
    (σ : RelativeGroup I) (x : bSet (CollapseCohen.Algebra I)) :
    CollapseCohen.collapseEmbedding I a ≤
      mapName σ.val (patchEmpty a x) =ᴮ mapName σ.val x := by
  rw [mapName_bv_eq, ← σ.property a]
  exact σ.val.monotone (patch_left a x)

private theorem mapped_patch_right (a : 𝔹_collapse.{0})
    (σ : RelativeGroup I) (x : bSet (CollapseCohen.Algebra I)) :
    (CollapseCohen.collapseEmbedding I a)ᶜ ≤
      mapName σ.val (patchEmpty a x) =ᴮ (∅ : bSet (CollapseCohen.Algebra I)) := by
  rw [← mapName_empty σ.val, mapName_bv_eq]
  have hc : σ.val (CollapseCohen.collapseEmbedding I a)ᶜ =
      (CollapseCohen.collapseEmbedding I a)ᶜ := by
    rw [map_compl', σ.property a]
  rw [← hc]
  exact σ.val.monotone (patch_right a x)

/-- Local orbit membership in an actual small family gives an actual
collapse-valued omega-one orbit cover on the same retained condition. -/
theorem exists_omegaOne_cover_below_of_orbit_members [Infinite I]
    (hI : Cardinal.mk I ≤ Cardinal.continuum) (hι : Cardinal.mk ι ≤ Cardinal.continuum)
    (e : ι → bSet (CollapseCohen.Algebra I)) (x : bSet (CollapseCohen.Algebra I))
    (a : 𝔹_collapse.{0})
    (hx : ∀ σ : RelativeGroup I,
      CollapseCohen.collapseEmbedding I a ≤ mapName σ.val x ∈ᴮ familyName e) :
    ∃ ρ : CollapseCohen.GroundOmegaOne → RelativeGroup I, ∀ σ : RelativeGroup I,
      a ≤ ⨆ i, orbitEq (CollapseCohen.collapseEmbedding I) x σ (ρ i) := by
  let y := patchEmpty a x
  let f : Option ι → bSet (CollapseCohen.Algebra I) :=
    fun i => i.elim ∅ (fun j => patchEmpty a (e j))
  have hf : Cardinal.mk (Option ι) ≤ Cardinal.continuum := by
    rw [Cardinal.mk_option]
    exact (add_le_add hι (Cardinal.one_le_aleph0.trans Cardinal.aleph0_le_continuum)).trans_eq
      Cardinal.continuum_add_self
  have hy : ∀ σ : RelativeGroup I,
      (⊤ : CollapseCohen.Algebra I) ≤ mapName σ.val y ∈ᴮ familyName f := by
    intro σ
    rw [← sup_compl_eq_top (x := CollapseCohen.collapseEmbedding I a)]
    apply sup_le
    · have hm : CollapseCohen.collapseEmbedding I a ≤ mapName σ.val y ∈ᴮ familyName e :=
        mem_congr (bv_symm (mapped_patch_left a σ x)) bv_refl (hx σ)
      rw [mem_familyName] at hm ⊢
      calc
        CollapseCohen.collapseEmbedding I a ≤ CollapseCohen.collapseEmbedding I a ⊓
            (⨆ i, mapName σ.val y =ᴮ e i) := le_inf le_rfl hm
        _ = ⨆ i, CollapseCohen.collapseEmbedding I a ⊓ (mapName σ.val y =ᴮ e i) :=
          inf_iSup_eq _ _
        _ ≤ _ := iSup_le (fun i => le_iSup_of_le (some i)
          (bv_trans inf_le_right (inf_le_left.trans (bv_symm (patch_left a (e i))))))
    · rw [mem_familyName]
      exact le_iSup_of_le none (mapped_patch_right a σ x)
  obtain ⟨ρ, hρ⟩ := exists_omegaOne_cover_of_orbit_members hI hf f y hy
  refine ⟨ρ, fun σ => ?_⟩
  calc
    a = a ⊓ (⨆ i, orbitEq (CollapseCohen.collapseEmbedding I) y σ (ρ i)) := by
      rw [hρ σ, inf_top_eq]
    _ = ⨆ i, a ⊓ orbitEq (CollapseCohen.collapseEmbedding I) y σ (ρ i) := inf_iSup_eq _ _
    _ ≤ _ := by
      apply iSup_le
      intro i
      apply le_iSup_of_le i
      apply (le_orbitEq_iff _ _ _ _ _).mpr
      rw [map_inf]
      exact bv_trans (bv_symm (inf_le_left.trans (mapped_patch_left a σ x)))
        (bv_trans (inf_le_right.trans
          (embed_interior_le (CollapseCohen.collapseEmbedding I) _))
          (inf_le_left.trans (mapped_patch_left a (ρ i) x)))

/-- Local invariance, an actual enumeration, and membership provide the cover;
neither the family nor its members need have bounded rank. -/
theorem exists_omegaOne_cover_below [Infinite I]
    (hI : Cardinal.mk I ≤ Cardinal.continuum) (hι : Cardinal.mk ι ≤ Cardinal.continuum)
    (e : ι → bSet (CollapseCohen.Algebra I)) (A x : bSet (CollapseCohen.Algebra I))
    (a : 𝔹_collapse.{0})
    (he : CollapseCohen.collapseEmbedding I a ≤ A =ᴮ familyName e)
    (hA : ∀ σ : RelativeGroup I,
      CollapseCohen.collapseEmbedding I a ≤ mapName σ.val A =ᴮ A)
    (hx : CollapseCohen.collapseEmbedding I a ≤ x ∈ᴮ A) :
    ∃ ρ : CollapseCohen.GroundOmegaOne → RelativeGroup I, ∀ σ : RelativeGroup I,
      a ≤ ⨆ i, orbitEq (CollapseCohen.collapseEmbedding I) x σ (ρ i) := by
  apply exists_omegaOne_cover_below_of_orbit_members hI hι e x a
  intro σ
  have hm : CollapseCohen.collapseEmbedding I a ≤ mapName σ.val x ∈ᴮ mapName σ.val A := by
    rw [mapName_mem, ← σ.property a]
    exact σ.val.monotone hx
  exact subst_congr_mem_right' he (subst_congr_mem_right' (hA σ) hm)

/-- Every positive collapse condition carrying local orbit membership has a
positive subcondition with a ground countable-coordinate support. -/
theorem exists_local_support_of_orbit_members [Uncountable I]
    (hI : Cardinal.mk I ≤ Cardinal.continuum) (hι : Cardinal.mk ι ≤ Cardinal.continuum)
    (e : ι → bSet (CollapseCohen.Algebra I)) (x : bSet (CollapseCohen.Algebra I))
    (a : 𝔹_collapse.{0}) (ha : ⊥ < a)
    (hx : ∀ σ : RelativeGroup I,
      CollapseCohen.collapseEmbedding I a ≤ mapName σ.val x ∈ᴮ familyName e) :
    ∃ d : 𝔹_collapse.{0}, ⊥ < d ∧ d ≤ a ∧
      ∃ S : Set I, S.Countable ∧ ∀ v : RelativeGroup I,
        (∀ b : coordinateFactor S,
          v.val (CollapseCohen.cohenEmbedding I b.val) =
            CollapseCohen.cohenEmbedding I b.val) →
        d ≤ orbitEq (CollapseCohen.collapseEmbedding I) x v 1 := by
  obtain ⟨ρ, hρ⟩ := exists_omegaOne_cover_below_of_orbit_members hI hι e x a hx
  exact RelativeSmallIndex.exists_local_countable_support hI x a ha ρ hρ

/-- An arbitrary-rank member of a locally invariant enumerated small family
has countable relative support on a positive subcondition. -/
theorem exists_local_support_of_invariant_family [Uncountable I]
    (hI : Cardinal.mk I ≤ Cardinal.continuum) (hι : Cardinal.mk ι ≤ Cardinal.continuum)
    (e : ι → bSet (CollapseCohen.Algebra I)) (A x : bSet (CollapseCohen.Algebra I))
    (a : 𝔹_collapse.{0}) (ha : ⊥ < a)
    (he : CollapseCohen.collapseEmbedding I a ≤ A =ᴮ familyName e)
    (hA : ∀ σ : RelativeGroup I,
      CollapseCohen.collapseEmbedding I a ≤ mapName σ.val A =ᴮ A)
    (hx : CollapseCohen.collapseEmbedding I a ≤ x ∈ᴮ A) :
    ∃ d : 𝔹_collapse.{0}, ⊥ < d ∧ d ≤ a ∧
      ∃ S : Set I, S.Countable ∧ ∀ v : RelativeGroup I,
        (∀ b : coordinateFactor S,
          v.val (CollapseCohen.cohenEmbedding I b.val) =
            CollapseCohen.cohenEmbedding I b.val) →
        d ≤ orbitEq (CollapseCohen.collapseEmbedding I) x v 1 := by
  obtain ⟨ρ, hρ⟩ := exists_omegaOne_cover_below hI hι e A x a he hA hx
  exact RelativeSmallIndex.exists_local_countable_support hI x a ha ρ hρ

/-- The supported regions are dense below the given collapse condition.
This is a local support statement, not a global choice of one ground support. -/
theorem invariant_family_member_support_dense [Uncountable I]
    (hI : Cardinal.mk I ≤ Cardinal.continuum) (hι : Cardinal.mk ι ≤ Cardinal.continuum)
    (e : ι → bSet (CollapseCohen.Algebra I)) (A x : bSet (CollapseCohen.Algebra I))
    (a : 𝔹_collapse.{0})
    (he : CollapseCohen.collapseEmbedding I a ≤ A =ᴮ familyName e)
    (hA : ∀ σ : RelativeGroup I,
      CollapseCohen.collapseEmbedding I a ≤ mapName σ.val A =ᴮ A)
    (hx : CollapseCohen.collapseEmbedding I a ≤ x ∈ᴮ A) :
    ∀ b : 𝔹_collapse.{0}, ⊥ < b → b ≤ a →
      ∃ d : 𝔹_collapse.{0}, ⊥ < d ∧ d ≤ b ∧
        ∃ S : Set I, S.Countable ∧ ∀ v : RelativeGroup I,
          (∀ c : coordinateFactor S,
            v.val (CollapseCohen.cohenEmbedding I c.val) =
              CollapseCohen.cohenEmbedding I c.val) →
          d ≤ orbitEq (CollapseCohen.collapseEmbedding I) x v 1 := by
  obtain ⟨ρ, hρ⟩ := exists_omegaOne_cover_below hI hι e A x a he hA hx
  intro b hb hba
  exact RelativeSmallIndex.exists_local_countable_support hI x b hb ρ
    (fun σ => hba.trans (hρ σ))

/-- Actual unique definition and internal injection formulas suffice. The
finite ground parameters may have arbitrary rank, and all hypotheses may hold
only on the retained collapse condition. -/
theorem check_defined_small_member_support [Uncountable I] {n : ℕ}
    (hI : Cardinal.mk I ≤ Cardinal.continuum)
    (c : PSet) (hc : Cardinal.mk c.Type ≤ Cardinal.continuum)
    (φ : Erdos501.FOL.L.BoundedFormula Empty (n + 1)) (p : Fin n → PSet)
    (A x : bSet (CollapseCohen.Algebra I)) (a : 𝔹_collapse.{0}) (ha : ⊥ < a)
    (hdef : CollapseCohen.collapseEmbedding I a ≤
      Expanded.uniqueDefinitionValue (Erdos501.FOL.tr φ)
        (Erdos501.FOL.dvecOfCtx (fun i => (check (p i) : bSet (CollapseCohen.Algebra I)))) A)
    (hsmall : CollapseCohen.collapseEmbedding I a ≤
      boolean_realize_bounded_formula (S := V (CollapseCohen.Algebra I))
        (.cons (check c) (.cons A .nil)) injects_into_f .nil)
    (hx : CollapseCohen.collapseEmbedding I a ≤ x ∈ᴮ A) :
    ∃ d : 𝔹_collapse.{0}, ⊥ < d ∧ d ≤ a ∧
      ∃ S : Set I, S.Countable ∧ ∀ v : RelativeGroup I,
        (∀ b : coordinateFactor S,
          v.val (CollapseCohen.cohenEmbedding I b.val) =
            CollapseCohen.cohenEmbedding I b.val) →
        d ≤ orbitEq (CollapseCohen.collapseEmbedding I) x v 1 := by
  obtain ⟨e, he⟩ := DefinableSmallFamilies.exists_familyName_of_injection_formula c A x hsmall hx
  apply exists_local_support_of_invariant_family hI hc e A x a ha he _ hx
  intro σ
  exact Expanded.translated_unique_check_fixed σ.val φ p A (σ.property a) hdef

end Scotts.Cohen.RelativeMemberSupport
end Mod_Scotts_Cohen_RelativeMemberSupport

section Mod_Scotts_Cohen_CollapseCohenCH
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! The actual collapse-Cohen product forces the original CH, existence and
uniqueness clauses without ambient CH. The no-OD clause remains separate:
the final reduction below explicitly requires its proof in this product. -/

open Fol bSet Lattice Erdos501.FOL
open scoped Flypitch

namespace Scotts.Cohen.CollapseCohenCH

open Scotts.Forcing Scotts.FOL.ScottStatement CollapseCohen

variable {I : Type} [Infinite I]

set_option backward.isDefEq.respectTransparency false

theorem omegaOne (hI : Cardinal.mk I ≤ Cardinal.continuum) :
    (⊤ : CollapseCohen.Algebra I) ≤ CardinalityPredicates.omegaOneValue
      (check (PSet.card_ex (Cardinal.aleph 1))) :=
  InternalRealUncountability.omegaOneValue_of_real_bound
    (CollapseCohenCatalogueBounds.reals_inject_ground_aleph_one hI)

theorem forces_chSentence (hI : Cardinal.mk I ≤ Cardinal.continuum) :
    ⊤ ⊩[V (CollapseCohen.Algebra I)] tr chSentence := by
  change (⊤ : CollapseCohen.Algebra I) ≤ boolean_realize_bounded_formula (S := V (CollapseCohen.Algebra I))
    (dvecOfCtx ![]) (tr (Scotts.FOL.Composition.predicateF
      Scotts.FOL.SetCardinality.sizeAlephOneFormula ![powT omT] 0)) .nil
  rw [BooleanComposition.predicateF_one_realize]
  change (⊤ : CollapseCohen.Algebra I) ≤ boolean_realize_bounded_formula (S := V (CollapseCohen.Algebra I))
    (.cons (bv_powerset omega) .nil) (tr Scotts.FOL.SetCardinality.sizeAlephOneFormula) .nil
  rw [CardinalityPredicates.sizeAlephOneFormula_realize]
  exact le_iSup_of_le (check (PSet.card_ex (Cardinal.aleph 1)))
    (le_inf (omegaOne hI) (SchroederBernstein.exists_bijection
      (CollapseCohenCatalogueBounds.reals_inject_ground_aleph_one hI)
      InternalCH.ground_aleph_one_injects_reals))

theorem forces_existsSentence (hI : Cardinal.mk I ≤ Cardinal.continuum) :
    ⊤ ⊩[V (CollapseCohen.Algebra I)] tr existsSentence :=
  InternalCHExistence.forces_existsSentence (omegaOne hI)
    (CollapseCohenCatalogueBounds.reals_inject_ground_aleph_one hI)

theorem forces_uniquenessSentence (hI : Cardinal.mk I ≤ Cardinal.continuum) :
    ⊤ ⊩[V (CollapseCohen.Algebra I)] tr uniquenessSentence :=
  InternalUniqueness.forces_uniquenessSentence_of_omegaOne (omegaOne hI)

/-- This is a reduction of the original target, not the completed no-OD proof.
The hypothesis is its literal fully quantified sentence in this product. -/
theorem forces_scottCH_of_noOD (hI : Cardinal.mk I ≤ Cardinal.continuum)
    (hnoOD : ⊤ ⊩[V (CollapseCohen.Algebra I)] tr noODSentence) :
    ⊤ ⊩[V (CollapseCohen.Algebra I)] tr scottCHSentence := by
  change (⊤ : CollapseCohen.Algebra I) ≤ boolean_realize_bounded_formula (S := V (CollapseCohen.Algebra I)) .nil
    (tr scottCHSentence) .nil
  simp only [scottCHSentence, scottSentence, tr_inf, boolean_realize_bounded_formula_and]
  exact le_inf (forces_chSentence hI)
    (le_inf (forces_existsSentence hI) (le_inf (forces_uniquenessSentence hI) hnoOD))

theorem isSatisfiable_scottCH_of_noOD (hI : Cardinal.mk I ≤ Cardinal.continuum)
    (hnoOD : ⊤ ⊩[V (CollapseCohen.Algebra I)] tr noODSentence) :
    (Erdos501.FOL.ZFC ∪ {scottCHSentence}).IsSatisfiable :=
  Scotts.FOL.isSatisfiable_of_forces (forces_scottCH_of_noOD hI hnoOD)

end Scotts.Cohen.CollapseCohenCH
end Mod_Scotts_Cohen_CollapseCohenCH

section Mod_Scotts_Forcing_BooleanFinalCoverObstruction
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! A countable proper-final-segment cover of the actual nonstandard
power-of-two positions contradicts the original internal saturation formula.
Both the cover selection and the arithmetic contradiction use actual names. -/

namespace Scotts.Forcing

open bSet Lattice BooleanArithmeticTruth BooleanOrderTypes ElementaryMapExtraction
open scoped Flypitch

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

theorem no_countable_proper_final_cover {C : Code β} {f : bSet β} {Γ : β}
    (hf : Γ ≤ ElementaryMapValues.value canonical C f)
    (hsat : Γ ≤ ArithmeticRowValues.saturated C) {K : Type*} [Countable K]
    (F : K → bSet β → β) (hF : ∀ k, B_ext (F k))
    (hproper : ∀ k, Γ ≤ ⨆ c : bSet β,
      BooleanPowerTwoPositions.position C (naturalImage C f hf) c ⊓ (F k c)ᶜ)
    (hcover : ∀ d, Γ ⊓ BooleanPowerTwoPositions.position C (naturalImage C f hf) d ≤ ⨆ k, F k d)
    (hfinal : ∀ k c d,
      (Γ ⊓ BooleanPowerTwoPositions.position C (naturalImage C f hf) c) ⊓
        (BooleanPowerTwoPositions.position C (naturalImage C f hf) d ⊓ F k d) ≤
      less C c d ⊔ F k c) :
    Γ ≤ ⊥ := by
  obtain ⟨c, hc, hco⟩ := coinitial_of_proper_final_cover Γ
    (BooleanPowerTwoPositions.position C (naturalImage C f hf)) F (less C)
    (BooleanPowerTwoPositions.position_ext C (naturalImage C f hf)) hF hproper hcover hfinal
  exact BooleanPowerTwoPositions.no_countable_coinitial_family hf hsat c hc hco

end Scotts.Forcing
end Mod_Scotts_Forcing_BooleanFinalCoverObstruction

section Mod_Scotts_Forcing_BooleanInitialBounds
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Saturation overspill for actual arithmetic initial-agreement formulas.
The finite witnesses use the verified standard-initial-segment theorem. -/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.BooleanInitialBounds

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open BooleanArithmeticTruth BooleanArithmeticCongruence BooleanOrderTypes
open BooleanNonstandardCoinitiality BooleanPowerTwoPositions BooleanStandardInitialSegments
open ElementaryMapExtraction Scotts.Arithmetic.SyntaxTrees

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

theorem bounded_of_standard {C : Code β} {f : bSet β} {Γ : β}
    (hf : Γ ≤ ElementaryMapValues.value canonical C f)
    (P : bSet β → β) (hP : B_ext P) (n : ℕ)
    (hs : ∀ k : Fin n, Γ ≤ P (naturalImage C f hf k.val)) :
    Γ ≤ ⨅ x : bSet β, imp ((x ∈ᴮ C.domain) ⊓ less C x (naturalImage C f hf n)) (P x) := by
  apply le_iInf
  intro x
  rw [← deduction]
  let Δ := Γ ⊓ ((x ∈ᴮ C.domain) ⊓ less C x (naturalImage C f hf n))
  have he := below_naturalImage_of_le hf (show Δ ≤ Γ from inf_le_left) n x
    (inf_le_right.trans inf_le_left) (inf_le_right.trans inf_le_right)
  apply (le_inf le_rfl he).trans
  rw [inf_iSup_eq]
  apply iSup_le
  intro k
  exact bv_rw' inf_le_right (h_congr := hP)
    (H_new := (inf_le_left.trans inf_le_left).trans (hs k))

/-- Skip the penultimate entry, retaining the final variable. -/
def skip {n : ℕ} : Fin (n + 1) → Fin (n + 2) :=
  Fin.snoc (fun i : Fin n => i.castSucc.castSucc) (Fin.last (n + 1))

theorem snoc_skip {α : Type*} {n : ℕ} (v : Fin n → α) (a x : α) :
    Fin.snoc (Fin.snoc v a) x ∘ skip = Fin.snoc v x := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [skip]
  · simp [skip]

def upperBound (n : ℕ) (p : FormulaTree) : FormulaTree :=
  .all (.imp (lessAt (Fin.last (n + 1)) (Fin.last n).castSucc)
    (BooleanSyntaxReindexing.formula (skip (n := n)) p))

theorem upperBound_truth (C : Code β) {n : ℕ} (p : FormulaTree)
    (v : Fin n → bSet β) (H : bSet β) :
    formulaTruth C (upperBound n p) (Fin.snoc v H) =
      ⨅ t : bSet β, imp (t ∈ᴮ C.domain)
        (imp (less C t H) (formulaTruth C p (Fin.snoc v t))) := by
  simp only [upperBound, formulaTruth, lessAt_truth, Fin.snoc_last, Fin.snoc_castSucc,
    BooleanSyntaxReindexing.formula_truth, snoc_skip]

def boundConstraint (n : ℕ) (p : FormulaTree) : FormulaTree :=
  both (powerAt (Fin.last (n + 1)))
    (both (lessAt (Fin.last n).castSucc (Fin.last (n + 1)))
      (BooleanSyntaxReindexing.formula (skip (n := n)) (upperBound n p)))

theorem boundConstraint_truth (C : Code β) {n : ℕ} (p : FormulaTree)
    (v : Fin n → bSet β) (a H : bSet β) :
    formulaTruth C (boundConstraint n p) (Fin.snoc (Fin.snoc v a) H) =
      power C H ⊓ (less C a H ⊓
        ⨅ t : bSet β, imp (t ∈ᴮ C.domain)
          (imp (less C t H) (formulaTruth C p (Fin.snoc v t)))) := by
  simp only [boundConstraint, both_truth, powerAt_truth, lessAt_truth,
    Fin.snoc_last, Fin.snoc_castSucc, BooleanSyntaxReindexing.formula_truth,
    snoc_skip, upperBound_truth]

/-- A genuine arithmetic formula true at every standard natural holds below
some nonstandard power-of-two bound, with its mixed parameters unchanged. -/
theorem exists_initial_bound {C : Code β} {f : bSet β} {Γ : β}
    (hf : Γ ≤ ElementaryMapValues.value canonical C f)
    (hsat : Γ ≤ ArithmeticRowValues.saturated C) {n : ℕ}
    (p : FormulaTree) (v : Fin n → bSet β) (hv : ∀ i, Γ ≤ v i ∈ᴮ C.domain)
    (hs : ∀ k, Γ ≤ formulaTruth C p (Fin.snoc v (naturalImage C f hf k))) :
    ∃ H : bSet β, Γ ≤ position C (naturalImage C f hf) H ∧
      ∀ t : bSet β, Γ ⊓ ((t ∈ᴮ C.domain) ⊓ less C t H) ≤
        formulaTruth C p (Fin.snoc v t) := by
  let e := naturalImage C f hf
  have hparams (i : ℕ) (j : Fin (n + 1)) : Γ ≤ (Fin.snoc (α := fun _ => bSet β) v (e i) j) ∈ᴮ C.domain := by
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simpa only [Fin.snoc_last] using naturalImage_mem C f hf i
    · simpa only [Fin.snoc_castSucc] using hv k
  have hfin (k : ℕ) : ∃ x : bSet β, Γ ≤ x ∈ᴮ C.domain ∧
      ∀ i ≤ k, Γ ⊓ formulaTruth C (boundConstraint n p) (Fin.snoc (Fin.snoc v (e i)) x) = Γ ⊓ ⊤ := by
    refine ⟨e (2 ^ (k + 1)), naturalImage_mem C f hf _, ?_⟩
    intro i hi
    rw [boundConstraint_truth, inf_top_eq]
    apply inf_eq_left.mpr
    apply le_inf (naturalImage_power hf _ ⟨k + 1, rfl⟩)
    apply le_inf (naturalImage_less hf _ _
      ((Nat.lt_succ_of_le hi).trans (Nat.lt_two_pow_self : k + 1 < 2 ^ (k + 1))))
    have hb := bounded_of_standard hf (fun t => formulaTruth C p (Fin.snoc v t))
      (formula_last_ext C p v) (2 ^ (k + 1)) (fun j => hs j.val)
    apply le_iInf
    intro t
    have hb' := hb.trans (iInf_le _ t)
    simpa only [imp, compl_inf, sup_assoc] using hb'
  obtain ⟨H, hH, hr⟩ := SignedSaturation.realize_signed_witnesses C (fun _ => n + 1)
    (fun _ => boundConstraint n p) (fun i => Fin.snoc v (e i)) (fun _ => ⊤) hsat hparams hfin
  have hh (i : ℕ) : Γ ≤ power C H ⊓ (less C (e i) H ⊓
      ⨅ t : bSet β, imp (t ∈ᴮ C.domain) (imp (less C t H) (formulaTruth C p (Fin.snoc v t)))) := by
    have h := hr i
    rw [boundConstraint_truth, inf_top_eq] at h
    exact inf_eq_left.mp h
  refine ⟨H, le_inf hH (le_inf ((hh 0).trans inf_le_left)
    (le_iInf (fun i => (hh i).trans (inf_le_right.trans inf_le_left)))), ?_⟩
  intro t
  have ht := (hh 0).trans (inf_le_right.trans (inf_le_right.trans (iInf_le _ t)))
  exact (le_inf
    ((le_inf (inf_le_left.trans ht) (inf_le_right.trans inf_le_left)).trans bv_imp_elim)
    (inf_le_right.trans inf_le_right)).trans bv_imp_elim

end Scotts.Forcing.BooleanInitialBounds
end Mod_Scotts_Forcing_BooleanInitialBounds

section Mod_Scotts_Forcing_BooleanStandardTruth
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Exact, locally restricted arithmetic truth on the standard image. -/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.BooleanStandardTruth

set_option backward.isDefEq.respectTransparency false

open BooleanArithmeticTruth BooleanArithmeticCongruence BooleanOrderTypes
open BooleanPowerTwoPositions ElementaryMapExtraction Scotts.Arithmetic.SyntaxTrees Scotts.Arithmetic

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

theorem naturalImages_value {C : Code β} {f : bSet β} {Γ : β}
    (hf : Γ ≤ ElementaryMapValues.value canonical C f) {n : ℕ}
    (p : FormulaTree) (a : Fin n → ℕ) :
    Γ ⊓ formulaTruth C p (naturalImage C f hf ∘ a) =
      Γ ⊓ ArithmeticCheckSets.truth
        (p.Realize NaturalNumbers.code.{0} (fun i => NaturalNumbers.structureEquiv (a i))) := by
  have ht := BooleanNaturalTheory.canonical_tree (β := β) p (fun i => NaturalNumbers.structureEquiv (a i))
  have he := formula_congr (canonical : Code β) p (ArithmeticOperations.numeral ∘ a)
    (fun i => ArithmeticCheckSets.name (NaturalNumbers.structureEquiv (a i)).val)
    (Γ := (⊤ : β)) (fun i => ArithmeticTermCertificates.numeral_name (a i))
  simp only [top_inf_eq] at he
  have hmap := tuples_preserved hf p (ArithmeticOperations.numeral ∘ a) (naturalImage C f hf ∘ a)
    (fun i => le_top.trans (ArithmeticOperations.numeral_mem_omega (a i)))
    (fun i => naturalImage_mem C f hf (a i)) (fun i => naturalImage_pair C f hf (a i))
  exact hmap.symm.trans (congrArg (Γ ⊓ ·) (he.trans ht))

theorem naturalImage_power_value {C : Code β} {f : bSet β} {Γ : β}
    (hf : Γ ≤ ElementaryMapValues.value canonical C f) (k : ℕ) :
    Γ ⊓ power C (naturalImage C f hf k) =
      Γ ⊓ ArithmeticCheckSets.truth (∃ n : ℕ, k = 2 ^ n) := by
  have h := naturalImages_value hf powerTree ![k]
  have hr := powerTree_nat k
  have h₁ : naturalImage C f hf ∘ ![k] = ![naturalImage C f hf k] := by
    funext i; fin_cases i; rfl
  have h₂ : (fun i : Fin 1 => NaturalNumbers.structureEquiv (![k] i)) =
      ![NaturalNumbers.structureEquiv k] := by funext i; fin_cases i; rfl
  rw [h₁, h₂] at h
  exact h.trans (congrArg (fun p => Γ ⊓ ArithmeticCheckSets.truth p) (propext hr))

theorem naturalImage_less_value {C : Code β} {f : bSet β} {Γ : β}
    (hf : Γ ≤ ElementaryMapValues.value canonical C f) (m n : ℕ) :
    Γ ⊓ less C (naturalImage C f hf m) (naturalImage C f hf n) =
      Γ ⊓ ArithmeticCheckSets.truth (m < n) := by
  have h := naturalImages_value hf (lessAt (0 : Fin 2) 1) ![m, n]
  have hr := lessAt_realize (0 : Fin 2) 1
    (![NaturalNumbers.structureEquiv m, NaturalNumbers.structureEquiv n])
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    FirstOrder.Language.Equiv.symm_apply_apply] at hr
  have h₁ : naturalImage C f hf ∘ ![m, n] = ![naturalImage C f hf m, naturalImage C f hf n] := by
    funext i; fin_cases i <;> rfl
  have h₂ : (fun i : Fin 2 => NaturalNumbers.structureEquiv (![m, n] i)) =
      ![NaturalNumbers.structureEquiv m, NaturalNumbers.structureEquiv n] := by
    funext i; fin_cases i <;> rfl
  rw [h₁, h₂] at h
  exact h.trans (congrArg (fun p => Γ ⊓ ArithmeticCheckSets.truth p) (propext hr))

end Scotts.Forcing.BooleanStandardTruth
end Mod_Scotts_Forcing_BooleanStandardTruth

section Mod_Scotts_Cohen_ProductMemberDefinitions
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Actual member definitions from supported product filters

The parameter is the actual filter on the entire collapse algebra together
with a ground countable Cohen factor. It is explicitly retained throughout;
it is not asserted to be a real. The auxiliary Boolean join below records
these definitions and does not assert ordinary real-and-ground hereditary
membership.
-/

open Fol bSet collapse_algebra
open scoped Flypitch

namespace Scotts.Cohen.ProductMemberDefinitions

open Scotts.Forcing ProductRelativeAutomorphisms ProductRelativeOrbit Expanded
open GroundStructure ProductSupportDefinitions CollapseCohenOrbitCover

variable {I ι : Type}

local instance productMemberDefinitionsTopology :
    TopologicalSpace (CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals) :=
  Flypitch.collapseSpace CollapseCohen.GroundOmegaOne CollapseCohen.GroundReals

/-- A Boolean join of actual pure definitions from supported filters.
The argument of `pureGroundRealValue` here is a set parameter, with no
realhood claim: it contains the left generic as well as right-factor data. -/
noncomputable def definitionValue (x : bSet (CollapseCohen.Algebra I)) :
    CollapseCohen.Algebra I :=
  ⨆ S : {S : Set I // S.Countable}, pureGroundRealValue (supportFilter S.val) x

theorem definitionValue_ext :
    B_ext (definitionValue : bSet (CollapseCohen.Algebra I) → CollapseCohen.Algebra I) :=
  B_ext_iSup (h := fun S => pureGroundRealValue_ext (supportFilter S.val))

theorem filter_definition_le (S : Set I) (hS : S.Countable)
    (x : bSet (CollapseCohen.Algebra I)) :
    pureGroundRealValue (supportFilter S) x ≤ definitionValue x :=
  le_iSup_of_le ⟨S, hS⟩ le_rfl

/-- This form accepts arbitrary product conditions, so future local
normalizations can reuse it without converting the condition to a left cut. -/
theorem definitionValue_of_local_filter_definitions
    (x : bSet (CollapseCohen.Algebra I)) (Γ : CollapseCohen.Algebra I)
    (h : ∀ Λ : CollapseCohen.Algebra I, ⊥ < Λ → Λ ≤ Γ →
      ∃ Δ : CollapseCohen.Algebra I, ⊥ < Δ ∧ Δ ≤ Λ ∧
        ∃ S : Set I, S.Countable ∧ Δ ≤ pureGroundRealValue (supportFilter S) x) :
    Γ ≤ definitionValue x := by
  apply FiniteCheck.le_of_locally_le
  intro Λ hΛ hΛΓ
  obtain ⟨Δ, hΔ, hΔΛ, S, hS, hx⟩ := h Λ hΛ hΛΓ
  exact ⟨Δ, hΔ, hΔΛ, hx.trans (filter_definition_le S hS x)⟩

/-- The relative support theorem supplies an actual definition on exactly
the retained left condition, using the explicitly named supported filter. -/
theorem local_support_le_definitionValue (S : Set I) (hS : S.Countable)
    (x : bSet (CollapseCohen.Algebra I)) (d : 𝔹_collapse.{0})
    (hx : ∀ σ : RelativeGroup I,
      (∀ b : coordinateFactor S,
        σ.val (CollapseCohen.cohenEmbedding I b.val) = CollapseCohen.cohenEmbedding I b.val) →
        d ≤ orbitEq (CollapseCohen.collapseEmbedding I) x σ 1) :
    CollapseCohen.collapseEmbedding I d ≤ definitionValue x :=
  (local_support_pureGroundRealValue S x d hx).trans (filter_definition_le S hS x)

/-- Dense support on left conditions suffices for the Boolean join of
definitions on their full retained region; no common ground support is chosen. -/
theorem definitionValue_of_dense_support
    (x : bSet (CollapseCohen.Algebra I)) (a : 𝔹_collapse.{0})
    (h : ∀ b : 𝔹_collapse.{0}, ⊥ < b → b ≤ a →
      ∃ d : 𝔹_collapse.{0}, ⊥ < d ∧ d ≤ b ∧
        ∃ S : Set I, S.Countable ∧ ∀ v : RelativeGroup I,
          (∀ c : coordinateFactor S,
            v.val (CollapseCohen.cohenEmbedding I c.val) =
              CollapseCohen.cohenEmbedding I c.val) →
          d ≤ orbitEq (CollapseCohen.collapseEmbedding I) x v 1) :
    CollapseCohen.collapseEmbedding I a ≤ definitionValue x := by
  apply (le_interior_iff (CollapseCohen.collapseEmbedding I) a (definitionValue x)).mp
  apply FiniteCheck.le_of_locally_le
  intro b hb hba
  obtain ⟨d, hd, hdb, S, hS, hx⟩ := h b hb hba
  exact ⟨d, hd, hdb, (le_interior_iff _ _ _).mpr
    (local_support_le_definitionValue S hS x d hx)⟩

/-- Explicit supported-filter definitions are dense below the same left
condition on which enumeration, invariance, and membership hold. -/
theorem invariant_family_member_definitions_dense [Uncountable I]
    (hI : Cardinal.mk I ≤ Cardinal.continuum) (hι : Cardinal.mk ι ≤ Cardinal.continuum)
    (e : ι → bSet (CollapseCohen.Algebra I)) (A x : bSet (CollapseCohen.Algebra I))
    (a : 𝔹_collapse.{0})
    (he : CollapseCohen.collapseEmbedding I a ≤ A =ᴮ familyName e)
    (hA : ∀ σ : RelativeGroup I,
      CollapseCohen.collapseEmbedding I a ≤ mapName σ.val A =ᴮ A)
    (hx : CollapseCohen.collapseEmbedding I a ≤ x ∈ᴮ A) :
    ∀ b : 𝔹_collapse.{0}, ⊥ < b → b ≤ a →
      ∃ d : 𝔹_collapse.{0}, ⊥ < d ∧ d ≤ b ∧
        ∃ S : Set I, S.Countable ∧
          CollapseCohen.collapseEmbedding I d ≤ pureGroundRealValue (supportFilter S) x := by
  intro b hb hba
  obtain ⟨d, hd, hdb, S, hS, hfix⟩ :=
    RelativeMemberSupport.invariant_family_member_support_dense hI hι e A x a he hA hx b hb hba
  exact ⟨d, hd, hdb, S, hS, local_support_pureGroundRealValue S x d hfix⟩

theorem invariant_family_member_definitionValue [Uncountable I]
    (hI : Cardinal.mk I ≤ Cardinal.continuum) (hι : Cardinal.mk ι ≤ Cardinal.continuum)
    (e : ι → bSet (CollapseCohen.Algebra I)) (A x : bSet (CollapseCohen.Algebra I))
    (a : 𝔹_collapse.{0})
    (he : CollapseCohen.collapseEmbedding I a ≤ A =ᴮ familyName e)
    (hA : ∀ σ : RelativeGroup I,
      CollapseCohen.collapseEmbedding I a ≤ mapName σ.val A =ᴮ A)
    (hx : CollapseCohen.collapseEmbedding I a ≤ x ∈ᴮ A) :
    CollapseCohen.collapseEmbedding I a ≤ definitionValue x :=
  definitionValue_of_dense_support x a
    (RelativeMemberSupport.invariant_family_member_support_dense hI hι e A x a he hA hx)

/-- Literal unique definition and internal injection give dense actual
definitions from explicitly retained supported filters. -/
theorem check_defined_small_member_definitions_dense [Uncountable I] {n : ℕ}
    (hI : Cardinal.mk I ≤ Cardinal.continuum)
    (c : PSet) (hc : Cardinal.mk c.Type ≤ Cardinal.continuum)
    (φ : Erdos501.FOL.L.BoundedFormula Empty (n + 1)) (p : Fin n → PSet)
    (A x : bSet (CollapseCohen.Algebra I)) (a : 𝔹_collapse.{0})
    (hdef : CollapseCohen.collapseEmbedding I a ≤
      Expanded.uniqueDefinitionValue (Erdos501.FOL.tr φ)
        (Erdos501.FOL.dvecOfCtx (fun i => (check (p i) : bSet (CollapseCohen.Algebra I)))) A)
    (hsmall : CollapseCohen.collapseEmbedding I a ≤
      boolean_realize_bounded_formula (S := V (CollapseCohen.Algebra I))
        (.cons (check c) (.cons A .nil)) injects_into_f .nil)
    (hx : CollapseCohen.collapseEmbedding I a ≤ x ∈ᴮ A) :
    ∀ b : 𝔹_collapse.{0}, ⊥ < b → b ≤ a →
      ∃ d : 𝔹_collapse.{0}, ⊥ < d ∧ d ≤ b ∧
        ∃ S : Set I, S.Countable ∧
          CollapseCohen.collapseEmbedding I d ≤ pureGroundRealValue (supportFilter S) x := by
  obtain ⟨e, he⟩ := DefinableSmallFamilies.exists_familyName_of_injection_formula c A x hsmall hx
  apply invariant_family_member_definitions_dense hI hc e A x a he _ hx
  intro σ
  exact Expanded.translated_unique_check_fixed σ.val φ p A (σ.property a) hdef

theorem check_defined_small_member_definitionValue [Uncountable I] {n : ℕ}
    (hI : Cardinal.mk I ≤ Cardinal.continuum)
    (c : PSet) (hc : Cardinal.mk c.Type ≤ Cardinal.continuum)
    (φ : Erdos501.FOL.L.BoundedFormula Empty (n + 1)) (p : Fin n → PSet)
    (A x : bSet (CollapseCohen.Algebra I)) (a : 𝔹_collapse.{0})
    (hdef : CollapseCohen.collapseEmbedding I a ≤
      Expanded.uniqueDefinitionValue (Erdos501.FOL.tr φ)
        (Erdos501.FOL.dvecOfCtx (fun i => (check (p i) : bSet (CollapseCohen.Algebra I)))) A)
    (hsmall : CollapseCohen.collapseEmbedding I a ≤
      boolean_realize_bounded_formula (S := V (CollapseCohen.Algebra I))
        (.cons (check c) (.cons A .nil)) injects_into_f .nil)
    (hx : CollapseCohen.collapseEmbedding I a ≤ x ∈ᴮ A) :
    CollapseCohen.collapseEmbedding I a ≤ definitionValue x := by
  obtain ⟨e, he⟩ := DefinableSmallFamilies.exists_familyName_of_injection_formula c A x hsmall hx
  apply invariant_family_member_definitionValue hI hc e A x a he _ hx
  intro σ
  exact Expanded.translated_unique_check_fixed σ.val φ p A (σ.property a) hdef

end Scotts.Cohen.ProductMemberDefinitions
end Mod_Scotts_Cohen_ProductMemberDefinitions

section Mod_Scotts_Cohen_BooleanCategoryFinalSegments
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Actual Boolean final segments defined by nullity of initial agreement.
Local conull agreement proves properness; antitonicity in the cutoff proves
finality. These are the precise inputs to the saturation contradiction. -/

namespace Scotts.Cohen

open Set bSet Lattice Scotts.Forcing OpenReading
open scoped Flypitch

variable {I : Type}

def Subpattern (I : Type) (p : Condition ℕ) :=
  {q : Condition ℕ // ∀ r : bSet (Algebra I), bitPattern (nameBits r) q ≤ bitPattern (nameBits r) p}

noncomputable def categoryFinalSegment
    (A : bSet (Algebra I) → Algebra I)
    (P : bSet (Algebra I) → bSet (Algebra I) → Algebra I)
    (p : Condition ℕ) (d : bSet (Algebra I)) : Algebra I :=
  A d ⊓ categoryNullValue (fun r => bitPattern (nameBits r) p ⊓ P d r)

theorem categoryFinalSegment_ext
    (A : bSet (Algebra I) → Algebra I)
    (P : bSet (Algebra I) → bSet (Algebra I) → Algebra I)
    (hA : B_ext A) (hP : ∀ r, B_ext (fun d => P d r)) (p : Condition ℕ) :
    B_ext (categoryFinalSegment A P p) :=
  B_ext_inf hA (categoryNullValue_parameter_ext _ (fun r => B_ext_inf B_ext_const (hP r)))

theorem categoryFinalSegment_final
    (Γ : Algebra I) (A : bSet (Algebra I) → Algebra I)
    (P : bSet (Algebra I) → bSet (Algebra I) → Algebra I)
    (lt : bSet (Algebra I) → bSet (Algebra I) → Algebra I)
    (p : Condition ℕ)
    (hmono : ∀ c d r, (((Γ ⊓ A c) ⊓ A d) ⊓ (lt c d)ᶜ) ⊓ P c r ≤ P d r)
    (c d : bSet (Algebra I)) :
    (Γ ⊓ A c) ⊓ (A d ⊓ categoryFinalSegment A P p d) ≤
      lt c d ⊔ categoryFinalSegment A P p c := by
  have h : (Γ ⊓ A c) ⊓ (A d ⊓ categoryFinalSegment A P p d) ≤
      imp (lt c d)ᶜ (categoryFinalSegment A P p c) := by
    rw [← _root_.deduction]
    apply le_inf (inf_le_left.trans (inf_le_left.trans inf_le_right))
    let Δ := ((Γ ⊓ A c) ⊓ A d) ⊓ (lt c d)ᶜ
    let Θ := ((Γ ⊓ A c) ⊓ (A d ⊓ categoryFinalSegment A P p d)) ⊓ (lt c d)ᶜ
    have hΔ : Θ ≤ Δ := le_inf (le_inf (inf_le_left.trans inf_le_left)
      (inf_le_left.trans (inf_le_right.trans inf_le_left))) inf_le_right
    have hn : Θ ≤ categoryNullValue (fun r => bitPattern (nameBits r) p ⊓ P d r) :=
      inf_le_left.trans (inf_le_right.trans (inf_le_right.trans inf_le_right))
    have ht := categoryNullValue_mono_below
      (fun r => bitPattern (nameBits r) p ⊓ P d r)
      (fun r => bitPattern (nameBits r) p ⊓ P c r) Δ (fun r =>
        le_inf (inf_le_right.trans inf_le_left)
          ((le_inf inf_le_left (inf_le_right.trans inf_le_right)).trans (hmono c d r)))
    exact (le_inf hΔ hn).trans ht
  simpa only [imp, compl_compl] using h

variable [Uncountable I]

theorem categoryFinalSegment_proper
    (Γ : Algebra I) (A : bSet (Algebra I) → Algebra I)
    (P : bSet (Algebra I) → bSet (Algebra I) → Algebra I)
    (p : Condition ℕ)
    (hlocal : Γ ≤ ⨆ d : bSet (Algebra I), A d ⊓ ⨆ q : Subpattern I p,
      categoryNullValue (fun r => bitPattern (nameBits r) q.val ⊓ (P d r)ᶜ)) :
    Γ ≤ ⨆ d : bSet (Algebra I), A d ⊓ (categoryFinalSegment A P p d)ᶜ := by
  apply hlocal.trans
  apply iSup_mono
  intro d
  apply inf_le_inf_left
  apply iSup_le
  intro q
  have hp := positive_of_local_conull_value (⊤ : Algebra I)
    (fun r => bitPattern (nameBits r) p) (fun r => bitPattern (nameBits r) q.val)
    (P d) (fun r => (top_inf_eq _).le.trans (q.property r))
  rw [categoryNullValue_pattern_eq_bot, compl_bot, top_inf_eq, top_inf_eq] at hp
  exact hp.trans (compl_le_compl (show categoryFinalSegment A P p d ≤
    categoryNullValue (fun r => bitPattern (nameBits r) p ⊓ P d r) from inf_le_right))

open BooleanArithmeticTruth BooleanOrderTypes ElementaryMapExtraction

/-- The remaining flip argument has precisely three tasks: antitonicity of
initial agreement, its finite-flip local bounds, and the infinite-flip cover.
The category-to-saturation implication itself is fully Boolean and proved. -/
theorem saturated_category_final_cover_obstruction
    {C : Code (Algebra I)} {f : bSet (Algebra I)} {Γ : Algebra I}
    (hf : Γ ≤ ElementaryMapValues.value canonical C f)
    (hsat : Γ ≤ ArithmeticRowValues.saturated C)
    (P : ℕ → bSet (Algebra I) → bSet (Algebra I) → Algebra I)
    (hP : ∀ n r, B_ext (fun d => P n d r))
    (hmono : ∀ n c d r,
      (((Γ ⊓ BooleanPowerTwoPositions.position C (naturalImage C f hf) c) ⊓
        BooleanPowerTwoPositions.position C (naturalImage C f hf) d) ⊓ (less C c d)ᶜ) ⊓
          P n c r ≤ P n d r)
    (hfinite : ∀ n p, Γ ≤ ⨆ d : bSet (Algebra I),
      BooleanPowerTwoPositions.position C (naturalImage C f hf) d ⊓ ⨆ q : Subpattern I p,
        categoryNullValue (fun r => bitPattern (nameBits r) q.val ⊓ (P n d r)ᶜ))
    (hcover : ∀ d, Γ ⊓ BooleanPowerTwoPositions.position C (naturalImage C f hf) d ≤
      ⨆ n : ℕ, ⨆ p : Condition ℕ,
        categoryNullValue (fun r => bitPattern (nameBits r) p ⊓ P n d r)) :
    Γ ≤ ⊥ := by
  let : Countable (Condition ℕ) :=
    Function.Injective.countable (f := fun q : Condition ℕ => (q.positive, q.negative))
      (by intro p q h; cases p; cases q; cases h; rfl)
  let A := BooleanPowerTwoPositions.position C (naturalImage C f hf)
  let F := fun k : ℕ × Condition ℕ => categoryFinalSegment A (P k.1) k.2
  apply no_countable_proper_final_cover hf hsat F
    (fun k => categoryFinalSegment_ext A (P k.1)
      (BooleanPowerTwoPositions.position_ext C (naturalImage C f hf)) (hP k.1) k.2)
  · intro k
    exact categoryFinalSegment_proper Γ A (P k.1) k.2 (hfinite k.1 k.2)
  · intro d
    apply (le_inf inf_le_right (hcover d)).trans
    rw [inf_iSup_eq]
    apply iSup_le
    intro n
    rw [inf_iSup_eq]
    apply iSup_le
    intro p
    exact le_iSup_of_le (n, p) le_rfl
  · intro k c d
    exact categoryFinalSegment_final Γ A (P k.1) (less C) k.2 (hmono k.1) c d

end Scotts.Cohen
end Mod_Scotts_Cohen_BooleanCategoryFinalSegments

section Mod_Scotts_Forcing_BooleanBitAt
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Actual arithmetic digits at power-of-two values, in Boolean structures. -/

open bSet Lattice FirstOrder FirstOrder.Language
open scoped Flypitch

namespace Scotts.Forcing.BooleanBitAt

set_option backward.isDefEq.respectTransparency false

open BooleanArithmeticTruth BooleanArithmeticCongruence BooleanOrderTypes
open BooleanPowerTwoPositions BooleanStandardTruth ElementaryMapExtraction
open Scotts.Arithmetic.SyntaxTrees Scotts.Arithmetic

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]
attribute [local instance] SetCodes.Code.decodedStructure

noncomputable def bit (C : Code β) (a t : bSet β) : β :=
  formulaTruth C PowerTwoPositions.bitAtTree ![a, t]

def bitAt {n : ℕ} (i j : Fin n) : FormulaTree :=
  BooleanSyntaxReindexing.formula ![i, j] PowerTwoPositions.bitAtTree

theorem bitAt_truth (C : Code β) {n : ℕ} (i j : Fin n) (v : Fin n → bSet β) :
    formulaTruth C (bitAt i j) v = bit C (v i) (v j) := by
  rw [bitAt, BooleanSyntaxReindexing.formula_truth]
  have he : v ∘ ![i, j] = ![v i, v j] := by funext k; fin_cases k <;> rfl
  rw [he]
  rfl

theorem bit_left_ext (C : Code β) (t : bSet β) : B_ext (fun a => bit C a t) := by
  intro a b
  have he := formula_congr C PowerTwoPositions.bitAtTree ![a, t] ![b, t]
    (Γ := a =ᴮ b) (by intro i; fin_cases i; exact le_rfl; exact bv_refl)
  exact he.le.trans inf_le_right

theorem bit_right_ext (C : Code β) (a : bSet β) : B_ext (bit C a) := by
  intro t u
  have he := formula_congr C PowerTwoPositions.bitAtTree ![a, t] ![a, u]
    (Γ := t =ᴮ u) (by intro i; fin_cases i; exact bv_refl; exact le_rfl)
  exact he.le.trans inf_le_right

theorem bitTree_nat (a t : ℕ) :
    PowerTwoPositions.bitAtTree.Realize NaturalNumbers.code.{0}
      ![NaturalNumbers.structureEquiv a, NaturalNumbers.structureEquiv t] ↔
        PowerTwoPositions.BitAt a t := by
  have he := StrongHomClass.realize_formula NaturalNumbers.structureEquiv.{0}
    PowerTwoPositions.bitAtFormula (v := ![a, t])
  change PowerTwoPositions.bitAtTree.Realize NaturalNumbers.code.{0} _ ↔ _
  have hc : (NaturalNumbers.structureEquiv ∘ ![a, t]) =
      ![NaturalNumbers.structureEquiv a, NaturalNumbers.structureEquiv t] := by
    funext i; fin_cases i <;> rfl
  rw [hc] at he
  simpa only [PowerTwoPositions.BitAt, PowerTwoPositions.bitAtFormula, Scotts.FOL.Composition.freeFormula_realize,
    FormulaTree.toFormula_realize_iff] using he

theorem bitTree_two_pow_nat (a n : ℕ) :
    PowerTwoPositions.bitAtTree.Realize NaturalNumbers.code.{0}
      ![NaturalNumbers.structureEquiv a, NaturalNumbers.structureEquiv (2 ^ n)] ↔
        a.testBit n = true :=
  (bitTree_nat a (2 ^ n)).trans (PowerTwoPositions.bitAt_two_pow_nat a n)

theorem naturalImage_bit_value {C : Code β} {f : bSet β} {Γ : β}
    (hf : Γ ≤ ElementaryMapValues.value canonical C f) (a n : ℕ) :
    Γ ⊓ bit C (naturalImage C f hf a) (naturalImage C f hf (2 ^ n)) =
      Γ ⊓ ArithmeticCheckSets.truth (a.testBit n = true) := by
  have h := naturalImages_value hf PowerTwoPositions.bitAtTree ![a, 2 ^ n]
  have hr := bitTree_two_pow_nat a n
  have h₁ : naturalImage C f hf ∘ ![a, 2 ^ n] =
      ![naturalImage C f hf a, naturalImage C f hf (2 ^ n)] := by
    funext i; fin_cases i <;> rfl
  have h₂ : (fun i : Fin 2 => NaturalNumbers.structureEquiv (![a, 2 ^ n] i)) =
      ![NaturalNumbers.structureEquiv a, NaturalNumbers.structureEquiv (2 ^ n)] := by
    funext i; fin_cases i <;> rfl
  rw [h₁, h₂] at h
  exact h.trans (congrArg (fun p => Γ ⊓ ArithmeticCheckSets.truth p) (propext hr))

end Scotts.Forcing.BooleanBitAt
end Mod_Scotts_Forcing_BooleanBitAt


