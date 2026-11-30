-- Prove2me | Definitions.hex_37.hex_c2.Def_definable_saturated_scotts_42
-- name    : definable_saturated_scotts_42
-- status  : Definition
-- author  : @kmehltretter82
-- created : 2026-11-30T04:32:46.704062+00:00
-- url     : https://prove2.me/theorems/37c24514-8ff6-53ed-97a4-f80fcf2c43c3
-- title:
--   Definable saturated arithmetic: forcing and category library (part 42)
-- statement:
--   Part 42 of the Collapse-Cohen forcing, internal saturated ultrapower, and hereditary category-obstruction development proving the relative consistency of CH with a definable saturated arithmetic isomorphism type having no ordinal-definable copy.
--
--   Includes topologically ordered modules: Scotts.Forcing.ElementaryMapExtraction, Scotts.Cohen.ProductUniformizationWitnesses, Scotts.Cohen.RelativeCosetTreeBranchCoherence, Scotts.Forcing.IsomorphismValues, Scotts.Forcing.BooleanBackAndForth, Scotts.Forcing.BooleanNaturalTheory, Scotts.Forcing.ElementaryMapComposition, Scotts.Cohen.ProductUniformizationRecipes, ... (14 modules).
--
--   **Formalization Note.** Ported under Apache-2.0 from Elliot Glazer's `definable-saturated` (commit `e683bba9e758323b43dd1d6206ed2f6fc9510f06`), reusing `Def_definable_saturated_arithmetic` and `Def_CH_Cohen_Library10`.
-- source:
--   https://github.com/elliotglazer/definable-saturated/tree/e683bba9e758323b43dd1d6206ed2f6fc9510f06/Scotts

import Definitions.hex_5a.hex_8d.Def_definable_saturated_arithmetic
import Definitions.hex_da.hex_77.Def_definable_saturated_erdos501
import Definitions.hex_d6.hex_3d.Def_definable_saturated_scotts_41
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
import Mathlib.Tactic.DeriveCountable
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

section Mod_Scotts_Forcing_ElementaryMapExtraction
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Extract finite-tuple elementarity from the literal internal elementary-map
predicate, then form the common countable natural-number correspondence. -/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.ElementaryMapExtraction

open AssignmentLocalization BooleanArithmeticTruth ElementaryMapValues ArithmeticFormulaValues
open ArithmeticSyntaxGrounding ArithmeticFormulaCertificates ArithmeticTermSoundness
open BooleanArithmeticFormulaConstruction Scotts.Arithmetic.SyntaxTrees

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

theorem assignmentMap_of_tuple_entries {n : ℕ} (v w : Fin n → bSet β) (f : bSet β) {Γ : β}
    (h : ∀ i, Γ ≤ pair (v i) (w i) ∈ᴮ f) :
    Γ ≤ assignmentMapValue (check (domainP n)) (tupleGraph v) (tupleGraph w) f := by
  apply le_iInf; intro k; rw [← deduction]
  apply le_iInf; intro x
  apply le_iInf; intro y; rw [← deduction, ← deduction]
  apply FiniteCheck.le_of_locally_le
  intro Δ hΔ hle
  obtain ⟨i, Θ, hΘ, hΘΔ, hi⟩ := eq_check_of_mem_check hΔ
    (hle.trans (inf_le_left.trans (inf_le_left.trans inf_le_right)))
  have hx : Θ ≤ x =ᴮ v i := by
    rw [← TupleAssignments.tupleGraph_pair_value v i x]
    exact subst_congr_mem_left' (pair_congr hi bv_refl)
      (hΘΔ.trans (hle.trans (inf_le_left.trans inf_le_right)))
  have hy : Θ ≤ y =ᴮ w i := by
    rw [← TupleAssignments.tupleGraph_pair_value w i y]
    exact subst_congr_mem_left' (pair_congr hi bv_refl) (hΘΔ.trans (hle.trans inf_le_right))
  exact ⟨Θ, hΘ, hΘΔ, subst_congr_mem_left' (bv_symm (pair_congr hx hy))
    (hΘΔ.trans (hle.trans (inf_le_left.trans (inf_le_left.trans (inf_le_left.trans (h i))))))⟩

theorem tuples_preserved {C D : Code β} {f : bSet β} {Γ : β}
    (hf : Γ ≤ ElementaryMapValues.value C D f) {n : ℕ} (p : FormulaTree)
    (v w : Fin n → bSet β)
    (hv : ∀ i, Γ ≤ v i ∈ᴮ C.domain) (hw : ∀ i, Γ ≤ w i ∈ᴮ D.domain)
    (hmap : ∀ i, Γ ≤ pair (v i) (w i) ∈ᴮ f) :
    Γ ⊓ formulaTruth C p v = Γ ⊓ formulaTruth D p w := by
  have hn : Γ ≤ check (domainP n) ∈ᴮ omega :=
    subst_congr_mem_left' (le_top.trans (bv_symm (TupleAssignments.domainP_check_ofNat n)))
      (le_top.trans (ArithmeticOperations.numeral_mem_omega n))
  have hp : Γ ≤ formulaCodeValue (formulaName p) := by
    rw [formulaCodeValue_eq_catalogue]
    exact le_top.trans (formulaName_mem_catalogue p)
  have h₁ := (le_inf (hf.trans (inf_le_right.trans (iInf_le _ (check (domainP n))))) hn).trans bv_imp_elim
  have h₂ := (le_inf (h₁.trans (iInf_le _ (tupleGraph v))) (TupleAssignments.tupleGraph_assignment _ v hv)).trans bv_imp_elim
  have h₃ := (le_inf (h₂.trans (iInf_le _ (tupleGraph w))) (TupleAssignments.tupleGraph_assignment _ w hw)).trans bv_imp_elim
  have h₄ := (le_inf h₃ (assignmentMap_of_tuple_entries v w f hmap)).trans bv_imp_elim
  have h₅ := (le_inf (h₄.trans (iInf_le _ (formulaName p))) hp).trans bv_imp_elim
  exact (satisfaction_eq_formulaTruth C p v hv).symm.trans
    ((restricted_of_biimp h₅).trans (satisfaction_eq_formulaTruth D p w hw))

open BooleanCorrespondences

noncomputable def naturalImage (C : Code β) (f : bSet β) {Γ : β}
    (hf : Γ ≤ ElementaryMapValues.value canonical C f) (n : ℕ) : bSet β :=
  function_eval ((hf.trans inf_le_left).trans (assignmentValue_le_is_function _ _ _))
    (ArithmeticOperations.numeral n) (le_top.trans (ArithmeticOperations.numeral_mem_omega n))

theorem naturalImage_mem (C : Code β) (f : bSet β) {Γ : β}
    (hf : Γ ≤ ElementaryMapValues.value canonical C f) (n : ℕ) :
    Γ ≤ naturalImage C f hf n ∈ᴮ C.domain := function_eval_mem_codomain

theorem naturalImage_pair (C : Code β) (f : bSet β) {Γ : β}
    (hf : Γ ≤ ElementaryMapValues.value canonical C f) (n : ℕ) :
    Γ ≤ pair (ArithmeticOperations.numeral n) (naturalImage C f hf n) ∈ᴮ f := function_eval_pair_mem

theorem naturalImages_preserve {C D : Code β} {f g : bSet β} {Γ : β}
    (hf : Γ ≤ ElementaryMapValues.value canonical C f)
    (hg : Γ ≤ ElementaryMapValues.value canonical D g) :
    BooleanPartialElementarity.Preserves C D (naturalImage C f hf) (naturalImage D g hg) Γ := by
  intro n p a
  have hnat (i : Fin n) : Γ ≤ ArithmeticOperations.numeral (a i) ∈ᴮ (canonical : Code β).domain :=
    le_top.trans (ArithmeticOperations.numeral_mem_omega (a i))
  exact (tuples_preserved hf p (ArithmeticOperations.numeral ∘ a) (naturalImage C f hf ∘ a)
    hnat (fun i => naturalImage_mem C f hf (a i)) (fun i => naturalImage_pair C f hf (a i))).symm.trans
    (tuples_preserved hg p (ArithmeticOperations.numeral ∘ a) (naturalImage D g hg ∘ a)
      hnat (fun i => naturalImage_mem D g hg (a i)) (fun i => naturalImage_pair D g hg (a i)))

theorem exists_natural_correspondence {C D : Code β} {f g : bSet β} {Γ : β}
    (hf : Γ ≤ ElementaryMapValues.value canonical C f)
    (hg : Γ ≤ ElementaryMapValues.value canonical D g) :
    ∃ p : Correspondence C D Γ, p.pairs.Countable ∧ p.pairs.Nonempty := by
  let p := Correspondence.ofIndexed (naturalImage C f hf) (naturalImage D g hg)
    (naturalImage_mem C f hf) (naturalImage_mem D g hg) (naturalImages_preserve hf hg)
  exact ⟨p, Correspondence.ofIndexed_countable _ _ _ _ _,
    ⟨(naturalImage C f hf 0, naturalImage D g hg 0), ⟨0, rfl⟩⟩⟩

end Scotts.Forcing.ElementaryMapExtraction
end Mod_Scotts_Forcing_ElementaryMapExtraction

section Mod_Scotts_Cohen_ProductUniformizationWitnesses
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Actual unique-definition existence with the left generic retained as an
explicit set parameter. All witnesses are quantified in the ambient Boolean
universe. The basic facts work over any complete Boolean algebra. -/

open Fol bSet Lattice
open scoped Flypitch

namespace Scotts.Cohen.ProductUniformizationWitnesses

set_option backward.isDefEq.respectTransparency false

open Scotts.Forcing GroundStructure OpenReading
variable {β : Type} [NontrivialCompleteBooleanAlgebra β] {n : ℕ}

theorem uniqueDefinition_parameter_ext (φ : bounded_formula L_ZFC (n + 2))
    (p : DVec PSet n) (y : bSet β) :
    B_ext (fun r => pureUniqueDefinitionValue φ (.cons r (p.map check)) y) := by
  intro r s
  change (r =ᴮ s) ⊓ Expanded.uniqueDefinitionValue φ (.cons r (p.map check)) y ≤
    Expanded.uniqueDefinitionValue φ (.cons s (p.map check)) y
  rw [← Expanded.uniqueDefinitionFormula_realize, ← Expanded.uniqueDefinitionFormula_realize]
  apply le_trans (b := (⨅ i : Fin (n + 2), (V β).eq
    ((DVec.cons y (.cons r (p.map check))).nth i.val i.isLt)
    ((DVec.cons y (.cons s (p.map check))).nth i.val i.isLt)) ⊓
    boolean_realize_bounded_formula (S := V β)
      (.cons y (.cons r (p.map check))) (Expanded.uniqueDefinitionFormula φ) .nil)
  · apply inf_le_inf_right
    apply le_iInf; intro i
    refine Fin.cases bv_refl (fun j => ?_) i
    exact Fin.cases le_rfl (fun _ => bv_refl) j
  · exact boolean_realize_bounded_formula_congr (S := V β) inferInstance _ _ _ .nil

noncomputable def uniqueValue (φ : bounded_formula L_ZFC (n + 2)) (p : DVec PSet n)
    (ℓ r y : bSet β) : β :=
  pureUniqueDefinitionValue φ (.cons (pair ℓ r) (p.map check)) y

theorem uniqueValue_ext_real (φ : bounded_formula L_ZFC (n + 2)) (p : DVec PSet n)
    (ℓ y : bSet β) : B_ext (fun r => uniqueValue φ p ℓ r y) := by
  intro r s
  exact (le_inf (pair_congr bv_refl inf_le_left) inf_le_right).trans
    (uniqueDefinition_parameter_ext φ p y (pair ℓ r) (pair ℓ s))

theorem uniqueValue_ext_parameter (φ : bounded_formula L_ZFC (n + 2)) (p : DVec PSet n)
    (r y : bSet β) : B_ext (fun ℓ => uniqueValue φ p ℓ r y) := by
  intro ℓ k
  exact (le_inf (pair_congr inf_le_left bv_refl) inf_le_right).trans
    (uniqueDefinition_parameter_ext φ p y (pair ℓ r) (pair k r))

theorem uniqueValue_ext_witness (φ : bounded_formula L_ZFC (n + 2)) (p : DVec PSet n)
    (ℓ r : bSet β) : B_ext (uniqueValue φ p ℓ r) := by
  intro y z
  have h := uniqueDefinitionValue_ext (embedPureFormula φ)
    (.cons (pair ℓ r) (p.map check)) y z
  simpa only [uniqueValue, embedPure_unique] using h

private theorem map_check_tuple (σ : β ≃o β) (p : DVec PSet n) :
    (p.map check).map (mapName σ) = p.map check := by
  induction p with
  | nil => rfl
  | cons a p ih => simp only [DVec.map, mapName_check, ih]

theorem uniqueValue_covariance (σ : β ≃o β)
    (φ : bounded_formula L_ZFC (n + 2)) (p : DVec PSet n) (ℓ r y : bSet β) :
    uniqueValue φ p (mapName σ ℓ) (mapName σ r) (mapName σ y) =
      σ (uniqueValue φ p ℓ r y) := by
  have h := uniqueDefinitionValue_covariance σ (embedPureFormula φ)
    (.cons (pair ℓ r) (p.map check)) y
  simpa only [uniqueValue, DVec.map, map_check_tuple, embedPure_unique,
    Expanded.mapName_pair] using h

noncomputable def goodValue (φ : bounded_formula L_ZFC (n + 2)) (p : DVec PSet n)
    (ℓ Y R x r : bSet β) : β :=
  ⨆ y : bSet β, uniqueValue φ p ℓ r y ⊓ ((y ∈ᴮ Y) ⊓ (pair x y ∈ᴮ R))

theorem goodValue_ext_input (φ : bounded_formula L_ZFC (n + 2)) (p : DVec PSet n)
    (ℓ Y R r : bSet β) : B_ext (fun x => goodValue φ p ℓ Y R x r) :=
  B_ext_iSup (h := fun _ => B_ext_inf B_ext_const
    (B_ext_inf B_ext_const B_ext_pair_mem_left))

theorem goodValue_ext_real (φ : bounded_formula L_ZFC (n + 2)) (p : DVec PSet n)
    (ℓ Y R x : bSet β) : B_ext (goodValue φ p ℓ Y R x) :=
  B_ext_iSup (h := fun y => B_ext_inf (uniqueValue_ext_real φ p ℓ y) B_ext_const)

theorem goodValue_ext_parameter (φ : bounded_formula L_ZFC (n + 2)) (p : DVec PSet n)
    (Y R x r : bSet β) : B_ext (fun ℓ => goodValue φ p ℓ Y R x r) :=
  B_ext_iSup (h := fun y => B_ext_inf (uniqueValue_ext_parameter φ p r y) B_ext_const)

theorem goodValue_ext_codomain (φ : bounded_formula L_ZFC (n + 2)) (p : DVec PSet n)
    (ℓ R x r : bSet β) : B_ext (fun Y => goodValue φ p ℓ Y R x r) :=
  B_ext_iSup (h := fun _ => B_ext_inf B_ext_const
    (B_ext_inf B_ext_mem_right B_ext_const))

theorem goodValue_ext_relation (φ : bounded_formula L_ZFC (n + 2)) (p : DVec PSet n)
    (ℓ Y x r : bSet β) : B_ext (fun R => goodValue φ p ℓ Y R x r) :=
  B_ext_iSup (h := fun _ => B_ext_inf B_ext_const
    (B_ext_inf B_ext_const B_ext_mem_right))

theorem goodValue_covariance (σ : β ≃o β)
    (φ : bounded_formula L_ZFC (n + 2)) (p : DVec PSet n) (ℓ Y R x r : bSet β) :
    goodValue φ p (mapName σ ℓ) (mapName σ Y) (mapName σ R)
      (mapName σ x) (mapName σ r) = σ (goodValue φ p ℓ Y R x r) := by
  unfold goodValue
  rw [← (nameEquiv σ).iSup_comp]
  simp only [nameEquiv, Equiv.coe_fn_mk, uniqueValue_covariance, ← Expanded.mapName_pair,
    mapName_mem, map_inf, OrderIso.map_iSup]

theorem goodValue_covariance_below (σ : β ≃o β)
    (φ : bounded_formula L_ZFC (n + 2)) (p : DVec PSet n)
    (ℓ Y R : bSet β) (Γ : β)
    (hℓ : Γ ≤ mapName σ ℓ =ᴮ ℓ) (hY : Γ ≤ mapName σ Y =ᴮ Y)
    (hR : Γ ≤ mapName σ R =ᴮ R) (x r : bSet β) :
    Γ ⊓ goodValue φ p ℓ Y R (mapName σ x) (mapName σ r) =
      Γ ⊓ σ (goodValue φ p ℓ Y R x r) := by
  have h₀ := ext_inf_eq_of_eq
    (goodValue_ext_parameter φ p (mapName σ Y) (mapName σ R)
      (mapName σ x) (mapName σ r)) _ _ Γ hℓ
  have h₁ := ext_inf_eq_of_eq
    (goodValue_ext_codomain φ p ℓ (mapName σ R) (mapName σ x) (mapName σ r)) _ _ Γ hY
  have h₂ := ext_inf_eq_of_eq
    (goodValue_ext_relation φ p ℓ Y (mapName σ x) (mapName σ r)) _ _ Γ hR
  exact (h₀.trans (h₁.trans h₂)).symm.trans
    (congrArg (Γ ⊓ ·) (goodValue_covariance σ φ p ℓ Y R x r))

theorem goodValue_of_witness (φ : bounded_formula L_ZFC (n + 2)) (p : DVec PSet n)
    (ℓ Y R x r y : bSet β) {Γ : β}
    (hy : Γ ≤ y ∈ᴮ Y) (hR : Γ ≤ pair x y ∈ᴮ R)
    (hdef : Γ ≤ uniqueValue φ p ℓ r y) :
    Γ ≤ goodValue φ p ℓ Y R x r := le_iSup_of_le y (le_inf hdef (le_inf hy hR))

end Scotts.Cohen.ProductUniformizationWitnesses
end Mod_Scotts_Cohen_ProductUniformizationWitnesses

section Mod_Scotts_Cohen_RelativeCosetTreeBranchCoherence
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Algebraic coherence and capture on actual Boolean branches

Only a countable prefix is read in each argument. The resulting native
algebraic invariants yield coherent label covers for the actual partial-map
names, and the stage task forces capture of its coordinate. These conclusions
hold on the whole Boolean algebra, without a semantic-validity restriction.
-/

open bSet collapse_algebra
open scoped Flypitch

namespace Scotts.Cohen.RelativeCosetTreeBranchCoherence

open Scotts.Forcing ProductRelativeOrbit RelativeConjugacyKernels
open RelativeCosetTree RelativeCosetTreeConstruction RelativeCosetTreeInvariants
open RelativeCosetTreeBranchValidity
open CollapsedRequirementSchedule CollapseCountableRecursion

variable {I T O : Type} [LinearOrder O]

local instance treeBranchCoherenceCollapseTopology :
    TopologicalSpace (CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals) :=
  Flypitch.collapseSpace CollapseCohen.GroundOmegaOne CollapseCohen.GroundReals

variable [Uncountable I] [WellFoundedLT O] [∀ α : O, Countable (Set.Iio α)]
  (hI : Cardinal.mk I ≤ Cardinal.continuum) (hT : Cardinal.mk T ≤ Cardinal.continuum)
  (x₀ : I) (t₀ : T) (F : T → RelativeGroup I) (hF : IsLocallyGenericFamily F)
  (name : bSet (CollapseCohen.Algebra I)) (a : 𝔹_collapse.{0})
  (hinside : ∀ s : Set T, s.Countable → ∃ i, i ∉ s ∧
    a ≤ orbitEq (CollapseCohen.collapseEmbedding I) name (F i) 1)
  (houtside : ∀ C : SmallFactor I, ∀ r : C.val ≃o C.val,
    ∀ s : Set T, s.Countable → ∃ i, i ∉ s ∧
      a ⊓ orbitEq (CollapseCohen.collapseEmbedding I) name (F i) 1 = ⊥ ∧
      ∀ b : C.val, (F i).val (CollapseCohen.cohenEmbedding I b.val) =
        CollapseCohen.cohenEmbedding I (r b).val)
  (tasks : O → TotalName hI) (η : O → 𝔹_collapse.{0})

theorem branchNode_labels_extends {β α : O} (hβα : β ≤ α)
    (z w : NodeData I T) {Γ : 𝔹_collapse.{0}} (hΓ : ⊥ < Γ)
    (hz : Γ ≤ branchNode hI hT x₀ t₀ F hF name a hinside houtside tasks η β =ᴮ
      check (code (nodeBound hI hT) z))
    (hw : Γ ≤ branchNode hI hT x₀ t₀ F hF name a hinside houtside tasks η α =ᴮ
      check (code (nodeBound hI hT) w)) : w.map.Extends z.map := by
  rcases lt_or_eq_of_le hβα with hlt | heq
  · obtain ⟨s, d, hd, hdΓ, hs⟩ := exists_local_prefix_reading η α hΓ
    have hz' := bv_trans
      (bv_symm (branchNode_ancestor_computes hI hT x₀ t₀ F hF name a hinside houtside
        tasks η α s hs ⟨β, hlt⟩)) (hdΓ.trans hz)
    have hw' := bv_trans
      (bv_symm (branchNode_computes hI hT x₀ t₀ F hF name a hinside houtside
        tasks η α s hs)) (hdΓ.trans hw)
    exact (nativeNode_labels_properties hI hT x₀ t₀ F hF name a hinside houtside
      tasks hlt s z w hd hz' hw').1
  · subst α
    have hzw := local_decode_unique (nodeBound hI hT)
      (branchNode hI hT x₀ t₀ F hF name a hinside houtside tasks η β) hΓ hz hw
    subst w
    exact z.map.extends_refl

/-- A task and node label at the same stage already imply native capture;
no labelled predecessor history is required in the statement. -/
theorem branchNode_label_capture (α : O) (x : I) (z : NodeData I T)
    {Γ : 𝔹_collapse.{0}} (hΓ : ⊥ < Γ)
    (hx : Γ ≤ (tasks α).val =ᴮ check (code hI x))
    (hz : Γ ≤ branchNode hI hT x₀ t₀ F hF name a hinside houtside tasks η α =ᴮ
      check (code (nodeBound hI hT) z)) : x ∈ z.map.coordinates := by
  obtain ⟨s, d, hd, hdΓ, hs⟩ := exists_local_prefix_reading η α hΓ
  obtain ⟨n, e, he, hed, hn⟩ :=
    CollapsedRequirementPrefixes.exists_local_decode_countable (nodeBound hI hT)
      (fun β : Set.Iio α =>
        (nativeNode hI hT x₀ t₀ F hF name a hinside houtside tasks β.val
          (restrictPrefix β.property s)).val) hd
      (fun β => le_top.trans (nativeNode_mem hI hT x₀ t₀ F hF name a hinside houtside
        tasks β.val (restrictPrefix β.property s)))
  have hz' := bv_trans
    (bv_symm (hed.trans (branchNode_computes hI hT x₀ t₀ F hF name a hinside houtside
      tasks η α s hs))) ((hed.trans hdΓ).trans hz)
  exact (nativeNode_extends hI hT x₀ t₀ F hF name a hinside houtside tasks α s n
    he hn x z ((hed.trans hdΓ).trans hx) hz').2.1

theorem branchMapName_labels_extends {β α : O} (hβα : β ≤ α)
    (p q : CoordinatePartialAuto I) {Γ : 𝔹_collapse.{0}} (hΓ : ⊥ < Γ)
    (hp : Γ ≤ branchMapName hI hT x₀ t₀ F hF name a hinside houtside tasks η β =ᴮ
      check (code (coordinatePartialAuto_cardinal_le_continuum hI) p))
    (hq : Γ ≤ branchMapName hI hT x₀ t₀ F hF name a hinside houtside tasks η α =ᴮ
      check (code (coordinatePartialAuto_cardinal_le_continuum hI) q)) : q.Extends p := by
  obtain ⟨z, d, hd, hdΓ, hz⟩ := exists_local_decode (nodeBound hI hT) _ hΓ
    (le_top.trans (branchNode_mem hI hT x₀ t₀ F hF name a hinside houtside tasks η β))
  obtain ⟨w, e, he, hed, hw⟩ := exists_local_decode (nodeBound hI hT) _ hd
    (le_top.trans (branchNode_mem hI hT x₀ t₀ F hF name a hinside houtside tasks η α))
  have hzp : z.map = p := local_decode_unique (coordinatePartialAuto_cardinal_le_continuum hI)
    (branchMapName hI hT x₀ t₀ F hF name a hinside houtside tasks η β) hd
    (branchMapName_computes hI hT x₀ t₀ F hF name a hinside houtside tasks η β z hz)
    (hdΓ.trans hp)
  have hwq : w.map = q := local_decode_unique (coordinatePartialAuto_cardinal_le_continuum hI)
    (branchMapName hI hT x₀ t₀ F hF name a hinside houtside tasks η α) he
    (branchMapName_computes hI hT x₀ t₀ F hF name a hinside houtside tasks η α w hw)
    ((hed.trans hdΓ).trans hq)
  exact hzp ▸ hwq ▸ branchNode_labels_extends hI hT x₀ t₀ F hF name a hinside houtside
    tasks η hβα z w he (hed.trans hz) hw

/-- The actual pairwise coherent-label cover required by partial-map
completion, for every pair of ordered stages of an arbitrary Boolean branch. -/
theorem branchMapName_coherent (β α : O) (hβα : β ≤ α) : (⊤ : 𝔹_collapse.{0}) ≤
    ⨆ p : CoordinatePartialAuto I, ⨆ q : {q : CoordinatePartialAuto I // q.Extends p},
      (branchMapName hI hT x₀ t₀ F hF name a hinside houtside tasks η β =ᴮ
        check (code (coordinatePartialAuto_cardinal_le_continuum hI) p)) ⊓
      (branchMapName hI hT x₀ t₀ F hF name a hinside houtside tasks η α =ᴮ
        check (code (coordinatePartialAuto_cardinal_le_continuum hI) q.val)) := by
  apply FiniteCheck.le_of_locally_le
  intro Γ hΓ _
  obtain ⟨p, d, hd, hdΓ, hp⟩ := exists_local_decode _ _ hΓ
    (le_top.trans (branchMapName_mem hI hT x₀ t₀ F hF name a hinside houtside tasks η β))
  obtain ⟨q, e, he, hed, hq⟩ := exists_local_decode _ _ hd
    (le_top.trans (branchMapName_mem hI hT x₀ t₀ F hF name a hinside houtside tasks η α))
  have hext := branchMapName_labels_extends hI hT x₀ t₀ F hF name a hinside houtside
    tasks η hβα p q he (hed.trans hp) hq
  exact ⟨e, he, hed.trans hdΓ, le_iSup_of_le p
    (le_iSup_of_le ⟨q, hext⟩ (le_inf (hed.trans hp) hq))⟩

/-- A stage's actual task label forces a cover by partial maps containing
that coordinate. Global task coverage can subsequently be composed with it. -/
theorem branchMapName_stage_capture (α : O) (x : I) :
    ((tasks α).val =ᴮ check (code hI x)) ≤
      ⨆ p : {p : CoordinatePartialAuto I // x ∈ p.coordinates},
        branchMapName hI hT x₀ t₀ F hF name a hinside houtside tasks η α =ᴮ
          check (code (coordinatePartialAuto_cardinal_le_continuum hI) p.val) := by
  apply FiniteCheck.le_of_locally_le
  intro Γ hΓ hx
  obtain ⟨z, d, hd, hdΓ, hz⟩ := exists_local_decode (nodeBound hI hT) _ hΓ
    (le_top.trans (branchNode_mem hI hT x₀ t₀ F hF name a hinside houtside tasks η α))
  have hcap := branchNode_label_capture hI hT x₀ t₀ F hF name a hinside houtside
    tasks η α x z hd (hdΓ.trans hx) hz
  exact ⟨d, hd, hdΓ, le_iSup_of_le ⟨z.map, hcap⟩
    (branchMapName_computes hI hT x₀ t₀ F hF name a hinside houtside tasks η α z hz)⟩

end Scotts.Cohen.RelativeCosetTreeBranchCoherence
end Mod_Scotts_Cohen_RelativeCosetTreeBranchCoherence

section Mod_Scotts_Forcing_IsomorphismValues
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Exact internal isomorphism predicates and their realization by a covering
Boolean elementary correspondence. -/

open Fol bSet Lattice Erdos501.FOL
open scoped Flypitch

namespace Scotts.Forcing.IsomorphismValues

open BooleanArithmeticTruth Scotts.Arithmetic.Isomorphisms

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

noncomputable def value (C D : Code β) (f : bSet β) : β :=
  ElementaryMapValues.value C D f ⊓ is_surj C.domain D.domain f

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem isomorphismFormula_realize (C D : Code β) (f : bSet β) :
    boolean_realize_bounded_formula (S := V β)
      (.cons f (.cons D.mul (.cons D.add (.cons D.one (.cons D.zero (.cons D.domain
        (.cons C.mul (.cons C.add (.cons C.one (.cons C.zero (.cons C.domain .nil)))))))))))
      (tr isomorphismFormula) .nil = value C D f := by
  rw [isomorphismFormula, tr_inf, boolean_realize_bounded_formula_and,
    ElementaryMapValues.elementaryMapFormula_realize]
  simp only [Scotts.FOL.SetCardinality.ontoF, allIn, exIn, allF, exF, andF, impF,
    memF, appF, varT, pairT, tr_inf, tr, trT, FirstOrder.Language.Relations.boundedFormula₂,
    FirstOrder.Language.Relations.boundedFormula, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT,
    dif_pos, Matrix.cons_val_zero, Matrix.cons_val_one, boolean_realize_bounded_formula_and,
    boolean_realize_bounded_formula_mem', boolean_realize_bounded_formula,
    boolean_realize_bounded_term, DVec.nth, V_forall, imp_bot, compl_iInf, compl_compl]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem isomorphicFormula_realize (C D : Code β) :
    boolean_realize_bounded_formula (S := V β)
      (.cons D.mul (.cons D.add (.cons D.one (.cons D.zero (.cons D.domain
        (.cons C.mul (.cons C.add (.cons C.one (.cons C.zero (.cons C.domain .nil))))))))))
      (tr isomorphicFormula) .nil = ⨆ f : bSet β, value C D f := by
  simp only [isomorphicFormula, exF, tr_ex, boolean_realize_bounded_formula_ex, V_exists]
  apply iSup_congr; intro f
  change boolean_realize_bounded_formula (S := V β)
    (dvecOfCtx ![C.domain, C.zero, C.one, C.add, C.mul, D.domain, D.zero, D.one, D.add, D.mul, f])
    (tr (Scotts.FOL.Composition.predicateF isomorphismFormula
      ![varT 0, varT 1, varT 2, varT 3, varT 4,
        varT 5, varT 6, varT 7, varT 8, varT 9, varT 10] 11)) .nil = _
  rw [BooleanComposition.predicateF_realize]
  exact isomorphismFormula_realize C D f

theorem correspondence_isomorphic {C D : Code β} {Γ : β}
    (p : BooleanCorrespondences.Correspondence C D Γ)
    (hC : ∀ x : bSet β, Γ ⊓ (x ∈ᴮ C.domain) ≤ ⨆ r : p.pairs, x =ᴮ r.val.1)
    (hD : ∀ y : bSet β, Γ ⊓ (y ∈ᴮ D.domain) ≤ ⨆ r : p.pairs, y =ᴮ r.val.2) :
    Γ ≤ ⨆ f : bSet β, value C D f :=
  le_iSup_of_le p.graph (le_inf (p.graph_elementary hC) (p.graph_surjective hD))

end Scotts.Forcing.IsomorphismValues
end Mod_Scotts_Forcing_IsomorphismValues

section Mod_Scotts_Forcing_BooleanBackAndForth
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Well-founded Boolean back-and-forth along a schedule with countable
proper initial segments. Each stage is an actual elementary correspondence. -/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.BooleanCorrespondences.Correspondence

open BooleanArithmeticTruth BooleanTypeRealization

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]
variable {C D : Code β} {Γ : β}

def Task (C D : Code β) (Γ : β) :=
  {x : bSet β // Γ ≤ x ∈ᴮ C.domain} ⊕ {y : bSet β // Γ ≤ y ∈ᴮ D.domain}

def Covers (p : Correspondence C D Γ) : Task C D Γ → Prop
  | .inl x => ∃ y, (x.val, y) ∈ p.pairs
  | .inr y => ∃ x, (x, y.val) ∈ p.pairs

theorem Extends.nonempty {p q : Correspondence C D Γ} (h : q.Extends p)
    (hp : p.pairs.Nonempty) : q.pairs.Nonempty := ⟨hp.choose, h hp.choose_spec⟩

theorem Extends.covers {p q : Correspondence C D Γ} (h : q.Extends p)
    {t : Task C D Γ} (ht : p.Covers t) : q.Covers t := by
  cases t with
  | inl x => obtain ⟨y, hy⟩ := ht; exact ⟨y, h hy⟩
  | inr y => obtain ⟨x, hx⟩ := ht; exact ⟨x, h hx⟩

theorem exists_extension_task (p : Correspondence C D Γ)
    (hp : p.pairs.Countable) (hne : p.pairs.Nonempty)
    (hC : SignedRealization C Γ) (hD : SignedRealization D Γ) (t : Task C D Γ) :
    ∃ q : Correspondence C D Γ, q.Extends p ∧ q.pairs.Countable ∧ q.Covers t := by
  cases t with
  | inl x => exact exists_extension_source p hp hne hD x.val x.property
  | inr y => exact exists_extension_target p hp hne hC y.val y.property

section Schedule

variable {ι : Type*} [LinearOrder ι] [WellFoundedLT ι]
variable [∀ i : ι, Countable (Set.Iio i)]
variable (p₀ : Correspondence C D Γ) (hp₀ : p₀.pairs.Countable) (hne₀ : p₀.pairs.Nonempty)
variable (hC : SignedRealization C Γ) (hD : SignedRealization D Γ)
variable (tasks : ι → Task C D Γ)

def InitialGood (i : ι) (prev : ∀ j, j < i → Correspondence C D Γ) : Prop :=
  (∀ j : Set.Iio i, (prev j.val j.property).pairs.Countable) ∧
  (∀ j : Set.Iio i, (prev j.val j.property).Extends p₀) ∧
  (∀ j k : Set.Iio i, j ≤ k → (prev k.val k.property).Extends (prev j.val j.property))

noncomputable def scheduledStep (i : ι)
    (prev : ∀ j, j < i → Correspondence C D Γ) : Correspondence C D Γ := by
  classical
  exact if hg : InitialGood p₀ i prev then
    let q := unionWithBase p₀ (fun j : Set.Iio i => prev j.val j.property)
      hg.2.1 (fun {j k} h => hg.2.2 j k h)
    (q.exists_extension_task (unionWithBase_countable _ _ _ _ hp₀ hg.1)
      ((unionWithBase_extends_base _ _ _ _).nonempty hne₀) hC hD (tasks i)).choose
  else p₀

omit [WellFoundedLT ι] in
theorem scheduledStep_spec (i : ι) (prev : ∀ j, j < i → Correspondence C D Γ)
    (hg : InitialGood p₀ i prev) :
    let q := scheduledStep p₀ hp₀ hne₀ hC hD tasks i prev
    q.pairs.Countable ∧ q.Extends p₀ ∧ q.Covers (tasks i) ∧
      ∀ j : Set.Iio i, q.Extends (prev j.val j.property) := by
  classical
  let u := unionWithBase p₀ (fun j : Set.Iio i => prev j.val j.property)
    hg.2.1 (fun {j k} h => hg.2.2 j k h)
  have hs := (u.exists_extension_task (unionWithBase_countable _ _ _ _ hp₀ hg.1)
    ((unionWithBase_extends_base _ _ _ _).nonempty hne₀) hC hD (tasks i)).choose_spec
  dsimp only [scheduledStep]
  rw [dif_pos hg]
  exact ⟨hs.2.1, hs.1.trans (unionWithBase_extends_base _ _ _ _), hs.2.2,
    fun j => hs.1.trans (unionWithBase_extends _ _ _ _ j)⟩

noncomputable def scheduledStage : ι → Correspondence C D Γ :=
  wellFounded_lt.fix (scheduledStep p₀ hp₀ hne₀ hC hD tasks)

theorem scheduledStage_eq (i : ι) :
    scheduledStage p₀ hp₀ hne₀ hC hD tasks i =
      scheduledStep p₀ hp₀ hne₀ hC hD tasks i
        (fun j _ => scheduledStage p₀ hp₀ hne₀ hC hD tasks j) :=
  WellFounded.fix_eq _ _ _

theorem scheduledStage_properties (i : ι) :
    let q := scheduledStage p₀ hp₀ hne₀ hC hD tasks i
    q.pairs.Countable ∧ q.Extends p₀ ∧ q.Covers (tasks i) ∧
      ∀ j, j < i → q.Extends (scheduledStage p₀ hp₀ hne₀ hC hD tasks j) := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have hg : InitialGood p₀ i (fun j _ => scheduledStage p₀ hp₀ hne₀ hC hD tasks j) := by
      refine ⟨fun j => (ih j.val j.property).1, fun j => (ih j.val j.property).2.1, ?_⟩
      intro j k hjk
      rcases lt_or_eq_of_le hjk with hjk | hjk
      · exact (ih k.val k.property).2.2.2 j.val hjk
      · subst k
        exact (scheduledStage p₀ hp₀ hne₀ hC hD tasks j.val).extends_refl
    have hs := scheduledStep_spec p₀ hp₀ hne₀ hC hD tasks i _ hg
    rw [scheduledStage_eq p₀ hp₀ hne₀ hC hD tasks i]
    exact ⟨hs.1, hs.2.1, hs.2.2.1, fun j hj => hs.2.2.2 ⟨j, hj⟩⟩

theorem scheduledStage_monotone : ∀ ⦃i j : ι⦄, i ≤ j →
    (scheduledStage p₀ hp₀ hne₀ hC hD tasks j).Extends
      (scheduledStage p₀ hp₀ hne₀ hC hD tasks i) := by
  intro i j hij
  rcases lt_or_eq_of_le hij with hij | hij
  · exact (scheduledStage_properties p₀ hp₀ hne₀ hC hD tasks j).2.2.2 i hij
  · subst j
    exact (scheduledStage p₀ hp₀ hne₀ hC hD tasks i).extends_refl

noncomputable def scheduledUnion : Correspondence C D Γ :=
  unionWithBase p₀ (scheduledStage p₀ hp₀ hne₀ hC hD tasks)
    (fun i => (scheduledStage_properties p₀ hp₀ hne₀ hC hD tasks i).2.1)
    (scheduledStage_monotone p₀ hp₀ hne₀ hC hD tasks)

theorem scheduledUnion_covers (i : ι) :
    (scheduledUnion p₀ hp₀ hne₀ hC hD tasks).Covers (tasks i) :=
  (unionWithBase_extends _ _ _ _ i).covers
    (scheduledStage_properties p₀ hp₀ hne₀ hC hD tasks i).2.2.1

end Schedule
end Scotts.Forcing.BooleanCorrespondences.Correspondence
end Mod_Scotts_Forcing_BooleanBackAndForth

section Mod_Scotts_Forcing_BooleanNaturalTheory
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Transfer of genuine finite arithmetic truths from the standard naturals
to every actual internally elementary extension, including mixed parameters. -/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.BooleanNaturalTheory

open BooleanArithmeticTruth ArithmeticCheckSets ArithmeticOperations
open AssignmentLocalization Scotts.Arithmetic.SyntaxTrees
open NaturalArithmeticSatisfaction ArithmeticTermCertificates

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

theorem canonical_tree (p : FormulaTree) {n : ℕ}
    (v : Fin n → Scotts.Arithmetic.NaturalNumbers.code.{0}.domain) :
    formulaTruth (canonical : Code β) p (fun i => name (v i).val) =
      truth (p.Realize Scotts.Arithmetic.NaturalNumbers.code.{0} v) := by
  have hc := ArithmeticFormulaConstruction.satisfactionFormula_ground (β := β)
    Scotts.Arithmetic.NaturalNumbers.code.{0} p v
  have he := formula_value_congr_top
    (.cons (tupleGraph (fun i => name (v i).val)) (.cons (check (domainP n)) (.cons (name p.code)
      (.cons (name Scotts.Arithmetic.NaturalNumbers.code.{0}.mul) (.cons (name Scotts.Arithmetic.NaturalNumbers.code.{0}.add)
        (.cons (name Scotts.Arithmetic.NaturalNumbers.code.{0}.one) (.cons (name Scotts.Arithmetic.NaturalNumbers.code.{0}.zero)
          (.cons (name Scotts.Arithmetic.NaturalNumbers.code.{0}.domain) .nil))))))))
    (.cons (tupleGraph (fun i => name (v i).val)) (.cons (check (domainP n)) (.cons (name p.code)
      (.cons (canonical : Code β).mul (.cons canonical.add (.cons canonical.one
        (.cons canonical.zero (.cons canonical.domain .nil))))))))
    (by
      intro i; fin_cases i
      · exact bv_refl
      · exact bv_refl
      · exact bv_refl
      · exact checked_multiplication
      · exact checked_addition
      · exact bv_symm (numeral_name 1)
      · exact bv_symm (numeral_name 0)
      · exact name_omega)
    (Erdos501.FOL.tr Scotts.Arithmetic.Satisfaction.satisfactionFormula)
  have hv (i) : (⊤ : β) ≤ name (v i).val ∈ᴮ (canonical : Code β).domain :=
    subst_congr_mem_right' name_omega (name_mem_of_mem (v i).property)
  have ht := BooleanArithmeticFormulaConstruction.satisfactionFormula_eq_formulaTruth
    (canonical : Code β) p (fun i => name (v i).val) hv
  simp only [top_inf_eq] at ht
  exact ht.symm.trans (he.symm.trans hc)

def allMany : ℕ → FormulaTree → FormulaTree
  | 0, p => p
  | n + 1, p => allMany n (.all p)

theorem allMany_realize (c : Scotts.Arithmetic.SetCodes.Code.{0}) (n : ℕ) (p : FormulaTree) :
    (allMany n p).Realize c (Fin.elim0 : Fin 0 → c.domain) ↔
      ∀ v : Fin n → c.domain, p.Realize c v := by
  induction n generalizing p with
  | zero =>
    constructor
    · intro h v; simpa only [allMany, Subsingleton.elim v Fin.elim0] using h
    · intro h; exact h Fin.elim0
  | succ n ih =>
    rw [allMany, ih]
    constructor
    · intro h v
      have hv := h (Fin.init v) (v (Fin.last n))
      simpa only [Fin.snoc_init_self] using hv
    · intro h v x
      exact h (Fin.snoc v x)

theorem allMany_elim (C : Code β) (n : ℕ) (p : FormulaTree) (v : Fin n → bSet β) {Γ : β}
    (h : Γ ≤ formulaTruth C (allMany n p) (Fin.elim0 : Fin 0 → bSet β))
    (hv : ∀ i, Γ ≤ v i ∈ᴮ C.domain) : Γ ≤ formulaTruth C p v := by
  induction n generalizing p with
  | zero => simpa only [allMany, Subsingleton.elim v Fin.elim0] using h
  | succ n ih =>
    have hh := ih (.all p) (Fin.init v) h (fun i => hv i.castSucc)
    have he := (le_inf (hh.trans (iInf_le _ (v (Fin.last n)))) (hv (Fin.last n))).trans bv_imp_elim
    simpa only [Fin.snoc_init_self] using he

/-- Every actual arithmetic sentence true of the canonical naturals transfers
through the internally quantified elementary-map formula. -/
theorem transfer_sentence {C : Code β} {f : bSet β} {Γ : β}
    (hf : Γ ≤ ElementaryMapValues.value canonical C f) (p : FormulaTree)
    (hp : p.Realize Scotts.Arithmetic.NaturalNumbers.code.{0} (Fin.elim0 : Fin 0 → _)) :
    Γ ≤ formulaTruth C p (Fin.elim0 : Fin 0 → bSet β) := by
  have ht : (⊤ : β) ≤ formulaTruth canonical p (Fin.elim0 : Fin 0 → bSet β) := by
    have h := canonical_tree (β := β) p (Fin.elim0 : Fin 0 → _)
    have he : (fun i : Fin 0 => name ((Fin.elim0 i : Scotts.Arithmetic.NaturalNumbers.code.{0}.domain)).val) =
        (Fin.elim0 : Fin 0 → bSet β) := Subsingleton.elim _ _
    rw [he] at h
    rw [h]; simp only [truth, if_pos hp, le_refl]
  have he := ElementaryMapExtraction.tuples_preserved hf p
    (Fin.elim0 : Fin 0 → bSet β) (Fin.elim0 : Fin 0 → bSet β)
    (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
  exact ((le_inf le_rfl (le_top.trans ht)).trans_eq he).trans inf_le_right

/-- Universal closure transfers truths to all mixed tuples in the extension,
not just to its named standard elements. -/
theorem transfer_universal {C : Code β} {f : bSet β} {Γ : β}
    (hf : Γ ≤ ElementaryMapValues.value canonical C f) {n : ℕ} (p : FormulaTree)
    (hp : ∀ v : Fin n → Scotts.Arithmetic.NaturalNumbers.code.{0}.domain,
      p.Realize Scotts.Arithmetic.NaturalNumbers.code.{0} v)
    (v : Fin n → bSet β) (hv : ∀ i, Γ ≤ v i ∈ᴮ C.domain) : Γ ≤ formulaTruth C p v :=
  allMany_elim C n p v (transfer_sentence hf (allMany n p) ((allMany_realize _ n p).mpr hp)) hv

end Scotts.Forcing.BooleanNaturalTheory
end Mod_Scotts_Forcing_BooleanNaturalTheory

section Mod_Scotts_Forcing_ElementaryMapComposition
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Composition of actual named elementary maps, using finite-tuple
extraction and the internally quantified elementary-map predicate. -/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.ElementaryMapComposition

open BooleanArithmeticTruth ElementaryMapValues

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

theorem value_comp {C D E : Code β} {f g : bSet β} {Γ : β}
    (hf : Γ ≤ ElementaryMapValues.value C D f)
    (hg : Γ ≤ ElementaryMapValues.value D E g) :
    ∃ h : bSet β, Γ ≤ ElementaryMapValues.value C E h := by
  classical
  have hff := (hf.trans inf_le_left).trans (AssignmentLocalization.assignmentValue_le_is_function _ _ _)
  have hgf := (hg.trans inf_le_left).trans (AssignmentLocalization.assignmentValue_le_is_function _ _ _)
  let h := function_comp hff hgf
  refine ⟨h, ElementaryMapConstruction.value_of_tuples C E h function_comp_is_function ?_⟩
  intro n p v w Δ hΔ hv hw hmap
  have hex (i : Fin n) : ∃ y : bSet β, Δ ≤ y ∈ᴮ D.domain ∧
      Δ ≤ pair (v i) y ∈ᴮ f ∧ Δ ≤ pair y (w i) ∈ᴮ g := by
    have hi := (mem_is_func'_comp_iff (is_func'_of_is_function hff)
      (is_func'_of_is_function hgf)).mp (hmap i)
    obtain ⟨y, hy⟩ := exists_convert hi.2.2
      (B_ext_inf B_ext_mem_left (B_ext_inf B_ext_pair_mem_right B_ext_pair_mem_left))
    exact ⟨y, hy.trans inf_le_left, hy.trans (inf_le_right.trans inf_le_left),
      hy.trans (inf_le_right.trans inf_le_right)⟩
  choose u hu hfu hgu using hex
  exact (ElementaryMapExtraction.tuples_preserved (hΔ.trans hf) p v u hv hu hfu).trans
    (ElementaryMapExtraction.tuples_preserved (hΔ.trans hg) p u w hu hw hgu)

end Scotts.Forcing.ElementaryMapComposition
end Mod_Scotts_Forcing_ElementaryMapComposition

section Mod_Scotts_Cohen_ProductUniformizationRecipes
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Functional recipes with an explicit left parameter and actual open-code
tables. Conditional covariance retains the original Boolean condition. -/

open Fol bSet Lattice
open scoped Flypitch

namespace Scotts.Cohen.ProductUniformizationRecipes

set_option backward.isDefEq.respectTransparency false

open Scotts.Forcing GroundStructure OpenReading ProductUniformizationWitnesses
variable {β : Type} [NontrivialCompleteBooleanAlgebra β] {n : ℕ}

noncomputable def readTable (O : ℕ → bSet β) (x : bSet β) : bSet β :=
  realName (fun n => openValue (O n) x)

theorem readTable_congr (O : ℕ → bSet β) (x z : bSet β) {Γ : β}
    (h : Γ ≤ x =ᴮ z) : Γ ≤ readTable O x =ᴮ readTable O z := by
  apply realName_eq_below
  intro n
  exact ext_inf_eq_of_eq (openValue_ext_real (O n)) x z Γ h

theorem readTable_tables_congr (O P : ℕ → bSet β) (x : bSet β) {Γ : β}
    (h : ∀ n, Γ ≤ O n =ᴮ P n) : Γ ≤ readTable O x =ᴮ readTable P x := by
  apply realName_eq_below
  intro n
  exact ext_inf_eq_of_eq (openValue_ext_code x) _ _ Γ (h n)

theorem readTable_covariance (σ : β ≃o β) (O : ℕ → bSet β) (x : bSet β) :
    readTable (fun n => mapName σ (O n)) (mapName σ x) = mapName σ (readTable O x) := by
  rw [readTable, readTable, mapName_realName]
  congr 1
  funext n
  exact openValue_mapName σ (O n) x

noncomputable def witnessValue (φ : bounded_formula L_ZFC (n + 2)) (p : DVec PSet n)
    (ℓ : bSet β) (O : ℕ → bSet β) (Y R x y : bSet β) : β :=
  uniqueValue φ p ℓ (readTable O x) y ⊓ ((y ∈ᴮ Y) ⊓ (pair x y ∈ᴮ R))

theorem witnessValue_ext_left (φ : bounded_formula L_ZFC (n + 2)) (p : DVec PSet n)
    (ℓ : bSet β) (O : ℕ → bSet β) (Y R y : bSet β) :
    B_ext (fun x => witnessValue φ p ℓ O Y R x y) := by
  apply B_ext_inf _ (B_ext_inf B_ext_const B_ext_pair_mem_left)
  intro x z
  exact (le_inf (readTable_congr O x z inf_le_left) inf_le_right).trans
    (uniqueValue_ext_real φ p ℓ y _ _)

theorem witnessValue_ext_right (φ : bounded_formula L_ZFC (n + 2)) (p : DVec PSet n)
    (ℓ : bSet β) (O : ℕ → bSet β) (Y R x : bSet β) :
    B_ext (witnessValue φ p ℓ O Y R x) :=
  B_ext_inf (uniqueValue_ext_witness φ p ℓ (readTable O x))
    (B_ext_inf B_ext_mem_left B_ext_pair_mem_right)

theorem witnessValue_unique (φ : bounded_formula L_ZFC (n + 2)) (p : DVec PSet n)
    (ℓ : bSet β) (O : ℕ → bSet β) (Y R x y z : bSet β) :
    witnessValue φ p ℓ O Y R x y ⊓ witnessValue φ p ℓ O Y R x z ≤ y =ᴮ z := by
  apply bv_symm
  exact (le_inf (inf_le_left.trans (inf_le_left.trans (inf_le_right.trans (iInf_le _ z))))
    (inf_le_right.trans (inf_le_left.trans inf_le_left))).trans bv_imp_elim

theorem witnessValue_relation (φ : bounded_formula L_ZFC (n + 2)) (p : DVec PSet n)
    (ℓ : bSet β) (O : ℕ → bSet β) (Y R x y : bSet β) :
    witnessValue φ p ℓ O Y R x y ≤ pair x y ∈ᴮ R := inf_le_right.trans inf_le_right

theorem witnessValue_covariance (σ : β ≃o β)
    (φ : bounded_formula L_ZFC (n + 2)) (p : DVec PSet n)
    (ℓ : bSet β) (O : ℕ → bSet β) (Y R x y : bSet β) :
    witnessValue φ p (mapName σ ℓ) (fun n => mapName σ (O n))
      (mapName σ Y) (mapName σ R) (mapName σ x) (mapName σ y) =
        σ (witnessValue φ p ℓ O Y R x y) := by
  unfold witnessValue
  rw [readTable_covariance, uniqueValue_covariance, ← Expanded.mapName_pair,
    mapName_mem, mapName_mem, map_inf, map_inf]

theorem witnessValue_congr_below
    (φ : bounded_formula L_ZFC (n + 2)) (p : DVec PSet n)
    (ℓ k : bSet β) (O P : ℕ → bSet β) (Y Y' R R' x y : bSet β) (Γ : β)
    (hℓ : Γ ≤ ℓ =ᴮ k) (hO : ∀ n, Γ ≤ O n =ᴮ P n)
    (hY : Γ ≤ Y =ᴮ Y') (hR : Γ ≤ R =ᴮ R') :
    Γ ⊓ witnessValue φ p ℓ O Y R x y = Γ ⊓ witnessValue φ p k P Y' R' x y := by
  have h₀ := ext_inf_eq_of_eq (uniqueValue_ext_parameter φ p (readTable O x) y) ℓ k Γ hℓ
  have h₁ := ext_inf_eq_of_eq (uniqueValue_ext_real φ p k y)
    (readTable O x) (readTable P x) Γ (readTable_tables_congr O P x hO)
  have h₂ := ext_inf_eq_of_eq (B_ext_mem_right (x := y)) Y Y' Γ hY
  have h₃ := ext_inf_eq_of_eq (B_ext_mem_right (x := pair x y)) R R' Γ hR
  have hd (a b c : β) : Γ ⊓ (a ⊓ (b ⊓ c)) = (Γ ⊓ a) ⊓ ((Γ ⊓ b) ⊓ (Γ ⊓ c)) :=
    (inf_inf_distrib_left Γ a (b ⊓ c)).trans
      (congrArg ((Γ ⊓ a) ⊓ ·) (inf_inf_distrib_left Γ b c))
  unfold witnessValue
  rw [hd (uniqueValue φ p ℓ (readTable O x) y) (y ∈ᴮ Y) (pair x y ∈ᴮ R),
    hd (uniqueValue φ p k (readTable P x) y) (y ∈ᴮ Y') (pair x y ∈ᴮ R'), h₀, h₁, h₂, h₃]

theorem witnessValue_covariance_below (σ : β ≃o β)
    (φ : bounded_formula L_ZFC (n + 2)) (p : DVec PSet n)
    (ℓ : bSet β) (O : ℕ → bSet β) (Y R : bSet β) (Γ : β)
    (hℓ : Γ ≤ mapName σ ℓ =ᴮ ℓ) (hO : ∀ n, Γ ≤ mapName σ (O n) =ᴮ O n)
    (hY : Γ ≤ mapName σ Y =ᴮ Y) (hR : Γ ≤ mapName σ R =ᴮ R) (x y : bSet β) :
    Γ ⊓ witnessValue φ p ℓ O Y R (mapName σ x) (mapName σ y) =
      Γ ⊓ σ (witnessValue φ p ℓ O Y R x y) :=
  (witnessValue_congr_below φ p (mapName σ ℓ) ℓ (fun n => mapName σ (O n)) O
    (mapName σ Y) Y (mapName σ R) R (mapName σ x) (mapName σ y) Γ
    hℓ hO hY hR).symm.trans
      (congrArg (Γ ⊓ ·) (witnessValue_covariance σ φ p ℓ O Y R x y))

theorem available_eq_goodValue (φ : bounded_formula L_ZFC (n + 2)) (p : DVec PSet n)
    (ℓ : bSet β) (O : ℕ → bSet β) (Y R x : bSet β) :
    (⨆ y : bSet β, witnessValue φ p ℓ O Y R x y) =
      goodValue φ p ℓ Y R x (readTable O x) := rfl

end Scotts.Cohen.ProductUniformizationRecipes
end Mod_Scotts_Cohen_ProductUniformizationRecipes

section Mod_Scotts_Cohen_RelativeCosetTreeBranchCompletion
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Completed automorphisms of the actual Boolean branches

Each actual branch's coherent partial-map names have a full relative
completion. Coordinate coverage makes those completions agree on every
condition on which the branches agree, irrespective of how the individual
completions were chosen.
-/

open bSet collapse_algebra
open scoped Flypitch

namespace Scotts.Cohen.RelativeCosetTreeBranchCompletion

open Scotts.Forcing ProductRelativeOrbit RelativeConjugacyKernels
open RelativeCosetTree RelativeCosetTreeConstruction RelativeCosetTreeBranchCoherence
open CollapsedRequirementSchedule CollapseCountableRecursion

variable {I T O : Type} [LinearOrder O]

local instance treeCompletionCollapseTopology :
    TopologicalSpace (CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals) :=
  Flypitch.collapseSpace CollapseCohen.GroundOmegaOne CollapseCohen.GroundReals

variable [Uncountable I] [WellFoundedLT O] [Nonempty O] [∀ α : O, Countable (Set.Iio α)]
  (hI : Cardinal.mk I ≤ Cardinal.continuum) (hT : Cardinal.mk T ≤ Cardinal.continuum)
  (x₀ : I) (t₀ : T) (F : T → RelativeGroup I) (hF : IsLocallyGenericFamily F)
  (name : bSet (CollapseCohen.Algebra I)) (a : 𝔹_collapse.{0})
  (hinside : ∀ s : Set T, s.Countable → ∃ i, i ∉ s ∧
    a ≤ orbitEq (CollapseCohen.collapseEmbedding I) name (F i) 1)
  (houtside : ∀ C : SmallFactor I, ∀ r : C.val ≃o C.val,
    ∀ s : Set T, s.Countable → ∃ i, i ∉ s ∧
      a ⊓ orbitEq (CollapseCohen.collapseEmbedding I) name (F i) 1 = ⊥ ∧
      ∀ b : C.val, (F i).val (CollapseCohen.cohenEmbedding I b.val) =
        CollapseCohen.cohenEmbedding I (r b).val)
  (tasks : O → TotalName hI)

noncomputable def branchAuto (η : O → 𝔹_collapse.{0}) : RelativeGroup I :=
  (CollapsedPartialAutoLimits.exists_completion hI (CoordinatePartialAuto.empty I)
    (branchMapName hI hT x₀ t₀ F hF name a hinside houtside tasks η)
    (branchMapName_mem hI hT x₀ t₀ F hF name a hinside houtside tasks η)
    (branchMapName_coherent hI hT x₀ t₀ F hF name a hinside houtside tasks η)).choose

theorem branchAuto_agrees (η : O → 𝔹_collapse.{0}) (α : O)
    (p : CoordinatePartialAuto I) (Γ : 𝔹_collapse.{0})
    (hp : Γ ≤ branchMapName hI hT x₀ t₀ F hF name a hinside houtside tasks η α =ᴮ
      check (code (coordinatePartialAuto_cardinal_le_continuum hI) p))
    (b : coordinateFactor p.coordinates) :
    CollapseCohen.collapseEmbedding I Γ ⊓
        (branchAuto hI hT x₀ t₀ F hF name a hinside houtside tasks η).val
          (CollapseCohen.cohenEmbedding I b.val) =
      CollapseCohen.collapseEmbedding I Γ ⊓ CollapseCohen.cohenEmbedding I (p.iso b).val :=
  (CollapsedPartialAutoLimits.exists_completion hI (CoordinatePartialAuto.empty I)
    (branchMapName hI hT x₀ t₀ F hF name a hinside houtside tasks η)
    (branchMapName_mem hI hT x₀ t₀ F hF name a hinside houtside tasks η)
    (branchMapName_coherent hI hT x₀ t₀ F hF name a hinside houtside tasks η)).choose_spec α p Γ hp b

variable (hcover : ∀ x : I, (⊤ : 𝔹_collapse.{0}) ≤
  ⨆ α : O, (tasks α).val =ᴮ check (code hI x))

include hcover in
omit [Nonempty O] in
theorem branchMapName_capture (η : O → 𝔹_collapse.{0}) (x : I) :
    (⊤ : 𝔹_collapse.{0}) ≤ ⨆ α : O,
      ⨆ p : {p : CoordinatePartialAuto I // x ∈ p.coordinates},
        branchMapName hI hT x₀ t₀ F hF name a hinside houtside tasks η α =ᴮ
          check (code (coordinatePartialAuto_cardinal_le_continuum hI) p.val) := by
  apply (hcover x).trans
  apply iSup_le
  intro α
  exact (branchMapName_stage_capture hI hT x₀ t₀ F hF name a hinside houtside tasks η α x).trans
    (le_iSup_of_le α le_rfl)

include hcover in
/-- Completed actions agree on the full product below branch agreement. -/
theorem branchAuto_locality (η ζ : O → 𝔹_collapse.{0}) (z : CollapseCohen.Algebra I) :
    CollapseCohen.collapseEmbedding I (BooleanBranchDiagonal.branchEq η ζ) ⊓
        (branchAuto hI hT x₀ t₀ F hF name a hinside houtside tasks η).val z =
      CollapseCohen.collapseEmbedding I (BooleanBranchDiagonal.branchEq η ζ) ⊓
        (branchAuto hI hT x₀ t₀ F hF name a hinside houtside tasks ζ).val z := by
  apply RelativeBranchLocality.cut_eq_of_name_eq
    (coordinatePartialAuto_cardinal_le_continuum hI) _ _ _
    (branchMapName hI hT x₀ t₀ F hF name a hinside houtside tasks η)
    (branchMapName hI hT x₀ t₀ F hF name a hinside houtside tasks ζ)
  · intro α p b
    exact branchAuto_agrees hI hT x₀ t₀ F hF name a hinside houtside tasks η α p _ le_rfl b
  · intro α p b
    exact branchAuto_agrees hI hT x₀ t₀ F hF name a hinside houtside tasks ζ α p _ le_rfl b
  · intro α
    exact (BooleanBranchPrefixes.branchEq_le_prefixEq η ζ α).trans
      (branchMapName_prefix_congr hI hT x₀ t₀ F hF name a hinside houtside tasks η ζ α)
  · intro x
    exact le_top.trans (branchMapName_capture hI hT x₀ t₀ F hF name a hinside houtside tasks hcover η x)

include hcover in
theorem branchAuto_orbit_locality (η ζ : O → 𝔹_collapse.{0}) :
    BooleanBranchDiagonal.branchEq η ζ ≤
      orbitEq (CollapseCohen.collapseEmbedding I) name
        (branchAuto hI hT x₀ t₀ F hF name a hinside houtside tasks η)
        (branchAuto hI hT x₀ t₀ F hF name a hinside houtside tasks ζ) :=
  (le_orbitEq_iff _ _ _ _ _).mpr
    (mapName_eq_of_local_agreement _ _ _
      (branchAuto_locality hI hT x₀ t₀ F hF name a hinside houtside tasks hcover η ζ) name)

end Scotts.Cohen.RelativeCosetTreeBranchCompletion
end Mod_Scotts_Cohen_RelativeCosetTreeBranchCompletion

section Mod_Scotts_Forcing_BooleanAlephOneUniqueness
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Internal uniqueness from a common elementary natural-number copy and
ground-aleph-one enumerations. Mixed members are covered up to Boolean equality. -/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.BooleanAlephOneUniqueness

open BooleanArithmeticTruth BooleanCorrespondences BooleanTypeRealization

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

theorem isomorphic_of_families {C D : Code β} {Γ : β} {J : Type}
    (hJ : Cardinal.mk J = Cardinal.aleph 1)
    (v w : J → bSet β)
    (hv : Γ ≤ C.domain =ᴮ Scotts.Cohen.familyName v)
    (hw : Γ ≤ D.domain =ᴮ Scotts.Cohen.familyName w)
    (p₀ : Correspondence C D Γ) (hp₀ : p₀.pairs.Countable) (hne₀ : p₀.pairs.Nonempty)
    (hC : SignedRealization C Γ) (hD : SignedRealization D Γ) :
    Γ ≤ ⨆ f : bSet β, IsomorphismValues.value C D f := by
  classical
  let I := (Cardinal.aleph 1 : Cardinal.{0}).ord.ToType
  have hI : Cardinal.mk I = Cardinal.aleph 1 := Cardinal.mk_ord_toType _
  let : ∀ i : I, Countable (Set.Iio i) := fun i =>
    Cardinal.mk_le_aleph0_iff.mp (Cardinal.lt_aleph_one_iff.mp (by
      have h := Cardinal.mk_Iio_lt i (by simp [I])
      simpa only [hI] using h))
  have hsum : Cardinal.mk (J ⊕ J) = Cardinal.aleph 1 := by
    rw [Cardinal.mk_sum, hJ]
    simpa only [Cardinal.lift_id] using Cardinal.add_eq_self (Cardinal.aleph0_le_aleph 1)
  obtain ⟨e⟩ := Cardinal.eq.mp (hI.trans hsum.symm)
  have hvm (j) : Γ ≤ v j ∈ᴮ C.domain := by
    apply (le_inf (bv_symm hv) _).trans (B_ext_mem_right _ _)
    change Γ ≤ v j ∈ᴮ Scotts.Cohen.familyName v
    rw [Scotts.Cohen.mem_familyName]
    exact le_iSup_of_le j bv_refl
  have hwm (j) : Γ ≤ w j ∈ᴮ D.domain := by
    apply (le_inf (bv_symm hw) _).trans (B_ext_mem_right _ _)
    change Γ ≤ w j ∈ᴮ Scotts.Cohen.familyName w
    rw [Scotts.Cohen.mem_familyName]
    exact le_iSup_of_le j bv_refl
  let tasks : I → Correspondence.Task C D Γ := fun i =>
    (e i).elim (fun j => .inl ⟨v j, hvm j⟩) (fun j => .inr ⟨w j, hwm j⟩)
  let p := Correspondence.scheduledUnion p₀ hp₀ hne₀ hC hD tasks
  have hvp (j : J) : ∃ y, (v j, y) ∈ p.pairs := by
    obtain ⟨i, hi⟩ := e.surjective (.inl j)
    have h := Correspondence.scheduledUnion_covers p₀ hp₀ hne₀ hC hD tasks i
    have ht : tasks i = .inl ⟨v j, hvm j⟩ := by dsimp only [tasks]; rw [hi]; rfl
    rw [ht] at h
    exact h
  have hwp (j : J) : ∃ x, (x, w j) ∈ p.pairs := by
    obtain ⟨i, hi⟩ := e.surjective (.inr j)
    have h := Correspondence.scheduledUnion_covers p₀ hp₀ hne₀ hC hD tasks i
    have ht : tasks i = .inr ⟨w j, hwm j⟩ := by dsimp only [tasks]; rw [hi]; rfl
    rw [ht] at h
    exact h
  apply IsomorphismValues.correspondence_isomorphic p
  · intro x
    have h : Γ ⊓ (x ∈ᴮ C.domain) ≤ x ∈ᴮ Scotts.Cohen.familyName v :=
      (le_inf (inf_le_left.trans hv) inf_le_right).trans (B_ext_mem_right _ _)
    rw [Scotts.Cohen.mem_familyName] at h
    apply h.trans; apply iSup_le; intro j
    obtain ⟨y, hy⟩ := hvp j
    exact le_iSup_of_le ⟨(v j, y), hy⟩ le_rfl
  · intro x
    have h : Γ ⊓ (x ∈ᴮ D.domain) ≤ x ∈ᴮ Scotts.Cohen.familyName w :=
      (le_inf (inf_le_left.trans hw) inf_le_right).trans (B_ext_mem_right _ _)
    rw [Scotts.Cohen.mem_familyName] at h
    apply h.trans; apply iSup_le; intro j
    obtain ⟨y, hy⟩ := hwp j
    exact le_iSup_of_le ⟨(y, w j), hy⟩ le_rfl

theorem isomorphic_of_small {C D : Code β} {f g : bSet β} {Γ : β}
    (hf : Γ ≤ ElementaryMapValues.value canonical C f)
    (hg : Γ ≤ ElementaryMapValues.value canonical D g)
    (hC : Γ ≤ ArithmeticRowValues.saturated C) (hD : Γ ≤ ArithmeticRowValues.saturated D)
    (hcardC : Γ ≤ injects_into C.domain (check (PSet.card_ex (Cardinal.aleph 1))))
    (hcardD : Γ ≤ injects_into D.domain (check (PSet.card_ex (Cardinal.aleph 1)))) :
    Γ ≤ ⨆ h : bSet β, IsomorphismValues.value C D h := by
  obtain ⟨p₀, hp₀, hne₀⟩ := ElementaryMapExtraction.exists_natural_correspondence hf hg
  obtain ⟨v, hv⟩ := Enumeration.exists_familyName_of_injects_into _ C.domain _ hcardC
    (ElementaryMapExtraction.naturalImage_mem C f hf 0)
  obtain ⟨w, hw⟩ := Enumeration.exists_familyName_of_injects_into _ D.domain _ hcardD
    (ElementaryMapExtraction.naturalImage_mem D g hg 0)
  apply isomorphic_of_families (PSet.mk_type_mk_eq'' (κ := Cardinal.aleph 1)
    (H_inf := Cardinal.aleph0_le_aleph 1)) v w hv hw p₀ hp₀ hne₀
    (signedRealization_of_saturated C hC) (signedRealization_of_saturated D hD)

end Scotts.Forcing.BooleanAlephOneUniqueness
end Mod_Scotts_Forcing_BooleanAlephOneUniqueness

section Mod_Scotts_Forcing_BooleanOrderTypes
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Actual arithmetic syntax for strict order and its Boolean interpretation.
The quantified order witness is an arithmetic variable, not an extra relation. -/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.BooleanOrderTypes

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open BooleanArithmeticTruth ArithmeticCheckSets BooleanArithmeticCongruence
open Scotts.Arithmetic.SyntaxTrees

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

def neg (p : FormulaTree) : FormulaTree := .imp p .falsum
def ex (p : FormulaTree) : FormulaTree := neg (.all (neg p))

theorem ex_truth (C : Code β) (p : FormulaTree) {n : ℕ} (v : Fin n → bSet β) :
    formulaTruth C (ex p) v =
      ⨆ x : bSet β, (x ∈ᴮ C.domain) ⊓ formulaTruth C p (Fin.snoc v x) := by
  simp only [ex, neg, formulaTruth, compl_iInf, imp, compl_sup, compl_compl,
    sup_bot_eq]

theorem ex_realize (c : Scotts.Arithmetic.SetCodes.Code.{0}) (p : FormulaTree)
    {n : ℕ} (v : Fin n → c.domain) :
    (ex p).Realize c v ↔ ∃ x : c.domain, p.Realize c (Fin.snoc v x) := by
  classical
  simp [ex, neg, FormulaTree.Realize]

/-- Two selected free variables, with one new bound variable as the gap. -/
def lessAt {n : ℕ} (i j : Fin n) : FormulaTree :=
  ex (.equal (.add (.add (.var i.val) (.var n)) .one) (.var j.val))

noncomputable def less (C : Code β) (x y : bSet β) : β :=
  formulaTruth C (lessAt (0 : Fin 2) 1) ![x, y]

theorem snoc_nat_last {α : Type*} {n : ℕ} (v : Fin n → α) (x : α) (h : n < n + 1) :
    Fin.snoc (α := fun _ => α) v x ⟨n, h⟩ = x := by
  simpa only [Fin.last] using (Fin.snoc_last (α := fun _ => α) x v)

theorem lessAt_truth (C : Code β) {n : ℕ} (i j : Fin n) (v : Fin n → bSet β) :
    formulaTruth C (lessAt i j) v = less C (v i) (v j) := by
  have hi (x : bSet β) : (Fin.snoc (α := fun _ => bSet β) v x) ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = v i :=
    Fin.snoc_castSucc (α := fun _ => bSet β) x v i
  have hj (x : bSet β) : (Fin.snoc (α := fun _ => bSet β) v x) ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ = v j :=
    Fin.snoc_castSucc (α := fun _ => bSet β) x v j
  have hzero (x : bSet β) (h : 0 < 3) :
      Fin.snoc (α := fun _ => bSet β) ![v i, v j] x ⟨0, h⟩ = v i := by simp [Fin.snoc]
  have hone (x : bSet β) (h : 1 < 3) :
      Fin.snoc (α := fun _ => bSet β) ![v i, v j] x ⟨1, h⟩ = v j := by simp [Fin.snoc]
  simp only [less, lessAt, ex_truth, formulaTruth, termValue,
    Nat.lt_succ_of_lt i.isLt, Nat.lt_succ_of_lt j.isLt, Nat.lt_succ_self,
    dite_true, hi, hj, snoc_nat_last, Fin.val_zero, Fin.val_one,
    show 0 < (Nat.succ 0).succ + 1 by omega, show 1 < (Nat.succ 0).succ + 1 by omega,
    hzero, hone]

section Ground
open FirstOrder FirstOrder.Language Scotts.Arithmetic
attribute [local instance] SetCodes.Code.decodedStructure

theorem code_one : NaturalNumbers.code.{0}.oneElement = NaturalNumbers.structureEquiv 1 := by
  apply Subtype.ext
  rfl

theorem code_add (m n : ℕ) :
    NaturalNumbers.code.{0}.addition (NaturalNumbers.structureEquiv m) (NaturalNumbers.structureEquiv n) =
      NaturalNumbers.structureEquiv (m + n) := by
  have h := (NaturalNumbers.structureEquiv.{0}.map_fun (.inl .add) ![m, n]).symm
  change NaturalNumbers.code.{0}.addition (NaturalNumbers.structureEquiv m) (NaturalNumbers.structureEquiv n) =
      NaturalNumbers.structureEquiv (m + n) at h
  exact h

theorem lessAt_realize {n : ℕ} (i j : Fin n)
    (v : Fin n → NaturalNumbers.code.{0}.domain) :
    (lessAt i j).Realize NaturalNumbers.code v ↔
      NaturalNumbers.structureEquiv.symm (v i) < NaturalNumbers.structureEquiv.symm (v j) := by
  have hi (x : NaturalNumbers.code.{0}.domain) :
      (Fin.snoc (α := fun _ => NaturalNumbers.code.{0}.domain) v x) ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = v i :=
    Fin.snoc_castSucc (α := fun _ => NaturalNumbers.code.{0}.domain) x v i
  have hj (x : NaturalNumbers.code.{0}.domain) :
      (Fin.snoc (α := fun _ => NaturalNumbers.code.{0}.domain) v x) ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ = v j :=
    Fin.snoc_castSucc (α := fun _ => NaturalNumbers.code.{0}.domain) x v j
  simp only [lessAt, ex_realize, FormulaTree.Realize, TermTree.eval,
    Nat.lt_succ_of_lt i.isLt, Nat.lt_succ_of_lt j.isLt, Nat.lt_succ_self,
    dite_true, hi, hj, code_one, snoc_nat_last]
  let m := NaturalNumbers.structureEquiv.symm (v i)
  let k := NaturalNumbers.structureEquiv.symm (v j)
  have hm : v i = NaturalNumbers.structureEquiv m := (NaturalNumbers.structureEquiv.apply_symm_apply _).symm
  have hk : v j = NaturalNumbers.structureEquiv k := (NaturalNumbers.structureEquiv.apply_symm_apply _).symm
  rw [hm, hk]
  simp only [FirstOrder.Language.Equiv.symm_apply_apply]
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨l, rfl⟩ := NaturalNumbers.structureEquiv.surjective z
    rw [code_add, code_add] at hz
    have he := NaturalNumbers.structureEquiv.injective hz
    omega
  · intro h
    obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt h)
    refine ⟨NaturalNumbers.structureEquiv l, ?_⟩
    rw [code_add, code_add]
    apply NaturalNumbers.structureEquiv.injective.eq_iff.mpr
    omega

end Ground

def asymmetry : FormulaTree :=
  .imp (lessAt (0 : Fin 2) 1) (neg (lessAt (1 : Fin 2) 0))

theorem less_asymmetric {C : Code β} {f : bSet β} {Γ : β}
    (hf : Γ ≤ ElementaryMapValues.value canonical C f) (x y : bSet β)
    (hx : Γ ≤ x ∈ᴮ C.domain) (hy : Γ ≤ y ∈ᴮ C.domain) :
    Γ ≤ imp (less C x y) (less C y x)ᶜ := by
  have hg (v : Fin 2 → Scotts.Arithmetic.NaturalNumbers.code.{0}.domain) :
      asymmetry.Realize Scotts.Arithmetic.NaturalNumbers.code v := by
    simp only [asymmetry, neg, FormulaTree.Realize, lessAt_realize]
    exact fun hxy hyx => Nat.lt_asymm hxy hyx
  have ht := BooleanNaturalTheory.transfer_universal hf asymmetry hg ![x, y]
    (by intro i; fin_cases i; exact hx; exact hy)
  simpa only [asymmetry, neg, formulaTruth, lessAt_truth, imp, sup_bot_eq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] using ht

theorem less_cycle {C : Code β} {f : bSet β} {Γ : β}
    (hf : Γ ≤ ElementaryMapValues.value canonical C f) (x y : bSet β)
    (hx : Γ ≤ x ∈ᴮ C.domain) (hy : Γ ≤ y ∈ᴮ C.domain)
    (hxy : Γ ≤ less C x y) (hyx : Γ ≤ less C y x) : Γ ≤ ⊥ :=
  bv_absurd _ hyx ((le_inf (less_asymmetric hf x y hx hy) hxy).trans bv_imp_elim)

theorem canonical_less (m n : ℕ) (h : m < n) :
    (⊤ : β) ≤ less canonical (ArithmeticOperations.numeral m) (ArithmeticOperations.numeral n) := by
  let v : Fin 2 → Scotts.Arithmetic.NaturalNumbers.code.{0}.domain :=
    ![Scotts.Arithmetic.NaturalNumbers.structureEquiv m,
      Scotts.Arithmetic.NaturalNumbers.structureEquiv n]
  have hp : (lessAt (0 : Fin 2) 1).Realize Scotts.Arithmetic.NaturalNumbers.code v := by
    rw [lessAt_realize]
    simpa only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      FirstOrder.Language.Equiv.symm_apply_apply] using h
  have ht := BooleanNaturalTheory.canonical_tree (β := β) (lessAt (0 : Fin 2) 1) v
  have he := formula_congr (canonical : Code β) (lessAt (0 : Fin 2) 1)
    ![ArithmeticOperations.numeral m, ArithmeticOperations.numeral n]
    (fun i => name (v i).val) (Γ := (⊤ : β)) (by
      intro i; fin_cases i
      · exact ArithmeticTermCertificates.numeral_name m
      · exact ArithmeticTermCertificates.numeral_name n)
  simp only [top_inf_eq] at he
  change (⊤ : β) ≤ formulaTruth canonical (lessAt (0 : Fin 2) 1) _
  rw [he, ht]
  simp only [truth, if_pos hp, le_refl]

theorem naturalImage_less {C : Code β} {f : bSet β} {Γ : β}
    (hf : Γ ≤ ElementaryMapValues.value canonical C f) (m n : ℕ) (h : m < n) :
    Γ ≤ less C (ElementaryMapExtraction.naturalImage C f hf m)
      (ElementaryMapExtraction.naturalImage C f hf n) := by
  let e := ElementaryMapExtraction.naturalImage C f hf
  have he := ElementaryMapExtraction.tuples_preserved hf (lessAt (0 : Fin 2) 1)
    ![ArithmeticOperations.numeral m, ArithmeticOperations.numeral n] ![e m, e n]
    (by intro i; fin_cases i <;> exact le_top.trans (ArithmeticOperations.numeral_mem_omega _))
    (by intro i; fin_cases i <;> exact ElementaryMapExtraction.naturalImage_mem C f hf _)
    (by intro i; fin_cases i <;> exact ElementaryMapExtraction.naturalImage_pair C f hf _)
  exact ((le_inf le_rfl (le_top.trans (canonical_less m n h))).trans_eq he).trans inf_le_right

end Scotts.Forcing.BooleanOrderTypes
end Mod_Scotts_Forcing_BooleanOrderTypes

section Mod_Scotts_Cohen_RelativeCosetTreeIsometry
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# The actual relative coset tree preserves Boolean branch agreement

The completed action of a branch conjugates each selected edge on its
original node-and-bit region. Opposite edge signs therefore separate branch
bits, while locality gives the converse inequality. The resulting equality
uses the actual constructed branch actions, not a hypothesis asserting them.
-/

open bSet collapse_algebra
open scoped Flypitch

namespace Scotts.Cohen.RelativeCosetTreeIsometry

open Scotts.Forcing ProductRelativeOrbit RelativeConjugacyKernels
open RelativeCosetTree RelativeCosetTreeConstruction RelativeCosetTreeBranchValidity
open RelativeCosetTreeBranchCoherence RelativeCosetTreeBranchCompletion
open CollapsedRequirementSchedule CollapseCountableRecursion

variable {I T O : Type} [LinearOrder O]

local instance treeIsometryCollapseTopology :
    TopologicalSpace (CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals) :=
  Flypitch.collapseSpace CollapseCohen.GroundOmegaOne CollapseCohen.GroundReals

variable [Uncountable I] [WellFoundedLT O] [Nonempty O] [∀ α : O, Countable (Set.Iio α)]
  (hI : Cardinal.mk I ≤ Cardinal.continuum) (hT : Cardinal.mk T ≤ Cardinal.continuum)
  (x₀ : I) (t₀ : T) (F : T → RelativeGroup I) (hF : IsLocallyGenericFamily F)
  (name : bSet (CollapseCohen.Algebra I)) (a : 𝔹_collapse.{0})
  (hinside : ∀ s : Set T, s.Countable → ∃ i, i ∉ s ∧
    a ≤ orbitEq (CollapseCohen.collapseEmbedding I) name (F i) 1)
  (houtside : ∀ C : SmallFactor I, ∀ r : C.val ≃o C.val,
    ∀ s : Set T, s.Countable → ∃ i, i ∉ s ∧
      a ⊓ orbitEq (CollapseCohen.collapseEmbedding I) name (F i) 1 = ⊥ ∧
      ∀ b : C.val, (F i).val (CollapseCohen.cohenEmbedding I b.val) =
        CollapseCohen.cohenEmbedding I (r b).val)
  (tasks : O → TotalName hI)

omit [Nonempty O] in
/-- Coherent label coverage advances every earlier partial map to later
maps extending it. Distinct checked native maps have disjoint labels. -/
theorem branchMapName_extension_cover (η : O → 𝔹_collapse.{0}) (β α : O)
    (hβα : β ≤ α) (p : CoordinatePartialAuto I) :
    (branchMapName hI hT x₀ t₀ F hF name a hinside houtside tasks η β =ᴮ
      check (code (coordinatePartialAuto_cardinal_le_continuum hI) p)) ≤
      ⨆ q : {q : CoordinatePartialAuto I // q.Extends p},
        branchMapName hI hT x₀ t₀ F hF name a hinside houtside tasks η α =ᴮ
          check (code (coordinatePartialAuto_cardinal_le_continuum hI) q.val) := by
  apply RelativeTailCapture.extension_cover_of_coherent_cover
    (fun γ r => branchMapName hI hT x₀ t₀ F hF name a hinside houtside tasks η γ =ᴮ
      check (code (coordinatePartialAuto_cardinal_le_continuum hI) r))
    ?_ (branchMapName_coherent hI hT x₀ t₀ F hF name a hinside houtside tasks η) β α hβα p
  intro γ r s hrs
  apply disjoint_iff.mpr
  apply bot_unique
  have he := bv_trans (bv_symm (inf_le_left :
    (branchMapName hI hT x₀ t₀ F hF name a hinside houtside tasks η γ =ᴮ
      check (code (coordinatePartialAuto_cardinal_le_continuum hI) r)) ⊓
      (branchMapName hI hT x₀ t₀ F hF name a hinside houtside tasks η γ =ᴮ
        check (code (coordinatePartialAuto_cardinal_le_continuum hI) s)) ≤ _)) inf_le_right
  exact he.trans_eq (check_code_distinct (coordinatePartialAuto_cardinal_le_continuum hI) hrs)

variable (hcover : ∀ x : I, (⊤ : 𝔹_collapse.{0}) ≤
  ⨆ α : O, (tasks α).val =ᴮ check (code hI x))

include hcover in
/-- Tail validity becomes intertwining on the entire actual product algebra. -/
theorem branchAuto_intertwines_edge (η : O → 𝔹_collapse.{0}) (β : O)
    (old : NodeData I T) (ε : Bool) (z : CollapseCohen.Algebra I) :
    CollapseCohen.collapseEmbedding I
        ((a ⊓ (branchNode hI hT x₀ t₀ F hF name a hinside houtside tasks η β =ᴮ
          check (code (nodeBound hI hT) old))) ⊓ RelativeBooleanBranchSeparation.bitDecision (η β) ε) ⊓
        (branchAuto hI hT x₀ t₀ F hF name a hinside houtside tasks η).val ((F (old.edge ε)).val z) =
      CollapseCohen.collapseEmbedding I
        ((a ⊓ (branchNode hI hT x₀ t₀ F hF name a hinside houtside tasks η β =ᴮ
          check (code (nodeBound hI hT) old))) ⊓ RelativeBooleanBranchSeparation.bitDecision (η β) ε) ⊓
        (F old.target).val ((branchAuto hI hT x₀ t₀ F hF name a hinside houtside tasks η).val z) := by
  apply RelativeTailCapture.intertwines_of_tail_validity
    (fun _ : Unit => F (old.edge ε)) (fun _ : Unit => F old.target)
    (branchAuto hI hT x₀ t₀ F hF name a hinside houtside tasks η) _
    (fun α p => branchMapName hI hT x₀ t₀ F hF name a hinside houtside tasks η α =ᴮ
      check (code (coordinatePartialAuto_cardinal_le_continuum hI) p))
    (branchMapName_extension_cover hI hT x₀ t₀ F hF name a hinside houtside tasks η)
    ?_ β ?_ ?_ () z
  · intro α p b
    exact branchAuto_agrees hI hT x₀ t₀ F hF name a hinside houtside tasks η α p _ le_rfl b
  · intro α hβα p
    exact branchMapName_tailValidity hI hT x₀ t₀ F hF name a hinside houtside tasks η β α hβα old ε p
  · intro x
    exact le_top.trans
      (branchMapName_capture hI hT x₀ t₀ F hF name a hinside houtside tasks hcover η x)

include hcover in
/-- The completed branch action conjugates the selected edge to the common
target on the exact retained node-and-bit region. -/
theorem branchAuto_conjugates_edge (η : O → 𝔹_collapse.{0}) (β : O)
    (old : NodeData I T) (ε : Bool) (z : CollapseCohen.Algebra I) :
    CollapseCohen.collapseEmbedding I
        ((a ⊓ (branchNode hI hT x₀ t₀ F hF name a hinside houtside tasks η β =ᴮ
          check (code (nodeBound hI hT) old))) ⊓ RelativeBooleanBranchSeparation.bitDecision (η β) ε) ⊓
        (branchAuto hI hT x₀ t₀ F hF name a hinside houtside tasks η * F (old.edge ε) *
          (branchAuto hI hT x₀ t₀ F hF name a hinside houtside tasks η)⁻¹).val z =
      CollapseCohen.collapseEmbedding I
        ((a ⊓ (branchNode hI hT x₀ t₀ F hF name a hinside houtside tasks η β =ᴮ
          check (code (nodeBound hI hT) old))) ⊓ RelativeBooleanBranchSeparation.bitDecision (η β) ε) ⊓
        (F old.target).val z := by
  have h := branchAuto_intertwines_edge hI hT x₀ t₀ F hF name a hinside houtside tasks hcover
    η β old ε ((branchAuto hI hT x₀ t₀ F hF name a hinside houtside tasks η).val.symm z)
  change _ ⊓ (branchAuto hI hT x₀ t₀ F hF name a hinside houtside tasks η).val
    ((F (old.edge ε)).val ((branchAuto hI hT x₀ t₀ F hF name a hinside houtside tasks η).val.symm z)) = _
  simpa only [OrderIso.apply_symm_apply] using h

include hcover in
theorem branchAuto_orbit_separation (η ζ : O → 𝔹_collapse.{0}) :
    a ⊓ orbitEq (CollapseCohen.collapseEmbedding I) name
      (branchAuto hI hT x₀ t₀ F hF name a hinside houtside tasks η)
      (branchAuto hI hT x₀ t₀ F hF name a hinside houtside tasks ζ) ≤
      BooleanBranchDiagonal.branchEq η ζ := by
  apply RelativeBooleanBranchSeparation.orbitEq_le_branchEq
    (nodeBound hI hT) F name a
    (branchNode hI hT x₀ t₀ F hF name a hinside houtside tasks)
    (branchAuto hI hT x₀ t₀ F hF name a hinside houtside tasks)
    (branchNode_mem hI hT x₀ t₀ F hF name a hinside houtside tasks)
    (branchNode_prefix_congr hI hT x₀ t₀ F hF name a hinside houtside tasks)
    ?_ (branchAuto_conjugates_edge hI hT x₀ t₀ F hF name a hinside houtside tasks hcover) η ζ
  intro ξ α n
  have hn := branchNode_nodeValidity hI hT x₀ t₀ F hF name a hinside houtside tasks ξ α n
  refine ⟨hn.trans (nodeValidity_le_inside F name n), ?_⟩
  apply bot_unique
  exact (inf_le_inf_right _ (hn.trans (nodeValidity_le_outside_compl F name n))).trans_eq
    compl_inf_eq_bot

include hcover in
/-- Exact Boolean isometry on the original retained condition, for all
collapse-valued branches of the actually constructed tree. -/
theorem branchAuto_isometry (η ζ : O → 𝔹_collapse.{0}) :
    a ⊓ orbitEq (CollapseCohen.collapseEmbedding I) name
      (branchAuto hI hT x₀ t₀ F hF name a hinside houtside tasks η)
      (branchAuto hI hT x₀ t₀ F hF name a hinside houtside tasks ζ) =
      a ⊓ BooleanBranchDiagonal.branchEq η ζ := by
  apply le_antisymm
  · exact le_inf inf_le_left
      (branchAuto_orbit_separation hI hT x₀ t₀ F hF name a hinside houtside tasks hcover η ζ)
  · exact inf_le_inf_left a
      (branchAuto_orbit_locality hI hT x₀ t₀ F hF name a hinside houtside tasks hcover η ζ)

end Scotts.Cohen.RelativeCosetTreeIsometry
end Mod_Scotts_Cohen_RelativeCosetTreeIsometry

section Mod_Scotts_Forcing_InternalUniqueness
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! The literal Scott uniqueness sentence in Boolean universes preserving
ground omega-one, including every CCC Boolean universe.
The construction uses internal saturation and actual named isomorphism graphs. -/

open Fol bSet Lattice Erdos501.FOL
open scoped Flypitch

namespace Scotts.Forcing.InternalUniqueness

open BooleanArithmeticTruth Scotts.FOL.ScottStatement

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

set_option backward.isDefEq.respectTransparency false

theorem candidates_isomorphic_of_omegaOne
    (hω : (⊤ : β) ≤ CardinalityPredicates.omegaOneValue
      (check (PSet.card_ex (Cardinal.aleph 1)))) (C D : Code β) {Γ : β}
    (hC : Γ ≤ CandidateValues.value C) (hD : Γ ≤ CandidateValues.value D) :
    Γ ≤ ⨆ f : bSet β, IsomorphismValues.value C D f := by
  obtain ⟨_, hsC, hiC, f, hf⟩ := CandidateValues.extract_of_omegaOne hω C hC
  obtain ⟨_, hsD, hiD, g, hg⟩ := CandidateValues.extract_of_omegaOne hω D hD
  exact BooleanAlephOneUniqueness.isomorphic_of_small hf hg hsC hsD hiC hiD

theorem candidates_isomorphic (hccc : CCC β) (C D : Code β) {Γ : β}
    (hC : Γ ≤ CandidateValues.value C) (hD : Γ ≤ CandidateValues.value D) :
    Γ ≤ ⨆ f : bSet β, IsomorphismValues.value C D f := by
  apply candidates_isomorphic_of_omegaOne ?_ C D hC hD
  simpa only [CardinalityPredicates.omegaOneFormula_realize] using
    CardinalityPredicates.check_omegaOneFormula hccc

theorem uniquenessFormula_value_of_omegaOne
    (hω : (⊤ : β) ≤ CardinalityPredicates.omegaOneValue
      (check (PSet.card_ex (Cardinal.aleph 1)))) (C D : Code β) :
    (⊤ : β) ≤ boolean_realize_bounded_formula (S := V β)
      (.cons D.mul (.cons D.add (.cons D.one (.cons D.zero (.cons D.domain
        (.cons C.mul (.cons C.add (.cons C.one (.cons C.zero (.cons C.domain .nil))))))))))
      (tr uniquenessFormula) .nil := by
  rw [uniquenessFormula, tr_imp]
  change (⊤ : β) ≤ imp _ _
  rw [← _root_.deduction]
  simp only [andF, tr_inf, boolean_realize_bounded_formula_and]
  change (⊤ : β) ⊓
    (boolean_realize_bounded_formula (S := V β)
      (dvecOfCtx ![C.domain, C.zero, C.one, C.add, C.mul, D.domain, D.zero, D.one, D.add, D.mul])
      (tr (Scotts.FOL.Composition.predicateF Scotts.Arithmetic.Isomorphisms.saturatedAlephOneFormula
        ![varT 0, varT 1, varT 2, varT 3, varT 4] 10)) .nil ⊓
    boolean_realize_bounded_formula (S := V β)
      (dvecOfCtx ![C.domain, C.zero, C.one, C.add, C.mul, D.domain, D.zero, D.one, D.add, D.mul])
      (tr (Scotts.FOL.Composition.predicateF Scotts.Arithmetic.Isomorphisms.saturatedAlephOneFormula
        ![varT 5, varT 6, varT 7, varT 8, varT 9] 10)) .nil) ≤ _
  rw [BooleanComposition.predicateF_realize, BooleanComposition.predicateF_realize,
    IsomorphismValues.isomorphicFormula_realize]
  exact candidates_isomorphic_of_omegaOne hω C D (inf_le_right.trans inf_le_left)
    (inf_le_right.trans inf_le_right)

theorem uniquenessFormula_value (hccc : CCC β) (C D : Code β) :
    (⊤ : β) ≤ boolean_realize_bounded_formula (S := V β)
      (.cons D.mul (.cons D.add (.cons D.one (.cons D.zero (.cons D.domain
        (.cons C.mul (.cons C.add (.cons C.one (.cons C.zero (.cons C.domain .nil))))))))))
      (tr uniquenessFormula) .nil := by
  apply uniquenessFormula_value_of_omegaOne ?_ C D
  simpa only [CardinalityPredicates.omegaOneFormula_realize] using
    CardinalityPredicates.check_omegaOneFormula hccc

/-- The original fully quantified first-order uniqueness clause needs only
preservation of ground omega-one, rather than the stronger CCC hypothesis. -/
theorem forces_uniquenessSentence_of_omegaOne
    (hω : (⊤ : β) ≤ CardinalityPredicates.omegaOneValue
      (check (PSet.card_ex (Cardinal.aleph 1)))) :
    ⊤ ⊩[V β] tr uniquenessSentence := by
  change (⊤ : β) ≤ boolean_realize_bounded_formula (S := V β) .nil
    (tr uniquenessSentence) .nil
  simp only [uniquenessSentence, FirstOrder.Language.BoundedFormula.alls, tr_all,
    boolean_realize_bounded_formula, V_forall]
  apply le_iInf; intro cD
  apply le_iInf; intro c0
  apply le_iInf; intro c1
  apply le_iInf; intro cadd
  apply le_iInf; intro cmul
  apply le_iInf; intro dD
  apply le_iInf; intro d0
  apply le_iInf; intro d1
  apply le_iInf; intro dadd
  apply le_iInf; intro dmul
  exact uniquenessFormula_value_of_omegaOne hω
    ⟨cD, c0, c1, cadd, cmul⟩ ⟨dD, d0, d1, dadd, dmul⟩

theorem forces_uniquenessSentence (hccc : CCC β) :
    ⊤ ⊩[V β] tr uniquenessSentence := by
  apply forces_uniquenessSentence_of_omegaOne
  simpa only [CardinalityPredicates.omegaOneFormula_realize] using
    CardinalityPredicates.check_omegaOneFormula hccc

end Scotts.Forcing.InternalUniqueness
end Mod_Scotts_Forcing_InternalUniqueness

section Mod_Scotts_Forcing_BooleanNonstandardCoinitiality
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! The countable coinitiality obstruction, using actual arithmetic formulas
and the internally quantified saturation predicate. -/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.BooleanNonstandardCoinitiality

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open BooleanArithmeticTruth BooleanOrderTypes ElementaryMapExtraction
open Scotts.Arithmetic.SyntaxTrees

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

def both (p q : FormulaTree) : FormulaTree := neg (.imp p (neg q))

theorem both_truth (C : Code β) (p q : FormulaTree) {n : ℕ} (v : Fin n → bSet β) :
    formulaTruth C (both p q) v = formulaTruth C p v ⊓ formulaTruth C q v := by
  simp only [both, neg, formulaTruth, imp, sup_bot_eq, compl_sup, compl_compl]

def interval : FormulaTree := both (lessAt (0 : Fin 3) 2) (lessAt (2 : Fin 3) 1)

theorem interval_truth (C : Code β) (a b x : bSet β) :
    formulaTruth C interval (Fin.snoc ![a, b] x) = less C a x ⊓ less C x b := by
  simp only [interval, both_truth, lessAt_truth]
  simp [Fin.snoc]

noncomputable def nonstandard (C : Code β) (e : ℕ → bSet β) (x : bSet β) : β :=
  ⨅ n : ℕ, less C (e n) x

/-- A countable sequence lying above every standard element has a nonstandard
lower bound in every internally countably saturated structure. -/
theorem exists_below_sequence (C : Code β) (e c : ℕ → bSet β) {Γ : β}
    (hsat : Γ ≤ ArithmeticRowValues.saturated C)
    (he : ∀ n, Γ ≤ e n ∈ᴮ C.domain)
    (hinc : ∀ m n, m < n → Γ ≤ less C (e m) (e n))
    (hc : ∀ n, Γ ≤ c n ∈ᴮ C.domain)
    (habove : ∀ i n, Γ ≤ less C (e n) (c i)) :
    ∃ x : bSet β, Γ ≤ x ∈ᴮ C.domain ∧ Γ ≤ nonstandard C e x ∧
      ∀ i, Γ ≤ less C x (c i) := by
  have hv (i : ℕ) (j : Fin 2) : Γ ≤ (![e i, c i] j) ∈ᴮ C.domain := by
    fin_cases j
    · exact he i
    · exact hc i
  have hfin (k : ℕ) : ∃ x : bSet β, Γ ≤ x ∈ᴮ C.domain ∧
      ∀ i ≤ k, Γ ⊓ formulaTruth C interval (Fin.snoc ![e i, c i] x) = Γ ⊓ ⊤ := by
    refine ⟨e (k + 1), he _, ?_⟩
    intro i hi
    rw [interval_truth, inf_top_eq]
    exact inf_eq_left.mpr (le_inf (hinc i (k + 1) (by omega)) (habove i (k + 1)))
  obtain ⟨x, hx, hr⟩ := SignedSaturation.realize_signed_witnesses C (fun _ => 2)
    (fun _ => interval) (fun i => ![e i, c i]) (fun _ => ⊤) hsat hv hfin
  have hh (i : ℕ) : Γ ≤ less C (e i) x ⊓ less C x (c i) := by
    have h := hr i
    rw [interval_truth, inf_top_eq] at h
    exact inf_eq_left.mp h
  exact ⟨x, hx, le_iInf (fun i => (hh i).trans inf_le_left),
    fun i => (hh i).trans inf_le_right⟩

/-- Strict countable coinitiality as an actual Boolean statement. -/
noncomputable def coinitialValue (C : Code β) (e c : ℕ → bSet β) : β :=
  ⨅ x : bSet β, imp ((x ∈ᴮ C.domain) ⊓ nonstandard C e x)
    (⨆ i : ℕ, less C (c i) x)

theorem not_countably_coinitial {C : Code β} {f : bSet β} {Γ : β}
    (hf : Γ ≤ ElementaryMapValues.value canonical C f)
    (hsat : Γ ≤ ArithmeticRowValues.saturated C) (c : ℕ → bSet β)
    (hc : ∀ i, Γ ≤ c i ∈ᴮ C.domain)
    (habove : ∀ i n, Γ ≤ less C (naturalImage C f hf n) (c i)) :
    Γ ⊓ coinitialValue C (naturalImage C f hf) c ≤ ⊥ := by
  let Δ := Γ ⊓ coinitialValue C (naturalImage C f hf) c
  have hΔ : Δ ≤ Γ := inf_le_left
  obtain ⟨x, hx, hstd, hbelow⟩ := exists_below_sequence C (naturalImage C f hf) c
    (hΔ.trans hsat) (fun n => hΔ.trans (naturalImage_mem C f hf n))
    (fun m n h => hΔ.trans (naturalImage_less hf m n h))
    (fun i => hΔ.trans (hc i)) (fun i n => hΔ.trans (habove i n))
  have hco : Δ ≤ ⨆ i : ℕ, less C (c i) x :=
    (le_inf ((show Δ ≤ coinitialValue C (naturalImage C f hf) c from inf_le_right).trans
      (iInf_le _ x)) (le_inf hx hstd)).trans bv_imp_elim
  have hz : Δ ⊓ (⨆ i : ℕ, less C (c i) x) ≤ ⊥ := by
    rw [inf_iSup_eq]
    apply iSup_le
    intro i
    exact less_cycle (inf_le_left.trans (hΔ.trans hf)) x (c i)
      (inf_le_left.trans hx) (inf_le_left.trans (hΔ.trans (hc i)))
      (inf_le_left.trans (hbelow i)) inf_le_right
  exact (le_inf le_rfl hco).trans hz

end Scotts.Forcing.BooleanNonstandardCoinitiality
end Mod_Scotts_Forcing_BooleanNonstandardCoinitiality


