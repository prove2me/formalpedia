-- Prove2me | Definitions.hex_b3.hex_22.Def_definable_saturated_scotts_24
-- name    : definable_saturated_scotts_24
-- status  : Definition
-- author  : @kmehltretter82
-- created : 2026-11-30T03:53:16.666116+00:00
-- url     : https://prove2.me/theorems/b322fc1a-5006-51c6-8656-6a004902e88f
-- title:
--   Definable saturated arithmetic: forcing and category library (part 24)
-- statement:
--   Part 24 of the Collapse-Cohen forcing, internal saturated ultrapower, and hereditary category-obstruction development proving the relative consistency of CH with a definable saturated arithmetic isomorphism type having no ordinal-definable copy.
--
--   Includes topologically ordered modules: Scotts.Forcing.InternalUltrapowerRelations, Scotts.Forcing.ArithmeticTermCertificates, Scotts.Forcing.RelativeDefinitionRanks, Scotts.Cohen.CoordinateIntertwinerLimits, Scotts.Cohen.AllGenericTruth, Scotts.Cohen.ProductRelativeFamilyReadings, Scotts.Forcing.PreimageDefinitions, Scotts.Cohen.InternalCH, ... (12 modules).
--
--   **Formalization Note.** Ported under Apache-2.0 from Elliot Glazer's `definable-saturated` (commit `e683bba9e758323b43dd1d6206ed2f6fc9510f06`), reusing `Def_definable_saturated_arithmetic` and `Def_CH_Cohen_Library10`.
-- source:
--   https://github.com/elliotglazer/definable-saturated/tree/e683bba9e758323b43dd1d6206ed2f6fc9510f06/Scotts

import Definitions.hex_5a.hex_8d.Def_definable_saturated_arithmetic
import Definitions.hex_da.hex_77.Def_definable_saturated_erdos501
import Definitions.hex_6c.hex_b2.Def_definable_saturated_scotts_23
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

section Mod_Scotts_Forcing_InternalUltrapowerRelations
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Agreement modulo an actual internal ultrafilter and its set-sized quotient
of all internal omega-sequences. This does not import an external ultrapower. -/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.InternalUltrapowerRelations

open InternalFreeFilters InternalUltrafilter
universe u
variable {β : Type u} [NontrivialCompleteBooleanAlgebra β]

private theorem local_iSup {ι : Type*} (f : ι → β) {Γ : β} (hΓ : ⊥ < Γ)
    (h : Γ ≤ ⨆ i, f i) : ∃ i Δ, ⊥ < Δ ∧ Δ ≤ Γ ∧ Δ ≤ f i := by
  obtain ⟨i, hi⟩ := nonzero_inf_of_nonzero_le_supr hΓ h
  exact ⟨i, Γ ⊓ f i, hi, inf_le_left, inf_le_right⟩

noncomputable def sequences : bSet β := functions omega omega

theorem mem_sequences (f : bSet β) : f ∈ᴮ sequences = is_function omega omega f :=
  le_antisymm (mem_functions_iff.mp le_rfl) (mem_functions_iff.mpr le_rfl)

noncomputable def pointAgreement (f g n : bSet β) : β :=
  ⨆ m : bSet β, (m ∈ᴮ omega) ⊓ ((pair n m ∈ᴮ f) ⊓ (pair n m ∈ᴮ g))

theorem pointAgreement_ext (f g : bSet β) : B_ext (pointAgreement f g) := by
  unfold pointAgreement
  exact B_ext_iSup (h := fun m => B_ext_inf B_ext_const (B_ext_inf B_ext_pair_mem_left B_ext_pair_mem_left))

theorem pointAgreement_ext_left (g n : bSet β) : B_ext (fun f => pointAgreement f g n) := by
  unfold pointAgreement
  exact B_ext_iSup (h := fun m => B_ext_inf B_ext_const (B_ext_inf B_ext_mem_right B_ext_const))

theorem pointAgreement_symm (f g n : bSet β) : pointAgreement f g n = pointAgreement g f n := by
  unfold pointAgreement
  apply iSup_congr; intro m
  rw [inf_comm (pair n m ∈ᴮ f) (pair n m ∈ᴮ g)]

noncomputable def agreement (f g : bSet β) : bSet β :=
  comprehend (pointAgreement f g) omega

theorem mem_agreement (f g n : bSet β) :
    n ∈ᴮ agreement f g = (n ∈ᴮ omega) ⊓ pointAgreement f g n :=
  BooleanRelations.mem_comprehend_eq _ (pointAgreement_ext f g) _ _

theorem agreement_subset (f g : bSet β) : (⊤ : β) ≤ agreement f g ⊆ᴮ omega :=
  @comprehend_subset β _ (pointAgreement f g) omega ⊤

theorem agreement_symm (f g : bSet β) : (⊤ : β) ≤ agreement f g =ᴮ agreement g f := by
  apply mem_ext
  all_goals
    apply le_iInf; intro n; rw [← deduction, mem_agreement, mem_agreement, pointAgreement_symm]
    exact inf_le_right

theorem agreement_congr_left (g : bSet β) : B_congr (fun f => agreement f g) := by
  intro f f' Γ he
  apply mem_ext
  · apply le_iInf; intro n; rw [← deduction, mem_agreement, mem_agreement]
    exact le_inf (inf_le_right.trans inf_le_left)
      ((le_inf (inf_le_left.trans he) (inf_le_right.trans inf_le_right)).trans (pointAgreement_ext_left g n _ _))
  · apply le_iInf; intro n; rw [← deduction, mem_agreement, mem_agreement]
    exact le_inf (inf_le_right.trans inf_le_left)
      ((le_inf (bv_symm (inf_le_left.trans he)) (inf_le_right.trans inf_le_right)).trans (pointAgreement_ext_left g n _ _))

theorem agreement_congr_right (f : bSet β) : B_congr (agreement f) := by
  intro g g' Γ he
  exact bv_trans (le_top.trans (agreement_symm f g))
    (bv_trans (agreement_congr_left f he) (le_top.trans (agreement_symm g' f)))

theorem agreement_refl {f : bSet β} {Γ : β} (hf : Γ ≤ is_function omega omega f) :
    Γ ≤ agreement f f =ᴮ omega := by
  apply subset_ext (le_top.trans (agreement_subset f f))
  rw [subset_unfold']; apply le_iInf; intro n; rw [← deduction, mem_agreement]
  apply le_inf inf_le_right
  let m := function_eval (inf_le_left.trans hf) n (show Γ ⊓ (n ∈ᴮ omega) ≤ n ∈ᴮ omega from inf_le_right)
  apply le_iSup_of_le m
  exact le_inf function_eval_mem_codomain (le_inf function_eval_pair_mem function_eval_pair_mem)

theorem agreement_trans_subset {f g h : bSet β} {Γ : β} (hg : Γ ≤ is_function omega omega g) :
    Γ ≤ agreement f g ∩ᴮ agreement g h ⊆ᴮ agreement f h := by
  rw [subset_unfold']; apply le_iInf; intro n; rw [← deduction]
  apply FiniteCheck.le_of_locally_le; intro Δ hΔ hle
  obtain ⟨hfg, hgh⟩ := mem_binary_inter_iff.mp (hle.trans inf_le_right)
  rw [mem_agreement] at hfg hgh
  obtain ⟨m, Θ, hΘ, hΘΔ, hm⟩ := local_iSup _ hΔ (hfg.trans inf_le_right)
  obtain ⟨k, Λ, hΛ, hΛΘ, hk⟩ := local_iSup _ hΘ (hΘΔ.trans (hgh.trans inf_le_right))
  have he := eq_of_is_function_of_eq (hΛΘ.trans (hΘΔ.trans (hle.trans (inf_le_left.trans hg)))) bv_refl
    (hΛΘ.trans (hm.trans (inf_le_right.trans inf_le_right))) (hk.trans (inf_le_right.trans inf_le_left))
  refine ⟨Λ, hΛ, hΛΘ.trans hΘΔ, ?_⟩
  rw [mem_agreement]
  apply le_inf (hΛΘ.trans (hΘΔ.trans (hfg.trans inf_le_left)))
  apply le_iSup_of_le m
  exact le_inf (hΛΘ.trans (hm.trans inf_le_left))
    (le_inf (hΛΘ.trans (hm.trans (inf_le_right.trans inf_le_left)))
      (subst_congr_mem_left' (pair_congr bv_refl (bv_symm he)) (hk.trans (inf_le_right.trans inf_le_right))))

noncomputable def related (U f g : bSet β) : β := agreement f g ∈ᴮ U

theorem related_ext_left (U g : bSet β) : B_ext (fun f => related U f g) :=
  B_ext_term (fun a => a ∈ᴮ U) (fun f => agreement f g) B_ext_mem_left (agreement_congr_left g)

theorem related_ext_right (U f : bSet β) : B_ext (related U f) :=
  B_ext_term (fun a => a ∈ᴮ U) (agreement f) B_ext_mem_left (agreement_congr_right f)

theorem related_symm {U f g : bSet β} {Γ : β} (h : Γ ≤ related U f g) : Γ ≤ related U g f :=
  subst_congr_mem_left' (le_top.trans (agreement_symm f g)) h

theorem related_refl {U f : bSet β} {Γ : β} (hU : Γ ≤ InternalUltrafilter.value U)
    (hf : Γ ≤ is_function omega omega f) : Γ ≤ related U f f :=
  subst_congr_mem_left' (bv_symm (agreement_refl hf)) (hU.trans (inf_le_right.trans inf_le_left))

theorem related_trans {U f g h : bSet β} {Γ : β} (hU : Γ ≤ InternalUltrafilter.value U)
    (hg : Γ ≤ is_function omega omega g) (hfg : Γ ≤ related U f g) (hgh : Γ ≤ related U g h) :
    Γ ≤ related U f h :=
  upward_of_free (hU.trans inf_le_left) (intersection_of_free (hU.trans inf_le_left) hfg hgh)
    (le_top.trans (agreement_subset f h)) (agreement_trans_subset hg)

/-- The equivalence class is an actual subset of the internal sequence set. -/
noncomputable def className (U f : bSet β) : bSet β :=
  comprehend (related U f) sequences

theorem mem_class (U f g : bSet β) :
    g ∈ᴮ className U f = (g ∈ᴮ sequences) ⊓ related U f g :=
  BooleanRelations.mem_comprehend_eq _ (related_ext_right U f) _ _

theorem class_subset (U f : bSet β) : (⊤ : β) ≤ className U f ⊆ᴮ sequences :=
  @comprehend_subset β _ (related U f) sequences ⊤

theorem class_congr (U : bSet β) : B_congr (className U) := by
  intro f g Γ he
  apply mem_ext
  · apply le_iInf; intro h; rw [← deduction, mem_class, mem_class]
    exact le_inf (inf_le_right.trans inf_le_left)
      ((le_inf (inf_le_left.trans he) (inf_le_right.trans inf_le_right)).trans (related_ext_left U h _ _))
  · apply le_iInf; intro h; rw [← deduction, mem_class, mem_class]
    exact le_inf (inf_le_right.trans inf_le_left)
      ((le_inf (bv_symm (inf_le_left.trans he)) (inf_le_right.trans inf_le_right)).trans (related_ext_left U h _ _))

theorem class_eq_of_related {U f g : bSet β} {Γ : β} (hU : Γ ≤ InternalUltrafilter.value U)
    (hf : Γ ≤ is_function omega omega f) (hg : Γ ≤ is_function omega omega g)
    (he : Γ ≤ related U f g) : Γ ≤ className U f =ᴮ className U g := by
  apply mem_ext
  · apply le_iInf; intro h; rw [← deduction, mem_class, mem_class]
    exact le_inf (inf_le_right.trans inf_le_left)
      (related_trans (inf_le_left.trans hU) (inf_le_left.trans hf)
        (related_symm (inf_le_left.trans he)) (inf_le_right.trans inf_le_right))
  · apply le_iInf; intro h; rw [← deduction, mem_class, mem_class]
    exact le_inf (inf_le_right.trans inf_le_left)
      (related_trans (inf_le_left.trans hU) (inf_le_left.trans hg)
        (inf_le_left.trans he) (inf_le_right.trans inf_le_right))

theorem related_of_class_eq {U f g : bSet β} {Γ : β} (hU : Γ ≤ InternalUltrafilter.value U)
    (hf : Γ ≤ is_function omega omega f) (he : Γ ≤ className U f =ᴮ className U g) :
    Γ ≤ related U f g := by
  have hm : Γ ≤ f ∈ᴮ className U f := by
    rw [mem_class, mem_sequences]
    exact le_inf hf (related_refl hU hf)
  have hm' := subst_congr_mem_right' he hm
  rw [mem_class] at hm'
  exact related_symm (hm'.trans inf_le_right)

noncomputable def quotientPredicate (U c : bSet β) : β :=
  ⨆ f : bSet β, (f ∈ᴮ sequences) ⊓ (c =ᴮ className U f)

theorem quotientPredicate_ext (U : bSet β) : B_ext (quotientPredicate U) :=
  B_ext_iSup (h := fun _ => B_ext_inf B_ext_const B_ext_bv_eq_left)

/-- The quotient domain is bounded by the powerset of the sequence set. -/
noncomputable def quotientDomain (U : bSet β) : bSet β :=
  comprehend (quotientPredicate U) (bv_powerset sequences)

theorem mem_quotient (U c : bSet β) : c ∈ᴮ quotientDomain U = quotientPredicate U c := by
  rw [quotientDomain, BooleanRelations.mem_comprehend_eq _ (quotientPredicate_ext U)]
  apply inf_eq_right.mpr
  apply mem_powerset_iff.mpr
  apply iSup_le; intro f
  exact subset_trans' (subset_of_eq inf_le_right) (le_top.trans (class_subset U f))

theorem class_mem_quotient {U f : bSet β} {Γ : β} (hf : Γ ≤ is_function omega omega f) :
    Γ ≤ className U f ∈ᴮ quotientDomain U := by
  rw [mem_quotient]
  exact le_iSup_of_le f (le_inf (mem_functions_iff.mpr hf) bv_refl)

theorem classRelation_ext_left (U c : bSet β) : B_ext (fun f => c =ᴮ className U f) :=
  B_ext_term (fun d => c =ᴮ d) (className U) B_ext_bv_eq_right (class_congr U)

noncomputable def quotientMap (U : bSet β) : bSet β :=
  BooleanRelations.graph sequences (quotientDomain U) (fun f c => c =ᴮ className U f)

theorem pair_mem_quotientMap (U f c : bSet β) :
    pair f c ∈ᴮ quotientMap U = ((f ∈ᴮ sequences) ⊓ (c ∈ᴮ quotientDomain U)) ⊓ (c =ᴮ className U f) :=
  BooleanRelations.pair_mem_graph _ _ _ (classRelation_ext_left U) (fun _ => B_ext_bv_eq_left) f c

theorem quotientMap_function (U : bSet β) :
    (⊤ : β) ≤ is_function sequences (quotientDomain U) (quotientMap U) := by
  apply BooleanRelations.graph_is_function _ _ _ (classRelation_ext_left U) (fun _ => B_ext_bv_eq_left)
  · intro f
    apply le_iSup_of_le (className U f)
    exact le_inf (class_mem_quotient (mem_functions_iff.mp inf_le_right)) bv_refl
  · intro f c d
    exact bv_trans (inf_le_right.trans inf_le_left) (bv_symm (inf_le_right.trans inf_le_right))

/-- The quotient is the range of an actual internal function on the full
internal sequence space, which supplies its later cardinal upper bound. -/
theorem quotientMap_surjective (U : bSet β) :
    (⊤ : β) ≤ is_surj sequences (quotientDomain U) (quotientMap U) := by
  apply le_iInf; intro c; rw [← deduction]
  have hc : (⊤ : β) ⊓ (c ∈ᴮ quotientDomain U) ≤ quotientPredicate U c :=
    inf_le_right.trans_eq (mem_quotient U c)
  apply (le_inf le_rfl hc).trans
  rw [quotientPredicate, inf_iSup_eq]
  apply iSup_le; intro f
  apply le_iSup_of_le f
  rw [pair_mem_quotientMap]
  exact le_inf (inf_le_right.trans inf_le_left)
    (le_inf (le_inf (inf_le_right.trans inf_le_left) (inf_le_left.trans inf_le_right))
      (inf_le_right.trans inf_le_right))

end Scotts.Forcing.InternalUltrapowerRelations
end Mod_Scotts_Forcing_InternalUltrapowerRelations

section Mod_Scotts_Forcing_ArithmeticTermCertificates
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Genuine checked certificates for arithmetic term evaluation. -/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.ArithmeticTermCertificates

open ArithmeticCheckSets ArithmeticCertificateValues ArithmeticSatisfaction
open AssignmentLocalization SyntaxGrounding TupleAssignments FiniteCheck
open Scotts.Arithmetic.SyntaxTrees Scotts.SetTheory.SatisfactionCodes
open Scotts.SetTheory.AssignmentGraphs Scotts.SetTheory.FormulaTrees

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

theorem tagB_name (n : ℕ) : (⊤ : β) ≤ tagB n =ᴮ name (tag n) :=
  bv_trans (tagB_check n) (check_bv_eq (ZFSet.exact
    ((tagP_mk n).trans (ZFSet.mk_out (tag n)).symm)))

theorem numeral_name (n : ℕ) : (⊤ : β) ≤ check (PSet.ofNat n) =ᴮ name (natSet n) :=
  check_bv_eq (ZFSet.exact ((natSet_eq_mk_ofNat n).symm.trans (ZFSet.mk_out (natSet n)).symm))

theorem domain_name (n : ℕ) : (⊤ : β) ≤ check (domainP n) =ᴮ name (natSet n) :=
  bv_trans (domainP_check_ofNat n) (numeral_name n)

theorem empty_name : (⊤ : β) ≤ (∅ : bSet β) =ᴮ name (∅ : ZFSet.{0}) := by
  have h := tagB_name (β := β) 0
  simpa only [tagB, tag, Nat.cast_zero, ZFSet.vonNeumann_zero] using h

theorem tupleGraph_name {n : ℕ} (v : Fin n → ZFSet.{0}) :
    (⊤ : β) ≤ tupleGraph (fun i => name (v i)) =ᴮ name (assignmentGraph v) := by
  simpa only [name, ZFSet.mk_out] using tupleGraph_check_assignmentGraph (β := β) (fun i => (v i).out)

noncomputable def termName : TermTree → bSet β
  | .var i => varCode (check (PSet.ofNat i))
  | .zero => zeroCode
  | .one => oneCode
  | .add t s => binaryB 3 (termName t) (termName s)
  | .mul t s => binaryB 4 (termName t) (termName s)

theorem termName_code (t : TermTree) : (⊤ : β) ≤ termName t =ᴮ name t.code := by
  induction t with
  | var i => exact bv_trans (pair_congr (tagB_name 0) (numeral_name i)) (name_pair _ _)
  | zero => exact bv_trans (pair_congr (tagB_name 1) empty_name) (name_pair _ _)
  | one => exact bv_trans (pair_congr (tagB_name 2) empty_name) (name_pair _ _)
  | add t s iht ihs => exact bv_trans (pair_congr (tagB_name 3)
      (bv_trans (pair_congr iht ihs) (name_pair _ _))) (name_pair _ _)
  | mul t s iht ihs => exact bv_trans (pair_congr (tagB_name 4)
      (bv_trans (pair_congr iht ihs) (name_pair _ _))) (name_pair _ _)

private theorem mem_congr_top {x x' A : bSet β} (h : (⊤ : β) ≤ x =ᴮ x') :
    x ∈ᴮ A = x' ∈ᴮ A := by
  apply le_antisymm
  · exact subst_congr_mem_left' (le_top.trans h) le_rfl
  · exact subst_congr_mem_left' (le_top.trans (bv_symm h)) le_rfl

theorem value_congr_top (E : bSet β) {t t' N N' g g' z z' : bSet β}
    (ht : (⊤ : β) ≤ t =ᴮ t') (hN : (⊤ : β) ≤ N =ᴮ N')
    (hg : (⊤ : β) ≤ g =ᴮ g') (hz : (⊤ : β) ≤ z =ᴮ z') :
    value E t N g z = value E t' N' g' z' :=
  mem_congr_top (pair_congr ht (pair_congr hN (pair_congr hg hz)))

theorem checked_value (E t N g z : ZFSet.{0}) :
    value (name E : bSet β) (name t) (name N) (name g) (name z) =
      truth (Scotts.Arithmetic.TermEvaluation.Sem.value E t N g z) := by
  have he := pair_congr (show (⊤ : β) ≤ name t =ᴮ name t from bv_refl)
    (bv_trans (pair_congr bv_refl (name_pair g z)) (name_pair N (ZFSet.pair g z)))
  exact (mem_congr_top (bv_trans he (name_pair _ _))).trans (name_mem _ _)

/-- The concrete ground evaluation set is an actual Boolean name with exactly the correct
entries on genuine term codes and ground finite assignments. -/
theorem evaluationSet_value (c : Scotts.Arithmetic.SetCodes.Code.{0}) (t : TermTree)
    {n : ℕ} (v : Fin n → c.domain) (z : c.domain) :
    value (name (Scotts.Arithmetic.TermEvaluation.evaluationSet c) : bSet β)
      (termName t) (check (domainP n)) (tupleGraph (fun i => name (v i).val)) (name z.val) =
      truth (z = t.eval c v) := by
  rw [value_congr_top _ (termName_code t) (domain_name n) (tupleGraph_name _) bv_refl,
    checked_value]
  exact truth_iff (Scotts.Arithmetic.TermEvaluation.evaluationSet_value_iff c t v z)

theorem termName_mem_catalogue (t : TermTree) :
    (⊤ : β) ≤ termName t ∈ᴮ name Scotts.Arithmetic.TermEvaluation.allTermCodes :=
  subst_congr_mem_left' (bv_symm (termName_code t))
    (name_mem_of_mem (Scotts.Arithmetic.TermEvaluation.code_mem_allTermCodes t))

theorem exists_local_add (t s : bSet β) {Γ : β} (hΓ : ⊥ < Γ)
    (h : Γ ≤ binaryB 3 t s ∈ᴮ name Scotts.Arithmetic.TermEvaluation.allTermCodes) :
    ∃ (p q : TermTree) (Δ : β), ⊥ < Δ ∧ Δ ≤ Γ ∧
      (Δ ≤ t =ᴮ termName p) ∧ (Δ ≤ s =ᴮ termName q) := by
  obtain ⟨r, Δ, hΔ, hΔΓ, hr⟩ := exists_local_name Scotts.Arithmetic.TermEvaluation.allTermCodes
    (binaryB 3 t s) hΓ h
  obtain ⟨p, hp⟩ := ZFSet.mem_range.mp r.property
  have he : Δ ≤ binaryB 3 t s =ᴮ termName p := by
    rw [← hp] at hr
    exact bv_trans hr (le_top.trans (bv_symm (termName_code p)))
  cases p with
  | var i => have ht := SyntaxDecomposition.tagB_reflect hΔ (he.trans eq_of_eq_pair_left); omega
  | zero => have ht := SyntaxDecomposition.tagB_reflect hΔ (he.trans eq_of_eq_pair_left); omega
  | one => have ht := SyntaxDecomposition.tagB_reflect hΔ (he.trans eq_of_eq_pair_left); omega
  | mul p q => have ht := SyntaxDecomposition.tagB_reflect hΔ (he.trans eq_of_eq_pair_left); omega
  | add p q => exact ⟨p, q, Δ, hΔ, hΔΓ,
      he.trans (eq_of_eq_pair_right.trans eq_of_eq_pair_left),
      he.trans (eq_of_eq_pair_right.trans eq_of_eq_pair_right)⟩

theorem exists_local_mul (t s : bSet β) {Γ : β} (hΓ : ⊥ < Γ)
    (h : Γ ≤ binaryB 4 t s ∈ᴮ name Scotts.Arithmetic.TermEvaluation.allTermCodes) :
    ∃ (p q : TermTree) (Δ : β), ⊥ < Δ ∧ Δ ≤ Γ ∧
      (Δ ≤ t =ᴮ termName p) ∧ (Δ ≤ s =ᴮ termName q) := by
  obtain ⟨r, Δ, hΔ, hΔΓ, hr⟩ := exists_local_name Scotts.Arithmetic.TermEvaluation.allTermCodes
    (binaryB 4 t s) hΓ h
  obtain ⟨p, hp⟩ := ZFSet.mem_range.mp r.property
  have he : Δ ≤ binaryB 4 t s =ᴮ termName p := by
    rw [← hp] at hr
    exact bv_trans hr (le_top.trans (bv_symm (termName_code p)))
  cases p with
  | var i => have ht := SyntaxDecomposition.tagB_reflect hΔ (he.trans eq_of_eq_pair_left); omega
  | zero => have ht := SyntaxDecomposition.tagB_reflect hΔ (he.trans eq_of_eq_pair_left); omega
  | one => have ht := SyntaxDecomposition.tagB_reflect hΔ (he.trans eq_of_eq_pair_left); omega
  | add p q => have ht := SyntaxDecomposition.tagB_reflect hΔ (he.trans eq_of_eq_pair_left); omega
  | mul p q => exact ⟨p, q, Δ, hΔ, hΔΓ,
      he.trans (eq_of_eq_pair_right.trans eq_of_eq_pair_left),
      he.trans (eq_of_eq_pair_right.trans eq_of_eq_pair_right)⟩

theorem catalogue_termClosed :
    (⊤ : β) ≤ termClosed (name Scotts.Arithmetic.TermEvaluation.allTermCodes) := by
  apply le_inf
  · apply le_iInf; intro t; apply le_iInf; intro s; rw [← deduction]
    apply le_of_locally_le; intro Γ hΓ hle
    obtain ⟨p, q, Δ, hΔ, hΔΓ, hp, hq⟩ := exists_local_add t s hΓ (hle.trans inf_le_right)
    exact ⟨Δ, hΔ, hΔΓ, le_inf
      (subst_congr_mem_left' (bv_symm hp) (le_top.trans (termName_mem_catalogue p)))
      (subst_congr_mem_left' (bv_symm hq) (le_top.trans (termName_mem_catalogue q)))⟩
  · apply le_iInf; intro t; apply le_iInf; intro s; rw [← deduction]
    apply le_of_locally_le; intro Γ hΓ hle
    obtain ⟨p, q, Δ, hΔ, hΔΓ, hp, hq⟩ := exists_local_mul t s hΓ (hle.trans inf_le_right)
    exact ⟨Δ, hΔ, hΔΓ, le_inf
      (subst_congr_mem_left' (bv_symm hp) (le_top.trans (termName_mem_catalogue p)))
      (subst_congr_mem_left' (bv_symm hq) (le_top.trans (termName_mem_catalogue q)))⟩

end Scotts.Forcing.ArithmeticTermCertificates
end Mod_Scotts_Forcing_ArithmeticTermCertificates

section Mod_Scotts_Forcing_RelativeDefinitionRanks
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Uniform relative definitions over internally quantified ranks

The final formula has only a candidate, a distinguished name, and a ground
parameter catalogue as free variables. The rank height, rank segment, formula
tree, tuple length, tuple graph, and satisfaction certificates are quantified
internally. Its actual Boolean value is computed as a ground-ordinal/tree/tuple
join, not inferred from a standard-set equivalence.
-/

open Fol bSet Lattice Erdos501.FOL
open scoped Flypitch

namespace Scotts.Forcing.RelativeDefinitionRanks

open RelativeDefinitionUniform RelativeDefinitionTruth RelativeDefinitionCatalogue

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

/-- Free context: candidate, distinguished name, parameter catalogue, ordinal height. -/
def rankFormula : bounded_formula L_ZFC 4 :=
  bd_ex (bd_and
    (NativeRenaming.formula (tr Scotts.FOL.RankLevels.rankLevelFormula) ![0, 4])
    (NativeRenaming.formula uniformFormula ![1, 2, 3, 0]))

noncomputable def rankValue (θ C r x : bSet β) : β :=
  ⨆ A : bSet β, RankLevelUniqueness.rankLevelValue θ A ⊓ uniformValue A C r x

theorem rankFormula_realize (θ C r x : bSet β) :
    boolean_realize_bounded_formula (S := V β) (.cons x (.cons r (.cons C (.cons θ .nil))))
      rankFormula .nil = rankValue θ C r x := by
  unfold rankFormula
  erw [boolean_realize_bounded_formula_ex]
  unfold rankValue
  apply iSup_congr
  intro A
  erw [boolean_realize_bounded_formula_and]
  let v : DVec (bSet β) 5 := .cons A (.cons x (.cons r (.cons C (.cons θ .nil))))
  have hr := NativeRenaming.formula_realize (S := V β)
    (tr Scotts.FOL.RankLevels.rankLevelFormula) ![0, 4] v (.cons A (.cons θ .nil)) .nil
    (fun i => by fin_cases i <;> rfl)
  have hu := NativeRenaming.formula_realize (S := V β) uniformFormula ![1, 2, 3, 0]
    v (.cons x (.cons r (.cons C (.cons A .nil)))) .nil
    (fun i => by fin_cases i <;> rfl)
  erw [hr, hu, RankLevelUniqueness.rankLevelFormula_realize, uniformFormula_realize]

theorem uniformValue_domain_congr (A A' C r x : bSet β) {Γ : β}
    (hA : Γ ≤ A =ᴮ A') : Γ ⊓ uniformValue A C r x ≤ uniformValue A' C r x := by
  rw [← uniformFormula_realize, ← uniformFormula_realize]
  apply le_trans (b := (⨅ i : Fin 4, (V β).eq
    ((DVec.cons x (.cons r (.cons C (.cons A .nil)))).nth i.val i.isLt)
    ((DVec.cons x (.cons r (.cons C (.cons A' .nil)))).nth i.val i.isLt)) ⊓
    boolean_realize_bounded_formula (S := V β) (.cons x (.cons r (.cons C (.cons A .nil))))
      uniformFormula .nil)
  · apply inf_le_inf_right
    apply le_iInf
    intro i
    fin_cases i
    · exact bv_refl
    · exact bv_refl
    · exact bv_refl
    · exact hA
  · exact boolean_realize_bounded_formula_congr (inferInstance : Nonempty (V β)) _ _ _ .nil

theorem rankValue_check (θ : Ordinal) (C r x : bSet β) :
    rankValue (check θ.toPSet) C r x = uniformValue (RankHierarchy.stage θ) C r x := by
  apply le_antisymm
  · apply iSup_le
    intro A
    have hA : RankLevelUniqueness.rankLevelValue (check θ.toPSet) A ≤
        A =ᴮ RankHierarchy.stage θ :=
      (le_inf le_rfl (le_top.trans (RankHierarchy.stage_rankLevel θ))).trans
        (RankLevelUniqueness.rankLevel_unique θ A (RankHierarchy.stage θ))
    exact uniformValue_domain_congr A (RankHierarchy.stage θ) C r x hA
  · exact le_iSup_of_le (RankHierarchy.stage θ)
      (le_inf (le_top.trans (RankHierarchy.stage_rankLevel θ)) le_rfl)

theorem rankFormula_eq_groundTruthJoin (θ : Ordinal) (B : PSet) (r x : bSet β) :
    boolean_realize_bounded_formula (S := V β)
      (.cons x (.cons r (.cons (check (parameterCatalogue B)) (.cons (check θ.toPSet) .nil))))
      rankFormula .nil = groundTruthJoin (RankHierarchy.stage θ) B r x := by
  rw [rankFormula_realize, rankValue_check, ← uniformFormula_realize,
    uniformFormula_eq_groundTruthJoin]

/-- Free context: candidate, distinguished name, ground parameter catalogue. -/
def relativeDefinabilityFormula : bounded_formula L_ZFC 3 :=
  OrdinalLocalization.ordinalExistsFormula (NativeRenaming.formula rankFormula ![1, 2, 3, 0])

theorem relativeDefinabilityFormula_realize (B : PSet) (r x : bSet β) :
    boolean_realize_bounded_formula (S := V β)
      (.cons x (.cons r (.cons (check (parameterCatalogue B)) .nil)))
      relativeDefinabilityFormula .nil =
      ⨆ θ : Ordinal, groundTruthJoin (RankHierarchy.stage θ) B r x := by
  unfold relativeDefinabilityFormula
  erw [OrdinalLocalization.ordinalExistsFormula_realize]
  apply iSup_congr
  intro θ
  have hr := NativeRenaming.formula_realize (S := V β) rankFormula ![1, 2, 3, 0]
    (.cons (check θ.toPSet) (.cons x (.cons r (.cons (check (parameterCatalogue B)) .nil))))
    (.cons x (.cons r (.cons (check (parameterCatalogue B)) (.cons (check θ.toPSet) .nil)))) .nil
    (fun i => by fin_cases i <;> rfl)
  exact hr.trans (rankFormula_eq_groundTruthJoin θ B r x)

end Scotts.Forcing.RelativeDefinitionRanks
end Mod_Scotts_Forcing_RelativeDefinitionRanks

section Mod_Scotts_Cohen_CoordinateIntertwinerLimits
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! Extension and completed predecessor unions of coordinate intertwiners. -/

namespace Scotts.Cohen

universe u v w
variable {I : Type u} {J : Type v}

namespace CoordinateIntertwiner

variable {g h : J → Algebra I ≃o Algebra I}

/-- Enlarge a coordinate intertwiner to cover any additional countable set. -/
theorem exists_extension_covering [Uncountable I] [Countable J]
    (p : CoordinateIntertwiner g h) (hg : IsGenericFamily g) (hh : IsGenericFamily h)
    (s : Set I) (hs : s.Countable) :
    ∃ q : CoordinateIntertwiner g h,
      q.toCoordinatePartialAuto.Extends p.toCoordinatePartialAuto ∧ s ⊆ q.coordinates := by
  obtain ⟨q, hcoords, hext⟩ := p.toFactor.exists_coordinate_extension hg hh
    (p.coordinates ∪ s) (p.countable_coordinates.union hs)
  have hpq : p.coordinates ⊆ q.coordinates := Set.subset_union_left.trans hcoords
  refine ⟨q, ⟨hpq, ?_⟩, Set.subset_union_right.trans hcoords⟩
  intro b
  have hb : b.val ∈ p.toFactor.source.carrier := p.toFactor_source.symm.le b.property
  have hbq : b.val ∈ coordinateFactor q.coordinates := b.property.mono hpq
  have heq := hext.2.2 ⟨b.val, hb⟩ (hext.1 hb)
  rw [q.toFactor_iso_val _ hbq, p.toFactor_iso_val _ b.property] at heq
  exact heq

/-- If an actual completed coordinate map extends a family of intertwiners and its
coordinates are exactly their union, invariance and intertwining pass to the completion. -/
noncomputable def of_completed_union {K : Type w} (p : K → CoordinateIntertwiner g h)
    (q : CoordinatePartialAuto I) (hext : ∀ k, q.Extends (p k).toCoordinatePartialAuto)
    (hcoords : q.coordinates = ⋃ k, (p k).coordinates) : CoordinateIntertwiner g h := by
  let a := factorAutoExtension q.coordinates q.iso
  have hstage : ∀ k (b : coordinateFactor (p k).coordinates), a b.val = ((p k).iso b).val := by
    intro k b
    have hb := b.property.mono (hext k).coordinates
    exact (factorAutoExtension_apply q.coordinates q.iso ⟨b.val, hb⟩).trans
      ((hext k).apply b hb)
  have hginv : ∀ j, g j '' coordinateFactor q.coordinates = coordinateFactor q.coordinates := by
    intro j
    rw [hcoords]
    exact invariant_coordinate_iUnion (fun k => (p k).coordinates) (g j) (fun k => (p k).g_invariant j)
  have hhinv : ∀ j, h j '' coordinateFactor q.coordinates = coordinateFactor q.coordinates := by
    intro j
    rw [hcoords]
    exact invariant_coordinate_iUnion (fun k => (p k).coordinates) (h j) (fun k => (p k).h_invariant j)
  have hinter : ∀ j (b : coordinateFactor q.coordinates), a (g j b.val) = h j (a b.val) := by
    intro j b
    apply eq_on_coordinateFactor_of_bits q.coordinates ((g j).trans a) (a.trans (h j)) _ b
    intro i hi
    rw [hcoords] at hi
    obtain ⟨k, hik⟩ := Set.mem_iUnion.mp hi
    have hb : coordinateBit i ∈ coordinateFactor (p k).coordinates := coordinateBit_supported hik
    have hgb : g j (coordinateBit i) ∈ coordinateFactor (p k).coordinates :=
      ((image_eq_self_iff_mem _ _).mp ((p k).g_invariant j) _).mpr hb
    change a (g j (coordinateBit i)) = h j (a (coordinateBit i))
    rw [hstage k ⟨_, hgb⟩, hstage k ⟨_, hb⟩]
    exact (p k).intertwines j ⟨_, hb⟩ hgb
  exact {
    toCoordinatePartialAuto := q
    g_invariant := hginv
    h_invariant := hhinv
    intertwines := by
      intro j b hb
      have heq := hinter j b
      change factorAutoExtension q.coordinates q.iso (g j b.val) =
        h j (factorAutoExtension q.coordinates q.iso b.val) at heq
      rw [factorAutoExtension_apply q.coordinates q.iso ⟨g j b.val, hb⟩,
        factorAutoExtension_apply q.coordinates q.iso b] at heq
      exact heq }

section UnionWithBase

variable {K : Type w} [LinearOrder K] [Countable K]
variable (p₀ : CoordinateIntertwiner g h) (p : K → CoordinateIntertwiner g h)
variable (hbase : ∀ k, (p k).toCoordinatePartialAuto.Extends p₀.toCoordinatePartialAuto)
variable (hmono : ∀ ⦃i j⦄, i ≤ j →
  (p j).toCoordinatePartialAuto.Extends (p i).toCoordinatePartialAuto)

/-- Completed countable union with an initial intertwiner; the family may be empty. -/
noncomputable def unionWithBase : CoordinateIntertwiner g h :=
  let q := CoordinatePartialAuto.unionWithBase p₀.toCoordinatePartialAuto
    (fun k => (p k).toCoordinatePartialAuto) hbase hmono
  of_completed_union (WithBot.recBotCoe p₀ p) q (by
    intro k
    cases k using WithBot.recBotCoe with
    | bot => exact CoordinatePartialAuto.unionWithBase_extends_base _ _ _ _
    | coe k => exact CoordinatePartialAuto.unionWithBase_extends _ _ _ _ k) (by
      change (⋃ k, (CoordinatePartialAuto.familyWithBase p₀.toCoordinatePartialAuto
        (fun k => (p k).toCoordinatePartialAuto) k).coordinates) = _
      apply Set.iUnion_congr
      intro k
      cases k using WithBot.recBotCoe <;> rfl)

theorem unionWithBase_extends_base :
    (unionWithBase p₀ p hbase hmono).toCoordinatePartialAuto.Extends p₀.toCoordinatePartialAuto :=
  CoordinatePartialAuto.unionWithBase_extends_base p₀.toCoordinatePartialAuto
    (fun k => (p k).toCoordinatePartialAuto) hbase hmono

theorem unionWithBase_extends (k : K) :
    (unionWithBase p₀ p hbase hmono).toCoordinatePartialAuto.Extends
      (p k).toCoordinatePartialAuto :=
  CoordinatePartialAuto.unionWithBase_extends p₀.toCoordinatePartialAuto
    (fun k => (p k).toCoordinatePartialAuto) hbase hmono k

end UnionWithBase

end CoordinateIntertwiner
end Scotts.Cohen
end Mod_Scotts_Cohen_CoordinateIntertwinerLimits

section Mod_Scotts_Cohen_AllGenericTruth
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! Transfer of actual expanded-ground first-order truth between small
generic presentations inside the full uncountable Cohen extension. The second
presentation may have a kernel. The proof uses dense local full automorphisms,
not an unwarranted elementarity assertion for complete homomorphisms.

Parameters may have arbitrary rank: they are required to be invariant under
the common-base fixer, rather than to be names in the smaller Boolean universe.
The specified truth value on the faithful presentation must be in its range;
relative homogeneity supplies that separate reading premise. -/

namespace Scotts.Cohen

open Set bSet Fol Scotts.Forcing Scotts.Forcing.GroundStructure
open scoped Flypitch

variable {I β : Type} [Uncountable I] [NontrivialCompleteBooleanAlgebra β]

/-- A regular-open reading obtained at a faithful presentation works at
every complete-homomorphism presentation agreeing on the parameter base.
Quantifiers in the displayed formula range over all ambient Boolean names. -/
theorem ground_truth_transfer_of_common_base_invariance
    (j k : CompleteLatticeHom β (Algebra I)) (hk : Function.Injective k)
    (s t : Set I) (hs : s.Countable) (ht : t.Countable)
    (hjs : ∀ b, Supports s (j b).val) (hkt : ∀ b, Supports t (k b).val)
    {n : ℕ} (φ : bounded_formula language (n + 1))
    (x : bSet β) (w : DVec (bSet (Algebra I)) n)
    (hw : ∀ σ : Algebra I ≃o Algebra I,
      (∀ b, j b = k b → σ (k b) = k b) → ∀ i : Fin n,
      (⊤ : Algebra I) ≤ mapName σ (w.nth i.val i.isLt) =ᴮ w.nth i.val i.isLt)
    (b : β) (hb : realize φ (.cons (homName k x) w) = k b) :
    realize φ (.cons (homName j x) w) = j b := by
  apply eq_of_dense_local_agreement
  intro Γ hΓ
  obtain ⟨q, σ, hq, hqΓ, hlocal, hcommon⟩ :=
    exists_local_embedding_conjugacy j k hk s t hs ht hjs hkt Γ hΓ
  have hn := mapName_homName_eq_of_local_agreement σ k j q hlocal x
  have henv : ∀ i : Fin (n + 1),
      q ≤ (DVec.map (mapName σ) (.cons (homName k x) w)).nth i.val i.isLt =ᴮ
        (DVec.cons (homName j x) w).nth i.val i.isLt := by
    intro ⟨i, hi⟩
    cases i with
    | zero => exact hn
    | succ i =>
        change q ≤ (DVec.map (mapName σ) w).nth i (by omega) =ᴮ w.nth i (by omega)
        rw [DVec.map_nth]
        exact le_top.trans (hw σ hcommon ⟨i, by omega⟩)
  refine ⟨q, hq, hqΓ, ?_⟩
  calc
    q ⊓ realize φ (.cons (homName j x) w) =
        q ⊓ realize φ (DVec.map (mapName σ) (.cons (homName k x) w)) :=
      (realize_congr_below φ _ _ q henv).symm
    _ = q ⊓ σ (realize φ (.cons (homName k x) w)) := by rw [realize_covariance]
    _ = q ⊓ σ (k b) := by rw [hb]
    _ = q ⊓ j b := hlocal b

/-- Ground parameters supply the invariance premise automatically. -/
theorem ground_truth_transfer_with_check_parameters
    (j k : CompleteLatticeHom β (Algebra I)) (hk : Function.Injective k)
    (s t : Set I) (hs : s.Countable) (ht : t.Countable)
    (hjs : ∀ b, Supports s (j b).val) (hkt : ∀ b, Supports t (k b).val)
    {n : ℕ} (φ : bounded_formula language (n + 1))
    (x : bSet β) (w : DVec PSet n) (b : β)
    (hb : realize φ (.cons (homName k x) (DVec.map check w)) = k b) :
    realize φ (.cons (homName j x) (DVec.map check w)) = j b := by
  apply ground_truth_transfer_of_common_base_invariance j k hk s t hs ht hjs hkt φ x _ _ b hb
  intro σ _ i
  rw [DVec.map_nth, mapName_check]
  exact bv_refl

end Scotts.Cohen
end Mod_Scotts_Cohen_AllGenericTruth

section Mod_Scotts_Cohen_ProductRelativeFamilyReadings
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Simultaneous local ground readings on a fixed factor

A countable family of full relative automorphisms can be read on one specified
ground countable Cohen factor below a single positive left condition. Each
ground reading fixes the complement of its own countable enlargement. The
enlargements are not asserted to be invariant under the relative maps.
-/

namespace Scotts.Cohen.ProductRelativeFamilyReadings

open Set bSet Flypitch Flypitch.RegularOpens Scotts.Forcing
open scoped Flypitch

variable {I : Type} {K : Type*} [Uncountable I] [Countable K]
variable {X : Type} [TopologicalSpace X] [Nonempty X]

/-- Simultaneous readings retain the complement-fixing clause of each
individual reading, and work also when the index type is empty. -/
theorem exists_local_ground_autos {D : Set (RegularOpens X)} (hD : DenseOmegaClosed D)
    (Q : K → ProductRelativeAutomorphisms.leftFixer X (Set I))
    (S : Set I) (hS : S.Countable) (a : RegularOpens X) (ha : ⊥ < a) :
    ∃ d : RegularOpens X, d ∈ D ∧ ⊥ < d ∧ d ≤ a ∧
      ∃ (T : K → Set I) (σ : K → Algebra I ≃o Algebra I),
        (∀ k, (T k).Countable ∧ S ⊆ T k) ∧
        (∀ k (b : coordinateFactor S),
          ProductAlgebra.leftHom d ⊓ (Q k).val (ProductAlgebra.rightHom b.val) =
            ProductAlgebra.leftHom d ⊓ ProductAlgebra.rightHom (σ k b.val)) ∧
        ∀ k (b : coordinateFactor (T k)ᶜ), σ k b.val = b.val := by
  classical
  obtain ⟨a₀, ha₀D, ha₀a⟩ := hD.1.2 a ha
  cases isEmpty_or_nonempty K with
  | inl hK =>
    refine ⟨a₀, ha₀D, nonzero_of_mem_DenseOmegaClosed hD ha₀D, ha₀a,
      (fun _ => S), (fun _ => OrderIso.refl _), (fun _ => ⟨hS, Subset.rfl⟩), ?_, ?_⟩
    · intro k
      exact isEmptyElim k
    · intro k b
      rfl
  | inr hK =>
    obtain ⟨e, he⟩ := exists_surjective_nat K
    choose index hindex using he
    let C := {d : RegularOpens X // d ∈ D ∧ d ≤ a}
    have hstep (n : ℕ) (c : C) :
        ∃ (c' : C) (T : Set I) (σ : Algebra I ≃o Algebra I),
          c'.val ≤ c.val ∧ T.Countable ∧ S ⊆ T ∧
          (∀ b : coordinateFactor S,
            ProductAlgebra.leftHom c'.val ⊓ (Q (e n)).val (ProductAlgebra.rightHom b.val) =
              ProductAlgebra.leftHom c'.val ⊓ ProductAlgebra.rightHom (σ b.val)) ∧
          ∀ b : coordinateFactor Tᶜ, σ b.val = b.val := by
      obtain ⟨d, hdD, _, hdc, T, σ, hT, hST, hread, hfix⟩ :=
        ProductRelativeReadings.exists_local_ground_auto hD (Q (e n)) S hS c.val
          (nonzero_of_mem_DenseOmegaClosed hD c.property.1)
      exact ⟨⟨d, hdD, hdc.trans c.property.2⟩, T, σ, hdc, hT, hST, hread, hfix⟩
    choose next support auto hs using hstep
    let c : ℕ → C := Nat.rec ⟨a₀, ha₀D, ha₀a⟩ (fun n t => next n t)
    have hchain (n : ℕ) : (c (n + 1)).val ≤ (c n).val := (hs n (c n)).1
    let d := ⨅ n, (c n).val
    have hdD : d ∈ D := hD.2 (fun n => (c n).val) (fun n => (c n).property.1)
      (fun n => nonzero_of_mem_DenseOmegaClosed hD (c n).property.1) hchain
    refine ⟨d, hdD, nonzero_of_mem_DenseOmegaClosed hD hdD,
      (iInf_le _ 0).trans ha₀a, (fun k => support (index k) (c (index k))),
      (fun k => auto (index k) (c (index k))), ?_, ?_, ?_⟩
    · intro k
      exact ⟨(hs (index k) (c (index k))).2.1, (hs (index k) (c (index k))).2.2.1⟩
    · intro k b
      have hread := (hs (index k) (c (index k))).2.2.2.1 b
      rw [hindex k] at hread
      exact ProductAlgebra.localization_mono
        ((Q k).val (ProductAlgebra.rightHom b.val))
        (auto (index k) (c (index k)) b.val) (iInf_le _ (index k + 1)) hread
    · intro k
      exact (hs (index k) (c (index k))).2.2.2.2

/-- The reading-only interface, without retaining the individual supports. -/
theorem exists_simultaneous_reading {D : Set (RegularOpens X)} (hD : DenseOmegaClosed D)
    (Q : K → ProductRelativeAutomorphisms.leftFixer X (Set I))
    (S : Set I) (hS : S.Countable) (a : RegularOpens X) (ha : ⊥ < a) :
    ∃ d : RegularOpens X, d ∈ D ∧ ⊥ < d ∧ d ≤ a ∧
      ∃ σ : K → Algebra I ≃o Algebra I, ∀ k (b : coordinateFactor S),
        ProductAlgebra.leftHom d ⊓ (Q k).val (ProductAlgebra.rightHom b.val) =
          ProductAlgebra.leftHom d ⊓ ProductAlgebra.rightHom (σ k b.val) := by
  obtain ⟨d, hdD, hd, hda, _, σ, _, hread, _⟩ :=
    exists_local_ground_autos hD Q S hS a ha
  exact ⟨d, hdD, hd, hda, σ, hread⟩

end Scotts.Cohen.ProductRelativeFamilyReadings
end Mod_Scotts_Cohen_ProductRelativeFamilyReadings

section Mod_Scotts_Forcing_PreimageDefinitions
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Substitution of an actually defined preimage into a unique definition.
This makes the single-real coding construction applicable to arbitrary-rank
objects defined from its rows, not only to the rows themselves. -/

open Fol bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.PreimageDefinitions

open GroundStructure DefinablePreimages

set_option backward.isDefEq.respectTransparency false

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

theorem parameter_ext {n} (φ : bounded_formula L_ZFC (n + 2))
    (p : DVec (bSet β) n) (x : bSet β) :
    B_ext (fun r => boolean_realize_bounded_formula (S := V β) (.cons x (.cons r p)) φ .nil) := by
  intro r s
  apply le_trans (b := (⨅ i : Fin (n + 2), (V β).eq
    ((DVec.cons x (.cons r p)).nth i.val i.isLt)
    ((DVec.cons x (.cons s p)).nth i.val i.isLt)) ⊓
    boolean_realize_bounded_formula (S := V β) (.cons x (.cons r p)) φ .nil)
  · apply inf_le_inf_right
    apply le_iInf; intro i
    exact Fin.cases bv_refl (fun j => Fin.cases le_rfl (fun _ => bv_refl) j) i
  · exact boolean_realize_bounded_formula_congr (S := V β) inferInstance _ _ φ .nil

theorem unique_parameter_ext {n} (φ : bounded_formula L_ZFC (n + 2))
    (p : DVec (bSet β) n) (x : bSet β) :
    B_ext (fun r => pureUniqueDefinitionValue φ (.cons r p) x) :=
  B_ext_inf (parameter_ext φ p x)
    (B_ext_iInf (h := fun y => B_ext_imp (h₁ := parameter_ext φ p y) (h₂ := B_ext_const)))

theorem groundReal_parameter_ext (x : bSet β) : B_ext (fun r => pureGroundRealValue r x) :=
  B_ext_iSup (h := fun _ => B_ext_iSup (h := fun _ =>
    B_ext_iSup (h := fun φ => unique_parameter_ext φ _ x)))

def originalVariables {n} : Fin (n + 2) → Fin (n + 5) :=
  Fin.cases 1 (fun j => Fin.cases 0 (fun i => ⟨i.val + 3, by omega⟩) j)

def preimageVariables (n : ℕ) : Fin 4 → Fin (n + 5) :=
  ![0, 2, ⟨n + 4, by omega⟩, ⟨n + 3, by omega⟩]

/-- Context: candidate, new distinguished parameter, original parameters,
then the domain and graph of the decoding preimage. -/
def replacement {n} (φ : bounded_formula L_ZFC (n + 2)) : bounded_formula L_ZFC (n + 4) :=
  bd_ex (bd_and (NativeRenaming.formula preimageFormula (preimageVariables n))
    (NativeRenaming.formula φ originalVariables))

theorem replacement_realize {n} (φ : bounded_formula L_ZFC (n + 2))
    (p : DVec (bSet β) n) (A f R x : bSet β) :
    boolean_realize_bounded_formula (S := V β) (.cons x (.cons R ((p.concat A).concat f)))
      (replacement φ) .nil =
    boolean_realize_bounded_formula (S := V β)
      (.cons x (.cons (DefinablePreimages.preimage A f R) p)) φ .nil := by
  have hbody (r : bSet β) : boolean_realize_bounded_formula (S := V β)
      (.cons r (.cons x (.cons R ((p.concat A).concat f))))
      (bd_and (NativeRenaming.formula preimageFormula (preimageVariables n))
        (NativeRenaming.formula φ originalVariables)) .nil =
      (r =ᴮ DefinablePreimages.preimage A f R) ⊓
        boolean_realize_bounded_formula (S := V β) (.cons x (.cons r p)) φ .nil := by
    erw [boolean_realize_bounded_formula_and]
    have hpre := NativeRenaming.formula_realize (S := V β) preimageFormula (preimageVariables n)
      (.cons r (.cons x (.cons R ((p.concat A).concat f)))) (.cons r (.cons R (.cons f (.cons A .nil))))
      .nil (fun i => by
        fin_cases i
        · rfl
        · rfl
        · change ((p.concat A).concat f).nth (n + 1) _ = f
          exact DVec.concat_nth_last _ _ _
        · change ((p.concat A).concat f).nth n _ = A
          rw [DVec.concat_nth _ _ _ _ (Nat.lt_succ_self n), DVec.concat_nth_last])
    have horig := NativeRenaming.formula_realize (S := V β) φ originalVariables
      (.cons r (.cons x (.cons R ((p.concat A).concat f)))) (.cons x (.cons r p)) .nil
      (fun i => by
        refine Fin.cases rfl (fun j => Fin.cases rfl (fun k => ?_) j) i
        change ((p.concat A).concat f).nth k.val _ = p.nth k.val k.isLt
        rw [DVec.concat_nth _ _ _ _ (by omega), DVec.concat_nth _ _ _ _ k.isLt])
    erw [hpre, horig, preimageFormula_realize]
  unfold replacement
  erw [boolean_realize_bounded_formula_ex]
  simp only [hbody]
  apply le_antisymm
  · apply iSup_le; intro r
    exact parameter_ext φ p x r (DefinablePreimages.preimage A f R)
  · exact le_iSup_of_le (DefinablePreimages.preimage A f R) (le_inf bv_refl le_rfl)

theorem replacement_unique {n} (φ : bounded_formula L_ZFC (n + 2))
    (p : DVec (bSet β) n) (A f R x : bSet β) :
    pureUniqueDefinitionValue (replacement φ) (.cons R ((p.concat A).concat f)) x =
      pureUniqueDefinitionValue φ (.cons (DefinablePreimages.preimage A f R) p) x := by
  unfold pureUniqueDefinitionValue
  erw [replacement_realize]
  congr 1
  apply iInf_congr; intro y
  erw [replacement_realize]

theorem groundReal_preimage (A f : PSet) (R x : bSet β) :
    pureGroundRealValue (DefinablePreimages.preimage (check A) (check f) R) x ≤
      pureGroundRealValue R x := by
  apply iSup_le; intro n
  apply iSup_le; intro p
  apply iSup_le; intro φ
  apply le_iSup_of_le (n + 2)
  apply le_iSup_of_le ((p.concat A).concat f)
  apply le_iSup_of_le (replacement φ)
  simpa only [DVec.map_concat] using (replacement_unique φ (p.map check) (check A) (check f) R x).ge

theorem row_definitions_use_single_real (r : ℕ → bSet β) {Γ : β}
    (hr : ∀ n, Γ ≤ r n ⊆ᴮ omega) (n : ℕ) (x : bSet β) :
    Γ ⊓ pureGroundRealValue (r n) x ≤ pureGroundRealValue (RealSequenceCodes.combined r) x := by
  apply le_trans _ (groundReal_preimage PSet.omega (RealSequenceCodes.rowGraph n)
    (RealSequenceCodes.combined r) x)
  exact (le_inf (inf_le_left.trans (RealSequenceCodes.preimage_combined r hr n)) inf_le_right).trans
    (groundReal_parameter_ext x _ _)

end Scotts.Forcing.PreimageDefinitions
end Mod_Scotts_Forcing_PreimageDefinitions

section Mod_Scotts_Cohen_InternalCH
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! The literal CH clause in the final Scott sentence. The proof supplies an
actual bijection, rather than replacing that clause by a weaker comparison. -/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Cohen.InternalCH

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

noncomputable def groundReal (r : Set ℕ) : bSet β := by
  classical
  exact realName (fun n => if n ∈ r then ⊤ else ⊥)

theorem different_bit {f g : ℕ → β} (n : ℕ) (hf : f n = ⊤) (hg : g n = ⊥) :
    realName f =ᴮ realName g ≤ ⊥ := by
  have hp : (⊤ : β) ≤ of_nat n ∈ᴮ realName f := by
    change ⊤ ≤ nameBits (realName f) n
    simp only [nameBits_realName, hf, le_refl]
  have hq := bv_rw' (bv_symm (le_rfl : realName f =ᴮ realName g ≤ realName f =ᴮ realName g))
    (ϕ := fun x => of_nat n ∈ᴮ x) (h_congr := B_ext_mem_right) (H_new := le_top.trans hp)
  change realName f =ᴮ realName g ≤ nameBits (realName g) n at hq
  simpa only [nameBits_realName, hg] using hq

theorem groundReal_distinct {r s : Set ℕ} (hne : r ≠ s) :
    (groundReal r : bSet β) =ᴮ groundReal s ≤ ⊥ := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, ¬ (n ∈ r ↔ n ∈ s) :=
    not_forall.mp (fun h => hne (Set.ext h))
  by_cases hr : n ∈ r
  · have hs : n ∉ s := fun hs => hn ⟨fun _ => hs, fun _ => hr⟩
    exact different_bit n (if_pos hr) (if_neg hs)
  · have hs : n ∈ s := by
      by_contra hs
      exact hn ⟨fun h => (hr h).elim, fun h => (hs h).elim⟩
    rw [bv_eq_symm]
    exact different_bit n (if_pos hs) (if_neg hr)

theorem ground_aleph_one_injects_reals :
    (⊤ : β) ≤ injects_into (check (PSet.card_ex (Cardinal.aleph 1))) (bv_powerset omega) := by
  classical
  let a : PSet := PSet.card_ex (Cardinal.aleph 1)
  have hcard : Cardinal.mk a.Type ≤ Cardinal.mk (Set ℕ) := by
    rw [Cardinal.mk_set_nat, show Cardinal.mk a.Type = Cardinal.aleph 1 from
      PSet.mk_type_mk_eq _ (Cardinal.aleph0_le_aleph 1)]
    exact Cardinal.aleph_one_le_continuum
  obtain ⟨j⟩ := (Cardinal.le_def a.Type (Set ℕ)).mp hcard
  apply Scotts.Forcing.FamilyInjections.check_injects_of_distinct a
    (fun i j h => by
      by_contra hn
      exact PSet.ordinalMk_inj (Cardinal.aleph 1).ord i j hn h)
    (fun i => groundReal (j i)) (bv_powerset omega)
  · intro i; exact realName_mem_powerset_omega _
  · intro i k hik; exact groundReal_distinct (fun h => hik (j.injective h))

theorem reals_inject_ground_aleph_one_of_upper_bound
    (hupper : (⊤ : β) ≤ larger_than (check (PSet.card_ex (Cardinal.aleph 1))) (bv_powerset omega)) :
    (⊤ : β) ≤ injects_into (bv_powerset omega) (check (PSet.card_ex (Cardinal.aleph 1))) := by
  let a : PSet := PSet.card_ex (Cardinal.aleph 1)
  obtain ⟨e, he⟩ := Scotts.Forcing.Enumeration.exists_familyName_of_larger_than a
    (bv_powerset omega) (realName (fun _ => ⊥))
    hupper
    (realName_mem_powerset_omega _)
  have hi := Scotts.Forcing.FamilyInjections.family_injects_check a
    (fun i j h => by
      by_contra hn
      exact PSet.ordinalMk_inj (Cardinal.aleph 1).ord i j hn h) e
  exact bv_rw' he (h_congr := B_ext_injects_into_left) (H_new := hi)

theorem reals_inject_ground_aleph_one
    (hCH : Cardinal.continuum.{0} = Cardinal.aleph 1)
    (hβ : Cardinal.mk β ≤ Cardinal.continuum) :
    (⊤ : β) ≤ injects_into (bv_powerset omega) (check (PSet.card_ex (Cardinal.aleph 1))) :=
  reals_inject_ground_aleph_one_of_upper_bound (powerset_omega_at_most_ground_aleph_one hCH hβ)

theorem reals_bijection_ground_aleph_one
    (hCH : Cardinal.continuum.{0} = Cardinal.aleph 1)
    (hβ : Cardinal.mk β ≤ Cardinal.continuum) :
    (⊤ : β) ≤ ⨆ f : bSet β,
      is_injective_function (bv_powerset omega) (check (PSet.card_ex (Cardinal.aleph 1))) f ⊓
      is_surj (bv_powerset omega) (check (PSet.card_ex (Cardinal.aleph 1))) f :=
  Scotts.Forcing.SchroederBernstein.exists_bijection
    (reals_inject_ground_aleph_one hCH hβ) ground_aleph_one_injects_reals

open Fol Erdos501.FOL Scotts.FOL.SetCardinality Scotts.Forcing.CardinalityPredicates
open Scotts.FOL.Composition

set_option backward.isDefEq.respectTransparency false

theorem reals_sizeAlephOneFormula
    (hCH : Cardinal.continuum.{0} = Cardinal.aleph 1)
    (hβ : Cardinal.mk β ≤ Cardinal.continuum) (hccc : CCC β) :
    (⊤ : β) ≤ boolean_realize_bounded_formula (S := V β)
      (.cons (bv_powerset omega) .nil) (tr sizeAlephOneFormula) .nil := by
  rw [sizeAlephOneFormula_realize]
  apply le_iSup_of_le (check (PSet.card_ex (Cardinal.aleph 1)))
  refine le_inf ?_ (reals_bijection_ground_aleph_one hCH hβ)
  simpa only [omegaOneFormula_realize] using check_omegaOneFormula hccc

theorem forces_chSentence
    (hCH : Cardinal.continuum.{0} = Cardinal.aleph 1)
    (hβ : Cardinal.mk β ≤ Cardinal.continuum) (hccc : CCC β) :
    ⊤ ⊩[V β] tr Scotts.FOL.ScottStatement.chSentence := by
  change (⊤ : β) ≤ boolean_realize_bounded_formula (S := V β) (dvecOfCtx ![])
    (tr (predicateF sizeAlephOneFormula ![powT omT] 0)) .nil
  rw [Scotts.Forcing.BooleanComposition.predicateF_one_realize]
  exact reals_sizeAlephOneFormula hCH hβ hccc

theorem cohen_forces_chSentence {I : Type} [Infinite I]
    (hCH : Cardinal.continuum.{0} = Cardinal.aleph 1)
    (hI : Cardinal.mk I ≤ Cardinal.aleph 1) :
    ⊤ ⊩[V (Algebra I)] tr Scotts.FOL.ScottStatement.chSentence :=
  forces_chSentence hCH (algebra_cardinal_le_continuum (hCH ▸ hI)) (ccc I)

/-- The same literal clause follows from a preserved ground aleph one and a
cardinal upper bound, without assuming CH in the metatheory. -/
theorem forces_chSentence_of_upper_bound
    (hpres : (⊤ : β) ≤ (larger_than omega (check (PSet.card_ex (Cardinal.aleph 1))))ᶜ)
    (hupper : (⊤ : β) ≤ larger_than (check (PSet.card_ex (Cardinal.aleph 1))) (bv_powerset omega)) :
    ⊤ ⊩[V β] tr Scotts.FOL.ScottStatement.chSentence := by
  change (⊤ : β) ≤ boolean_realize_bounded_formula (S := V β) (dvecOfCtx ![])
    (tr (predicateF sizeAlephOneFormula ![powT omT] 0)) .nil
  rw [Scotts.Forcing.BooleanComposition.predicateF_one_realize]
  change (⊤ : β) ≤ boolean_realize_bounded_formula (S := V β)
    (.cons (bv_powerset omega) .nil) (tr sizeAlephOneFormula) .nil
  rw [sizeAlephOneFormula_realize]
  apply le_iSup_of_le (check (PSet.card_ex (Cardinal.aleph 1)))
  refine le_inf ?_ (Scotts.Forcing.SchroederBernstein.exists_bijection
    (reals_inject_ground_aleph_one_of_upper_bound hupper) ground_aleph_one_injects_reals)
  refine le_inf (Ord_card_ex (Cardinal.aleph 1)) (le_inf ?_ ?_)
  · exact bv_rw' (aleph_one_check_is_aleph_one_of_omega_lt hpres)
      (ϕ := fun x => (injects_into x omega)ᶜ)
      (h_congr := B_ext_neg (h := B_ext_injects_into_left)) (H_new := a1_not_le_omega)
  · apply le_iInf; intro x; rw [← _root_.deduction]
    exact injects_into_omega_of_mem_aleph_one_check inf_le_right

open collapse_algebra in
/-- Flypitch's closed-collapse first stage forces the exact CH sentence used
here. This does not yet iterate the later Cohen construction over that stage. -/
theorem collapse_forces_chSentence :
    ⊤ ⊩[V 𝔹_collapse] tr Scotts.FOL.ScottStatement.chSentence := by
  apply forces_chSentence_of_upper_bound omega_lt_aleph_one_collapse
  simpa only [compl_compl] using (aleph_one_not_lt_powerset_omega (Γ := (⊤ : 𝔹_collapse)))

theorem chSentence_isSatisfiable :
    (Erdos501.FOL.ZFC ∪ {Scotts.FOL.ScottStatement.chSentence}).IsSatisfiable :=
  Scotts.FOL.isSatisfiable_of_forces collapse_forces_chSentence

end Scotts.Cohen.InternalCH
end Mod_Scotts_Cohen_InternalCH

section Mod_Scotts_Forcing_InternalSequenceChoice
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Uniform choices along the genuine internal natural numbers. The coordinate
witnesses supplied by the proved maximum principle are assembled into an actual
set name, so mixed inputs are covered by equality and membership semantics. -/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.InternalSequenceChoice

open ArithmeticOperations FiniteCheck TupleAssignments
variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

theorem coordinate_congr (v : ℕ → bSet β) (i j : (omega : bSet β).type) :
    omega.func i =ᴮ omega.func j ≤ v i.down =ᴮ v j.down := by
  by_cases h : i.down = j.down
  · rw [h]; exact bv_refl
  · exact (check_nat_ne h).le.trans bot_le

noncomputable def sequenceName (v : ℕ → bSet β) : bSet β :=
  functionMk (u := omega) (fun i => v i.down) (coordinate_congr v)

theorem sequenceName_entry (v : ℕ → bSet β) (n : ℕ) :
    (⊤ : β) ≤ pair (numeral n) (v n) ∈ᴮ sequenceName v :=
  @functionMk_self β _ omega (fun i => v i.down) (coordinate_congr v) (ULift.up n)

theorem sequenceName_function {v : ℕ → bSet β} {Γ : β}
    (hv : ∀ n, Γ ≤ v n ∈ᴮ omega) : Γ ≤ is_function omega omega (sequenceName v) := by
  apply le_inf
  · apply le_inf (le_top.trans (functionMk_is_func _ (coordinate_congr v)))
    apply le_iInf; intro x; rw [← deduction]
    apply le_of_locally_le; intro Δ hΔ hle
    obtain ⟨i, Θ, hΘ, hΘΔ, hi⟩ := eq_check_of_mem_check hΔ (hle.trans inf_le_right)
    exact ⟨Θ, hΘ, hΘΔ, le_iSup_of_le (v i.down)
      (le_inf (hΘΔ.trans (hle.trans (inf_le_left.trans (hv i.down))))
        (subst_congr_mem_left' (pair_congr (bv_symm hi) bv_refl)
          (le_top.trans (sequenceName_entry v i.down))))⟩
  · rw [subset_unfold']; apply le_iInf; intro t; rw [← deduction]
    rw [mem_unfold, inf_iSup_eq]
    apply iSup_le; intro i
    exact subst_congr_mem_left' (bv_symm (inf_le_right.trans inf_le_right))
      (mem_prod (le_top.trans (numeral_mem_omega i.down)) (inf_le_left.trans (hv i.down)))

theorem sequenceName_satisfies (R : bSet β → bSet β → β)
    (hleft : ∀ y, B_ext (fun x => R x y)) (hright : ∀ x, B_ext (R x))
    {v : ℕ → bSet β} {Γ : β} (hv : ∀ n, Γ ≤ R (numeral n) (v n)) :
    ∀ x y : bSet β, Γ ⊓ (pair x y ∈ᴮ sequenceName v) ≤ R x y := by
  intro x y
  rw [mem_unfold, inf_iSup_eq]
  apply iSup_le; intro i
  have hx : Γ ⊓ ((sequenceName v).bval i ⊓ (pair x y =ᴮ (sequenceName v).func i)) ≤ x =ᴮ numeral i.down :=
    inf_le_right.trans (inf_le_right.trans eq_of_eq_pair_left)
  have hy : Γ ⊓ ((sequenceName v).bval i ⊓ (pair x y =ᴮ (sequenceName v).func i)) ≤ y =ᴮ v i.down :=
    inf_le_right.trans (inf_le_right.trans eq_of_eq_pair_right)
  exact bv_rw' hx (h_congr := hleft y)
    (H_new := bv_rw' hy (h_congr := hright (numeral i.down)) (H_new := inf_le_left.trans (hv i.down)))

/-- Actual countable choice for an extensional Boolean relation on omega. This
will supply the witness sequence in the quantified step of internal Łoś. -/
theorem exists_sequence (R : bSet β → bSet β → β)
    (hleft : ∀ y, B_ext (fun x => R x y)) (hright : ∀ x, B_ext (R x)) {Γ : β}
    (htotal : ∀ x : bSet β, Γ ⊓ (x ∈ᴮ omega) ≤ ⨆ y : bSet β, (y ∈ᴮ omega) ⊓ R x y) :
    ∃ f : bSet β, Γ ≤ is_function omega omega f ∧
      ∀ x y : bSet β, Γ ⊓ (pair x y ∈ᴮ f) ≤ R x y := by
  have hc (n : ℕ) : ∃ y : bSet β, Γ ≤ (y ∈ᴮ omega) ⊓ R (numeral n) y := by
    apply exists_convert _ (B_ext_inf B_ext_mem_left (hright (numeral n)))
    exact (le_inf le_rfl (le_top.trans (numeral_mem_omega n))).trans (htotal (numeral n))
  choose v hv using hc
  exact ⟨sequenceName v, sequenceName_function (fun n => (hv n).trans inf_le_left),
    sequenceName_satisfies R hleft hright (fun n => (hv n).trans inf_le_right)⟩

end Scotts.Forcing.InternalSequenceChoice
end Mod_Scotts_Forcing_InternalSequenceChoice

section Mod_Scotts_Forcing_InternalUltrapowerCardinality
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Actual internal cardinal upper bounds for the sequence quotient, using its
canonical coefficient catalogue. No ground ultrapower is substituted for it. -/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.InternalUltrapowerCardinality

open InternalUltrapowerRelations Scotts.Cohen

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

theorem quotient_subset_catalogue (U : bSet β) :
    (⊤ : β) ≤ quotientDomain U ⊆ᴮ familyName
      (fun i : (sequences (β := β)).type => className U (sequences.func i)) := by
  rw [subset_unfold']
  apply le_iInf; intro x; rw [← deduction, mem_quotient, top_inf_eq]
  apply iSup_le; intro f
  have hf : (f ∈ᴮ sequences) ≤ ⨆ i : (sequences (β := β)).type, f =ᴮ sequences.func i := by
    rw [mem_unfold]
    exact iSup_mono (fun _ => inf_le_right)
  apply (inf_le_inf hf le_rfl).trans
  rw [iSup_inf_eq]
  apply iSup_le; intro i
  rw [mem_familyName]
  exact le_iSup_of_le i (bv_trans inf_le_right (class_congr U inf_le_left))

theorem sequence_indices_small (hβ : Cardinal.mk β ≤ Cardinal.continuum) :
    Cardinal.mk (sequences (β := β)).type ≤ Cardinal.continuum := by
  change Cardinal.mk ((ULift ℕ × ULift ℕ) → β) ≤ Cardinal.continuum
  rw [Cardinal.mk_arrow, Cardinal.lift_id', Cardinal.lift_id']
  exact (Cardinal.power_le_power_right hβ).trans
    ((Cardinal.power_le_power_left Cardinal.continuum_ne_zero Cardinal.mk_le_aleph0).trans_eq
      Cardinal.continuum_power_aleph0)

theorem quotient_injects_ground_aleph_one (U : bSet β)
    (hCH : Cardinal.continuum.{0} = Cardinal.aleph 1)
    (hβ : Cardinal.mk β ≤ Cardinal.continuum) :
    (⊤ : β) ≤ injects_into (quotientDomain U) (check (PSet.card_ex (Cardinal.aleph 1))) := by
  classical
  let a : PSet := PSet.card_ex (Cardinal.aleph 1)
  have hcard : Cardinal.mk (sequences (β := β)).type ≤ Cardinal.mk a.Type := by
    rw [show Cardinal.mk a.Type = Cardinal.aleph 1 from
      PSet.mk_type_mk_eq _ (Cardinal.aleph0_le_aleph 1)]
    exact (sequence_indices_small hβ).trans_eq hCH
  obtain ⟨j⟩ := (Cardinal.le_def (sequences (β := β)).type a.Type).mp hcard
  let : Nonempty (sequences (β := β)).type := ⟨fun _ => ⊥⟩
  let e : a.Type → (sequences (β := β)).type := Function.invFun j
  have he : Function.Surjective e := (Function.leftInverse_invFun j.injective).surjective
  have hsub : (⊤ : β) ≤ quotientDomain U ⊆ᴮ familyName (fun i => className U (sequences.func (e i))) := by
    apply subset_trans' (quotient_subset_catalogue U)
    rw [subset_unfold']
    apply le_iInf; intro x; rw [← deduction, top_inf_eq, mem_familyName]
    apply iSup_le; intro i
    obtain ⟨k, hk⟩ := he i
    rw [mem_familyName]
    apply le_iSup_of_le k
    rw [hk]
  apply injects_into_trans (injects_into_of_subset hsub)
  apply FamilyInjections.family_injects_check a
  intro i k h
  by_contra hn
  exact PSet.ordinalMk_inj (Cardinal.aleph 1).ord i k hn h

end Scotts.Forcing.InternalUltrapowerCardinality
end Mod_Scotts_Forcing_InternalUltrapowerCardinality

section Mod_Scotts_Forcing_InternalUltrapowerOperations
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Pointwise arithmetic on genuine internal sequences, and its compatibility
with agreement modulo the constructed internal ultrafilter. -/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.InternalUltrapowerOperations

open InternalFreeFilters InternalUltrapowerRelations ArithmeticOperations NaturalArithmeticUniqueness
variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

private theorem local_iSup {ι : Type*} (f : ι → β) {Γ : β} (hΓ : ⊥ < Γ)
    (h : Γ ≤ ⨆ i, f i) : ∃ i Δ, ⊥ < Δ ∧ Δ ≤ Γ ∧ Δ ≤ f i := by
  obtain ⟨i, hi⟩ := nonzero_inf_of_nonzero_le_supr hΓ h
  exact ⟨i, Γ ⊓ f i, hi, inf_le_left, inf_le_right⟩

theorem binary_total {op i j : bSet β} {Γ : β} (hop : Γ ≤ binaryValue omega op)
    (hi : Γ ≤ i ∈ᴮ omega) (hj : Γ ≤ j ∈ᴮ omega) :
    Γ ≤ ⨆ k : bSet β, (k ∈ᴮ omega) ⊓ (triple i j k ∈ᴮ op) := by
  have ht := hop.trans (inf_le_left.trans (iInf_le _ i))
  have ht' := (le_inf ht hi).trans bv_imp_elim
  have ht'' := (le_inf (ht'.trans (iInf_le _ j)) hj).trans bv_imp_elim
  apply ht''.trans
  apply iSup_le; intro k
  exact le_iSup_of_le k (le_inf inf_le_left (inf_le_right.trans inf_le_left))

noncomputable def pointValue (op f g n k : bSet β) : β :=
  (n ∈ᴮ omega) ⊓ ⨆ i : bSet β, (i ∈ᴮ omega) ⊓ ⨆ j : bSet β, (j ∈ᴮ omega) ⊓
    ((pair n i ∈ᴮ f) ⊓ ((pair n j ∈ᴮ g) ⊓ (triple i j k ∈ᴮ op)))

theorem pointValue_ext_left (op f g k : bSet β) : B_ext (fun n => pointValue op f g n k) := by
  unfold pointValue
  exact B_ext_inf B_ext_mem_left (B_ext_iSup (h := fun _ => B_ext_inf B_ext_const
    (B_ext_iSup (h := fun _ => B_ext_inf B_ext_const (B_ext_inf B_ext_pair_mem_left
      (B_ext_inf B_ext_pair_mem_left B_ext_const))))))

theorem pointValue_ext_right (op f g n : bSet β) : B_ext (pointValue op f g n) := by
  unfold pointValue triple
  exact B_ext_inf B_ext_const (B_ext_iSup (h := fun _ => B_ext_inf B_ext_const
    (B_ext_iSup (h := fun _ => B_ext_inf B_ext_const (B_ext_inf B_ext_const
      (B_ext_inf B_ext_const B_ext_pair_mem_right))))))

theorem pointValue_intro {op f g n i j k : bSet β} {Γ : β}
    (hn : Γ ≤ n ∈ᴮ omega) (hi : Γ ≤ i ∈ᴮ omega) (hj : Γ ≤ j ∈ᴮ omega)
    (hfi : Γ ≤ pair n i ∈ᴮ f) (hgj : Γ ≤ pair n j ∈ᴮ g)
    (hk : Γ ≤ triple i j k ∈ᴮ op) : Γ ≤ pointValue op f g n k :=
  le_inf hn (le_iSup_of_le i (le_inf hi (le_iSup_of_le j
    (le_inf hj (le_inf hfi (le_inf hgj hk))))))

theorem pointValue_elim {op f g n i j k : bSet β} {Γ : β}
    (hf : Γ ≤ is_function omega omega f) (hg : Γ ≤ is_function omega omega g)
    (hfi : Γ ≤ pair n i ∈ᴮ f) (hgj : Γ ≤ pair n j ∈ᴮ g)
    (hR : Γ ≤ pointValue op f g n k) : Γ ≤ triple i j k ∈ᴮ op := by
  apply FiniteCheck.le_of_locally_le; intro Δ hΔ hle
  obtain ⟨i', Θ, hΘ, hΘΔ, hi'⟩ := local_iSup _ hΔ (hle.trans (hR.trans inf_le_right))
  obtain ⟨j', Λ, hΛ, hΛΘ, hj'⟩ := local_iSup _ hΘ (hi'.trans inf_le_right)
  have heq_i := eq_of_is_function_of_eq (hΛΘ.trans (hΘΔ.trans (hle.trans hf))) bv_refl
    (hΛΘ.trans (hΘΔ.trans (hle.trans hfi))) (hj'.trans (inf_le_right.trans inf_le_left))
  have heq_j := eq_of_is_function_of_eq (hΛΘ.trans (hΘΔ.trans (hle.trans hg))) bv_refl
    (hΛΘ.trans (hΘΔ.trans (hle.trans hgj))) (hj'.trans (inf_le_right.trans (inf_le_right.trans inf_le_left)))
  exact ⟨Λ, hΛ, hΛΘ.trans hΘΔ, subst_congr_mem_left'
    (bv_symm (pair_congr (pair_congr heq_i heq_j) bv_refl))
    (hj'.trans (inf_le_right.trans (inf_le_right.trans inf_le_right)))⟩

/-- A genuine set graph for the pointwise output sequence. -/
noncomputable def pointwise (op f g : bSet β) : bSet β :=
  BooleanRelations.graph omega omega (pointValue op f g)

theorem pair_mem_pointwise (op f g n k : bSet β) :
    pair n k ∈ᴮ pointwise op f g = ((n ∈ᴮ omega) ⊓ (k ∈ᴮ omega)) ⊓ pointValue op f g n k :=
  BooleanRelations.pair_mem_graph _ _ _ (pointValue_ext_left op f g) (pointValue_ext_right op f g) n k

theorem pointwise_entry {op f g n i j k : bSet β} {Γ : β}
    (hn : Γ ≤ n ∈ᴮ omega) (hi : Γ ≤ i ∈ᴮ omega) (hj : Γ ≤ j ∈ᴮ omega) (hk : Γ ≤ k ∈ᴮ omega)
    (hfi : Γ ≤ pair n i ∈ᴮ f) (hgj : Γ ≤ pair n j ∈ᴮ g)
    (hop : Γ ≤ triple i j k ∈ᴮ op) : Γ ≤ pair n k ∈ᴮ pointwise op f g := by
  rw [pair_mem_pointwise]
  exact le_inf (le_inf hn hk) (pointValue_intro hn hi hj hfi hgj hop)

theorem pointwise_function {op f g : bSet β} {Γ : β} (hop : Γ ≤ binaryValue omega op)
    (hf : Γ ≤ is_function omega omega f) (hg : Γ ≤ is_function omega omega g) :
    Γ ≤ is_function omega omega (pointwise op f g) := by
  apply BooleanRelations.graph_is_function _ _ _ (pointValue_ext_left op f g) (pointValue_ext_right op f g)
  · intro n
    let Δ := Γ ⊓ (n ∈ᴮ omega)
    let i := function_eval (inf_le_left.trans hf) n (show Δ ≤ n ∈ᴮ omega from inf_le_right)
    let j := function_eval (inf_le_left.trans hg) n (show Δ ≤ n ∈ᴮ omega from inf_le_right)
    have hi : Δ ≤ i ∈ᴮ omega := function_eval_mem_codomain
    have hj : Δ ≤ j ∈ᴮ omega := function_eval_mem_codomain
    have hfi : Δ ≤ pair n i ∈ᴮ f := function_eval_pair_mem
    have hgj : Δ ≤ pair n j ∈ᴮ g := function_eval_pair_mem
    have ht := binary_total (inf_le_left.trans hop) hi hj
    apply (le_inf le_rfl ht).trans
    rw [inf_iSup_eq]; apply iSup_le; intro k
    exact le_iSup_of_le k (le_inf (inf_le_right.trans inf_le_left)
      (pointValue_intro (inf_le_left.trans inf_le_right) (inf_le_left.trans hi) (inf_le_left.trans hj)
        (inf_le_left.trans hfi) (inf_le_left.trans hgj) (inf_le_right.trans inf_le_right)))
  · intro n k l
    let Δ := Γ ⊓ (pointValue op f g n k ⊓ pointValue op f g n l)
    have hn : Δ ≤ n ∈ᴮ omega := inf_le_right.trans (inf_le_left.trans inf_le_left)
    let i := function_eval (inf_le_left.trans hf) n hn
    let j := function_eval (inf_le_left.trans hg) n hn
    have hi : Δ ≤ i ∈ᴮ omega := function_eval_mem_codomain
    have hj : Δ ≤ j ∈ᴮ omega := function_eval_mem_codomain
    have hfi : Δ ≤ pair n i ∈ᴮ f := function_eval_pair_mem
    have hgj : Δ ≤ pair n j ∈ᴮ g := function_eval_pair_mem
    exact binary_unique (inf_le_left.trans hop) hi hj
      (pointValue_elim (inf_le_left.trans hf) (inf_le_left.trans hg) hfi hgj (inf_le_right.trans inf_le_left))
      (pointValue_elim (inf_le_left.trans hf) (inf_le_left.trans hg) hfi hgj (inf_le_right.trans inf_le_right))

theorem pointwise_agreement {op f f' g g' : bSet β} {Γ : β} (hop : Γ ≤ binaryValue omega op) :
    Γ ≤ agreement f f' ∩ᴮ agreement g g' ⊆ᴮ agreement (pointwise op f g) (pointwise op f' g') := by
  rw [subset_unfold']; apply le_iInf; intro n; rw [← deduction]
  apply FiniteCheck.le_of_locally_le; intro Δ hΔ hle
  obtain ⟨hf, hg⟩ := mem_binary_inter_iff.mp (hle.trans inf_le_right)
  rw [mem_agreement] at hf hg
  obtain ⟨i, Θ, hΘ, hΘΔ, hi⟩ := local_iSup _ hΔ (hf.trans inf_le_right)
  obtain ⟨j, Λ, hΛ, hΛΘ, hj⟩ := local_iSup _ hΘ (hΘΔ.trans (hg.trans inf_le_right))
  have ht := binary_total (hΛΘ.trans (hΘΔ.trans (hle.trans (inf_le_left.trans hop))))
    (hΛΘ.trans (hi.trans inf_le_left)) (hj.trans inf_le_left)
  obtain ⟨k, Ξ, hΞ, hΞΛ, hk⟩ := local_iSup _ hΛ ht
  have hn := hΞΛ.trans (hΛΘ.trans (hΘΔ.trans (hf.trans inf_le_left)))
  have hio := hΞΛ.trans (hΛΘ.trans (hi.trans inf_le_left))
  have hjo := hΞΛ.trans (hj.trans inf_le_left)
  refine ⟨Ξ, hΞ, hΞΛ.trans (hΛΘ.trans hΘΔ), ?_⟩
  rw [mem_agreement]
  apply le_inf hn
  apply le_iSup_of_le k
  apply le_inf (hk.trans inf_le_left)
  exact le_inf
    (pointwise_entry hn hio hjo (hk.trans inf_le_left)
      (hΞΛ.trans (hΛΘ.trans (hi.trans (inf_le_right.trans inf_le_left))))
      (hΞΛ.trans (hj.trans (inf_le_right.trans inf_le_left))) (hk.trans inf_le_right))
    (pointwise_entry hn hio hjo (hk.trans inf_le_left)
      (hΞΛ.trans (hΛΘ.trans (hi.trans (inf_le_right.trans inf_le_right))))
      (hΞΛ.trans (hj.trans (inf_le_right.trans inf_le_right))) (hk.trans inf_le_right))

/-- Pointwise arithmetic respects equivalence modulo the actual internal
ultrafilter, so it can descend to the genuine quotient domain. -/
theorem pointwise_respects {U op f f' g g' : bSet β} {Γ : β}
    (hU : Γ ≤ InternalUltrafilter.value U) (hop : Γ ≤ binaryValue omega op)
    (hf : Γ ≤ related U f f') (hg : Γ ≤ related U g g') :
    Γ ≤ related U (pointwise op f g) (pointwise op f' g') :=
  upward_of_free (hU.trans inf_le_left) (intersection_of_free (hU.trans inf_le_left) hf hg)
    (le_top.trans (agreement_subset _ _)) (pointwise_agreement hop)

end Scotts.Forcing.InternalUltrapowerOperations
end Mod_Scotts_Forcing_InternalUltrapowerOperations

section Mod_Scotts_Forcing_ArithmeticTermSoundness
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Soundness of arbitrary actual Boolean arithmetic term certificates. -/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.ArithmeticTermSoundness

open ArithmeticCheckSets ArithmeticCertificateValues ArithmeticTermCertificates ArithmeticSatisfaction
open AssignmentLocalization SyntaxGrounding TupleAssignments FiniteCheck TreeCertificateTruth
open Scotts.Arithmetic.SyntaxTrees

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

theorem restricted_of_biimp {Γ a b : β} (h : Γ ≤ _root_.biimp a b) : Γ ⊓ a = Γ ⊓ b := by
  apply le_antisymm
  · exact le_inf inf_le_left ((le_inf (inf_le_left.trans (h.trans inf_le_left)) inf_le_right).trans bv_imp_elim)
  · exact le_inf inf_le_left ((le_inf (inf_le_left.trans (h.trans inf_le_right)) inf_le_right).trans bv_imp_elim)

theorem restricted_and {Γ a a' b b' : β} (ha : Γ ⊓ a = Γ ⊓ a') (hb : Γ ⊓ b = Γ ⊓ b') :
    Γ ⊓ (a ⊓ b) = Γ ⊓ (a' ⊓ b') := by
  apply le_antisymm
  · exact le_inf inf_le_left (le_inf
      (((le_inf inf_le_left (inf_le_right.trans inf_le_left)).trans_eq ha).trans inf_le_right)
      (((le_inf inf_le_left (inf_le_right.trans inf_le_right)).trans_eq hb).trans inf_le_right))
  · exact le_inf inf_le_left (le_inf
      (((le_inf inf_le_left (inf_le_right.trans inf_le_left)).trans_eq ha.symm).trans inf_le_right)
      (((le_inf inf_le_left (inf_le_right.trans inf_le_right)).trans_eq hb.symm).trans inf_le_right))

theorem bounded_exists_restricted (D : bSet β) (P Q : bSet β → β) {Γ : β}
    (h : ∀ x, (Γ ⊓ (x ∈ᴮ D)) ⊓ P x = (Γ ⊓ (x ∈ᴮ D)) ⊓ Q x) :
    Γ ⊓ (⨆ x, (x ∈ᴮ D) ⊓ P x) = Γ ⊓ (⨆ x, (x ∈ᴮ D) ⊓ Q x) := by
  simp only [inf_iSup_eq, ← inf_assoc]
  exact iSup_congr h

theorem clauses_of_recursion {D z₀ z₁ plus times T E N g z : bSet β} {Γ : β}
    (hr : Γ ≤ termRecursion D z₀ z₁ plus times T E)
    (hN : Γ ≤ N ∈ᴮ omega) (hg : Γ ≤ assignmentValue N D g) (hz : Γ ≤ z ∈ᴮ D) :
    Γ ≤ termClauses D z₀ z₁ plus times T E N g z := by
  have h₁ := (le_inf (hr.trans (inf_le_right.trans (iInf_le _ N))) hN).trans bv_imp_elim
  have h₂ := (le_inf (h₁.trans (iInf_le _ g)) hg).trans bv_imp_elim
  exact (le_inf (h₂.trans (iInf_le _ z)) hz).trans bv_imp_elim

theorem numeral_mem_domain (i n : ℕ) :
    ((check (PSet.ofNat i) : bSet β) ∈ᴮ check (domainP n)) = truth (i < n) := by
  have he₁ := extensional_top (B_ext_mem_left (y := check (domainP n))) (numeral_name (β := β) i)
  have he₂ := extensional_top (B_ext_mem_right (x := name (Scotts.SetTheory.SatisfactionCodes.natSet i)))
    (domain_name (β := β) n)
  exact (he₁.trans he₂).trans ((name_mem _ _).trans (truth_iff Scotts.SetTheory.AssignmentGraphs.natSet_mem_natSet))

theorem variable_clause {n : ℕ} (c : Scotts.Arithmetic.SetCodes.Code.{0})
    (v : Fin n → bSet β) (i : ℕ) (z : bSet β) :
    ((pair (check (PSet.ofNat i)) z ∈ᴮ tupleGraph v) ⊔
      (((check (PSet.ofNat i) : bSet β) ∈ᴮ check (domainP n))ᶜ ⊓ (z =ᴮ name c.zero))) =
      termValue c (.var i) v z := by
  classical
  rw [numeral_mem_domain]
  by_cases hi : i < n
  · rw [show pair (check (PSet.ofNat i)) z ∈ᴮ tupleGraph v = z =ᴮ v ⟨i, hi⟩ from
        tupleGraph_pair_value v ⟨i, hi⟩ z]
    simp [termValue, truth, hi]
  · rw [tupleGraph_pair_outside v (Nat.le_of_not_gt hi) z]
    simp [termValue, truth, hi]

/-- Any certificate satisfying the actual recursion clauses computes genuine term values.
The certificate and its term-domain names are arbitrary. -/
theorem recursion_termValue (c : Scotts.Arithmetic.SetCodes.Code.{0}) (t : TermTree) :
    ∀ {n : ℕ} (v : Fin n → bSet β) (T E : bSet β) (Γ : β),
      Γ ≤ termRecursion (name c.domain) (name c.zero) (name c.one) (name c.add) (name c.mul) T E →
      (∀ i, Γ ≤ v i ∈ᴮ name c.domain) → Γ ≤ termName t ∈ᴮ T →
      ∀ z, Γ ≤ z ∈ᴮ name c.domain →
        Γ ⊓ value E (termName t) (check (domainP n)) (tupleGraph v) z = Γ ⊓ termValue c t v z := by
  induction t with
  | var i =>
    intro n v T E Γ hr hv ht z hz
    have hc := clauses_of_recursion hr (le_top.trans (domainP_mem_omega n)) (tupleGraph_assignment _ v hv) hz
    have hi : Γ ≤ check (PSet.ofNat i) ∈ᴮ omega := le_top.trans (ArithmeticOperations.numeral_mem_omega i)
    have hvv := (le_inf (hc.trans (inf_le_left.trans (iInf_le _ (check (PSet.ofNat i))))) hi).trans bv_imp_elim
    exact (restricted_of_biimp ((le_inf hvv ht).trans bv_imp_elim)).trans
      (congrArg (fun b => Γ ⊓ b) (variable_clause c v i z))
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

end Scotts.Forcing.ArithmeticTermSoundness
end Mod_Scotts_Forcing_ArithmeticTermSoundness


