-- Prove2me | Definitions.hex_a4.hex_53.Def_definable_saturated_scotts_26
-- name    : definable_saturated_scotts_26
-- status  : Definition
-- author  : @kmehltretter82
-- created : 2026-11-30T04:05:30.403907+00:00
-- url     : https://prove2.me/theorems/a4533b59-d04a-554a-90ff-aff2a70bdec8
-- title:
--   Definable saturated arithmetic: forcing and category library (part 26)
-- statement:
--   Part 26 of the Collapse-Cohen forcing, internal saturated ultrapower, and hereditary category-obstruction development proving the relative consistency of CH with a definable saturated arithmetic isomorphism type having no ordinal-definable copy.
--
--   Includes topologically ordered modules: Scotts.Forcing.ArithmeticTermConstruction, Scotts.Forcing.GroundRelativeFormula, Scotts.Cohen.CosetTreeStep, Scotts.Cohen.AllGenericOpenReadingBelow, Scotts.Cohen.RelativeJointHom, Scotts.Cohen.RelativeGenericPlacement, Scotts.Cohen.RelativeGenericStep, Scotts.Cohen.CoordinateGenericCodes, ... (10 modules).
--
--   **Formalization Note.** Ported under Apache-2.0 from Elliot Glazer's `definable-saturated` (commit `e683bba9e758323b43dd1d6206ed2f6fc9510f06`), reusing `Def_definable_saturated_arithmetic` and `Def_CH_Cohen_Library10`.
-- source:
--   https://github.com/elliotglazer/definable-saturated/tree/e683bba9e758323b43dd1d6206ed2f6fc9510f06/Scotts

import Definitions.hex_5a.hex_8d.Def_definable_saturated_arithmetic
import Definitions.hex_da.hex_77.Def_definable_saturated_erdos501
import Definitions.hex_9d.hex_b1.Def_definable_saturated_scotts_25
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

section Mod_Scotts_Forcing_ArithmeticTermConstruction
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Construction of genuine Boolean term-recursion certificates over checked arithmetic codes. -/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.ArithmeticTermConstruction

open ArithmeticCheckSets ArithmeticCertificateValues ArithmeticTermCertificates ArithmeticTermSoundness
open ArithmeticSatisfaction AssignmentLocalization SyntaxGrounding TupleAssignments FiniteCheck
open TreeCertificateTruth Scotts.Arithmetic.SyntaxTrees

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

theorem value_restricted_congr (E : bSet β) {t t' N N' g g' z z' : bSet β} {Γ : β}
    (ht : Γ ≤ t =ᴮ t') (hN : Γ ≤ N =ᴮ N') (hg : Γ ≤ g =ᴮ g') (hz : Γ ≤ z =ᴮ z') :
    Γ ⊓ value E t N g z = Γ ⊓ value E t' N' g' z' :=
  restricted_extensional B_ext_mem_left (pair_congr ht (pair_congr hN (pair_congr hg hz)))

theorem eq_of_local {Γ a b : β}
    (h : ∀ Δ, ⊥ < Δ → Δ ≤ Γ → ∃ Θ, ⊥ < Θ ∧ Θ ≤ Δ ∧ Θ ⊓ a = Θ ⊓ b) :
    Γ ⊓ a = Γ ⊓ b := by
  apply le_antisymm
  · apply le_of_locally_le; intro Δ hΔ hle
    obtain ⟨Θ, hΘ, hΘΔ, he⟩ := h Δ hΔ (hle.trans inf_le_left)
    exact ⟨Θ, hΘ, hΘΔ, le_inf (hΘΔ.trans (hle.trans inf_le_left))
      (((le_inf le_rfl (hΘΔ.trans (hle.trans inf_le_right))).trans_eq he).trans inf_le_right)⟩
  · apply le_of_locally_le; intro Δ hΔ hle
    obtain ⟨Θ, hΘ, hΘΔ, he⟩ := h Δ hΔ (hle.trans inf_le_left)
    exact ⟨Θ, hΘ, hΘΔ, le_inf (hΘΔ.trans (hle.trans inf_le_left))
      (((le_inf le_rfl (hΘΔ.trans (hle.trans inf_le_right))).trans_eq he.symm).trans inf_le_right)⟩

/-- The checked ground evaluation set computes all locally normalized inputs and outputs. -/
theorem candidate_value (c : Scotts.Arithmetic.SetCodes.Code.{0}) (t : TermTree)
    {n : ℕ} (v : Fin n → bSet β) (z : bSet β) {Γ : β}
    (hv : ∀ i, Γ ≤ v i ∈ᴮ name c.domain) (hz : Γ ≤ z ∈ᴮ name c.domain) :
    Γ ⊓ value (name (Scotts.Arithmetic.TermEvaluation.evaluationSet c)) (termName t)
      (check (domainP n)) (tupleGraph v) z = Γ ⊓ termValue c t v z := by
  apply eq_of_local
  intro Δ hΔ hΔΓ
  obtain ⟨w, Θ₁, h₁, h₁Δ, hw⟩ := exists_local_tuple c.domain v hΔ (fun i => hΔΓ.trans (hv i))
  obtain ⟨a, Θ, hΘ, hΘ₁, ha⟩ := exists_local_name c.domain z h₁ (h₁Δ.trans (hΔΓ.trans hz))
  have hw' (i) := hΘ₁.trans (hw i)
  have hg := tupleGraph_congr hw'
  have he := value_restricted_congr (name (Scotts.Arithmetic.TermEvaluation.evaluationSet c))
    (t := termName t) (N := check (domainP n)) bv_refl bv_refl hg ha
  have he' := he.trans (congrArg (fun b => Θ ⊓ b) (evaluationSet_value c t w a))
  have ht := termValue_ground c t v w Θ hw' z
  have ht' := ht.trans (restricted_extensional B_ext_bv_eq_left ha)
  have hn : (name a.val : bSet β) =ᴮ name (t.eval c w).val = truth (a = t.eval c w) :=
    (name_eq _ _).trans (truth_iff Subtype.ext_iff.symm)
  exact ⟨Θ, hΘ, hΘ₁.trans h₁Δ, he'.trans ((ht'.trans (congrArg (fun b => Θ ⊓ b) hn)).symm)⟩

set_option maxHeartbeats 2000000 in
theorem clauses_ext_graph (D z₀ z₁ plus times T E N z : bSet β) :
    B_ext (fun g => termClauses D z₀ z₁ plus times T E N g z) := by
  simp only [termClauses, binaryClause, value, _root_.biimp]
  repeat' first
  | exact B_ext_const
  | exact B_ext_mem_left
  | exact B_ext_mem_right
  | exact B_ext_bv_eq_left
  | exact B_ext_bv_eq_right
  | apply B_ext_inf
  | apply B_ext_imp
  | apply B_ext_sup
  | apply B_ext_neg
  | apply B_ext_iInf
  | apply B_ext_iSup
  | apply B_ext_pair_left
  | apply B_ext_pair_right
  | intro i
  all_goals
    exact subst_congr_mem_left'
      (pair_congr bv_refl (pair_congr bv_refl (pair_congr inf_le_left bv_refl))) inf_le_right

set_option maxHeartbeats 2000000 in
theorem clauses_ext_length (D z₀ z₁ plus times T E g z : bSet β) :
    B_ext (fun N => termClauses D z₀ z₁ plus times T E N g z) := by
  simp only [termClauses, binaryClause, value, _root_.biimp]
  repeat' first
  | exact B_ext_const
  | exact B_ext_mem_left
  | exact B_ext_mem_right
  | exact B_ext_bv_eq_left
  | exact B_ext_bv_eq_right
  | apply B_ext_inf
  | apply B_ext_imp
  | apply B_ext_sup
  | apply B_ext_neg
  | apply B_ext_iInf
  | apply B_ext_iSup
  | apply B_ext_pair_left
  | apply B_ext_pair_right
  | intro i
  all_goals
    exact subst_congr_mem_left' (pair_congr bv_refl (pair_congr inf_le_left bv_refl)) inf_le_right

theorem binary_candidate (c : Scotts.Arithmetic.SetCodes.Code.{0}) (p q : TermTree)
    {n : ℕ} (v : Fin n → bSet β) (z f : bSet β) {Γ : β}
    (hv : ∀ i, Γ ≤ v i ∈ᴮ name c.domain) :
    Γ ⊓ binaryClause (name (Scotts.Arithmetic.TermEvaluation.evaluationSet c))
      (termName p) (termName q) (check (domainP n)) (tupleGraph v) f z (name c.domain) =
    Γ ⊓ (⨆ x : bSet β, (x ∈ᴮ name c.domain) ⊓ ⨆ y : bSet β, (y ∈ᴮ name c.domain) ⊓
      (termValue c p v x ⊓ (termValue c q v y ⊓ (pair (pair x y) z ∈ᴮ f)))) := by
  apply bounded_exists_restricted; intro x
  apply bounded_exists_restricted; intro y
  apply restricted_and
  · exact candidate_value c p v x (fun i => inf_le_left.trans (inf_le_left.trans (hv i)))
      (inf_le_left.trans inf_le_right)
  · apply restricted_and
    · exact candidate_value c q v y (fun i => inf_le_left.trans (inf_le_left.trans (hv i))) inf_le_right
    · rfl

theorem binaryClause_ext_left (E s N g f z D : bSet β) : B_ext (fun t => binaryClause E t s N g f z D) := by
  unfold binaryClause value
  exact B_ext_iSup (h := fun x => B_ext_inf B_ext_const (B_ext_iSup (h := fun y =>
    B_ext_inf B_ext_const (B_ext_inf B_ext_pair_mem_left B_ext_const))))

theorem binaryClause_ext_right (E t N g f z D : bSet β) : B_ext (fun s => binaryClause E t s N g f z D) := by
  unfold binaryClause value
  exact B_ext_iSup (h := fun x => B_ext_inf B_ext_const (B_ext_iSup (h := fun y =>
    B_ext_inf B_ext_const (B_ext_inf B_ext_const (B_ext_inf B_ext_pair_mem_left B_ext_const)))))

private theorem binary_clause (c : Scotts.Arithmetic.SetCodes.Code.{0})
    (k : ℕ) (constructor : TermTree → TermTree → TermTree) (f : bSet β)
    (hname : ∀ p q, (termName (constructor p q) : bSet β) = binaryB k (termName p) (termName q))
    (htruth : ∀ {n} (v : Fin n → bSet β) p q z,
      termValue c (constructor p q) v z =
        ⨆ x : bSet β, (x ∈ᴮ name c.domain) ⊓ ⨆ y : bSet β, (y ∈ᴮ name c.domain) ⊓
          (termValue c p v x ⊓ (termValue c q v y ⊓ (pair (pair x y) z ∈ᴮ f))))
    (hlocal : ∀ (t s : bSet β) {Δ : β}, ⊥ < Δ → Δ ≤ binaryB k t s ∈ᴮ name Scotts.Arithmetic.TermEvaluation.allTermCodes →
      ∃ (p q : TermTree) (Θ : β), ⊥ < Θ ∧ Θ ≤ Δ ∧ (Θ ≤ t =ᴮ termName p) ∧ (Θ ≤ s =ᴮ termName q))
    {n : ℕ} (v : Fin n → bSet β) (z : bSet β) {Γ : β}
    (hv : ∀ i, Γ ≤ v i ∈ᴮ name c.domain) (hz : Γ ≤ z ∈ᴮ name c.domain) :
    Γ ≤ ⨅ t : bSet β, ⨅ s : bSet β,
      imp (binaryB k t s ∈ᴮ name Scotts.Arithmetic.TermEvaluation.allTermCodes)
        (_root_.biimp (value (name (Scotts.Arithmetic.TermEvaluation.evaluationSet c))
          (binaryB k t s) (check (domainP n)) (tupleGraph v) z)
          (binaryClause (name (Scotts.Arithmetic.TermEvaluation.evaluationSet c)) t s
            (check (domainP n)) (tupleGraph v) f z (name c.domain))) := by
  apply le_iInf; intro t; apply le_iInf; intro s; rw [← deduction]
  apply le_of_locally_le; intro Δ hΔ hle
  obtain ⟨p, q, Θ, hΘ, hΘΔ, hp, hq⟩ := hlocal t s hΔ (hle.trans inf_le_right)
  have hvΘ (i) := hΘΔ.trans (hle.trans (inf_le_left.trans (hv i)))
  have hzΘ := hΘΔ.trans (hle.trans (inf_le_left.trans hz))
  have he := value_restricted_congr (name (Scotts.Arithmetic.TermEvaluation.evaluationSet c))
    (t := binaryB k t s) (t' := binaryB k (termName p) (termName q))
    (N := check (domainP n)) (g := tupleGraph v) (z := z)
    (pair_congr bv_refl (pair_congr hp hq)) bv_refl bv_refl bv_refl
  rw [← hname] at he
  have he' := he.trans (candidate_value c (constructor p q) v z hvΘ hzΘ)
  have hb := (restricted_extensional (binaryClause_ext_left (name (Scotts.Arithmetic.TermEvaluation.evaluationSet c)) s (check (domainP n)) (tupleGraph v) f z (name c.domain)) hp).trans
    (restricted_extensional (binaryClause_ext_right (name (Scotts.Arithmetic.TermEvaluation.evaluationSet c)) (termName p) (check (domainP n)) (tupleGraph v) f z (name c.domain)) hq)
  have hb' := hb.trans (binary_candidate c p q v z f hvΘ)
  exact ⟨Θ, hΘ, hΘΔ, biimp_of_restricted (he'.trans ((congrArg (fun b => Θ ⊓ b) (htruth v p q z)).trans hb'.symm))⟩

theorem canonical_clauses (c : Scotts.Arithmetic.SetCodes.Code.{0})
    {n : ℕ} (v : Fin n → bSet β) (z : bSet β) {Γ : β}
    (hv : ∀ i, Γ ≤ v i ∈ᴮ name c.domain) (hz : Γ ≤ z ∈ᴮ name c.domain) :
    Γ ≤ termClauses (name c.domain) (name c.zero) (name c.one) (name c.add) (name c.mul)
      (name Scotts.Arithmetic.TermEvaluation.allTermCodes)
      (name (Scotts.Arithmetic.TermEvaluation.evaluationSet c)) (check (domainP n)) (tupleGraph v) z := by
  apply le_inf
  · apply le_iInf; intro i; rw [← deduction, ← deduction]
    apply le_of_locally_le; intro Δ hΔ hle
    obtain ⟨k, Θ, hΘ, hΘΔ, hk⟩ := eq_check_of_mem_check hΔ (hle.trans (inf_le_left.trans inf_le_right))
    have hvΘ (j) := hΘΔ.trans (hle.trans (inf_le_left.trans (inf_le_left.trans (hv j))))
    have hzΘ := hΘΔ.trans (hle.trans (inf_le_left.trans (inf_le_left.trans hz)))
    have he := value_restricted_congr (name (Scotts.Arithmetic.TermEvaluation.evaluationSet c))
      (t := varCode i) (t' := termName (.var k.down))
      (N := check (domainP n)) (g := tupleGraph v) (z := z)
      (pair_congr bv_refl hk) bv_refl bv_refl bv_refl
    have he' := he.trans (candidate_value c (.var k.down) v z hvΘ hzΘ)
    have hright : B_ext (fun i : bSet β => (pair i z ∈ᴮ tupleGraph v) ⊔
        ((i ∈ᴮ check (domainP n))ᶜ ⊓ (z =ᴮ name c.zero))) :=
      B_ext_sup (h₁ := B_ext_pair_mem_left) (h₂ := B_ext_inf (B_ext_neg (h := B_ext_mem_left)) B_ext_const)
    have hb := (restricted_extensional hright hk).trans
      (congrArg (fun b => Θ ⊓ b) (variable_clause c v k.down z))
    exact ⟨Θ, hΘ, hΘΔ, biimp_of_restricted (he'.trans hb.symm)⟩
  · apply le_inf
    · rw [← deduction]
      exact inf_le_left.trans (biimp_of_restricted (candidate_value c .zero v z hv hz))
    · apply le_inf
      · rw [← deduction]
        exact inf_le_left.trans (biimp_of_restricted (candidate_value c .one v z hv hz))
      · apply le_inf
        · exact binary_clause c 3 TermTree.add (name c.add) (fun _ _ => rfl)
            (fun _ _ _ _ => rfl) (fun t s => exists_local_add t s) v z hv hz
        · exact binary_clause c 4 TermTree.mul (name c.mul) (fun _ _ => rfl)
            (fun _ _ _ _ => rfl) (fun t s => exists_local_mul t s) v z hv hz

/-- The actual existential term certificate is witnessed by the checked ground evaluation set.
Internally finite assignment graphs are normalized using the maximum principle. -/
theorem certificate_recursion (c : Scotts.Arithmetic.SetCodes.Code.{0}) :
    (⊤ : β) ≤ termRecursion (name c.domain) (name c.zero) (name c.one) (name c.add) (name c.mul)
      (name Scotts.Arithmetic.TermEvaluation.allTermCodes)
      (name (Scotts.Arithmetic.TermEvaluation.evaluationSet c)) := by
  apply le_inf catalogue_termClosed
  apply le_iInf; intro N; rw [← deduction]
  apply le_iInf; intro g; rw [← deduction]
  apply le_iInf; intro z; rw [← deduction]
  apply le_of_locally_le; intro Γ hΓ hle
  obtain ⟨k, Δ, hΔ, hΔΓ, hk⟩ := eq_check_of_mem_check hΓ
    (hle.trans (inf_le_left.trans (inf_le_left.trans inf_le_right)))
  let n : ℕ := k.down
  have hN : Δ ≤ N =ᴮ check (domainP n) := bv_trans hk (le_top.trans (bv_symm (domainP_check_ofNat n)))
  have hf : Δ ≤ is_function (check (domainP n)) (name c.domain) g :=
    (le_inf hN ((hΔΓ.trans (hle.trans (inf_le_left.trans inf_le_right))).trans
      (assignmentValue_le_is_function N (name c.domain) g))).trans (B_ext_is_function_left _ _)
  let v := tupleValues n (name c.domain) g hf
  have hg : Δ ≤ g =ᴮ tupleGraph v := tupleValues_graph n (name c.domain) g hf
  have hc := canonical_clauses c v z (tupleValues_mem n (name c.domain) g hf)
    (hΔΓ.trans (hle.trans inf_le_right))
  have hc' := bv_rw' hg (h_congr := clauses_ext_graph _ _ _ _ _ _ _ _ _) (H_new := hc)
  exact ⟨Δ, hΔ, hΔΓ, bv_rw' hN (h_congr := clauses_ext_length _ _ _ _ _ _ _ _ _) (H_new := hc')⟩

theorem evaluation_sound (c : Scotts.Arithmetic.SetCodes.Code.{0}) (t : TermTree)
    {n : ℕ} (v : Fin n → bSet β) (z : bSet β) {Γ : β}
    (hv : ∀ i, Γ ≤ v i ∈ᴮ name c.domain) (hz : Γ ≤ z ∈ᴮ name c.domain) :
    Γ ⊓ evaluation (name c.domain) (name c.zero) (name c.one) (name c.add) (name c.mul)
      (termName t) (check (domainP n)) (tupleGraph v) z ≤ termValue c t v z := by
  rw [evaluation, inf_iSup_eq]
  apply iSup_le; intro T
  rw [inf_iSup_eq]
  apply iSup_le; intro E
  have he := recursion_termValue c t v T E
    (Γ ⊓ (termRecursion (name c.domain) (name c.zero) (name c.one) (name c.add) (name c.mul) T E ⊓
      ((termName t ∈ᴮ T) ⊓ value E (termName t) (check (domainP n)) (tupleGraph v) z)))
    (inf_le_right.trans inf_le_left) (fun i => inf_le_left.trans (hv i))
    (inf_le_right.trans (inf_le_right.trans inf_le_left)) z (inf_le_left.trans hz)
  exact ((le_inf le_rfl (inf_le_right.trans (inf_le_right.trans inf_le_right))).trans_eq he).trans inf_le_right

theorem evaluation_complete (c : Scotts.Arithmetic.SetCodes.Code.{0}) (t : TermTree)
    {n : ℕ} (v : Fin n → bSet β) (z : bSet β) {Γ : β}
    (hv : ∀ i, Γ ≤ v i ∈ᴮ name c.domain) (hz : Γ ≤ z ∈ᴮ name c.domain) :
    Γ ⊓ termValue c t v z ≤ evaluation (name c.domain) (name c.zero) (name c.one)
      (name c.add) (name c.mul) (termName t) (check (domainP n)) (tupleGraph v) z := by
  apply le_iSup_of_le (name Scotts.Arithmetic.TermEvaluation.allTermCodes)
  apply le_iSup_of_le (name (Scotts.Arithmetic.TermEvaluation.evaluationSet c))
  apply le_inf (le_top.trans (certificate_recursion c))
  apply le_inf (le_top.trans (termName_mem_catalogue t))
  exact (candidate_value c t v z hv hz).ge.trans inf_le_right

/-- Exact correctness includes both soundness of every certificate and existence of a concrete one. -/
theorem evaluation_eq_termValue (c : Scotts.Arithmetic.SetCodes.Code.{0}) (t : TermTree)
    {n : ℕ} (v : Fin n → bSet β) (z : bSet β) {Γ : β}
    (hv : ∀ i, Γ ≤ v i ∈ᴮ name c.domain) (hz : Γ ≤ z ∈ᴮ name c.domain) :
    Γ ⊓ evaluation (name c.domain) (name c.zero) (name c.one) (name c.add) (name c.mul)
      (termName t) (check (domainP n)) (tupleGraph v) z = Γ ⊓ termValue c t v z :=
  le_antisymm (le_inf inf_le_left (evaluation_sound c t v z hv hz))
    (le_inf inf_le_left (evaluation_complete c t v z hv hz))

theorem evaluation_ext_code (D z₀ z₁ plus times N g z : bSet β) :
    B_ext (fun t => evaluation D z₀ z₁ plus times t N g z) := by
  unfold evaluation value
  exact B_ext_iSup (h := fun T => B_ext_iSup (h := fun E => B_ext_inf B_ext_const
    (B_ext_inf B_ext_mem_left B_ext_pair_mem_left)))

/-- The actual literal uniform first-order term-evaluation formula computes the recursive
Boolean term value, with the original genuine checked syntax code. -/
theorem evaluationFormula_eq_termValue (c : Scotts.Arithmetic.SetCodes.Code.{0}) (t : TermTree)
    {n : ℕ} (v : Fin n → bSet β) (z : bSet β) {Γ : β}
    (hv : ∀ i, Γ ≤ v i ∈ᴮ name c.domain) (hz : Γ ≤ z ∈ᴮ name c.domain) :
    Γ ⊓ Fol.boolean_realize_bounded_formula (S := V β)
      (.cons z (.cons (tupleGraph v) (.cons (check (domainP n)) (.cons (name t.code)
        (.cons (name c.mul) (.cons (name c.add) (.cons (name c.one) (.cons (name c.zero)
          (.cons (name c.domain) .nil)))))))))
      (Erdos501.FOL.tr Scotts.Arithmetic.TermEvaluation.evaluationFormula) .nil =
      Γ ⊓ termValue c t v z := by
  rw [evaluationFormula_realize]
  exact (restricted_extensional (evaluation_ext_code _ _ _ _ _ _ _ _)
    (le_top.trans (bv_symm (termName_code t)))).trans (evaluation_eq_termValue c t v z hv hz)

/-- On actual ground assignments the literal formula has exactly the classical arithmetic value. -/
theorem evaluationFormula_ground (c : Scotts.Arithmetic.SetCodes.Code.{0}) (t : TermTree)
    {n : ℕ} (v : Fin n → c.domain) (z : c.domain) :
    Fol.boolean_realize_bounded_formula (S := V β)
      (.cons (name z.val) (.cons (tupleGraph (fun i => name (v i).val))
        (.cons (check (domainP n)) (.cons (name t.code) (.cons (name c.mul)
          (.cons (name c.add) (.cons (name c.one) (.cons (name c.zero) (.cons (name c.domain) .nil)))))))))
      (Erdos501.FOL.tr Scotts.Arithmetic.TermEvaluation.evaluationFormula) .nil =
      truth (z = t.eval c v) := by
  have h₁ := evaluationFormula_eq_termValue (β := β) c t (fun i => name (v i).val) (name z.val)
    (Γ := ⊤) (fun i => name_mem_of_mem (v i).property) (name_mem_of_mem z.property)
  have h₂ := termValue_ground (β := β) c t (fun i => name (v i).val) v ⊤ (fun _ => bv_refl) (name z.val)
  have h₃ := (name_eq (β := β) z.val (t.eval c v).val).trans (truth_iff Subtype.ext_iff.symm)
  simpa only [top_inf_eq] using h₁.trans (h₂.trans (congrArg (fun b => (⊤ : β) ⊓ b) h₃))

end Scotts.Forcing.ArithmeticTermConstruction
end Mod_Scotts_Forcing_ArithmeticTermConstruction

section Mod_Scotts_Forcing_GroundRelativeFormula
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! A single genuine formula for definability from one name and finite ground
parameters.  The assignment graph itself is required to belong to the original
ground; finite simultaneous localization proves that this is exactly the earlier
external join. No arbitrary ground catalogue is assumed canonical. -/

open Fol bSet Lattice Erdos501.FOL
open scoped Flypitch

namespace Scotts.Forcing.GroundRelativeFormula

open RelativeDefinitionEquivalence RelativeDefinitionUniform RelativeDefinitionTruth
open AssignmentLocalization TupleAssignments SyntaxGrounding
open Scotts.SetTheory.FormulaTrees

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

noncomputable def bodyValue (θ r x : bSet β) : β :=
  ⨆ c, ⨆ N, ⨆ g, treeValue c ⊓ ((N ∈ᴮ omega) ⊓
    (GroundPredicate.value g ⊓ rankClauseValue θ c N g r x))

theorem rankClause_height_ext (c N g r x : bSet β) :
    B_ext (fun θ => rankClauseValue θ c N g r x) := by
  intro θ η
  change (θ =ᴮ η) ⊓ rankClauseValue θ c N g r x ≤ rankClauseValue η c N g r x
  rw [← rankClauseFormula_realize, ← rankClauseFormula_realize]
  apply le_trans (b := (⨅ i : Fin 6, (V β).eq
    ((DVec.cons x (.cons r (.cons g (.cons N (.cons c (.cons θ .nil)))))).nth i.val i.isLt)
    ((DVec.cons x (.cons r (.cons g (.cons N (.cons c (.cons η .nil)))))).nth i.val i.isLt)) ⊓
    boolean_realize_bounded_formula (S := V β)
      (.cons x (.cons r (.cons g (.cons N (.cons c (.cons θ .nil)))))) rankClauseFormula .nil)
  · apply inf_le_inf_right
    apply le_iInf
    intro i
    fin_cases i
    all_goals first | exact bv_refl | exact le_rfl
  · exact boolean_realize_bounded_formula_congr (inferInstance : Nonempty (V β)) _ _ _ .nil

theorem bodyValue_height_ext (r x : bSet β) : B_ext (fun θ => bodyValue θ r x) := by
  apply B_ext_iSup; intro c
  apply B_ext_iSup; intro N
  apply B_ext_iSup; intro g
  exact B_ext_inf B_ext_const (B_ext_inf B_ext_const
    (B_ext_inf B_ext_const (rankClause_height_ext c N g r x)))

theorem bodyValue_check_le_pure (θ : Ordinal) (r x : bSet β) :
    bodyValue (check θ.toPSet) r x ≤ GroundStructure.pureGroundRealValue r x := by
  apply iSup_le; intro c
  apply iSup_le; intro N
  apply iSup_le; intro g
  rw [rankClauseValue_check]
  apply FiniteCheck.le_of_locally_le
  intro Γ hΓ hle
  obtain ⟨p, Δ₁, h₁, h₁Γ, hc⟩ := exists_local_ground_tree c hΓ (hle.trans inf_le_left)
  obtain ⟨k, Δ₂, h₂, h₂₁, hN⟩ := eq_check_of_mem_check h₁
    (h₁Γ.trans (hle.trans (inf_le_right.trans inf_le_left)))
  let n := k.down
  have hN' : Δ₂ ≤ N =ᴮ check (domainP n) :=
    bv_trans hN (le_top.trans (bv_symm (domainP_check_ofNat n)))
  have hc' : Δ₂ ≤ c =ᴮ check p.code.out :=
    bv_trans (h₂₁.trans hc) (le_top.trans (check_codeP p))
  have h₂Γ : Δ₂ ≤ Γ := h₂₁.trans h₁Γ
  have hd : Δ₂ ≤ definitionClauseValue (RankHierarchy.stage θ) (check p.code.out)
      (check (domainP n)) g r x :=
    (le_inf le_rfl (h₂Γ.trans (hle.trans
      (inf_le_right.trans (inf_le_right.trans inf_le_right))))).trans
      (definitionClause_congr _ c _ N _ g g r x hc' hN' bv_refl)
  have hf : Δ₂ ≤ is_function (check (domainP n)) (RankHierarchy.stage θ) g :=
    (hd.trans inf_le_left).trans (assignmentValue_le_is_function _ _ _)
  obtain ⟨v, Δ, hΔ, hΔ₂, _, hg⟩ := GroundTupleLocalization.exists_local_ground_graph n
    (RankHierarchy.stage θ) g h₂ hf
    (h₂Γ.trans (hle.trans (inf_le_right.trans (inf_le_right.trans inf_le_left))))
  have hh : Δ ≤ definitionClauseValue (RankHierarchy.stage θ) (check p.code.out)
      (check (domainP n)) (tupleGraph (fun i => check (v i))) r x :=
    (le_inf le_rfl (hΔ₂.trans hd)).trans
      (definitionClause_congr _ _ _ _ _ g _ r x bv_refl bv_refl hg)
  rw [definitionClause_eq_treeDefinition] at hh
  exact ⟨Δ, hΔ, hΔ₂.trans h₂Γ, hh.trans (treeDefinition_le_pure θ p v r x)⟩

theorem treeDefinition_le_bodyValue (θ : Ordinal) (p : Tree) {n}
    (v : Fin n → PSet) (r x : bSet β) :
    treeDefinitionValue (RankHierarchy.stage θ) p (fun i => check (v i)) r x ≤
      bodyValue (check θ.toPSet) r x := by
  apply le_iSup_of_le (check p.code.out)
  apply le_iSup_of_le (check (domainP n))
  apply le_iSup_of_le (tupleGraph (fun i => check (v i)))
  refine le_inf (le_top.trans ?_) (le_inf
    (le_top.trans (TreeCertificateTruth.domainP_mem_omega n))
    (le_inf (le_top.trans (GroundTupleLocalization.tupleGraph_ground v)) ?_))
  · rw [treeValue_eq_iSup]
    exact le_iSup_of_le p (bv_symm (check_codeP p))
  · rw [rankClauseValue_check, definitionClause_eq_treeDefinition]

theorem ordinal_bodyValue_eq_pure (r x : bSet β) :
    (⨆ θ : bSet β, Ord θ ⊓ bodyValue θ r x) = GroundStructure.pureGroundRealValue r x := by
  rw [OrdinalLocalization.exists_ordinal_value _ (bodyValue_height_ext r x)]
  apply le_antisymm
  · exact iSup_le fun θ => bodyValue_check_le_pure θ r x
  · rw [pureGroundReal_eq_groundTruthJoin]
    apply iSup_le; intro B
    apply iSup_le; intro θ
    apply iSup_le; intro n
    apply iSup_le; intro v
    apply iSup_le; intro p
    apply le_iSup_of_le θ
    exact treeDefinition_le_bodyValue θ p (fun i => B.Func (v i)) r x

/-- Free context: candidate, distinguished name, ordinal height. -/
def bodyFormula : bounded_formula GroundStructure.language 3 :=
  bd_ex (bd_ex (bd_ex (bd_and
    (GroundStructure.embedPureFormula
      (NativeRenaming.formula (tr Scotts.FOL.Satisfaction.treeCodeFormula) ![2]))
    (bd_and
      (GroundStructure.embedPureFormula (mem' (bd_var 1) (.bd_func .ω)))
      (bd_and (.bd_apprel (.bd_rel .ground) (.bd_var 0))
        (GroundStructure.embedPureFormula
          (NativeRenaming.formula rankClauseFormula ![3, 4, 0, 1, 2, 5])))))))

theorem bodyFormula_realize (θ r x : bSet β) :
    GroundStructure.realize bodyFormula (.cons x (.cons r (.cons θ .nil))) = bodyValue θ r x := by
  unfold bodyFormula GroundStructure.realize
  erw [boolean_realize_bounded_formula_ex]
  unfold bodyValue
  apply iSup_congr; intro c
  erw [boolean_realize_bounded_formula_ex]
  apply iSup_congr; intro N
  erw [boolean_realize_bounded_formula_ex]
  apply iSup_congr; intro g
  erw [boolean_realize_bounded_formula_and, GroundStructure.embedPureFormula_realize]
  let v : DVec (bSet β) 6 := .cons g (.cons N (.cons c (.cons x (.cons r (.cons θ .nil)))))
  have ht := NativeRenaming.formula_realize (S := V β)
    (tr Scotts.FOL.Satisfaction.treeCodeFormula) ![2] v (.cons c .nil) .nil
    (fun i => by fin_cases i; rfl)
  erw [ht, treeCodeFormula_realize, boolean_realize_bounded_formula_and,
    GroundStructure.embedPureFormula_realize]
  change treeValue c ⊓ ((N ∈ᴮ omega) ⊓
    boolean_realize_bounded_formula (S := GroundStructure.model β) v
      (bd_and (.bd_apprel (.bd_rel .ground) (.bd_var 0))
        (GroundStructure.embedPureFormula
          (NativeRenaming.formula rankClauseFormula ![3, 4, 0, 1, 2, 5]))) .nil) = _
  erw [boolean_realize_bounded_formula_and, GroundStructure.embedPureFormula_realize]
  have hr := NativeRenaming.formula_realize (S := V β) rankClauseFormula ![3, 4, 0, 1, 2, 5]
    v (.cons x (.cons r (.cons g (.cons N (.cons c (.cons θ .nil)))))) .nil
    (fun i => by fin_cases i <;> rfl)
  erw [hr, rankClauseFormula_realize]
  rfl

/-- A single literal formula: all ranks, formula codes, lengths, finite ground
graphs and satisfaction certificates are quantified internally. -/
def formula : bounded_formula GroundStructure.language 2 :=
  bd_ex (bd_and (GroundStructure.embedPureFormula (Ord_f.cast (by omega)))
    (NativeRenaming.formula bodyFormula ![1, 2, 0]))

theorem formula_realize (r x : bSet β) :
    GroundStructure.realize formula (.cons x (.cons r .nil)) =
      GroundStructure.pureGroundRealValue r x := by
  unfold formula GroundStructure.realize
  erw [boolean_realize_bounded_formula_ex]
  have he : (⨆ θ : bSet β, boolean_realize_bounded_formula (S := GroundStructure.model β)
      (.cons θ (.cons x (.cons r .nil)))
      (bd_and (GroundStructure.embedPureFormula (Ord_f.cast (by omega)))
        (NativeRenaming.formula bodyFormula ![1, 2, 0])) .nil) =
      ⨆ θ : bSet β, Ord θ ⊓ bodyValue θ r x := by
    apply iSup_congr
    intro θ
    erw [boolean_realize_bounded_formula_and, GroundStructure.embedPureFormula_realize]
    have hr := NativeRenaming.formula_realize (S := GroundStructure.model β)
      bodyFormula ![1, 2, 0] (.cons θ (.cons x (.cons r .nil)))
      (.cons x (.cons r (.cons θ .nil))) .nil (fun i => by fin_cases i <;> rfl)
    erw [hr, ← GroundStructure.realize, bodyFormula_realize]
    congr 1
    erw [boolean_realize_cast_bounded_formula]
    exact Ord_f_is_Ord
  exact he.trans (ordinal_bodyValue_eq_pure r x)

end Scotts.Forcing.GroundRelativeFormula
end Mod_Scotts_Forcing_GroundRelativeFormula

section Mod_Scotts_Cohen_CosetTreeStep
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! A concrete splitting step for the small-index coset tree. -/

namespace Scotts.Cohen

universe u v
variable {I : Type u} {K : Type v}

namespace CoordinatePartialAuto

def Intertwines (p : CoordinatePartialAuto I) (g h : Algebra I ≃o Algebra I) : Prop :=
  g '' coordinateFactor p.coordinates = coordinateFactor p.coordinates ∧
    h '' coordinateFactor p.coordinates = coordinateFactor p.coordinates ∧
      ∀ (b : coordinateFactor p.coordinates) (hb : g b.val ∈ coordinateFactor p.coordinates),
        (p.iso ⟨g b.val, hb⟩).val = h (p.iso b).val

noncomputable def asIntertwiner (p : CoordinatePartialAuto I)
    (g h : K → Algebra I ≃o Algebra I) (hp : ∀ k, p.Intertwines (g k) (h k)) :
    CoordinateIntertwiner g h where
  toCoordinatePartialAuto := p
  g_invariant k := (hp k).1
  h_invariant k := (hp k).2.1
  intertwines k := (hp k).2.2

end CoordinatePartialAuto

structure CosetTreeNode (f : I → Algebra I ≃o Algebra I) (A : Set (Algebra I ≃o Algebra I)) where
  map : CoordinatePartialAuto I
  edge : Bool → I
  target : I
  left_mem : f (edge false) ∈ A
  right_not_mem : f (edge true) ∉ A
  intertwines : ∀ ε, map.Intertwines (f (edge ε)) (f target)

/-- Split a partial intertwiner using a generic family with sufficiently many inside
entries and outside extensions. The two children share the same new partial map and target
entry; their new source entries have opposite membership in `A`. -/
theorem exists_coset_tree_split [Uncountable I] [Countable K]
    (hI : Cardinal.mk I ≤ Cardinal.aleph 1)
    (f : I → Algebra I ≃o Algebra I) (hf : IsGenericFamily f)
    (A : Set (Algebra I ≃o Algebra I))
    (hinside : ∀ s : Set I, s.Countable → ∃ i, i ∉ s ∧ f i ∈ A)
    (houtside : ∀ C : PresentedFactor I, ∀ p : C.carrier ≃o C.carrier,
      ∀ s : Set I, s.Countable →
        ∃ i, i ∉ s ∧ f i ∉ A ∧ ∀ b : C.carrier, f i b.val = (p b).val)
    (src tgt : K → I) (hsrc : Function.Injective src) (htgt : Function.Injective tgt)
    (p : CoordinatePartialAuto I) (hp : ∀ k, p.Intertwines (f (src k)) (f (tgt k)))
    (x : I) :
    ∃ n : CosetTreeNode f A,
      n.map.Extends p ∧ x ∈ n.map.coordinates ∧
      (∀ k, n.map.Intertwines (f (src k)) (f (tgt k))) ∧
      (∀ ε, n.edge ε ∉ Set.range src) ∧ n.target ∉ Set.range tgt := by
  classical
  let p' := p.asIntertwiner (fun k => f (src k)) (fun k => f (tgt k)) hp
  obtain ⟨v, hv, hinter⟩ := exists_generic_conjugacy hI
    (hf.restrict src hsrc) (hf.restrict tgt htgt) p'.toFactor
  have hvp : ∀ b : coordinateFactor p.coordinates, v b.val = (p.iso b).val := by
    intro b
    have hb : b.val ∈ p'.toFactor.source.carrier := p'.toFactor_source.symm.le b.property
    exact (hv ⟨b.val, hb⟩).trans (p'.toFactor_iso_val ⟨b.val, hb⟩ b.property)
  have hfull : ∀ k b, v (f (src k) b) = f (tgt k) (v b) := by
    intro k b
    have h := congrArg (fun z : Algebra I ≃o Algebra I => z (v b)) (hinter k)
    change v (f (src k) (v.symm (v b))) = f (tgt k) (v b) at h
    rwa [OrderIso.symm_apply_apply] at h
  obtain ⟨i₀, hi₀fresh, hi₀A⟩ := hinside (Set.range src) (Set.countable_range src)
  let Γ := Set.range (fun k => f (src k)) ∪ Set.range (fun k => f (tgt k)) ∪ {v, f i₀}
  have hΓ : Γ.Countable := ((Set.countable_range _).union (Set.countable_range _)).union
    ((Set.countable_singleton _).insert _)
  obtain ⟨T, hT, hpTx, hinv⟩ := exists_countable_invariant_coordinateFactor
    Γ hΓ (p.coordinates ∪ {x}) (p.countable_coordinates.union (Set.countable_singleton x))
  have hpT : p.coordinates ⊆ T := Set.subset_union_left.trans hpTx
  have hxT : x ∈ T := hpTx (Or.inr (Set.mem_singleton x))
  have hvT : v '' coordinateFactor T = coordinateFactor T := hinv v (by simp [Γ])
  have hi₀T : f i₀ '' coordinateFactor T = coordinateFactor T := hinv (f i₀) (by simp [Γ])
  have hsrcT : ∀ k, f (src k) '' coordinateFactor T = coordinateFactor T :=
    fun k => hinv (f (src k)) (Or.inl (Or.inl ⟨k, rfl⟩))
  have htgtT : ∀ k, f (tgt k) '' coordinateFactor T = coordinateFactor T :=
    fun k => hinv (f (tgt k)) (Or.inl (Or.inr ⟨k, rfl⟩))
  let C : PresentedFactor I := ⟨T, hT, OrderIso.refl _⟩
  have hC : C.carrier = coordinateFactor T := by
    ext b
    simp [PresentedFactor.carrier, C]
  have hi₀C : f i₀ '' C.carrier = C.carrier := by rw [hC]; exact hi₀T
  let σ := imageOntoOrderIso (f i₀) C.carrier C.carrier hi₀C
  obtain ⟨i₁, hi₁fresh, hi₁A, hi₁map⟩ := houtside C σ (Set.range src) (Set.countable_range src)
  have hi₁eq : ∀ b : coordinateFactor T, f i₁ b.val = f i₀ b.val := by
    intro b
    exact hi₁map ⟨b.val, hC.symm.le b.property⟩
  have hi₁T : f i₁ '' coordinateFactor T = coordinateFactor T := by
    have hi₁C := extension_image σ (f i₁) hi₁map
    rwa [hC] at hi₁C
  let z := transportAuto v (f i₀)
  have hzT : z '' coordinateFactor T = coordinateFactor T := by
    have h := transportAuto_image v (f i₀) (coordinateFactor T)
    rw [hvT, hi₀T, hvT] at h
    exact h
  have hzC : z '' C.carrier = C.carrier := by rw [hC]; exact hzT
  let τ := imageOntoOrderIso z C.carrier C.carrier hzC
  obtain ⟨k, hkfresh, _hkA, hkmap⟩ := houtside C τ (Set.range tgt) (Set.countable_range tgt)
  have hkT : f k '' coordinateFactor T = coordinateFactor T := by
    have hkC := extension_image τ (f k) hkmap
    rwa [hC] at hkC
  have hkeq : ∀ b : coordinateFactor T, f k b.val = z b.val := by
    intro b
    exact hkmap ⟨b.val, hC.symm.le b.property⟩
  let r : CoordinatePartialAuto I := ⟨T, hT, imageOntoOrderIso v _ _ hvT⟩
  have hleft : r.Intertwines (f i₀) (f k) := by
    refine ⟨hi₀T, hkT, ?_⟩
    intro b hb
    change v (f i₀ b.val) = f k (v b.val)
    have hvb : v b.val ∈ coordinateFactor T :=
      ((image_eq_self_iff_mem _ _).mp hvT b.val).mpr b.property
    rw [hkeq ⟨v b.val, hvb⟩]
    change v (f i₀ b.val) = v (f i₀ (v.symm (v b.val)))
    rw [OrderIso.symm_apply_apply]
  have hright : r.Intertwines (f i₁) (f k) := by
    refine ⟨hi₁T, hkT, ?_⟩
    intro b hb
    change v (f i₁ b.val) = f k (v b.val)
    rw [hi₁eq b]
    exact hleft.2.2 b (((image_eq_self_iff_mem _ _).mp hi₀T b.val).mpr b.property)
  let n : CosetTreeNode f A := {
    map := r
    edge := fun ε => if ε then i₁ else i₀
    target := k
    left_mem := hi₀A
    right_not_mem := hi₁A
    intertwines := by intro ε; cases ε <;> assumption }
  refine ⟨n, ⟨hpT, ?_⟩, hxT, ?_, ?_, hkfresh⟩
  · intro b
    exact hvp b
  · intro j
    exact ⟨hsrcT j, htgtT j, fun b _ => hfull j b.val⟩
  · intro ε
    cases ε
    · exact hi₀fresh
    · exact hi₁fresh

end Scotts.Cohen
end Mod_Scotts_Cohen_CosetTreeStep

section Mod_Scotts_Cohen_AllGenericOpenReadingBelow
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! Conditional, internally meaningful all-generic reading. Mixing the input
with a canonical generic real upgrades genericity below an arbitrary Boolean
condition to genericity at top. Extensionality then returns the same open
reading below the original condition. -/

namespace Scotts.Cohen

open Set bSet Fol Lattice Scotts.Forcing Scotts.Forcing.GroundStructure OpenReading
open scoped Flypitch

namespace OpenReading

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

theorem patternValue_ext_real (A B : bSet β) : B_ext (patternValue A B) :=
  B_ext_inf B_ext_subset_right (B_ext_iInf (h := fun _ =>
    B_ext_imp (h₁ := B_ext_const) (h₂ := B_ext_neg (h := B_ext_mem_right))))

theorem openValue_ext_real (O : bSet β) : B_ext (openValue O) :=
  B_ext_iSup (h := fun A => B_ext_iSup (h := fun B =>
    B_ext_inf B_ext_const (patternValue_ext_real A B)))

theorem coverValue_ext_real (C : bSet β) : B_ext (coverValue C) :=
  B_ext_iInf (h := fun _ => B_ext_imp (h₁ := B_ext_const)
    (h₂ := B_ext_iSup (h := fun O => B_ext_inf B_ext_const (openValue_ext_real O))))

theorem ext_inf_eq_of_eq {F : bSet β → β} (hF : B_ext F)
    (x y : bSet β) (p : β) (hxy : p ≤ x =ᴮ y) : p ⊓ F x = p ⊓ F y := by
  apply le_antisymm
  · exact le_inf inf_le_left ((inf_le_inf_right _ hxy).trans (hF x y))
  · exact le_inf inf_le_left ((inf_le_inf_right _ (bv_symm hxy)).trans (hF y x))

end OpenReading

variable {I : Type} [Uncountable I]

/-- The same code works below arbitrary conditions, with genericity given
by the actual first-order cover formula and realhood asserted separately. -/
theorem exists_all_generic_open_reading_below {n : ℕ}
    (φ : bounded_formula language (n + 1)) (w : DVec PSet n) :
    ∃ O : PSet, ∀ (r : bSet (Algebra I)) (Γ : Algebra I),
      Γ ≤ r ⊆ᴮ omega →
      Γ ≤ boolean_realize_bounded_formula (S := V (Algebra I))
        (.cons r (.cons (check cohenCoverTable) .nil)) (Erdos501.FOL.tr coverFormula) .nil →
      Γ ⊓ realize φ (.cons r (DVec.map check w)) = Γ ⊓ openValue (check O) r := by
  obtain ⟨O, hO⟩ := exists_all_generic_open_reading (I := I) φ w
  obtain ⟨e, _, _, _⟩ := exists_fresh_coordinateReal (∅ : Set I) Set.countable_empty
  let c := coordinateReal e
  have hcr : (⊤ : Algebra I) ≤ c ⊆ᴮ omega := coordinateReal_subset_omega e
  have hcg : (⊤ : Algebra I) ≤ coverValue (check cohenCoverTable) c := by
    rw [← coverFormula_realize]
    exact coordinateReal_coverFormula e
  refine ⟨O, fun r Γ hr hg => ?_⟩
  rw [coverFormula_realize] at hg
  let r' := two_term_mixture Γ Γᶜ inf_compl_eq_bot r c
  have hmix := mixing_lemma_two_term Γ Γᶜ inf_compl_eq_bot r c
  have hr' : (⊤ : Algebra I) ≤ r' ⊆ᴮ omega := by
    rw [← sup_compl_eq_top (x := Γ)]
    apply sup_le
    · exact (le_inf (bv_symm hmix.1) hr).trans (B_ext_subset_left r r')
    · exact (le_inf (bv_symm hmix.2) (le_top.trans hcr)).trans (B_ext_subset_left c r')
  have hg' : MeetsGroundCohenCovers r' := by
    apply (coverValue_top_iff r').mp
    rw [← sup_compl_eq_top (x := Γ)]
    apply sup_le
    · exact (le_inf (bv_symm hmix.1) hg).trans (coverValue_ext_real _ r r')
    · exact (le_inf (bv_symm hmix.2) (le_top.trans hcg)).trans (coverValue_ext_real _ c r')
  have hreading := hO r' hr' hg'
  have htruth := ext_inf_eq_of_eq (realize_first_ext φ (DVec.map check w)) r' r Γ hmix.1
  have hopen := ext_inf_eq_of_eq (openValue_ext_real (check O)) r' r Γ hmix.1
  exact htruth.symm.trans ((congrArg (fun b => Γ ⊓ b) hreading).trans hopen)

end Scotts.Cohen
end Mod_Scotts_Cohen_AllGenericOpenReadingBelow

section Mod_Scotts_Cohen_RelativeJointHom
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! A real generic over an actual base Boolean universe yields the joint
complete homomorphism of that base and the real. All rectangle, finite-pattern,
and cover hypotheses have been discharged. The input genericity condition
quantifies over actual dense-family names in the base, with verified literal
first-order interpretations of both density and meeting. -/

namespace Scotts.Cohen

open Set bSet Fol Scotts.Forcing OpenReading
open scoped Flypitch

variable {β γ : Type} [NontrivialCompleteBooleanAlgebra β]
  [NontrivialCompleteBooleanAlgebra γ]

def MeetsBaseDenseNames (j : CompleteLatticeHom β γ) (r : bSet γ) : Prop :=
  ∀ D : bSet β, j (densityValue (check refinementTable) D) ≤ openValue (homName j D) r

theorem MeetsBaseDenseNames.meets_coefficients (j : CompleteLatticeHom β γ) (r : bSet γ)
    (hr : MeetsBaseDenseNames j r) (d : Condition ℕ → β)
    (hd : ∀ p : Condition ℕ, (⨆ q : {q : Condition ℕ // q.value ≤ p.value}, d q.val) = ⊤) :
    (⨆ q : Condition ℕ, j (d q) ⊓ bitPattern (nameBits r) q) = ⊤ := by
  apply top_unique
  have hden := OrderHomClass.monotone j (conditionFamilyName_density d hd)
  rw [map_top] at hden
  have h := hden.trans (hr (conditionFamilyName d))
  simpa only [homName_conditionFamilyName, openValue_conditionFamilyName,
    patternValue_eq_bitPattern] using h

variable {J : Type}

noncomputable def relativeJointHom (s : Set J) (ρ : Algebra ℕ ≃o Algebra {i : J // i ∉ s})
    (j : CompleteLatticeHom (Algebra s) γ) (r : bSet γ) (hr : MeetsBaseDenseNames j r) :
    CompleteLatticeHom (Algebra J) γ :=
  productReadingHom (coordinateHom s) (complementCohenHom s ρ)
    (cohenRectanglePresentation s ρ) j (nameBits r)
    (MeetsBaseDenseNames.meets_coefficients j r hr)

theorem relativeJointHom_base (s : Set J) (ρ : Algebra ℕ ≃o Algebra {i : J // i ∉ s})
    (j : CompleteLatticeHom (Algebra s) γ) (r : bSet γ) (hr : MeetsBaseDenseNames j r)
    (a : Algebra s) : relativeJointHom s ρ j r hr (coordinateHom s a) = j a :=
  productReading_base (coordinateHom s) (complementCohenHom s ρ)
    (cohenRectanglePresentation s ρ) j (nameBits r) a

theorem relativeJointHom_real_bit (s : Set J) (ρ : Algebra ℕ ≃o Algebra {i : J // i ∉ s})
    (j : CompleteLatticeHom (Algebra s) γ) (r : bSet γ) (hr : MeetsBaseDenseNames j r)
    (n : ℕ) : relativeJointHom s ρ j r hr (complementCohenHom s ρ (coordinateBit n)) =
      nameBits r n :=
  productReading_real_bit (coordinateHom s) (complementCohenHom s ρ)
    (cohenRectanglePresentation s ρ) j (nameBits r) n

/-- The joint map reconstructs the actual varying real, rather than merely
its abstract algebraic coordinate sequence. -/
theorem relativeJointHom_real_name (s : Set J) (ρ : Algebra ℕ ≃o Algebra {i : J // i ∉ s})
    (j : CompleteLatticeHom (Algebra s) γ) (r : bSet γ) (hr : MeetsBaseDenseNames j r)
    (hreal : (⊤ : γ) ≤ r ⊆ᴮ omega) :
    (⊤ : γ) ≤ homName (relativeJointHom s ρ j r hr)
      (realName (fun n => complementCohenHom s ρ (coordinateBit n))) =ᴮ r := by
  rw [homName_realName]
  simp only [relativeJointHom_real_bit]
  exact bv_symm (eq_realName_of_subset_omega hreal)

/-- Every actual base name is lifted by the specified base embedding. -/
theorem relativeJointHom_base_name (s : Set J) (ρ : Algebra ℕ ≃o Algebra {i : J // i ∉ s})
    (j : CompleteLatticeHom (Algebra s) γ) (r : bSet γ) (hr : MeetsBaseDenseNames j r)
    (x : bSet (Algebra s)) :
    homName (relativeJointHom s ρ j r hr) (homName (coordinateHom s) x) = homName j x := by
  rw [homName_comp]
  have hcomp : (relativeJointHom s ρ j r hr).comp (coordinateHom s) = j := by
    ext a
    exact relativeJointHom_base s ρ j r hr a
  rw [hcomp]

end Scotts.Cohen
end Mod_Scotts_Cohen_RelativeJointHom

section Mod_Scotts_Cohen_RelativeGenericPlacement
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Local placement and a forth step for actual relative tuples. Only the
ground factors used by the construction are read on positive left cuts. -/

namespace Scotts.Cohen

open Set Flypitch Flypitch.RegularOpens Scotts.Forcing
open ProductRelativeAutomorphisms

variable {I X : Type} {J : Type*} [TopologicalSpace X] [Nonempty X]

/-- Local genericity places a strong ground template with specified native
base action on a positive refinement. -/
theorem IsLocallyGenericFamily.place [Countable J]
    {g : J → leftFixer X (Set I)} (hg : IsLocallyGenericFamily g)
    (C B : Set (Algebra I))
    (hstrong : ∃ s t : Set I, t.Countable ∧ s ⊆ t ∧ ∃ w : Algebra I ≃o Algebra I,
      w '' coordinateFactor s = C ∧ w '' coordinateFactor t = B)
    (ρ : J → C ≃o C) (τ : J → B ≃o B)
    (hτ : ∀ j (b : C) (hb : b.val ∈ B), (τ j ⟨b.val, hb⟩).val = (ρ j b).val)
    (a : RegularOpens X) (ha : ⊥ < a)
    (hread : ∀ j (b : C),
      ProductAlgebra.leftHom a ⊓ (g j).val (ProductAlgebra.rightHom b.val) =
        ProductAlgebra.leftHom a ⊓ ProductAlgebra.rightHom (ρ j b).val) :
    ∃ δ : RegularOpens X, ⊥ < δ ∧ δ ≤ a ∧ ∃ z : Algebra I ≃o Algebra I,
      (∀ b : C, z b.val = b.val) ∧ ∀ j (b : B),
        ProductAlgebra.leftHom δ ⊓ (g j).val (ProductAlgebra.rightHom (z b.val)) =
          ProductAlgebra.leftHom δ ⊓ ProductAlgebra.rightHom (z (τ j b).val) := by
  let d : GenericRequirement I J Unit := {
    rows := Set.univ
    countable_rows := Set.to_countable _
    selection := fun _ => ()
    base := C
    target := B
    strong := hstrong
    baseAction := fun j => ρ j.val
    targetAction := fun j => τ j.val
    agrees := fun j b hb => hτ j.val b hb }
  have hbase : d.RelativeBaseCompatible (fun _ _ => 1) a g := fun j b => hread j.val b
  obtain ⟨δ, hδ, hδa, z, hzfix, hz⟩ := hg d a ha hbase
  exact ⟨δ, hδ, hδa, z, hzfix, fun j b => hz ⟨j, Set.mem_univ j⟩ b⟩

/-- A local forth step enlarges the source to a ground coordinate factor.
The new ambient ground map extends the old intertwiner and transports the
actual relative actions on the retained positive condition. -/
theorem exists_relative_generic_forth [Uncountable I] [Countable J]
    {D : Set (RegularOpens X)} (hD : DenseOmegaClosed D)
    (g h : J → leftFixer X (Set I)) (hh : IsLocallyGenericFamily h)
    (C B : PresentedFactor I) (p : C.carrier ≃o B.carrier)
    (ρ : J → C.carrier ≃o C.carrier) (τ : J → B.carrier ≃o B.carrier)
    (a : RegularOpens X) (ha : ⊥ < a)
    (hgC : ∀ j (b : C.carrier),
      ProductAlgebra.leftHom a ⊓ (g j).val (ProductAlgebra.rightHom b.val) =
        ProductAlgebra.leftHom a ⊓ ProductAlgebra.rightHom (ρ j b).val)
    (hhB : ∀ j (b : B.carrier),
      ProductAlgebra.leftHom a ⊓ (h j).val (ProductAlgebra.rightHom b.val) =
        ProductAlgebra.leftHom a ⊓ ProductAlgebra.rightHom (τ j b).val)
    (hp : ∀ j b, p (ρ j b) = τ j (p b))
    (s : Set I) (hs : s.Countable) :
    ∃ δ : RegularOpens X, δ ∈ D ∧ ⊥ < δ ∧ δ ≤ a ∧
      ∃ A : Set I, ∃ _ : A.Countable,
        s ⊆ A ∧ C.coordinates ⊆ A ∧
        C.presentation '' coordinateFactor A = coordinateFactor A ∧
        ∃ (u : J → coordinateFactor A ≃o coordinateFactor A) (w : Algebra I ≃o Algebra I),
          (∀ j (b : coordinateFactor A),
            ProductAlgebra.leftHom δ ⊓ (g j).val (ProductAlgebra.rightHom b.val) =
              ProductAlgebra.leftHom δ ⊓ ProductAlgebra.rightHom (u j b).val) ∧
          (∀ b : C.carrier, w b.val = (p b).val) ∧
          ∀ j (b : coordinateFactor A),
            ProductAlgebra.leftHom δ ⊓ (h j).val (ProductAlgebra.rightHom (w b.val)) =
              ProductAlgebra.leftHom δ ⊓ ProductAlgebra.rightHom (w (u j b).val) := by
  classical
  obtain ⟨v, hv⟩ := PresentedFactor.exists_extension C B p
  have hvC : v '' C.carrier = B.carrier := extension_image p v hv
  let Q : J ⊕ Unit → leftFixer X (Set I) :=
    Sum.elim g (fun _ => groundLift C.presentation)
  obtain ⟨d, _, hd, hda, A, hA, hseed, u, hread⟩ :=
    ProductRelativeInvariantReadings.exists_local_invariant_factor hD Q
      (s ∪ C.coordinates) (hs.union C.countable_coordinates) a ha
  have hsA : s ⊆ A := Set.subset_union_left.trans hseed
  have hCA : C.coordinates ⊆ A := Set.subset_union_right.trans hseed
  have hpres (b : coordinateFactor A) : C.presentation b.val = (u (Sum.inr ()) b).val := by
    have he := hread (Sum.inr ()) b
    change ProductAlgebra.leftHom d ⊓ ProductAlgebra.rightAuto C.presentation
        (ProductAlgebra.rightHom b.val) =
      ProductAlgebra.leftHom d ⊓ ProductAlgebra.rightHom (u (Sum.inr ()) b).val at he
    rw [ProductAlgebra.rightAuto_rightHom] at he
    exact ProductAlgebra.cut_right_injective d hd he
  have huA : C.presentation '' coordinateFactor A = coordinateFactor A :=
    extension_image (u (Sum.inr ())) C.presentation hpres
  have hCsub : C.carrier ⊆ coordinateFactor A := by
    change C.presentation '' coordinateFactor C.coordinates ⊆ _
    calc
      _ ⊆ C.presentation '' coordinateFactor A := Set.image_mono (fun _ hb => hb.mono hCA)
      _ = _ := huA
  let G : J → Algebra I ≃o Algebra I := fun j => factorAutoExtension A (u (Sum.inl j))
  have hGval (j : J) (b : coordinateFactor A) : G j b.val = (u (Sum.inl j) b).val :=
    factorAutoExtension_apply A (u (Sum.inl j)) b
  have hGA (j : J) : G j '' coordinateFactor A = coordinateFactor A :=
    extension_image (u (Sum.inl j)) (G j) (hGval j)
  have hGC (j : J) (b : C.carrier) : G j b.val = (ρ j b).val := by
    apply ProductAlgebra.cut_right_injective d hd
    rw [hGval j ⟨b.val, hCsub b.property⟩]
    exact (hread (Sum.inl j) ⟨b.val, hCsub b.property⟩).symm.trans
      (GenericRequirement.restrict_relative_cut hda (hgC j b))
  let E := v '' coordinateFactor A
  let τ' (j : J) : E ≃o E := imageOntoOrderIso (transportAuto v (G j)) E E (by
    rw [transportAuto_image, hGA j])
  have hstrong : ∃ c e : Set I, e.Countable ∧ c ⊆ e ∧ ∃ w : Algebra I ≃o Algebra I,
      w '' coordinateFactor c = B.carrier ∧ w '' coordinateFactor e = E := by
    refine ⟨C.coordinates, A, hA, hCA, C.presentation.trans v, ?_, ?_⟩
    · rw [trans_image]
      exact hvC
    · rw [trans_image, huA]
  have hτ' (j : J) (b : B.carrier) (hb : b.val ∈ E) :
      (τ' j ⟨b.val, hb⟩).val = (τ j b).val := by
    let c := p.symm b
    have hc : v c.val = b.val := (hv c).trans (congrArg Subtype.val (p.apply_symm_apply b))
    change v (G j (v.symm b.val)) = (τ j b).val
    rw [← hc, OrderIso.symm_apply_apply, hGC j c, hv (ρ j c)]
    have he := congrArg Subtype.val (hp j c)
    exact he.trans (congrArg (fun z : B.carrier => (τ j z).val) (p.apply_symm_apply b))
  obtain ⟨e, he, hed, z, hzfix, hz⟩ := hh.place B.carrier E hstrong τ τ' hτ' d hd
    (fun j b => GenericRequirement.restrict_relative_cut hda (hhB j b))
  obtain ⟨δ, hδD, hδe⟩ := hD.1.2 e he
  have hδ := nonzero_of_mem_DenseOmegaClosed hD hδD
  let w := v.trans z
  refine ⟨δ, hδD, hδ, hδe.trans (hed.trans hda), A, hA, hsA, hCA, huA,
    (fun j => u (Sum.inl j)), w, ?_, ?_, ?_⟩
  · intro j b
    exact GenericRequirement.restrict_relative_cut (hδe.trans hed) (hread (Sum.inl j) b)
  · intro b
    change z (v b.val) = (p b).val
    rw [hv b]
    exact hzfix (p b)
  · intro j b
    have hbE : v b.val ∈ E := Set.mem_image_of_mem v b.property
    have heq := GenericRequirement.restrict_relative_cut hδe (hz j ⟨v b.val, hbE⟩)
    change ProductAlgebra.leftHom δ ⊓ (h j).val (ProductAlgebra.rightHom (z (v b.val))) =
      ProductAlgebra.leftHom δ ⊓ ProductAlgebra.rightHom
        (z (v (G j (v.symm (v b.val))))) at heq
    rw [OrderIso.symm_apply_apply, hGval j b] at heq
    exact heq

end Scotts.Cohen
end Mod_Scotts_Cohen_RelativeGenericPlacement

section Mod_Scotts_Cohen_RelativeGenericStep
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# A permanent local requirement step for full relative automorphisms

The first invariant reading supplies the input to ground amalgamation. Its
placement is then fixed. A second invariant reading of the actual relative
quotient maps supplies the final partial automorphisms and records all witness
arguments. No global ground surrogate for a relative matrix is assumed.
-/

namespace Scotts.Cohen.RelativeGenericStep

open Set bSet Flypitch Flypitch.RegularOpens Scotts.Forcing
open ProductRelativeAutomorphisms ProductRelativeInvariantReadings
open scoped Flypitch

variable {I X : Type} [TopologicalSpace X] [Nonempty X]

private theorem ground_reading_eq
    (g : Algebra I ≃o Algebra I) (E : Set I) (v : coordinateFactor E ≃o coordinateFactor E)
    (d : RegularOpens X) (hd : ⊥ < d)
    (h : ∀ b : coordinateFactor E,
      ProductAlgebra.leftHom d ⊓ (groundLift (X := X) g).val (ProductAlgebra.rightHom b.val) =
        ProductAlgebra.leftHom d ⊓ ProductAlgebra.rightHom (v b).val)
    (b : coordinateFactor E) : g b.val = (v b).val := by
  have hh := h b
  change ProductAlgebra.leftHom d ⊓ ProductAlgebra.rightAuto g (ProductAlgebra.rightHom b.val) =
    ProductAlgebra.leftHom d ⊓ ProductAlgebra.rightHom (v b).val at hh
  rw [ProductAlgebra.rightAuto_rightHom] at hh
  exact ProductAlgebra.cut_right_injective d hd hh

private theorem quotient_reading
    (Q : leftFixer X (Set I)) (g : Algebra I ≃o Algebra I)
    (d : RegularOpens X) (b c : Algebra I)
    (h : ProductAlgebra.leftHom d ⊓ Q.val (ProductAlgebra.rightHom b) =
      ProductAlgebra.leftHom d ⊓ ProductAlgebra.rightHom c) :
    ProductAlgebra.leftHom d ⊓ ((groundLift (X := X) g) * Q⁻¹).val (ProductAlgebra.rightHom c) =
      ProductAlgebra.leftHom d ⊓ ProductAlgebra.rightHom (g b) := by
  let V : leftFixer X (Set I) := groundLift g * Q⁻¹
  have hVQ (z : ProductAlgebra.Algebra X (Set I)) :
      V.val (Q.val z) = ProductAlgebra.rightAuto g z := by
    change ProductAlgebra.rightAuto g (Q.val.symm (Q.val z)) = _
    rw [OrderIso.symm_apply_apply]
  change ProductAlgebra.leftHom d ⊓ V.val (ProductAlgebra.rightHom c) = _
  calc
    _ = V.val (ProductAlgebra.leftHom d ⊓ ProductAlgebra.rightHom c) := by
      rw [map_inf, V.property d]
    _ = V.val (ProductAlgebra.leftHom d ⊓ Q.val (ProductAlgebra.rightHom b)) :=
      congrArg V.val h.symm
    _ = ProductAlgebra.leftHom d ⊓ ProductAlgebra.rightHom (g b) := by
      rw [map_inf, V.property d, hVQ, ProductAlgebra.rightAuto_rightHom]

/-- Resolve a countable system below a stronger positive left condition, with
all old partial values retained and all new requirement arguments recorded. -/
theorem exists_permanent_requirement_step [Uncountable I] {K : Type*} [Countable K]
    {D : Set (RegularOpens X)} (hD : DenseOmegaClosed D)
    (p : K → Set I) (hp : ∀ k, (p k).Countable)
    (u₀ : ∀ k, coordinateFactor (p k) ≃o coordinateFactor (p k))
    (Q : K → leftFixer X (Set I))
    (s t : Set I) (ht : t.Countable) (hst : s ⊆ t) (w : Algebra I ≃o Algebra I)
    (ρ : K → (w '' coordinateFactor s) ≃o (w '' coordinateFactor s))
    (τ : K → (w '' coordinateFactor t) ≃o (w '' coordinateFactor t))
    (hτ : ∀ k (b : w '' coordinateFactor s) (hb : b.val ∈ w '' coordinateFactor t),
      (τ k ⟨b.val, hb⟩).val = (ρ k b).val)
    (a : RegularOpens X) (ha : ⊥ < a) :
    ∃ δ : RegularOpens X, δ ∈ D ∧ ⊥ < δ ∧ δ ≤ a ∧
      ∃ E : Set I, ∃ _ : E.Countable, ∃ hpE : ∀ k, p k ⊆ E,
        ∃ u : K → coordinateFactor E ≃o coordinateFactor E,
          (∀ k (b : coordinateFactor (p k)),
            (u k (includeCoordinateFactor (hpE k) b)).val = (u₀ k b).val) ∧
          ((∃ k, ∃ b : w '' coordinateFactor s, ∃ c : coordinateFactor E,
              (ProductAlgebra.leftHom δ ⊓ (Q k).val (ProductAlgebra.rightHom b.val) =
                ProductAlgebra.leftHom δ ⊓ ProductAlgebra.rightHom c.val) ∧
              (u k c).val ≠ (ρ k b).val) ∨
            ∃ v : Algebra I ≃o Algebra I,
              (∀ b : w '' coordinateFactor s, v b.val = b.val) ∧
              ∀ k (b : w '' coordinateFactor t), ∃ c : coordinateFactor E,
                (ProductAlgebra.leftHom δ ⊓ (Q k).val (ProductAlgebra.rightHom (v b.val)) =
                  ProductAlgebra.leftHom δ ⊓ ProductAlgebra.rightHom c.val) ∧
                (u k c).val = v (τ k b).val) := by
  classical
  choose û hû using fun k =>
    exists_countable_coordinateFactor_extension (p k) (p k) (hp k) (hp k) (u₀ k)
  let Q₁ : K ⊕ (K ⊕ Unit) → leftFixer X (Set I) :=
    Sum.elim Q (Sum.elim (fun k => groundLift (û k)) (fun _ => groundLift w))
  obtain ⟨d, hdD, hd, hda, E, hE, hseedE, z, hread⟩ :=
    exists_local_invariant_factor hD Q₁ (t ∪ ⋃ k, p k)
      (ht.union (Set.countable_iUnion hp)) a ha
  have htE : t ⊆ E := Set.subset_union_left.trans hseedE
  have hsE : s ⊆ E := hst.trans htE
  have hpE (k : K) : p k ⊆ E :=
    (Set.subset_iUnion p k).trans (Set.subset_union_right.trans hseedE)
  let q : K → Algebra I ≃o Algebra I := fun k => factorAutoExtension E (z (Sum.inl k))
  have hqval (k : K) (b : coordinateFactor E) : q k b.val = (z (Sum.inl k) b).val :=
    factorAutoExtension_apply E (z (Sum.inl k)) b
  have hûval (k : K) (b : coordinateFactor E) : û k b.val = (z (Sum.inr (Sum.inl k)) b).val :=
    ground_reading_eq (û k) E _ d hd (hread (Sum.inr (Sum.inl k))) b
  have hwval (b : coordinateFactor E) : w b.val = (z (Sum.inr (Sum.inr ())) b).val :=
    ground_reading_eq w E _ d hd (hread (Sum.inr (Sum.inr ()))) b
  have hqE (k : K) : q k '' coordinateFactor E = coordinateFactor E :=
    extension_image (z (Sum.inl k)) (q k) (hqval k)
  have hûE (k : K) : û k '' coordinateFactor E = coordinateFactor E :=
    extension_image (z (Sum.inr (Sum.inl k))) (û k) (hûval k)
  have hwE : w '' coordinateFactor E = coordinateFactor E :=
    extension_image (z (Sum.inr (Sum.inr ()))) w hwval
  have hCE : w '' coordinateFactor s ⊆ coordinateFactor E := by
    calc
      _ ⊆ w '' coordinateFactor E := Set.image_mono (fun _ hb => hb.mono hsE)
      _ = _ := hwE
  have hQread (k : K) (b : coordinateFactor E) :
      ProductAlgebra.leftHom d ⊓ (Q k).val (ProductAlgebra.rightHom b.val) =
        ProductAlgebra.leftHom d ⊓ ProductAlgebra.rightHom (q k b.val) := by
    rw [hqval k b]
    exact hread (Sum.inl k) b
  by_cases hagree : ∀ k (b : w '' coordinateFactor s), û k (q k b.val) = (ρ k b).val
  · let T : PresentedFactor I := ⟨t, ht, w⟩
    choose τ' hτ' using fun k => PresentedFactor.exists_extension T T (τ k)
    let σ := fun k => (q k).trans (û k)
    have hσbase (k : K) : σ k '' (w '' coordinateFactor s) = w '' coordinateFactor s :=
      extension_image (ρ k) (σ k) (hagree k)
    have hσE (k : K) : σ k '' (w '' coordinateFactor E) = w '' coordinateFactor E := by
      rw [hwE, trans_image, hqE k, hûE k]
    have hτσ (k : K) (b : Algebra I) (hb : b ∈ w '' coordinateFactor s) : σ k b = τ' k b := by
      have hbt : b ∈ w '' coordinateFactor t := Set.image_mono (fun _ hc => hc.mono hst) hb
      exact (hagree k ⟨b, hb⟩).trans ((hτ k ⟨b, hb⟩ hbt).symm.trans (hτ' k ⟨b, hbt⟩).symm)
    obtain ⟨U, v, g, hU, _, hvfix, hvimage, hg⟩ :=
      simultaneous_presented_factor_amalgamation s E s t (ht.mono hst) hE ht hsE hst
        w w rfl σ τ' hσbase hσE (fun k => extension_image (τ k) (τ' k) (hτ' k)) hτσ
    let V : K → leftFixer X (Set I) := fun k => groundLift (g k) * (Q k)⁻¹
    have hVE (k : K) (b : coordinateFactor E) :
        ProductAlgebra.leftHom d ⊓ (V k).val (ProductAlgebra.rightHom b.val) =
          ProductAlgebra.leftHom d ⊓ ProductAlgebra.rightHom (û k b.val) := by
      let c := (z (Sum.inl k)).symm b
      have hqc : q k c.val = b.val := by
        rw [hqval k c]
        exact congrArg Subtype.val ((z (Sum.inl k)).apply_symm_apply b)
      have hQ := hQread k c
      rw [hqc] at hQ
      have hpost := quotient_reading (Q k) (g k) d c.val b.val hQ
      have hcE : c.val ∈ w '' coordinateFactor E := by rw [hwE]; exact c.property
      have hgc : g k c.val = û k b.val := by
        rw [(hg k).2.1 c.val hcE]
        change û k (q k c.val) = û k b.val
        rw [hqc]
      simpa only [hgc] using hpost
    obtain ⟨W, hW, _, hWimage⟩ := exists_ground_image_support (fun _ : Unit => w)
      (s ∪ U) ((ht.mono hst).union hU)
    let Q₂ : K ⊕ K → leftFixer X (Set I) := Sum.elim V Q
    obtain ⟨δ, hδD, hδ, hδd, F, hF, hEWF, u, hu⟩ :=
      exists_local_invariant_factor hD Q₂ (E ∪ W) (hE.union hW) d hd
    have hEF : E ⊆ F := Set.subset_union_left.trans hEWF
    have hWF : W ⊆ F := Set.subset_union_right.trans hEWF
    have hpF (k : K) : p k ⊆ F := (hpE k).trans hEF
    have huE (k : K) (b : coordinateFactor E) :
        (u (Sum.inl k) (includeCoordinateFactor hEF b)).val = û k b.val := by
      apply ProductAlgebra.cut_right_injective δ hδ
      exact (hu (Sum.inl k) (includeCoordinateFactor hEF b)).symm.trans
        (ProductAlgebra.localization_mono ((V k).val (ProductAlgebra.rightHom b.val))
          (û k b.val) hδd (hVE k b))
    refine ⟨δ, hδD, hδ, hδd.trans hda, F, hF, hpF, (fun k => u (Sum.inl k)), ?_,
      Or.inr ⟨v, (fun b => hvfix b.val b.property), ?_⟩⟩
    · intro k b
      exact (huE k (includeCoordinateFactor (hpE k) b)).trans (hû k b)
    · intro k b
      have hvb : v b.val ∈ w '' coordinateFactor (s ∪ U) := by
        rw [← hvimage]
        exact Set.mem_image_of_mem v b.property
      have hvbF : v b.val ∈ coordinateFactor F := by
        obtain ⟨c, hc, he⟩ := hvb
        rw [← he]
        exact (hWimage () ⟨c, hc⟩).mono hWF
      let c := u (Sum.inr k) ⟨v b.val, hvbF⟩
      have hQc : ProductAlgebra.leftHom δ ⊓ (Q k).val (ProductAlgebra.rightHom (v b.val)) =
          ProductAlgebra.leftHom δ ⊓ ProductAlgebra.rightHom c.val :=
        hu (Sum.inr k) ⟨v b.val, hvbF⟩
      refine ⟨c, hQc, ?_⟩
      have hpost := quotient_reading (Q k) (g k) δ (v b.val) c.val hQc
      have huc : (u (Sum.inl k) c).val = g k (v b.val) :=
        ProductAlgebra.cut_right_injective δ hδ ((hu (Sum.inl k) c).symm.trans hpost)
      rw [huc, (hg k).2.2 b.val b.property, hτ' k b]
      rfl
  · push Not at hagree
    obtain ⟨k, b, hne⟩ := hagree
    let c := z (Sum.inl k) ⟨b.val, hCE b.property⟩
    refine ⟨d, hdD, hd, hda, E, hE, hpE, (fun k => z (Sum.inr (Sum.inl k))), ?_,
      Or.inl ⟨k, b, c, hread (Sum.inl k) ⟨b.val, hCE b.property⟩, ?_⟩⟩
    · intro j b'
      exact (hûval j (includeCoordinateFactor (hpE j) b')).symm.trans (hû j b')
    · rw [← hûval k c]
      have hqb : q k b.val = c.val := hqval k ⟨b.val, hCE b.property⟩
      rwa [← hqb]

end Scotts.Cohen.RelativeGenericStep

namespace Scotts.Cohen.GenericRequirement

open Set bSet Flypitch Flypitch.RegularOpens Scotts.Forcing
open ProductRelativeAutomorphisms
open scoped Flypitch

variable {I X : Type} {R L : Type*} [TopologicalSpace X] [Nonempty X]

/-- Every ground requirement for an arbitrary full relative matrix has a
permanent local certificate after extending only its participating rows. -/
theorem exists_relative_resolving_extension [Uncountable I]
    (d : GenericRequirement I R L)
    {D : Set (RegularOpens X)} (hD : DenseOmegaClosed D)
    (Q : R → L → leftFixer X (Set I)) (p : R → CoordinatePartialAuto I)
    (a : RegularOpens X) (ha : ⊥ < a) :
    ∃ δ : RegularOpens X, δ ∈ D ∧ ⊥ < δ ∧ δ ≤ a ∧
      ∃ p' : R → CoordinatePartialAuto I,
        (∀ r, (p' r).Extends (p r)) ∧ d.RelativeResolved Q δ p' ∧
          ∀ r, r ∉ d.rows → p' r = p r := by
  classical
  rcases d with ⟨rows, hrows, selection, C, B, hstrong, ρ, τ, hagree⟩
  obtain ⟨s, t, ht, hst, w, hC, hB⟩ := hstrong
  subst C B
  let : Countable rows := hrows.to_subtype
  obtain ⟨δ, hδD, hδ, hδa, E, hE, hpE, u, hu, hresolved⟩ :=
    RelativeGenericStep.exists_permanent_requirement_step hD
      (fun k : rows => (p k.val).coordinates) (fun k => (p k.val).countable_coordinates)
      (fun k => (p k.val).iso) (fun k => Q k.val (selection k))
      s t ht hst w ρ τ hagree a ha
  let p' : R → CoordinatePartialAuto I := fun r =>
    if hr : r ∈ rows then ⟨E, hE, u ⟨r, hr⟩⟩ else p r
  have hp' (k : rows) : p' k.val = ⟨E, hE, u k⟩ := by
    simp only [p', dif_pos k.property]
  refine ⟨δ, hδD, hδ, hδa, p', ?_, ?_, ?_⟩
  · intro r
    by_cases hr : r ∈ rows
    · rw [show p' r = ⟨E, hE, u ⟨r, hr⟩⟩ from hp' ⟨r, hr⟩]
      exact ⟨hpE ⟨r, hr⟩, hu ⟨r, hr⟩⟩
    · simp only [p', dif_neg hr]
      exact (p r).extends_refl
  · change (∃ k, ∃ b : w '' coordinateFactor s, ∃ c : coordinateFactor (p' k.val).coordinates,
        (ProductAlgebra.leftHom δ ⊓ (Q k.val (selection k)).val (ProductAlgebra.rightHom b.val) =
          ProductAlgebra.leftHom δ ⊓ ProductAlgebra.rightHom c.val) ∧
        ((p' k.val).iso c).val ≠ (ρ k b).val) ∨
      ∃ v : Algebra I ≃o Algebra I,
        (∀ b : w '' coordinateFactor s, v b.val = b.val) ∧
        ∀ k (b : w '' coordinateFactor t), ∃ c : coordinateFactor (p' k.val).coordinates,
          (ProductAlgebra.leftHom δ ⊓ (Q k.val (selection k)).val (ProductAlgebra.rightHom (v b.val)) =
            ProductAlgebra.leftHom δ ⊓ ProductAlgebra.rightHom c.val) ∧
          ((p' k.val).iso c).val = v (τ k b).val
    rcases hresolved with ⟨k, b, c, hread, hne⟩ | ⟨v, hvfix, hv⟩
    · refine Or.inl ⟨k, b, ?_⟩
      rw [hp' k]
      exact ⟨c, hread, hne⟩
    · refine Or.inr ⟨v, hvfix, ?_⟩
      intro k b
      rw [hp' k]
      exact hv k b
  · intro r hr
    simp only [p', dif_neg hr]

end Scotts.Cohen.GenericRequirement
end Mod_Scotts_Cohen_RelativeGenericStep

section Mod_Scotts_Cohen_CoordinateGenericCodes
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! A countable coordinate factor has an actual one-real generic code. Thus
arbitrary-rank names invariant over that factor are definable from a real and
ground parameters. This is a definability statement, not descent to a smaller
forcing extension. -/

open bSet
open scoped Flypitch

namespace Scotts.Cohen

open Scotts.Forcing

variable {I : Type}

def supportedConditions (s : Set I) : Set (Condition I) :=
  {p | (↑p.positive ∪ ↑p.negative : Set I) ⊆ s}

theorem supportedConditions_countable (s : Set I) (hs : s.Countable) :
    (supportedConditions s).Countable := by
  classical
  let T := {t : Set I // t.Finite ∧ t ⊆ s}
  have : Countable T := Set.countable_ofPred_finite_subset hs
  let f : supportedConditions s → T × T := fun p =>
    (⟨p.val.positive, p.val.positive.finite_toSet, fun _ hi => p.property (Or.inl hi)⟩,
     ⟨p.val.negative, p.val.negative.finite_toSet, fun _ hi => p.property (Or.inr hi)⟩)
  have hf : Function.Injective f := by
    intro p q hpq
    have hpos : p.val.positive = q.val.positive := Finset.coe_injective
      (congrArg (fun z : T × T => z.1.val) hpq)
    have hneg : p.val.negative = q.val.negative := Finset.coe_injective
      (congrArg (fun z : T × T => z.2.val) hpq)
    apply Subtype.ext
    cases hp : p.val
    cases hq : q.val
    simp only [hp, hq] at hpos hneg
    simp only [Condition.mk.injEq]
    exact ⟨hpos, hneg⟩
  exact hf.countable

theorem supportedConditions_nonempty (s : Set I) : (supportedConditions s).Nonempty := by
  refine ⟨⟨∅, ∅, Finset.disjoint_empty_left _⟩, ?_⟩
  intro i hi
  rcases hi with hi | hi <;> exact False.elim (Finset.notMem_empty i hi)

theorem exists_countable_dense_factor (s : Set I) (hs : s.Countable) :
    ∃ b : ℕ → Algebra I, ∀ c : coordinateFactor s,
      (⨆ n : {n : ℕ // b n ≤ c.val}, b n.val) = c.val := by
  obtain ⟨e, he⟩ := (supportedConditions_countable s hs).exists_surjective
    (supportedConditions_nonempty s)
  refine ⟨fun n => (e n).val.value, ?_⟩
  intro c
  apply le_antisymm
  · exact iSup_le fun n => n.property
  · conv_lhs => rw [eq_iSup_supported_conditions c.val c.property]
    apply iSup_le; intro p
    obtain ⟨n, hn⟩ := he ⟨p.val, p.property.1⟩
    have hn' : (e n).val = p.val := congrArg Subtype.val hn
    exact le_iSup_of_le ⟨n, by simpa only [hn'] using p.property.2⟩
      (by simp only [hn', le_refl])

/-- A single actual real suffices as the non-ground parameter for every name
fixed by the pointwise fixer of this countable coordinate factor. -/
theorem factor_invariant_definable_from_real (s : Set I) (hs : s.Countable)
    (x : bSet (Algebra I))
    (hx : ∀ σ : Algebra I ≃o Algebra I,
      (∀ c : coordinateFactor s, σ c.val = c.val) → (⊤ : Algebra I) ≤ mapName σ x =ᴮ x) :
    ∃ r : bSet (Algebra I), (⊤ : Algebra I) ≤ r ⊆ᴮ omega ∧
      (⊤ : Algebra I) ≤ GroundStructure.pureGroundRealValue r x := by
  obtain ⟨b, hb⟩ := exists_countable_dense_factor s hs
  exact ⟨realName b, realName_subset_omega b,
    CountableGenericCodes.invariant_definable_from_real (coordinateFactor s) b hb x hx⟩

theorem factor_invariant_definable (s : Set I) (hs : s.Countable)
    (x : bSet (Algebra I))
    (hx : ∀ σ : Algebra I ≃o Algebra I,
      (∀ c : coordinateFactor s, σ c.val = c.val) → (⊤ : Algebra I) ≤ mapName σ x =ᴮ x) :
    (⊤ : Algebra I) ≤ GroundRealHereditary.definable x := by
  obtain ⟨r, hr, hx⟩ := factor_invariant_definable_from_real s hs x hx
  exact le_iSup_of_le r (le_inf hr hx)

end Scotts.Cohen
end Mod_Scotts_Cohen_CoordinateGenericCodes

section Mod_Scotts_Cohen_CollapseCohen
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! The specific closed collapse followed by omega-one Cohen coordinates.
Both embeddings and the actual requirement schedule live in the product
Boolean universe. Only bounded function facts are transferred here. -/

open bSet Lattice collapse_algebra
open scoped Flypitch

namespace Scotts.Cohen.CollapseCohen

abbrev GroundOmegaOne := (PSet.card_ex (Cardinal.aleph 1) : PSet.{0}).Type
abbrev GroundReals := (PSet.powerset PSet.omega : PSet.{0}).Type

instance groundReals_nonempty : Nonempty GroundReals := by
  simp only [GroundReals, PSet.powerset, PSet.Type]
  exact ⟨Set.univ⟩

local instance collapseTopology : TopologicalSpace (GroundOmegaOne → GroundReals) :=
  Flypitch.collapseSpace GroundOmegaOne GroundReals

abbrev Algebra (I : Type) := CollapseProduct.Algebra GroundOmegaOne GroundReals I

noncomputable def collapseEmbedding (I : Type) : CompleteLatticeHom 𝔹_collapse (Algebra I) :=
  CollapseProduct.collapseHom GroundOmegaOne GroundReals I

noncomputable def cohenEmbedding (I : Type) :
    CompleteLatticeHom (Scotts.Cohen.Algebra I) (Algebra I) :=
  CollapseProduct.cohenHom GroundOmegaOne GroundReals I

variable {I R L : Type}

theorem collapseEmbedding_injective : Function.Injective (collapseEmbedding I) :=
  CollapseProduct.collapseHom_injective GroundOmegaOne GroundReals I

theorem cohenEmbedding_injective : Function.Injective (cohenEmbedding I) :=
  CollapseProduct.cohenHom_injective GroundOmegaOne GroundReals I

noncomputable def cohenAuto (σ : Scotts.Cohen.Algebra I ≃o Scotts.Cohen.Algebra I) :
    Algebra I ≃o Algebra I := Scotts.Forcing.ProductAlgebra.rightAuto σ

@[simp] theorem cohenAuto_collapse (σ : Scotts.Cohen.Algebra I ≃o Scotts.Cohen.Algebra I)
    (b : 𝔹_collapse) : cohenAuto σ (collapseEmbedding I b) = collapseEmbedding I b :=
  Scotts.Forcing.ProductAlgebra.rightAuto_leftHom σ b

@[simp] theorem cohenAuto_cohen (σ : Scotts.Cohen.Algebra I ≃o Scotts.Cohen.Algebra I)
    (b : Scotts.Cohen.Algebra I) : cohenAuto σ (cohenEmbedding I b) = cohenEmbedding I (σ b) :=
  Scotts.Forcing.ProductAlgebra.rightAuto_rightHom σ b

open Scotts.Forcing in
theorem cohenAuto_fixes_collapse_name
    (σ : Scotts.Cohen.Algebra I ≃o Scotts.Cohen.Algebra I) (x : bSet 𝔹_collapse) :
    mapName (cohenAuto σ) (homName (collapseEmbedding I) x) =
      homName (collapseEmbedding I) x := by
  induction x with
  | mk α A B ih => simp only [homName_mk, mapName_mk, ih, cohenAuto_collapse]

open Scotts.Forcing in
theorem cohenAuto_cohen_name
    (σ : Scotts.Cohen.Algebra I ≃o Scotts.Cohen.Algebra I) (x : bSet (Scotts.Cohen.Algebra I)) :
    mapName (cohenAuto σ) (homName (cohenEmbedding I) x) =
      homName (cohenEmbedding I) (mapName σ x) := by
  induction x with
  | mk α A B ih => simp only [homName_mk, mapName_mk, ih, cohenAuto_cohen]

open Scotts.Forcing Scotts.Forcing.HomomorphismFunctions CollapsedRequirementSchedule in
/-- The actual total-surjective schedule survives in the product. Its graph
is fixed by every lifted ground Cohen automorphism. -/
theorem exists_invariant_requirement_schedule [Uncountable I]
    (hI : Cardinal.mk I ≤ Cardinal.continuum)
    (hR : Cardinal.mk R ≤ Cardinal.continuum)
    (hL : Cardinal.mk L ≤ Cardinal.continuum) :
    ∃ schedule : bSet (Algebra I),
      (⊤ : Algebra I) ≤
        is_function (check (PSet.card_ex (Cardinal.aleph 1)))
          (check (requirementCatalogue hI hR hL)) schedule ⊓
        is_surj (check (PSet.card_ex (Cardinal.aleph 1)))
          (check (requirementCatalogue hI hR hL)) schedule ∧
      ∀ σ : Scotts.Cohen.Algebra I ≃o Scotts.Cohen.Algebra I,
        mapName (cohenAuto σ) schedule = schedule := by
  obtain ⟨s, hs⟩ := exists_requirement_schedule hI hR hL
  refine ⟨homName (collapseEmbedding I) s, ?_, fun σ => cohenAuto_fixes_collapse_name σ s⟩
  apply le_inf
  · have hh := OrderHomClass.monotone (collapseEmbedding I) (hs.trans inf_le_left)
    rw [map_top, ← homName_is_function] at hh
    simpa only [homName_check] using hh
  · have hh := OrderHomClass.monotone (collapseEmbedding I) (hs.trans inf_le_right)
    rw [map_top, ← homName_is_surj] at hh
    simpa only [homName_check] using hh

end Scotts.Cohen.CollapseCohen
end Mod_Scotts_Cohen_CollapseCohen

section Mod_Scotts_Cohen_CollapsedRequirementPrefixes
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Countable local grounding of the collapsed requirement schedule

Below one stronger positive collapse condition, every value in any countable
family of catalogue names is the check name of one native family of codes.
In particular this holds simultaneously on every proper initial segment of
checked ground omega-one. The stronger condition and native family depend on
the initial segment; no global native enumeration is asserted.
-/

open bSet Lattice collapse_algebra
open scoped Flypitch

namespace Scotts.Cohen.CollapsedRequirementPrefixes

open CollapsedRequirementSchedule
open Scotts.Forcing.Enumeration

universe v
variable {α I R L : Type} {J : Type v}

/-- Empty countable index types are included, without requiring a default
catalogue element. -/
theorem exists_local_decode_countable [Countable J]
    (hα : Cardinal.mk α ≤ Cardinal.continuum)
    (e : J → bSet 𝔹_collapse) {Γ : 𝔹_collapse} (hΓ : ⊥ < Γ)
    (he : ∀ j, Γ ≤ e j ∈ᴮ check (catalogue hα)) :
    ∃ (a : J → α) (Δ : 𝔹_collapse),
      ⊥ < Δ ∧ Δ ≤ Γ ∧ ∀ j, Δ ≤ e j =ᴮ check (code hα (a j)) := by
  classical
  cases isEmpty_or_nonempty J with
  | inl hJ =>
    let : IsEmpty J := hJ
    exact ⟨fun j => isEmptyElim j, Γ, hΓ, le_rfl, fun j => isEmptyElim j⟩
  | inr hJ =>
    let : Nonempty J := hJ
    obtain ⟨t, ht⟩ := exists_surjective_nat J
    obtain ⟨b, Δ, hb, hΔ, hΔΓ, heq⟩ :=
      Scotts.Forcing.CollapseGroundFunctions.exists_local_ground_sequence
        (catalogue hα) (fun n => e (t n)) hΓ (fun n => he (t n))
    have hdecode : ∀ n, ∃ a : α, PSet.Equiv (b n) (code hα a) := hb
    choose a ha using hdecode
    choose index hindex using ht
    refine ⟨fun j => a (index j), Δ, hΔ, hΔΓ, ?_⟩
    intro j
    have hj := bv_trans (heq (index j)) (check_bv_eq (ha (index j)))
    simpa only [hindex j] using hj

/-- Two simultaneous ground decodings on one positive condition agree as
native families, which supplies compatibility on overlaps. -/
theorem decode_family_unique (hα : Cardinal.mk α ≤ Cardinal.continuum)
    (e : J → bSet 𝔹_collapse) {Γ : 𝔹_collapse} (hΓ : ⊥ < Γ)
    {a b : J → α}
    (ha : ∀ j, Γ ≤ e j =ᴮ check (code hα (a j)))
    (hb : ∀ j, Γ ≤ e j =ᴮ check (code hα (b j))) : a = b := by
  funext j
  exact local_decode_unique hα (e j) hΓ (ha j) (hb j)

/-- The same condition decides every scheduled value and records all the
corresponding pairs in the actual internal function graph. -/
theorem exists_local_schedule_family [Countable J]
    (hα : Cardinal.mk α ≤ Cardinal.continuum)
    (D : PSet) (schedule : bSet 𝔹_collapse) (index : J → D.Type)
    {Γ : 𝔹_collapse} (hΓ : ⊥ < Γ)
    (hf : Γ ≤ is_function (check D) (check (catalogue hα)) schedule) :
    ∃ (a : J → α) (Δ : 𝔹_collapse), ⊥ < Δ ∧ Δ ≤ Γ ∧
      ∀ j, (Δ ≤ checkEnumeration D (check (catalogue hα)) schedule hf (index j) =ᴮ
          check (code hα (a j))) ∧
        Δ ≤ pair (check (D.Func (index j))) (check (code hα (a j))) ∈ᴮ schedule := by
  obtain ⟨a, Δ, hΔ, hΔΓ, ha⟩ := exists_local_decode_countable hα
    (fun j => checkEnumeration D (check (catalogue hα)) schedule hf (index j)) hΓ
    (fun j => checkEnumeration_mem D _ schedule hf (index j))
  refine ⟨a, Δ, hΔ, hΔΓ, fun j => ⟨ha j, ?_⟩⟩
  exact subst_congr_mem_left' (pair_congr bv_refl (ha j))
    (hΔΓ.trans (checkEnumeration_pair_mem D _ schedule hf (index j)))

abbrev OmegaOne := (Cardinal.aleph 1 : Cardinal.{0}).ord.ToType

def omegaOneIndex (i : OmegaOne) : (PSet.card_ex (Cardinal.aleph 1)).Type :=
  cast (PSet.ordinalMk_type (η := (Cardinal.aleph 1 : Cardinal.{0}).ord)).symm i

theorem initialSegment_countable (i : OmegaOne) : Countable (Set.Iio i) := by
  apply Cardinal.mk_le_aleph0_iff.mp
  apply Cardinal.lt_aleph_one_iff.mp
  have h := Cardinal.mk_Iio_lt i (by simp [OmegaOne])
  simpa only [Cardinal.mk_ord_toType] using h

/-- Every proper ground omega-one initial segment is decided locally, including
the empty first segment. Only the internal function hypothesis is needed. -/
theorem exists_local_initial_segment
    (hα : Cardinal.mk α ≤ Cardinal.continuum)
    (schedule : bSet 𝔹_collapse) (i : OmegaOne)
    {Γ : 𝔹_collapse} (hΓ : ⊥ < Γ)
    (hf : Γ ≤ is_function (check (PSet.card_ex (Cardinal.aleph 1)))
      (check (catalogue hα)) schedule) :
    ∃ (a : Set.Iio i → α) (Δ : 𝔹_collapse), ⊥ < Δ ∧ Δ ≤ Γ ∧
      ∀ j, (Δ ≤ checkEnumeration (PSet.card_ex (Cardinal.aleph 1))
          (check (catalogue hα)) schedule hf (omegaOneIndex j.val) =ᴮ
          check (code hα (a j))) ∧
        Δ ≤ pair (check ((PSet.card_ex (Cardinal.aleph 1)).Func (omegaOneIndex j.val)))
          (check (code hα (a j))) ∈ᴮ schedule := by
  let : Countable (Set.Iio i) := initialSegment_countable i
  exact exists_local_schedule_family hα _ schedule (fun j : Set.Iio i => omegaOneIndex j.val)
    hΓ hf

variable [Uncountable I]

/-- Specialization to the actual ground factor/action requirements. The decoded
family consists of genuine `GenericRequirement` objects, not surrogate tasks. -/
theorem exists_local_requirement_prefix
    (hI : Cardinal.mk I ≤ Cardinal.continuum)
    (hR : Cardinal.mk R ≤ Cardinal.continuum)
    (hL : Cardinal.mk L ≤ Cardinal.continuum)
    (schedule : bSet 𝔹_collapse) (i : OmegaOne)
    {Γ : 𝔹_collapse} (hΓ : ⊥ < Γ)
    (hf : Γ ≤ is_function (check (PSet.card_ex (Cardinal.aleph 1)))
      (check (requirementCatalogue hI hR hL)) schedule) :
    ∃ (tasks : Set.Iio i → GenericRequirement I R L) (Δ : 𝔹_collapse),
      ⊥ < Δ ∧ Δ ≤ Γ ∧ ∀ j,
        Δ ≤ pair (check ((PSet.card_ex (Cardinal.aleph 1)).Func (omegaOneIndex j.val)))
          (check (code (genericRequirement_cardinal_le_continuum hI hR hL) (tasks j)))
          ∈ᴮ schedule := by
  obtain ⟨tasks, Δ, hΔ, hΔΓ, htasks⟩ := exists_local_initial_segment
    (genericRequirement_cardinal_le_continuum hI hR hL) schedule i hΓ hf
  exact ⟨tasks, Δ, hΔ, hΔΓ, fun j => (htasks j).2⟩

end Scotts.Cohen.CollapsedRequirementPrefixes
end Mod_Scotts_Cohen_CollapsedRequirementPrefixes


