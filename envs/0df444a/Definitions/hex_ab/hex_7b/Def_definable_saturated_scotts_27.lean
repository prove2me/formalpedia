-- Prove2me | Definitions.hex_ab.hex_7b.Def_definable_saturated_scotts_27
-- name    : definable_saturated_scotts_27
-- status  : Definition
-- author  : @kmehltretter82
-- created : 2026-11-30T04:06:09.904892+00:00
-- url     : https://prove2.me/theorems/ab7bb49c-c4f7-5725-9012-6bf676debbeb
-- title:
--   Definable saturated arithmetic: forcing and category library (part 27)
-- statement:
--   Part 27 of the Collapse-Cohen forcing, internal saturated ultrapower, and hereditary category-obstruction development proving the relative consistency of CH with a definable saturated arithmetic isomorphism type having no ordinal-definable copy.
--
--   Includes topologically ordered modules: Scotts.Forcing.CatalogueWitnessKernels, Scotts.Forcing.BooleanArithmeticTruth, Scotts.Forcing.ArithmeticFormulaValues, Scotts.Forcing.HereditaryStructure, Scotts.Forcing.RelativeCodeUniqueness, Scotts.Cohen.CosetTreeLimits, Scotts.Cohen.ProductSectionReading, Scotts.Cohen.RelativeFactorIntertwiners, ... (14 modules).
--
--   **Formalization Note.** Ported under Apache-2.0 from Elliot Glazer's `definable-saturated` (commit `e683bba9e758323b43dd1d6206ed2f6fc9510f06`), reusing `Def_definable_saturated_arithmetic` and `Def_CH_Cohen_Library10`.
-- source:
--   https://github.com/elliotglazer/definable-saturated/tree/e683bba9e758323b43dd1d6206ed2f6fc9510f06/Scotts

import Definitions.hex_5a.hex_8d.Def_definable_saturated_arithmetic
import Definitions.hex_da.hex_77.Def_definable_saturated_erdos501
import Definitions.hex_a4.hex_53.Def_definable_saturated_scotts_26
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

section Mod_Scotts_Forcing_CatalogueWitnessKernels
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Selecting catalogue names from dense local witnesses

Local witnesses need not have a common ground value. Their Boolean coverage
nevertheless gives an actual catalogue-valued name. Every grounding of that
name refines to a witness of the selected ground value. Ground invariants of
the local witnesses hold at top for the selected name.
-/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.CatalogueWitnessKernels

open Scotts.Cohen.CollapsedRequirementSchedule

variable {α β : Type} [NontrivialCompleteBooleanAlgebra β]

noncomputable def outputValue (hα : Cardinal.mk α ≤ Cardinal.continuum)
    (w : α → β) (y : bSet β) : β :=
  ⨆ s, (y =ᴮ check (code hα s)) ⊓ w s

theorem outputValue_ext (hα : Cardinal.mk α ≤ Cardinal.continuum) (w : α → β) :
    B_ext (outputValue hα w) :=
  B_ext_iSup (h := fun _ => B_ext_inf B_ext_bv_eq_left B_ext_const)

theorem exists_output (hα : Cardinal.mk α ≤ Cardinal.continuum) (w : α → β)
    (hw : (⊤ : β) ≤ ⨆ s, w s) : ∃ y : bSet β, (⊤ : β) ≤ outputValue hα w y := by
  apply exists_convert ?_ (outputValue_ext hα w)
  apply hw.trans
  apply iSup_le
  intro s
  exact le_iSup_of_le (check (code hα s)) (le_iSup_of_le s (le_inf bv_refl le_rfl))

noncomputable def selectName (hα : Cardinal.mk α ≤ Cardinal.continuum) (w : α → β)
    (hw : (⊤ : β) ≤ ⨆ s, w s) : bSet β := (exists_output hα w hw).choose

theorem selectName_value (hα : Cardinal.mk α ≤ Cardinal.continuum) (w : α → β)
    (hw : (⊤ : β) ≤ ⨆ s, w s) : (⊤ : β) ≤ outputValue hα w (selectName hα w hw) :=
  (exists_output hα w hw).choose_spec

theorem selectName_mem (hα : Cardinal.mk α ≤ Cardinal.continuum) (w : α → β)
    (hw : (⊤ : β) ≤ ⨆ s, w s) :
    (⊤ : β) ≤ selectName hα w hw ∈ᴮ check (catalogue hα) := by
  apply (selectName_value hα w hw).trans
  apply iSup_le
  intro s
  exact subst_congr_mem_left' (bv_symm inf_le_left)
    (le_top.trans (check_code_mem hα s))

/-- The chosen name can take a label only where that label's original
witness weight holds; overlapping candidate weights cause no ambiguity. -/
theorem selectName_label_le (hα : Cardinal.mk α ≤ Cardinal.continuum) (w : α → β)
    (hw : (⊤ : β) ≤ ⨆ s, w s) (s : α) :
    (selectName hα w hw =ᴮ check (code hα s)) ≤ w s := by
  classical
  apply (le_inf le_rfl (le_top.trans (selectName_value hα w hw))).trans
  rw [outputValue, inf_iSup_eq]
  apply iSup_le
  intro t
  by_cases hst : s = t
  · subst t
    exact inf_le_right.trans inf_le_right
  · have he : (selectName hα w hw =ᴮ check (code hα s)) ⊓
        ((selectName hα w hw =ᴮ check (code hα t)) ⊓ w t) ≤
        check (code hα s) =ᴮ check (code hα t) :=
      bv_trans (bv_symm inf_le_left) (inf_le_right.trans inf_le_left)
    exact (he.trans_eq (check_code_distinct hα hst)).trans bot_le

theorem selectName_property (hα : Cardinal.mk α ≤ Cardinal.continuum) (w : α → β)
    (hw : (⊤ : β) ≤ ⨆ s, w s) (P : α → Prop)
    (hP : ∀ s, ¬ P s → w s = ⊥) :
    (⊤ : β) ≤ ⨆ s : {s : α // P s}, selectName hα w hw =ᴮ check (code hα s.val) := by
  classical
  apply (selectName_value hα w hw).trans
  apply iSup_le
  intro s
  by_cases hs : P s
  · exact le_iSup_of_le ⟨s, hs⟩ inf_le_left
  · rw [hP s hs, inf_bot_eq]
    exact bot_le

/-- The join records local witness conditions without asserting that their
union has one common witness certificate. -/
noncomputable def localValue (R : β → α → Prop) (s : α) : β :=
  ⨆ a : {a : β // R a s}, a.val

theorem localValue_cover (R : β → α → Prop)
    (hdense : ∀ a : β, ⊥ < a → ∃ (s : α) (d : β), ⊥ < d ∧ d ≤ a ∧ R d s) :
    (⊤ : β) ≤ ⨆ s, localValue R s := by
  apply FiniteCheck.le_of_locally_le
  intro a ha _
  obtain ⟨s, d, hd, hda, hR⟩ := hdense a ha
  exact ⟨d, hd, hda, le_iSup_of_le s (le_iSup_of_le ⟨d, hR⟩ le_rfl)⟩

theorem localValue_refine (R : β → α → Prop)
    (hmono : ∀ s (a d : β), d ≤ a → ⊥ < d → R a s → R d s)
    (s : α) {a : β} (ha : ⊥ < a) (hle : a ≤ localValue R s) :
    ∃ d : β, ⊥ < d ∧ d ≤ a ∧ R d s := by
  have hp : ⊥ < a ⊓ localValue R s := by rwa [inf_eq_left.mpr hle]
  rw [localValue, inf_iSup_eq] at hp
  obtain ⟨c, hc⟩ := bot_lt_iSup.mp hp
  exact ⟨a ⊓ c.val, hc, inf_le_left, hmono s c.val _ inf_le_right hc c.property⟩

noncomputable def localWitnessName (hα : Cardinal.mk α ≤ Cardinal.continuum)
    (R : β → α → Prop)
    (hdense : ∀ a : β, ⊥ < a → ∃ (s : α) (d : β), ⊥ < d ∧ d ≤ a ∧ R d s) : bSet β :=
  selectName hα (localValue R) (localValue_cover R hdense)

theorem localWitnessName_mem (hα : Cardinal.mk α ≤ Cardinal.continuum)
    (R : β → α → Prop)
    (hdense : ∀ a : β, ⊥ < a → ∃ (s : α) (d : β), ⊥ < d ∧ d ≤ a ∧ R d s) :
    (⊤ : β) ≤ localWitnessName hα R hdense ∈ᴮ check (catalogue hα) :=
  selectName_mem hα _ _

theorem localWitnessName_label_le (hα : Cardinal.mk α ≤ Cardinal.continuum)
    (R : β → α → Prop)
    (hdense : ∀ a : β, ⊥ < a → ∃ (s : α) (d : β), ⊥ < d ∧ d ≤ a ∧ R d s)
    (s : α) : (localWitnessName hα R hdense =ᴮ check (code hα s)) ≤ localValue R s :=
  selectName_label_le hα _ _ s

/-- On any positive grounding condition, the chosen value has an actual
local certificate on a stronger positive condition. -/
theorem localWitnessName_refine (hα : Cardinal.mk α ≤ Cardinal.continuum)
    (R : β → α → Prop)
    (hdense : ∀ a : β, ⊥ < a → ∃ (s : α) (d : β), ⊥ < d ∧ d ≤ a ∧ R d s)
    (hmono : ∀ s (a d : β), d ≤ a → ⊥ < d → R a s → R d s)
    (s : α) {a : β} (ha : ⊥ < a)
    (hle : a ≤ localWitnessName hα R hdense =ᴮ check (code hα s)) :
    ∃ d : β, ⊥ < d ∧ d ≤ a ∧ R d s :=
  localValue_refine R hmono s ha (hle.trans (localWitnessName_label_le hα R hdense s))

theorem localWitnessName_property (hα : Cardinal.mk α ≤ Cardinal.continuum)
    (R : β → α → Prop)
    (hdense : ∀ a : β, ⊥ < a → ∃ (s : α) (d : β), ⊥ < d ∧ d ≤ a ∧ R d s)
    (P : α → Prop) (hP : ∀ a s, R a s → P s) :
    (⊤ : β) ≤ ⨆ s : {s : α // P s}, localWitnessName hα R hdense =ᴮ check (code hα s.val) := by
  apply selectName_property hα _ _ P
  intro s hs
  apply bot_unique
  apply iSup_le
  intro a
  exact (hs (hP a.val s a.property)).elim

end Scotts.Forcing.CatalogueWitnessKernels
end Mod_Scotts_Forcing_CatalogueWitnessKernels

section Mod_Scotts_Forcing_BooleanArithmeticTruth
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Recursive Boolean arithmetic semantics for arbitrary actual set codes.
Validity is a Boolean value, so all later statements can be localized below a
condition. No satisfaction-certificate correctness is assumed in these definitions. -/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.BooleanArithmeticTruth

open ArithmeticOperations InternalUltrapowerCode InternalUltrapowerRelations
open Scotts.Arithmetic.SyntaxTrees
variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

structure Code (β : Type) [NontrivialCompleteBooleanAlgebra β] where
  domain : bSet β
  zero : bSet β
  one : bSet β
  add : bSet β
  mul : bSet β

noncomputable def valid (C : Code β) : β :=
  (C.zero ∈ᴮ C.domain) ⊓ ((C.one ∈ᴮ C.domain) ⊓
    (binaryValue C.domain C.add ⊓ binaryValue C.domain C.mul))

noncomputable def termValue (C : Code β) : TermTree → {n : ℕ} → (Fin n → bSet β) → bSet β → β
  | .var i, n, v, z => if hi : i < n then z =ᴮ v ⟨i, hi⟩ else z =ᴮ C.zero
  | .zero, _, _, z => z =ᴮ C.zero
  | .one, _, _, z => z =ᴮ C.one
  | .add t s, _, v, z => ⨆ x : bSet β, (x ∈ᴮ C.domain) ⊓
      ⨆ y : bSet β, (y ∈ᴮ C.domain) ⊓
        (termValue C t v x ⊓ (termValue C s v y ⊓ (triple x y z ∈ᴮ C.add)))
  | .mul t s, _, v, z => ⨆ x : bSet β, (x ∈ᴮ C.domain) ⊓
      ⨆ y : bSet β, (y ∈ᴮ C.domain) ⊓
        (termValue C t v x ⊓ (termValue C s v y ⊓ (triple x y z ∈ᴮ C.mul)))

noncomputable def formulaTruth (C : Code β) : FormulaTree → {n : ℕ} → (Fin n → bSet β) → β
  | .falsum, _, _ => ⊥
  | .equal t s, _, v => ⨆ z : bSet β, (z ∈ᴮ C.domain) ⊓
      (termValue C t v z ⊓ termValue C s v z)
  | .imp p q, _, v => imp (formulaTruth C p v) (formulaTruth C q v)
  | .all p, _, v => ⨅ x : bSet β, imp (x ∈ᴮ C.domain) (formulaTruth C p (Fin.snoc v x))

theorem termValue_ext_result (C : Code β) (t : TermTree) {n : ℕ} (v : Fin n → bSet β) :
    B_ext (termValue C t v) := by
  change B_ext (fun z => termValue C t v z)
  cases t with
  | var i => unfold termValue; split <;> exact B_ext_bv_eq_left
  | zero => exact B_ext_bv_eq_left
  | one => exact B_ext_bv_eq_left
  | add t s =>
    unfold termValue triple
    exact B_ext_iSup (h := fun _ => B_ext_inf B_ext_const (B_ext_iSup (h := fun _ =>
      B_ext_inf B_ext_const (B_ext_inf B_ext_const (B_ext_inf B_ext_const B_ext_pair_mem_right)))))
  | mul t s =>
    unfold termValue triple
    exact B_ext_iSup (h := fun _ => B_ext_inf B_ext_const (B_ext_iSup (h := fun _ =>
      B_ext_inf B_ext_const (B_ext_inf B_ext_const (B_ext_inf B_ext_const B_ext_pair_mem_right)))))

noncomputable def canonical : Code β :=
  ⟨omega, numeral 0, numeral 1, operation (· + ·), operation (· * ·)⟩

theorem canonical_valid : (⊤ : β) ≤ valid (canonical (β := β)) :=
  le_inf (numeral_mem_omega 0) (le_inf (numeral_mem_omega 1)
    (le_inf (operation_binary (· + ·)) (operation_binary (· * ·))))

noncomputable def ultrapower (U : bSet β) : Code β :=
  ⟨quotientDomain U, constantClass U 0, constantClass U 1,
    descended U (operation (· + ·)), descended U (operation (· * ·))⟩

theorem ultrapower_valid {U : bSet β} {Γ : β} (hU : Γ ≤ InternalUltrafilter.value U) :
    Γ ≤ valid (ultrapower U) := arithmetic_code hU

theorem validFormula_realize (C : Code β) :
    Fol.boolean_realize_bounded_formula (S := V β)
      (.cons C.mul (.cons C.add (.cons C.one (.cons C.zero (.cons C.domain .nil)))))
      (Erdos501.FOL.tr Scotts.Arithmetic.SetCodes.validFormula) .nil = valid C :=
  InternalUltrapowerCode.validFormula_realize _ _ _ _ _

end Scotts.Forcing.BooleanArithmeticTruth
end Mod_Scotts_Forcing_BooleanArithmeticTruth

section Mod_Scotts_Forcing_ArithmeticFormulaValues
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Exact Boolean values of the literal uniform arithmetic satisfaction predicate. -/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.ArithmeticFormulaValues

open SyntaxGrounding AssignmentLocalization SatisfactionClauses ArithmeticCertificateValues

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

noncomputable def botCode : bSet β := pair (tagB 5) ∅
noncomputable def allCode (p : bSet β) : bSet β := pair (tagB 8) p

noncomputable def formulaClosed (T F : bSet β) : β :=
  (⨅ t : bSet β, ⨅ s : bSet β, imp (binaryB 6 t s ∈ᴮ F) ((t ∈ᴮ T) ⊓ (s ∈ᴮ T))) ⊓
  ((⨅ p : bSet β, ⨅ q : bSet β, imp (binaryB 7 p q ∈ᴮ F) ((p ∈ᴮ F) ⊓ (q ∈ᴮ F))) ⊓
  (⨅ p : bSet β, imp (allCode p ∈ᴮ F) (p ∈ᴮ F)))

noncomputable def equalClause (D E t s N g : bSet β) : β :=
  ⨆ x : bSet β, (x ∈ᴮ D) ⊓ (value E t N g x ⊓ value E s N g x)

noncomputable def formulaClauses (D E F S N g : bSet β) : β :=
  imp (botCode ∈ᴮ F) (holdsValue S N botCode g)ᶜ ⊓
  ((⨅ t : bSet β, ⨅ s : bSet β, imp (binaryB 6 t s ∈ᴮ F)
    (_root_.biimp (holdsValue S N (binaryB 6 t s) g) (equalClause D E t s N g))) ⊓
  ((⨅ p : bSet β, ⨅ q : bSet β, imp (binaryB 7 p q ∈ᴮ F)
    (_root_.biimp (holdsValue S N (binaryB 7 p q) g)
      (imp (holdsValue S N p g) (holdsValue S N q g)))) ⊓
  (⨅ p : bSet β, imp (allCode p ∈ᴮ F) (_root_.biimp (holdsValue S N (allCode p) g)
    (⨅ x : bSet β, imp (x ∈ᴮ D) (⨆ m : bSet β, ⨆ w : bSet β,
      successorValue N m ⊓ (appendValue N g x w ⊓ holdsValue S m p w)))))))

noncomputable def formulaRecursion (D z₀ z₁ plus times T F E S : bSet β) : β :=
  termRecursion D z₀ z₁ plus times T E ⊓ (formulaClosed T F ⊓
    ⨅ N : bSet β, imp (N ∈ᴮ omega) (⨅ g : bSet β,
      imp (assignmentValue N D g) (formulaClauses D E F S N g)))

noncomputable def satisfaction (D z₀ z₁ plus times p N g : bSet β) : β :=
  ⨆ T : bSet β, ⨆ F : bSet β, ⨆ E : bSet β, ⨆ S : bSet β,
    formulaRecursion D z₀ z₁ plus times T F E S ⊓ ((p ∈ᴮ F) ⊓ holdsValue S N p g)

section Formula

open Fol Erdos501.FOL Scotts.Arithmetic.Satisfaction

set_option backward.isDefEq.respectTransparency false

private theorem context_surjective {α : Type*} {n : ℕ} (v : DVec α n) :
    ∃ xs : Fin n → α, dvecOfCtx xs = v := by
  induction v with
  | nil => exact ⟨Fin.elim0, rfl⟩
  | @cons n x v ih => obtain ⟨xs, rfl⟩ := ih; exact ⟨Fin.snoc xs x, dvecOfCtx_snoc xs x⟩

private theorem termPredicate_realize {n : ℕ} (ts : Fin 7 → Tm) (v : DVec (bSet β) n) :
    boolean_realize_bounded_formula (S := V β) v
      (tr (Scotts.FOL.Composition.predicateF Scotts.Arithmetic.TermEvaluation.recursionFormula ts n)) .nil =
    termRecursion (boolean_realize_bounded_term (S := V β) v (trT (ts 0 n)) .nil)
      (boolean_realize_bounded_term (S := V β) v (trT (ts 1 n)) .nil)
      (boolean_realize_bounded_term (S := V β) v (trT (ts 2 n)) .nil)
      (boolean_realize_bounded_term (S := V β) v (trT (ts 3 n)) .nil)
      (boolean_realize_bounded_term (S := V β) v (trT (ts 4 n)) .nil)
      (boolean_realize_bounded_term (S := V β) v (trT (ts 5 n)) .nil)
      (boolean_realize_bounded_term (S := V β) v (trT (ts 6 n)) .nil) := by
  obtain ⟨xs, rfl⟩ := context_surjective v
  rw [BooleanComposition.predicateF_realize]
  exact termRecursionFormula_realize _ _ _ _ _ _ _

private theorem material_biimp (a b : β) : _root_.biimp a b = bihimp a b := by
  simp only [_root_.biimp, bihimp, himp_eq, imp, sup_comm, inf_comm]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem formulaRecursionFormula_realize (D z₀ z₁ plus times T F E S : bSet β) :
    boolean_realize_bounded_formula (S := V β)
      (.cons S (.cons E (.cons F (.cons T (.cons times (.cons plus (.cons z₁ (.cons z₀ (.cons D .nil)))))))))
      (tr recursionFormula) .nil = formulaRecursion D z₀ z₁ plus times T F E S := by
  simp only [recursionFormula, recursionF, termRecursionF, andF, tr_inf,
    boolean_realize_bounded_formula_and, termPredicate_realize]
  simp only [closedF, equalClauseF, Scotts.Arithmetic.TermEvaluation.valueF, holdsF,
    Scotts.FOL.Satisfaction.holdsF, botT, equalT, impT, allT,
    Scotts.FOL.Satisfaction.assignmentF, Scotts.FOL.Satisfaction.appendF,
    appF, isFunF, succF, andsF, allIn, exIn, allF, exF, andF, orF, impF, iffF,
    notF, memF, eqF, varT, pairT, omT, empT, Scotts.FOL.Satisfaction.tagT, powT,
    tr_inf, tr_sup, tr_equal, tr_iff, tr, trT,
    FirstOrder.Language.Relations.boundedFormula₂, FirstOrder.Language.Relations.boundedFormula,
    Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, dif_pos,
    Matrix.cons_val_zero, Matrix.cons_val_one,
    boolean_realize_bounded_formula_and, boolean_realize_bounded_formula_or,
    boolean_realize_bounded_formula_biimp, boolean_realize_bounded_formula_mem',
    boolean_realize_bounded_formula, boolean_realize_bounded_term_pair',
    boolean_realize_bounded_term_Powerset', boolean_realize_bounded_term_omega',
    boolean_realize_bounded_term_emptyset', boolean_realize_bounded_term, DVec.nth, V_forall, V_eq,
    imp_bot, compl_iInf, compl_compl]
  simp only [← material_biimp]
  rfl

private theorem recursionPredicate_realize {n : ℕ} (ts : Fin 9 → Tm) (v : DVec (bSet β) n) :
    boolean_realize_bounded_formula (S := V β) v
      (tr (Scotts.FOL.Composition.predicateF recursionFormula ts n)) .nil =
    formulaRecursion (boolean_realize_bounded_term (S := V β) v (trT (ts 0 n)) .nil)
      (boolean_realize_bounded_term (S := V β) v (trT (ts 1 n)) .nil)
      (boolean_realize_bounded_term (S := V β) v (trT (ts 2 n)) .nil)
      (boolean_realize_bounded_term (S := V β) v (trT (ts 3 n)) .nil)
      (boolean_realize_bounded_term (S := V β) v (trT (ts 4 n)) .nil)
      (boolean_realize_bounded_term (S := V β) v (trT (ts 5 n)) .nil)
      (boolean_realize_bounded_term (S := V β) v (trT (ts 6 n)) .nil)
      (boolean_realize_bounded_term (S := V β) v (trT (ts 7 n)) .nil)
      (boolean_realize_bounded_term (S := V β) v (trT (ts 8 n)) .nil) := by
  obtain ⟨xs, rfl⟩ := context_surjective v
  rw [BooleanComposition.predicateF_realize]
  exact formulaRecursionFormula_realize _ _ _ _ _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem satisfactionFormula_realize (D z₀ z₁ plus times p N g : bSet β) :
    boolean_realize_bounded_formula (S := V β)
      (.cons g (.cons N (.cons p (.cons times (.cons plus (.cons z₁ (.cons z₀ (.cons D .nil))))))))
      (tr satisfactionFormula) .nil = satisfaction D z₀ z₁ plus times p N g := by
  simp only [satisfactionFormula, satisfactionF, exF, andsF, andF, tr_inf, tr_ex,
    boolean_realize_bounded_formula_ex, V_exists, boolean_realize_bounded_formula_and,
    recursionPredicate_realize]
  simp only [holdsF, Scotts.FOL.Satisfaction.holdsF, memF, varT, pairT,
    tr, trT, FirstOrder.Language.Relations.boundedFormula₂, FirstOrder.Language.Relations.boundedFormula,
    Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, dif_pos,
    Matrix.cons_val_zero, Matrix.cons_val_one,
    boolean_realize_bounded_formula_mem',
    boolean_realize_bounded_term_pair', boolean_realize_bounded_term, DVec.nth]
  rfl

end Formula

end Scotts.Forcing.ArithmeticFormulaValues
end Mod_Scotts_Forcing_ArithmeticFormulaValues

section Mod_Scotts_Forcing_HereditaryStructure
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Actual first-order formulas for the ground-real definability class and its
hereditary part. These are formula/semantics bridges, not yet all the ZF axioms. -/

open Fol bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.HereditaryStructure

open GroundStructure

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

def realFormula {n : ℕ} : bounded_formula language (n + 1) :=
  .bd_all (.bd_imp
    (memFormula (.bd_var 0) (.bd_var ⟨1, by omega⟩))
    (memFormula (.bd_var 0) (.bd_func .ω)))

theorem realFormula_realize {n} (p : DVec (bSet β) n) (r : bSet β) :
    realize realFormula (.cons r p) = r ⊆ᴮ omega := by
  change (⨅ z : bSet β, imp (z ∈ᴮ r) (z ∈ᴮ omega)) = _
  exact subset_unfold'.symm

def definableFormula : bounded_formula language 1 :=
  bd_ex (bd_and realFormula (NativeRenaming.formula GroundRelativeFormula.formula ![1, 0]))

theorem definableFormula_realize (x : bSet β) :
    realize definableFormula (.cons x .nil) = GroundRealHereditary.definable x := by
  unfold definableFormula realize
  erw [boolean_realize_bounded_formula_ex]
  unfold GroundRealHereditary.definable
  apply iSup_congr
  intro r
  erw [boolean_realize_bounded_formula_and]
  have hr := realFormula_realize (.cons x .nil) r
  unfold realize at hr
  erw [hr]
  have hd := NativeRenaming.formula_realize (S := model β) GroundRelativeFormula.formula ![1, 0]
    (.cons r (.cons x .nil)) (.cons x (.cons r .nil)) .nil
    (fun i => by fin_cases i <;> rfl)
  erw [hd]
  exact congrArg ((r ⊆ᴮ omega) ⊓ ·) (GroundRelativeFormula.formula_realize r x)

def hereditaryFormula : bounded_formula language 1 :=
  GroundStructure.hereditaryFormula definableFormula

theorem hereditaryFormula_realize (x : bSet β) :
    realize hereditaryFormula (.cons x .nil) = GroundRealHereditary.hereditary x := by
  rw [hereditaryFormula, GroundStructure.hereditaryFormula_realize]
  have h : GroundStructure.definitionValue definableFormula (DVec.nil : DVec (bSet β) 0) =
      GroundRealHereditary.definable := by
    funext y
    exact definableFormula_realize y
  rw [h]
  rfl

end Scotts.Forcing.HereditaryStructure
end Mod_Scotts_Forcing_HereditaryStructure

section Mod_Scotts_Forcing_RelativeCodeUniqueness
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Functionality of actual rank/tree definition data and equality of finite
tuple codes, in full Boolean semantics. -/

open Fol bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.RelativeCodeUniqueness

open RelativeDefinitionUniform RelativeDefinitionEquivalence AssignmentLocalization TupleAssignments

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

theorem tuple_entry_eq {n : ℕ} (v w : Fin n → bSet β) {Γ : β}
    (h : Γ ≤ tupleGraph v =ᴮ tupleGraph w) (i : Fin n) : Γ ≤ v i =ᴮ w i := by
  have hm : Γ ≤ pair (check (PSet.ofNat i.val)) (v i) ∈ᴮ tupleGraph v := by
    rw [tupleGraph_pair_value]; exact bv_refl
  exact (subst_congr_mem_right' h hm).trans_eq (tupleGraph_pair_value w i (v i))

theorem definitionClause_unique (A c N g r x y : bSet β) {Γ : β}
    (hx : Γ ≤ definitionClauseValue A c N g r x)
    (hy : Γ ≤ definitionClauseValue A c N g r y) : Γ ≤ x =ᴮ y := by
  apply bv_symm
  have huni : Γ ≤ imp ((y ∈ᴮ A) ⊓ RelativeDefinitionCodes.relativeBodyValue A c N g r y)
      (y =ᴮ x) :=
    (hx.trans (inf_le_right.trans (inf_le_right.trans inf_le_right))).trans (iInf_le _ y)
  exact (le_inf huni (hy.trans (inf_le_right.trans (inf_le_right.trans inf_le_left)))).trans bv_imp_elim

theorem rankClause_unique (θ c N g r x y : bSet β) {Γ : β}
    (hθ : Γ ≤ Ord θ) (hx : Γ ≤ rankClauseValue θ c N g r x)
    (hy : Γ ≤ rankClauseValue θ c N g r y) : Γ ≤ x =ᴮ y := by
  apply FiniteCheck.le_of_locally_le
  intro Δ hΔ hΔΓ
  obtain ⟨α, E, hE, hEΔ, hα⟩ := OrdinalLocalization.exists_local_check_ordinal θ hΔ (hΔΓ.trans hθ)
  have hx' : E ≤ rankClauseValue (check α.toPSet) c N g r x :=
    (le_inf hα (hEΔ.trans (hΔΓ.trans hx))).trans
      (GroundRelativeFormula.rankClause_height_ext c N g r x θ (check α.toPSet))
  have hy' : E ≤ rankClauseValue (check α.toPSet) c N g r y :=
    (le_inf hα (hEΔ.trans (hΔΓ.trans hy))).trans
      (GroundRelativeFormula.rankClause_height_ext c N g r y θ (check α.toPSet))
  rw [rankClauseValue_check] at hx' hy'
  exact ⟨E, hE, hEΔ, definitionClause_unique _ c N g r x y hx' hy'⟩

/-- Simultaneous congruence in all five entries of a definition code. -/
theorem rankClause_congr (v w : Fin 5 → bSet β) (x : bSet β) {Γ : β}
    (h : ∀ i, Γ ≤ v i =ᴮ w i) :
    Γ ⊓ rankClauseValue (v 0) (v 1) (v 2) (v 3) (v 4) x ≤
      rankClauseValue (w 0) (w 1) (w 2) (w 3) (w 4) x := by
  rw [← rankClauseFormula_realize, ← rankClauseFormula_realize]
  apply le_trans (b := (⨅ i : Fin 6, (V β).eq
    ((DVec.cons x (.cons (v 4) (.cons (v 3) (.cons (v 2) (.cons (v 1) (.cons (v 0) .nil)))))).nth i.val i.isLt)
    ((DVec.cons x (.cons (w 4) (.cons (w 3) (.cons (w 2) (.cons (w 1) (.cons (w 0) .nil)))))).nth i.val i.isLt)) ⊓
    boolean_realize_bounded_formula (S := V β)
      (.cons x (.cons (v 4) (.cons (v 3) (.cons (v 2) (.cons (v 1) (.cons (v 0) .nil))))))
      rankClauseFormula .nil)
  · apply inf_le_inf_right
    apply le_iInf; intro i
    fin_cases i
    · exact bv_refl
    · exact h 4
    · exact h 3
    · exact h 2
    · exact h 1
    · exact h 0
  · exact boolean_realize_bounded_formula_congr (inferInstance : Nonempty (V β)) _ _ _ .nil

end Scotts.Forcing.RelativeCodeUniqueness
end Mod_Scotts_Forcing_RelativeCodeUniqueness

section Mod_Scotts_Cohen_CosetTreeLimits
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! Eventual intertwining persists through completed coordinate limits. -/

namespace Scotts.Cohen

universe u v
variable {I : Type u} {K : Type v}

theorem invariant_coordinate_iUnion_of_tail [SemilatticeSup K]
    (S : K → Set I) (hS : Monotone S) (g : Algebra I ≃o Algebra I) (k₀ : K)
    (hg : ∀ k, k₀ ≤ k → g '' coordinateFactor (S k) = coordinateFactor (S k)) :
    g '' coordinateFactor (⋃ k, S k) = coordinateFactor (⋃ k, S k) := by
  have hcover : (⋃ k, S (k ⊔ k₀)) = ⋃ k, S k := by
    apply Set.Subset.antisymm
    · intro i hi
      obtain ⟨k, hik⟩ := Set.mem_iUnion.mp hi
      exact Set.mem_iUnion.mpr ⟨k ⊔ k₀, hik⟩
    · intro i hi
      obtain ⟨k, hik⟩ := Set.mem_iUnion.mp hi
      exact Set.mem_iUnion.mpr ⟨k, hS le_sup_left hik⟩
  have h := invariant_coordinate_iUnion (fun k => S (k ⊔ k₀)) g
    (fun k => hg (k ⊔ k₀) le_sup_right)
  rwa [hcover] at h

namespace CoordinatePartialAuto

def empty (I : Type u) : CoordinatePartialAuto I :=
  ⟨∅, Set.countable_empty, OrderIso.refl _⟩

theorem extends_empty (p : CoordinatePartialAuto I) : p.Extends (empty I) := by
  refine ⟨Set.empty_subset _, ?_⟩
  intro b
  let a := factorAutoExtension p.coordinates p.iso
  have hb : b.val ∈ coordinateFactor p.coordinates := b.property.mono (Set.empty_subset _)
  exact (factorAutoExtension_apply p.coordinates p.iso ⟨b.val, hb⟩).symm.trans
    (fixes_empty_coordinateFactor a b)

/-- A completed coherent coordinate map intertwines any fixed pair eventually intertwined
by its stages. Earlier factors need not themselves be invariant under this pair. -/
theorem intertwines_of_completed_tail [SemilatticeSup K]
    (p : K → CoordinatePartialAuto I)
    (hmono : ∀ ⦃i j⦄, i ≤ j → (p j).Extends (p i))
    (q : CoordinatePartialAuto I) (hext : ∀ k, q.Extends (p k))
    (hcoords : q.coordinates = ⋃ k, (p k).coordinates)
    (g h : Algebra I ≃o Algebra I) (k₀ : K)
    (hpair : ∀ k, k₀ ≤ k → (p k).Intertwines g h) : q.Intertwines g h := by
  have hS : Monotone (fun k => (p k).coordinates) := fun _ _ h => (hmono h).coordinates
  have hginv : g '' coordinateFactor q.coordinates = coordinateFactor q.coordinates := by
    rw [hcoords]
    exact invariant_coordinate_iUnion_of_tail _ hS g k₀ (fun k hk => (hpair k hk).1)
  have hhinv : h '' coordinateFactor q.coordinates = coordinateFactor q.coordinates := by
    rw [hcoords]
    exact invariant_coordinate_iUnion_of_tail _ hS h k₀ (fun k hk => (hpair k hk).2.1)
  let a := factorAutoExtension q.coordinates q.iso
  have hstage : ∀ k (b : coordinateFactor (p k).coordinates), a b.val = ((p k).iso b).val := by
    intro k b
    have hb := b.property.mono (hext k).coordinates
    exact (factorAutoExtension_apply q.coordinates q.iso ⟨b.val, hb⟩).trans ((hext k).apply b hb)
  have hbits : ∀ i ∈ q.coordinates,
      (g.trans a) (coordinateBit i) = (a.trans h) (coordinateBit i) := by
    intro i hi
    rw [hcoords] at hi
    obtain ⟨k, hik⟩ := Set.mem_iUnion.mp hi
    let l := k ⊔ k₀
    have hil : i ∈ (p l).coordinates := hS le_sup_left hik
    have hp : (p l).Intertwines g h := hpair l le_sup_right
    have hb : coordinateBit i ∈ coordinateFactor (p l).coordinates := coordinateBit_supported hil
    have hgb : g (coordinateBit i) ∈ coordinateFactor (p l).coordinates :=
      ((image_eq_self_iff_mem _ _).mp hp.1 _).mpr hb
    change a (g (coordinateBit i)) = h (a (coordinateBit i))
    rw [hstage l ⟨_, hgb⟩, hstage l ⟨_, hb⟩]
    exact hp.2.2 ⟨_, hb⟩ hgb
  refine ⟨hginv, hhinv, ?_⟩
  intro b hb
  have heq := eq_on_coordinateFactor_of_bits q.coordinates (g.trans a) (a.trans h) hbits b
  change factorAutoExtension q.coordinates q.iso (g b.val) =
    h (factorAutoExtension q.coordinates q.iso b.val) at heq
  rw [factorAutoExtension_apply q.coordinates q.iso ⟨g b.val, hb⟩,
    factorAutoExtension_apply q.coordinates q.iso b] at heq
  exact heq

/-- The empty-base completed union preserves every pair intertwined on a tail. -/
theorem unionWithEmpty_intertwines_tail [LinearOrder K] [Countable K]
    (p : K → CoordinatePartialAuto I)
    (hmono : ∀ ⦃i j⦄, i ≤ j → (p j).Extends (p i))
    (g h : Algebra I ≃o Algebra I) (k₀ : K)
    (hpair : ∀ k, k₀ ≤ k → (p k).Intertwines g h) :
    (unionWithBase (empty I) p (fun k => (p k).extends_empty) hmono).Intertwines g h := by
  let F := familyWithBase (empty I) p
  have hF := familyWithBase_monotone (empty I) p (fun k => (p k).extends_empty) hmono
  apply intertwines_of_completed_tail F hF _ (fun k => directedUnion_extends F hF k) rfl
    g h (k₀ : WithBot K)
  intro k hk
  cases k using WithBot.recBotCoe with
  | bot => simp at hk
  | coe k => exact hpair k (WithBot.coe_le_coe.mp hk)

end CoordinatePartialAuto
end Scotts.Cohen
end Mod_Scotts_Cohen_CosetTreeLimits

section Mod_Scotts_Cohen_ProductSectionReading
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! A product Boolean value has a single actual open-code name in the base
Boolean universe. Its interpretation at the varying real is exactly the joint
homomorphism value. Thus the relative reading is an open code from the base
extension, not a check name of a set of old points. -/

namespace Scotts.Cohen

open Set bSet Scotts.Forcing OpenReading
open scoped Flypitch

variable {α β γ : Type} [NontrivialCompleteBooleanAlgebra α]
  [NontrivialCompleteBooleanAlgebra β] [NontrivialCompleteBooleanAlgebra γ]

noncomputable def productSection (L : CompleteLatticeHom α β)
    (R : CompleteLatticeHom (Algebra ℕ) β) (b : β) (q : Condition ℕ) : α :=
  ⨆ a : {a : α // productCondition L R a q ≤ b}, a.val

noncomputable def productOpenName (L : CompleteLatticeHom α β)
    (R : CompleteLatticeHom (Algebra ℕ) β) (b : β) : bSet α :=
  conditionFamilyName (productSection L R b)

theorem productOpenName_reading (L : CompleteLatticeHom α β)
    (R : CompleteLatticeHom (Algebra ℕ) β) (j : CompleteLatticeHom α γ)
    (r : bSet γ) (b : β) :
    openValue (homName j (productOpenName L R b)) r = productReading L R j (nameBits r) b := by
  rw [productOpenName, homName_conditionFamilyName, openValue_conditionFamilyName]
  simp only [patternValue_eq_bitPattern, productSection, map_iSup, iSup_inf_eq]
  apply le_antisymm
  · apply iSup_le; intro q
    apply iSup_le; intro a
    exact le_iSup_of_le a.val (le_iSup_of_le q (le_iSup_of_le a.property le_rfl))
  · apply iSup_le; intro a
    apply iSup_le; intro q
    apply iSup_le; intro haq
    exact le_iSup_of_le q (le_iSup_of_le ⟨a, haq⟩ le_rfl)

variable {J : Type}

theorem relativeJointHom_open_reading (s : Set J) (ρ : Algebra ℕ ≃o Algebra {i : J // i ∉ s})
    (j : CompleteLatticeHom (Algebra s) γ) (r : bSet γ) (hr : MeetsBaseDenseNames j r)
    (b : Algebra J) :
    relativeJointHom s ρ j r hr b =
      openValue (homName j (productOpenName (coordinateHom s) (complementCohenHom s ρ) b)) r :=
  (productOpenName_reading (coordinateHom s) (complementCohenHom s ρ) j r b).symm

end Scotts.Cohen
end Mod_Scotts_Cohen_ProductSectionReading

section Mod_Scotts_Cohen_RelativeFactorIntertwiners
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Ground factor isomorphisms intertwining actual relative tuples on a
specified left condition. Extension compares the ground maps and may relate
certificates retained on different conditions. -/

namespace Scotts.Cohen

open Set Flypitch Flypitch.RegularOpens Scotts.Forcing
open ProductRelativeAutomorphisms

variable {I X : Type} {J : Type*} [TopologicalSpace X] [Nonempty X]

structure RelativeFactorIntertwiner (g h : J → leftFixer X (Set I)) (a : RegularOpens X) where
  source : PresentedFactor I
  target : PresentedFactor I
  iso : source.carrier ≃o target.carrier
  sourceAction : J → source.carrier ≃o source.carrier
  targetAction : J → target.carrier ≃o target.carrier
  source_read : ∀ j (b : source.carrier),
    ProductAlgebra.leftHom a ⊓ (g j).val (ProductAlgebra.rightHom b.val) =
      ProductAlgebra.leftHom a ⊓ ProductAlgebra.rightHom (sourceAction j b).val
  target_read : ∀ j (b : target.carrier),
    ProductAlgebra.leftHom a ⊓ (h j).val (ProductAlgebra.rightHom b.val) =
      ProductAlgebra.leftHom a ⊓ ProductAlgebra.rightHom (targetAction j b).val
  intertwines : ∀ j b, iso (sourceAction j b) = targetAction j (iso b)

namespace RelativeFactorIntertwiner

variable {g h : J → leftFixer X (Set I)} {a b c : RegularOpens X}

/-- This compares the actual ground maps; the left-condition comparison is
retained separately by local extension theorems. -/
def Extends (q : RelativeFactorIntertwiner g h b) (p : RelativeFactorIntertwiner g h a) : Prop :=
  p.source.carrier ⊆ q.source.carrier ∧ p.target.carrier ⊆ q.target.carrier ∧
    ∀ (z : p.source.carrier) (hz : z.val ∈ q.source.carrier),
      (q.iso ⟨z.val, hz⟩).val = (p.iso z).val

theorem extends_refl (p : RelativeFactorIntertwiner g h a) : p.Extends p :=
  ⟨Set.Subset.rfl, Set.Subset.rfl, fun _ _ => rfl⟩

theorem Extends.trans {p : RelativeFactorIntertwiner g h a}
    {q : RelativeFactorIntertwiner g h b} {r : RelativeFactorIntertwiner g h c}
    (hrq : r.Extends q) (hqp : q.Extends p) : r.Extends p :=
  ⟨hqp.1.trans hrq.1, hqp.2.1.trans hrq.2.1,
    fun z hz => (hrq.2.2 ⟨z.val, hqp.1 z.property⟩ hz).trans (hqp.2.2 z _)⟩

/-- Restrict only the retained condition; all ground data remain unchanged. -/
def restrict (p : RelativeFactorIntertwiner g h a) (hba : b ≤ a) :
    RelativeFactorIntertwiner g h b where
  source := p.source
  target := p.target
  iso := p.iso
  sourceAction := p.sourceAction
  targetAction := p.targetAction
  source_read := fun j z => GenericRequirement.restrict_relative_cut hba (p.source_read j z)
  target_read := fun j z => GenericRequirement.restrict_relative_cut hba (p.target_read j z)
  intertwines := p.intertwines

theorem restrict_extends (p : RelativeFactorIntertwiner g h a) (hba : b ≤ a) :
    (p.restrict hba).Extends p := ⟨Set.Subset.rfl, Set.Subset.rfl, fun _ _ => rfl⟩

theorem extends_restrict (p : RelativeFactorIntertwiner g h a) (hba : b ≤ a) :
    p.Extends (p.restrict hba) := ⟨Set.Subset.rfl, Set.Subset.rfl, fun _ _ => rfl⟩

noncomputable def symm (p : RelativeFactorIntertwiner g h a) :
    RelativeFactorIntertwiner h g a where
  source := p.target
  target := p.source
  iso := p.iso.symm
  sourceAction := p.targetAction
  targetAction := p.sourceAction
  source_read := p.target_read
  target_read := p.source_read
  intertwines := by
    intro j z
    apply p.iso.injective
    rw [OrderIso.apply_symm_apply, p.intertwines, OrderIso.apply_symm_apply]

theorem Extends.symm {p : RelativeFactorIntertwiner g h a}
    {q : RelativeFactorIntertwiner g h b} (hqp : q.Extends p) :
    q.symm.Extends p.symm := by
  refine ⟨hqp.2.1, hqp.1, ?_⟩
  intro z hz
  let t := p.iso.symm z
  have htq := hqp.1 t.property
  have ht := hqp.2.2 t htq
  have heq : q.iso ⟨t.val, htq⟩ = ⟨z.val, hz⟩ :=
    Subtype.ext (ht.trans (congrArg Subtype.val (p.iso.apply_symm_apply z)))
  have hinv := congrArg q.iso.symm heq
  rw [OrderIso.symm_apply_apply] at hinv
  exact (congrArg Subtype.val hinv).symm

theorem symm_symm_extends (p : RelativeFactorIntertwiner g h a) : p.symm.symm.Extends p :=
  ⟨Set.Subset.rfl, Set.Subset.rfl, fun _ _ => rfl⟩

/-- Enlarge the source to a literal coordinate factor on a positive dense
left refinement, without changing any old intertwiner value. -/
theorem exists_forth [Uncountable I] [Countable J]
    {D : Set (RegularOpens X)} (p : RelativeFactorIntertwiner g h a)
    (hD : DenseOmegaClosed D) (ha : ⊥ < a) (hh : IsLocallyGenericFamily h)
    (s : Set I) (hs : s.Countable) :
    ∃ δ : RegularOpens X, δ ∈ D ∧ ⊥ < δ ∧ δ ≤ a ∧
      ∃ q : RelativeFactorIntertwiner g h δ, ∃ A : Set I,
        A.Countable ∧ s ⊆ A ∧ q.source.carrier = coordinateFactor A ∧ q.Extends p := by
  obtain ⟨δ, hδD, hδ, hδa, A, hA, hsA, hCA, huA, u, w, hgA, hwp, hhA⟩ :=
    exists_relative_generic_forth hD g h hh p.source p.target p.iso p.sourceAction p.targetAction
      a ha p.source_read p.target_read p.intertwines s hs
  let C : PresentedFactor I := ⟨A, hA, OrderIso.refl _⟩
  let B : PresentedFactor I := ⟨A, hA, w⟩
  have hC : C.carrier = coordinateFactor A := by
    ext z
    simp [PresentedFactor.carrier, C]
  let f : C.carrier ≃o B.carrier := C.coordinatePresentation.symm.trans B.coordinatePresentation
  have hf (z : C.carrier) : (f z).val = w z.val := rfl
  let sourceAction (j : J) : C.carrier ≃o C.carrier :=
    C.coordinatePresentation.symm.trans ((u j).trans C.coordinatePresentation)
  let targetAction (j : J) : B.carrier ≃o B.carrier :=
    f.symm.trans ((sourceAction j).trans f)
  let q : RelativeFactorIntertwiner g h δ := {
    source := C
    target := B
    iso := f
    sourceAction := sourceAction
    targetAction := targetAction
    source_read := by
      intro j z
      exact hgA j ⟨z.val, hC ▸ z.property⟩
    target_read := by
      intro j z
      let t := f.symm z
      have hwt : w t.val = z.val := (hf t).symm.trans (congrArg Subtype.val (f.apply_symm_apply z))
      calc
        ProductAlgebra.leftHom δ ⊓ (h j).val (ProductAlgebra.rightHom z.val) =
            ProductAlgebra.leftHom δ ⊓ (h j).val (ProductAlgebra.rightHom (w t.val)) := by rw [hwt]
        _ = ProductAlgebra.leftHom δ ⊓ ProductAlgebra.rightHom
            (w (u j ⟨t.val, hC ▸ t.property⟩).val) := hhA j _
        _ = ProductAlgebra.leftHom δ ⊓ ProductAlgebra.rightHom (targetAction j z).val := rfl
    intertwines := by
      intro j z
      change f (sourceAction j z) = f (sourceAction j (f.symm (f z)))
      rw [OrderIso.symm_apply_apply] }
  have hpsource : p.source.carrier ⊆ C.carrier := by
    rw [hC]
    change p.source.presentation '' coordinateFactor p.source.coordinates ⊆ _
    calc
      _ ⊆ p.source.presentation '' coordinateFactor A := Set.image_mono (fun _ hz => hz.mono hCA)
      _ = _ := huA
  refine ⟨δ, hδD, hδ, hδa, q, A, hA, hsA, hC, hpsource, ?_, ?_⟩
  · intro z hz
    let t := p.iso.symm ⟨z, hz⟩
    refine ⟨t.val, hC ▸ hpsource t.property, ?_⟩
    exact (hwp t).trans (congrArg Subtype.val (p.iso.apply_symm_apply ⟨z, hz⟩))
  · intro z hz
    exact (hf ⟨z.val, hz⟩).trans (hwp z)

/-- Forth and back make both factors contain the requested coordinate
factor. The resulting ground factors may remain presented images. -/
theorem exists_forth_back [Uncountable I] [Countable J]
    {D : Set (RegularOpens X)} (p : RelativeFactorIntertwiner g h a)
    (hD : DenseOmegaClosed D) (ha : ⊥ < a)
    (hg : IsLocallyGenericFamily g) (hh : IsLocallyGenericFamily h)
    (s : Set I) (hs : s.Countable) :
    ∃ δ : RegularOpens X, δ ∈ D ∧ ⊥ < δ ∧ δ ≤ a ∧
      ∃ q : RelativeFactorIntertwiner g h δ,
        q.Extends p ∧ coordinateFactor s ⊆ q.source.carrier ∧
          coordinateFactor s ⊆ q.target.carrier := by
  obtain ⟨ε, _, hε, hεa, q, A, _, hsA, hqA, hqp⟩ := p.exists_forth hD ha hh s hs
  obtain ⟨δ, hδD, hδ, hδε, r, B, _, hsB, hrB, hrq⟩ := q.symm.exists_forth hD hε hg s hs
  refine ⟨δ, hδD, hδ, hδε.trans hεa, r.symm,
    hrq.symm.trans (q.symm_symm_extends.trans hqp), ?_, ?_⟩
  · have hsAsource : coordinateFactor s ⊆ q.source.carrier := by
      rw [hqA]
      exact fun _ hz => hz.mono hsA
    exact hsAsource.trans hrq.2.1
  · change coordinateFactor s ⊆ r.source.carrier
    rw [hrB]
    exact fun _ hz => hz.mono hsB

end RelativeFactorIntertwiner
end Scotts.Cohen
end Mod_Scotts_Cohen_RelativeFactorIntertwiners

section Mod_Scotts_Cohen_DefinabilitySupport
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Relative definability implies countable stabilizer support, locally at
arbitrary conditions. The ccc reduces the actual join of definition witnesses
to a countable family; no uniform choice of one defining formula is assumed. -/

open Fol bSet
open scoped Flypitch

namespace Scotts.Cohen

open Scotts.Forcing

variable {I : Type}

theorem real_fixed_locally (r : bSet (Algebra I)) {Γ : Algebra I}
    (hr : Γ ≤ r ⊆ᴮ omega) (σ : Algebra I ≃o Algebra I) (hΓ : σ Γ = Γ)
    (hbits : ∀ n, σ (nameBits r n) = nameBits r n) : Γ ≤ mapName σ r =ᴮ r := by
  have he := eq_realName_of_subset_omega hr
  have hm : Γ ≤ mapName σ r =ᴮ mapName σ (realName (nameBits r)) := by
    rw [mapName_bv_eq, ← hΓ]
    exact σ.monotone he
  rw [mapName_realName, show (fun n => σ (nameBits r n)) = nameBits r from funext hbits] at hm
  exact bv_trans hm (bv_symm he)

/-- The complete data of one actual relative definition. The large index type
is used only to take a Boolean supremum; ccc extraction handles its universe. -/
def DefinitionWitness (I : Type) :=
  Σ _r : bSet (Algebra I), Σ n : ℕ,
    DVec PSet n × bounded_formula L_ZFC (n + 2)

noncomputable def DefinitionWitness.value (d : DefinitionWitness I) (x : bSet (Algebra I)) :
    Algebra I :=
  (d.1 ⊆ᴮ omega) ⊓ GroundStructure.pureUniqueDefinitionValue d.2.2.2
    (.cons d.1 (d.2.2.1.map check)) x

theorem definable_eq_witness_join (x : bSet (Algebra I)) :
    GroundRealHereditary.definable x = ⨆ d : DefinitionWitness I, d.value x := by
  simp only [GroundRealHereditary.definable, GroundStructure.pureGroundRealValue,
    DefinitionWitness, DefinitionWitness.value, inf_iSup_eq, iSup_sigma, iSup_prod]

theorem DefinitionWitness.fixed (d : DefinitionWitness I) (x : bSet (Algebra I))
    (σ : Algebra I ≃o Algebra I) (hΓ : σ (d.value x) = d.value x)
    (hbits : ∀ n, σ (nameBits d.1 n) = nameBits d.1 n) :
    d.value x ≤ mapName σ x =ᴮ x := by
  apply Expanded.uniquely_defined_fixed_of_forced_parameters σ d.2.2.2
    (.cons d.1 (d.2.2.1.map check)) x hΓ _ inf_le_right
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact real_fixed_locally d.1 inf_le_left σ hΓ hbits
  · change d.value x ≤ mapName σ ((d.2.2.1.map check).nth j.val j.isLt) =ᴮ
      (d.2.2.1.map check).nth j.val j.isLt
    rw [DVec.map_nth, mapName_check]
    exact bv_refl

theorem definable_has_countable_support (x : bSet (Algebra I)) {Γ : Algebra I}
    (hx : Γ ≤ GroundRealHereditary.definable x) :
    ∃ s : Set I, s.Countable ∧ ∀ σ : Algebra I ≃o Algebra I,
      (∀ c : coordinateFactor s, σ c.val = c.val) →
        σ Γ = Γ ∧ Γ ≤ mapName σ x =ᴮ x := by
  classical
  obtain ⟨D, hDc, hD⟩ := exists_countable_iSup_eq (ccc I)
    (fun d : DefinitionWitness I => d.value x)
  choose s hs hsupport using fun d : DefinitionWitness I => exists_countable_support (d.value x)
  choose t ht hbits using fun d : DefinitionWitness I => exists_countable_nameBits_support d.1
  obtain ⟨g, hgc, hg⟩ := exists_countable_support Γ
  let S : Set I := g ∪ ⋃ d ∈ D, s d ∪ t d
  have hSc : S.Countable := hgc.union (hDc.biUnion fun d _ => (hs d).union (ht d))
  refine ⟨S, hSc, ?_⟩
  intro σ hσ
  have hΓ : σ Γ = Γ := hσ ⟨Γ, hg.mono Set.subset_union_left⟩
  refine ⟨hΓ, ?_⟩
  have hfix : ∀ d ∈ D, d.value x ≤ mapName σ x =ᴮ x := by
    intro d hd
    have hsub : s d ∪ t d ⊆ S := fun _ hi => Or.inr
      (Set.mem_iUnion.mpr ⟨d, Set.mem_iUnion.mpr ⟨hd, hi⟩⟩)
    apply DefinitionWitness.fixed d x σ
    · exact hσ ⟨d.value x, (hsupport d).mono (Set.Subset.trans Set.subset_union_left hsub)⟩
    · intro n
      exact hσ ⟨nameBits d.1 n, (hbits d n).mono (Set.Subset.trans Set.subset_union_right hsub)⟩
  apply hx.trans
  rw [definable_eq_witness_join, ← hD]
  exact iSup_le fun d => iSup_le (hfix d)

/-- A local fixed name is extended by the empty set outside the condition.
Including the condition in the support turns this into genuine top invariance. -/
theorem factor_invariant_locally_definable (s : Set I) (hs : s.Countable)
    (x : bSet (Algebra I)) {Γ : Algebra I}
    (hx : ∀ σ : Algebra I ≃o Algebra I,
      (∀ c : coordinateFactor s, σ c.val = c.val) →
        σ Γ = Γ ∧ Γ ≤ mapName σ x =ᴮ x) :
    Γ ≤ GroundRealHereditary.definable x := by
  let K := two_term_mixture Γ Γᶜ inf_compl_eq_bot x (∅ : bSet (Algebra I))
  obtain ⟨hKx, hK0⟩ := mixing_lemma_two_term Γ Γᶜ inf_compl_eq_bot x (∅ : bSet (Algebra I))
  have hK : (⊤ : Algebra I) ≤ GroundRealHereditary.definable K := by
    apply factor_invariant_definable s hs K
    intro σ hσ
    obtain ⟨hΓ, hxx⟩ := hx σ hσ
    have hm : Γ ≤ mapName σ K =ᴮ mapName σ x := by
      rw [mapName_bv_eq, ← hΓ]
      exact σ.monotone hKx
    have hm0 : Γᶜ ≤ mapName σ K =ᴮ (∅ : bSet (Algebra I)) := by
      rw [← Expanded.mapName_empty σ, mapName_bv_eq]
      have hΓc : σ Γᶜ = Γᶜ := by rw [map_compl', hΓ]
      rw [← hΓc]
      exact σ.monotone hK0
    rw [← sup_compl_eq_top (x := Γ)]
    exact sup_le (bv_trans hm (bv_trans hxx (bv_symm hKx)))
      (bv_trans hm0 (bv_symm hK0))
  exact (le_inf hKx (le_top.trans hK)).trans
    (GroundRealHereditary.definable_ext K x)

theorem definable_iff_countable_support (x : bSet (Algebra I)) {Γ : Algebra I} :
    (Γ ≤ GroundRealHereditary.definable x) ↔
    ∃ s : Set I, s.Countable ∧ ∀ σ : Algebra I ≃o Algebra I,
      (∀ c : coordinateFactor s, σ c.val = c.val) →
        σ Γ = Γ ∧ Γ ≤ mapName σ x =ᴮ x :=
  ⟨definable_has_countable_support x, fun ⟨s, hs, hx⟩ => factor_invariant_locally_definable s hs x hx⟩

end Scotts.Cohen
end Mod_Scotts_Cohen_DefinabilitySupport

section Mod_Scotts_Cohen_CollapseCohenCatalogueBounds
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Internal bounds for ground-indexed catalogues in collapse times Cohen

An arbitrary product-name family with at most ground-continuum many indices
internally injects into checked ground omega-one. The proof lifts an actual
injection graph from the collapse factor, using only bounded function facts.
The final real bound uses the separate proved closed-by-CCC localization
theorem to obtain a cover by lifted ground Cohen real names.
-/

open bSet Lattice collapse_algebra
open scoped Flypitch

namespace Scotts.Cohen.CollapseCohenCatalogueBounds

open Scotts.Forcing Scotts.Forcing.HomomorphismFunctions
open CollapsedRequirementSchedule

variable {α I : Type}

private theorem injectionGraph_ext {β : Type} [NontrivialCompleteBooleanAlgebra β]
    (A B : bSet β) : B_ext (fun f => is_injective_function A B f) := by
  apply B_ext_inf B_ext_is_function_right
  exact B_ext_iInf (h := fun _ => B_ext_iInf (h := fun _ =>
    B_ext_iInf (h := fun _ => B_ext_iInf (h := fun _ =>
      B_ext_imp (h₁ := B_ext_inf (B_ext_inf B_ext_mem_right B_ext_mem_right) B_ext_const)
        (h₂ := B_ext_const)))))

theorem collapse_catalogue_injects_ground_aleph_one
    (hα : Cardinal.mk α ≤ Cardinal.continuum) :
    (⊤ : 𝔹_collapse.{0}) ≤ injects_into (check (catalogue hα))
      (check (PSet.card_ex (Cardinal.aleph 1))) := by
  have hupper : (⊤ : 𝔹_collapse.{0}) ≤
      larger_than (check (PSet.card_ex (Cardinal.aleph 1))) (bv_powerset omega) := by
    simpa only [compl_compl] using
      (aleph_one_not_lt_powerset_omega (Γ := (⊤ : 𝔹_collapse.{0})))
  exact injects_into_trans (injects_into_of_subset (catalogue_subset_internal_reals hα))
    (InternalCH.reals_inject_ground_aleph_one_of_upper_bound hupper)

/-- Lift one actual named injection, not an unrestricted existential truth
value. Its function and injectivity predicates have proved bounded covariance. -/
theorem exists_product_catalogue_injection
    (hα : Cardinal.mk α ≤ Cardinal.continuum) :
    ∃ f : bSet (CollapseCohen.Algebra I),
      (⊤ : CollapseCohen.Algebra I) ≤ is_injective_function
        (check (catalogue hα)) (check (PSet.card_ex (Cardinal.aleph 1))) f := by
  obtain ⟨f, hf⟩ := exists_convert
    (injection_into_of_injects_into (collapse_catalogue_injects_ground_aleph_one hα))
    (injectionGraph_ext _ _)
  refine ⟨homName (CollapseCohen.collapseEmbedding I) f, ?_⟩
  have hh := OrderHomClass.monotone (CollapseCohen.collapseEmbedding I) hf
  simpa only [map_top, ← homName_is_injective_function, homName_check] using hh

theorem product_catalogue_injects_ground_aleph_one
    (hα : Cardinal.mk α ≤ Cardinal.continuum) :
    (⊤ : CollapseCohen.Algebra I) ≤ injects_into (check (catalogue hα))
      (check (PSet.card_ex (Cardinal.aleph 1))) := by
  obtain ⟨f, hf⟩ := exists_product_catalogue_injection (I := I) hα
  exact injects_into_of_injection_into (le_iSup_of_le f hf)

/-- Values may be arbitrary mixed product names; the ground index bound alone
suffices. The index type may be empty. -/
theorem family_injects_ground_aleph_one
    (hα : Cardinal.mk α ≤ Cardinal.continuum)
    (v : α → bSet (CollapseCohen.Algebra I)) :
    (⊤ : CollapseCohen.Algebra I) ≤ injects_into (familyName v)
      (check (PSet.card_ex (Cardinal.aleph 1))) := by
  have hlabel : (⊤ : CollapseCohen.Algebra I) ≤ injects_into (familyName v)
      (check (catalogue hα)) :=
    FamilyInjections.family_injects_check (catalogue hα)
      (fun i j hij => (code_equiv_iff hα i j).mp hij) v
  exact injects_into_trans hlabel (product_catalogue_injects_ground_aleph_one hα)

/-- In particular, all families indexed by ground Cohen real names have the
required internal upper bound, without assuming ground CH. -/
theorem sequence_family_injects_ground_aleph_one [Infinite I]
    (hI : Cardinal.mk I ≤ Cardinal.continuum)
    (v : (ℕ → Scotts.Cohen.Algebra I) → bSet (CollapseCohen.Algebra I)) :
    (⊤ : CollapseCohen.Algebra I) ≤ injects_into (familyName v)
      (check (PSet.card_ex (Cardinal.aleph 1))) :=
  family_injects_ground_aleph_one
    (sequence_cardinal_le_continuum (algebra_cardinal_le_continuum hI)) v

/-- This last step deliberately retains the real-cover hypothesis. Its proof
is a separate product-localization theorem. -/
theorem reals_inject_ground_aleph_one_of_cover
    (hα : Cardinal.mk α ≤ Cardinal.continuum)
    (v : α → bSet (CollapseCohen.Algebra I))
    (hcover : (⊤ : CollapseCohen.Algebra I) ≤ bv_powerset omega ⊆ᴮ familyName v) :
    (⊤ : CollapseCohen.Algebra I) ≤ injects_into (bv_powerset omega)
      (check (PSet.card_ex (Cardinal.aleph 1))) :=
  injects_into_trans (injects_into_of_subset hcover) (family_injects_ground_aleph_one hα v)

local instance collapseTopology :
    TopologicalSpace (CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals) :=
  Flypitch.collapseSpace CollapseCohen.GroundOmegaOne CollapseCohen.GroundReals

/-- Actual closed-by-CCC localization discharges the real-cover premise. -/
theorem reals_subset_lifted_catalogue :
    (⊤ : CollapseCohen.Algebra I) ≤ bv_powerset omega ⊆ᴮ
      familyName (fun b : ℕ → Scotts.Cohen.Algebra I =>
        homName (CollapseCohen.cohenEmbedding I) (realName b)) := by
  exact ProductRealLocalization.reals_subset_lifted_catalogue
    (X := CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals) (Y := Set I)
    Flypitch.principalOpens_denseOmegaClosed (Scotts.Cohen.ccc I)

/-- The full internal product-real upper bound, with the catalogue cover proved
and no native CH or cardinal bound on the product algebra. -/
theorem reals_inject_ground_aleph_one [Infinite I]
    (hI : Cardinal.mk I ≤ Cardinal.continuum) :
    (⊤ : CollapseCohen.Algebra I) ≤ injects_into (bv_powerset omega)
      (check (PSet.card_ex (Cardinal.aleph 1))) :=
  reals_inject_ground_aleph_one_of_cover
    (sequence_cardinal_le_continuum (algebra_cardinal_le_continuum hI))
    (fun b => homName (CollapseCohen.cohenEmbedding I) (realName b))
    reals_subset_lifted_catalogue

end Scotts.Cohen.CollapseCohenCatalogueBounds
end Mod_Scotts_Cohen_CollapseCohenCatalogueBounds

section Mod_Scotts_Cohen_CollapsedCataloguePartitions
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Boolean label partitions from the actual collapsed catalogue schedule.
Every ordinal row selects exactly one ground label, and every label has full
coverage across the ordinal rows. No external enumeration of the catalogue
by ground omega-one is inferred. -/

open bSet Lattice collapse_algebra
open scoped Flypitch

namespace Scotts.Cohen.CollapsedCataloguePartitions

open CollapsedRequirementSchedule Scotts.Forcing.Enumeration

variable {C β : Type} [NontrivialCompleteBooleanAlgebra β]

noncomputable def labelValue (hC : Cardinal.mk C ≤ Cardinal.continuum)
    (D : PSet) (schedule : bSet β)
    (hf : (⊤ : β) ≤ is_function (check D) (check (catalogue hC)) schedule)
    (i : D.Type) (c : C) : β :=
  checkEnumeration D (check (catalogue hC)) schedule hf i =ᴮ check (code hC c)

/-- Distinct checked labels cannot be simultaneous values of a scheduled name. -/
theorem row_disjoint (hC : Cardinal.mk C ≤ Cardinal.continuum)
    (D : PSet) (schedule : bSet β)
    (hf : (⊤ : β) ≤ is_function (check D) (check (catalogue hC)) schedule)
    (i : D.Type) : Pairwise (fun c d =>
      Disjoint (labelValue hC D schedule hf i c) (labelValue hC D schedule hf i d)) := by
  intro c d hcd
  apply disjoint_iff.mpr
  apply bot_unique
  have h := bv_trans (bv_symm (show labelValue hC D schedule hf i c ⊓
      labelValue hC D schedule hf i d ≤ labelValue hC D schedule hf i c from inf_le_left))
    (show labelValue hC D schedule hf i c ⊓ labelValue hC D schedule hf i d ≤
      labelValue hC D schedule hf i d from inf_le_right)
  exact h.trans_eq (check_code_distinct hC hcd)

/-- Totality gives a partition of unity in each ordinal row. -/
theorem row_cover (hC : Cardinal.mk C ≤ Cardinal.continuum)
    (D : PSet) (schedule : bSet β)
    (hf : (⊤ : β) ≤ is_function (check D) (check (catalogue hC)) schedule)
    (i : D.Type) : (⨆ c, labelValue hC D schedule hf i c) = ⊤ := by
  apply top_unique
  have h := checkEnumeration_mem D (check (catalogue hC)) schedule hf i
  simpa only [labelValue, catalogue, mem_unfold, check, bSet.bval, bSet.func,
    bSet.type, top_inf_eq] using h

/-- Surjectivity gives full coverage of each label across ordinal rows. -/
theorem column_cover (hC : Cardinal.mk C ≤ Cardinal.continuum)
    (D : PSet) (schedule : bSet β)
    (hf : (⊤ : β) ≤ is_function (check D) (check (catalogue hC)) schedule)
    (hs : (⊤ : β) ≤ is_surj (check D) (check (catalogue hC)) schedule)
    (c : C) : (⨆ i, labelValue hC D schedule hf i c) = ⊤ := by
  apply top_unique
  apply (scheduled_values_cover hC D schedule hf hs c).trans
  apply iSup_mono
  intro i
  exact bv_symm le_rfl

/-- A ground catalogue of size at most the ground continuum has genuine
Boolean label partitions indexed by checked ground omega-one in the collapse.
The entries are collapse Boolean values, rather than globally chosen labels. -/
theorem exists_partitions [Nonempty C] (hC : Cardinal.mk C ≤ Cardinal.continuum) :
    ∃ q : CollapseCohen.GroundOmegaOne → C → 𝔹_collapse.{0},
      (∀ i, Pairwise (fun c d => Disjoint (q i c) (q i d))) ∧
      (∀ i, (⨆ c, q i c) = ⊤) ∧ (∀ c, (⨆ i, q i c) = ⊤) := by
  obtain ⟨schedule, hs⟩ := exists_schedule hC
  let hf := hs.trans inf_le_left
  refine ⟨labelValue hC (PSet.card_ex (Cardinal.aleph 1)) schedule hf,
    row_disjoint hC _ schedule hf, row_cover hC _ schedule hf, ?_⟩
  exact column_cover hC _ schedule hf (hs.trans inf_le_right)

end Scotts.Cohen.CollapsedCataloguePartitions
end Mod_Scotts_Cohen_CollapsedCataloguePartitions

section Mod_Scotts_Cohen_ProductCoordinateFactors
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Complete coordinate embeddings with the left factor retained

Projection of the right coordinates is continuous, open, and onto. Its
product with the identity therefore induces an injective complete Boolean
homomorphism of actual regular-open product algebras. Inclusions of coordinate
sets give compatible complete embeddings between these product bases.
-/

namespace Scotts.Cohen.ProductCoordinateFactors

open Set Flypitch Flypitch.RegularOpens Scotts.Forcing ProductAlgebra

universe u v
variable {I : Type u} {X : Type v} [TopologicalSpace X]

noncomputable def projection (S : Set I) : X × Set I → X × Set S :=
  Prod.map id (coordinateProjection S)

theorem projection_continuous (S : Set I) : Continuous (projection (X := X) S) :=
  continuous_id.prodMap (coordinateProjection_continuous S)

theorem projection_open (S : Set I) : IsOpenMap (projection (X := X) S) :=
  IsOpenMap.id.prodMap (coordinateProjection_open S)

omit [TopologicalSpace X] in
theorem projection_surjective (S : Set I) : Function.Surjective (projection (X := X) S) := by
  rintro ⟨x, y⟩
  obtain ⟨z, hz⟩ := coordinateProjection_surjective S y
  exact ⟨(x, z), Prod.ext rfl hz⟩

noncomputable def embedding (S : Set I) :
    CompleteLatticeHom (ProductAlgebra.Algebra X (Set S)) (ProductAlgebra.Algebra X (Set I)) :=
  openPreimageHom (projection S) (projection_continuous S) (projection_open S)

@[simp] theorem embedding_val (S : Set I) (b : ProductAlgebra.Algebra X (Set S)) :
    (embedding S b).val = projection S ⁻¹' b.val := rfl

theorem embedding_injective (S : Set I) : Function.Injective (embedding (X := X) S) :=
  openPreimageHom_injective _ _ _ (projection_surjective S)

@[simp] theorem embedding_compl (S : Set I) (b : ProductAlgebra.Algebra X (Set S)) :
    embedding S bᶜ = (embedding S b)ᶜ :=
  openPreimage_compl (projection S) (projection_continuous S) (projection_open S) b

@[simp] theorem embedding_leftHom (S : Set I) (a : RegularOpens X) :
    embedding S (leftHom a) = leftHom a := by
  apply Subtype.ext
  rfl

@[simp] theorem embedding_rightHom (S : Set I) (b : Scotts.Cohen.Algebra S) :
    embedding (X := X) S (rightHom b) = rightHom (coordinateHom S b) := by
  apply Subtype.ext
  rfl

@[simp] theorem embedding_rectangle (S : Set I) (a : RegularOpens X)
    (b : Scotts.Cohen.Algebra S) :
    embedding S (rectangle a b) = rectangle a (coordinateHom S b) := by
  rw [rectangle, map_inf, embedding_leftHom, embedding_rightHom]
  rfl

/-- The set of coordinates of `T` that lie in `S` is actually equivalent
to `S`; no isomorphism of Boolean completions is assumed. -/
def subsetEquiv {S T : Set I} (hST : S ⊆ T) : S ≃ {i : T // i.val ∈ S} where
  toFun i := ⟨⟨i.val, hST i.property⟩, i.property⟩
  invFun i := ⟨i.val.val, i.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

def restriction {S T : Set I} (hST : S ⊆ T) (x : Set T) : Set S :=
  fun i => x ⟨i.val, hST i.property⟩

private theorem restriction_eq_projection {S T : Set I} (hST : S ⊆ T) :
    restriction hST = (coordinateReindexHomeomorph (subsetEquiv hST)) ∘
      coordinateProjection {i : T | i.val ∈ S} := rfl

theorem restriction_continuous {S T : Set I} (hST : S ⊆ T) :
    Continuous (restriction hST) := by
  rw [restriction_eq_projection]
  exact (coordinateReindexHomeomorph (subsetEquiv hST)).continuous.comp
    (coordinateProjection_continuous _)

theorem restriction_open {S T : Set I} (hST : S ⊆ T) : IsOpenMap (restriction hST) := by
  rw [restriction_eq_projection]
  exact (coordinateReindexHomeomorph (subsetEquiv hST)).isOpenMap.comp
    (coordinateProjection_open _)

theorem restriction_surjective {S T : Set I} (hST : S ⊆ T) :
    Function.Surjective (restriction hST) := by
  rw [restriction_eq_projection]
  exact (coordinateReindexHomeomorph (subsetEquiv hST)).surjective.comp
    (coordinateProjection_surjective _)

noncomputable def restrictionHom {S T : Set I} (hST : S ⊆ T) :
    CompleteLatticeHom (Scotts.Cohen.Algebra S) (Scotts.Cohen.Algebra T) :=
  openPreimageHom (restriction hST) (restriction_continuous hST) (restriction_open hST)

theorem restrictionHom_injective {S T : Set I} (hST : S ⊆ T) :
    Function.Injective (restrictionHom hST) :=
  openPreimageHom_injective _ _ _ (restriction_surjective hST)

theorem coordinateHom_comp_restrictionHom {S T : Set I} (hST : S ⊆ T) :
    (coordinateHom T).comp (restrictionHom hST) = coordinateHom S := by
  apply CompleteLatticeHom.ext
  intro b
  apply Subtype.ext
  rfl

def inclusionProjection {S T : Set I} (hST : S ⊆ T) : X × Set T → X × Set S :=
  Prod.map id (restriction hST)

theorem inclusionProjection_continuous {S T : Set I} (hST : S ⊆ T) :
    Continuous (inclusionProjection (X := X) hST) :=
  continuous_id.prodMap (restriction_continuous hST)

theorem inclusionProjection_open {S T : Set I} (hST : S ⊆ T) :
    IsOpenMap (inclusionProjection (X := X) hST) :=
  IsOpenMap.id.prodMap (restriction_open hST)

omit [TopologicalSpace X] in
theorem inclusionProjection_surjective {S T : Set I} (hST : S ⊆ T) :
    Function.Surjective (inclusionProjection (X := X) hST) := by
  rintro ⟨x, y⟩
  obtain ⟨z, hz⟩ := restriction_surjective hST y
  exact ⟨(x, z), Prod.ext rfl hz⟩

noncomputable def inclusion {S T : Set I} (hST : S ⊆ T) :
    CompleteLatticeHom (ProductAlgebra.Algebra X (Set S)) (ProductAlgebra.Algebra X (Set T)) :=
  openPreimageHom (inclusionProjection hST)
    (inclusionProjection_continuous hST) (inclusionProjection_open hST)

theorem inclusion_injective {S T : Set I} (hST : S ⊆ T) :
    Function.Injective (inclusion (X := X) hST) :=
  openPreimageHom_injective _ _ _ (inclusionProjection_surjective hST)

@[simp] theorem inclusion_leftHom {S T : Set I} (hST : S ⊆ T) (a : RegularOpens X) :
    inclusion hST (leftHom a) = leftHom a := by
  apply Subtype.ext
  rfl

@[simp] theorem inclusion_rightHom {S T : Set I} (hST : S ⊆ T) (b : Scotts.Cohen.Algebra S) :
    inclusion (X := X) hST (rightHom b) = rightHom (restrictionHom hST b) := by
  apply Subtype.ext
  rfl

theorem embedding_comp_inclusion {S T : Set I} (hST : S ⊆ T) :
    (embedding (X := X) T).comp (inclusion hST) = embedding S := by
  apply CompleteLatticeHom.ext
  intro b
  apply Subtype.ext
  rfl

theorem inclusion_refl (S : Set I) :
    inclusion (X := X) (Set.Subset.refl S) = CompleteLatticeHom.id _ := by
  apply CompleteLatticeHom.ext
  intro b
  apply Subtype.ext
  rfl

theorem inclusion_comp {S T U : Set I} (hST : S ⊆ T) (hTU : T ⊆ U) :
    (inclusion (X := X) hTU).comp (inclusion hST) = inclusion (hST.trans hTU) := by
  apply CompleteLatticeHom.ext
  intro b
  apply Subtype.ext
  rfl

theorem range_embedding_mono {S T : Set I} (hST : S ⊆ T) :
    Set.range (embedding (X := X) S) ⊆ Set.range (embedding (X := X) T) := by
  rintro _ ⟨b, rfl⟩
  refine ⟨inclusion hST b, ?_⟩
  exact DFunLike.congr_fun (embedding_comp_inclusion (X := X) hST) b

section Collapse

variable {I : Type}

local instance productCoordinateCollapseTopology :
    TopologicalSpace (CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals) :=
  Flypitch.collapseSpace CollapseCohen.GroundOmegaOne CollapseCohen.GroundReals

noncomputable def collapseCoordinateEmbedding (S : Set I) :
    CompleteLatticeHom (CollapseCohen.Algebra S) (CollapseCohen.Algebra I) :=
  embedding S

theorem collapseCoordinateEmbedding_injective (S : Set I) :
    Function.Injective (collapseCoordinateEmbedding S) := embedding_injective S

@[simp] theorem collapseCoordinateEmbedding_collapse (S : Set I) (a : collapse_algebra.𝔹_collapse) :
    collapseCoordinateEmbedding S (CollapseCohen.collapseEmbedding S a) =
      CollapseCohen.collapseEmbedding I a := embedding_leftHom S a

@[simp] theorem collapseCoordinateEmbedding_cohen (S : Set I) (b : Scotts.Cohen.Algebra S) :
    collapseCoordinateEmbedding S (CollapseCohen.cohenEmbedding S b) =
      CollapseCohen.cohenEmbedding I (coordinateHom S b) := embedding_rightHom S b

end Collapse

end Scotts.Cohen.ProductCoordinateFactors
end Mod_Scotts_Cohen_ProductCoordinateFactors

section Mod_Scotts_Cohen_ProductSupportDefinitions
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Literal definitions from a supported product generic

The supporting ground Boolean family contains the entire lifted collapse
algebra and the specified lifted Cohen factor. Its canonical restricted
generic is an actual set name. Invariance under the full relative fixer of
the right factor gives a pure first-order definition from this parameter and
finitely many ground sets, locally on the retained collapse condition.

The filter parameter is not asserted to be a real. Coding it from the left
generic and one right-factor real is a separate parameter-reduction step.
-/

open Fol bSet collapse_algebra
open scoped Flypitch

namespace Scotts.Cohen.ProductSupportDefinitions

open Scotts.Forcing ProductRelativeAutomorphisms ProductRelativeOrbit GroundStructure

variable {I : Type}

local instance productSupportDefinitionsTopology :
    TopologicalSpace (CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals) :=
  Flypitch.collapseSpace CollapseCohen.GroundOmegaOne CollapseCohen.GroundReals

def supportFamily (S : Set I) : Set (CollapseCohen.Algebra I) :=
  Set.range (CollapseCohen.collapseEmbedding I) ∪
    Set.range (fun b : coordinateFactor S => CollapseCohen.cohenEmbedding I b.val)

noncomputable def supportFilter (S : Set I) : bSet (CollapseCohen.Algebra I) :=
  .mk (supportFamily S) (fun b => check (coefficientCode b.val)) Subtype.val

theorem coefficient_mem_supportFilter (S : Set I) (b : supportFamily S) :
    check (coefficientCode b.val) ∈ᴮ supportFilter S = b.val := by
  classical
  change (⨆ c : supportFamily S, c.val ⊓
    ((check (coefficientCode b.val) : bSet (CollapseCohen.Algebra I)) =ᴮ
      check (coefficientCode c.val))) = b.val
  apply le_antisymm
  · apply iSup_le
    intro c
    by_cases hbc : b.val = c.val
    · rw [← hbc]
      exact inf_le_left
    · rw [check_bv_eq_bot_of_not_equiv (coefficientCode_equiv.not.mpr hbc), inf_bot_eq]
      exact bot_le
  · apply le_iSup_of_le b
    rw [bv_eq_refl, inf_top_eq]

theorem collapse_mem_supportFilter (S : Set I) (b : 𝔹_collapse.{0}) :
    check (coefficientCode (CollapseCohen.collapseEmbedding I b)) ∈ᴮ supportFilter S =
      CollapseCohen.collapseEmbedding I b :=
  coefficient_mem_supportFilter S ⟨_, Or.inl ⟨b, rfl⟩⟩

theorem cohen_mem_supportFilter (S : Set I) (b : coordinateFactor S) :
    check (coefficientCode (CollapseCohen.cohenEmbedding I b.val)) ∈ᴮ supportFilter S =
      CollapseCohen.cohenEmbedding I b.val :=
  coefficient_mem_supportFilter S ⟨_, Or.inr ⟨b, rfl⟩⟩

/-- Fixing this ground family is exactly fixing the left factor and the
specified lifted right factor, with no restriction to ground lifts. -/
theorem fixes_supportFamily_iff (S : Set I)
    (σ : CollapseCohen.Algebra I ≃o CollapseCohen.Algebra I) :
    (∀ b : supportFamily S, σ b.val = b.val) ↔
      (∀ b, σ (CollapseCohen.collapseEmbedding I b) = CollapseCohen.collapseEmbedding I b) ∧
      ∀ b : coordinateFactor S,
        σ (CollapseCohen.cohenEmbedding I b.val) = CollapseCohen.cohenEmbedding I b.val := by
  constructor
  · intro h
    exact ⟨fun b => h ⟨_, Or.inl ⟨b, rfl⟩⟩, fun b => h ⟨_, Or.inr ⟨b, rfl⟩⟩⟩
  · rintro ⟨hleft, hright⟩ ⟨b, hb⟩
    rcases hb with ⟨c, rfl⟩ | ⟨c, rfl⟩
    · exact hleft c
    · exact hright c

theorem mapName_supportFilter (S : Set I)
    (σ : fixer (CollapseCohen.collapseEmbedding I))
    (hσ : ∀ b : coordinateFactor S,
      σ.val (CollapseCohen.cohenEmbedding I b.val) = CollapseCohen.cohenEmbedding I b.val) :
    mapName σ.val (supportFilter S) = supportFilter S := by
  have hfix := (fixes_supportFamily_iff S σ.val).mpr ⟨σ.property, hσ⟩
  unfold supportFilter
  simp only [mapName_mk, mapName_check, hfix]

/-- The globally invariant case uses the existing literal same-extension
definition, with its explicit six ground parameters. -/
theorem supported_relativeFormula_value (S : Set I) (x : bSet (CollapseCohen.Algebra I))
    (hx : ∀ σ : fixer (CollapseCohen.collapseEmbedding I),
      (∀ b : coordinateFactor S,
        σ.val (CollapseCohen.cohenEmbedding I b.val) = CollapseCohen.cohenEmbedding I b.val) →
        (⊤ : CollapseCohen.Algebra I) ≤ mapName σ.val x =ᴮ x)
    (y : bSet (CollapseCohen.Algebra I)) :
    GroundStructure.realize RelativeInvariantDefinition.relativeFormula
      (.cons y (.cons (supportFilter S)
        ((RelativeInvariantDefinition.groundParameters (supportFamily S) x).map check))) =
      y =ᴮ x := by
  apply RelativeInvariantDefinition.relativeFormula_value (supportFamily S) (supportFilter S) x
    (coefficient_mem_supportFilter S)
  intro σ hσ
  obtain ⟨hl, hr⟩ := (fixes_supportFamily_iff S σ).mp hσ
  exact hx ⟨σ, hl⟩ hr

theorem supported_pureGroundRealValue (S : Set I) (x : bSet (CollapseCohen.Algebra I))
    (hx : ∀ σ : fixer (CollapseCohen.collapseEmbedding I),
      (∀ b : coordinateFactor S,
        σ.val (CollapseCohen.cohenEmbedding I b.val) = CollapseCohen.cohenEmbedding I b.val) →
        (⊤ : CollapseCohen.Algebra I) ≤ mapName σ.val x =ᴮ x) :
    (⊤ : CollapseCohen.Algebra I) ≤ pureGroundRealValue (supportFilter S) x := by
  apply RelativeInvariantDefinition.relative_invariant_pureGroundRealValue
    (supportFamily S) (supportFilter S) x (coefficient_mem_supportFilter S)
  intro σ hσ
  obtain ⟨hl, hr⟩ := (fixes_supportFamily_iff S σ).mp hσ
  exact hx ⟨σ, hl⟩ hr

/-- Local relative support yields an actual pure definition from the
supported filter. The retained left condition is fixed automatically. -/
theorem local_support_pureGroundRealValue (S : Set I)
    (x : bSet (CollapseCohen.Algebra I)) (d : 𝔹_collapse.{0})
    (hx : ∀ σ : fixer (CollapseCohen.collapseEmbedding I),
      (∀ b : coordinateFactor S,
        σ.val (CollapseCohen.cohenEmbedding I b.val) = CollapseCohen.cohenEmbedding I b.val) →
        d ≤ orbitEq (CollapseCohen.collapseEmbedding I) x σ 1) :
    CollapseCohen.collapseEmbedding I d ≤ pureGroundRealValue (supportFilter S) x := by
  let Γ := CollapseCohen.collapseEmbedding I d
  let K := two_term_mixture Γ Γᶜ inf_compl_eq_bot x (∅ : bSet (CollapseCohen.Algebra I))
  obtain ⟨hKx, hK0⟩ := mixing_lemma_two_term Γ Γᶜ inf_compl_eq_bot x
    (∅ : bSet (CollapseCohen.Algebra I))
  have hKdef : (⊤ : CollapseCohen.Algebra I) ≤ pureGroundRealValue (supportFilter S) K := by
    apply supported_pureGroundRealValue S K
    intro σ hσ
    have hΓ : σ.val Γ = Γ := σ.property d
    have hxx : Γ ≤ mapName σ.val x =ᴮ x := by
      have hh := (le_orbitEq_iff (CollapseCohen.collapseEmbedding I) x σ 1 d).mp (hx σ hσ)
      change Γ ≤ mapName σ.val x =ᴮ mapName (OrderIso.refl _) x at hh
      simpa only [mapName_refl] using hh
    have hm : Γ ≤ mapName σ.val K =ᴮ mapName σ.val x := by
      rw [mapName_bv_eq, ← hΓ]
      exact σ.val.monotone hKx
    have hm0 : Γᶜ ≤ mapName σ.val K =ᴮ (∅ : bSet (CollapseCohen.Algebra I)) := by
      rw [← Expanded.mapName_empty σ.val, mapName_bv_eq]
      have hΓc : σ.val Γᶜ = Γᶜ := by rw [map_compl', hΓ]
      rw [← hΓc]
      exact σ.val.monotone hK0
    rw [← sup_compl_eq_top (x := Γ)]
    exact sup_le (bv_trans hm (bv_trans hxx (bv_symm hKx)))
      (bv_trans hm0 (bv_symm hK0))
  exact (le_inf hKx (le_top.trans hKdef)).trans
    (pureGroundRealValue_ext (supportFilter S) K x)

end Scotts.Cohen.ProductSupportDefinitions
end Mod_Scotts_Cohen_ProductSupportDefinitions

section Mod_Scotts_Cohen_CollapsedOmegaOneSchedule
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Actual collapse-valued tasks indexed by ground omega-one

Reindex the values of an internal surjection by the well-ordered ground type
`OmegaOne`. Every value is a catalogue member, and the equality values for every
ground task cover top. This is not a native ground enumeration of the tasks.
Countability instances for proper prefixes are introduced only locally.
-/

open bSet Lattice collapse_algebra
open scoped Flypitch

namespace Scotts.Cohen.CollapsedOmegaOneSchedule

open CollapsedRequirementSchedule CollapsedRequirementPrefixes
open Scotts.Forcing.Enumeration

variable {α : Type}

theorem omegaOneIndex_bijective : Function.Bijective omegaOneIndex :=
  cast_bijective (PSet.ordinalMk_type
    (η := (Cardinal.aleph 1 : Cardinal.{0}).ord)).symm

theorem omegaOneIndex_surjective : Function.Surjective omegaOneIndex :=
  omegaOneIndex_bijective.surjective

/-- The value of the actual schedule at a checked ground ordinal index. -/
noncomputable def taskValue (hα : Cardinal.mk α ≤ Cardinal.continuum)
    (schedule : bSet 𝔹_collapse.{0}) {Γ : 𝔹_collapse.{0}}
    (hf : Γ ≤ is_function (check (PSet.card_ex (Cardinal.aleph 1)))
      (check (catalogue hα)) schedule) (i : OmegaOne) : bSet 𝔹_collapse.{0} :=
  checkEnumeration (PSet.card_ex (Cardinal.aleph 1))
    (check (catalogue hα)) schedule hf (omegaOneIndex i)

theorem taskValue_mem (hα : Cardinal.mk α ≤ Cardinal.continuum)
    (schedule : bSet 𝔹_collapse.{0}) {Γ : 𝔹_collapse.{0}}
    (hf : Γ ≤ is_function (check (PSet.card_ex (Cardinal.aleph 1)))
      (check (catalogue hα)) schedule) (i : OmegaOne) :
    Γ ≤ taskValue hα schedule hf i ∈ᴮ check (catalogue hα) :=
  checkEnumeration_mem _ _ _ hf (omegaOneIndex i)

theorem taskValue_pair_mem (hα : Cardinal.mk α ≤ Cardinal.continuum)
    (schedule : bSet 𝔹_collapse.{0}) {Γ : 𝔹_collapse.{0}}
    (hf : Γ ≤ is_function (check (PSet.card_ex (Cardinal.aleph 1)))
      (check (catalogue hα)) schedule) (i : OmegaOne) :
    Γ ≤ pair (check ((PSet.card_ex (Cardinal.aleph 1)).Func (omegaOneIndex i)))
      (taskValue hα schedule hf i) ∈ᴮ schedule :=
  checkEnumeration_pair_mem _ _ _ hf (omegaOneIndex i)

/-- Surjectivity gives Boolean coverage for each task, with no claim that any
fixed ordinal index takes a particular task value at top. -/
theorem taskValues_cover (hα : Cardinal.mk α ≤ Cardinal.continuum)
    (schedule : bSet 𝔹_collapse.{0}) {Γ : 𝔹_collapse.{0}}
    (hf : Γ ≤ is_function (check (PSet.card_ex (Cardinal.aleph 1)))
      (check (catalogue hα)) schedule)
    (hs : Γ ≤ is_surj (check (PSet.card_ex (Cardinal.aleph 1)))
      (check (catalogue hα)) schedule) (a : α) :
    Γ ≤ ⨆ i : OmegaOne, taskValue hα schedule hf i =ᴮ check (code hα a) := by
  apply (scheduled_values_cover hα _ schedule hf hs a).trans
  apply iSup_le
  intro j
  obtain ⟨i, rfl⟩ := omegaOneIndex_surjective j
  exact le_iSup_of_le i (bv_symm le_rfl)

/-- The collapse supplies a total catalogue-valued sequence of length ground
omega-one whose Boolean equality values cover each actual ground task. -/
theorem exists_schedule_values [Nonempty α]
    (hα : Cardinal.mk α ≤ Cardinal.continuum) :
    ∃ u : OmegaOne → bSet 𝔹_collapse.{0},
      (∀ i, (⊤ : 𝔹_collapse.{0}) ≤ u i ∈ᴮ check (catalogue hα)) ∧
      ∀ a, (⊤ : 𝔹_collapse.{0}) ≤ ⨆ i : OmegaOne, u i =ᴮ check (code hα a) := by
  obtain ⟨schedule, hfhs⟩ := exists_schedule hα
  let hf := hfhs.trans inf_le_left
  exact ⟨taskValue hα schedule hf, taskValue_mem hα schedule hf,
    taskValues_cover hα schedule hf (hfhs.trans inf_le_right)⟩

/-- Every fixed proper prefix of these actual value names has a simultaneous
native reading on some stronger positive condition. -/
theorem exists_local_task_prefix (hα : Cardinal.mk α ≤ Cardinal.continuum)
    (schedule : bSet 𝔹_collapse.{0})
    (hf : (⊤ : 𝔹_collapse.{0}) ≤
      is_function (check (PSet.card_ex (Cardinal.aleph 1)))
        (check (catalogue hα)) schedule)
    (i : OmegaOne) {Γ : 𝔹_collapse.{0}} (hΓ : ⊥ < Γ) :
    ∃ (a : Set.Iio i → α) (Δ : 𝔹_collapse.{0}), ⊥ < Δ ∧ Δ ≤ Γ ∧
      ∀ j, Δ ≤ taskValue hα schedule hf j.val =ᴮ check (code hα (a j)) := by
  let : Countable (Set.Iio i) := initialSegment_countable i
  exact exists_local_decode_countable hα
    (fun j : Set.Iio i => taskValue hα schedule hf j.val) hΓ
    (fun j => le_top.trans (taskValue_mem hα schedule hf j.val))

end Scotts.Cohen.CollapsedOmegaOneSchedule
end Mod_Scotts_Cohen_CollapsedOmegaOneSchedule


