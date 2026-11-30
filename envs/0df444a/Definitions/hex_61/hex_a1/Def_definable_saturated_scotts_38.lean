-- Prove2me | Definitions.hex_61.hex_a1.Def_definable_saturated_scotts_38
-- name    : definable_saturated_scotts_38
-- status  : Definition
-- author  : @kmehltretter82
-- created : 2026-11-30T04:29:02.644582+00:00
-- url     : https://prove2.me/theorems/61a17085-08bf-5df0-a8f3-7b08024157c2
-- title:
--   Definable saturated arithmetic: forcing and category library (part 38)
-- statement:
--   Part 38 of the Collapse-Cohen forcing, internal saturated ultrapower, and hereditary category-obstruction development proving the relative consistency of CH with a definable saturated arithmetic isomorphism type having no ordinal-definable copy.
--
--   Includes topologically ordered modules: Scotts.Forcing.ArithmeticRowValues, Scotts.Forcing.BooleanDisjointRefinement, Scotts.Forcing.InternalUltrapowerExistence, Scotts.Cohen.HereditaryComposition, Scotts.Cohen.BooleanFlipCoverCore, Scotts.Cohen.RealInputPermutations, Scotts.Cohen.RealInputToggles, Scotts.Cohen.BooleanKuratowskiUlam, ... (14 modules).
--
--   **Formalization Note.** Ported under Apache-2.0 from Elliot Glazer's `definable-saturated` (commit `e683bba9e758323b43dd1d6206ed2f6fc9510f06`), reusing `Def_definable_saturated_arithmetic` and `Def_CH_Cohen_Library10`.
-- source:
--   https://github.com/elliotglazer/definable-saturated/tree/e683bba9e758323b43dd1d6206ed2f6fc9510f06/Scotts

import Definitions.hex_5a.hex_8d.Def_definable_saturated_arithmetic
import Definitions.hex_da.hex_77.Def_definable_saturated_erdos501
import Definitions.hex_bb.hex_81.Def_definable_saturated_scotts_37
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
import Mathlib.Logic.Denumerable
import Mathlib.Logic.Equiv.Bool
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

section Mod_Scotts_Forcing_ArithmeticRowValues
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Actual Boolean values of the original row and saturation predicates.
These definitions keep every internal syntax, assignment and certificate
quantifier; the equalities below are literal formula interpretations. -/

open Fol bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.ArithmeticRowValues

open BooleanArithmeticTruth ArithmeticFormulaValues SatisfactionClauses
open AssignmentLocalization ArithmeticSyntaxGrounding
variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

noncomputable def sat (C : Code β) (p N g : bSet β) : β :=
  satisfaction C.domain C.zero C.one C.add C.mul p N g

theorem sat_congr_le (C : Code β) {p N g p' N' g' : bSet β} {Γ : β}
    (hp : Γ ≤ p =ᴮ p') (hN : Γ ≤ N =ᴮ N') (hg : Γ ≤ g =ᴮ g') :
    Γ ⊓ sat C p N g ≤ sat C p' N' g' := by
  unfold sat satisfaction
  rw [inf_iSup_eq]; apply iSup_le; intro T
  rw [inf_iSup_eq]; apply iSup_le; intro F
  rw [inf_iSup_eq]; apply iSup_le; intro E
  rw [inf_iSup_eq]; apply iSup_le; intro S
  apply le_iSup_of_le T; apply le_iSup_of_le F; apply le_iSup_of_le E; apply le_iSup_of_le S
  apply le_inf (inf_le_right.trans inf_le_left)
  apply le_inf
  · exact subst_congr_mem_left' (inf_le_left.trans hp) (inf_le_right.trans (inf_le_right.trans inf_le_left))
  · exact subst_congr_mem_left' (pair_congr (inf_le_left.trans hp)
      (pair_congr (inf_le_left.trans hN) (inf_le_left.trans hg)))
      (inf_le_right.trans (inf_le_right.trans inf_le_right))

theorem sat_congr (C : Code β) {p N g p' N' g' : bSet β} {Γ : β}
    (hp : Γ ≤ p =ᴮ p') (hN : Γ ≤ N =ᴮ N') (hg : Γ ≤ g =ᴮ g') :
    Γ ⊓ sat C p N g = Γ ⊓ sat C p' N' g' :=
  le_antisymm (le_inf inf_le_left (sat_congr_le C hp hN hg))
    (le_inf inf_le_left (sat_congr_le C (bv_symm hp) (bv_symm hN) (bv_symm hg)))

noncomputable def rowCode (p N g : bSet β) : bSet β := pair p (pair N g)

noncomputable def validRow (D r : bSet β) : β :=
  ⨆ p : bSet β, ⨆ N : bSet β, ⨆ g : bSet β,
    (r =ᴮ rowCode p N g) ⊓ (formulaCodeValue p ⊓ ((N ∈ᴮ omega) ⊓ assignmentValue N D g))

noncomputable def appendedSat (C : Code β) (p N g x : bSet β) : β :=
  ⨆ M : bSet β, ⨆ w : bSet β,
    successorValue N M ⊓ (appendValue N g x w ⊓ sat C p M w)

noncomputable def rowTruth (C : Code β) (r x : bSet β) : β :=
  ⨆ p : bSet β, ⨆ N : bSet β, ⨆ g : bSet β,
    (r =ᴮ rowCode p N g) ⊓ appendedSat C p N g x

theorem appendedSat_eq (C : Code β) (p N g x : bSet β) :
    appendedSat C p N g x = sat C p (bSet.insert1 N N) (bSet.insert1 (pair N x) g) := by
  unfold appendedSat
  simp_rw [successorValue_eq, appendValue_eq]
  apply le_antisymm
  · apply iSup_le; intro M; apply iSup_le; intro w
    exact ((le_inf le_rfl (inf_le_right.trans inf_le_right)).trans
      (sat_congr_le C bv_refl inf_le_left (inf_le_right.trans inf_le_left)))
  · exact le_iSup_of_le _ (le_iSup_of_le _ (le_inf bv_refl (le_inf bv_refl le_rfl)))

theorem rowTruth_ext_row (C : Code β) (x : bSet β) : B_ext (fun r => rowTruth C r x) :=
  B_ext_iSup (h := fun _ => B_ext_iSup (h := fun _ => B_ext_iSup (h := fun _ =>
    B_ext_inf B_ext_bv_eq_left B_ext_const)))

private theorem insert_congr {a b a' b' : bSet β} {Γ : β}
    (ha : Γ ≤ a =ᴮ a') (hb : Γ ≤ b =ᴮ b') : Γ ≤ bSet.insert1 a b =ᴮ bSet.insert1 a' b' :=
  bv_trans (subst_congr_insert1_left' ha) (subst_congr_insert1_right' hb)

theorem rowTruth_code (C : Code β) (p N g x : bSet β) :
    rowTruth C (rowCode p N g) x = sat C p (bSet.insert1 N N) (bSet.insert1 (pair N x) g) := by
  unfold rowTruth
  simp_rw [appendedSat_eq]
  apply le_antisymm
  · apply iSup_le; intro p'; apply iSup_le; intro N'; apply iSup_le; intro g'
    have hp : (rowCode p N g =ᴮ rowCode p' N' g') ⊓
        sat C p' (bSet.insert1 N' N') (bSet.insert1 (pair N' x) g') ≤ p' =ᴮ p :=
      bv_symm (inf_le_left.trans eq_of_eq_pair_left)
    have hNg : (rowCode p N g =ᴮ rowCode p' N' g') ⊓
        sat C p' (bSet.insert1 N' N') (bSet.insert1 (pair N' x) g') ≤ pair N' g' =ᴮ pair N g :=
      bv_symm (inf_le_left.trans eq_of_eq_pair_right)
    have hN := hNg.trans eq_of_eq_pair_left
    have hg := hNg.trans eq_of_eq_pair_right
    exact ((le_inf le_rfl inf_le_right).trans
      (sat_congr_le C hp (insert_congr hN hN) (insert_congr (pair_congr hN bv_refl) hg)))
  · exact le_iSup_of_le p (le_iSup_of_le N (le_iSup_of_le g (le_inf bv_refl le_rfl)))

noncomputable def rowSequence (D R : bSet β) : β :=
  ⨆ P : bSet β, (⨅ r : bSet β, imp (r ∈ᴮ P) (validRow D r)) ⊓ assignmentValue omega P R

noncomputable def rowsHold (C : Code β) (R I x : bSet β) : β :=
  ⨅ i : bSet β, imp (i ∈ᴮ I) (⨅ r : bSet β, imp (pair i r ∈ᴮ R) (rowTruth C r x))

noncomputable def saturated (C : Code β) : β :=
  ⨅ R : bSet β, imp (rowSequence C.domain R)
    (imp (⨅ k : bSet β, imp (k ∈ᴮ omega) (⨆ x : bSet β, (x ∈ᴮ C.domain) ⊓ rowsHold C R k x))
      (⨆ x : bSet β, (x ∈ᴮ C.domain) ⊓ rowsHold C R omega x))

section Formula
open Erdos501.FOL Scotts.Arithmetic.ElementaryMaps Scotts.Arithmetic.RowPredicates
open Scotts.Arithmetic.Saturation
set_option backward.isDefEq.respectTransparency false

private theorem context_surjective {α : Type*} {n : ℕ} (v : DVec α n) :
    ∃ xs : Fin n → α, dvecOfCtx xs = v := by
  induction v with
  | nil => exact ⟨Fin.elim0, rfl⟩
  | @cons n x v ih => obtain ⟨xs, rfl⟩ := ih; exact ⟨Fin.snoc xs x, dvecOfCtx_snoc xs x⟩

private theorem syntaxF_realize {n : ℕ} (t : Tm) (v : DVec (bSet β) n) :
    boolean_realize_bounded_formula (S := V β) v (tr (syntaxF t n)) .nil =
      formulaCodeValue (boolean_realize_bounded_term (S := V β) v (trT (t n)) .nil) := by
  obtain ⟨xs, rfl⟩ := context_surjective v
  rw [syntaxF, BooleanComposition.predicateF_one_realize]
  exact formulaCodeFormula_realize _

private theorem satF_realize {n : ℕ} (D z₀ z₁ plus times p N g : Tm) (v : DVec (bSet β) n) :
    boolean_realize_bounded_formula (S := V β) v (tr (satF D z₀ z₁ plus times p N g n)) .nil =
      satisfaction (boolean_realize_bounded_term (S := V β) v (trT (D n)) .nil)
        (boolean_realize_bounded_term (S := V β) v (trT (z₀ n)) .nil)
        (boolean_realize_bounded_term (S := V β) v (trT (z₁ n)) .nil)
        (boolean_realize_bounded_term (S := V β) v (trT (plus n)) .nil)
        (boolean_realize_bounded_term (S := V β) v (trT (times n)) .nil)
        (boolean_realize_bounded_term (S := V β) v (trT (p n)) .nil)
        (boolean_realize_bounded_term (S := V β) v (trT (N n)) .nil)
        (boolean_realize_bounded_term (S := V β) v (trT (g n)) .nil) := by
  obtain ⟨xs, rfl⟩ := context_surjective v
  rw [satF, BooleanComposition.predicateF_realize]
  exact ArithmeticFormulaValues.satisfactionFormula_realize _ _ _ _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem validRowFormula_realize (D r : bSet β) :
    boolean_realize_bounded_formula (S := V β) (.cons r (.cons D .nil))
      (tr validRowFormula) .nil = validRow D r := by
  simp only [validRowFormula, validRowF, exF, andF, tr_inf, tr,
    boolean_realize_bounded_formula_and, boolean_realize_bounded_formula,
    imp_bot, compl_iInf, compl_compl, syntaxF_realize]
  simp only [Scotts.FOL.Satisfaction.assignmentF, isFunF, appF, allF, exF, allIn, exIn,
    andF, impF, memF, eqF, varT, pairT, omT, tr_inf, tr_equal, tr, trT,
    FirstOrder.Language.Relations.boundedFormula₂, FirstOrder.Language.Relations.boundedFormula,
    Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, dif_pos, Matrix.cons_val_zero, Matrix.cons_val_one,
    boolean_realize_bounded_formula_and, boolean_realize_bounded_formula_mem',
    boolean_realize_bounded_formula, boolean_realize_bounded_term, DVec.nth, V_forall,
    imp_bot, compl_iInf, compl_compl]
  rfl

private theorem material_biimp (a b : β) : _root_.biimp a b = bihimp a b := by
  simp only [_root_.biimp, bihimp, himp_eq, imp, sup_comm, inf_comm]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem rowTruthFormula_realize (C : Code β) (r x : bSet β) :
    boolean_realize_bounded_formula (S := V β)
      (.cons x (.cons r (.cons C.mul (.cons C.add (.cons C.one (.cons C.zero (.cons C.domain .nil)))))))
      (tr rowTruthFormula) .nil = rowTruth C r x := by
  simp only [rowTruthFormula, rowTruthF, exF, andF, tr_inf, tr,
    boolean_realize_bounded_formula_and, boolean_realize_bounded_formula,
    imp_bot, compl_iInf, compl_compl, satF_realize]
  simp only [succF, Scotts.FOL.Satisfaction.appendF,
    allF, iffF, orF, memF, eqF, varT, pairT, tr_sup, tr_iff, tr_equal, tr, trT,
    FirstOrder.Language.Relations.boundedFormula₂, FirstOrder.Language.Relations.boundedFormula,
    Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, dif_pos, Matrix.cons_val_zero, Matrix.cons_val_one,
    boolean_realize_bounded_formula_or,
    boolean_realize_bounded_formula_biimp, boolean_realize_bounded_formula_mem',
    boolean_realize_bounded_formula, boolean_realize_bounded_term, DVec.nth, V_forall]
  simp only [← material_biimp]
  rfl

private theorem validRowPredF_realize {n : ℕ} (D r : Tm) (v : DVec (bSet β) n) :
    boolean_realize_bounded_formula (S := V β) v (tr (validRowPredF D r n)) .nil =
      validRow (boolean_realize_bounded_term (S := V β) v (trT (D n)) .nil)
        (boolean_realize_bounded_term (S := V β) v (trT (r n)) .nil) := by
  obtain ⟨xs, rfl⟩ := context_surjective v
  rw [validRowPredF, BooleanComposition.predicateF_two_realize]
  exact validRowFormula_realize _ _

set_option maxHeartbeats 800000 in
private theorem rowTruthPredF_realize {n : ℕ} (D z₀ z₁ plus times r x : Tm) (v : DVec (bSet β) n) :
    boolean_realize_bounded_formula (S := V β) v (tr (rowTruthPredF D z₀ z₁ plus times r x n)) .nil =
      rowTruth ⟨(boolean_realize_bounded_term (S := V β) v (trT (D n)) .nil),
        (boolean_realize_bounded_term (S := V β) v (trT (z₀ n)) .nil),
        (boolean_realize_bounded_term (S := V β) v (trT (z₁ n)) .nil),
        (boolean_realize_bounded_term (S := V β) v (trT (plus n)) .nil),
        (boolean_realize_bounded_term (S := V β) v (trT (times n)) .nil)⟩
        (boolean_realize_bounded_term (S := V β) v (trT (r n)) .nil)
        (boolean_realize_bounded_term (S := V β) v (trT (x n)) .nil) := by
  obtain ⟨xs, rfl⟩ := context_surjective v
  rw [rowTruthPredF, BooleanComposition.predicateF_realize]
  let E (t : Tm) : bSet β := boolean_realize_bounded_term (S := V β) (dvecOfCtx xs) (trT (t n)) .nil
  exact rowTruthFormula_realize (⟨E D, E z₀, E z₁, E plus, E times⟩ : Code β) (E r) (E x)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem saturatedFormula_realize (C : Code β) :
    boolean_realize_bounded_formula (S := V β)
      (.cons C.mul (.cons C.add (.cons C.one (.cons C.zero (.cons C.domain .nil)))))
      (tr saturatedFormula) .nil = saturated C := by
  simp only [saturatedFormula, saturatedF, rowSequenceF, rowsHoldF,
    allIn, exIn, allF, exF, impF, andF, tr_inf, tr_all, tr,
    boolean_realize_bounded_formula_and, boolean_realize_bounded_formula,
    imp_bot, compl_iInf, compl_compl, validRowPredF_realize, rowTruthPredF_realize]
  simp only [Scotts.FOL.Satisfaction.assignmentF, isFunF, appF, allF, exF, allIn, exIn,
    andF, impF, memF, eqF, varT, pairT, omT, tr_inf, tr_equal, tr, trT,
    FirstOrder.Language.Relations.boundedFormula₂, FirstOrder.Language.Relations.boundedFormula,
    Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, dif_pos, Matrix.cons_val_zero, Matrix.cons_val_one,
    boolean_realize_bounded_formula_and, boolean_realize_bounded_formula_mem',
    boolean_realize_bounded_formula, boolean_realize_bounded_term, DVec.nth, V_forall,
    imp_bot, compl_iInf, compl_compl]
  rfl

theorem rowTruth_ext_value (C : Code β) (r : bSet β) : B_ext (rowTruth C r) := by
  intro x y
  rw [← rowTruthFormula_realize, ← rowTruthFormula_realize]
  apply le_trans (b := (⨅ i : Fin 7, (V β).eq
    ((DVec.cons x (.cons r (.cons C.mul (.cons C.add (.cons C.one (.cons C.zero (.cons C.domain .nil))))))).nth i.val i.isLt)
    ((DVec.cons y (.cons r (.cons C.mul (.cons C.add (.cons C.one (.cons C.zero (.cons C.domain .nil))))))).nth i.val i.isLt)) ⊓
    boolean_realize_bounded_formula (S := V β)
      (.cons x (.cons r (.cons C.mul (.cons C.add (.cons C.one (.cons C.zero (.cons C.domain .nil)))))))
      (tr rowTruthFormula) .nil)
  · apply inf_le_inf_right
    apply le_iInf; intro i; fin_cases i <;> first | exact le_rfl | exact bv_refl
  · exact boolean_realize_bounded_formula_congr (S := V β) inferInstance _ _ _ .nil

end Formula
end Scotts.Forcing.ArithmeticRowValues
end Mod_Scotts_Forcing_ArithmeticRowValues

section Mod_Scotts_Forcing_BooleanDisjointRefinement
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! A set-sized Boolean cover admits a pairwise disjoint refinement with the
same join. This is used to normalize each internally mixed arithmetic row
without incorrectly making all of its syntax globally constant. -/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.BooleanDisjointRefinement

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

theorem exists_refinement {ι : Type} (a : ι → β) :
    ∃ b : ι → β, (∀ i, b i ≤ a i) ∧ (∀ i j, i ≠ j → b i ⊓ b j = ⊥) ∧
      (⨆ i, b i) = ⨆ i, a i := by
  classical
  let r : ι → ι → Prop := WellOrderingRel
  have : IsWellOrder ι r := WellOrderingRel.isWellOrder
  let b : ι → β := fun i => a i ⊓ (⨆ j : {j : ι // r j i}, a j.val)ᶜ
  have hle (i : ι) : b i ≤ a i := inf_le_left
  have hdis (i j : ι) (hne : i ≠ j) : b i ⊓ b j = ⊥ := by
    apply bot_unique
    have hcmp : r i j ∨ r j i := by
      rcases trichotomous (r := r) i j with h | h | h
      · exact Or.inl h
      · exact (hne h).elim
      · exact Or.inr h
    rcases hcmp with hij | hji
    · have hi : a i ≤ ⨆ k : {k : ι // r k j}, a k.val := le_iSup_of_le ⟨i, hij⟩ le_rfl
      exact bv_absurd _ ((inf_le_left.trans (hle i)).trans hi) (inf_le_right.trans inf_le_right)
    · have hj : a j ≤ ⨆ k : {k : ι // r k i}, a k.val := le_iSup_of_le ⟨j, hji⟩ le_rfl
      exact bv_absurd _ ((inf_le_right.trans (hle j)).trans hj) (inf_le_left.trans inf_le_right)
  have hcover (i : ι) : a i ≤ ⨆ j, b j := by
    apply (IsWellFounded.wf (r := r)).induction i
    intro i ih
    have hprev : (⨆ j : {j : ι // r j i}, a j.val) ≤ ⨆ j, b j := by
      apply iSup_le; intro j; exact ih j.val j.property
    exact (show a i = b i ⊔ (a i ⊓ ⨆ j : {j : ι // r j i}, a j.val) from by
      exact (sup_inf_inf_compl (x := a i) (y := (⨆ j : {j : ι // r j i}, a j.val)ᶜ)).symm.trans
        (by simp only [compl_compl, b])).le.trans
          (sup_le (le_iSup b i) (inf_le_right.trans hprev))
  exact ⟨b, hle, hdis, le_antisymm (iSup_mono hle) (iSup_le hcover)⟩

theorem disjoint_piece {ι : Type} (a : ι → β) (hdis : ∀ i j, i ≠ j → a i ⊓ a j = ⊥)
    (P : ι → β) (i : ι) : a i ⊓ (⨆ j, a j ⊓ P j) = a i ⊓ P i := by
  classical
  apply le_antisymm
  · rw [inf_iSup_eq]; apply iSup_le; intro j
    by_cases he : i = j
    · subst j; simp only [← inf_assoc, inf_idem, le_refl]
    · rw [← inf_assoc, hdis i j he, bot_inf_eq]; exact bot_le
  · exact le_inf inf_le_left (le_iSup_of_le i le_rfl)

end Scotts.Forcing.BooleanDisjointRefinement
end Mod_Scotts_Forcing_BooleanDisjointRefinement

section Mod_Scotts_Forcing_InternalUltrapowerExistence
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! The literal natural-embedding and aleph-one-size clauses for the actual
internal ultrapower. Saturation is established separately. -/

open Fol bSet Lattice Erdos501.FOL
open scoped Flypitch

namespace Scotts.Forcing.InternalUltrapowerExistence

open BooleanArithmeticTruth InternalUltrapowerRelations InternalUltrapowerCardinality
open Scotts.Arithmetic.SaturatedExtensions

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

theorem quotient_sizeAlephOneFormula (U : bSet β)
    (hU : (⊤ : β) ≤ InternalUltrafilter.value U)
    (hCH : Cardinal.continuum.{0} = Cardinal.aleph 1)
    (hβ : Cardinal.mk β ≤ Cardinal.continuum) (hccc : CCC β) :
    (⊤ : β) ≤ boolean_realize_bounded_formula (S := V β)
      (.cons (quotientDomain U) .nil) (tr Scotts.FOL.SetCardinality.sizeAlephOneFormula) .nil := by
  rw [CardinalityPredicates.sizeAlephOneFormula_realize]
  apply le_iSup_of_le (check (PSet.card_ex (Cardinal.aleph 1)))
  apply le_inf
  · simpa only [CardinalityPredicates.omegaOneFormula_realize] using
      CardinalityPredicates.check_omegaOneFormula hccc
  · exact SchroederBernstein.exists_bijection (quotient_injects_ground_aleph_one U hCH hβ)
      (ground_aleph_one_injects_quotient U hU)

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem ultrapower_naturalEmbeddingFormula {U : bSet β} {Γ : β}
    (hU : Γ ≤ InternalUltrafilter.value U) :
    Γ ≤ boolean_realize_bounded_formula (S := V β)
      (.cons (ultrapower U).mul (.cons (ultrapower U).add (.cons (ultrapower U).one
        (.cons (ultrapower U).zero (.cons (ultrapower U).domain .nil)))))
      (tr naturalEmbeddingFormula) .nil := by
  simp only [naturalEmbeddingFormula, naturalEmbeddingF, exF, andF, tr_ex, tr_inf,
    boolean_realize_bounded_formula_ex, boolean_realize_bounded_formula_and, V_exists]
  apply le_iSup_of_le canonical.zero
  apply le_iSup_of_le canonical.one
  apply le_iSup_of_le canonical.add
  apply le_iSup_of_le canonical.mul
  apply le_inf
  · change Γ ≤ boolean_realize_bounded_formula (S := V β)
      (dvecOfCtx ![(ultrapower U).domain, (ultrapower U).zero, (ultrapower U).one,
        (ultrapower U).add, (ultrapower U).mul,
        canonical.zero, canonical.one, canonical.add, canonical.mul])
      (tr (Scotts.FOL.Composition.predicateF Scotts.Arithmetic.NaturalCode.naturalCodeFormula
        ![omT, varT 5, varT 6, varT 7, varT 8] 9)) .nil
    rw [BooleanComposition.predicateF_realize]
    exact le_top.trans NaturalArithmetic.canonical_naturalCodeFormula
  · apply le_iSup_of_le (InternalDiagonalMap.diagonalGraph U)
    change Γ ≤ boolean_realize_bounded_formula (S := V β)
      (dvecOfCtx ![(ultrapower U).domain, (ultrapower U).zero, (ultrapower U).one,
        (ultrapower U).add, (ultrapower U).mul,
        canonical.zero, canonical.one, canonical.add, canonical.mul, InternalDiagonalMap.diagonalGraph U])
      (tr (Scotts.FOL.Composition.predicateF Scotts.Arithmetic.ElementaryMaps.elementaryMapFormula
        ![omT, varT 5, varT 6, varT 7, varT 8, varT 0, varT 1, varT 2, varT 3, varT 4, varT 9] 10)) .nil
    rw [BooleanComposition.predicateF_realize]
    exact InternalDiagonalMap.diagonalGraph_elementaryFormula hU

end Scotts.Forcing.InternalUltrapowerExistence
end Mod_Scotts_Forcing_InternalUltrapowerExistence

section Mod_Scotts_Cohen_HereditaryComposition
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Actual Boolean evaluation and capture-free substitution in the hereditary
native structure. Its carrier is hereditary names and its quantifiers range
only over that carrier. -/

open FirstOrder FirstOrder.Language Erdos501.FOL Fol bSet Lattice
open scoped Flypitch

namespace Scotts.Cohen.HereditaryComposition

set_option backward.isDefEq.respectTransparency false
open Scotts.Forcing HereditaryBooleanModel HereditaryNativeModel
open BooleanComposition
variable {I : Type}
/-- This structure supplies the actual Boolean universe's term functions only.
The Boolean semantics of formulas below uses Boolean equality and membership. -/
@[reducible] noncomputable def termStructure : L.Structure (Carrier (Algebra I)) where
  funMap f xs := (HereditaryNativeModel.model I).fun_map (funcToF f) (dvecOfFn xs)
  RelMap r xs := (HereditaryNativeModel.model I).rel_map (relToF r) (dvecOfFn xs) = ⊤

attribute [local instance] termStructure

@[simp] theorem termStructure_funMap {n : ℕ} (f : Func n) (xs : Fin n → Carrier (Algebra I)) :
    Structure.funMap (L := L) (M := Carrier (Algebra I)) f xs =
      (HereditaryNativeModel.model I).fun_map (funcToF f) (dvecOfFn xs) := rfl

theorem value_trT {n : ℕ} (v : Empty → Carrier (Algebra I)) (xs : Fin n → Carrier (Algebra I)) :
    ∀ t : L.Term (Empty ⊕ Fin n),
      Term.realize (Sum.elim v xs) t =
        boolean_realize_bounded_term (S := HereditaryNativeModel.model I) (dvecOfCtx xs) (trT t) .nil
  | .var (.inl e) => e.elim
  | .var (.inr ⟨ℓ, h⟩) => by
    simp only [Term.realize, Sum.elim_inr, trT, boolean_realize_bounded_term]
    exact (dvecOfCtx_nth xs ℓ h).symm
  | .func Func.emptyset ts => by
    simp only [Term.realize, trT, termStructure_funMap, dvecOfFn_zero]
    rfl
  | .func Func.omega ts => by
    simp only [Term.realize, trT, termStructure_funMap, dvecOfFn_zero]
    rfl
  | .func Func.powerset ts => by
    simp only [Term.realize, trT, termStructure_funMap, dvecOfFn_one, value_trT v xs (ts 0)]
    rfl
  | .func Func.union ts => by
    simp only [Term.realize, trT, termStructure_funMap, dvecOfFn_one, value_trT v xs (ts 0)]
    rfl
  | .func Func.pair ts => by
    simp only [Term.realize, trT, termStructure_funMap, dvecOfFn_two,
      value_trT v xs (ts 0), value_trT v xs (ts 1)]
    rfl

noncomputable def relationValue {n : ℕ} (r : L.Relations n) (xs : Fin n → Carrier (Algebra I)) : Algebra I :=
  (HereditaryNativeModel.model I).rel_map (relToF r) (dvecOfFn xs)

theorem value_tr (v : Empty → Carrier (Algebra I)) :
    ∀ {n : ℕ} (φ : L.BoundedFormula Empty n) (xs : Fin n → Carrier (Algebra I)),
      Semantics.value (fun x y => x.val =ᴮ y.val) relationValue φ v xs =
        boolean_realize_bounded_formula (S := HereditaryNativeModel.model I) (dvecOfCtx xs) (tr φ) .nil
  | _, .falsum, _ => by simp [Semantics.value, tr]
  | _, .equal t s, xs => by
    simp only [Semantics.value, tr, boolean_realize_bounded_formula, HereditaryNativeModel.model, value_trT]
  | _, .rel Rel.mem ts, xs => by
    simp only [Semantics.value, tr, relationValue, dvecOfFn_two, value_trT v xs (ts 0),
      value_trT v xs (ts 1)]
    rfl
  | _, .imp φ ψ, xs => by
    simp only [Semantics.value, tr, boolean_realize_bounded_formula,
      value_tr v φ xs, value_tr v ψ xs]
  | _, .all φ, xs => by
    simp only [Semantics.value, tr, boolean_realize_bounded_formula]
    apply iInf_congr; intro a
    rw [value_tr v φ (Fin.snoc xs a), dvecOfCtx_snoc]

/-- Capture-free insertion computes exactly in the actual Boolean-valued universe. -/
theorem insertFormula_realize {k n : ℕ} (φ : L.BoundedFormula Empty k)
    (ts : Fin k → L.Term (Empty ⊕ Fin n)) (xs : Fin n → Carrier (Algebra I)) :
    boolean_realize_bounded_formula (S := HereditaryNativeModel.model I) (dvecOfCtx xs)
      (tr (Scotts.FOL.Composition.insertFormula φ ts)) .nil =
    boolean_realize_bounded_formula (S := HereditaryNativeModel.model I)
      (dvecOfCtx (fun i => boolean_realize_bounded_term (S := HereditaryNativeModel.model I)
        (dvecOfCtx xs) (trT (ts i)) .nil)) (tr φ) .nil := by
  rw [← value_tr Empty.elim, Semantics.value_insertFormula]
  simp only [value_trT, value_tr]

theorem predicateF_realize {k n : ℕ} (φ : L.BoundedFormula Empty k)
    (ts : Fin k → Tm) (xs : Fin n → Carrier (Algebra I)) :
    boolean_realize_bounded_formula (S := HereditaryNativeModel.model I) (dvecOfCtx xs)
      (tr (Scotts.FOL.Composition.predicateF φ ts n)) .nil =
    boolean_realize_bounded_formula (S := HereditaryNativeModel.model I)
      (dvecOfCtx (fun i => boolean_realize_bounded_term (S := HereditaryNativeModel.model I)
        (dvecOfCtx xs) (trT (ts i n)) .nil)) (tr φ) .nil :=
  insertFormula_realize φ _ xs

theorem predicateF_one_realize {n : ℕ} (φ : L.BoundedFormula Empty 1)
    (t : Tm) (xs : Fin n → Carrier (Algebra I)) :
    boolean_realize_bounded_formula (S := HereditaryNativeModel.model I) (dvecOfCtx xs)
      (tr (Scotts.FOL.Composition.predicateF φ ![t] n)) .nil =
    boolean_realize_bounded_formula (S := HereditaryNativeModel.model I)
      (dvecOfCtx ![boolean_realize_bounded_term (S := HereditaryNativeModel.model I) (dvecOfCtx xs) (trT (t n)) .nil])
      (tr φ) .nil := by
  rw [predicateF_realize]
  congr 2
  funext i; fin_cases i; rfl

theorem predicateF_two_realize {n : ℕ} (φ : L.BoundedFormula Empty 2)
    (t₀ t₁ : Tm) (xs : Fin n → Carrier (Algebra I)) :
    boolean_realize_bounded_formula (S := HereditaryNativeModel.model I) (dvecOfCtx xs)
      (tr (Scotts.FOL.Composition.predicateF φ ![t₀, t₁] n)) .nil =
    boolean_realize_bounded_formula (S := HereditaryNativeModel.model I)
      (dvecOfCtx ![boolean_realize_bounded_term (S := HereditaryNativeModel.model I) (dvecOfCtx xs) (trT (t₀ n)) .nil,
        boolean_realize_bounded_term (S := HereditaryNativeModel.model I) (dvecOfCtx xs) (trT (t₁ n)) .nil])
      (tr φ) .nil := by
  rw [predicateF_realize]
  congr 2
  funext i; fin_cases i <;> rfl

theorem predicateF_four_realize {n : ℕ} (φ : L.BoundedFormula Empty 4)
    (t₀ t₁ t₂ t₃ : Tm) (xs : Fin n → Carrier (Algebra I)) :
    boolean_realize_bounded_formula (S := HereditaryNativeModel.model I) (dvecOfCtx xs)
      (tr (Scotts.FOL.Composition.predicateF φ ![t₀, t₁, t₂, t₃] n)) .nil =
    boolean_realize_bounded_formula (S := HereditaryNativeModel.model I)
      (dvecOfCtx ![boolean_realize_bounded_term (S := HereditaryNativeModel.model I) (dvecOfCtx xs) (trT (t₀ n)) .nil,
        boolean_realize_bounded_term (S := HereditaryNativeModel.model I) (dvecOfCtx xs) (trT (t₁ n)) .nil,
        boolean_realize_bounded_term (S := HereditaryNativeModel.model I) (dvecOfCtx xs) (trT (t₂ n)) .nil,
        boolean_realize_bounded_term (S := HereditaryNativeModel.model I) (dvecOfCtx xs) (trT (t₃ n)) .nil])
      (tr φ) .nil := by
  rw [predicateF_realize]
  congr 2
  funext i; fin_cases i <;> rfl

end Scotts.Cohen.HereditaryComposition
end Mod_Scotts_Cohen_HereditaryComposition

section Mod_Scotts_Cohen_BooleanFlipCoverCore
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! The finite/infinite flip comparison at actual Boolean truth values.
Three null exceptional sets cover finite-flip agreement: failure of the local
constant bit at the input, failure at its tail flip, and failure of infinite-
flip disagreement. No least-disagreement function is used. -/

namespace Scotts.Cohen

open Set bSet Lattice Scotts.Forcing OpenReading
open ArithmeticCheckSets ArithmeticTermSoundness
open scoped Flypitch

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

theorem bitAgreement_trans {Γ a b c : β}
    (hab : Γ ≤ _root_.biimp a b) (hbc : Γ ≤ _root_.biimp b c) :
    Γ ≤ _root_.biimp a c :=
  biimp_of_restricted ((restricted_of_biimp hab).trans (restricted_of_biimp hbc))

theorem bitAgreement_cover (a f x k : β) :
    _root_.biimp f x ≤ ((_root_.biimp a k)ᶜ ⊔ (_root_.biimp f k)ᶜ) ⊔ _root_.biimp a x := by
  have h : _root_.biimp f x ≤ imp (_root_.biimp a k)
      (imp (_root_.biimp f k) (_root_.biimp a x)) := by
    rw [← _root_.deduction, ← _root_.deduction]
    apply bitAgreement_trans (inf_le_left.trans inf_le_right)
    apply bitAgreement_trans (biimp_symm.mp inf_le_right)
    exact inf_le_left.trans inf_le_left
  simpa only [imp, sup_assoc] using h

variable {I : Type}

/-- At one position, a locally constant infinite-flip bit together with
infinite-flip disagreement makes finite-flip agreement null. -/
theorem flip_agreement_null_of_local_constant
    (Γ k : Algebra I) (U W : bSet (Algebra I) → Algebra I)
    (x a f : bSet (Algebra I) → Algebra I) (tail : bSet (Algebra I) → bSet (Algebra I))
    (hcomp : ∀ r, a (tail r) = f r)
    (hWU : ∀ r, Γ ⊓ W r ≤ U r) (htail : ∀ r, Γ ⊓ W r ≤ W (tail r))
    (hconstant : Γ ≤ categoryNullValue (fun r => W r ⊓ (_root_.biimp (a r) k)ᶜ))
    (htransport : categoryNullValue (fun r => W r ⊓ (_root_.biimp (a r) k)ᶜ) ≤
      categoryNullValue (fun r => W (tail r) ⊓ (_root_.biimp (a (tail r)) k)ᶜ))
    (hdisagree : Γ ≤ categoryNullValue (fun r => U r ⊓ _root_.biimp (a r) (x r))) :
    Γ ≤ categoryNullValue (fun r => W r ⊓ _root_.biimp (f r) (x r)) := by
  let E := fun r => W r ⊓ (_root_.biimp (a r) k)ᶜ
  let B := fun r => U r ⊓ _root_.biimp (a r) (x r)
  have hnull : Γ ≤ categoryNullValue (fun r => (E r ⊔ E (tail r)) ⊔ B r) := by
    rw [categoryNullValue_sup, categoryNullValue_sup]
    exact le_inf (le_inf hconstant (hconstant.trans htransport)) hdisagree
  apply (le_inf le_rfl hnull).trans
  apply categoryNullValue_mono_below
  intro r
  have hh : Γ ⊓ (W r ⊓ _root_.biimp (f r) (x r)) ≤
      (Γ ⊓ W r) ⊓ (((_root_.biimp (a r) k)ᶜ ⊔ (_root_.biimp (f r) k)ᶜ) ⊔
        _root_.biimp (a r) (x r)) :=
    le_inf (le_inf inf_le_left (inf_le_right.trans inf_le_left))
      ((inf_le_right.trans inf_le_right).trans (bitAgreement_cover (a r) (f r) (x r) k))
  rw [inf_sup_left, inf_sup_left] at hh
  apply hh.trans
  apply sup_le_sup
  · apply sup_le_sup
    · exact inf_le_inf_right _ inf_le_right
    · change (Γ ⊓ W r) ⊓ (_root_.biimp (f r) k)ᶜ ≤
        W (tail r) ⊓ (_root_.biimp (a (tail r)) k)ᶜ
      rw [hcomp]
      exact inf_le_inf_right _ (htail r)
  · exact inf_le_inf_right _ (hWU r)

end Scotts.Cohen
end Mod_Scotts_Cohen_BooleanFlipCoverCore

section Mod_Scotts_Cohen_RealInputPermutations
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! Permutations of a real's natural-number coordinates preserve genericity
over each actual base and hence preserve the Boolean category nullity value. -/

namespace Scotts.Cohen

open Set bSet Lattice Scotts.Forcing OpenReading
open scoped Flypitch

noncomputable def permuteCondition (π : ℕ ≃ ℕ) (p : Condition ℕ) : Condition ℕ where
  positive := p.positive.map π.toEmbedding
  negative := p.negative.map π.toEmbedding
  disjoint := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hi
    obtain ⟨b, hb, hab⟩ := Finset.mem_map.mp hj
    exact Finset.disjoint_left.mp p.disjoint ha ((π.injective hab) ▸ hb)

theorem permuteCondition_inverse (π : ℕ ≃ ℕ) (p : Condition ℕ) :
    permuteCondition π.symm (permuteCondition π p) = p := by
  cases p with
  | mk p n h =>
    simp only [permuteCondition]
    congr 1 <;> ext i <;> simp only [Finset.mem_map, Equiv.toEmbedding_apply,
      exists_exists_and_eq_and, Equiv.symm_apply_apply, exists_eq_right]

noncomputable def conditionPermutation (π : ℕ ≃ ℕ) : Condition ℕ ≃ Condition ℕ where
  toFun := permuteCondition π
  invFun := permuteCondition π.symm
  left_inv := permuteCondition_inverse π
  right_inv p := by simpa only [Equiv.symm_symm] using permuteCondition_inverse π.symm p

theorem permuteCondition_value (π : ℕ ≃ ℕ) (p : Condition ℕ) :
    (permuteCondition π p).value = cohenReindex π p.value := by
  apply Subtype.ext
  ext x
  change (x ∈ (permuteCondition π p).cylinder) ↔ (π ⁻¹' x : Set ℕ) ∈ p.cylinder
  rw [Condition.mem_cylinder, Condition.mem_cylinder]
  constructor
  · intro h
    exact ⟨fun i hi => h.1 (Finset.mem_map.mpr ⟨i, hi, rfl⟩),
      fun i hi => h.2 (Finset.mem_map.mpr ⟨i, hi, rfl⟩)⟩
  · intro h
    constructor
    · intro i hi
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hi
      exact h.1 ha
    · intro i hi
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hi
      exact h.2 ha

theorem conditionPermutation_order (π : ℕ ≃ ℕ) (p q : Condition ℕ) :
    (conditionPermutation π p).value ≤ (conditionPermutation π q).value ↔ p.value ≤ q.value := by
  change (permuteCondition π p).value ≤ (permuteCondition π q).value ↔ _
  rw [permuteCondition_value, permuteCondition_value]
  exact (cohenReindex π).le_iff_le

variable {α β : Type} [NontrivialCompleteBooleanAlgebra α]
  [NontrivialCompleteBooleanAlgebra β]

theorem reindexReal_pattern (π : ℕ ≃ ℕ) (r : bSet β) (q : Condition ℕ) :
    bitPattern (nameBits (reindexReal π r)) (conditionPermutation π.symm q) =
      bitPattern (nameBits r) q := by
  change (q.positive.map π.symm.toEmbedding).inf (nameBits (reindexReal π r)) ⊓
    (q.negative.map π.symm.toEmbedding).inf (fun n => (nameBits (reindexReal π r) n)ᶜ) = _
  simp only [Finset.inf_map, Function.comp_def, reindexReal, nameBits_realName, Equiv.toEmbedding_apply,
    Equiv.apply_symm_apply, bitPattern]

theorem relative_generic_reindex (j : CompleteLatticeHom α β)
    (π : ℕ ≃ ℕ) (r : bSet β) (hr : MeetsBaseDenseNames j r) :
    MeetsBaseDenseNames j (reindexReal π r) :=
  relative_generic_transform j (conditionPermutation π.symm) (conditionPermutation_order π.symm)
    r (reindexReal π r) hr (fun q => (reindexReal_pattern π r q).symm)

theorem reindexReal_equiv_inverse (π : ℕ ≃ ℕ) (r : bSet β) {Γ : β}
    (hr : Γ ≤ r ⊆ᴮ omega) : Γ ≤ reindexReal π (reindexReal π.symm r) =ᴮ r := by
  have he : reindexReal π (reindexReal π.symm r) = realName (nameBits r) := by
    simp only [reindexReal, nameBits_realName, Equiv.symm_apply_apply]
  rw [he]
  exact bv_symm (eq_realName_of_subset_omega hr)

variable {I : Type} [Uncountable I]

theorem categoryNullValue_reindex (π : ℕ ≃ ℕ)
    (E : bSet (Algebra I) → Algebra I) (hE : B_ext E) :
    categoryNullValue (fun r => E (reindexReal π r)) = categoryNullValue E := by
  apply le_antisymm
  · apply iSup_le
    intro s
    obtain ⟨e, he, hcr, _⟩ := exists_fresh_coordinateReal s.val s.property
    apply le_trans _ (nullOverValue_le_categoryNullValue s.val s.property E)
    apply le_nullOverValue_of_top_tests (coordinateHom s.val) E hE (coordinateReal e) hcr
      (relativeGenericOver_coordinateReal s.val e he)
    intro r hr hg
    have htr : (⊤ : Algebra I) ≤ reindexReal π.symm r ⊆ᴮ omega := realName_subset_omega _
    have htg : (⊤ : Algebra I) ≤ baseGenericValue (coordinateHom s.val) (reindexReal π.symm r) :=
      (baseGenericValue_top_iff _ _).mpr (relative_generic_reindex _ π.symm r hg)
    have havoid := (le_inf le_rfl (le_top.trans (le_inf htr htg))).trans
      ((le_nullOverValue_iff (coordinateHom s.val) (fun r => E (reindexReal π r)) _).mp le_rfl
        (reindexReal π.symm r))
    have heq := ext_inf_eq_of_eq hE _ r ⊤ (reindexReal_equiv_inverse π r hr)
    simp only [top_inf_eq] at heq
    rwa [heq] at havoid
  · apply categoryNullValue_transform_le (reindexReal π)
      (fun r t => reindexReal_congr π le_rfl)
      (fun r => realName_subset_omega _)
      (fun s _ r hr => relative_generic_reindex (coordinateHom s) π r hr) E hE

end Scotts.Cohen
end Mod_Scotts_Cohen_RealInputPermutations

section Mod_Scotts_Cohen_RealInputToggles
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! Arbitrary ground bit masks, finite or infinite, preserve the actual
Boolean category nullity value. No regularity of arbitrary ambient sets is
assumed; the predicate is only required to respect Boolean name equality. -/

namespace Scotts.Cohen

open Set bSet Lattice Scotts.Forcing OpenReading
open scoped Flypitch Classical

noncomputable def flipCondition (A : Set ℕ) (p : Condition ℕ) : Condition ℕ := by
  classical
  refine ⟨p.positive.filter (· ∉ A) ∪ p.negative.filter (· ∈ A),
    p.negative.filter (· ∉ A) ∪ p.positive.filter (· ∈ A), ?_⟩
  apply Finset.disjoint_left.mpr
  intro n hn hm
  simp only [Finset.mem_union, Finset.mem_filter] at hn hm
  rcases hn with ⟨hn, ha⟩ | ⟨hn, ha⟩ <;> rcases hm with ⟨hm, hb⟩ | ⟨hm, hb⟩
  · exact Finset.disjoint_left.mp p.disjoint hn hm
  · exact ha hb
  · exact hb ha
  · exact Finset.disjoint_left.mp p.disjoint hm hn

theorem flipCondition_involutive (A : Set ℕ) (p : Condition ℕ) :
    flipCondition A (flipCondition A p) = p := by
  classical
  cases p with
  | mk p n h =>
    simp only [flipCondition]
    congr 1 <;> ext i <;> by_cases hi : i ∈ A <;> simp [hi]

noncomputable def conditionFlip (A : Set ℕ) : Condition ℕ ≃ Condition ℕ where
  toFun := flipCondition A
  invFun := flipCondition A
  left_inv := flipCondition_involutive A
  right_inv := flipCondition_involutive A

theorem flipCondition_value (A : Set ℕ) (p : Condition ℕ) :
    (flipCondition A p).value = toggleAuto A p.value := by
  classical
  apply Subtype.ext
  ext x
  change (x ∈ (flipCondition A p).cylinder) ↔ toggle A x ∈ p.cylinder
  rw [Condition.mem_cylinder, Condition.mem_cylinder]
  constructor
  · intro h
    constructor
    · intro n hn
      by_cases ha : n ∈ A
      · have hh := h.2 (Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hn, ha⟩)))
        simpa [toggle, ha] using hh
      · have hh := h.1 (Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hn, ha⟩)))
        simpa [toggle, ha] using hh
    · intro n hn
      by_cases ha : n ∈ A
      · have hh := h.1 (Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hn, ha⟩)))
        simpa [toggle, ha] using hh
      · have hh := h.2 (Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hn, ha⟩)))
        simpa [toggle, ha] using hh
  · intro h
    constructor
    · intro n hn
      change n ∈ p.positive.filter (· ∉ A) ∪ p.negative.filter (· ∈ A) at hn
      simp only [Finset.mem_union, Finset.mem_filter] at hn
      rcases hn with ⟨hn, ha⟩ | ⟨hn, ha⟩
      · simpa [toggle, ha] using h.1 hn
      · simpa [toggle, ha] using h.2 hn
    · intro n hn
      change n ∈ p.negative.filter (· ∉ A) ∪ p.positive.filter (· ∈ A) at hn
      simp only [Finset.mem_union, Finset.mem_filter] at hn
      rcases hn with ⟨hn, ha⟩ | ⟨hn, ha⟩
      · simpa [toggle, ha] using h.2 hn
      · simpa [toggle, ha] using h.1 hn

theorem conditionFlip_order (A : Set ℕ) (p q : Condition ℕ) :
    (conditionFlip A p).value ≤ (conditionFlip A q).value ↔ p.value ≤ q.value := by
  change (flipCondition A p).value ≤ (flipCondition A q).value ↔ _
  rw [flipCondition_value, flipCondition_value]
  exact (toggleAuto A).le_iff_le

variable {α β : Type} [NontrivialCompleteBooleanAlgebra α]
  [NontrivialCompleteBooleanAlgebra β]

noncomputable def toggleReal (A : Set ℕ) (r : bSet β) : bSet β := by
  classical
  exact realName (fun n => if n ∈ A then (nameBits r n)ᶜ else nameBits r n)

@[simp] theorem toggleReal_bits (A : Set ℕ) (r : bSet β) (n : ℕ) :
    nameBits (toggleReal A r) n = if n ∈ A then (nameBits r n)ᶜ else nameBits r n := by
  classical
  unfold toggleReal
  exact nameBits_realName _ _

theorem toggleReal_real (A : Set ℕ) (r : bSet β) : (⊤ : β) ≤ toggleReal A r ⊆ᴮ omega :=
  realName_subset_omega _

theorem toggleReal_congr (A : Set ℕ) {r t : bSet β} {Γ : β}
    (h : Γ ≤ r =ᴮ t) : Γ ≤ toggleReal A r =ᴮ toggleReal A t := by
  classical
  apply realName_eq_below
  intro n
  by_cases hn : n ∈ A
  · simp only [hn, ite_true]
    exact ext_inf_eq_of_eq (B_ext_neg (h := B_ext_mem_right)) r t Γ h
  · simp only [hn, ite_false]
    exact ext_inf_eq_of_eq B_ext_mem_right r t Γ h

theorem toggleReal_twice (A : Set ℕ) (r : bSet β) :
    toggleReal A (toggleReal A r) = realName (nameBits r) := by
  classical
  unfold toggleReal
  congr 1
  funext n
  by_cases hn : n ∈ A <;> simp only [nameBits_realName, hn, ite_true, ite_false, compl_compl]

theorem bitPattern_le_toggle (A : Set ℕ) (r : bSet β) (q : Condition ℕ) :
    bitPattern (nameBits r) q ≤ bitPattern (nameBits (toggleReal A r)) (flipCondition A q) := by
  classical
  apply le_inf
  · apply Finset.le_inf
    intro n hn
    change n ∈ q.positive.filter (· ∉ A) ∪ q.negative.filter (· ∈ A) at hn
    simp only [Finset.mem_union, Finset.mem_filter] at hn
    rcases hn with ⟨hn, ha⟩ | ⟨hn, ha⟩
    · rw [toggleReal_bits, if_neg ha]; exact bitPattern_le_pos _ _ hn
    · rw [toggleReal_bits, if_pos ha]; exact bitPattern_le_neg _ _ hn
  · apply Finset.le_inf
    intro n hn
    change n ∈ q.negative.filter (· ∉ A) ∪ q.positive.filter (· ∈ A) at hn
    simp only [Finset.mem_union, Finset.mem_filter] at hn
    rcases hn with ⟨hn, ha⟩ | ⟨hn, ha⟩
    · rw [toggleReal_bits, if_neg ha]; exact bitPattern_le_neg _ _ hn
    · rw [toggleReal_bits, if_pos ha, compl_compl]; exact bitPattern_le_pos _ _ hn

theorem toggleReal_pattern (A : Set ℕ) (r : bSet β) (q : Condition ℕ) :
    bitPattern (nameBits r) q = bitPattern (nameBits (toggleReal A r)) (conditionFlip A q) := by
  apply le_antisymm (bitPattern_le_toggle A r q)
  have h := bitPattern_le_toggle A (toggleReal A r) (flipCondition A q)
  have he : nameBits (realName (nameBits r)) = nameBits r := funext (nameBits_realName _)
  simpa only [flipCondition_involutive, toggleReal_twice, he] using h

theorem relative_generic_toggle (j : CompleteLatticeHom α β) (A : Set ℕ)
    (r : bSet β) (hr : MeetsBaseDenseNames j r) : MeetsBaseDenseNames j (toggleReal A r) :=
  relative_generic_transform j (conditionFlip A) (conditionFlip_order A) r (toggleReal A r) hr
    (toggleReal_pattern A r)

variable {I : Type} [Uncountable I]

set_option maxHeartbeats 800000 in
theorem categoryNullValue_toggle (A : Set ℕ)
    (E : bSet (Algebra I) → Algebra I) (hE : B_ext E) :
    categoryNullValue (fun r => E (toggleReal A r)) = categoryNullValue E := by
  apply le_antisymm
  · apply iSup_le
    intro s
    obtain ⟨e, he, hcr, _⟩ := exists_fresh_coordinateReal s.val s.property
    apply le_trans _ (nullOverValue_le_categoryNullValue s.val s.property E)
    apply le_nullOverValue_of_top_tests (coordinateHom s.val) E hE (coordinateReal e) hcr
      (relativeGenericOver_coordinateReal s.val e he)
    intro r hr hg
    have htg : (⊤ : Algebra I) ≤ baseGenericValue (coordinateHom s.val) (toggleReal A r) :=
      (baseGenericValue_top_iff _ _).mpr (relative_generic_toggle _ A r hg)
    have havoid := (le_inf le_rfl (le_top.trans (le_inf (toggleReal_real A r) htg))).trans
      ((le_nullOverValue_iff (coordinateHom s.val) (fun r => E (toggleReal A r)) _).mp le_rfl (toggleReal A r))
    have heq : (⊤ : Algebra I) ≤ toggleReal A (toggleReal A r) =ᴮ r := by
      rw [toggleReal_twice]
      exact bv_symm (eq_realName_of_subset_omega hr)
    have hev := ext_inf_eq_of_eq hE _ r ⊤ heq
    simp only [top_inf_eq] at hev
    rwa [hev] at havoid
  · apply categoryNullValue_transform_le (toggleReal A)
      (fun r t => toggleReal_congr A le_rfl) (toggleReal_real A)
      (fun s _ r hr => relative_generic_toggle (coordinateHom s) A r hr) E hE

end Scotts.Cohen
end Mod_Scotts_Cohen_RealInputToggles

section Mod_Scotts_Cohen_BooleanKuratowskiUlam
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! The all-sections-null implication of Kuratowski--Ulam in the actual
Boolean category calculus. A second fresh coordinate real is chosen after
the first section's actual countable nullity base has been obtained. All
real quantifiers and all conditions remain explicit. -/

namespace Scotts.Cohen

open Set bSet Lattice Scotts.Forcing OpenReading
open scoped Flypitch

variable {I : Type}

noncomputable def pairPredicate
    (R : bSet (Algebra I) → bSet (Algebra I) → Algebra I) (z : bSet (Algebra I)) : Algebra I :=
  R (realPairRow false z) (realPairRow true z)

theorem pairPredicate_ext (R : bSet (Algebra I) → bSet (Algebra I) → Algebra I)
    (hl : ∀ y, B_ext (fun x => R x y)) (hr : ∀ x, B_ext (R x)) : B_ext (pairPredicate R) := by
  intro z t
  have h0 := reindexReal_congr (fun n => realPairIndex (false, n)) (Γ := z =ᴮ t) le_rfl
  have h1 := reindexReal_congr (fun n => realPairIndex (true, n)) (Γ := z =ᴮ t) le_rfl
  have hx := (le_inf (inf_le_left.trans h0) inf_le_right).trans
    (hl (realPairRow true z) (realPairRow false z) (realPairRow false t))
  exact (le_inf (inf_le_left.trans h1) hx).trans
    (hr (realPairRow false t) (realPairRow true z) (realPairRow true t))

theorem pairPredicate_code (R : bSet (Algebra I) → bSet (Algebra I) → Algebra I)
    (hl : ∀ y, B_ext (fun x => R x y)) (hr : ∀ x, B_ext (R x))
    (r : Bool → bSet (Algebra I)) (hreal : ∀ b, (⊤ : Algebra I) ≤ r b ⊆ᴮ omega) :
    pairPredicate R (realPairCode r) = R (r false) (r true) := by
  have h0 := ext_inf_eq_of_eq (hl (realPairRow true (realPairCode r)))
    _ _ ⊤ (realPairRow_code r hreal false)
  have h1 := ext_inf_eq_of_eq (hr (r false)) _ _ ⊤ (realPairRow_code r hreal true)
  simp only [top_inf_eq] at h0 h1
  exact h0.trans h1

theorem coordinateReal_pattern (e : ℕ ↪ I) (q : Condition ℕ) :
    bitPattern (nameBits (coordinateReal e)) q = coordinateRealHom e q.value := by
  rw [← patternValue_eq_bitPattern]
  exact patternValue_of_hom_bits (coordinateRealHom e) (coordinateReal e)
    (fun n => by rw [coordinateReal, nameBits_realName, coordinateRealHom_coordinateBit]) q

theorem coordinateReal_pattern_pos (e : ℕ ↪ I) (q : Condition ℕ) :
    ⊥ < bitPattern (nameBits (coordinateReal e)) q := by
  rw [coordinateReal_pattern]
  apply bot_lt_iff_ne_bot.mpr
  intro hz
  exact (ne_of_gt q.value_pos) ((coordinateRealHom_injective e)
    (hz.trans (map_bot (coordinateRealHom e)).symm))

theorem coordinateReal_pattern_support (e : ℕ ↪ I) (q : Condition ℕ) :
    Supports (Set.range e) (bitPattern (nameBits (coordinateReal e)) q).val := by
  rw [coordinateReal_pattern]
  exact coordinateProjection_preimage_supported _ _

variable {α : Type} [NontrivialCompleteBooleanAlgebra α] [Uncountable I]

/-- Conditional all-sections nullity implies nullity of the coded pair
relation, once its actual all-generic open reading has been supplied. -/
theorem category_null_of_null_sections
    (j : CompleteLatticeHom α (Algebra I)) (s : Set I) (hs : s.Countable)
    (hj : ∀ a, Supports s (j a).val)
    (R : bSet (Algebra I) → bSet (Algebra I) → Algebra I)
    (hl : ∀ y, B_ext (fun x => R x y)) (hr : ∀ x, B_ext (R x))
    (d : Condition ℕ → α)
    (hread : ∀ z : bSet (Algebra I), (⊤ : Algebra I) ≤ z ⊆ᴮ omega →
      MeetsBaseDenseNames j z → pairPredicate R z = ⨆ q, j (d q) ⊓ bitPattern (nameBits z) q)
    (Δ : Algebra I)
    (hsections : ∀ x : bSet (Algebra I), (⊤ : Algebra I) ≤ x ⊆ᴮ omega →
      Δ ≤ categoryNullValue (R x)) :
    Δ ≤ categoryNullValue (pairPredicate R) := by
  classical
  rw [categoryNullValue_eq_compl_of_reading j s hs hj _ (pairPredicate_ext R hl hr) d hread]
  apply le_compl_iff_disjoint_right.mpr
  apply disjoint_iff_inf_le.mpr
  rw [inf_iSup_eq]
  apply iSup_le
  intro q
  let Γ := Δ ⊓ j (d q)
  by_contra hzero
  have hΓ : ⊥ < Γ := bot_lt_iff_ne_bot.mpr (fun hz => hzero hz.le)
  obtain ⟨u, hu, hΓsupport⟩ := exists_countable_support Γ
  obtain ⟨e, he, hxr, _⟩ := exists_fresh_coordinateReal (s ∪ u) (hs.union hu)
  let x := coordinateReal e
  let px := bitPattern (nameBits x) (realPairCondition q false)
  have hue : Disjoint u (Set.range e) := by
    apply Set.disjoint_left.mpr
    rintro i hi ⟨n, rfl⟩
    exact he n (Or.inr hi)
  have hxpos : ⊥ < Γ ⊓ px := supported_inf_pos hue hΓsupport
    (coordinateReal_pattern_support e _) hΓ (coordinateReal_pattern_pos e _)
  obtain ⟨t, ht, hnull⟩ := exists_base_categoryNullValue (R x)
  have hnullt : Δ ≤ nullOverValue (coordinateHom t) (R x) := (hsections x hxr).trans hnull.le
  obtain ⟨f, hf, hyr, _⟩ := exists_fresh_coordinateReal (((s ∪ u) ∪ Set.range e) ∪ t)
    (((hs.union hu).union (Set.countable_range e)).union ht)
  let y := coordinateReal f
  let py := bitPattern (nameBits y) (realPairCondition q true)
  have hfy : (⊤ : Algebra I) ≤ baseGenericValue (coordinateHom t) y :=
    (baseGenericValue_top_iff _ _).mpr
      (relativeGenericOver_coordinateReal t f (fun n hn => hf n (Or.inr hn)))
  have havoid : Δ ≤ (R x y)ᶜ :=
    (le_inf hnullt (le_top.trans (le_inf hyr hfy))).trans
      ((le_nullOverValue_iff (coordinateHom t) (R x) _).mp le_rfl y)
  have huf : Disjoint (u ∪ Set.range e) (Set.range f) := by
    apply Set.disjoint_left.mpr
    rintro i hi ⟨n, rfl⟩
    rcases hi with hi | hi
    · exact hf n (Or.inl (Or.inl (Or.inr hi)))
    · exact hf n (Or.inl (Or.inr hi))
  have hpositive : ⊥ < (Γ ⊓ px) ⊓ py := supported_inf_pos huf
    ((hΓsupport.mono Set.subset_union_left).inter
      ((coordinateReal_pattern_support e _).mono Set.subset_union_right))
    (coordinateReal_pattern_support f _) hxpos (coordinateReal_pattern_pos f _)
  have hef : Disjoint (Set.range e) (Set.range f) := huf.mono_left Set.subset_union_right
  let rs : Bool → bSet (Algebra I) := fun b => if b then y else x
  let z := realPairCode rs
  have hzreal : (⊤ : Algebra I) ≤ z ⊆ᴮ omega := realPairCode_real rs
  have hzgs : MeetsBaseDenseNames (coordinateHom s) z :=
    realPairCode_coordinate_generic s e f hef (fun n hn => he n (Or.inl hn))
      (fun n hn => hf n (Or.inl (Or.inl (Or.inl hn))))
  have hzgj : MeetsBaseDenseNames j z := (baseGenericValue_top_iff _ _).mp
    (((baseGenericValue_top_iff _ _).mpr hzgs).trans (baseGenericValue_le_supportedHom j s hj z))
  have hzR : pairPredicate R z = R x y := pairPredicate_code R hl hr rs (fun b => by
    cases b <;> first | exact hxr | exact hyr)
  have hinside : (Γ ⊓ px) ⊓ py ≤ R x y := by
    rw [← hzR, hread z hzreal hzgj]
    apply le_iSup_of_le q
    apply le_inf (inf_le_left.trans (inf_le_left.trans inf_le_right))
    have hpat : px ⊓ py ≤ bitPattern (nameBits z) q := bitPattern_pair_rows_le rs q
    exact (le_inf (inf_le_left.trans inf_le_right) inf_le_right).trans hpat
  exact not_le_of_gt hpositive
    ((le_inf ((inf_le_left.trans (inf_le_left.trans inf_le_left)).trans havoid) hinside).trans_eq
      compl_inf_eq_bot)

end Scotts.Cohen
end Mod_Scotts_Cohen_BooleanKuratowskiUlam

section Mod_Scotts_Cohen_ProductRealPairGenerics
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Actual pairs of fresh reals over product bases

Pair coding and extensionality work in the actual Boolean universe. Two
disjoint coordinate reals are one interleaved coordinate real and therefore
meet every dense-family name over the enlarged product base. Finite patterns
are identified with their genuine right-factor values.
-/

namespace Scotts.Cohen.ProductRealPairGenerics

open Set bSet Flypitch Flypitch.RegularOpens Scotts.Forcing
open ProductAlgebra ProductCoordinateFactors OpenReading
open scoped Flypitch

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

noncomputable def pairPredicate (R : bSet β → bSet β → β) (z : bSet β) : β :=
  R (realPairRow false z) (realPairRow true z)

theorem pairPredicate_ext (R : bSet β → bSet β → β)
    (hl : ∀ y, B_ext (fun x => R x y)) (hr : ∀ x, B_ext (R x)) : B_ext (pairPredicate R) := by
  intro z t
  have h0 := reindexReal_congr (fun n => realPairIndex (false, n)) (Γ := z =ᴮ t) le_rfl
  have h1 := reindexReal_congr (fun n => realPairIndex (true, n)) (Γ := z =ᴮ t) le_rfl
  have hx := (le_inf (inf_le_left.trans h0) inf_le_right).trans
    (hl (realPairRow true z) (realPairRow false z) (realPairRow false t))
  exact (le_inf (inf_le_left.trans h1) hx).trans
    (hr (realPairRow false t) (realPairRow true z) (realPairRow true t))

theorem pairPredicate_code (R : bSet β → bSet β → β)
    (hl : ∀ y, B_ext (fun x => R x y)) (hr : ∀ x, B_ext (R x))
    (r : Bool → bSet β) (hreal : ∀ b, (⊤ : β) ≤ r b ⊆ᴮ omega) :
    pairPredicate R (realPairCode r) = R (r false) (r true) := by
  have h0 := ext_inf_eq_of_eq (hl (realPairRow true (realPairCode r)))
    _ _ ⊤ (realPairRow_code r hreal false)
  have h1 := ext_inf_eq_of_eq (hr (r false)) _ _ ⊤ (realPairRow_code r hreal true)
  simp only [top_inf_eq] at h0 h1
  exact h0.trans h1

variable {I X : Type} [TopologicalSpace X] [Nonempty X]

noncomputable def coordinateReal (e : ℕ ↪ I) : bSet (ProductAlgebra.Algebra X (Set I)) :=
  realName (fun n => rightHom (coordinateBit (e n)))

theorem coordinateReal_real (e : ℕ ↪ I) :
    (⊤ : ProductAlgebra.Algebra X (Set I)) ≤ coordinateReal e ⊆ᴮ omega :=
  realName_subset_omega _

theorem coordinateReal_pattern (e : ℕ ↪ I) (q : Condition ℕ) :
    bitPattern (nameBits (coordinateReal (X := X) e)) q =
      rightHom (coordinateRealHom e q.value) := by
  rw [← patternValue_eq_bitPattern]
  exact patternValue_of_hom_bits ((rightHom (X := X)).comp (coordinateRealHom e))
    (coordinateReal e) (fun n => by
      simp only [coordinateReal, nameBits_realName, CompleteLatticeHom.comp_apply,
        coordinateRealHom_coordinateBit]) q

theorem coordinate_pattern_source_pos (e : ℕ ↪ I) (q : Condition ℕ) :
    ⊥ < coordinateRealHom e q.value := by
  apply bot_lt_iff_ne_bot.mpr
  intro hz
  exact (ne_of_gt q.value_pos) ((coordinateRealHom_injective e)
    (hz.trans (map_bot (coordinateRealHom e)).symm))

theorem coordinateReal_pattern_pos (e : ℕ ↪ I) (q : Condition ℕ) :
    ⊥ < bitPattern (nameBits (coordinateReal (X := X) e)) q := by
  rw [coordinateReal_pattern]
  apply bot_lt_iff_ne_bot.mpr
  intro hz
  exact (ne_of_gt (coordinate_pattern_source_pos e q))
    (rightHom_injective (X := X) (hz.trans (map_bot (rightHom (X := X))).symm))

theorem coordinateReal_pattern_source_support (e : ℕ ↪ I) (q : Condition ℕ) :
    Supports (Set.range e) (coordinateRealHom e q.value).val :=
  coordinateProjection_preimage_supported _ _

theorem rectangle_inf_pattern_pos (a : RegularOpens X) (b : Scotts.Cohen.Algebra I)
    (ha : ⊥ < a) (hb : ⊥ < b) (T : Set I) (hbT : Supports T b.val)
    (e : ℕ ↪ I) (he : Disjoint T (Set.range e)) (q : Condition ℕ) :
    ⊥ < rectangle a b ⊓ bitPattern (nameBits (coordinateReal (X := X) e)) q := by
  rw [coordinateReal_pattern]
  have hp : ⊥ < b ⊓ coordinateRealHom e q.value :=
    supported_inf_pos he hbT (coordinateReal_pattern_source_support e q) hb
      (coordinate_pattern_source_pos e q)
  have h := (rectangle_pos_iff a (b ⊓ coordinateRealHom e q.value)).mpr ⟨ha, hp⟩
  simpa only [rectangle, map_inf, inf_assoc] using h

theorem realPairCode_coordinateReals (e f : ℕ ↪ I)
    (h : Disjoint (Set.range e) (Set.range f)) :
    realPairCode (fun b => if b then coordinateReal (X := X) f else coordinateReal e) =
      coordinateReal (pairCoordinateEmbedding e f h) := by
  unfold realPairCode coordinateReal
  congr 1
  funext k
  change nameBits (if (realPairIndex.symm k).1
      then realName (fun n => rightHom (coordinateBit (f n)))
      else realName (fun n => rightHom (coordinateBit (e n)))) (realPairIndex.symm k).2 =
    rightHom (coordinateBit (if (realPairIndex.symm k).1
      then f (realPairIndex.symm k).2 else e (realPairIndex.symm k).2))
  cases hc : (realPairIndex.symm k).1 <;>
    simp only [Bool.false_eq_true, ↓reduceIte, nameBits_realName]

/-- The pair is generic over all actual names in the enlarged product base,
not just over its old right-coordinate factor. -/
theorem realPairCode_coordinate_generic (S : Set I) (e f : ℕ ↪ I)
    (h : Disjoint (Set.range e) (Set.range f))
    (he : ∀ n, e n ∉ S) (hf : ∀ n, f n ∉ S) :
    MeetsBaseDenseNames (embedding (X := X) S)
      (realPairCode (fun b => if b then coordinateReal f else coordinateReal e)) := by
  rw [realPairCode_coordinateReals e f h]
  exact ProductFreshGenerics.fresh_real_meets_base_dense_names S _
    (pairCoordinateEmbedding_fresh S e f h he hf)

end Scotts.Cohen.ProductRealPairGenerics
end Mod_Scotts_Cohen_ProductRealPairGenerics

section Mod_Scotts_Cohen_ProductFormulaCategoryReading
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! An actual locally invariant formula and reference-factor reading give
conditional category decision. The comparison with all generic inputs uses
constructed complete joint maps and full relative automorphisms. -/

namespace Scotts.Cohen.ProductCategoryIdeal

set_option backward.isDefEq.respectTransparency false

open Set bSet Fol Flypitch Flypitch.RegularOpens Scotts.Forcing
open ProductAlgebra ProductRelativeAutomorphisms ProductCoordinateFactors
open GroundStructure OpenReading ProductAllGenericTruth
open scoped Flypitch

variable {I X : Type} [Uncountable I] [TopologicalSpace X] [Nonempty X]

theorem formula_local_decision_of_reference {D : Set (RegularOpens X)} (hD : DenseOmegaClosed D)
    (S : Set I) (hS : S.Countable) (t : Set S)
    (ρ : Scotts.Cohen.Algebra ℕ ≃o Scotts.Cohen.Algebra {i : S // i ∉ t})
    (Δ : ProductAlgebra.Algebra X (Set I))
    {n : ℕ} (φ : bounded_formula language (n + 1))
    (w : DVec (bSet (ProductAlgebra.Algebra X (Set I))) n)
    (hfixed : ∀ σ : leftFixer X (Set I),
      (∀ a : ProductAlgebra.Algebra X (Set t), σ.val (baseHom S t a) = baseHom S t a) →
      σ.val Δ = Δ ∧ ∀ i : Fin n, Δ ≤ mapName σ.val (w.nth i.val i.isLt) =ᴮ w.nth i.val i.isLt)
    (b : ProductAlgebra.Algebra X (Set S))
    (hb : Δ ⊓ realize φ (.cons (homName (embedding S)
      (realName (fun n => realHom t ρ (coordinateBit n)))) w) = Δ ⊓ embedding S b) :
    Δ ⊓ (nullValue (fun r => realize φ (.cons r w)))ᶜ ≤ ⨆ q : Condition ℕ,
      nullValue (fun r => bitPattern (nameBits r) q ⊓ (realize φ (.cons r w))ᶜ) := by
  apply local_decision_of_factor_reading_below S hS (embedding t)
    (fun r => realize φ (.cons r w)) (realize_first_ext φ w)
    (productSection (embedding t) (realHom t ρ) b) Δ
  intro r hr hg
  have ht := all_generic_open_reading_below hD S hS t ρ Δ φ w hfixed b hb r hr hg
  simpa only [productOpenName, homName_conditionFamilyName, openValue_conditionFamilyName,
    patternValue_eq_bitPattern, baseHom, CompleteLatticeHom.comp_apply] using ht

end Scotts.Cohen.ProductCategoryIdeal
end Mod_Scotts_Cohen_ProductFormulaCategoryReading

section Mod_Scotts_Forcing_CandidateValues
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Consequences of the literal saturated-aleph-one candidate formula in an
arbitrary CCC Boolean algebra. No Cohen presentation or external CH is needed. -/

open Fol bSet Lattice Erdos501.FOL
open scoped Flypitch

namespace Scotts.Forcing.CandidateValues

open BooleanArithmeticTruth

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

set_option backward.isDefEq.respectTransparency false

noncomputable def value (C : Code β) : β :=
  boolean_realize_bounded_formula (S := V β)
    (.cons C.mul (.cons C.add (.cons C.one (.cons C.zero (.cons C.domain .nil)))))
    (tr Scotts.Arithmetic.Isomorphisms.saturatedAlephOneFormula) .nil

theorem valid_of_candidate (C : Code β) : value C ≤ valid C := by
  unfold value
  simp only [Scotts.Arithmetic.Isomorphisms.saturatedAlephOneFormula,
    Scotts.Arithmetic.SaturatedExtensions.saturatedExtensionFormula, tr_inf,
    boolean_realize_bounded_formula_and]
  exact (inf_le_left.trans inf_le_left).trans_eq (validFormula_realize C)

theorem saturated_of_candidate (C : Code β) : value C ≤ ArithmeticRowValues.saturated C := by
  unfold value
  simp only [Scotts.Arithmetic.Isomorphisms.saturatedAlephOneFormula,
    Scotts.Arithmetic.SaturatedExtensions.saturatedExtensionFormula, tr_inf,
    boolean_realize_bounded_formula_and]
  exact (inf_le_left.trans (inf_le_right.trans inf_le_right)).trans_eq
    (ArithmeticRowValues.saturatedFormula_realize C)

theorem size_of_candidate (C : Code β) : value C ≤
    boolean_realize_bounded_formula (S := V β) (.cons C.domain .nil)
      (tr Scotts.FOL.SetCardinality.sizeAlephOneFormula) .nil := by
  unfold value
  rw [Scotts.Arithmetic.Isomorphisms.saturatedAlephOneFormula, tr_inf,
    boolean_realize_bounded_formula_and]
  apply inf_le_right.trans_eq
  change boolean_realize_bounded_formula (S := V β)
    (dvecOfCtx ![C.domain, C.zero, C.one, C.add, C.mul])
    (tr (Scotts.FOL.Composition.predicateF
      Scotts.FOL.SetCardinality.sizeAlephOneFormula ![varT 0] 5)) .nil = _
  rw [BooleanComposition.predicateF_one_realize]
  rfl

theorem sizeAlephOne_le_injects_of_omegaOne
    (hω : (⊤ : β) ≤ CardinalityPredicates.omegaOneValue
      (check (PSet.card_ex (Cardinal.aleph 1)))) (A : bSet β) :
    boolean_realize_bounded_formula (S := V β) (.cons A .nil)
      (tr Scotts.FOL.SetCardinality.sizeAlephOneFormula) .nil ≤
        injects_into A (check (PSet.card_ex (Cardinal.aleph 1))) := by
  rw [CardinalityPredicates.sizeAlephOneFormula_realize]
  apply iSup_le; intro o
  rw [inf_iSup_eq]
  apply iSup_le; intro f
  have he : CardinalityPredicates.omegaOneValue o ⊓
      (is_injective_function A o f ⊓ is_surj A o f) ≤
        o =ᴮ check (PSet.card_ex (Cardinal.aleph 1)) :=
    CardinalityPredicates.omegaOneValue_unique inf_le_left (le_top.trans hω)
  have hi := injects_into_of_injection_into
    (le_iSup_of_le f (show CardinalityPredicates.omegaOneValue o ⊓
      (is_injective_function A o f ⊓ is_surj A o f) ≤ is_injective_function A o f from
        inf_le_right.trans inf_le_left))
  exact (le_inf he hi).trans (B_ext_injects_into_right o (check (PSet.card_ex (Cardinal.aleph 1))))

theorem sizeAlephOne_le_injects (hccc : CCC β) (A : bSet β) :
    boolean_realize_bounded_formula (S := V β) (.cons A .nil)
      (tr Scotts.FOL.SetCardinality.sizeAlephOneFormula) .nil ≤
        injects_into A (check (PSet.card_ex (Cardinal.aleph 1))) := by
  apply sizeAlephOne_le_injects_of_omegaOne ?_ A
  simpa only [CardinalityPredicates.omegaOneFormula_realize] using
    CardinalityPredicates.check_omegaOneFormula hccc

theorem injects_of_candidate_of_omegaOne
    (hω : (⊤ : β) ≤ CardinalityPredicates.omegaOneValue
      (check (PSet.card_ex (Cardinal.aleph 1)))) (C : Code β) : value C ≤
    injects_into C.domain (check (PSet.card_ex (Cardinal.aleph 1))) :=
  (size_of_candidate C).trans (sizeAlephOne_le_injects_of_omegaOne hω C.domain)

theorem injects_of_candidate (hccc : CCC β) (C : Code β) : value C ≤
    injects_into C.domain (check (PSet.card_ex (Cardinal.aleph 1))) :=
  (size_of_candidate C).trans (sizeAlephOne_le_injects hccc C.domain)

theorem extract_of_omegaOne
    (hω : (⊤ : β) ≤ CardinalityPredicates.omegaOneValue
      (check (PSet.card_ex (Cardinal.aleph 1)))) (C : Code β) {Γ : β} (hc : Γ ≤ value C) :
    Γ ≤ valid C ∧ Γ ≤ ArithmeticRowValues.saturated C ∧
      Γ ≤ injects_into C.domain (check (PSet.card_ex (Cardinal.aleph 1))) ∧
        ∃ f : bSet β, Γ ≤ ElementaryMapValues.value canonical C f :=
  ⟨hc.trans (valid_of_candidate C), hc.trans (saturated_of_candidate C),
    hc.trans (injects_of_candidate_of_omegaOne hω C),
      NaturalEmbeddingValues.exists_elementary_graph_of_candidate C hc⟩

/-- All hypotheses consumed by the internal back-and-forth theorem are
extracted from the original candidate formula, at its original condition. -/
theorem extract (hccc : CCC β) (C : Code β) {Γ : β} (hc : Γ ≤ value C) :
    Γ ≤ valid C ∧ Γ ≤ ArithmeticRowValues.saturated C ∧
      Γ ≤ injects_into C.domain (check (PSet.card_ex (Cardinal.aleph 1))) ∧
        ∃ f : bSet β, Γ ≤ ElementaryMapValues.value canonical C f :=
  ⟨hc.trans (valid_of_candidate C), hc.trans (saturated_of_candidate C),
    hc.trans (injects_of_candidate hccc C),
      NaturalEmbeddingValues.exists_elementary_graph_of_candidate C hc⟩

end Scotts.Forcing.CandidateValues
end Mod_Scotts_Forcing_CandidateValues

section Mod_Scotts_Forcing_BooleanBranchDiagonal
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# A Boolean diagonal obstruction to a small branch cover

All branches are Boolean-valued. Each column attains its supremum by refining
its values to a disjoint family and mixing the corresponding branches
coordinatewise. Complementing the diagonal of these maximizing branches then
misses every column. No native Cantor cardinal comparison, ground binary-branch
restriction, or uncountable distributivity is used.
-/

open Lattice
open scoped Flypitch

namespace Scotts.Forcing.BooleanBranchDiagonal

variable {β κ ι : Type} [NontrivialCompleteBooleanAlgebra β]

noncomputable def branchEq (η ζ : κ → β) : β := ⨅ j, biimp (η j) (ζ j)

theorem branchEq_symm (η ζ : κ → β) : branchEq η ζ = branchEq ζ η := by
  unfold branchEq
  exact iInf_congr (fun _ => biimp_comm)

theorem biimp_of_restricted {p b c : β} (h : p ⊓ b = p ⊓ c) : p ≤ biimp b c := by
  apply le_inf
  · rw [← deduction]
    exact h.le.trans inf_le_right
  · rw [← deduction]
    exact h.ge.trans inf_le_right

/-- A disjointly weighted coordinatewise mixture. Outside the join of the
weights it has value zero; the weights need not cover top. -/
noncomputable def mix (p : ι → β) (η : ι → κ → β) : κ → β :=
  fun j => ⨆ i, p i ⊓ η i j

theorem mix_on_piece (p : ι → β)
    (hdis : ∀ i k, i ≠ k → p i ⊓ p k = ⊥) (η : ι → κ → β) (i : ι) :
    p i ≤ branchEq (η i) (mix p η) := by
  apply le_iInf
  intro j
  apply biimp_of_restricted
  exact (BooleanDisjointRefinement.disjoint_piece p hdis (fun k => η k j) i).symm

theorem mix_supported (p : ι → β) (η : ι → κ → β) (j : κ) :
    mix p η j ≤ ⨆ i, p i := by
  apply iSup_le
  intro i
  exact inf_le_left.trans (le_iSup p i)

/-- Locality alone makes each branch predicate attain the supremum of all its
values. This is a proved Boolean mixing principle, not a chooser hypothesis. -/
theorem exists_maximizer (P : (κ → β) → β)
    (hlocal : ∀ η ζ, branchEq η ζ ⊓ P η ≤ P ζ) :
    ∃ η : κ → β, P η = ⨆ ζ : κ → β, P ζ := by
  obtain ⟨p, hp, hdis, hcover⟩ := BooleanDisjointRefinement.exists_refinement P
  let η : κ → β := mix p (fun ζ => ζ)
  refine ⟨η, le_antisymm (le_iSup P η) ?_⟩
  rw [← hcover]
  apply iSup_le
  intro ζ
  exact (le_inf (mix_on_piece p hdis (fun ξ => ξ) ζ) (hp ζ)).trans (hlocal ζ η)

/-- No cover assumption is needed to construct a branch missed by all columns.
The index type may be empty. -/
theorem exists_missing_branch (Q : (κ → β) → κ → β)
    (hlocal : ∀ η ζ i, branchEq η ζ ⊓ Q η i ≤ Q ζ i)
    (hcompatible : ∀ η ζ i, Q η i ⊓ Q ζ i ≤ branchEq η ζ) :
    ∃ δ : κ → β, ∀ i, Q δ i = ⊥ := by
  classical
  have hm : ∀ i : κ, ∃ η : κ → β, Q η i = ⨆ ζ : κ → β, Q ζ i :=
    fun i => exists_maximizer (fun η => Q η i) (fun η ζ => hlocal η ζ i)
  choose η hη using hm
  let δ : κ → β := fun i => (η i i)ᶜ
  refine ⟨δ, fun i => ?_⟩
  have hmax : Q δ i ≤ Q (η i) i := (le_iSup (fun ζ => Q ζ i) δ).trans_eq (hη i).symm
  have heq : Q δ i ≤ branchEq δ (η i) :=
    (le_inf le_rfl hmax).trans (hcompatible δ (η i) i)
  apply bot_unique
  apply (heq.trans (iInf_le (fun j => biimp (δ j) (η i j)) i)).trans_eq
  simp only [δ, biimp, imp, compl_compl, sup_idem, inf_compl_eq_bot]

/-- A locally extensional, pairwise compatible family cannot cover all Boolean
branches with only one column per coordinate. -/
theorem no_cover (Q : (κ → β) → κ → β)
    (hlocal : ∀ η ζ i, branchEq η ζ ⊓ Q η i ≤ Q ζ i)
    (hcompatible : ∀ η ζ i, Q η i ⊓ Q ζ i ≤ branchEq η ζ)
    (hcover : ∀ η, (⨆ i, Q η i) = ⊤) : False := by
  obtain ⟨δ, hδ⟩ := exists_missing_branch Q hlocal hcompatible
  have hz : (⊥ : β) = ⊤ := by simpa only [hδ, iSup_bot] using hcover δ
  exact bot_ne_top hz

/-- The same diagonal construction below an arbitrary condition. Locality and
compatibility are only required on that condition. -/
theorem exists_missing_branch_below (a : β) (Q : (κ → β) → κ → β)
    (hlocal : ∀ η ζ i, (a ⊓ branchEq η ζ) ⊓ Q η i ≤ Q ζ i)
    (hcompatible : ∀ η ζ i, (a ⊓ Q η i) ⊓ Q ζ i ≤ branchEq η ζ) :
    ∃ δ : κ → β, ∀ i, a ⊓ Q δ i = ⊥ := by
  apply exists_missing_branch (fun η i => a ⊓ Q η i)
  · intro η ζ i
    have hrewrite : branchEq η ζ ⊓ (a ⊓ Q η i) = (a ⊓ branchEq η ζ) ⊓ Q η i := by
      ac_rfl
    rw [hrewrite]
    exact le_inf (inf_le_left.trans inf_le_left) (hlocal η ζ i)
  · intro η ζ i
    exact (le_inf inf_le_left (inf_le_right.trans inf_le_right)).trans (hcompatible η ζ i)

theorem cover_le_bot (a : β) (Q : (κ → β) → κ → β)
    (hlocal : ∀ η ζ i, (a ⊓ branchEq η ζ) ⊓ Q η i ≤ Q ζ i)
    (hcompatible : ∀ η ζ i, (a ⊓ Q η i) ⊓ Q ζ i ≤ branchEq η ζ)
    (hcover : ∀ η, a ≤ ⨆ i, Q η i) : a ≤ ⊥ := by
  obtain ⟨δ, hδ⟩ := exists_missing_branch_below a Q hlocal hcompatible
  have ha : a ≤ ⨆ i, a ⊓ Q δ i := by
    rw [← inf_iSup_eq]
    exact le_inf le_rfl (hcover δ)
  simpa only [hδ, iSup_bot] using ha

theorem no_cover_below {a : β} (ha : ⊥ < a) (Q : (κ → β) → κ → β)
    (hlocal : ∀ η ζ i, (a ⊓ branchEq η ζ) ⊓ Q η i ≤ Q ζ i)
    (hcompatible : ∀ η ζ i, (a ⊓ Q η i) ⊓ Q ζ i ≤ branchEq η ζ)
    (hcover : ∀ η, a ≤ ⨆ i, Q η i) : False :=
  (not_lt_of_ge (cover_le_bot a Q hlocal hcompatible hcover)) ha

end Scotts.Forcing.BooleanBranchDiagonal
end Mod_Scotts_Forcing_BooleanBranchDiagonal

section Mod_Scotts_Forcing_InternalRowNormalization
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Local normalization of every genuinely recognized internal arithmetic
row. The result allows new quotient parameters and a condition-dependent
finite formula and arity. -/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.InternalRowNormalization

open ArithmeticRowValues AssignmentLocalization ArithmeticSyntaxGrounding
open BooleanArithmeticTruth InternalUltrapowerRelations InternalUltrapowerCode
open InternalArithmeticDiagonal Scotts.Arithmetic.SyntaxTrees ArithmeticFormulaCertificates
open BooleanArithmeticFormulaConstruction TupleAssignments
variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

noncomputable def standardCode (p : FormulaTree) {n : ℕ} (v : Fin n → bSet β) : bSet β :=
  rowCode (formulaName p) (check (domainP n)) (tupleGraph v)

noncomputable def quotientRowCode (U : bSet β) (r : Row β) : bSet β :=
  standardCode r.tree (fun i => className U (r.parameters i))

theorem standard_truth (C : Code β) (p : FormulaTree) {n : ℕ} (v : Fin n → bSet β)
    (x : bSet β) {Γ : β} (hv : ∀ i, Γ ≤ v i ∈ᴮ C.domain) (hx : Γ ≤ x ∈ᴮ C.domain) :
    Γ ⊓ ArithmeticRowValues.rowTruth C (standardCode p v) x =
      Γ ⊓ formulaTruth C p (Fin.snoc v x) := by
  rw [standardCode, rowTruth_code]
  apply (ArithmeticRowValues.sat_congr C bv_refl (le_top.trans (successor_domainP n))
    (le_top.trans (append_tupleGraph v x))).trans
  exact satisfaction_eq_formulaTruth C p (Fin.snoc v x) (by
    intro i; refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [Fin.snoc_last] using hx
    · simpa only [Fin.snoc_castSucc] using hv j)

theorem quotient_truth (U : bSet β) (r : Row β) (x : bSet β) {Γ : β}
    (hr : ∀ i, Γ ≤ is_function omega omega (r.parameters i))
    (hx : Γ ≤ x ∈ᴮ quotientDomain U) :
    Γ ⊓ ArithmeticRowValues.rowTruth (ultrapower U) (quotientRowCode U r) x =
      Γ ⊓ InternalArithmeticDiagonal.rowTruth U r x :=
  standard_truth (ultrapower U) r.tree (fun i => className U (r.parameters i)) x
    (fun i => class_mem_quotient (hr i)) hx

private theorem local_iSup {ι : Type*} (f : ι → β) {Γ : β} (hΓ : ⊥ < Γ)
    (h : Γ ≤ ⨆ i, f i) : ∃ i Δ, ⊥ < Δ ∧ Δ ≤ Γ ∧ Δ ≤ f i := by
  obtain ⟨i, hi⟩ := nonzero_inf_of_nonzero_le_supr hΓ h
  exact ⟨i, Γ ⊓ f i, hi, inf_le_left, inf_le_right⟩

/-- No global constancy of the row's syntax or arity is asserted. Each positive
condition has a positive refinement with genuine finite syntax and actual
internal representatives of its quotient parameters. -/
theorem exists_local_row {U r : bSet β} {Γ : β} (hΓ : ⊥ < Γ)
    (hr : Γ ≤ validRow (quotientDomain U) r) :
    ∃ (q : Row β) (Δ : β), ⊥ < Δ ∧ Δ ≤ Γ ∧
      (∀ i, Δ ≤ is_function omega omega (q.parameters i)) ∧ Δ ≤ r =ᴮ quotientRowCode U q := by
  obtain ⟨p, Θ, hΘ, hΘΓ, hp⟩ := local_iSup _ hΓ hr
  obtain ⟨N, Λ, hΛ, hΛΘ, hN⟩ := local_iSup _ hΘ hp
  obtain ⟨g, Ξ, hΞ, hΞΛ, hg⟩ := local_iSup _ hΛ hN
  obtain ⟨q, Ω, hΩ, hΩΞ, hq⟩ := exists_local_formula p hΞ
    (hg.trans (inf_le_right.trans inf_le_left))
  obtain ⟨k, Δ, hΔ, hΔΩ, hk⟩ := eq_check_of_mem_check hΩ
    (hΩΞ.trans (hg.trans (inf_le_right.trans (inf_le_right.trans inf_le_left))))
  let n : ℕ := k.down
  have hΔΞ := hΔΩ.trans hΩΞ
  have hdom : Δ ≤ N =ᴮ check (domainP n) :=
    bv_trans hk (le_top.trans (bv_symm (domainP_check_ofNat n)))
  have hgf : Δ ≤ is_function (check (domainP n)) (quotientDomain U) g :=
    (le_inf hdom ((hΔΞ.trans (hg.trans (inf_le_right.trans (inf_le_right.trans inf_le_right)))).trans
      (assignmentValue_le_is_function _ _ _))).trans (B_ext_is_function_left _ _)
  let v := tupleValues n (quotientDomain U) g hgf
  have hrep (i : Fin n) : ∃ f : bSet β, Δ ≤ f ∈ᴮ sequences ∧ Δ ≤ v i =ᴮ className U f :=
    quotient_representative (tupleValues_mem n (quotientDomain U) g hgf i)
  choose f hf he using hrep
  refine ⟨⟨q, n, f⟩, Δ, hΔ, hΔΞ.trans (hΞΛ.trans (hΛΘ.trans hΘΓ)), ?_, ?_⟩
  · intro i; exact mem_functions_iff.mp (hf i)
  · exact bv_trans (hΔΞ.trans (hg.trans inf_le_left))
      (pair_congr (hΔΩ.trans hq) (pair_congr hdom
        (bv_trans (tupleValues_graph n (quotientDomain U) g hgf) (tupleGraph_congr he))))

end Scotts.Forcing.InternalRowNormalization
end Mod_Scotts_Forcing_InternalRowNormalization

section Mod_Scotts_Forcing_ProductRelativeOrbitCover
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Turning base-valued orbit codes into actual relative representatives by
partition gluing, and reindexing the cover by a Boolean-valued enumeration. -/

namespace Scotts.Forcing.ProductRelativeOrbitCover

open bSet ProductRelativeAutomorphisms ProductRelativeOrbit
open scoped Flypitch

variable {α β κ C : Type} [NontrivialCompleteBooleanAlgebra α]
  [NontrivialCompleteBooleanAlgebra β]

theorem exists_code_representative (L : CompleteLatticeHom α β) (x : bSet β)
    (code : fixer L → C → α)
    (hsame : ∀ σ τ c, code σ c ⊓ code τ c ≤ orbitEq L x σ τ) (c : C) :
    ∃ ρ : fixer L, ∀ σ, code σ c ≤ orbitEq L x σ ρ := by
  classical
  let available : α := ⨆ σ : fixer L, code σ c
  let q : Option (fixer L) → α := fun i => i.elim availableᶜ (fun σ => code σ c)
  have hq : (⨆ i, q i) = ⊤ := by
    rw [iSup_option]
    exact compl_sup_eq_top
  obtain ⟨p, hp, hpd, hpc⟩ := BooleanDisjointRefinement.exists_refinement q
  have hd : Pairwise (fun i j => Disjoint (p i) (p j)) :=
    fun i j hij => disjoint_iff.mpr (hpd i j hij)
  have hc : (⨆ i, p i) = ⊤ := hpc.trans hq
  let t : Option (fixer L) → fixer L := fun i => i.elim 1 id
  let ρ := glue L p hd hc t
  refine ⟨ρ, fun σ => ?_⟩
  calc
    code σ c = code σ c ⊓ (⨆ i, p i) := by rw [hc, inf_top_eq]
    _ = ⨆ i, code σ c ⊓ p i := inf_iSup_eq _ _
    _ ≤ orbitEq L x σ ρ := by
      apply iSup_le
      intro i
      cases i with
      | none =>
          have hz : code σ c ⊓ p none ≤ available ⊓ availableᶜ :=
            inf_le_inf (le_iSup (fun σ => code σ c) σ) (hp none)
          exact (hz.trans_eq inf_compl_eq_bot).trans bot_le
      | some τ =>
          have hστ : code σ c ⊓ p (some τ) ≤ orbitEq L x σ τ :=
            (inf_le_inf le_rfl (hp (some τ))).trans (hsame σ τ c)
          have hτρ : code σ c ⊓ p (some τ) ≤ orbitEq L x τ ρ :=
            (inf_le_right.trans (glue_orbitEq L x p hd hc t (some τ))).trans_eq
              (orbitEq_symm L x ρ τ)
          exact (le_inf hστ hτρ).trans (orbitEq_trans L x σ τ ρ)

theorem exists_code_cover (L : CompleteLatticeHom α β) (x : bSet β)
    (code : fixer L → C → α)
    (hsame : ∀ σ τ c, code σ c ⊓ code τ c ≤ orbitEq L x σ τ)
    (hcover : ∀ σ, (⨆ c, code σ c) = ⊤) :
    ∃ ρ : C → fixer L, ∀ σ, (⨆ c, orbitEq L x σ (ρ c)) = ⊤ := by
  classical
  choose ρ hρ using exists_code_representative L x code hsame
  refine ⟨ρ, fun σ => top_unique ?_⟩
  rw [← hcover σ]
  exact iSup_mono (fun c => hρ c σ)

/-- The rows of `q` are partitions, while every column covers the base. This
is a Boolean enumeration, not a surjection between the native index types. -/
theorem reindex_cover (L : CompleteLatticeHom α β) (x : bSet β)
    (ρ : C → fixer L) (hρ : ∀ σ, (⨆ c, orbitEq L x σ (ρ c)) = ⊤)
    (q : κ → C → α)
    (hd : ∀ i, Pairwise (fun c d => Disjoint (q i c) (q i d)))
    (hr : ∀ i, (⨆ c, q i c) = ⊤) (hc : ∀ c, (⨆ i, q i c) = ⊤) :
    ∃ τ : κ → fixer L, ∀ σ, (⨆ i, orbitEq L x σ (τ i)) = ⊤ := by
  let τ : κ → fixer L := fun i => glue L (q i) (hd i) (hr i) ρ
  refine ⟨τ, fun σ => top_unique ?_⟩
  rw [← hρ σ]
  apply iSup_le
  intro c
  calc
    orbitEq L x σ (ρ c) = (⨆ i, q i c) ⊓ orbitEq L x σ (ρ c) := by
      rw [hc c, top_inf_eq]
    _ = ⨆ i, q i c ⊓ orbitEq L x σ (ρ c) := iSup_inf_eq _ _
    _ ≤ ⨆ i, orbitEq L x σ (τ i) := by
      apply iSup_le
      intro i
      apply le_iSup_of_le i
      have hlocal : q i c ⊓ orbitEq L x σ (ρ c) ≤ orbitEq L x (ρ c) (τ i) :=
        (inf_le_left.trans (glue_orbitEq L x (q i) (hd i) (hr i) ρ c)).trans_eq
          (orbitEq_symm L x (τ i) (ρ c))
      exact (le_inf inf_le_right hlocal).trans (orbitEq_trans L x σ (ρ c) (τ i))

theorem exists_reindexed_cover (L : CompleteLatticeHom α β) (x : bSet β)
    (code : fixer L → C → α)
    (hsame : ∀ σ τ c, code σ c ⊓ code τ c ≤ orbitEq L x σ τ)
    (hcover : ∀ σ, (⨆ c, code σ c) = ⊤)
    (q : κ → C → α)
    (hd : ∀ i, Pairwise (fun c d => Disjoint (q i c) (q i d)))
    (hr : ∀ i, (⨆ c, q i c) = ⊤) (hc : ∀ c, (⨆ i, q i c) = ⊤) :
    ∃ τ : κ → fixer L, ∀ σ, (⨆ i, orbitEq L x σ (τ i)) = ⊤ := by
  obtain ⟨ρ, hρ⟩ := exists_code_cover L x code hsame hcover
  exact reindex_cover L x ρ hρ q hd hr hc

end Scotts.Forcing.ProductRelativeOrbitCover
end Mod_Scotts_Forcing_ProductRelativeOrbitCover


