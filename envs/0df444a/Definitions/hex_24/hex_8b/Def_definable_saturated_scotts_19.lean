-- Prove2me | Definitions.hex_24.hex_8b.Def_definable_saturated_scotts_19
-- name    : definable_saturated_scotts_19
-- status  : Definition
-- author  : @kmehltretter82
-- created : 2026-11-30T03:33:06.524073+00:00
-- url     : https://prove2.me/theorems/248b4ebb-601f-57ae-af1d-a3d971f762eb
-- title:
--   Definable saturated arithmetic: forcing and category library (part 19)
-- statement:
--   Part 19 of the Collapse-Cohen forcing, internal saturated ultrapower, and hereditary category-obstruction development proving the relative consistency of CH with a definable saturated arithmetic isomorphism type having no ordinal-definable copy.
--
--   Includes topologically ordered modules: Scotts.Forcing.BooleanRelations, Scotts.Forcing.CardinalityPredicates, Scotts.Forcing.NaturalArithmetic, Scotts.Forcing.CertificateRecursion, Scotts.Cohen.GenericPlacement, Scotts.Cohen.RelativeTemplateGenericity, Scotts.Cohen.CountableRowStates, Scotts.Cohen.GenericCH, ... (11 modules).
--
--   **Formalization Note.** Ported under Apache-2.0 from Elliot Glazer's `definable-saturated` (commit `e683bba9e758323b43dd1d6206ed2f6fc9510f06`), reusing `Def_definable_saturated_arithmetic` and `Def_CH_Cohen_Library10`.
-- source:
--   https://github.com/elliotglazer/definable-saturated/tree/e683bba9e758323b43dd1d6206ed2f6fc9510f06/Scotts

import Definitions.hex_5a.hex_8d.Def_definable_saturated_arithmetic
import Definitions.hex_da.hex_77.Def_definable_saturated_erdos501
import Definitions.hex_25.hex_26.Def_definable_saturated_scotts_18
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Order.Group.End
import Mathlib.Data.Countable.Defs
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Order
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.PFun
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Countable
import Mathlib.Logic.Equiv.Set
import Mathlib.MeasureTheory.Measure.AEDisjoint
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.ModelTheory.Arithmetic.Presburger.Basic
import Mathlib.ModelTheory.ElementaryMaps
import Mathlib.ModelTheory.Encoding
import Mathlib.ModelTheory.Satisfiability
import Mathlib.ModelTheory.Semantics
import Mathlib.ModelTheory.Ultraproducts
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.Filter.Ultrafilter.Basic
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

section Mod_Scotts_Forcing_BooleanRelations
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Small actual set graphs for extensional Boolean relations. -/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.BooleanRelations

universe u
variable {β : Type u} [NontrivialCompleteBooleanAlgebra β]

theorem mem_comprehend_eq (P : bSet β → β) (hP : B_ext P) (A x : bSet β) :
    x ∈ᴮ comprehend P A = (x ∈ᴮ A) ⊓ P x := by
  apply le_antisymm
  · apply ((mem_comprehend_iff₂ P A hP).mp le_rfl).trans
    apply iSup_le; intro y
    exact le_inf
      (subst_congr_mem_left' (bv_symm (inf_le_right.trans inf_le_left)) inf_le_left)
      (bv_rw' (inf_le_right.trans inf_le_left) (h_congr := hP)
        (H_new := inf_le_right.trans inf_le_right))
  · apply (mem_comprehend_iff₂ P A hP).mpr
    exact le_iSup_of_le x (le_inf inf_le_left (le_inf bv_refl inf_le_right))

noncomputable def graphPredicate (R : bSet β → bSet β → β) (z : bSet β) : β :=
  ⨆ x : bSet β, ⨆ y : bSet β, (z =ᴮ pair x y) ⊓ R x y

theorem graphPredicate_ext (R : bSet β → bSet β → β) : B_ext (graphPredicate R) :=
  B_ext_iSup (h := fun _ => B_ext_iSup (h := fun _ =>
    B_ext_inf B_ext_bv_eq_left B_ext_const))

noncomputable def graph (A B : bSet β) (R : bSet β → bSet β → β) : bSet β :=
  comprehend (graphPredicate R) (prod A B)

theorem graphPredicate_pair (R : bSet β → bSet β → β)
    (hleft : ∀ y, B_ext (fun x => R x y)) (hright : ∀ x, B_ext (R x)) (a b : bSet β) :
    graphPredicate R (pair a b) = R a b := by
  apply le_antisymm
  · apply iSup_le; intro x
    apply iSup_le; intro y
    have ha : (pair a b =ᴮ pair x y) ⊓ R x y ≤ a =ᴮ x :=
      inf_le_left.trans eq_of_eq_pair_left
    have hb : (pair a b =ᴮ pair x y) ⊓ R x y ≤ b =ᴮ y :=
      inf_le_left.trans eq_of_eq_pair_right
    exact bv_rw' ha (h_congr := hleft b)
      (H_new := bv_rw' hb (h_congr := hright x) (H_new := inf_le_right))
  · exact le_iSup_of_le a (le_iSup_of_le b (le_inf bv_refl le_rfl))

theorem pair_mem_graph (A B : bSet β) (R : bSet β → bSet β → β)
    (hleft : ∀ y, B_ext (fun x => R x y)) (hright : ∀ x, B_ext (R x)) (a b : bSet β) :
    pair a b ∈ᴮ graph A B R = ((a ∈ᴮ A) ⊓ (b ∈ᴮ B)) ⊓ R a b := by
  rw [graph, mem_comprehend_eq _ (graphPredicate_ext R), graphPredicate_pair R hleft hright]
  congr 1
  exact le_antisymm (le_inf (mem_prod_iff.mp le_rfl).1 (mem_prod_iff.mp le_rfl).2)
    (mem_prod inf_le_left inf_le_right)

theorem graph_subset_prod (A B : bSet β) (R : bSet β → bSet β → β) :
    (⊤ : β) ≤ graph A B R ⊆ᴮ prod A B := comprehend_subset _

theorem graph_is_function (A B : bSet β) (R : bSet β → bSet β → β)
    (hleft : ∀ y, B_ext (fun x => R x y)) (hright : ∀ x, B_ext (R x)) {Γ : β}
    (htotal : ∀ x, Γ ⊓ (x ∈ᴮ A) ≤ ⨆ y : bSet β, (y ∈ᴮ B) ⊓ R x y)
    (hunique : ∀ x y z, Γ ⊓ (R x y ⊓ R x z) ≤ y =ᴮ z) :
    Γ ≤ is_function A B (graph A B R) := by
  refine le_inf (le_inf ?_ ?_) (le_top.trans (graph_subset_prod A B R))
  · apply le_iInf; intro x
    apply le_iInf; intro x'
    apply le_iInf; intro y
    apply le_iInf; intro y'
    rw [← deduction, ← deduction, pair_mem_graph A B R hleft hright,
      pair_mem_graph A B R hleft hright]
    apply le_trans _ (hunique x y y')
    refine le_inf (inf_le_left.trans inf_le_left) (le_inf ?_ ?_)
    · exact inf_le_left.trans (inf_le_right.trans (inf_le_left.trans inf_le_right))
    · exact bv_rw' inf_le_right (ϕ := fun z => R z y') (h_congr := hleft y')
        (H_new := inf_le_left.trans (inf_le_right.trans (inf_le_right.trans inf_le_right)))
  · apply le_iInf; intro x; rw [← deduction]
    apply (le_inf le_rfl (htotal x)).trans
    rw [inf_iSup_eq]
    apply iSup_le; intro y
    apply le_iSup_of_le y
    rw [pair_mem_graph A B R hleft hright]
    exact le_inf (inf_le_right.trans inf_le_left)
      (le_inf (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_left))
        (inf_le_right.trans inf_le_right))

theorem graph_is_inj (A B : bSet β) (R : bSet β → bSet β → β)
    (hleft : ∀ y, B_ext (fun x => R x y)) (hright : ∀ x, B_ext (R x)) {Γ : β}
    (hinj : ∀ x z y, Γ ⊓ (R x y ⊓ R z y) ≤ x =ᴮ z) :
    Γ ≤ is_inj (graph A B R) := by
  apply le_iInf; intro x
  apply le_iInf; intro z
  apply le_iInf; intro y
  apply le_iInf; intro y'
  rw [← deduction, pair_mem_graph A B R hleft hright,
    pair_mem_graph A B R hleft hright]
  apply le_trans _ (hinj x z y)
  refine le_inf inf_le_left (le_inf ?_ ?_)
  · exact inf_le_right.trans (inf_le_left.trans (inf_le_left.trans inf_le_right))
  · exact bv_rw' (inf_le_right.trans inf_le_right) (ϕ := R z) (h_congr := hright z)
      (H_new := inf_le_right.trans (inf_le_left.trans (inf_le_right.trans inf_le_right)))

end Scotts.Forcing.BooleanRelations
end Mod_Scotts_Forcing_BooleanRelations

section Mod_Scotts_Forcing_CardinalityPredicates
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Actual Boolean meanings of the manuscript's first-uncountable-ordinal and
aleph-one-size predicates. -/

open Fol bSet Lattice Erdos501.FOL
open scoped Flypitch

namespace Scotts.Forcing.CardinalityPredicates

set_option backward.isDefEq.respectTransparency false

open Scotts.FOL.SetCardinality
variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

theorem countableF_realize {n : ℕ} (t : Tm) (xs : Fin n → bSet β) :
    boolean_realize_bounded_formula (S := V β) (dvecOfCtx xs) (tr (countableF t n)) .nil =
      injects_into (boolean_realize_bounded_term (S := V β) (dvecOfCtx xs) (trT (t n)) .nil)
        omega := by
  rw [countableF, BooleanComposition.predicateF_one_realize]
  exact FunctionPredicates.countableFormula_realize _

theorem ordinalF_realize {n : ℕ} (t : Tm) (xs : Fin n → bSet β) :
    boolean_realize_bounded_formula (S := V β) (dvecOfCtx xs) (tr (ordinalF t n)) .nil =
      Ord (boolean_realize_bounded_term (S := V β) (dvecOfCtx xs) (trT (t n)) .nil) := by
  rw [ordinalF, BooleanComposition.predicateF_one_realize]
  exact OrdinalPredicate.ordinalFormula_realize _

noncomputable def omegaOneValue (A : bSet β) : β :=
  Ord A ⊓ ((injects_into A omega)ᶜ ⊓
    ⨅ x : bSet β, imp (x ∈ᴮ A) (injects_into x omega))

theorem omegaOneFormula_realize (A : bSet β) :
    boolean_realize_bounded_formula (S := V β) (.cons A .nil)
      (tr omegaOneFormula) .nil = omegaOneValue A := by
  change boolean_realize_bounded_formula (S := V β) (dvecOfCtx ![A])
    (tr omegaOneFormula) .nil = _
  simp only [omegaOneFormula, andF, notF, tr_inf, tr_not,
    boolean_realize_bounded_formula_and, boolean_realize_bounded_formula_not,
    ordinalF_realize, countableF_realize]
  change Ord A ⊓ ((injects_into A omega)ᶜ ⊓ _) = _
  unfold omegaOneValue
  congr 2
  simp only [allIn, allF, impF, tr_all, tr_imp, boolean_realize_bounded_formula, V_forall]
  apply iInf_congr; intro x
  change imp _ (boolean_realize_bounded_formula (S := V β) (dvecOfCtx ![A, x])
    (tr (countableF (varT 1) 2)) .nil) = _
  rw [countableF_realize]
  rfl

theorem check_omegaOneValue_of_preserved
    (hpres : (⊤ : β) ≤ (larger_than omega (check (PSet.card_ex (Cardinal.aleph 1))))ᶜ) :
    (⊤ : β) ≤ omegaOneValue (check (PSet.card_ex (Cardinal.aleph 1))) := by
  refine le_inf (Ord_card_ex (Cardinal.aleph 1)) (le_inf ?_ ?_)
  · have he := aleph_one_check_is_aleph_one_of_omega_lt hpres
    exact bv_rw' he (ϕ := fun x => (injects_into x omega)ᶜ)
      (h_congr := B_ext_neg (h := B_ext_injects_into_left)) (H_new := a1_not_le_omega)
  · apply le_iInf; intro x; rw [← _root_.deduction]
    exact injects_into_omega_of_mem_aleph_one_check inf_le_right

/-- CCC makes the checked ground aleph one satisfy the literal custom predicate. -/
theorem check_omegaOneFormula (hccc : CCC β) :
    (⊤ : β) ≤ boolean_realize_bounded_formula (S := V β)
      (.cons (check (PSet.card_ex (Cardinal.aleph 1))) .nil) (tr omegaOneFormula) .nil := by
  rw [omegaOneFormula_realize]
  exact check_omegaOneValue_of_preserved (aleph0_lt_aleph1_bSet_of_CCC hccc)

theorem omegaOneValue_unique {A B : bSet β} {Γ : β}
    (hA : Γ ≤ omegaOneValue A) (hB : Γ ≤ omegaOneValue B) : Γ ≤ A =ᴮ B := by
  have hab : Γ ⊓ (A ∈ᴮ B) ≤ ⊥ := by
    have hc : Γ ⊓ (A ∈ᴮ B) ≤ injects_into A omega :=
      (le_inf ((inf_le_left.trans (hB.trans (inf_le_right.trans inf_le_right))).trans
        (iInf_le _ A)) inf_le_right).trans bv_imp_elim
    exact bv_absurd _ hc (inf_le_left.trans (hA.trans (inf_le_right.trans inf_le_left)))
  have hba : Γ ⊓ (B ∈ᴮ A) ≤ ⊥ := by
    have hc : Γ ⊓ (B ∈ᴮ A) ≤ injects_into B omega :=
      (le_inf ((inf_le_left.trans (hA.trans (inf_le_right.trans inf_le_right))).trans
        (iInf_le _ B)) inf_le_right).trans bv_imp_elim
    exact bv_absurd _ hc (inf_le_left.trans (hB.trans (inf_le_right.trans inf_le_left)))
  have ht := Ord.trichotomy (hA.trans inf_le_left) (hB.trans inf_le_left)
  calc
    Γ ≤ Γ ⊓ ((A =ᴮ B) ⊔ (A ∈ᴮ B) ⊔ (B ∈ᴮ A)) := le_inf le_rfl ht
    _ = (Γ ⊓ (A =ᴮ B)) ⊔ (Γ ⊓ (A ∈ᴮ B)) ⊔ (Γ ⊓ (B ∈ᴮ A)) := by
      rw [inf_sup_left, inf_sup_left]
    _ ≤ A =ᴮ B := sup_le (sup_le inf_le_right (hab.trans bot_le)) (hba.trans bot_le)

theorem omegaOneValue_ext : B_ext (omegaOneValue (β := β)) :=
  B_ext_inf B_ext_Ord (B_ext_inf (B_ext_neg (h := B_ext_injects_into_left))
    (B_ext_iInf (h := fun _ => B_ext_imp (h₁ := B_ext_mem_right) (h₂ := B_ext_const))))

/-- The internally quantified first-uncountable predicate has exactly the value
of equality with the checked ground aleph one, for a CCC Boolean algebra. -/
theorem omegaOneFormula_eq_check (hccc : CCC β) (A : bSet β) :
    boolean_realize_bounded_formula (S := V β) (.cons A .nil) (tr omegaOneFormula) .nil =
      A =ᴮ check (PSet.card_ex (Cardinal.aleph 1)) := by
  have htop : (⊤ : β) ≤ omegaOneValue (check (PSet.card_ex (Cardinal.aleph 1))) := by
    simpa only [omegaOneFormula_realize] using check_omegaOneFormula hccc
  rw [omegaOneFormula_realize]
  apply le_antisymm (omegaOneValue_unique le_rfl (le_top.trans htop))
  exact bv_rw' le_rfl (h_congr := omegaOneValue_ext) (H_new := le_top.trans htop)

theorem omegaOneF_realize {n : ℕ} (t : Tm) (xs : Fin n → bSet β) :
    boolean_realize_bounded_formula (S := V β) (dvecOfCtx xs) (tr (omegaOneF t n)) .nil =
      omegaOneValue
        (boolean_realize_bounded_term (S := V β) (dvecOfCtx xs) (trT (t n)) .nil) := by
  rw [omegaOneF, BooleanComposition.predicateF_one_realize]
  exact omegaOneFormula_realize _

theorem sameCardinalityF_realize {n : ℕ} (s t : Tm) (xs : Fin n → bSet β) :
    boolean_realize_bounded_formula (S := V β) (dvecOfCtx xs)
      (tr (sameCardinalityF s t n)) .nil =
    ⨆ f : bSet β,
      is_injective_function
        (boolean_realize_bounded_term (S := V β) (dvecOfCtx xs) (trT (s n)) .nil)
        (boolean_realize_bounded_term (S := V β) (dvecOfCtx xs) (trT (t n)) .nil) f ⊓
      is_surj
        (boolean_realize_bounded_term (S := V β) (dvecOfCtx xs) (trT (s n)) .nil)
        (boolean_realize_bounded_term (S := V β) (dvecOfCtx xs) (trT (t n)) .nil) f := by
  rw [sameCardinalityF, BooleanComposition.predicateF_two_realize]
  exact FunctionPredicates.sameCardinalityFormula_realize _ _

theorem sizeAlephOneFormula_realize (A : bSet β) :
    boolean_realize_bounded_formula (S := V β) (.cons A .nil) (tr sizeAlephOneFormula) .nil =
    ⨆ o : bSet β, omegaOneValue o ⊓
      ⨆ f : bSet β, is_injective_function A o f ⊓ is_surj A o f := by
  simp only [sizeAlephOneFormula, exF, andF, tr_ex, tr_inf,
    boolean_realize_bounded_formula_ex, V_exists, boolean_realize_bounded_formula_and]
  apply iSup_congr; intro o
  change boolean_realize_bounded_formula (S := V β) (dvecOfCtx ![A, o])
    (tr (omegaOneF (varT 1) 2)) .nil ⊓
    boolean_realize_bounded_formula (S := V β) (dvecOfCtx ![A, o])
    (tr (sameCardinalityF (varT 0) (varT 1) 2)) .nil = _
  rw [omegaOneF_realize, sameCardinalityF_realize]
  rfl

end Scotts.Forcing.CardinalityPredicates
end Mod_Scotts_Forcing_CardinalityPredicates

section Mod_Scotts_Forcing_NaturalArithmetic
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! The canonical natural-number arithmetic code in the actual Boolean universe. -/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.NaturalArithmetic

open ArithmeticOperations FiniteCheck

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

noncomputable def recursiveValue (add mul : bSet β) : β :=
  (⨅ x : bSet β, imp (x ∈ᴮ omega) (triple x ∅ x ∈ᴮ add)) ⊓
  ((⨅ x : bSet β, imp (x ∈ᴮ omega) (⨅ y : bSet β, imp (y ∈ᴮ omega)
    (⨅ z : bSet β, imp (z ∈ᴮ omega) (imp (triple x y z ∈ᴮ add)
      (triple x (bSet.insert1 y y) (bSet.insert1 z z) ∈ᴮ add))))) ⊓
  ((⨅ x : bSet β, imp (x ∈ᴮ omega) (triple x ∅ ∅ ∈ᴮ mul)) ⊓
  (⨅ x : bSet β, imp (x ∈ᴮ omega) (⨅ y : bSet β, imp (y ∈ᴮ omega)
    (⨅ z : bSet β, imp (z ∈ᴮ omega) (⨅ w : bSet β, imp (w ∈ᴮ omega)
      (imp (triple x y z ∈ᴮ mul) (imp (triple z x w ∈ᴮ add)
        (triple x (bSet.insert1 y y) w ∈ᴮ mul)))))))))

noncomputable def naturalValue (D z₀ z₁ add mul : bSet β) : β :=
  (D =ᴮ omega) ⊓ ((z₀ =ᴮ ∅) ⊓ ((z₁ =ᴮ bSet.insert1 ∅ ∅) ⊓
    (binaryValue omega add ⊓ (binaryValue omega mul ⊓ recursiveValue add mul))))

theorem numeral_zero : (⊤ : β) ≤ (numeral 0 : bSet β) =ᴮ ∅ := zero_eq_empty

theorem numeral_succ (n : ℕ) :
    (⊤ : β) ≤ bSet.insert1 (numeral n) (numeral n) =ᴮ (numeral (n + 1) : bSet β) := by
  change (⊤ : β) ≤ bSet.succ (check (PSet.ofNat n)) =ᴮ check (PSet.ofNat (n + 1))
  rw [← check_succ_eq_succ_check]
  exact bv_refl

private theorem local_two (x y : bSet β) {Γ : β} (hΓ : ⊥ < Γ)
    (hx : Γ ≤ x ∈ᴮ omega) (hy : Γ ≤ y ∈ᴮ omega) :
    ∃ (m n : ℕ) (Δ : β), ⊥ < Δ ∧ Δ ≤ Γ ∧
      (Δ ≤ x =ᴮ numeral m) ∧ (Δ ≤ y =ᴮ numeral n) := by
  obtain ⟨m, Θ, hΘ, hΘΓ, hm⟩ := eq_check_of_mem_check hΓ hx
  obtain ⟨n, Δ, hΔ, hΔΘ, hn⟩ := eq_check_of_mem_check hΘ (hΘΓ.trans hy)
  exact ⟨m.down, n.down, Δ, hΔ, hΔΘ.trans hΘΓ, hΔΘ.trans hm, hn⟩

private theorem addition_zero (x : bSet β) {Γ : β} (hx : Γ ≤ x ∈ᴮ omega) :
    Γ ≤ triple x ∅ x ∈ᴮ operation (· + ·) := by
  apply le_of_locally_le
  intro Δ hΔ hle
  obtain ⟨m, Θ, hΘ, hΘΔ, hm⟩ := eq_check_of_mem_check hΔ (hle.trans hx)
  have he : Θ ≤ triple x ∅ x =ᴮ triple (numeral m.down) (numeral 0) (numeral m.down) :=
    pair_congr (pair_congr hm (le_top.trans (bv_symm numeral_zero))) hm
  refine ⟨Θ, hΘ, hΘΔ, subst_congr_mem_left' (bv_symm he) ?_⟩
  simpa only [Nat.add_zero] using (le_top.trans (operation_entry (β := β) (· + ·) m.down 0))

private theorem multiplication_zero (x : bSet β) {Γ : β} (hx : Γ ≤ x ∈ᴮ omega) :
    Γ ≤ triple x ∅ ∅ ∈ᴮ operation (· * ·) := by
  apply le_of_locally_le
  intro Δ hΔ hle
  obtain ⟨m, Θ, hΘ, hΘΔ, hm⟩ := eq_check_of_mem_check hΔ (hle.trans hx)
  have he : Θ ≤ triple x ∅ ∅ =ᴮ triple (numeral m.down) (numeral 0) (numeral 0) :=
    pair_congr (pair_congr hm (le_top.trans (bv_symm numeral_zero)))
      (le_top.trans (bv_symm numeral_zero))
  refine ⟨Θ, hΘ, hΘΔ, subst_congr_mem_left' (bv_symm he) ?_⟩
  simpa only [Nat.mul_zero] using (le_top.trans (operation_entry (β := β) (· * ·) m.down 0))

private theorem addition_step (x y z : bSet β) {Γ : β}
    (hx : Γ ≤ x ∈ᴮ omega) (hy : Γ ≤ y ∈ᴮ omega)
    (ha : Γ ≤ triple x y z ∈ᴮ operation (· + ·)) :
    Γ ≤ triple x (bSet.insert1 y y) (bSet.insert1 z z) ∈ᴮ operation (· + ·) := by
  apply le_of_locally_le
  intro Δ hΔ hle
  obtain ⟨m, n, Θ, hΘ, hΘΔ, hm, hn⟩ := local_two x y hΔ (hle.trans hx) (hle.trans hy)
  have hz : Θ ≤ z =ᴮ numeral (m + n) :=
    (subst_congr_mem_left' (pair_congr (pair_congr hm hn) bv_refl)
      (hΘΔ.trans (hle.trans ha))).trans_eq (operation_value (· + ·) m n z)
  have hsny := bv_trans (B_congr_succ hn) (le_top.trans (numeral_succ n))
  have hsnz := bv_trans (B_congr_succ hz) (le_top.trans (numeral_succ (m + n)))
  have he : Θ ≤ triple x (bSet.insert1 y y) (bSet.insert1 z z) =ᴮ
      triple (numeral m) (numeral (n + 1)) (numeral (m + (n + 1))) := by
    simpa only [triple, bSet.succ, Nat.add_succ, Nat.add_zero] using pair_congr (pair_congr hm hsny) hsnz
  exact ⟨Θ, hΘ, hΘΔ, subst_congr_mem_left' (bv_symm he)
    (le_top.trans (operation_entry (· + ·) m (n + 1)))⟩

private theorem multiplication_step (x y z w : bSet β) {Γ : β}
    (hx : Γ ≤ x ∈ᴮ omega) (hy : Γ ≤ y ∈ᴮ omega)
    (hmul : Γ ≤ triple x y z ∈ᴮ operation (· * ·))
    (hadd : Γ ≤ triple z x w ∈ᴮ operation (· + ·)) :
    Γ ≤ triple x (bSet.insert1 y y) w ∈ᴮ operation (· * ·) := by
  apply le_of_locally_le
  intro Δ hΔ hle
  obtain ⟨m, n, Θ, hΘ, hΘΔ, hm, hn⟩ := local_two x y hΔ (hle.trans hx) (hle.trans hy)
  have hz : Θ ≤ z =ᴮ numeral (m * n) :=
    (subst_congr_mem_left' (pair_congr (pair_congr hm hn) bv_refl)
      (hΘΔ.trans (hle.trans hmul))).trans_eq (operation_value (· * ·) m n z)
  have hw : Θ ≤ w =ᴮ numeral (m * n + m) :=
    (subst_congr_mem_left' (pair_congr (pair_congr hz hm) bv_refl)
      (hΘΔ.trans (hle.trans hadd))).trans_eq (operation_value (· + ·) (m * n) m w)
  have hsny := bv_trans (B_congr_succ hn) (le_top.trans (numeral_succ n))
  have he : Θ ≤ triple x (bSet.insert1 y y) w =ᴮ
      triple (numeral m) (numeral (n + 1)) (numeral (m * (n + 1))) := by
    simpa only [triple, bSet.succ, Nat.mul_succ] using pair_congr (pair_congr hm hsny) hw
  exact ⟨Θ, hΘ, hΘΔ, subst_congr_mem_left' (bv_symm he)
    (le_top.trans (operation_entry (· * ·) m (n + 1)))⟩

/-- The genuine Boolean recursion equations hold for ordinary addition and multiplication. -/
theorem canonical_recursive :
    (⊤ : β) ≤ recursiveValue (operation (· + ·)) (operation (· * ·)) := by
  apply le_inf
  · apply le_iInf; intro x; rw [← deduction]
    exact addition_zero x inf_le_right
  · apply le_inf
    · apply le_iInf; intro x; rw [← deduction]
      apply le_iInf; intro y; rw [← deduction]
      apply le_iInf; intro z; rw [← deduction, ← deduction]
      exact addition_step x y z
        (inf_le_left.trans (inf_le_left.trans (inf_le_left.trans inf_le_right)))
        (inf_le_left.trans (inf_le_left.trans inf_le_right)) inf_le_right
    · apply le_inf
      · apply le_iInf; intro x; rw [← deduction]
        exact multiplication_zero x inf_le_right
      · apply le_iInf; intro x; rw [← deduction]
        apply le_iInf; intro y; rw [← deduction]
        apply le_iInf; intro z; rw [← deduction]
        apply le_iInf; intro w; rw [← deduction, ← deduction, ← deduction]
        exact multiplication_step x y z w
          (inf_le_left.trans (inf_le_left.trans (inf_le_left.trans
            (inf_le_left.trans (inf_le_left.trans inf_le_right)))))
          (inf_le_left.trans (inf_le_left.trans (inf_le_left.trans (inf_le_left.trans inf_le_right))))
          (inf_le_left.trans inf_le_right) inf_le_right

theorem canonical_natural :
    (⊤ : β) ≤ naturalValue omega (numeral 0) (numeral 1)
      (operation (· + ·)) (operation (· * ·)) := by
  apply le_inf bv_refl
  apply le_inf numeral_zero
  apply le_inf
  · exact bv_trans (bv_symm (numeral_succ 0)) (B_congr_succ numeral_zero)
  · exact le_inf (operation_binary (· + ·)) (le_inf (operation_binary (· * ·)) canonical_recursive)

section Formula

open Fol Erdos501.FOL Scotts.Arithmetic.SetCodes Scotts.Arithmetic.NaturalCode

set_option backward.isDefEq.respectTransparency false

private theorem context_surjective {α : Type*} {n : ℕ} (v : DVec α n) :
    ∃ xs : Fin n → α, dvecOfCtx xs = v := by
  induction v with
  | nil => exact ⟨Fin.elim0, rfl⟩
  | @cons n x v ih =>
    obtain ⟨xs, rfl⟩ := ih
    exact ⟨Fin.snoc xs x, dvecOfCtx_snoc xs x⟩

theorem successorFormula_realize (x y : bSet β) :
    boolean_realize_bounded_formula (S := V β) (.cons y (.cons x .nil))
      (tr successorFormula) .nil = y =ᴮ bSet.insert1 x x := by
  rw [← SatisfactionClauses.successorValue_eq]
  simp only [successorFormula, succF, allF, iffF, orF, memF, eqF, varT,
    tr_sup, tr_equal, tr_iff, tr, trT,
    FirstOrder.Language.Relations.boundedFormula₂, FirstOrder.Language.Relations.boundedFormula,
    Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, dif_pos,
    Matrix.cons_val_zero, Matrix.cons_val_one,
    boolean_realize_bounded_formula_or, boolean_realize_bounded_formula_biimp,
    boolean_realize_bounded_formula_mem', boolean_realize_bounded_formula,
    boolean_realize_bounded_term, DVec.nth, V_forall, V_eq]
  simp only [SatisfactionClauses.successorValue, _root_.biimp, bihimp, himp_eq,
    imp, sup_comm, inf_comm]

private theorem successorF_realize {n : ℕ} (s t : Tm) (v : DVec (bSet β) n) :
    boolean_realize_bounded_formula (S := V β) v (tr (successorF s t n)) .nil =
      boolean_realize_bounded_term (S := V β) v (trT (t n)) .nil =ᴮ
        bSet.insert1 (boolean_realize_bounded_term (S := V β) v (trT (s n)) .nil)
          (boolean_realize_bounded_term (S := V β) v (trT (s n)) .nil) := by
  obtain ⟨xs, rfl⟩ := context_surjective v
  rw [successorF, BooleanComposition.predicateF_two_realize]
  exact successorFormula_realize _ _

private theorem successor_add_exists (add x y z : bSet β) :
    (⨆ y' : bSet β, ⨆ z' : bSet β,
      (y' =ᴮ bSet.insert1 y y) ⊓ ((z' =ᴮ bSet.insert1 z z) ⊓
        (pair (pair x y') z' ∈ᴮ add))) =
      triple x (bSet.insert1 y y) (bSet.insert1 z z) ∈ᴮ add := by
  apply le_antisymm
  · apply iSup_le; intro y'
    apply iSup_le; intro z'
    exact subst_congr_mem_left'
      (pair_congr (pair_congr bv_refl inf_le_left) (inf_le_right.trans inf_le_left))
      (inf_le_right.trans inf_le_right)
  · apply le_iSup_of_le (bSet.insert1 y y)
    apply le_iSup_of_le (bSet.insert1 z z)
    exact le_inf bv_refl (le_inf bv_refl le_rfl)

private theorem successor_mul_exists (mul x y w : bSet β) :
    (⨆ y' : bSet β, (y' =ᴮ bSet.insert1 y y) ⊓ (pair (pair x y') w ∈ᴮ mul)) =
      triple x (bSet.insert1 y y) w ∈ᴮ mul := by
  apply le_antisymm
  · apply iSup_le; intro y'
    exact subst_congr_mem_left' (pair_congr (pair_congr bv_refl inf_le_left) bv_refl)
      inf_le_right
  · exact le_iSup_of_le (bSet.insert1 y y) (le_inf bv_refl le_rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- The original arithmetic-recognition formula has its genuine Boolean recursion value. -/
theorem naturalCodeFormula_realize (D z₀ z₁ add mul : bSet β) :
    boolean_realize_bounded_formula (S := V β)
      (.cons mul (.cons add (.cons z₁ (.cons z₀ (.cons D .nil)))))
      (tr naturalCodeFormula) .nil = naturalValue D z₀ z₁ add mul := by
  simp only [naturalCodeFormula, naturalCodeF, recursiveArithmeticF,
    andsF, andF, allIn, allF, exF, impF, tr_inf, tr_all, tr_ex, tr_imp,
    boolean_realize_bounded_formula_and, boolean_realize_bounded_formula,
    boolean_realize_bounded_formula_ex, V_forall, V_exists,
    successorF_realize]
  simp only [binaryOperationF, app2F, andF, allIn, exIn, allF, exF,
    impF, memF, eqF, varT, pairT, empT, omT, tr_inf, tr_equal, tr, trT,
    FirstOrder.Language.Relations.boundedFormula₂, FirstOrder.Language.Relations.boundedFormula,
    Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, dif_pos,
    Matrix.cons_val_zero, Matrix.cons_val_one,
    boolean_realize_bounded_formula_and, boolean_realize_bounded_formula_mem',
    boolean_realize_bounded_formula, boolean_realize_bounded_term_pair',
    boolean_realize_bounded_term_omega', boolean_realize_bounded_term_emptyset',
    boolean_realize_bounded_term, DVec.nth, V_forall,
    imp_bot, compl_iInf, compl_compl, V_eq]
  simp only [successor_add_exists, successor_mul_exists]
  rfl

/-- Actual existence of the natural-number structure recognized by the literal formula. -/
theorem canonical_naturalCodeFormula :
    (⊤ : β) ≤ boolean_realize_bounded_formula (S := V β)
      (.cons (operation (· * ·)) (.cons (operation (· + ·))
        (.cons (numeral 1) (.cons (numeral 0) (.cons omega .nil)))))
      (tr naturalCodeFormula) .nil := by
  rw [naturalCodeFormula_realize]
  exact canonical_natural

end Formula

end Scotts.Forcing.NaturalArithmetic
end Mod_Scotts_Forcing_NaturalArithmetic

section Mod_Scotts_Forcing_CertificateRecursion
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Verification that the constructed small satisfaction set satisfies recursion. -/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.CertificateRecursion

open AssignmentLocalization SyntaxGrounding SatisfactionClauses TreeCertificateTruth
open TupleAssignments FullTreeCertificateTruth FiniteCheck SatisfactionConstruction
open SyntaxDecomposition Scotts.SetTheory.FormulaTrees

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

private theorem biimp_of_restricted_eq {Γ a b : β} (h : Γ ⊓ a = Γ ⊓ b) :
    Γ ≤ _root_.biimp a b := by
  apply le_inf
  · rw [← deduction]
    exact h.le.trans inf_le_right
  · rw [← deduction]
    exact h.ge.trans inf_le_right

private theorem bext_restricted {P : bSet β → β} (hP : B_ext P) {Γ : β} {x y : bSet β}
    (h : Γ ≤ x =ᴮ y) : Γ ⊓ P x = Γ ⊓ P y := by
  apply le_antisymm
  · exact le_inf inf_le_left ((le_inf (inf_le_left.trans h) inf_le_right).trans (hP x y))
  · exact le_inf inf_le_left ((le_inf (bv_symm (inf_le_left.trans h)) inf_le_right).trans (hP y x))

theorem atomic_ext_left (R : bSet β → bSet β → β) (A g j : bSet β) :
    B_ext (fun i => atomicValue R A g i j) := by
  unfold atomicValue
  exact B_ext_iSup (h := fun x => B_ext_inf B_ext_const
    (B_ext_iSup (h := fun y => B_ext_inf B_ext_const
      (B_ext_inf B_ext_pair_mem_left B_ext_const))))

theorem atomic_ext_right (R : bSet β → bSet β → β) (A g i : bSet β) :
    B_ext (fun j => atomicValue R A g i j) := by
  unfold atomicValue
  exact B_ext_iSup (h := fun x => B_ext_inf B_ext_const
    (B_ext_iSup (h := fun y => B_ext_inf B_ext_const
      (B_ext_inf B_ext_const (B_ext_inf B_ext_pair_mem_left B_ext_const)))))

set_option maxHeartbeats 2000000 in
theorem clauses_ext_graph (A F S N : bSet β) :
    B_ext (fun g => clausesValue A F S N g) := by
  simp only [clausesValue, atomicValue, holdsValue, successorValue, appendValue, _root_.biimp]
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
      (pair_congr bv_refl (pair_congr bv_refl inf_le_left)) inf_le_right

set_option maxHeartbeats 2000000 in
theorem clauses_ext_length (A F S g : bSet β) :
    B_ext (fun N => clausesValue A F S N g) := by
  simp only [clausesValue, atomicValue, holdsValue, successorValue, appendValue, _root_.biimp]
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
      (pair_congr bv_refl (pair_congr inf_le_left bv_refl)) inf_le_right

private theorem canonical_atomic (R : bSet β → bSet β → β)
    (hR : ∀ {Δ x x' y y'}, Δ ≤ x =ᴮ x' → Δ ≤ y =ᴮ y' → Δ ≤ R x y → Δ ≤ R x' y')
    {n : ℕ} (A : bSet β) (v : Fin n → bSet β) {Γ : β}
    (hv : ∀ i, Γ ≤ v i ∈ᴮ A) (i j : ℕ) :
    Γ ⊓ atomicValue R A (tupleGraph v) (check (PSet.ofNat i)) (check (PSet.ofNat j)) =
      Γ ⊓ (if hi : i < n then if hj : j < n then R (v ⟨i, hi⟩) (v ⟨j, hj⟩) else ⊥ else ⊥) := by
  by_cases hi : i < n
  · by_cases hj : j < n
    · simp only [dif_pos hi, dif_pos hj]
      let hf := (tupleGraph_assignment A v hv).trans (assignmentValue_le_is_function _ _ _)
      have he (k : Fin n) : Γ ≤ tupleValues n A (tupleGraph v) hf k =ᴮ v k :=
        (tupleValues_pair_mem n A (tupleGraph v) hf k).trans_eq (tupleGraph_pair_value v k _)
      apply (atomicValue_normalized R hR n A (tupleGraph v) hf ⟨i, hi⟩ ⟨j, hj⟩).trans
      apply le_antisymm
      · exact le_inf inf_le_left (hR (inf_le_left.trans (he _))
          (inf_le_left.trans (he _)) inf_le_right)
      · exact le_inf inf_le_left (hR (bv_symm (inf_le_left.trans (he _)))
          (bv_symm (inf_le_left.trans (he _))) inf_le_right)
    · simp only [dif_pos hi, dif_neg hj, atomicValue,
        tupleGraph_pair_outside v (Nat.le_of_not_gt hj), bot_inf_eq, inf_bot_eq, iSup_bot]
  · simp only [dif_neg hi, atomicValue,
      tupleGraph_pair_outside v (Nat.le_of_not_gt hi), bot_inf_eq, inf_bot_eq, iSup_bot]

private theorem atomic_clause (k : ℕ) (mkTree : ℕ → ℕ → Tree)
    (R : bSet β → bSet β → β)
    (hR : ∀ {Δ x x' y y'}, Δ ≤ x =ᴮ x' → Δ ≤ y =ᴮ y' → Δ ≤ R x y → Δ ≤ R x' y')
    (hname : ∀ i j, treeName (mkTree i j) =
      (binaryB k (check (PSet.ofNat i)) (check (PSet.ofNat j)) : bSet β))
    (htruth : ∀ (A : bSet β) {n : ℕ} (v : Fin n → bSet β) i j,
      treeTruth A (mkTree i j) v =
        if hi : i < n then if hj : j < n then R (v ⟨i, hi⟩) (v ⟨j, hj⟩) else ⊥ else ⊥)
    {n : ℕ} (A : bSet β) (v : Fin n → bSet β) {Γ : β} (hv : ∀ i, Γ ≤ v i ∈ᴮ A) :
    Γ ≤ ⨅ i : bSet β, imp (i ∈ᴮ omega) (⨅ j : bSet β, imp (j ∈ᴮ omega)
      (imp (binaryB k i j ∈ᴮ check catalogue)
        (_root_.biimp (holdsValue (certificate A) (check (domainP n)) (binaryB k i j) (tupleGraph v))
          (atomicValue R A (tupleGraph v) i j)))) := by
  apply le_iInf; intro i; rw [← deduction]
  apply le_iInf; intro j; rw [← deduction]
  rw [← deduction]
  apply le_of_locally_le
  intro Δ hΔ hle
  have hΔΓ : Δ ≤ Γ := hle.trans (inf_le_left.trans (inf_le_left.trans inf_le_left))
  obtain ⟨a, Δ₁, h₁, h₁Δ, hi⟩ := eq_check_of_mem_check hΔ
    (hle.trans (inf_le_left.trans (inf_le_left.trans inf_le_right)))
  obtain ⟨b, Θ, hΘ, hΘ₁, hj⟩ := eq_check_of_mem_check h₁
    (h₁Δ.trans (hle.trans (inf_le_left.trans inf_le_right)))
  have hΘΔ : Θ ≤ Δ := hΘ₁.trans h₁Δ
  have hcode : Θ ≤ binaryB k i j =ᴮ treeName (mkTree a.down b.down) := by
    rw [hname]
    exact pair_congr bv_refl (pair_congr (hΘ₁.trans hi) hj)
  have hh := holds_restricted_congr (certificate A)
    (n := check (domainP n)) (g := tupleGraph v) bv_refl hcode bv_refl
  have hat := (bext_restricted (atomic_ext_left R A (tupleGraph v) j) (hΘ₁.trans hi)).trans
    (bext_restricted (atomic_ext_right R A (tupleGraph v) (check (PSet.ofNat a.down))) hj)
  have hcan := (canonical_atomic R hR A v (fun s => hΘΔ.trans (hΔΓ.trans (hv s))) a.down b.down).trans
    (congrArg (Θ ⊓ ·) (htruth A v a.down b.down).symm)
  refine ⟨Θ, hΘ, hΘΔ, biimp_of_restricted_eq ?_⟩
  exact hh.trans ((certificate_holds A (mkTree a.down b.down) v
    (fun s => hΘΔ.trans (hΔΓ.trans (hv s)))).trans (hcan.symm.trans hat.symm))

private theorem restricted_imp_le {Γ a a' b b' : β}
    (ha : Γ ⊓ a = Γ ⊓ a') (hb : Γ ⊓ b = Γ ⊓ b') :
    Γ ⊓ imp a b ≤ Γ ⊓ imp a' b' := by
  apply le_inf inf_le_left
  rw [← deduction]
  have hΓ : Γ ⊓ imp a b ⊓ a' ≤ Γ := inf_le_left.trans inf_le_left
  have ha' : Γ ⊓ imp a b ⊓ a' ≤ a :=
    ((le_inf hΓ inf_le_right).trans_eq ha.symm).trans inf_le_right
  have hb₀ : Γ ⊓ imp a b ⊓ a' ≤ b :=
    (le_inf (inf_le_left.trans inf_le_right) ha').trans bv_imp_elim
  exact ((le_inf hΓ hb₀).trans_eq hb).trans inf_le_right

private theorem restricted_imp_congr {Γ a a' b b' : β}
    (ha : Γ ⊓ a = Γ ⊓ a') (hb : Γ ⊓ b = Γ ⊓ b') :
    Γ ⊓ imp a b = Γ ⊓ imp a' b' :=
  le_antisymm (restricted_imp_le ha hb) (restricted_imp_le ha.symm hb.symm)

private theorem bounded_forall_le (A : bSet β) (P Q : bSet β → β) {Γ : β}
    (h : ∀ x, (Γ ⊓ (x ∈ᴮ A)) ⊓ P x = (Γ ⊓ (x ∈ᴮ A)) ⊓ Q x) :
    Γ ⊓ (⨅ x : bSet β, imp (x ∈ᴮ A) (P x)) ≤
      Γ ⊓ (⨅ x : bSet β, imp (x ∈ᴮ A) (Q x)) := by
  apply le_inf inf_le_left
  apply le_iInf; intro x; rw [← deduction]
  have hΓ : Γ ⊓ (⨅ x : bSet β, imp (x ∈ᴮ A) (P x)) ⊓ (x ∈ᴮ A) ≤ Γ ⊓ (x ∈ᴮ A) :=
    le_inf (inf_le_left.trans inf_le_left) inf_le_right
  have hp : Γ ⊓ (⨅ x : bSet β, imp (x ∈ᴮ A) (P x)) ⊓ (x ∈ᴮ A) ≤ P x :=
    (le_inf (inf_le_left.trans (inf_le_right.trans (iInf_le _ x))) inf_le_right).trans bv_imp_elim
  exact ((le_inf hΓ hp).trans_eq (h x)).trans inf_le_right

private theorem bounded_forall_congr (A : bSet β) (P Q : bSet β → β) {Γ : β}
    (h : ∀ x, (Γ ⊓ (x ∈ᴮ A)) ⊓ P x = (Γ ⊓ (x ∈ᴮ A)) ⊓ Q x) :
    Γ ⊓ (⨅ x : bSet β, imp (x ∈ᴮ A) (P x)) =
      Γ ⊓ (⨅ x : bSet β, imp (x ∈ᴮ A) (Q x)) :=
  le_antisymm (bounded_forall_le A P Q h) (bounded_forall_le A Q P (fun x => (h x).symm))

private theorem imp_clause {n : ℕ} (A : bSet β) (v : Fin n → bSet β) {Γ : β}
    (hv : ∀ i, Γ ≤ v i ∈ᴮ A) :
    Γ ≤ ⨅ p : bSet β, ⨅ q : bSet β, imp (binaryB 3 p q ∈ᴮ check catalogue)
      (_root_.biimp (holdsValue (certificate A) (check (domainP n)) (binaryB 3 p q) (tupleGraph v))
        (imp (holdsValue (certificate A) (check (domainP n)) p (tupleGraph v))
          (holdsValue (certificate A) (check (domainP n)) q (tupleGraph v)))) := by
  apply le_iInf; intro p
  apply le_iInf; intro q; rw [← deduction]
  apply le_of_locally_le
  intro Δ hΔ hle
  obtain ⟨a, b, Θ, hΘ, hΘΔ, hp, hq⟩ := exists_local_imp p q hΔ (hle.trans inf_le_right)
  have hvΘ (i : Fin n) : Θ ≤ v i ∈ᴮ A := hΘΔ.trans (hle.trans (inf_le_left.trans (hv i)))
  have hh := holds_restricted_congr (certificate A) (n := check (domainP n)) (g := tupleGraph v)
    (p := binaryB 3 p q) (q := treeName (.imp a b))
    bv_refl (pair_congr bv_refl (pair_congr hp hq)) bv_refl
  have ha := (holds_restricted_congr (certificate A) (n := check (domainP n))
    (g := tupleGraph v) bv_refl hp bv_refl).trans (certificate_holds A a v hvΘ)
  have hb := (holds_restricted_congr (certificate A) (n := check (domainP n))
    (g := tupleGraph v) bv_refl hq bv_refl).trans (certificate_holds A b v hvΘ)
  exact ⟨Θ, hΘ, hΘΔ, biimp_of_restricted_eq
    (hh.trans ((certificate_holds A (.imp a b) v hvΘ).trans
      (restricted_imp_congr ha hb).symm))⟩

private theorem all_clause {n : ℕ} (A : bSet β) (v : Fin n → bSet β) {Γ : β}
    (hv : ∀ i, Γ ≤ v i ∈ᴮ A) :
    Γ ≤ ⨅ p : bSet β, imp (allB p ∈ᴮ check catalogue)
      (_root_.biimp (holdsValue (certificate A) (check (domainP n)) (allB p) (tupleGraph v))
        (⨅ x : bSet β, imp (x ∈ᴮ A) (⨆ m : bSet β, ⨆ w : bSet β,
          successorValue (check (domainP n)) m ⊓
            (appendValue (check (domainP n)) (tupleGraph v) x w ⊓
              holdsValue (certificate A) m p w)))) := by
  apply le_iInf; intro p; rw [← deduction]
  apply le_of_locally_le
  intro Δ hΔ hle
  obtain ⟨a, Θ, hΘ, hΘΔ, hp⟩ := exists_local_all p hΔ (hle.trans inf_le_right)
  have hvΘ (i : Fin n) : Θ ≤ v i ∈ᴮ A := hΘΔ.trans (hle.trans (inf_le_left.trans (hv i)))
  have hh := (holds_restricted_congr (certificate A) (n := check (domainP n))
    (g := tupleGraph v) bv_refl (pair_congr bv_refl hp) bv_refl).trans
      (certificate_holds A (.all a) v hvΘ)
  refine ⟨Θ, hΘ, hΘΔ, biimp_of_restricted_eq (hh.trans ?_)⟩
  symm
  simp_rw [successor_append_holds]
  apply bounded_forall_congr
  intro x
  have hvx : ∀ i : Fin (n + 1), Θ ⊓ (x ∈ᴮ A) ≤
      (Fin.snoc v x : Fin (n + 1) → bSet β) i ∈ᴮ A := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [Fin.snoc_last] using (show Θ ⊓ (x ∈ᴮ A) ≤ x ∈ᴮ A from inf_le_right)
    · simpa only [Fin.snoc_castSucc] using inf_le_left.trans (hvΘ j)
  exact (holds_restricted_congr (certificate A) (le_top.trans (successor_domainP n))
    (inf_le_left.trans hp) (le_top.trans (append_tupleGraph v x))).trans
      (certificate_holds A a (Fin.snoc v x) hvx)

theorem canonical_clauses {n : ℕ} (A : bSet β) (v : Fin n → bSet β) {Γ : β}
    (hv : ∀ i, Γ ≤ v i ∈ᴮ A) :
    Γ ≤ clausesValue A (check catalogue) (certificate A) (check (domainP n)) (tupleGraph v) := by
  apply le_inf
  · apply le_sup_of_le_right
    apply le_compl_iff_disjoint_left.mpr
    apply disjoint_iff_inf_le.mpr
    have h := certificate_holds A .falsum v hv
    simpa only [treeTruth, treeName, inf_bot_eq, inf_comm] using h.le
  · apply le_inf
    · exact atomic_clause 1 Tree.equal (fun x y => x =ᴮ y)
        (fun hx hy hh => bv_trans (bv_symm hx) (bv_trans hh hy))
        (fun _ _ => rfl) (fun _ _ _ _ _ => rfl) A v hv
    · apply le_inf
      · exact atomic_clause 2 Tree.mem (fun x y => x ∈ᴮ y)
          (fun hx hy hh => mem_congr hx hy hh)
          (fun _ _ => rfl) (fun _ _ _ _ _ => rfl) A v hv
      · exact le_inf (imp_clause A v hv) (all_clause A v hv)

/-- The explicit small certificate satisfies the actual internally quantified
recursion predicate over every named set domain. -/
theorem certificate_recursion (A : bSet β) :
    (⊤ : β) ≤ recursionValue A (check catalogue) (certificate A) := by
  apply le_inf catalogue_subformulas
  apply le_iInf; intro N; rw [← deduction]
  apply le_iInf; intro g; rw [← deduction]
  apply le_of_locally_le
  intro Γ hΓ hle
  obtain ⟨k, Δ, hΔ, hΔΓ, he⟩ := eq_check_of_mem_check hΓ
    (hle.trans (inf_le_left.trans inf_le_right))
  let n : ℕ := k.down
  have hn : Δ ≤ N =ᴮ check (domainP n) :=
    bv_trans he (le_top.trans (bv_symm (domainP_check_ofNat n)))
  have hf : Δ ≤ is_function (check (domainP n)) A g :=
    (le_inf hn ((hΔΓ.trans (hle.trans inf_le_right)).trans
      (assignmentValue_le_is_function N A g))).trans (B_ext_is_function_left _ _)
  let v := tupleValues n A g hf
  have hg : Δ ≤ g =ᴮ tupleGraph v := tupleValues_graph n A g hf
  have hc : Δ ≤ clausesValue A (check catalogue) (certificate A)
      (check (domainP n)) (tupleGraph v) := canonical_clauses A v (tupleValues_mem n A g hf)
  have hg' : Δ ≤ clausesValue A (check catalogue) (certificate A) (check (domainP n)) g :=
    bv_rw' hg (h_congr := clauses_ext_graph A _ _ _) (H_new := hc)
  exact ⟨Δ, hΔ, hΔΓ,
    bv_rw' hn (h_congr := clauses_ext_length A _ _ g) (H_new := hg')⟩

/-- Completeness is supplied by the concrete certificate, not by a witness assumption. -/
theorem satisfactionValue_complete (A : bSet β) (p : Tree) {n : ℕ}
    (v : Fin n → bSet β) {Γ : β} (hv : ∀ i, Γ ≤ v i ∈ᴮ A) :
    Γ ⊓ treeTruth A p v ≤
      satisfactionValue A (check p.code.out) (check (domainP n)) (tupleGraph v) := by
  apply le_iSup_of_le (check catalogue)
  apply le_iSup_of_le (certificate A)
  apply le_inf (le_top.trans (certificate_recursion A))
  apply le_inf
  · exact subst_congr_mem_left' (le_top.trans (treeName_code p))
      (le_top.trans (treeName_mem_catalogue p))
  · have hh := (certificate_holds A p v hv).ge.trans inf_le_right
    exact subst_congr_mem_left' (pair_congr (le_top.trans (treeName_code p)) bv_refl) hh

/-- Exact semantics of the existential satisfaction predicate for every genuine tree. -/
theorem satisfactionValue_eq_treeTruth (A : bSet β) (p : Tree) {n : ℕ}
    (v : Fin n → bSet β) {Γ : β} (hv : ∀ i, Γ ≤ v i ∈ᴮ A) :
    Γ ⊓ satisfactionValue A (check p.code.out) (check (domainP n)) (tupleGraph v) =
      Γ ⊓ treeTruth A p v :=
  le_antisymm (le_inf inf_le_left (satisfactionValue_sound A p v hv))
    (le_inf inf_le_left (satisfactionValue_complete A p v hv))

/-- The final equality concerns the literal encoded first-order satisfaction formula. -/
theorem satisfactionFormula_eq_treeTruth (A : bSet β) (p : Tree) {n : ℕ}
    (v : Fin n → bSet β) {Γ : β} (hv : ∀ i, Γ ≤ v i ∈ᴮ A) :
    Γ ⊓ Fol.boolean_realize_bounded_formula (S := V β)
      (.cons (tupleGraph v) (.cons (check (domainP n)) (.cons (check p.code.out) (.cons A .nil))))
      (Erdos501.FOL.tr Scotts.FOL.Satisfaction.satisfactionFormula) .nil =
      Γ ⊓ treeTruth A p v := by
  rw [satisfactionFormula_realize]
  exact satisfactionValue_eq_treeTruth A p v hv

end Scotts.Forcing.CertificateRecursion
end Mod_Scotts_Forcing_CertificateRecursion

section Mod_Scotts_Cohen_GenericPlacement
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Placement and a concrete forth step for generic Cohen tuples

Genericity supplies placements for actual local actions on strongly extending complete
factors. Extending a current intertwiner, applying invariant enlargement, and using such a
placement gives the forth step in the conjugacy construction.
-/

namespace Scotts.Cohen

universe u v
variable {I : Type u} {J : Type v}

/-- The usual placement formulation of genericity for a countable tuple. -/
theorem IsGenericFamily.place [Countable J] {g : J → Algebra I ≃o Algebra I}
    (hg : IsGenericFamily g) (C D : Set (Algebra I))
    (hstrong : ∃ s t : Set I, t.Countable ∧ s ⊆ t ∧ ∃ w : Algebra I ≃o Algebra I,
      w '' coordinateFactor s = C ∧ w '' coordinateFactor t = D)
    (hC : ∀ j, g j '' C = C) (τ : J → D ≃o D)
    (hτ : ∀ j (b : C) (hb : b.val ∈ D), (τ j ⟨b.val, hb⟩).val = g j b.val) :
    ∃ a : Algebra I ≃o Algebra I,
      (∀ b : C, a b.val = b.val) ∧
      ∀ j (b : D), g j (a b.val) = a (τ j b).val := by
  let d : GenericRequirement I J Unit := {
    rows := Set.univ
    countable_rows := Set.to_countable _
    selection := fun _ => ()
    base := C
    target := D
    strong := hstrong
    baseAction := fun j => imageOntoOrderIso (g j.val) C C (hC j.val)
    targetAction := fun j => τ j.val
    agrees := fun j b hb => hτ j.val b hb }
  have hbase : d.BaseCompatible (fun _ _ => OrderIso.refl _) g := fun _ _ => rfl
  obtain ⟨a, ha, hτa⟩ := hg d hbase
  exact ⟨a, ha, fun j b => hτa ⟨j, Set.mem_univ j⟩ b⟩

/-- A forth step through a literal countable coordinate factor. The new full map extends
the prescribed local intertwiner and intertwines the tuples throughout that larger factor.
Its target factor is the actual automorphic image of this domain. -/
theorem exists_generic_forth [Uncountable I] [Countable J]
    (g h : J → Algebra I ≃o Algebra I) (hh : IsGenericFamily h)
    (C D : PresentedFactor I) (p : C.carrier ≃o D.carrier)
    (hC : ∀ j, g j '' C.carrier = C.carrier)
    (hD : ∀ j, h j '' D.carrier = D.carrier)
    (hp : ∀ j (b : C.carrier),
      (p ⟨g j b.val, ((image_eq_self_iff_mem _ _).mp (hC j) b.val).mpr b.property⟩).val =
        h j (p b).val)
    (s : Set I) (hs : s.Countable) :
    ∃ A : Set I, ∃ w : Algebra I ≃o Algebra I,
      A.Countable ∧ s ⊆ A ∧ C.coordinates ⊆ A ∧
      C.presentation '' coordinateFactor A = coordinateFactor A ∧
      (∀ j, g j '' coordinateFactor A = coordinateFactor A) ∧
      (∀ b : C.carrier, w b.val = (p b).val) ∧
      ∀ j (b : coordinateFactor A), w (g j b.val) = h j (w b.val) := by
  classical
  obtain ⟨v, hv⟩ := PresentedFactor.exists_extension C D p
  have hvC : v '' C.carrier = D.carrier := extension_image p v hv
  obtain ⟨A, hA, hsA, hAinv, hCA⟩ := PresentedFactor.exists_countable_coordinate_enlargement
    (fun _ : Unit => C) (Set.range g) (Set.countable_range g) s hs
  have hCAcoord : C.coordinates ⊆ A := (hCA ()).1
  have huA : C.presentation '' coordinateFactor A = coordinateFactor A := (hCA ()).2
  have hgA : ∀ j, g j '' coordinateFactor A = coordinateFactor A :=
    fun j => hAinv (g j) ⟨j, rfl⟩
  have hCsubA : C.carrier ⊆ coordinateFactor A := by
    change C.presentation '' coordinateFactor C.coordinates ⊆ _
    calc
      C.presentation '' coordinateFactor C.coordinates ⊆ C.presentation '' coordinateFactor A :=
        Set.image_mono (fun _ hb => hb.mono hCAcoord)
      _ = coordinateFactor A := huA
  let E := v '' coordinateFactor A
  let τ := fun j => imageOntoOrderIso (transportAuto v (g j)) E E (by
    rw [transportAuto_image, hgA j])
  have hstrong : ∃ a b : Set I, b.Countable ∧ a ⊆ b ∧
      ∃ w : Algebra I ≃o Algebra I,
        w '' coordinateFactor a = D.carrier ∧ w '' coordinateFactor b = E := by
    refine ⟨C.coordinates, A, hA, hCAcoord, C.presentation.trans v, ?_, ?_⟩
    · rw [trans_image]
      exact hvC
    · rw [trans_image, huA]
  have hτ : ∀ j (b : D.carrier) (hb : b.val ∈ E), (τ j ⟨b.val, hb⟩).val = h j b.val := by
    intro j b hb
    let c := p.symm b
    have hc : v c.val = b.val := (hv c).trans (congrArg Subtype.val (p.apply_symm_apply b))
    have hgc : g j c.val ∈ C.carrier :=
      ((image_eq_self_iff_mem _ _).mp (hC j) c.val).mpr c.property
    change v (g j (v.symm b.val)) = h j b.val
    rw [← hc, OrderIso.symm_apply_apply]
    calc
      v (g j c.val) = (p ⟨g j c.val, hgc⟩).val := hv ⟨g j c.val, hgc⟩
      _ = h j (p c).val := hp j c
      _ = h j (v c.val) := congrArg (h j) (hv c).symm
  obtain ⟨a, hafix, ha⟩ := hh.place D.carrier E hstrong hD τ hτ
  refine ⟨A, v.trans a, hA, hsA, hCAcoord, huA, hgA, ?_, ?_⟩
  · intro b
    change a (v b.val) = (p b).val
    rw [hv b]
    exact hafix (p b)
  · intro j b
    have hbE : v b.val ∈ E := Set.mem_image_of_mem v b.property
    have heq := ha j ⟨v b.val, hbE⟩
    change h j (a (v b.val)) = a (v (g j (v.symm (v b.val)))) at heq
    rw [OrderIso.symm_apply_apply] at heq
    exact heq.symm

end Scotts.Cohen
end Mod_Scotts_Cohen_GenericPlacement

section Mod_Scotts_Cohen_RelativeTemplateGenericity
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Local genericity for ground templates in the full relative group

Requirements retain their native countable row sets and strongly presented
ground factors. The matrix entries and multipliers are actual automorphisms
of the product fixing its left factor. Satisfaction is obtained on a positive
refinement of each positive left condition; no global ground placement or
description of arbitrary internal factors is asserted.
-/

open Flypitch Flypitch.RegularOpens
open Scotts.Forcing.ProductRelativeAutomorphisms (leftFixer)

namespace Scotts.Cohen

universe v w
variable {I X : Type} {R : Type v} {L : Type w}
  [TopologicalSpace X] [Nonempty X]

namespace GenericRequirement

variable (d : GenericRequirement I R L)
  (Q : R → L → leftFixer X (Set I))
  {a a' : RegularOpens X} {g : R → leftFixer X (Set I)}

/-- Base equations persist on any smaller left condition. -/
theorem RelativeBaseCompatible.restrict
    (h : d.RelativeBaseCompatible Q a g) (haa : a' ≤ a) :
    d.RelativeBaseCompatible Q a' g :=
  fun k b => restrict_relative_cut haa (h k b)

/-- A placement valid on one left condition remains valid on a refinement. -/
theorem RelativeWitness.restrict
    (h : d.RelativeWitness Q a g) (haa : a' ≤ a) :
    d.RelativeWitness Q a' g := by
  obtain ⟨z, hzfix, hz⟩ := h
  exact ⟨z, hzfix, fun k b => restrict_relative_cut haa (hz k b)⟩

end GenericRequirement

/-- Every ground requirement is satisfied on a positive refinement of each
positive left condition. The refinement can depend on the requirement. -/
def LocallySatisfiesMatrix (Q : R → L → leftFixer X (Set I))
    (g : R → leftFixer X (Set I)) : Prop :=
  ∀ (d : GenericRequirement I R L) (a : RegularOpens X), ⊥ < a →
    ∃ δ : RegularOpens X, ⊥ < δ ∧ δ ≤ a ∧ d.RelativeSatisfied Q δ g

/-- A base-compatible ground template has a ground placement on a positive
left refinement. The family itself may consist of arbitrary relative maps. -/
def IsLocallyGenericFamily (g : R → leftFixer X (Set I)) : Prop :=
  ∀ (d : GenericRequirement I R Unit) (a : RegularOpens X), ⊥ < a →
    d.RelativeBaseCompatible (fun _ _ => 1) a g →
    ∃ δ : RegularOpens X, ⊥ < δ ∧ δ ≤ a ∧
      d.RelativeWitness (fun _ _ => 1) δ g

/-- Every native column selection of a locally satisfying relative matrix is
locally generic. Group multiplication applies the selected entry first and
then the multiplier; no injectivity of the column selector is needed. -/
theorem LocallySatisfiesMatrix.generic_selection
    {Q : R → L → leftFixer X (Set I)} {g : R → leftFixer X (Set I)}
    (h : LocallySatisfiesMatrix Q g) (f : R → L) :
    IsLocallyGenericFamily (fun r => g r * Q r (f r)) := by
  intro d a ha hbase
  let d' : GenericRequirement I R L := {
    rows := d.rows
    countable_rows := d.countable_rows
    selection := fun k => f k.val
    base := d.base
    target := d.target
    strong := d.strong
    baseAction := d.baseAction
    targetAction := d.targetAction
    agrees := d.agrees }
  have hbase' : d'.RelativeBaseCompatible Q a g := by
    intro k b
    exact hbase k b
  obtain ⟨δ, hδ, hδa, hsat⟩ := h d' a ha
  obtain ⟨z, hzfix, hz⟩ := hsat (hbase'.restrict d' Q hδa)
  refine ⟨δ, hδ, hδa, z, hzfix, ?_⟩
  intro k b
  exact hz k b

end Scotts.Cohen
end Mod_Scotts_Cohen_RelativeTemplateGenericity

section Mod_Scotts_Cohen_CountableRowStates
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Countably many changed rows of actual coordinate partial automorphisms.
The countable graph of the changes determines a state. Coherent countable
unions retain the base literally on every row which was never changed. -/

namespace Scotts.Cohen.CountableRowStates

universe u v w z
variable {I : Type u} {R : Type v}

/-- The base rows are prescribed; only countably many rows may differ. -/
def State (p₀ : R → CoordinatePartialAuto I) :=
  {p : R → CoordinatePartialAuto I // {r | p r ≠ p₀ r}.Countable}

def changed {p₀ : R → CoordinatePartialAuto I} (p : State p₀) : Set R :=
  {r | p.val r ≠ p₀ r}

theorem changed_countable {p₀ : R → CoordinatePartialAuto I} (p : State p₀) :
    (changed p).Countable := p.property

def base (p₀ : R → CoordinatePartialAuto I) : State p₀ :=
  ⟨p₀, by simp⟩

def Extends {p₀ : R → CoordinatePartialAuto I} (p q : State p₀) : Prop :=
  ∀ r, (p.val r).Extends (q.val r)

theorem extends_refl {p₀ : R → CoordinatePartialAuto I} (p : State p₀) : Extends p p :=
  fun r => (p.val r).extends_refl

theorem Extends.trans {p₀ : R → CoordinatePartialAuto I} {p q r : State p₀}
    (hrq : Extends r q) (hqp : Extends q p) : Extends r p :=
  fun i => (hrq i).trans (hqp i)

/-- Only the changed values, and their row labels, enter the countable code. -/
def differenceGraph {p₀ : R → CoordinatePartialAuto I} (p : State p₀) :
    CountableSet (R × CoordinatePartialAuto I) :=
  ⟨(fun r => (r, p.val r)) '' changed p, p.property.image _⟩

theorem mem_differenceGraph {p₀ : R → CoordinatePartialAuto I} (p : State p₀)
    (r : R) (a : CoordinatePartialAuto I) :
    (r, a) ∈ (differenceGraph p).val ↔ p.val r ≠ p₀ r ∧ p.val r = a := by
  constructor
  · rintro ⟨s, hs, he⟩
    have hsr : s = r := congrArg Prod.fst he
    subst s
    exact ⟨hs, congrArg Prod.snd he⟩
  · rintro ⟨hr, rfl⟩
    exact ⟨r, hr, rfl⟩

theorem differenceGraph_injective (p₀ : R → CoordinatePartialAuto I) :
    Function.Injective (differenceGraph : State p₀ → CountableSet (R × CoordinatePartialAuto I)) := by
  intro p q he
  have hg : (differenceGraph p).val = (differenceGraph q).val := congrArg Subtype.val he
  have hrow (r : R) (hp : p.val r ≠ p₀ r) : p.val r = q.val r := by
    have hm := (mem_differenceGraph p r (p.val r)).mpr ⟨hp, rfl⟩
    rw [hg] at hm
    exact ((mem_differenceGraph q r (p.val r)).mp hm).2.symm
  have hrow' (r : R) (hq : q.val r ≠ p₀ r) : q.val r = p.val r := by
    have hm := (mem_differenceGraph q r (q.val r)).mpr ⟨hq, rfl⟩
    rw [← hg] at hm
    exact ((mem_differenceGraph p r (q.val r)).mp hm).2.symm
  apply Subtype.ext
  funext r
  by_cases hp : p.val r = p₀ r
  · by_cases hq : q.val r = p₀ r
    · exact hp.trans hq.symm
    · exact (hrow' r hq).symm
  · exact hrow r hp

/-- No CH is used: a countable difference graph gives a continuum-sized
catalogue whenever the row labels and individual partial maps have that bound. -/
theorem cardinal_le_continuum {R : Type u} (p₀ : R → CoordinatePartialAuto I)
    (hR : Cardinal.mk R ≤ Cardinal.continuum)
    (hP : Cardinal.mk (CoordinatePartialAuto I) ≤ Cardinal.continuum) :
    Cardinal.mk (State p₀) ≤ Cardinal.continuum :=
  (Cardinal.mk_le_of_injective (differenceGraph_injective p₀)).trans
    (countableSet_cardinal_le_continuum (prod_cardinal_le_continuum hR hP))

section Union

variable {K : Type w} [LinearOrder K] [Countable K]
variable (p₀ : R → CoordinatePartialAuto I) (p : K → State p₀)
variable (hbase : ∀ k, Extends (p k) (base p₀))
variable (hmono : ∀ ⦃i j : K⦄, i ≤ j → Extends (p j) (p i))

noncomputable def unionWithBase : State p₀ := by
  classical
  let s : Set R := ⋃ k, changed (p k)
  let f : R → CoordinatePartialAuto I := fun r =>
    if r ∈ s then
      CoordinatePartialAuto.unionWithBase (p₀ r) (fun k => (p k).val r)
        (fun k => hbase k r) (fun {_ _} hij => hmono hij r)
    else p₀ r
  refine ⟨f, (Set.countable_iUnion (fun k => changed_countable (p k))).mono ?_⟩
  intro r hr
  by_contra hn
  exact hr (if_neg hn)

theorem unionWithBase_changed_subset :
    changed (unionWithBase p₀ p hbase hmono) ⊆ ⋃ k, changed (p k) := by
  classical
  intro r hr
  by_contra hn
  exact hr (if_neg hn)

theorem unionWithBase_eq_base_of_not_changed (r : R)
    (hr : r ∉ ⋃ k, changed (p k)) :
    (unionWithBase p₀ p hbase hmono).val r = p₀ r := by
  classical
  exact if_neg hr

theorem unionWithBase_extends_base : Extends (unionWithBase p₀ p hbase hmono) (base p₀) := by
  classical
  intro r
  by_cases hr : r ∈ ⋃ k, changed (p k)
  · change CoordinatePartialAuto.Extends (if r ∈ ⋃ k, changed (p k) then _ else _) _
    rw [if_pos hr]
    exact CoordinatePartialAuto.unionWithBase_extends_base _ _ _ _
  · rw [unionWithBase_eq_base_of_not_changed p₀ p hbase hmono r hr]
    exact (p₀ r).extends_refl

theorem unionWithBase_extends (k : K) : Extends (unionWithBase p₀ p hbase hmono) (p k) := by
  classical
  intro r
  by_cases hr : r ∈ ⋃ k, changed (p k)
  · change CoordinatePartialAuto.Extends (if r ∈ ⋃ k, changed (p k) then _ else _) _
    rw [if_pos hr]
    exact CoordinatePartialAuto.unionWithBase_extends _ _ _ _ k
  · rw [unionWithBase_eq_base_of_not_changed p₀ p hbase hmono r hr]
    have he : (p k).val r = p₀ r := by
      by_contra hn
      exact hr (Set.mem_iUnion.mpr ⟨k, hn⟩)
    rw [he]
    exact (p₀ r).extends_refl

end Union

/-- A requirement changes only its participating rows, so its extension stays
inside the same countable-difference state space. -/
theorem exists_resolving_extension_preserving_rows [Uncountable I]
    {L : Type z} {p₀ : R → CoordinatePartialAuto I}
    (d : GenericRequirement I R L) (q : R → L → Algebra I ≃o Algebra I)
    (p : State p₀) :
    ∃ p' : State p₀, Extends p' p ∧ d.Resolved q p'.val ∧
      (changed p' ⊆ changed p ∪ d.rows) ∧
      ∀ r, r ∉ d.rows → p'.val r = p.val r := by
  obtain ⟨f, hf, hd, hunchanged⟩ := d.exists_resolving_extension_preserving_rows q p.val
  have hsupport : {r | f r ≠ p₀ r} ⊆ changed p ∪ d.rows := by
    intro r hr
    by_cases hrd : r ∈ d.rows
    · exact Or.inr hrd
    · exact Or.inl (by
        change p.val r ≠ p₀ r
        rw [← hunchanged r hrd]
        exact hr)
  let p' : State p₀ := ⟨f, (p.property.union d.countable_rows).mono hsupport⟩
  exact ⟨p', hf, hd, hsupport, hunchanged⟩

theorem exists_resolving_extension [Uncountable I]
    {L : Type z} {p₀ : R → CoordinatePartialAuto I}
    (d : GenericRequirement I R L) (q : R → L → Algebra I ≃o Algebra I)
    (p : State p₀) :
    ∃ p' : State p₀, Extends p' p ∧ d.Resolved q p'.val := by
  obtain ⟨p', hp', hd, _, _⟩ := exists_resolving_extension_preserving_rows d q p
  exact ⟨p', hp', hd⟩

end Scotts.Cohen.CountableRowStates
end Mod_Scotts_Cohen_CountableRowStates

section Mod_Scotts_Cohen_GenericCH
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Simultaneous generic multipliers under CH

The actual factor and local-map count supplies an omega-one schedule. This discharges the
bookkeeping hypothesis of the constructive theorem and yields generic selected families
for an arbitrary matrix with at most aleph-one rows and columns.
-/

namespace Scotts.Cohen

universe u
variable {I R L : Type u}

/-- The empty-row requirement exists even when the row or column types are empty. -/
def GenericRequirement.empty : GenericRequirement I R L where
  rows := ∅
  countable_rows := Set.countable_empty
  selection k := False.elim k.property
  base := coordinateFactor ∅
  target := coordinateFactor ∅
  strong := ⟨∅, ∅, Set.countable_empty, Set.Subset.rfl, OrderIso.refl _, by simp, by simp⟩
  baseAction k := False.elim k.property
  targetAction k := False.elim k.property
  agrees k := False.elim k.property

/-- The complete CH construction, with arbitrary prescribed initial coordinate maps.
Every selector of the matrix, without any injectivity condition, gives a generic family. -/
theorem exists_generic_matrix_extensions_CH [Uncountable I]
    (hCH : Cardinal.continuum.{u} = Cardinal.aleph 1)
    (hI : Cardinal.mk I ≤ Cardinal.aleph 1)
    (hR : Cardinal.mk R ≤ Cardinal.aleph 1)
    (hL : Cardinal.mk L ≤ Cardinal.aleph 1)
    (p₀ : R → CoordinatePartialAuto I) (q : R → L → Algebra I ≃o Algebra I) :
    ∃ g : R → Algebra I ≃o Algebra I,
      (∀ r (b : coordinateFactor (p₀ r).coordinates), g r b.val = ((p₀ r).iso b).val) ∧
      ∀ f : R → L, IsGenericFamily (fun r => (q r (f r)).trans (g r)) := by
  classical
  let O := (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType
  have hcardO : Cardinal.mk O = Cardinal.aleph 1 := Cardinal.mk_ord_toType _
  let : Nonempty O := Cardinal.mk_ne_zero_iff.mp
    (by rw [hcardO]; exact ne_of_gt (Cardinal.aleph_pos 1))
  let : ∀ i : O, Countable (Set.Iio i) := fun i =>
    Cardinal.mk_le_aleph0_iff.mp (Cardinal.lt_aleph_one_iff.mp (by
      have h := Cardinal.mk_Iio_lt i (by simp [O])
      simpa only [hcardO] using h))
  let : Nonempty (GenericRequirement I R L) := ⟨GenericRequirement.empty⟩
  have hreq : Cardinal.mk (GenericRequirement I R L) ≤ Cardinal.mk O := by
    rw [hcardO]
    exact genericRequirement_cardinal_le_aleph_one hCH hI hR hL
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp hreq
  let tasks : O → GenericRequirement I R L := Function.invFun e
  have htasks : Function.Surjective tasks := (Function.leftInverse_invFun e.injective).surjective
  obtain ⟨g, hg, hall⟩ := GenericConstruction.exists_satisfying_all p₀ q tasks htasks
  exact ⟨g, hg, generic_of_all_requirements q g hall⟩

/-- The simultaneous-multiplier lemma for arbitrary countable presented base factors.
Each multiplier fixes the entire specified factor, and all matrix selections are generic. -/
theorem exists_simultaneous_multipliers_CH [Uncountable I]
    (hCH : Cardinal.continuum.{u} = Cardinal.aleph 1)
    (hI : Cardinal.mk I ≤ Cardinal.aleph 1)
    (hR : Cardinal.mk R ≤ Cardinal.aleph 1)
    (hL : Cardinal.mk L ≤ Cardinal.aleph 1)
    (C : R → PresentedFactor I) (q : R → L → Algebra I ≃o Algebra I) :
    ∃ g : R → Algebra I ≃o Algebra I,
      (∀ r (b : (C r).carrier), g r b.val = b.val) ∧
      ∀ f : R → L, IsGenericFamily (fun r => (q r (f r)).trans (g r)) := by
  classical
  have henlarge (r : R) := PresentedFactor.exists_countable_coordinate_enlargement
    (fun _ : Unit => C r) ∅ Set.countable_empty ∅ Set.countable_empty
  choose S hS _hseed _hgroup hpres using henlarge
  let p₀ : R → CoordinatePartialAuto I := fun r => ⟨S r, hS r, OrderIso.refl _⟩
  obtain ⟨g, hg, hall⟩ := exists_generic_matrix_extensions_CH hCH hI hR hL p₀ q
  refine ⟨g, ?_, hall⟩
  intro r b
  have hsub : (C r).carrier ⊆ coordinateFactor (S r) := by
    change (C r).presentation '' coordinateFactor (C r).coordinates ⊆ _
    calc
      (C r).presentation '' coordinateFactor (C r).coordinates ⊆
          (C r).presentation '' coordinateFactor (S r) :=
        Set.image_mono (fun _ hb => hb.mono (hpres r ()).1)
      _ = coordinateFactor (S r) := (hpres r ()).2
  exact hg r ⟨b.val, hsub b.property⟩

end Scotts.Cohen
end Mod_Scotts_Cohen_GenericCH

section Mod_Scotts_Cohen_PartialAutoCounting
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Counting actual coordinate partial automorphisms

Retain the countable coordinate set and code the local map by its values on a
countable sequence of complete generators. This bounds the actual partial-map
type by continuum without counting arbitrary ambient extensions or assuming CH.
-/

namespace Scotts.Cohen

universe u
variable {I : Type u}

namespace CoordinatePartialAuto

/-- The coordinate carrier has its identity presentation as a small factor. -/
def countingFactor (p : CoordinatePartialAuto I) : SmallFactor I :=
  ⟨coordinateFactor p.coordinates,
    ⟨⟨p.coordinates, p.countable_coordinates, OrderIso.refl _⟩, by
      change id '' coordinateFactor p.coordinates = coordinateFactor p.coordinates
      exact Set.image_id _⟩⟩

/-- The coordinates are retained explicitly, so injectivity does not require
recovering a coordinate set from its complete factor carrier. -/
noncomputable def countingData (p : CoordinatePartialAuto I) :
    CountableSet I × (ℕ → Algebra I) :=
  (⟨p.coordinates, p.countable_coordinates⟩,
    SmallFactor.localMapCode p.countingFactor p.countingFactor p.iso)

theorem countingData_injective [Uncountable I] :
    Function.Injective (countingData : CoordinatePartialAuto I → _) := by
  rintro ⟨s, hs, σ⟩ ⟨t, ht, τ⟩ h
  have hst : s = t := congrArg (fun c => c.1.val) h
  subst t
  have hcode := congrArg Prod.snd h
  have hiso : σ = τ := SmallFactor.localMapCode_injective
    (countingFactor ⟨s, hs, σ⟩) (countingFactor ⟨s, hs, σ⟩) hcode
  subst τ
  rfl

end CoordinatePartialAuto

/-- Countable coordinate partial automorphisms form a catalogue of size at
most continuum whenever the uncountable coordinate type does. -/
theorem coordinatePartialAuto_cardinal_le_continuum [Uncountable I]
    (hI : Cardinal.mk I ≤ Cardinal.continuum) :
    Cardinal.mk (CoordinatePartialAuto I) ≤ Cardinal.continuum :=
  (Cardinal.mk_le_of_injective CoordinatePartialAuto.countingData_injective).trans
    (prod_cardinal_le_continuum (countableSet_cardinal_le_continuum hI)
      (sequence_cardinal_le_continuum (algebra_cardinal_le_continuum hI)))

end Scotts.Cohen
end Mod_Scotts_Cohen_PartialAutoCounting

section Mod_Scotts_Cohen_ProjectionSchedule
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! An explicit support schedule for relative Cohen splitting. At stage `n`
we include the finite support of the `n`th condition and all previously used
splitting coordinates, then choose one coordinate outside the base and that
finite set. When the coordinate type is countable, enumerating all finite
conditions makes the resulting relative tree rectangles genuinely dense. -/

namespace Scotts.Cohen

open Set Scotts.Forcing

variable {I : Type}

noncomputable def freshOutside (s : Set I) (hs : sᶜ.Infinite) (F : Finset I) : I :=
  (hs.exists_notMem_finset F).choose

theorem freshOutside_not_base (s : Set I) (hs : sᶜ.Infinite) (F : Finset I) :
    freshOutside s hs F ∉ s :=
  (hs.exists_notMem_finset F).choose_spec.1

theorem freshOutside_not_finset (s : Set I) (hs : sᶜ.Infinite) (F : Finset I) :
    freshOutside s hs F ∉ F :=
  (hs.exists_notMem_finset F).choose_spec.2

noncomputable def conditionSchedule (s : Set I) (hs : sᶜ.Infinite)
    (p : ℕ → Condition I) : ℕ → Finset I := by
  classical
  exact fun n => Nat.rec ((p 0).positive ∪ (p 0).negative)
    (fun n F => insert (freshOutside s hs F)
      (F ∪ ((p (n + 1)).positive ∪ (p (n + 1)).negative))) n

theorem conditionSchedule_support (s : Set I) (hs : sᶜ.Infinite)
    (p : ℕ → Condition I) (n : ℕ) :
    (↑(p n).positive ∪ ↑(p n).negative : Set I) ⊆ conditionSchedule s hs p n := by
  classical
  cases n with
  | zero => simp [conditionSchedule]
  | succ n =>
      intro i hi
      change i ∈ insert (freshOutside s hs (conditionSchedule s hs p n))
        (conditionSchedule s hs p n ∪ ((p (n+1)).positive ∪ (p (n+1)).negative))
      exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_union.mpr hi))

theorem exists_condition_support_schedule (s : Set I) (hs : sᶜ.Infinite)
    (p : ℕ → Condition I) :
    ∃ (S : ℕ → Set I) (e : ℕ → I),
      (∀ n, s ⊆ S n) ∧ (∀ n, e n ∉ S n) ∧
      (∀ n, insert (e n) (S n) ⊆ S (n + 1)) ∧
      (∀ n, Supports (S n) (p n).value.val) := by
  classical
  let F := conditionSchedule s hs p
  let S : ℕ → Set I := fun n => s ∪ (F n : Set I)
  let e : ℕ → I := fun n => freshOutside s hs (F n)
  refine ⟨S, e, fun _ => Set.subset_union_left, ?_, ?_, ?_⟩
  · intro n hn
    rcases hn with hn | hn
    · exact freshOutside_not_base s hs (F n) hn
    · exact freshOutside_not_finset s hs (F n) hn
  · intro n i hi
    rcases hi with hi | hi
    · subst i
      apply Or.inr
      change e n ∈ insert (e n) (F n ∪ ((p (n+1)).positive ∪ (p (n+1)).negative))
      exact Finset.mem_insert_self _ _
    · rcases hi with hi | hi
      · exact Or.inl hi
      · apply Or.inr
        change i ∈ insert (e n) (F n ∪ ((p (n+1)).positive ∪ (p (n+1)).negative))
        exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hi)
  · intro n x y hxy
    apply (p n).cylinder_agreement
    intro i hi
    exact hxy i (Or.inr (conditionSchedule_support s hs p n hi))

theorem exists_condition_enumeration [Countable I] :
    ∃ p : ℕ → Condition I, Function.Surjective p := by
  classical
  have hcount : Countable (Condition I) := by
    let f : Condition I → Finset I × Finset I := fun p => (p.positive, p.negative)
    apply Function.Injective.countable (f := f)
    intro p q h
    have hpos := congrArg Prod.fst h
    have hneg := congrArg Prod.snd h
    cases p
    cases q
    simp only [Condition.mk.injEq]
    exact ⟨hpos, hneg⟩
  obtain ⟨p, hp⟩ := (Set.to_countable (Set.univ : Set (Condition I))).exists_eq_range
    ⟨⟨∅, ∅, Finset.disjoint_empty_left _⟩, Set.mem_univ _⟩
  refine ⟨p, fun q => Set.mem_range.mp ?_⟩
  rw [← hp]
  exact Set.mem_univ q

theorem condition_enumeration_dense (p : ℕ → Condition I) (hp : Function.Surjective p) :
    PositiveDense (Set.range (fun n => (p n).value)) := by
  constructor
  · rintro ⟨_, ⟨n, rfl⟩⟩
    exact (p n).value_pos
  · intro b hb
    obtain ⟨q, hq⟩ := exists_condition_below hb
    obtain ⟨n, rfl⟩ := hp q
    exact ⟨⟨(p n).value, Set.mem_range_self n⟩, hq⟩

/-- Every supported complete subalgebra with infinitely many unused
coordinates admits a dense binary rectangle presentation of the whole
countable-coordinate Cohen algebra. -/
theorem exists_dense_projection_tree {β : Type} [NontrivialCompleteBooleanAlgebra β]
    [Countable I] (j : CompleteLatticeHom β (Algebra I)) (hj : Function.Injective j)
    (s : Set I) (hs : sᶜ.Infinite) (hjs : ∀ b, Supports s (j b).val) :
    ∃ f : List Bool → Algebra I,
      f [] = ⊤ ∧
      (∀ l, f (true :: l) ⊔ f (false :: l) = f l) ∧
      (∀ l, Disjoint (f (true :: l)) (f (false :: l))) ∧
      (∀ l, completeProjection j (f l) = ⊤) ∧
      PositiveDense (treeRectangles j f) := by
  obtain ⟨p, hp⟩ := exists_condition_enumeration (I := I)
  obtain ⟨S, e, hS, he, hnext, hd⟩ := exists_condition_support_schedule s hs p
  let hjs' := fun n b => (hjs b).mono (hS n)
  let d := fun n => (p n).value
  exact ⟨ScheduledTree.value j S hj hjs' e he hnext d hd,
    ScheduledTree.value_nil j S hj hjs' e he hnext d hd,
    ScheduledTree.children_join j S hj hjs' e he hnext d hd,
    ScheduledTree.children_disjoint j S hj hjs' e he hnext d hd,
    ScheduledTree.value_projection j S hj hjs' e he hnext d hd,
    ScheduledTree.rectangles_dense j S hj hjs' e he hnext d hd
      (condition_enumeration_dense p hp)⟩

end Scotts.Cohen
end Mod_Scotts_Cohen_ProjectionSchedule

section Mod_Scotts_Cohen_RelativeGenericFamilies
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! Relative genericity supplies the coefficient-family law needed to build
the joint Boolean presentation of a base and a varying real. The law is
derived from actual dense names in the base Boolean universe; no injectivity
of finite-pattern codes, or informal transfer of density, is assumed. -/

namespace Scotts.Cohen.OpenReading

open Set bSet Lattice Scotts.Forcing
open scoped Flypitch

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

noncomputable def conditionFamilyName (d : Condition ℕ → β) : bSet β :=
  .mk (Condition ℕ) (fun q => check (conditionCode q)) d

theorem coefficient_le_conditionFamilyName (d : Condition ℕ → β) (q : Condition ℕ) :
    d q ≤ check (conditionCode q) ∈ᴮ conditionFamilyName d := by
  rw [mem_unfold]
  change d q ≤ ⨆ p : Condition ℕ, d p ⊓
    ((check (conditionCode q) : bSet β) =ᴮ check (conditionCode p))
  exact le_iSup_of_le q (by simp only [bv_eq_refl, inf_top_eq]; exact le_rfl)

theorem conditionFamilyName_density (d : Condition ℕ → β)
    (hd : ∀ p : Condition ℕ, (⨆ q : {q : Condition ℕ // q.value ≤ p.value}, d q.val) = ⊤) :
    (⊤ : β) ≤ densityValue (check refinementTable) (conditionFamilyName d) := by
  rw [densityValue_check]
  apply le_iInf
  intro p
  rw [← hd p]
  exact iSup_mono fun q => coefficient_le_conditionFamilyName d q.val

theorem openValue_conditionFamilyName (d : Condition ℕ → β) (r : bSet β) :
    openValue (conditionFamilyName d) r = ⨆ q : Condition ℕ,
      d q ⊓ patternValue (check (finiteCode q.positive)) (check (finiteCode q.negative)) r := by
  apply le_antisymm
  · apply iSup_le
    intro A
    apply iSup_le
    intro B
    rw [mem_unfold, iSup_inf_eq]
    apply iSup_le
    intro q
    change (d q ⊓ (pair A B =ᴮ check (conditionCode q))) ⊓ patternValue A B r ≤ _
    apply le_iSup_of_le q
    apply le_inf (inf_le_left.trans inf_le_left)
    have he : (d q ⊓ (pair A B =ᴮ check (conditionCode q))) ⊓ patternValue A B r ≤
        pair A B =ᴮ pair (check (finiteCode q.positive)) (check (finiteCode q.negative)) :=
      bv_trans (inf_le_left.trans inf_le_right) check_pset_pair
    obtain ⟨hA, hB⟩ := pair_eq_pair_iff.mp he
    have hp := (le_inf hA inf_le_right).trans (patternValue_ext_left B r A _)
    exact (le_inf hB hp).trans (patternValue_ext_right _ r B _)
  · apply iSup_le
    intro q
    apply le_iSup_of_le (check (finiteCode q.positive))
    apply le_iSup_of_le (check (finiteCode q.negative))
    apply inf_le_inf_right
    exact mem_congr check_pset_pair bv_refl (coefficient_le_conditionFamilyName d q)

theorem homName_conditionFamilyName {γ : Type} [NontrivialCompleteBooleanAlgebra γ]
    (j : CompleteLatticeHom β γ) (d : Condition ℕ → β) :
    homName j (conditionFamilyName d) = conditionFamilyName (fun q => j (d q)) := by
  simp only [conditionFamilyName, homName_mk, homName_check]

end Scotts.Cohen.OpenReading

namespace Scotts.Cohen

open Set bSet Fol Erdos501.FOL Scotts.Forcing OpenReading
open scoped Flypitch

variable {I : Type}

/-- The dense-family definition over the actual coordinate Boolean universe.
The equivalent formula version follows by unfolding the already verified
density and open-reading formulas. -/
def RelativeGenericOver (s : Set I) (r : bSet (Algebra I)) : Prop :=
  ∀ D : bSet (Algebra s),
    coordinateHom s (densityValue (check refinementTable) D) ≤
      openValue (homName (coordinateHom s) D) r

theorem relativeGenericOver_formula_iff (s : Set I) (r : bSet (Algebra I)) :
    RelativeGenericOver s r ↔ ∀ D : bSet (Algebra s),
      coordinateHom s (boolean_realize_bounded_formula (S := V (Algebra s))
        (.cons D (.cons (check refinementTable) .nil)) (tr densityFormula) .nil) ≤
      boolean_realize_bounded_formula (S := V (Algebra I))
        (.cons r (.cons (homName (coordinateHom s) D) .nil)) (tr openFormula) .nil := by
  simp only [RelativeGenericOver, densityFormula_realize, openFormula_realize]

theorem relativeGenericOver_coordinateReal (s : Set I) (e : ℕ ↪ I)
    (he : ∀ n, e n ∉ s) : RelativeGenericOver s (coordinateReal e) :=
  (relativeGenericOver_formula_iff s _).mpr (coordinateReal_relative_genericity s e he)

/-- Arbitrary Boolean coefficient families, when dense over the base, are
met by the varying real. This is the product-presentation cover law. -/
theorem RelativeGenericOver.meets_coefficients {s : Set I} {r : bSet (Algebra I)}
    (hr : RelativeGenericOver s r) (d : Condition ℕ → Algebra s)
    (hd : ∀ p : Condition ℕ, (⨆ q : {q : Condition ℕ // q.value ≤ p.value}, d q.val) = ⊤) :
    (⨆ q : Condition ℕ, coordinateHom s (d q) ⊓ bitPattern (nameBits r) q) = ⊤ := by
  apply top_unique
  have hden := OrderHomClass.monotone (coordinateHom s) (conditionFamilyName_density d hd)
  rw [map_top] at hden
  have h := hden.trans (hr (conditionFamilyName d))
  simpa only [homName_conditionFamilyName, openValue_conditionFamilyName,
    patternValue_eq_bitPattern] using h

end Scotts.Cohen
end Mod_Scotts_Cohen_RelativeGenericFamilies


