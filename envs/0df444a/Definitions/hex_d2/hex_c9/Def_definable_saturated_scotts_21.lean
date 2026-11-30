-- Prove2me | Definitions.hex_d2.hex_c9.Def_definable_saturated_scotts_21
-- name    : definable_saturated_scotts_21
-- status  : Definition
-- author  : @kmehltretter82
-- created : 2026-11-30T03:34:48.683844+00:00
-- url     : https://prove2.me/theorems/d2c99246-5b55-546d-a266-ee997de9459f
-- title:
--   Definable saturated arithmetic: forcing and category library (part 21)
-- statement:
--   Part 21 of the Collapse-Cohen forcing, internal saturated ultrapower, and hereditary category-obstruction development proving the relative consistency of CH with a definable saturated arithmetic isomorphism type having no ordinal-definable copy.
--
--   Includes topologically ordered modules: Scotts.Forcing.NaturalArithmeticUniqueness, Scotts.Forcing.RelativeDefinitionCodes, Scotts.Cohen.GenericFamilyProperties, Scotts.Cohen.GenericIntertwiners, Scotts.Cohen.RelativeTemplateProperties, Scotts.Cohen.RelativeAbsorption, Scotts.Cohen.ProductCoverSections, Scotts.Forcing.GroundDefinabilityClosure, ... (14 modules).
--
--   **Formalization Note.** Ported under Apache-2.0 from Elliot Glazer's `definable-saturated` (commit `e683bba9e758323b43dd1d6206ed2f6fc9510f06`), reusing `Def_definable_saturated_arithmetic` and `Def_CH_Cohen_Library10`.
-- source:
--   https://github.com/elliotglazer/definable-saturated/tree/e683bba9e758323b43dd1d6206ed2f6fc9510f06/Scotts

import Definitions.hex_5a.hex_8d.Def_definable_saturated_arithmetic
import Definitions.hex_da.hex_77.Def_definable_saturated_erdos501
import Definitions.hex_11.hex_1f.Def_definable_saturated_scotts_20
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Order.Group.End
import Mathlib.Data.Countable.Defs
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Order
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.PFun
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Countable
import Mathlib.Logic.Equiv.Set
import Mathlib.Logic.Small.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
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
import Mathlib.Order.PFilter
import Mathlib.Order.WellFounded
import Mathlib.Order.WithBot
import Mathlib.Order.Zorn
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

section Mod_Scotts_Forcing_NaturalArithmeticUniqueness
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Uniqueness of the natural arithmetic code inside the actual Boolean universe. -/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.NaturalArithmeticUniqueness

open ArithmeticOperations NaturalArithmetic FiniteCheck

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

private theorem bounded_elim {p : bSet β → β} {D x : bSet β} {Γ : β}
    (h : Γ ≤ ⨅ y, imp (y ∈ᴮ D) (p y)) (hx : Γ ≤ x ∈ᴮ D) : Γ ≤ p x :=
  (le_inf (h.trans (iInf_le _ x)) hx).trans bv_imp_elim

private theorem local_iSup {ι : Type*} (f : ι → β) {Γ : β} (hΓ : ⊥ < Γ)
    (h : Γ ≤ ⨆ i, f i) : ∃ i Δ, ⊥ < Δ ∧ Δ ≤ Γ ∧ Δ ≤ f i := by
  obtain ⟨i, hi⟩ := nonzero_inf_of_nonzero_le_supr hΓ h
  exact ⟨i, Γ ⊓ f i, hi, inf_le_left, inf_le_right⟩

theorem addition_values {add mul : bSet β} {Γ : β}
    (h : Γ ≤ recursiveValue add mul) (m n : ℕ) :
    Γ ≤ triple (numeral m) (numeral n) (numeral (m + n)) ∈ᴮ add := by
  induction n with
  | zero =>
    have hz := bounded_elim (h.trans inf_le_left) (le_top.trans (numeral_mem_omega m))
    simpa only [triple, Nat.add_zero] using subst_congr_mem_left'
      (pair_congr (pair_congr bv_refl (le_top.trans (bv_symm numeral_zero))) bv_refl) hz
  | succ n ih =>
    have hs := bounded_elim (h.trans (inf_le_right.trans inf_le_left))
      (le_top.trans (numeral_mem_omega m))
    have hs := bounded_elim hs (le_top.trans (numeral_mem_omega n))
    have hs := bounded_elim hs (le_top.trans (numeral_mem_omega (m + n)))
    have hs := (le_inf hs ih).trans bv_imp_elim
    have he := pair_congr (pair_congr (show Γ ≤ (numeral m : bSet β) =ᴮ numeral m from bv_refl)
      (le_top.trans (numeral_succ n))) (le_top.trans (numeral_succ (m + n)))
    simpa only [triple, Nat.add_succ, Nat.add_zero] using subst_congr_mem_left' he hs

theorem multiplication_values {add mul : bSet β} {Γ : β}
    (h : Γ ≤ recursiveValue add mul) (m n : ℕ) :
    Γ ≤ triple (numeral m) (numeral n) (numeral (m * n)) ∈ᴮ mul := by
  induction n with
  | zero =>
    have hz := bounded_elim (h.trans (inf_le_right.trans (inf_le_right.trans inf_le_left)))
      (le_top.trans (numeral_mem_omega m))
    simpa only [triple, Nat.mul_zero] using subst_congr_mem_left'
      (pair_congr (pair_congr bv_refl (le_top.trans (bv_symm numeral_zero)))
        (le_top.trans (bv_symm numeral_zero))) hz
  | succ n ih =>
    have hs := bounded_elim (h.trans (inf_le_right.trans (inf_le_right.trans inf_le_right)))
      (le_top.trans (numeral_mem_omega m))
    have hs := bounded_elim hs (le_top.trans (numeral_mem_omega n))
    have hs := bounded_elim hs (le_top.trans (numeral_mem_omega (m * n)))
    have hs := bounded_elim hs (le_top.trans (numeral_mem_omega (m * n + m)))
    have hs := (le_inf ((le_inf hs ih).trans bv_imp_elim)
      (addition_values h (m * n) m)).trans bv_imp_elim
    have he := pair_congr (pair_congr (show Γ ≤ (numeral m : bSet β) =ᴮ numeral m from bv_refl)
      (le_top.trans (numeral_succ n))) (show Γ ≤ numeral (m * n + m) =ᴮ numeral (m * n + m) from bv_refl)
    simpa only [triple, Nat.mul_succ] using subst_congr_mem_left' he hs

theorem binary_unique {D f x y z w : bSet β} {Γ : β}
    (hf : Γ ≤ binaryValue D f) (hx : Γ ≤ x ∈ᴮ D) (hy : Γ ≤ y ∈ᴮ D)
    (hz : Γ ≤ triple x y z ∈ᴮ f) (hw : Γ ≤ triple x y w ∈ᴮ f) : Γ ≤ z =ᴮ w := by
  have ht := bounded_elim (bounded_elim (hf.trans inf_le_left) hx) hy
  apply le_of_locally_le
  intro Δ hΔ hΔΓ
  obtain ⟨u, Θ, hΘ, hΘΔ, hu⟩ := local_iSup _ hΔ (hΔΓ.trans ht)
  have huniq := hu.trans (inf_le_right.trans inf_le_right)
  have hzu := (le_inf (huniq.trans (iInf_le _ z)) (hΘΔ.trans (hΔΓ.trans hz))).trans bv_imp_elim
  have hwu := (le_inf (huniq.trans (iInf_le _ w)) (hΘΔ.trans (hΔΓ.trans hw))).trans bv_imp_elim
  exact ⟨Θ, hΘ, hΘΔ, bv_trans hzu (bv_symm hwu)⟩

/-- No-junk and unique operation values identify the entire named graph. -/
theorem operation_eq_of_values {f : bSet β} {Γ : β} (hf : Γ ≤ binaryValue omega f)
    (op : ℕ → ℕ → ℕ)
    (hv : ∀ m n, Γ ≤ triple (numeral m) (numeral n) (numeral (op m n)) ∈ᴮ f) :
    Γ ≤ f =ᴮ operation op := by
  apply mem_ext
  · apply le_iInf; intro t; rw [← deduction]
    apply le_of_locally_le
    intro Δ hΔ hΔle
    have ht := (le_inf ((hΔle.trans (inf_le_left.trans hf)).trans
      (inf_le_right.trans (iInf_le _ t))) (hΔle.trans inf_le_right)).trans bv_imp_elim
    obtain ⟨x, Δ₁, h₁, h₁Δ, hx⟩ := local_iSup _ hΔ ht
    obtain ⟨y, Δ₂, h₂, h₂₁, hy⟩ := local_iSup _ h₁ (hx.trans inf_le_right)
    obtain ⟨z, Δ₃, h₃, h₃₂, hz⟩ := local_iSup _ h₂ (hy.trans inf_le_right)
    obtain ⟨m, Δ₄, h₄, h₄₃, hm⟩ := eq_check_of_mem_check h₃
      (h₃₂.trans (h₂₁.trans (hx.trans inf_le_left)))
    obtain ⟨n, Θ, hΘ, hΘ₄, hn⟩ := eq_check_of_mem_check h₄
      (h₄₃.trans (h₃₂.trans (hy.trans inf_le_left)))
    have hΘΔ := hΘ₄.trans (h₄₃.trans (h₃₂.trans (h₂₁.trans h₁Δ)))
    have hΘΓ := hΘΔ.trans (hΔle.trans inf_le_left)
    have he : Θ ≤ t =ᴮ triple (numeral m.down) (numeral n.down) z :=
      bv_trans (hΘ₄.trans (h₄₃.trans (hz.trans inf_le_right)))
        (pair_congr (pair_congr (hΘ₄.trans hm) hn) bv_refl)
    have hentry := subst_congr_mem_left' he (hΘΔ.trans (hΔle.trans inf_le_right))
    have hzv := binary_unique (hΘΓ.trans hf) (le_top.trans (numeral_mem_omega m.down))
      (le_top.trans (numeral_mem_omega n.down)) hentry (hΘΓ.trans (hv m.down n.down))
    have hfinal := bv_trans he (pair_congr bv_refl hzv)
    exact ⟨Θ, hΘ, hΘΔ, subst_congr_mem_left' (bv_symm hfinal)
      (le_top.trans (operation_entry op m.down n.down))⟩
  · apply le_iInf; intro t; rw [← deduction, mem_operation, inf_iSup_eq]
    apply iSup_le; rintro ⟨m, n⟩
    exact subst_congr_mem_left' (bv_symm inf_le_right) (inf_le_left.trans (hv m n))

theorem recursive_unique {add mul : bSet β} {Γ : β}
    (ha : Γ ≤ binaryValue omega add) (hm : Γ ≤ binaryValue omega mul)
    (h : Γ ≤ recursiveValue add mul) :
    Γ ≤ (add =ᴮ operation (· + ·)) ⊓ (mul =ᴮ operation (· * ·)) :=
  le_inf (operation_eq_of_values ha (· + ·) (addition_values h))
    (operation_eq_of_values hm (· * ·) (multiplication_values h))

noncomputable def canonicalEqualities (D z₀ z₁ add mul : bSet β) : β :=
  (D =ᴮ omega) ⊓ ((z₀ =ᴮ numeral 0) ⊓ ((z₁ =ᴮ numeral 1) ⊓
    ((add =ᴮ operation (· + ·)) ⊓ (mul =ᴮ operation (· * ·)))))

theorem naturalValue_le_equalities (D z₀ z₁ add mul : bSet β) :
    naturalValue D z₀ z₁ add mul ≤ canonicalEqualities D z₀ z₁ add mul := by
  apply le_inf inf_le_left
  apply le_inf
  · exact bv_trans (inf_le_right.trans inf_le_left) (le_top.trans (bv_symm numeral_zero))
  · apply le_inf
    · exact bv_trans (inf_le_right.trans (inf_le_right.trans inf_le_left))
        (bv_trans (B_congr_succ (le_top.trans (bv_symm numeral_zero)))
          (le_top.trans (numeral_succ 0)))
    · have hb : naturalValue D z₀ z₁ add mul ≤
          binaryValue omega add ⊓ (binaryValue omega mul ⊓ recursiveValue add mul) :=
        inf_le_right.trans (inf_le_right.trans inf_le_right)
      exact recursive_unique (hb.trans inf_le_left) (hb.trans (inf_le_right.trans inf_le_left))
        (hb.trans (inf_le_right.trans inf_le_right))

open Fol Erdos501.FOL Scotts.Arithmetic.NaturalCode

set_option backward.isDefEq.respectTransparency false in
/-- Exact internal recognition: the literal formula identifies precisely the five canonical names. -/
theorem naturalCodeFormula_eq_canonical (D z₀ z₁ add mul : bSet β) :
    boolean_realize_bounded_formula (S := V β)
      (.cons mul (.cons add (.cons z₁ (.cons z₀ (.cons D .nil)))))
      (tr naturalCodeFormula) .nil = canonicalEqualities D z₀ z₁ add mul := by
  apply le_antisymm
  · rw [naturalCodeFormula_realize]
    exact naturalValue_le_equalities D z₀ z₁ add mul
  · let Γ := canonicalEqualities D z₀ z₁ add mul
    have hD : Γ ≤ D =ᴮ omega := inf_le_left
    have hzero : Γ ≤ z₀ =ᴮ numeral 0 := inf_le_right.trans inf_le_left
    have hone : Γ ≤ z₁ =ᴮ numeral 1 := inf_le_right.trans (inf_le_right.trans inf_le_left)
    have hadd : Γ ≤ add =ᴮ operation (· + ·) :=
      inf_le_right.trans (inf_le_right.trans (inf_le_right.trans inf_le_left))
    have hmul : Γ ≤ mul =ᴮ operation (· * ·) :=
      inf_le_right.trans (inf_le_right.trans (inf_le_right.trans inf_le_right))
    have henv : Γ ≤ ⨅ i : Fin 5, (V β).eq
        ((DVec.cons (operation (· * ·)) (.cons (operation (· + ·))
          (.cons (numeral 1) (.cons (numeral 0) (.cons omega .nil))))).nth i.val i.isLt)
        ((DVec.cons mul (.cons add (.cons z₁ (.cons z₀ (.cons D .nil))))).nth i.val i.isLt) := by
      apply le_iInf; intro i
      fin_cases i
      · exact bv_symm hmul
      · exact bv_symm hadd
      · exact bv_symm hone
      · exact bv_symm hzero
      · exact bv_symm hD
    exact (le_inf henv (le_top.trans (canonical_naturalCodeFormula (β := β)))).trans
      (boolean_realize_bounded_formula_congr (S := V β) inferInstance _ _
        (tr naturalCodeFormula) .nil)

end Scotts.Forcing.NaturalArithmeticUniqueness
end Mod_Scotts_Forcing_NaturalArithmeticUniqueness

section Mod_Scotts_Forcing_RelativeDefinitionCodes
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Actual coded satisfaction with a distinguished parameter

A finite assignment of ground parameters is extended first by the distinguished
name and then by the candidate. The displayed first-order formula uses the
already constructed, uniformly quantified satisfaction certificates.
-/

open Fol bSet Lattice Erdos501.FOL
open scoped Flypitch

namespace Scotts.Forcing.RelativeDefinitionCodes

open SyntaxGrounding AssignmentLocalization TupleAssignments SatisfactionClauses
open TreeCertificateTruth CertificateRecursion UniformOrdinalDefinitions
open Scotts.SetTheory.FormulaTrees

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

private def successorFormula : bounded_formula L_ZFC 2 :=
  tr (succF (varT 0) (varT 1) 2)

private def appendFormula : bounded_formula L_ZFC 4 :=
  tr (Scotts.FOL.Satisfaction.appendF (varT 0) (varT 1) (varT 2) (varT 3) 4)

private theorem material_biimp (a b : β) : _root_.biimp a b = bihimp a b := by
  simp only [_root_.biimp, bihimp, himp_eq, imp, sup_comm, inf_comm]

private theorem successorFormula_realize (N M : bSet β) :
    boolean_realize_bounded_formula (S := V β) (.cons M (.cons N .nil))
      successorFormula .nil = successorValue N M := by
  simp only [successorFormula, succF, allF, iffF, orF, memF, eqF, varT,
    tr_all, tr_iff, tr_sup, tr_mem, tr_equal, trT,
    Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, dif_pos,
    boolean_realize_bounded_formula_biimp, boolean_realize_bounded_formula_or,
    boolean_realize_bounded_formula_mem', boolean_realize_bounded_formula,
    boolean_realize_bounded_term, DVec.nth, V_forall]
  simp only [← material_biimp]
  rfl

private theorem appendFormula_realize (N g x w : bSet β) :
    boolean_realize_bounded_formula (S := V β) (.cons w (.cons x (.cons g (.cons N .nil))))
      appendFormula .nil = appendValue N g x w := by
  simp only [appendFormula, Scotts.FOL.Satisfaction.appendF, allF, iffF, orF, memF, eqF,
    pairT, varT, tr_all, tr_iff, tr_sup, tr_mem, tr_equal, trT,
    Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, dif_pos,
    boolean_realize_bounded_formula_biimp, boolean_realize_bounded_formula_or,
    boolean_realize_bounded_formula_mem', boolean_realize_bounded_formula,
    boolean_realize_bounded_term_pair', boolean_realize_bounded_term, DVec.nth, V_forall]
  simp only [← material_biimp]
  rfl

/-- Free context, in de Bruijn order: candidate, distinguished name, graph, length, code, domain. -/
def relativeBodyFormula : bounded_formula L_ZFC 6 :=
  bd_ex (bd_ex (bd_and (NativeRenaming.formula successorFormula ![1, 5])
    (bd_and (NativeRenaming.formula appendFormula ![0, 3, 4, 5])
      (NativeRenaming.formula (tr lastRealizationFormula) ![2, 0, 1, 6, 7]))))

noncomputable def relativeBodyValue (A c N g r x : bSet β) : β :=
  ⨆ M : bSet β, ⨆ h : bSet β, successorValue N M ⊓
    (appendValue N g r h ⊓ lastValue A c M h x)

def parameters (A c N g r x : bSet β) : DVec (bSet β) 6 :=
  .cons x (.cons r (.cons g (.cons N (.cons c (.cons A .nil)))))

theorem relativeBodyFormula_realize (A c N g r x : bSet β) :
    boolean_realize_bounded_formula (S := V β) (parameters A c N g r x)
      relativeBodyFormula .nil = relativeBodyValue A c N g r x := by
  unfold relativeBodyFormula
  erw [boolean_realize_bounded_formula_ex]
  unfold relativeBodyValue
  apply iSup_congr
  intro M
  erw [boolean_realize_bounded_formula_ex]
  apply iSup_congr
  intro h
  erw [boolean_realize_bounded_formula_and, boolean_realize_bounded_formula_and]
  have h₁ := NativeRenaming.formula_realize (S := V β) successorFormula ![1, 5]
    (.cons h (.cons M (parameters A c N g r x))) (.cons M (.cons N .nil)) .nil
    (fun i => by fin_cases i <;> rfl)
  have h₂ := NativeRenaming.formula_realize (S := V β) appendFormula ![0, 3, 4, 5]
    (.cons h (.cons M (parameters A c N g r x))) (.cons h (.cons r (.cons g (.cons N .nil)))) .nil
    (fun i => by fin_cases i <;> rfl)
  have h₃ := NativeRenaming.formula_realize (S := V β) (tr lastRealizationFormula) ![2, 0, 1, 6, 7]
    (.cons h (.cons M (parameters A c N g r x))) (.cons x (OrdinalDefinitionInvariance.definitionParameters A c M h)) .nil
    (fun i => by fin_cases i <;> rfl)
  erw [h₁, h₂, h₃, successorFormula_realize, appendFormula_realize]
  exact congrArg (fun b => successorValue N M ⊓ (appendValue N g r h ⊓ b))
    (lastRealizationFormula_realize A c M h x)

theorem satisfaction_congr (A c c' N N' g g' : bSet β) {Γ : β}
    (hc : Γ ≤ c =ᴮ c') (hN : Γ ≤ N =ᴮ N') (hg : Γ ≤ g =ᴮ g') :
    Γ ⊓ satisfactionValue A c N g ≤ satisfactionValue A c' N' g' := by
  rw [← satisfactionFormula_realize, ← satisfactionFormula_realize]
  apply le_trans (b := (⨅ i : Fin 4, (V β).eq
    ((DVec.cons g (.cons N (.cons c (.cons A .nil)))).nth i.val i.isLt)
    ((DVec.cons g' (.cons N' (.cons c' (.cons A .nil)))).nth i.val i.isLt)) ⊓
    boolean_realize_bounded_formula (S := V β) (.cons g (.cons N (.cons c (.cons A .nil))))
      (tr Scotts.FOL.Satisfaction.satisfactionFormula) .nil)
  · apply inf_le_inf_right
    apply le_iInf
    intro i
    fin_cases i
    · exact hg
    · exact hN
    · exact hc
    · exact bv_refl
  · exact boolean_realize_bounded_formula_congr (inferInstance : Nonempty (V β)) _ _ _ .nil

theorem lastValue_normalized (A c N g x : bSet β) :
    lastValue A c N g x = satisfactionValue A c (bSet.insert1 N N)
      (bSet.insert1 (pair N x) g) := by
  unfold lastValue
  simp_rw [successorValue_eq, appendValue_eq]
  apply le_antisymm
  · apply iSup_le
    intro M
    apply iSup_le
    intro h
    exact (le_inf le_rfl (inf_le_right.trans inf_le_right)).trans
      (satisfaction_congr A c c M _ h _ bv_refl inf_le_left (inf_le_right.trans inf_le_left))
  · exact le_iSup_of_le _ (le_iSup_of_le _ (le_inf bv_refl (le_inf bv_refl le_rfl)))

theorem lastValue_congr (A c N N' g g' x : bSet β) {Γ : β}
    (hN : Γ ≤ N =ᴮ N') (hg : Γ ≤ g =ᴮ g') :
    Γ ⊓ lastValue A c N g x ≤ lastValue A c N' g' x := by
  rw [lastValue_normalized, lastValue_normalized]
  apply satisfaction_congr A c c _ _ _ _ bv_refl
  · exact B_congr_succ hN
  · exact bv_trans (subst_congr_insert1_left' (pair_congr hN bv_refl))
      (subst_congr_insert1_right' hg)

theorem relativeBodyValue_normalized (A c N g r x : bSet β) :
    relativeBodyValue A c N g r x = lastValue A c (bSet.insert1 N N)
      (bSet.insert1 (pair N r) g) x := by
  unfold relativeBodyValue
  simp_rw [successorValue_eq, appendValue_eq]
  apply le_antisymm
  · apply iSup_le
    intro M
    apply iSup_le
    intro h
    exact (le_inf le_rfl (inf_le_right.trans inf_le_right)).trans
      (lastValue_congr A c M _ h _ x inf_le_left (inf_le_right.trans inf_le_left))
  · exact le_iSup_of_le _ (le_iSup_of_le _ (le_inf bv_refl (le_inf bv_refl le_rfl)))

theorem satisfaction_eq_of_eq (A c N N' g g' : bSet β)
    (hN : (⊤ : β) ≤ N =ᴮ N') (hg : (⊤ : β) ≤ g =ᴮ g') :
    satisfactionValue A c N g = satisfactionValue A c N' g' := by
  apply le_antisymm
  · exact (le_inf le_top le_rfl).trans (satisfaction_congr A c c N N' g g' bv_refl hN hg)
  · exact (le_inf le_top le_rfl).trans
      (satisfaction_congr A c c N' N g' g bv_refl (bv_symm hN) (bv_symm hg))

theorem lastValue_eq_of_eq (A c N N' g g' x : bSet β)
    (hN : (⊤ : β) ≤ N =ᴮ N') (hg : (⊤ : β) ≤ g =ᴮ g') :
    lastValue A c N g x = lastValue A c N' g' x := by
  apply le_antisymm
  · exact (le_inf le_top le_rfl).trans (lastValue_congr A c N N' g g' x hN hg)
  · exact (le_inf le_top le_rfl).trans
      (lastValue_congr A c N' N g' g x (bv_symm hN) (bv_symm hg))

theorem lastValue_tuple (A c : bSet β) {n} (v : Fin n → bSet β) (x : bSet β) :
    lastValue A c (check (domainP n)) (tupleGraph v) x =
      satisfactionValue A c (check (domainP (n + 1))) (tupleGraph (Fin.snoc v x)) := by
  rw [lastValue_normalized]
  exact satisfaction_eq_of_eq A c _ _ _ _ (successor_domainP n) (append_tupleGraph v x)

theorem relativeBodyValue_tuple (A c : bSet β) {n} (v : Fin n → bSet β) (r x : bSet β) :
    relativeBodyValue A c (check (domainP n)) (tupleGraph v) r x =
      satisfactionValue A c (check (domainP (n + 2)))
        (tupleGraph (Fin.snoc (Fin.snoc v r) x)) := by
  rw [relativeBodyValue_normalized]
  rw [lastValue_eq_of_eq A c _ _ _ _ x (successor_domainP n) (append_tupleGraph v r)]
  exact lastValue_tuple A c (Fin.snoc v r) x

/-- The complete certificate theorem applies to both newly appended parameters. -/
theorem relativeBodyValue_treeTruth (A : bSet β) (p : Tree) {n}
    (v : Fin n → bSet β) (r x : bSet β) {Γ : β}
    (hv : ∀ i, Γ ≤ v i ∈ᴮ A) (hr : Γ ≤ r ∈ᴮ A) (hx : Γ ≤ x ∈ᴮ A) :
    Γ ⊓ relativeBodyValue A (check p.code.out) (check (domainP n)) (tupleGraph v) r x =
      Γ ⊓ treeTruth A p (Fin.snoc (Fin.snoc v r) x) := by
  rw [relativeBodyValue_tuple]
  apply satisfactionValue_eq_treeTruth
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa only [Fin.snoc_last] using hx
  · simp only [Fin.snoc_castSucc]
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simpa only [Fin.snoc_last] using hr
    · simpa only [Fin.snoc_castSucc] using hv k

end Scotts.Forcing.RelativeDefinitionCodes
end Mod_Scotts_Forcing_RelativeDefinitionCodes

section Mod_Scotts_Cohen_GenericFamilyProperties
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! Restriction and distinctness of actual generic Cohen families. -/

namespace Scotts.Cohen

universe u v w
variable {I : Type u} {R : Type v} {K : Type w}

/-- Genericity passes to any injectively reindexed subfamily. -/
theorem IsGenericFamily.restrict {g : R → Algebra I ≃o Algebra I}
    (hg : IsGenericFamily g) (f : K → R) (hf : Function.Injective f) :
    IsGenericFamily (fun k => g (f k)) := by
  intro d
  let e := Equiv.Set.image f d.rows hf
  let d' : GenericRequirement I R Unit := {
    rows := f '' d.rows
    countable_rows := d.countable_rows.image f
    selection := fun _ => ()
    base := d.base
    target := d.target
    strong := d.strong
    baseAction := fun k => d.baseAction (e.symm k)
    targetAction := fun k => d.targetAction (e.symm k)
    agrees := fun k b hb => d.agrees (e.symm k) b hb }
  intro hbase
  have hbase' : d'.BaseCompatible (fun _ _ => OrderIso.refl _) g := by
    intro k b
    have hindex : f (e.symm k).val = k.val := congrArg Subtype.val (e.apply_symm_apply k)
    change g k.val b.val = (d.baseAction (e.symm k) b).val
    rw [← hindex]
    exact hbase (e.symm k) b
  obtain ⟨a, hafix, ha⟩ := hg d' hbase'
  refine ⟨a, hafix, ?_⟩
  intro k b
  have heq := ha (e k) b
  change g (f k.val) (a b.val) = a (d.targetAction (e.symm (e k)) b).val at heq
  rwa [Equiv.symm_apply_apply] at heq

/-- The empty-coordinate factor consists of zero and one. -/
theorem eq_bot_or_top_of_empty_support (b : coordinateFactor (∅ : Set I)) :
    b.val = ⊥ ∨ b.val = ⊤ := by
  classical
  by_cases he : (∅ : Set I) ∈ b.val.val
  · right
    apply Subtype.ext
    apply Set.eq_univ_iff_forall.mpr
    intro x
    exact (b.property ∅ x (by intro i hi; exact False.elim hi)).mp he
  · left
    apply Subtype.ext
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact he ((b.property x ∅ (by intro i hi; exact False.elim hi)).mp hx)

theorem fixes_empty_coordinateFactor (g : Algebra I ≃o Algebra I)
    (b : coordinateFactor (∅ : Set I)) : g b.val = b.val := by
  rcases eq_bot_or_top_of_empty_support b with hb | hb
  · rw [hb, g.map_bot]
  · rw [hb, g.map_top]

theorem preserves_empty_coordinateFactor (g : Algebra I ≃o Algebra I) :
    g '' coordinateFactor (∅ : Set I) = coordinateFactor ∅ := by
  ext b
  constructor
  · rintro ⟨c, hc, rfl⟩
    rw [fixes_empty_coordinateFactor g ⟨c, hc⟩]
    exact hc
  · intro hb
    exact ⟨b, hb, fixes_empty_coordinateFactor g ⟨b, hb⟩⟩

theorem singleton_toggle_moves_bit (i : I) :
    toggleAuto {i} (coordinateBit i) ≠ coordinateBit i := by
  have hmem : (∅ : Set I) ∈ (toggleAuto {i} (coordinateBit i)).val := by
    change i ∈ toggle {i} (∅ : Set I)
    simp [toggle]
  have hnot : (∅ : Set I) ∉ (coordinateBit i).val := by
    change i ∉ (∅ : Set I)
    simp
  intro heq
  exact hnot (heq ▸ hmem)

/-- Distinct indices of a generic family name distinct automorphisms. -/
theorem IsGenericFamily.injective [Nonempty I] {g : R → Algebra I ≃o Algebra I}
    (hg : IsGenericFamily g) : Function.Injective g := by
  classical
  intro i j hij
  by_contra hne
  let x := Classical.arbitrary I
  let v := toggleAuto ({x} : Set I)
  obtain ⟨T, hT, hxT, hinv⟩ := exists_countable_invariant_coordinateFactor
    {v} (Set.countable_singleton _) {x} (Set.countable_singleton _)
  let σ := imageOntoOrderIso v (coordinateFactor T) (coordinateFactor T) (hinv v rfl)
  let τ : ({i, j} : Set R) → coordinateFactor T ≃o coordinateFactor T :=
    fun k => if k.val = i then OrderIso.refl _ else σ
  let d : GenericRequirement I R Unit := {
    rows := {i, j}
    countable_rows := (Set.countable_singleton j).insert i
    selection := fun _ => ()
    base := coordinateFactor ∅
    target := coordinateFactor T
    strong := ⟨∅, T, hT, Set.empty_subset _, OrderIso.refl _, by simp, by simp⟩
    baseAction := fun _ => OrderIso.refl _
    targetAction := τ
    agrees := by
      intro k b hb
      change (τ k ⟨b.val, hb⟩).val = b.val
      by_cases hk : k.val = i
      · simp only [τ, if_pos hk, OrderIso.refl_apply]
      · change ((if k.val = i then OrderIso.refl _ else σ) ⟨b.val, hb⟩).val = b.val
        rw [if_neg hk]
        exact fixes_empty_coordinateFactor v b }
  have hbase : d.BaseCompatible (fun _ _ => OrderIso.refl _) g := by
    intro k b
    exact fixes_empty_coordinateFactor (g k.val) b
  obtain ⟨a, _hafix, ha⟩ := hg d hbase
  let b : coordinateFactor T := ⟨coordinateBit x, coordinateBit_supported (hxT (Set.mem_singleton x))⟩
  have hi := ha ⟨i, by change i ∈ ({i, j} : Set R); simp⟩ b
  have hj := ha ⟨j, by change j ∈ ({i, j} : Set R); simp⟩ b
  change g i (a b.val) = a (τ ⟨i, by simp⟩ b).val at hi
  change g j (a b.val) = a (τ ⟨j, by simp⟩ b).val at hj
  have hji : j ≠ i := Ne.symm hne
  simp only [τ, if_pos rfl, OrderIso.refl_apply] at hi
  simp only [τ, if_neg hji] at hj
  have heq : b.val = v b.val := a.injective
    ((hi.symm.trans (congrArg (fun z : Algebra I ≃o Algebra I => z (a b.val)) hij)).trans hj)
  exact singleton_toggle_moves_bit x heq.symm

end Scotts.Cohen
end Mod_Scotts_Cohen_GenericFamilyProperties

section Mod_Scotts_Cohen_GenericIntertwiners
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Partial intertwiners of generic Cohen tuples

The data are actual complete isomorphisms of presented invariant factors. Generic placement
extends an intertwiner in the forth direction; inversion supplies the back direction.
-/

namespace Scotts.Cohen

universe u v
variable {I : Type u} {J : Type v}

structure FactorIntertwiner (g h : J → Algebra I ≃o Algebra I) where
  source : PresentedFactor I
  target : PresentedFactor I
  iso : source.carrier ≃o target.carrier
  source_invariant : ∀ j, g j '' source.carrier = source.carrier
  target_invariant : ∀ j, h j '' target.carrier = target.carrier
  intertwines : ∀ j (b : source.carrier)
    (hb : g j b.val ∈ source.carrier),
    (iso ⟨g j b.val, hb⟩).val = h j (iso b).val

namespace FactorIntertwiner

variable {g h : J → Algebra I ≃o Algebra I}

def Extends (q p : FactorIntertwiner g h) : Prop :=
  p.source.carrier ⊆ q.source.carrier ∧ p.target.carrier ⊆ q.target.carrier ∧
    ∀ (b : p.source.carrier) (hb : b.val ∈ q.source.carrier),
      (q.iso ⟨b.val, hb⟩).val = (p.iso b).val

theorem extends_refl (p : FactorIntertwiner g h) : p.Extends p :=
  ⟨Set.Subset.rfl, Set.Subset.rfl, fun _ _ => rfl⟩

theorem Extends.trans {p q r : FactorIntertwiner g h}
    (hrq : r.Extends q) (hqp : q.Extends p) : r.Extends p :=
  ⟨hqp.1.trans hrq.1, hqp.2.1.trans hrq.2.1,
    fun b hb => (hrq.2.2 ⟨b.val, hqp.1 b.property⟩ hb).trans (hqp.2.2 b _)⟩

/-- Invert an actual intertwiner, swapping the two tuples. -/
noncomputable def symm (p : FactorIntertwiner g h) : FactorIntertwiner h g where
  source := p.target
  target := p.source
  iso := p.iso.symm
  source_invariant := p.target_invariant
  target_invariant := p.source_invariant
  intertwines := by
    intro j b hb
    let c := p.iso.symm b
    have hc : g j c.val ∈ p.source.carrier :=
      ((image_eq_self_iff_mem _ _).mp (p.source_invariant j) c.val).mpr c.property
    have heq := p.intertwines j c hc
    have hpc : (p.iso c).val = b.val := congrArg Subtype.val (p.iso.apply_symm_apply b)
    rw [hpc] at heq
    have heq' : p.iso ⟨g j c.val, hc⟩ = ⟨h j b.val, hb⟩ := Subtype.ext heq
    have hinv := congrArg p.iso.symm heq'
    rw [OrderIso.symm_apply_apply] at hinv
    exact (congrArg Subtype.val hinv).symm

theorem Extends.symm {p q : FactorIntertwiner g h} (hqp : q.Extends p) :
    q.symm.Extends p.symm := by
  refine ⟨hqp.2.1, hqp.1, ?_⟩
  intro b hb
  let c := p.iso.symm b
  have hcq := hqp.1 c.property
  have hc := hqp.2.2 c hcq
  have heq : q.iso ⟨c.val, hcq⟩ = ⟨b.val, hb⟩ := by
    apply Subtype.ext
    exact hc.trans (congrArg Subtype.val (p.iso.apply_symm_apply b))
  have hinv := congrArg q.iso.symm heq
  rw [OrderIso.symm_apply_apply] at hinv
  exact (congrArg Subtype.val hinv).symm

theorem symm_symm_extends (p : FactorIntertwiner g h) : p.symm.symm.Extends p :=
  ⟨Set.Subset.rfl, Set.Subset.rfl, fun _ _ => rfl⟩

theorem image_intertwined_factor (w g h : Algebra I ≃o Algebra I)
    (C : Set (Algebra I)) (hg : g '' C = C)
    (hinter : ∀ b ∈ C, w (g b) = h (w b)) :
    h '' (w '' C) = w '' C := by
  ext x
  constructor
  · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
    refine ⟨g b, ((image_eq_self_iff_mem _ _).mp hg b).mpr hb, hinter b hb⟩
  · rintro ⟨b, hb, rfl⟩
    have hbinv : g.symm b ∈ C :=
      ((image_eq_self_iff_mem _ _).mp hg (g.symm b)).mp (by rwa [OrderIso.apply_symm_apply])
    refine ⟨w (g.symm b), Set.mem_image_of_mem w hbinv, ?_⟩
    rw [← hinter (g.symm b) hbinv, OrderIso.apply_symm_apply]

/-- Enlarge the source to a literal coordinate factor, while preserving all old values. -/
theorem exists_forth [Uncountable I] [Countable J] (p : FactorIntertwiner g h)
    (hh : IsGenericFamily h) (s : Set I) (hs : s.Countable) :
    ∃ q : FactorIntertwiner g h, ∃ A : Set I,
      A.Countable ∧ s ⊆ A ∧ q.source.carrier = coordinateFactor A ∧ q.Extends p := by
  obtain ⟨A, w, hA, hsA, hCA, huA, hgA, hwp, hwinter⟩ :=
    exists_generic_forth g h hh p.source p.target p.iso p.source_invariant p.target_invariant
      (fun j b => p.intertwines j b _) s hs
  let C : PresentedFactor I := ⟨A, hA, OrderIso.refl _⟩
  let D : PresentedFactor I := ⟨A, hA, w⟩
  have hC : C.carrier = coordinateFactor A := by
    ext b
    simp [PresentedFactor.carrier, C]
  let f := C.coordinatePresentation.symm.trans D.coordinatePresentation
  have hf : ∀ b : C.carrier, (f b).val = w b.val := fun _ => rfl
  have hsource : ∀ j, g j '' C.carrier = C.carrier := by
    intro j
    rw [hC, hgA j]
  have htarget : ∀ j, h j '' D.carrier = D.carrier := by
    intro j
    exact image_intertwined_factor w (g j) (h j) _ (hgA j)
      (fun b hb => hwinter j ⟨b, hb⟩)
  let q : FactorIntertwiner g h := {
    source := C
    target := D
    iso := f
    source_invariant := hsource
    target_invariant := htarget
    intertwines := by
      intro j b hb
      rw [hf, hf]
      apply hwinter j ⟨b.val, ?_⟩
      exact hC ▸ b.property }
  have hpsource : p.source.carrier ⊆ C.carrier := by
    rw [hC]
    change p.source.presentation '' coordinateFactor p.source.coordinates ⊆ _
    calc
      p.source.presentation '' coordinateFactor p.source.coordinates ⊆
          p.source.presentation '' coordinateFactor A :=
        Set.image_mono (fun _ hb => hb.mono hCA)
      _ = coordinateFactor A := huA
  refine ⟨q, A, hA, hsA, hC, hpsource, ?_, ?_⟩
  · intro b hb
    let c := p.iso.symm ⟨b, hb⟩
    refine ⟨c.val, hC ▸ hpsource c.property, ?_⟩
    exact (hwp c).trans (congrArg Subtype.val (p.iso.apply_symm_apply ⟨b, hb⟩))
  · intro b hb
    exact (hf ⟨b.val, hb⟩).trans (hwp b)

/-- A forth-and-back step makes both new factors contain a prescribed coordinate factor.
The factors themselves may still be presented images; the coherent limit completes them. -/
theorem exists_forth_back [Uncountable I] [Countable J] (p : FactorIntertwiner g h)
    (hg : IsGenericFamily g) (hh : IsGenericFamily h) (s : Set I) (hs : s.Countable) :
    ∃ q : FactorIntertwiner g h,
      q.Extends p ∧ coordinateFactor s ⊆ q.source.carrier ∧
      coordinateFactor s ⊆ q.target.carrier := by
  obtain ⟨q, A, _hA, hsA, hqA, hqp⟩ := p.exists_forth hh s hs
  obtain ⟨r, B, _hB, hsB, hrB, hrq⟩ := q.symm.exists_forth hg s hs
  refine ⟨r.symm, hrq.symm.trans (q.symm_symm_extends.trans hqp), ?_, ?_⟩
  · have hsAsource : coordinateFactor s ⊆ q.source.carrier := by
      rw [hqA]
      exact fun _ hb => hb.mono hsA
    exact hsAsource.trans hrq.2.1
  · change coordinateFactor s ⊆ r.source.carrier
    rw [hrB]
    exact fun _ hb => hb.mono hsB

end FactorIntertwiner
end Scotts.Cohen
end Mod_Scotts_Cohen_GenericIntertwiners

section Mod_Scotts_Cohen_RelativeTemplateProperties
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Restricting and locally selecting relative generic families

Row restriction is injective. Column selection may vary with the left
condition, provided that each countable set of participating rows admits
simultaneous native column readings there. All comparisons retain their
positive left conditions and concern actual relative automorphisms.
-/

open Flypitch Flypitch.RegularOpens
open Scotts.Forcing.ProductAlgebra (leftHom rightHom)
open Scotts.Forcing.ProductRelativeAutomorphisms (leftFixer)

namespace Scotts.Cohen

universe v w z
variable {I X : Type} {R : Type v} {L : Type w} {K : Type z}
  [TopologicalSpace X] [Nonempty X]

/-- Local genericity passes to every injectively reindexed native subfamily. -/
theorem IsLocallyGenericFamily.restrict {g : R → leftFixer X (Set I)}
    (hg : IsLocallyGenericFamily g) (f : K → R) (hf : Function.Injective f) :
    IsLocallyGenericFamily (fun k => g (f k)) := by
  intro d a ha hbase
  let e := Equiv.Set.image f d.rows hf
  let d' : GenericRequirement I R Unit := {
    rows := f '' d.rows
    countable_rows := d.countable_rows.image f
    selection := fun _ => ()
    base := d.base
    target := d.target
    strong := d.strong
    baseAction := fun k => d.baseAction (e.symm k)
    targetAction := fun k => d.targetAction (e.symm k)
    agrees := fun k b hb => d.agrees (e.symm k) b hb }
  have hbase' : d'.RelativeBaseCompatible (fun _ _ => 1) a g := by
    intro k b
    have hindex : f (e.symm k).val = k.val :=
      congrArg Subtype.val (e.apply_symm_apply k)
    change leftHom a ⊓ (g k.val).val (rightHom b.val) =
      leftHom a ⊓ rightHom (d.baseAction (e.symm k) b).val
    rw [← hindex]
    exact hbase (e.symm k) b
  obtain ⟨δ, hδ, hδa, z, hzfix, hz⟩ := hg d' a ha hbase'
  refine ⟨δ, hδ, hδa, z, hzfix, ?_⟩
  intro k b
  have heq := hz (e k) b
  change leftHom δ ⊓ (g (f k.val)).val (rightHom (z b.val)) =
    leftHom δ ⊓ rightHom (z (d.targetAction (e.symm (e k)) b).val) at heq
  rwa [Equiv.symm_apply_apply] at heq

/-- A locally selected matrix remains generic if each countable row set has
simultaneous native column readings on a positive refinement. The selector is
needed only on participating rows, so no default column or nonemptiness
assumption is imposed. -/
theorem LocallySatisfiesMatrix.generic_local_selection
    {Q : R → L → leftFixer X (Set I)} {g F : R → leftFixer X (Set I)}
    (h : LocallySatisfiesMatrix Q g)
    (hread : ∀ (s : Set R), s.Countable → ∀ a : RegularOpens X, ⊥ < a →
      ∃ δ : RegularOpens X, ⊥ < δ ∧ δ ≤ a ∧ ∃ f : s → L,
        ∀ (k : s) (b : Algebra I),
          leftHom δ ⊓ (F k.val).val (rightHom b) =
            leftHom δ ⊓ (g k.val * Q k.val (f k)).val (rightHom b)) :
    IsLocallyGenericFamily F := by
  intro d a ha hbase
  obtain ⟨δ, hδ, hδa, f, hf⟩ := hread d.rows d.countable_rows a ha
  let d' : GenericRequirement I R L := {
    rows := d.rows
    countable_rows := d.countable_rows
    selection := f
    base := d.base
    target := d.target
    strong := d.strong
    baseAction := d.baseAction
    targetAction := d.targetAction
    agrees := d.agrees }
  have hbaseδ := hbase.restrict d (fun _ _ => 1) hδa
  have hbase' : d'.RelativeBaseCompatible Q δ g := by
    intro k b
    exact (hf k b.val).symm.trans (hbaseδ k b)
  obtain ⟨ε, hε, hεδ, hsat⟩ := h d' δ hδ
  obtain ⟨z, hzfix, hz⟩ := hsat (hbase'.restrict d' Q hεδ)
  refine ⟨ε, hε, hεδ.trans hδa, z, hzfix, ?_⟩
  intro k b
  exact (GenericRequirement.restrict_relative_cut hεδ (hf k (z b.val))).trans (hz k b)

end Scotts.Cohen
end Mod_Scotts_Cohen_RelativeTemplateProperties

section Mod_Scotts_Cohen_RelativeAbsorption
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! Relative Cohen absorption as an actual isomorphism of ground complete
Boolean algebras. Two embeddings of a common complete algebra into countable
Cohen algebras become isomorphic over that common algebra when each image
leaves infinitely many coordinates unused. No classification theorem is
silently transferred to a Boolean-valued universe. -/

namespace Scotts.Cohen

open Set Scotts.Forcing

variable {I J β : Type} [NontrivialCompleteBooleanAlgebra β]
  [Countable I] [Countable J]

noncomputable def supportedDenseProjectionTree
    (j : CompleteLatticeHom β (Algebra I)) (hj : Function.Injective j)
    (s : Set I) (hs : sᶜ.Infinite) (hjs : ∀ b, Supports s (j b).val) :
    DenseProjectionTree j :=
  Classical.choice (by
    obtain ⟨f, hr, hjn, hd, hp, hden⟩ := exists_dense_projection_tree j hj s hs hjs
    exact ⟨⟨f, hr, hjn, hd, hp, hden⟩⟩)

/-- An isomorphism of the whole Cohen completions agreeing on the specified
common complete subalgebra, not just an abstract isomorphism of quotients. -/
noncomputable def relativeCohenIso
    (j : CompleteLatticeHom β (Algebra I)) (k : CompleteLatticeHom β (Algebra J))
    (hj : Function.Injective j) (hk : Function.Injective k)
    (s : Set I) (t : Set J) (hs : sᶜ.Infinite) (ht : tᶜ.Infinite)
    (hjs : ∀ b, Supports s (j b).val) (hkt : ∀ b, Supports t (k b).val) :
    Algebra I ≃o Algebra J :=
  (supportedDenseProjectionTree j hj s hs hjs).orderIso
    (supportedDenseProjectionTree k hk t ht hkt)

theorem relativeCohenIso_base
    (j : CompleteLatticeHom β (Algebra I)) (k : CompleteLatticeHom β (Algebra J))
    (hj : Function.Injective j) (hk : Function.Injective k)
    (s : Set I) (t : Set J) (hs : sᶜ.Infinite) (ht : tᶜ.Infinite)
    (hjs : ∀ b, Supports s (j b).val) (hkt : ∀ b, Supports t (k b).val) (b : β) :
    relativeCohenIso j k hj hk s t hs ht hjs hkt (j b) = k b :=
  DenseProjectionTree.orderIso_base _ _ b

theorem exists_relative_cohen_iso
    (j : CompleteLatticeHom β (Algebra I)) (k : CompleteLatticeHom β (Algebra J))
    (hj : Function.Injective j) (hk : Function.Injective k)
    (s : Set I) (t : Set J) (hs : sᶜ.Infinite) (ht : tᶜ.Infinite)
    (hjs : ∀ b, Supports s (j b).val) (hkt : ∀ b, Supports t (k b).val) :
    ∃ σ : Algebra I ≃o Algebra J, ∀ b, σ (j b) = k b :=
  ⟨relativeCohenIso j k hj hk s t hs ht hjs hkt,
    relativeCohenIso_base j k hj hk s t hs ht hjs hkt⟩

end Scotts.Cohen
end Mod_Scotts_Cohen_RelativeAbsorption

section Mod_Scotts_Cohen_ProductCoverSections
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! Sections of a ground cover in a Cohen product form a dense Boolean-valued
family of finite conditions over the base. Meeting this family makes the
joint reading meet the original cover. The rectangle presentation hypotheses
are ordinary algebraic order and density statements about the source product;
they contain no forcing or satisfaction assumptions. -/

namespace Scotts.Cohen

open Set Scotts.Forcing OpenReading

variable {α γ δ : Type} [NontrivialCompleteBooleanAlgebra α]
  [NontrivialCompleteBooleanAlgebra γ] [NontrivialCompleteBooleanAlgebra δ]

noncomputable def productCondition (L : CompleteLatticeHom α γ)
    (R : CompleteLatticeHom (Algebra ℕ) γ) (a : α) (q : Condition ℕ) : γ :=
  L a ⊓ R q.value

/-- The actual finite-condition rectangles form the source product. -/
structure CohenRectanglePresentation (L : CompleteLatticeHom α γ)
    (R : CompleteLatticeHom (Algebra ℕ) γ) : Prop where
  positive : ∀ a : α, ⊥ < a → ∀ q : Condition ℕ, ⊥ < productCondition L R a q
  dense : ∀ c : γ, ⊥ < c → ∃ a : α, ∃ q : Condition ℕ,
    ⊥ < a ∧ productCondition L R a q ≤ c
  order : ∀ a b : α, ⊥ < a → ⊥ < b → ∀ p q : Condition ℕ,
    productCondition L R a p ≤ productCondition L R b q ↔ a ≤ b ∧ p.value ≤ q.value

noncomputable def coverSection (L : CompleteLatticeHom α γ)
    (R : CompleteLatticeHom (Algebra ℕ) γ) (D : Set γ) (q : Condition ℕ) : α :=
  ⨆ a : {a : α // ∃ c ∈ D, productCondition L R a q ≤ c}, a.val

private theorem exists_positive_inf_of_cover (D : Set γ) (hD : sSup D = ⊤)
    (c : γ) (hc : ⊥ < c) : ∃ a : D, ⊥ < c ⊓ a.val := by
  by_contra hn
  have hz : ∀ a : D, c ⊓ a.val = ⊥ := by
    intro a
    apply not_ne_iff.mp
    intro hne
    exact hn ⟨a, bot_lt_iff_ne_bot.mpr hne⟩
  have he : c = ⊥ := by
    calc
      c = c ⊓ sSup D := by rw [hD, inf_top_eq]
      _ = ⨆ a : D, c ⊓ a.val := by rw [sSup_eq_iSup', inf_iSup_eq]
      _ = ⊥ := by simp only [hz, iSup_bot]
  exact (ne_of_gt hc) he

/-- A cover of the product yields a genuinely dense family of coefficient
sections in the base, including below every finite real condition. -/
theorem coverSection_dense (L : CompleteLatticeHom α γ)
    (R : CompleteLatticeHom (Algebra ℕ) γ) (hP : CohenRectanglePresentation L R)
    (D : Set γ) (hD : sSup D = ⊤) (p : Condition ℕ) :
    (⨆ q : {q : Condition ℕ // q.value ≤ p.value}, coverSection L R D q.val) = ⊤ := by
  let v := ⨆ q : {q : Condition ℕ // q.value ≤ p.value}, coverSection L R D q.val
  apply top_unique
  by_contra hn
  have hv : v ≠ ⊤ := fun h => hn h.ge
  have hvp : ⊥ < vᶜ := bot_lt_iff_ne_bot.mpr (fun h => hv (compl_eq_bot.mp h))
  obtain ⟨u, hu⟩ := exists_positive_inf_of_cover D hD
    (productCondition L R vᶜ p) (hP.positive _ hvp p)
  obtain ⟨a, q, ha, haq⟩ := hP.dense _ hu
  have horder := (hP.order a vᶜ ha hvp q p).mp (haq.trans inf_le_left)
  have hasection : a ≤ coverSection L R D q :=
    le_iSup_of_le ⟨a, u.val, u.property, haq.trans inf_le_right⟩ le_rfl
  have hav : a ≤ v := hasection.trans
    (le_iSup (fun q : {q : Condition ℕ // q.value ≤ p.value} => coverSection L R D q.val)
      ⟨q, horder.2⟩)
  exact (not_le_of_gt ha) ((le_inf hav horder.1).trans_eq inf_compl_eq_bot)

noncomputable def productReading (L : CompleteLatticeHom α γ)
    (R : CompleteLatticeHom (Algebra ℕ) γ) (j : CompleteLatticeHom α δ)
    (bits : ℕ → δ) (c : γ) : δ :=
  ⨆ a : α, ⨆ q : Condition ℕ, ⨆ (_ : productCondition L R a q ≤ c),
    j a ⊓ bitPattern bits q

theorem coverSection_hit_le_reading (L : CompleteLatticeHom α γ)
    (R : CompleteLatticeHom (Algebra ℕ) γ) (j : CompleteLatticeHom α δ)
    (bits : ℕ → δ) (D : Set γ) :
    (⨆ q : Condition ℕ, j (coverSection L R D q) ⊓ bitPattern bits q) ≤
      ⨆ c : D, productReading L R j bits c.val := by
  apply iSup_le
  intro q
  rw [coverSection, map_iSup, iSup_inf_eq]
  apply iSup_le
  intro a
  obtain ⟨c, hc, hac⟩ := a.property
  exact le_iSup_of_le ⟨c, hc⟩ (le_iSup_of_le a.val (le_iSup_of_le q (le_iSup_of_le hac le_rfl)))

/-- The dense coefficient-family law discharges every ground cover for the
joint reading. The input is the law proved from actual relative genericity. -/
theorem productReading_meets_covers (L : CompleteLatticeHom α γ)
    (R : CompleteLatticeHom (Algebra ℕ) γ) (hP : CohenRectanglePresentation L R)
    (j : CompleteLatticeHom α δ) (bits : ℕ → δ)
    (hgeneric : ∀ d : Condition ℕ → α,
      (∀ p : Condition ℕ, (⨆ q : {q : Condition ℕ // q.value ≤ p.value}, d q.val) = ⊤) →
      (⨆ q : Condition ℕ, j (d q) ⊓ bitPattern bits q) = ⊤)
    (D : Set γ) (hD : sSup D = ⊤) :
    (⨆ c : D, productReading L R j bits c.val) = ⊤ := by
  apply top_unique
  rw [← hgeneric (coverSection L R D) (coverSection_dense L R hP D hD)]
  exact coverSection_hit_le_reading L R j bits D

end Scotts.Cohen
end Mod_Scotts_Cohen_ProductCoverSections

section Mod_Scotts_Forcing_GroundDefinabilityClosure
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# A concrete closure property of relative definability

The actual ambient powerset of a relatively definable name is relatively
definable with the same parameters. This concerns the definability class only;
it does not assert that every ambient subset is hereditary in a proposed inner
model, or that the inner model has already been constructed.
-/

open Fol bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.GroundStructure

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

def keepCandidate {n} : Fin (n + 1) → Fin (n + 2) :=
  Fin.cases 0 (fun i => i.succ.succ)

def powersetDefinition {n} (φ : bounded_formula L_ZFC (n + 1)) :
    bounded_formula L_ZFC (n + 1) :=
  bd_ex (bd_and (NativeRenaming.formula φ keepCandidate)
    (bd_equal (bd_var ⟨1, by omega⟩) (bd_app (bd_func ZFC_func.P) (bd_var 0))))

theorem powersetDefinition_realize {n} (φ : bounded_formula L_ZFC (n + 1))
    (p : DVec (bSet β) n) (y : bSet β) :
    boolean_realize_bounded_formula (S := V β) (.cons y p) (powersetDefinition φ) .nil =
      ⨆ w : bSet β, boolean_realize_bounded_formula (S := V β) (.cons w p) φ .nil ⊓
        (y =ᴮ bv_powerset w) := by
  unfold powersetDefinition
  erw [boolean_realize_bounded_formula_ex]
  apply iSup_congr
  intro w
  erw [boolean_realize_bounded_formula_and]
  have hr := NativeRenaming.formula_realize (S := V β) φ keepCandidate
    (.cons w (.cons y p)) (.cons w p) .nil
    (fun i => Fin.cases rfl (fun _ => rfl) i)
  erw [hr]
  rfl

theorem pureUniqueDefinitionValue_powerset {n} (φ : bounded_formula L_ZFC (n + 1))
    (p : DVec (bSet β) n) (x : bSet β) :
    pureUniqueDefinitionValue φ p x ≤
      pureUniqueDefinitionValue (powersetDefinition φ) p (bv_powerset x) := by
  let Γ := pureUniqueDefinitionValue φ p x
  change Γ ≤ _
  apply le_inf
  · rw [powersetDefinition_realize]
    exact le_iSup_of_le x (le_inf inf_le_left bv_refl)
  · apply le_iInf
    intro y
    rw [powersetDefinition_realize, ← _root_.deduction, inf_iSup_eq]
    apply iSup_le
    intro w
    have hw : Γ ⊓ (boolean_realize_bounded_formula (S := V β) (.cons w p) φ .nil ⊓
        (y =ᴮ bv_powerset w)) ≤ w =ᴮ x :=
      (le_inf (inf_le_left.trans (inf_le_right.trans (iInf_le _ w)))
        (inf_le_right.trans inf_le_left)).trans bv_imp_elim
    exact bv_trans (inf_le_right.trans inf_le_right) (bv_powerset_congr hw)

theorem pureGroundRealValue_powerset (r x : bSet β) :
    pureGroundRealValue r x ≤ pureGroundRealValue r (bv_powerset x) := by
  apply iSup_le
  intro n
  apply iSup_le
  intro p
  apply iSup_le
  intro φ
  apply le_iSup_of_le n
  apply le_iSup_of_le p
  apply le_iSup_of_le (powersetDefinition φ)
  exact pureUniqueDefinitionValue_powerset φ (.cons r (p.map check)) x

theorem expandedGroundRealValue_powerset (r x : bSet β) :
    expandedGroundRealValue r x ≤ expandedGroundRealValue r (bv_powerset x) := by
  rw [expandedGroundReal_eq_pure, expandedGroundReal_eq_pure]
  exact pureGroundRealValue_powerset r x

end Scotts.Forcing.GroundStructure
end Mod_Scotts_Forcing_GroundDefinabilityClosure

section Mod_Scotts_Forcing_GroundDefinabilityProperties
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Extensionality, automorphism covariance, and genuine allowed parameters. -/

open Fol bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.GroundStructure

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

theorem uniqueDefinitionValue_ext {n} (φ : bounded_formula language (n + 1))
    (p : DVec (bSet β) n) : B_ext (uniqueDefinitionValue φ p) := by
  intro x y
  rw [← uniqueDefinitionFormula_realize, ← uniqueDefinitionFormula_realize]
  exact realize_first_ext (uniqueDefinitionFormula φ) p x y

theorem expandedGroundRealValue_ext (r : bSet β) : B_ext (expandedGroundRealValue r) := by
  apply B_ext_iSup
  intro n
  apply B_ext_iSup
  intro p
  apply B_ext_iSup
  intro φ
  exact uniqueDefinitionValue_ext φ (.cons r (p.map check))

theorem pureGroundRealValue_ext (r : bSet β) : B_ext (pureGroundRealValue r) := by
  have he : pureGroundRealValue r = expandedGroundRealValue r :=
    funext (fun x => (expandedGroundReal_eq_pure r x).symm)
  rw [he]
  exact expandedGroundRealValue_ext r

theorem uniqueDefinitionValue_covariance (σ : β ≃o β) {n}
    (φ : bounded_formula language (n + 1)) (p : DVec (bSet β) n) (x : bSet β) :
    uniqueDefinitionValue φ (p.map (mapName σ)) (mapName σ x) =
      σ (uniqueDefinitionValue φ p x) := by
  calc
    _ = realize (uniqueDefinitionFormula φ) (.cons (mapName σ x) (p.map (mapName σ))) :=
      (uniqueDefinitionFormula_realize φ _ _).symm
    _ = σ (realize (uniqueDefinitionFormula φ) (.cons x p)) :=
      realize_covariance σ (uniqueDefinitionFormula φ) (.cons x p)
    _ = _ := congrArg σ (uniqueDefinitionFormula_realize φ p x)

private theorem map_check_tuple (σ : β ≃o β) {n} (p : DVec PSet n) :
    (p.map check).map (mapName σ) = p.map check := by
  induction p with
  | nil => rfl
  | cons a p ih => simp only [DVec.map, mapName_check, ih]

theorem expandedGroundRealValue_covariance (σ : β ≃o β) (r x : bSet β) :
    expandedGroundRealValue (mapName σ r) (mapName σ x) = σ (expandedGroundRealValue r x) := by
  unfold expandedGroundRealValue
  rw [OrderIso.map_iSup]
  apply iSup_congr
  intro n
  rw [OrderIso.map_iSup]
  apply iSup_congr
  intro p
  rw [OrderIso.map_iSup]
  apply iSup_congr
  intro φ
  have h := uniqueDefinitionValue_covariance σ φ (.cons r (p.map check)) x
  simpa only [DVec.map, map_check_tuple] using h

theorem pureGroundRealValue_covariance (σ : β ≃o β) (r x : bSet β) :
    pureGroundRealValue (mapName σ r) (mapName σ x) = σ (pureGroundRealValue r x) := by
  rw [← expandedGroundReal_eq_pure, ← expandedGroundReal_eq_pure]
  exact expandedGroundRealValue_covariance σ r x

theorem pureGroundRealValue_check (r : bSet β) (a : PSet) :
    pureGroundRealValue r (check a) = ⊤ := by
  apply top_le_iff.mp
  apply le_iSup_of_le 1
  apply le_iSup_of_le (.cons a .nil)
  apply le_iSup_of_le (bd_equal (bd_var 0) (bd_var 2))
  change (⊤ : β) ≤ ((check a =ᴮ check a) ⊓
    ⨅ y : bSet β, imp (y =ᴮ check a) (y =ᴮ check a))
  simp only [bv_eq_refl, ba_imp_self, iInf_const, inf_top_eq]
  exact le_rfl

theorem pureGroundRealValue_parameter (r : bSet β) : pureGroundRealValue r r = ⊤ := by
  apply top_le_iff.mp
  apply le_iSup_of_le 0
  apply le_iSup_of_le .nil
  apply le_iSup_of_le (bd_equal (bd_var 0) (bd_var 1))
  change (⊤ : β) ≤ ((r =ᴮ r) ⊓ ⨅ y : bSet β, imp (y =ᴮ r) (y =ᴮ r))
  simp only [bv_eq_refl, ba_imp_self, iInf_const, inf_top_eq]
  exact le_rfl

end Scotts.Forcing.GroundStructure
end Mod_Scotts_Forcing_GroundDefinabilityProperties

section Mod_Scotts_Forcing_InvariantDefinitionFormula
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! A single actual expanded first-order formula defines every full-automorphism
invariant name, using its ground code and the four fixed ground Boolean tables.
Existing ground-predicate elimination then gives a pure-language definition with
finite ground parameters. A pointwise-factor-fixer version is a further theorem. -/

namespace Scotts.Forcing.InvariantDefinitionFormula

open Fol bSet Lattice Erdos501.FOL GroundStructure EvaluationCertificates
open scoped Flypitch

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

def evaluationFormula : bounded_formula language 3 :=
  embedPureFormula (tr Scotts.FOL.NameEvaluation.evaluatesFormula)

def genericFormula : bounded_formula language 5 :=
  embedPureFormula (tr Scotts.FOL.GenericPresentation.genericPresentationFormula)

/-- Context: the presentation `H`. -/
def generationFormula : bounded_formula language 1 :=
  bd_all (bd_ex (bd_and (bd_apprel (bd_rel Relation.ground) (bd_var 0))
    (NativeRenaming.formula evaluationFormula ![1, 0, 2])))

/-- Context: candidate, code, carrier, meet table, complement table, cover table. -/
def presentationFormula : bounded_formula language 6 :=
  bd_ex (bd_and (NativeRenaming.formula genericFormula ![6, 5, 4, 3, 0])
    (bd_and (NativeRenaming.formula generationFormula ![0])
      (NativeRenaming.formula evaluationFormula ![1, 2, 0])))

theorem evaluationFormula_realize (H c y : bSet β) :
    realize evaluationFormula (.cons y (.cons c (.cons H .nil))) = evaluatesValue H c y := by
  unfold realize evaluationFormula
  erw [embedPureFormula_realize, evaluatesFormula_realize]

theorem genericFormula_realize (H B M C D : bSet β) :
    realize genericFormula (.cons D (.cons C (.cons M (.cons B (.cons H .nil))))) =
      GenericPresentationFormula.value H B M C D := by
  unfold realize genericFormula
  erw [embedPureFormula_realize, GenericPresentationFormula.formula_realize]

theorem generationFormula_realize (H : bSet β) :
    realize generationFormula (.cons H .nil) = generatesValue H := by
  unfold realize generationFormula
  change (⨅ z : bSet β, boolean_realize_bounded_formula (S := model β)
    (.cons z (.cons H .nil)) _ .nil) = _
  unfold generatesValue
  apply iInf_congr
  intro z
  erw [boolean_realize_bounded_formula_ex]
  apply iSup_congr
  intro c
  erw [boolean_realize_bounded_formula_and]
  have he := NativeRenaming.formula_realize (S := model β) evaluationFormula ![1, 0, 2]
    (.cons c (.cons z (.cons H .nil))) (.cons z (.cons c (.cons H .nil))) .nil
    (fun i => by fin_cases i <;> rfl)
  erw [he]
  change GroundPredicate.value c ⊓ realize evaluationFormula (.cons z (.cons c (.cons H .nil))) = _
  erw [evaluationFormula_realize]

theorem presentationFormula_realize (y c B M C D : bSet β) :
    realize presentationFormula (.cons y (.cons c (.cons B (.cons M (.cons C (.cons D .nil)))))) =
      ⨆ H : bSet β, GenericPresentationFormula.value H B M C D ⊓
        (generatesValue H ⊓ evaluatesValue H c y) := by
  unfold realize presentationFormula
  erw [boolean_realize_bounded_formula_ex]
  apply iSup_congr
  intro H
  let v := DVec.cons H (.cons y (.cons c (.cons B (.cons M (.cons C (.cons D .nil))))))
  have hg := NativeRenaming.formula_realize (S := model β) genericFormula ![6, 5, 4, 3, 0]
    v (.cons D (.cons C (.cons M (.cons B (.cons H .nil))))) .nil
    (fun i => by fin_cases i <;> rfl)
  have hc := NativeRenaming.formula_realize (S := model β) generationFormula ![0]
    v (.cons H .nil) .nil (fun i => by fin_cases i; rfl)
  have he := NativeRenaming.formula_realize (S := model β) evaluationFormula ![1, 2, 0]
    v (.cons y (.cons c (.cons H .nil))) .nil (fun i => by fin_cases i <;> rfl)
  have hg' := hg.trans (genericFormula_realize H B M C D)
  have hc' := hc.trans (generationFormula_realize H)
  have he' := he.trans (evaluationFormula_realize H c y)
  erw [boolean_realize_bounded_formula_and, hg']
  erw [boolean_realize_bounded_formula_and, hc', he']

noncomputable def parameters (x : bSet β) : DVec PSet 5 :=
  .cons (nameCode x) (.cons (coefficientCarrier β)
    (.cons (GenericPresentationFormula.meetTable β)
      (.cons (GenericPresentationFormula.complTable β)
        (.cons (GenericPresentationFormula.coverTable β) .nil))))

/-- The defining formula has exact equality truth value, including at arbitrary
candidate names. This is the endpoint needed by the actual definability classes. -/
theorem presentationFormula_value (x : bSet β)
    (hx : ∀ σ : β ≃o β, (⊤ : β) ≤ mapName σ x =ᴮ x) (y : bSet β) :
    realize presentationFormula (.cons y ((parameters x).map check)) = y =ᴮ x := by
  rw [parameters, DVec.map, DVec.map, DVec.map, DVec.map, DVec.map, DVec.map,
    presentationFormula_realize]
  exact invariant_presentation_definition_value x hx y

theorem uniquely_defined_by_ground_parameters (x : bSet β)
    (hx : ∀ σ : β ≃o β, (⊤ : β) ≤ mapName σ x =ᴮ x) :
    (⊤ : β) ≤ GroundStructure.uniqueDefinitionValue presentationFormula ((parameters x).map check) x := by
  apply le_inf
  · change (⊤ : β) ≤ realize presentationFormula (.cons x ((parameters x).map check))
    rw [presentationFormula_value x hx]
    exact bv_refl
  · apply le_iInf
    intro y
    change (⊤ : β) ≤ imp (realize presentationFormula (.cons y ((parameters x).map check))) (y =ᴮ x)
    rw [presentationFormula_value x hx, ← _root_.deduction]
    exact inf_le_right

/-- Add an unused distinguished parameter, matching the existing relative
definability interface without strengthening its allowed parameter class. -/
def withDistinguishedFormula : bounded_formula language 7 :=
  NativeRenaming.formula presentationFormula ![0, 2, 3, 4, 5, 6]

theorem withDistinguishedFormula_value (r x : bSet β)
    (hx : ∀ σ : β ≃o β, (⊤ : β) ≤ mapName σ x =ᴮ x) (y : bSet β) :
    realize withDistinguishedFormula (.cons y (.cons r ((parameters x).map check))) = y =ᴮ x := by
  have h := NativeRenaming.formula_realize (S := model β) presentationFormula ![0, 2, 3, 4, 5, 6]
    (.cons y (.cons r ((parameters x).map check))) (.cons y ((parameters x).map check)) .nil
    (fun i => by fin_cases i <;> rfl)
  exact h.trans (presentationFormula_value x hx y)

theorem invariant_expandedGroundRealValue (r x : bSet β)
    (hx : ∀ σ : β ≃o β, (⊤ : β) ≤ mapName σ x =ᴮ x) :
    (⊤ : β) ≤ expandedGroundRealValue r x := by
  apply le_iSup_of_le 5
  apply le_iSup_of_le (parameters x)
  apply le_iSup_of_le withDistinguishedFormula
  apply le_inf
  · change (⊤ : β) ≤ realize withDistinguishedFormula (.cons x (.cons r ((parameters x).map check)))
    rw [withDistinguishedFormula_value r x hx]
    exact bv_refl
  · apply le_iInf
    intro y
    change (⊤ : β) ≤ imp
      (realize withDistinguishedFormula (.cons y (.cons r ((parameters x).map check)))) (y =ᴮ x)
    rw [withDistinguishedFormula_value r x hx, ← _root_.deduction]
    exact inf_le_right

/-- Eliminate the actual ground predicate using the already proved reflection
and ground-trace theorem. The resulting pure formula still allows finite ground
parameters; no ordinal-only definability conclusion is asserted. -/
theorem invariant_pureGroundRealValue (r x : bSet β)
    (hx : ∀ σ : β ≃o β, (⊤ : β) ≤ mapName σ x =ᴮ x) :
    (⊤ : β) ≤ pureGroundRealValue r x := by
  rw [← expandedGroundReal_eq_pure]
  exact invariant_expandedGroundRealValue r x hx

end Scotts.Forcing.InvariantDefinitionFormula
end Mod_Scotts_Forcing_InvariantDefinitionFormula

section Mod_Scotts_Forcing_PureTreeBridge
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! The membership-only output of native function elimination is connected to
the actual finite trees used by the internal satisfaction predicate. -/

open Fol bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.PureTreeBridge

open PureBooleanSyntax Scotts.SetTheory.FormulaTrees
open TreeCertificateTruth

def toTree : ∀ {n}, Formula n → Tree
  | _, .falsum => .falsum
  | _, .equal i j => .equal i.rev.val j.rev.val
  | _, .mem i j => .mem i.rev.val j.rev.val
  | _, .imp p q => .imp (toTree p) (toTree q)
  | _, .all p => .all (toTree p)

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

noncomputable def relativeValue (A : bSet β) : ∀ {n}, Formula n → (Fin n → bSet β) → β
  | _, .falsum, _ => ⊥
  | _, .equal i j, v => v i =ᴮ v j
  | _, .mem i j, v => v i ∈ᴮ v j
  | _, .imp p q, v => imp (relativeValue A p v) (relativeValue A q v)
  | _, .all p, v => ⨅ x, imp (x ∈ᴮ A) (relativeValue A p (Fin.cons x v))

theorem treeTruth_toTree (A : bSet β) : ∀ {n} (p : Formula n) (v : Fin n → bSet β),
    treeTruth A (toTree p) (v ∘ Fin.rev) = relativeValue A p v
  | _, .falsum, _ => rfl
  | _, .equal i j, v => by
      simp only [toTree, treeTruth, dif_pos i.rev.isLt, dif_pos j.rev.isLt,
        relativeValue, Function.comp_apply]
      change (v i.rev.rev =ᴮ v j.rev.rev) = (v i =ᴮ v j)
      rw [Fin.rev_rev, Fin.rev_rev]
  | _, .mem i j, v => by
      simp only [toTree, treeTruth, dif_pos i.rev.isLt, dif_pos j.rev.isLt,
        relativeValue, Function.comp_apply]
      change (v i.rev.rev ∈ᴮ v j.rev.rev) = (v i ∈ᴮ v j)
      rw [Fin.rev_rev, Fin.rev_rev]
  | _, .imp p q, v => by
      simp only [toTree, treeTruth, relativeValue, treeTruth_toTree A p v, treeTruth_toTree A q v]
  | _, .all p, v => by
      simp only [toTree, treeTruth, relativeValue]
      apply iInf_congr
      intro x
      rw [← Fin.cons_comp_rev]
      rw [treeTruth_toTree]

theorem native_relativeValue (A : bSet β) : ∀ {n} (p : Formula n) (w : DVec (bSet β) n),
    GroundStructure.relativeValue A w (GroundStructure.embedPureFormula p.native) .nil =
      relativeValue A p (fun i => w.nth i.val i.isLt)
  | _, .falsum, _ => rfl
  | _, .equal i j, w => by
      simp only [Formula.native, GroundStructure.embedPureFormula,
        GroundStructure.relativeValue, GroundStructure.embedPureTerm,
        boolean_realize_bounded_term, relativeValue]
      rfl
  | _, .mem i j, w => by
      simp only [Formula.native, GroundStructure.embedPureFormula,
        GroundStructure.relativeValue, GroundStructure.embedPureTerm,
        boolean_realize_bounded_term, relativeValue]
      rfl
  | _, .imp p q, w => by
      simp only [Formula.native, GroundStructure.embedPureFormula,
        GroundStructure.relativeValue, relativeValue]
      erw [native_relativeValue A p w, native_relativeValue A q w]
  | _, .all p, w => by
      simp only [Formula.native, GroundStructure.embedPureFormula,
        GroundStructure.relativeValue, relativeValue]
      apply iInf_congr
      intro x
      erw [native_relativeValue A p (.cons x w)]
      congr 2
      funext i
      refine Fin.cases rfl (fun j => ?_) i
      rfl

/-- At an actual reflected rank, the function-eliminated tree has exactly the
truth value of the original native formula, below its parameter-membership
condition. -/
theorem reflection_tree (α : Ordinal) {n} (p : bounded_formula L_ZFC n)
    (w : DVec (bSet β) n) {Γ : β}
    (hm : ∀ i : Fin n, Γ ≤ w.nth i.val i.isLt ∈ᴮ
      RankHierarchy.stage (GroundStructure.reflectionOrdinal (β := β) α)) :
    Γ ≤ (boolean_realize_bounded_formula (S := V β) w p .nil ⇔
      treeTruth (RankHierarchy.stage (GroundStructure.reflectionOrdinal (β := β) α))
        (toTree (NativeFunctionElimination.formula p id .nil))
        ((fun i => w.nth i.val i.isLt) ∘ Fin.rev)) := by
  let q := NativeFunctionElimination.formula p id .nil
  have h := GroundStructure.reflectionOrdinal_formula α
    (GroundStructure.embedPureFormula q.native) w .nil hm
  erw [GroundStructure.embedPureFormula_realize, native_realize] at h
  erw [NativeFunctionElimination.eliminate, native_relativeValue] at h
  rw [treeTruth_toTree]
  exact h

end Scotts.Forcing.PureTreeBridge
end Mod_Scotts_Forcing_PureTreeBridge

section Mod_Scotts_Arithmetic_Isomorphisms
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Genuine first-order predicates for arithmetic isomorphisms and saturated
elementary extensions of cardinality aleph one. -/

open FirstOrder FirstOrder.Language Erdos501.FOL

namespace Scotts.Arithmetic.Isomorphisms

open SetCodes ElementaryMaps SaturatedExtensions
open Scotts.FOL.SetCardinality Scotts.FOL.Composition Scotts.ModelTheory

attribute [local instance] Code.decodedStructure

noncomputable section

@[simp] private theorem std_pair (v : Fin 2 → ZFSet.{0}) :
    Structure.funMap (L := L) Func.pair v = ZFSet.pair (v 0) (v 1) := rfl
@[simp] private theorem std_mem (v : Fin 2 → ZFSet.{0}) :
    Structure.RelMap (L := L) Rel.mem v ↔ v 0 ∈ v 1 := Iff.rfl

theorem isomorphismFormula_iff (c d : Code.{0}) (g : ZFSet.{0}) :
    isomorphismFormula.Realize default
      ![c.domain, c.zero, c.one, c.add, c.mul, d.domain, d.zero, d.one, d.add, d.mul, g] ↔
        ∃ f : c.domain ≃[language] d.domain, functionGraph f = g := by
  have honto : (ontoF (varT 0) (varT 5) (varT 10) 11).Realize default
      ![c.domain, c.zero, c.one, c.add, c.mul, d.domain, d.zero, d.one, d.add, d.mul, g] ↔
        GraphOnto c.domain d.domain g := by
    simp [ontoF, GraphOnto, allIn, exIn, allF, exF, impF, andF, appF, memF,
      varT, pairT, BoundedFormula.Realize, BoundedFormula.realize_inf,
      Relations.boundedFormula₂, Relations.boundedFormula]
  rw [isomorphismFormula, BoundedFormula.realize_inf, elementaryMapFormula_iff, honto]
  constructor
  · rintro ⟨⟨e, rfl⟩, hs⟩
    let f : c.domain ≃[language] d.domain :=
      { toEquiv := Equiv.ofBijective e ⟨e.injective, (graphOnto_iff e).mp hs⟩
        map_fun' := e.map_fun
        map_rel' := e.map_rel }
    exact ⟨f, rfl⟩
  · rintro ⟨f, rfl⟩
    exact ⟨⟨f.toElementaryEmbedding, rfl⟩, (graphOnto_iff f).mpr f.surjective⟩

theorem isomorphicFormula_iff (c d : Code.{0}) :
    isomorphicFormula.Realize default
      ![c.domain, c.zero, c.one, c.add, c.mul, d.domain, d.zero, d.one, d.add, d.mul] ↔
        Nonempty (c.domain ≃[language] d.domain) := by
  have h : isomorphicFormula.Realize default
      ![c.domain, c.zero, c.one, c.add, c.mul, d.domain, d.zero, d.one, d.add, d.mul] ↔
      ∃ g, isomorphismFormula.Realize default
        ![c.domain, c.zero, c.one, c.add, c.mul, d.domain, d.zero, d.one, d.add, d.mul, g] := by
    simp only [isomorphicFormula, exF, BoundedFormula.realize_ex, predicateF_realize_env]
    apply exists_congr
    intro g
    apply Iff.of_eq
    apply congrArg (isomorphismFormula.Realize default)
    funext i
    fin_cases i <;> rfl
  rw [h]
  simp only [isomorphismFormula_iff]
  constructor
  · rintro ⟨g, f, _⟩; exact ⟨f⟩
  · rintro ⟨f⟩; exact ⟨functionGraph f, f, rfl⟩

theorem saturatedAlephOneFormula_iff (c : Code.{0}) :
    saturatedAlephOneFormula.Realize default ![c.domain, c.zero, c.one, c.add, c.mul] ↔
      Nonempty (ℕ ↪ₑ[language] c.domain) ∧ CountablySaturated language c.domain ∧
        Cardinal.mk c.domain = Cardinal.aleph 1 := by
  rw [saturatedAlephOneFormula, BoundedFormula.realize_inf,
    saturatedExtensionFormula_iff, predicateF_realize_env]
  have hv : (fun i : Fin 1 => (![varT 0] i 5).realize
      (Sum.elim (default : Empty → ZFSet.{0}) ![c.domain, c.zero, c.one, c.add, c.mul])) =
      ![c.domain] := by funext i; fin_cases i; rfl
  rw [hv, sizeAlephOneFormula_realize_iff]
  exact and_assoc

theorem exists_saturatedAlephOneFormula
    (hCH : Cardinal.continuum.{0} = Cardinal.aleph 1) :
    ∃ c : Code.{0},
      saturatedAlephOneFormula.Realize default ![c.domain, c.zero, c.one, c.add, c.mul] := by
  obtain ⟨c, he, hs, hc, _⟩ := exists_saturated_setCode_aleph_one hCH
  refine ⟨c, (saturatedAlephOneFormula_iff c).mpr ⟨he, hs, ?_⟩⟩
  simp [ZFSet.cardinalMk_coe_sort, hc]

theorem saturatedAlephOneFormula_unique (c d : Code.{0})
    (hc : saturatedAlephOneFormula.Realize default ![c.domain, c.zero, c.one, c.add, c.mul])
    (hd : saturatedAlephOneFormula.Realize default ![d.domain, d.zero, d.one, d.add, d.mul]) :
    isomorphicFormula.Realize default
      ![c.domain, c.zero, c.one, c.add, c.mul, d.domain, d.zero, d.one, d.add, d.mul] := by
  obtain ⟨⟨ec⟩, hsc, hcc⟩ := (saturatedAlephOneFormula_iff c).mp hc
  obtain ⟨⟨ed⟩, hsd, hcd⟩ := (saturatedAlephOneFormula_iff d).mp hd
  exact (isomorphicFormula_iff c d).mpr
    (saturated_elementary_extensions_unique_aleph_one ec ed hsc hsd hcc hcd)

end

end Scotts.Arithmetic.Isomorphisms
end Mod_Scotts_Arithmetic_Isomorphisms

section Mod_Scotts_Arithmetic_UniformDigits
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Compact binary-digit formulas with a uniform recursive sequence of syntax
codes. The sequence is verified against actual standard binary arithmetic. -/

open FirstOrder FirstOrder.Language

namespace Scotts.Arithmetic.UniformDigits

open SetCodes SyntaxTrees Scotts.FOL.Composition

def powerTerm : ℕ → TermTree
  | 0 => .one
  | n + 1 => .add (powerTerm n) (powerTerm n)

def notTree (φ : FormulaTree) : FormulaTree := .imp φ .falsum
def andTree (φ ψ : FormulaTree) : FormulaTree := notTree (.imp φ (notTree ψ))
def exTree (φ : FormulaTree) : FormulaTree := notTree (.all (notTree φ))

/-- The context is `(x,q,r,s)` at the innermost clause. -/
def digitTreeOf (p : TermTree) : FormulaTree := exTree (exTree (exTree (andTree
  (.equal (.var 0) (.add (.mul (.add p p) (.var 1)) (.add p (.var 2))))
  (.equal (.add (.add (.var 2) (.var 3)) .one) p))))

def digitTree (n : ℕ) : FormulaTree := digitTreeOf (powerTerm n)

noncomputable def compactDigitFormula (n : ℕ) : language.Formula Unit :=
  (freeFormula ((digitTree n).toFormula 1)).relabel (fun _ => ())

theorem powerTerm_realize_nat (n k : ℕ) (v : Empty ⊕ Fin k → ℕ) :
    ((powerTerm n).toTerm k).realize v = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ((powerTerm n).toTerm k).realize v +
      ((powerTerm n).toTerm k).realize v = 2 ^ (n + 1)
    rw [ih, pow_succ]
    omega

@[simp] private theorem nat_add (v : Fin 2 → ℕ) :
    Structure.funMap (L := language) (.inl .add) v = v 0 + v 1 := rfl
@[simp] private theorem nat_mul (v : Fin 2 → ℕ) :
    Structure.funMap (L := language) (.inr .mul) v = v 0 * v 1 := rfl
@[simp] private theorem nat_one (v : Fin 0 → ℕ) :
    Structure.funMap (L := language) (.inl .one) v = 1 := rfl

theorem compactDigitFormula_realize_nat_exists (n m : ℕ) :
    (compactDigitFormula n).Realize (fun _ => m) ↔
      ∃ q r s : ℕ, m = (2 ^ n + 2 ^ n) * q + (2 ^ n + r) ∧ r + s + 1 = 2 ^ n := by
  simp only [compactDigitFormula, Formula.realize_relabel, freeFormula_realize]
  simp [digitTree, digitTreeOf, exTree, andTree, notTree, FormulaTree.toFormula,
    BoundedFormula.Realize, TermTree.toTerm, Term.realize, powerTerm_realize_nat,
    Fin.snoc, not_forall]

theorem compactDigitFormula_realize_nat (n m : ℕ) :
    (compactDigitFormula n).Realize (fun _ => m) ↔ m.testBit n = true := by
  rw [compactDigitFormula_realize_nat_exists, ← realize_digitFormula_nat,
    realize_digitFormula_exists]
  have hp : 2 ^ n + 2 ^ n = 2 ^ (n + 1) := by rw [pow_succ]; omega
  constructor
  · rintro ⟨q, r, s, hm, hr⟩
    exact ⟨⟨r, by omega⟩, q, hp ▸ hm⟩
  · rintro ⟨r, q, hm⟩
    obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt r.isLt)
    refine ⟨q, r.val, s, ?_, ?_⟩
    · simpa only [hp] using hm
    · omega

attribute [local instance] Code.decodedStructure

theorem compactDigitFormula_realize_tree (c : Code.{0}) (n : ℕ) (x : c.domain) :
    (compactDigitFormula n).Realize (fun _ => x) ↔
      (digitTree n).Realize c (fun _ : Fin 1 => x) := by
  rw [compactDigitFormula, Formula.realize_relabel, freeFormula_realize]
  exact (digitTree n).toFormula_realize_iff _

/-- Universal equivalence of two unary formulas transfers through an actual
elementary embedding, including at elements outside its range. -/
theorem unary_equivalence_of_elementaryEmbedding {L : Language} {M N : Type*}
    [L.Structure M] [L.Structure N] (e : M ↪ₑ[L] N)
    (φ ψ : L.Formula Unit) (h : ∀ x : M, φ.Realize (fun _ => x) ↔ ψ.Realize (fun _ => x)) :
    ∀ x : N, φ.Realize (fun _ => x) ↔ ψ.Realize (fun _ => x) := by
  let θ : L.Formula (Fin 1) := (φ.iff ψ).relabel (fun _ => 0)
  let σ : L.Sentence := (BoundedFormula.relabel Sum.inr θ).all
  have hσ : M ⊨ σ := by
    change ∀ x : M, (BoundedFormula.relabel Sum.inr θ).Realize default (Fin.snoc default x)
    intro x
    simp only [Formula.realize_relabel_sumInr, θ, Formula.realize_relabel, Formula.realize_iff]
    exact h x
  have hs := (e.map_sentence σ).mp hσ
  change ∀ x : N, (BoundedFormula.relabel Sum.inr θ).Realize default (Fin.snoc default x) at hs
  intro x
  have hx := hs x
  simp only [Formula.realize_relabel_sumInr, θ, Formula.realize_relabel, Formula.realize_iff] at hx
  exact hx

theorem compactDigitFormula_equivalent {M : Type*} [language.Structure M]
    (e : ℕ ↪ₑ[language] M) (n : ℕ) (x : M) :
    (compactDigitFormula n).Realize (fun _ => x) ↔
      (arithmeticDigitFormula n).Realize (fun _ => x) :=
  unary_equivalence_of_elementaryEmbedding e _ _ (fun m =>
    (compactDigitFormula_realize_nat n m).trans (realize_arithmeticDigitFormula_nat n m).symm) x

theorem compact_standardSystem_eq {M : Type*} [language.Structure M]
    (e : ℕ ↪ₑ[language] M) :
    standardSystem M compactDigitFormula = standardSystem M arithmeticDigitFormula := by
  apply congrArg Set.range
  funext x
  exact Set.ext fun n => compactDigitFormula_equivalent e n x

end Scotts.Arithmetic.UniformDigits
end Mod_Scotts_Arithmetic_UniformDigits

section Mod_Scotts_Forcing_HereditaryFormula
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! A literal first-order hereditary-class predicate, allowing the original
ground relation. All witnesses are internally quantified sets. -/

open Fol bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.GroundStructure

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

def transitiveFormula {n : ℕ} : bounded_formula language (n + 1) :=
  bd_all (bd_imp (memFormula (bd_var 0) (bd_var ⟨1, by omega⟩))
    (bd_all (bd_imp (memFormula (bd_var 0) (bd_var ⟨1, by omega⟩))
      (memFormula (bd_var 0) (bd_var ⟨2, by omega⟩)))))

theorem transitiveFormula_realize {n} (p : DVec (bSet β) n) (T : bSet β) :
    realize transitiveFormula (.cons T p) = is_transitive T := by
  change (⨅ x : bSet β, imp (x ∈ᴮ T) (⨅ y : bSet β, imp (y ∈ᴮ x) (y ∈ᴮ T))) = _
  unfold is_transitive
  apply iInf_congr; intro x
  rw [subset_unfold']

def keepHereditaryMember {n : ℕ} : Fin (n + 1) → Fin (n + 3) :=
  Fin.cases 0 (fun i => i.succ.succ.succ)

def hereditaryFormula {n} (φ : bounded_formula language (n + 1)) :
    bounded_formula language (n + 1) :=
  bd_ex (bd_and (bd_and transitiveFormula
    (bd_all (bd_imp (memFormula (bd_var 0) (bd_var ⟨1, by omega⟩))
      (NativeRenaming.formula φ keepHereditaryMember))))
    (memFormula (bd_var ⟨1, by omega⟩) (bd_var 0)))

/-- This is an equality of actual Boolean interpretations, including all
internally quantified transitive-set witnesses and their mixed elements. -/
theorem hereditaryFormula_realize {n} (φ : bounded_formula language (n + 1))
    (p : DVec (bSet β) n) (x : bSet β) :
    realize (hereditaryFormula φ) (.cons x p) =
      HereditaryPredicates.value (definitionValue φ p) x := by
  unfold hereditaryFormula realize
  erw [boolean_realize_bounded_formula_ex]
  unfold HereditaryPredicates.value
  apply iSup_congr; intro T
  erw [boolean_realize_bounded_formula_and, boolean_realize_bounded_formula_and]
  have ht := transitiveFormula_realize (.cons x p) T
  unfold realize at ht
  erw [ht]
  change (is_transitive T ⊓ (⨅ y : bSet β, imp (y ∈ᴮ T)
    (boolean_realize_bounded_formula (S := model β) (.cons y (.cons T (.cons x p)))
      (NativeRenaming.formula φ keepHereditaryMember) .nil))) ⊓ (x ∈ᴮ T) = _
  congr 2
  apply iInf_congr; intro y
  apply congrArg (imp (y ∈ᴮ T))
  exact NativeRenaming.formula_realize (S := model β) φ keepHereditaryMember
    (.cons y (.cons T (.cons x p))) (.cons y p) .nil
    (fun i => Fin.cases rfl (fun _ => rfl) i)

end Scotts.Forcing.GroundStructure
end Mod_Scotts_Forcing_HereditaryFormula


