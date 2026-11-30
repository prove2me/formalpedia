-- Prove2me | Definitions.hex_65.hex_f7.Def_definable_saturated_scotts_49
-- name    : definable_saturated_scotts_49
-- status  : Definition
-- author  : @kmehltretter82
-- created : 2026-11-30T05:00:01.679825+00:00
-- url     : https://prove2.me/theorems/65f74889-5754-5ded-b99a-0a0062631287
-- title:
--   Definable saturated arithmetic: forcing and category library (part 49)
-- statement:
--   Part 49 of the Collapse-Cohen forcing, internal saturated ultrapower, and hereditary category-obstruction development proving the relative consistency of CH with a definable saturated arithmetic isomorphism type having no ordinal-definable copy.
--
--   Includes topologically ordered modules: Scotts.Cohen.ProductHereditaryRowTransport.
--
--   **Formalization Note.** Ported under Apache-2.0 from Elliot Glazer's `definable-saturated` (commit `e683bba9e758323b43dd1d6206ed2f6fc9510f06`), reusing `Def_definable_saturated_arithmetic` and `Def_CH_Cohen_Library10`.
-- source:
--   https://github.com/elliotglazer/definable-saturated/tree/e683bba9e758323b43dd1d6206ed2f6fc9510f06/Scotts

import Definitions.hex_5a.hex_8d.Def_definable_saturated_arithmetic
import Definitions.hex_da.hex_77.Def_definable_saturated_erdos501
import Definitions.hex_44.hex_94.Def_definable_saturated_scotts_48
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

section Mod_Scotts_Cohen_ProductHereditaryRowTransport
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Pulling an arbitrary internally coded arithmetic row back through the
whole-fiber copy. Local syntax and parameter choices are combined by the
maximum principle into an actual row name, without fixing its syntax globally. -/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Cohen.ProductDefinitionCodes

set_option backward.isDefEq.respectTransparency false

open Scotts.Forcing BooleanArithmeticTruth BooleanArithmeticCongruence
open ProductHereditaryCodeCatalogue
open ArithmeticRowValues InternalRowNormalization ArithmeticSyntaxGrounding
open AssignmentLocalization TupleAssignments Scotts.Arithmetic.SyntaxTrees
open ArithmeticFormulaCertificates SaturationExtraction

variable {I : Type}

private theorem local_iSup {ι : Type*} (f : ι → CollapseCohen.Algebra I) {Γ : CollapseCohen.Algebra I} (hΓ : ⊥ < Γ)
    (h : Γ ≤ ⨆ i, f i) : ∃ i Δ, ⊥ < Δ ∧ Δ ≤ Γ ∧ Δ ≤ f i := by
  obtain ⟨i, hi⟩ := nonzero_inf_of_nonzero_le_supr hΓ h
  exact ⟨i, Γ ⊓ f i, hi, inf_le_left, inf_le_right⟩

theorem exists_local_standard_row {D r : bSet (CollapseCohen.Algebra I)} {Γ : CollapseCohen.Algebra I}
    (hΓ : ⊥ < Γ) (hr : Γ ≤ validRow D r) :
    ∃ (n : ℕ) (p : FormulaTree) (v : Fin n → bSet (CollapseCohen.Algebra I)) (Δ : CollapseCohen.Algebra I),
      ⊥ < Δ ∧ Δ ≤ Γ ∧ (∀ i, Δ ≤ v i ∈ᴮ D) ∧ Δ ≤ r =ᴮ standardCode p v := by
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
  have hgf : Δ ≤ is_function (check (domainP n)) D g :=
    (le_inf hdom ((hΔΞ.trans (hg.trans (inf_le_right.trans (inf_le_right.trans inf_le_right)))).trans
      (assignmentValue_le_is_function _ _ _))).trans (B_ext_is_function_left _ _)
  refine ⟨n, q, tupleValues n D g hgf, Δ, hΔ,
    hΔΞ.trans (hΞΛ.trans (hΛΘ.trans hΘΓ)), tupleValues_mem n D g hgf, ?_⟩
  exact bv_trans (hΔΞ.trans (hg.trans inf_le_left))
    (pair_congr (hΔΩ.trans hq) (pair_congr hdom (tupleValues_graph n D g hgf)))

noncomputable def rowPullback (C : Code (CollapseCohen.Algebra I)) (B r s : bSet (CollapseCohen.Algebra I)) : CollapseCohen.Algebra I :=
  validRow C.domain s ⊓ ⨅ x : bSet (CollapseCohen.Algebra I), imp (x ∈ᴮ C.domain)
    (_root_.biimp (ArithmeticRowValues.rowTruth C s x)
      (ArithmeticRowValues.rowTruth (arithmeticCopy C B) r (fiber B x)))

theorem rowPullback_ext (C : Code (CollapseCohen.Algebra I)) (B r : bSet (CollapseCohen.Algebra I)) : B_ext (rowPullback C B r) :=
  B_ext_inf (validRow_ext C.domain) (B_ext_iInf (h := fun x =>
    B_ext_imp (h₁ := B_ext_const) (h₂ :=
      B_ext_inf (B_ext_imp (h₁ := rowTruth_ext_row C x) (h₂ := B_ext_const))
        (B_ext_imp (h₁ := B_ext_const) (h₂ := rowTruth_ext_row C x)))))

theorem rowPullback_truth (C : Code (CollapseCohen.Algebra I)) (B r s x : bSet (CollapseCohen.Algebra I)) {Γ : CollapseCohen.Algebra I}
    (hs : Γ ≤ rowPullback C B r s) (hx : Γ ≤ x ∈ᴮ C.domain) :
    Γ ⊓ ArithmeticRowValues.rowTruth C s x =
      Γ ⊓ ArithmeticRowValues.rowTruth (arithmeticCopy C B) r (fiber B x) :=
  SignedSaturation.biimp_restricted
    ((le_inf (hs.trans (inf_le_right.trans (iInf_le _ x))) hx).trans bv_imp_elim)

theorem exists_rowPullback (C : Code (CollapseCohen.Algebra I)) (B r : bSet (CollapseCohen.Algebra I)) {Γ : CollapseCohen.Algebra I}
    (hc : Γ ≤ covers C.domain B) (hC : Γ ≤ valid C)
    (hr : Γ ≤ validRow (arithmeticCopy C B).domain r) :
    ∃ s : bSet (CollapseCohen.Algebra I), Γ ≤ rowPullback C B r s := by
  have hex : Γ ≤ ⨆ s : bSet (CollapseCohen.Algebra I), rowPullback C B r s := by
    apply FiniteCheck.le_of_locally_le
    intro Λ hΛ hΛΓ
    obtain ⟨n, p, w, Δ, hΔ, hΔΛ, hw, he⟩ := exists_local_standard_row hΛ (hΛΓ.trans hr)
    have hΔΓ := hΔΛ.trans hΛΓ
    have hrep (i : Fin n) : ∃ x : bSet (CollapseCohen.Algebra I), Δ ≤ x ∈ᴮ C.domain ∧ Δ ≤ w i =ᴮ fiber B x :=
      carrier_representative (hw i)
    choose v hv hve using hrep
    have hrn : Δ ≤ r =ᴮ standardCode p (fun i => fiber B (v i)) :=
      bv_trans he (pair_congr bv_refl (pair_congr bv_refl (tupleGraph_congr hve)))
    refine ⟨Δ, hΔ, hΔΛ, le_iSup_of_le (standardCode p v) ?_⟩
    apply le_inf (SignedSaturation.standard_valid C.domain p v hv)
    apply le_iInf; intro x; rw [← _root_.deduction]
    let Θ := Δ ⊓ (x ∈ᴮ C.domain)
    have hΘΓ : Θ ≤ Γ := inf_le_left.trans hΔΓ
    have hvx : ∀ i : Fin (n + 1), Θ ≤ Fin.snoc (α := fun _ => bSet (CollapseCohen.Algebra I)) v x i ∈ᴮ C.domain := by
      intro i; refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa only [Fin.snoc_last] using (show Θ ≤ x ∈ᴮ C.domain from inf_le_right)
      · simpa only [Fin.snoc_castSucc] using (show Θ ≤ v j ∈ᴮ C.domain from inf_le_left.trans (hv j))
    have ht := formula_copy C B p (Fin.snoc (α := fun _ => bSet (CollapseCohen.Algebra I)) v x)
      (hΘΓ.trans hc) (hΘΓ.trans hC) hvx
    rw [fiber_snoc] at ht
    have hx : Θ ≤ x ∈ᴮ C.domain := inf_le_right
    have hfx : Θ ≤ fiber B x ∈ᴮ (arithmeticCopy C B).domain := hx.trans (fiber_mem_carrier C.domain B x)
    have heq : Θ ⊓ ArithmeticRowValues.rowTruth C (standardCode p v) x =
        Θ ⊓ ArithmeticRowValues.rowTruth (arithmeticCopy C B) r (fiber B x) :=
      (standard_truth C p v x (fun i => inf_le_left.trans (hv i)) hx).trans
        (ht.trans ((standard_truth (arithmeticCopy C B) p (fun i => fiber B (v i)) (fiber B x)
          (fun i => (inf_le_left.trans (hv i)).trans (fiber_mem_carrier C.domain B (v i))) hfx).symm.trans
            (ArithmeticCheckSets.restricted_extensional
              (rowTruth_ext_row (arithmeticCopy C B) (fiber B x)) (inf_le_left.trans hrn)).symm))
    exact ArithmeticCheckSets.biimp_of_restricted heq
  exact exists_convert hex (rowPullback_ext C B r)

end Scotts.Cohen.ProductDefinitionCodes
end Mod_Scotts_Cohen_ProductHereditaryRowTransport


