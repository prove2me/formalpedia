-- Prove2me | Definitions.hex_29.hex_97.Def_definable_saturated_scotts_36
-- name    : definable_saturated_scotts_36
-- status  : Definition
-- author  : @kmehltretter82
-- created : 2026-11-30T04:27:39.948679+00:00
-- url     : https://prove2.me/theorems/29976d26-baff-5d1d-904e-2a67a63b6d8d
-- title:
--   Definable saturated arithmetic: forcing and category library (part 36)
-- statement:
--   Part 36 of the Collapse-Cohen forcing, internal saturated ultrapower, and hereditary category-obstruction development proving the relative consistency of CH with a definable saturated arithmetic isomorphism type having no ordinal-definable copy.
--
--   Includes topologically ordered modules: Scotts.Forcing.BooleanArithmeticGuardedCovariance, Scotts.Forcing.InternalDiagonalMap, Scotts.Cohen.HereditaryZF, Scotts.Cohen.EquivariantReading, Scotts.Cohen.ProductReferenceCoordinates, Scotts.Cohen.ProductCategoryReading, Scotts.Cohen.RelativeCosetTreeKernels, Scotts.Cohen.HereditaryArithmeticCertificates, ... (13 modules).
--
--   **Formalization Note.** Ported under Apache-2.0 from Elliot Glazer's `definable-saturated` (commit `e683bba9e758323b43dd1d6206ed2f6fc9510f06`), reusing `Def_definable_saturated_arithmetic` and `Def_CH_Cohen_Library10`.
-- source:
--   https://github.com/elliotglazer/definable-saturated/tree/e683bba9e758323b43dd1d6206ed2f6fc9510f06/Scotts

import Definitions.hex_5a.hex_8d.Def_definable_saturated_arithmetic
import Definitions.hex_da.hex_77.Def_definable_saturated_erdos501
import Definitions.hex_ec.hex_ca.Def_definable_saturated_scotts_35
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

section Mod_Scotts_Forcing_BooleanArithmeticGuardedCovariance
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Arithmetic truth with its genuine tuple-membership guard. This form has
unconditional automorphism covariance even when the tuple or the arithmetic
presentation is only valid below a condition. It is suited to category
predicates obtained from graphs in the hereditary model. -/

namespace Scotts.Forcing.BooleanArithmeticGuardedCovariance

open bSet Lattice BooleanArithmeticTruth BooleanArithmeticAutomorphisms
open BooleanArithmeticCodeCongruence BooleanArithmeticCongruence
open Scotts.Arithmetic.SyntaxTrees
open scoped Flypitch

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

noncomputable def tupleMember (C : Code β) {n : ℕ} (v : Fin n → bSet β) : β :=
  ⨅ i : Fin n, v i ∈ᴮ C.domain

noncomputable def guardedTruth (C : Code β) (p : FormulaTree) {n : ℕ}
    (v : Fin n → bSet β) : β := tupleMember C v ⊓ formulaTruth C p v

theorem tupleMember_covariance (σ : β ≃o β) (C : Code β) {n : ℕ} (v : Fin n → bSet β) :
    σ (tupleMember C v) = tupleMember (mapCode σ C) (fun i => mapName σ (v i)) := by
  simp only [tupleMember, map_iInf, mapCode, mapName_mem]

theorem guardedTruth_covariance (σ : β ≃o β) (C : Code β) (p : FormulaTree)
    {n : ℕ} (v : Fin n → bSet β) :
    σ (guardedTruth C p v) = guardedTruth (mapCode σ C) p (fun i => mapName σ (v i)) := by
  have h := formula_covariance σ C p v (Γ := tupleMember C v) (fun i => iInf_le _ i)
  rw [tupleMember_covariance] at h
  exact h

theorem guardedTruth_equalFields_le (C D : Code β) (p : FormulaTree) {n : ℕ}
    (v : Fin n → bSet β) {Γ : β} (h : EqualFields Γ C D) :
    Γ ⊓ guardedTruth C p v ≤ guardedTruth D p v := by
  have hm : Γ ⊓ guardedTruth C p v ≤ tupleMember D v := by
    apply le_iInf
    intro i
    exact subst_congr_mem_right' (inf_le_left.trans h.domain)
      (inf_le_right.trans (inf_le_left.trans (iInf_le _ i)))
  have he := formula_equalFields C D p v (Γ := Γ ⊓ tupleMember C v)
    ⟨inf_le_left.trans h.domain, inf_le_left.trans h.zero, inf_le_left.trans h.one,
      inf_le_left.trans h.add, inf_le_left.trans h.mul⟩
    (fun i => inf_le_right.trans (iInf_le _ i))
  apply le_inf hm
  change Γ ⊓ (tupleMember C v ⊓ formulaTruth C p v) ≤ _
  rw [← inf_assoc, he]
  exact inf_le_right

theorem guardedTruth_equalFields (C D : Code β) (p : FormulaTree) {n : ℕ}
    (v : Fin n → bSet β) {Γ : β} (h : EqualFields Γ C D) :
    Γ ⊓ guardedTruth C p v = Γ ⊓ guardedTruth D p v := by
  apply le_antisymm
  · exact le_inf inf_le_left (guardedTruth_equalFields_le C D p v h)
  · exact le_inf inf_le_left (guardedTruth_equalFields_le D C p v
      ⟨bv_symm h.domain, bv_symm h.zero, bv_symm h.one, bv_symm h.add, bv_symm h.mul⟩)

theorem guardedTruth_congr (C : Code β) (p : FormulaTree) {n : ℕ}
    (v w : Fin n → bSet β) {Γ : β} (h : ∀ i, Γ ≤ v i =ᴮ w i) :
    Γ ⊓ guardedTruth C p v = Γ ⊓ guardedTruth C p w := by
  have hm : Γ ⊓ tupleMember C v = Γ ⊓ tupleMember C w := by
    apply le_antisymm
    · apply le_inf inf_le_left
      apply le_iInf
      intro i
      exact subst_congr_mem_left' (inf_le_left.trans (h i))
        (inf_le_right.trans (iInf_le _ i))
    · apply le_inf inf_le_left
      apply le_iInf
      intro i
      exact subst_congr_mem_left' (bv_symm (inf_le_left.trans (h i)))
        (inf_le_right.trans (iInf_le _ i))
  exact ArithmeticTermSoundness.restricted_and hm (formula_congr C p v w h)

theorem guardedTruth_eq_below (C : Code β) (p : FormulaTree) {n : ℕ}
    (v : Fin n → bSet β) {Γ : β} (hv : ∀ i, Γ ≤ v i ∈ᴮ C.domain) :
    Γ ⊓ guardedTruth C p v = Γ ⊓ formulaTruth C p v := by
  change Γ ⊓ (tupleMember C v ⊓ formulaTruth C p v) = _
  rw [← inf_assoc, inf_eq_left.mpr (show Γ ≤ tupleMember C v from le_iInf hv)]

theorem guardedTruth_fixed_covariance (σ : β ≃o β) (C : Code β) (p : FormulaTree)
    {n : ℕ} (v w : Fin n → bSet β)
    (hC : EqualFields ⊤ (mapCode σ C) C)
    (hv : ∀ i, (⊤ : β) ≤ mapName σ (v i) =ᴮ w i) :
    guardedTruth C p w = σ (guardedTruth C p v) := by
  have hc := guardedTruth_equalFields (mapCode σ C) C p (fun i => mapName σ (v i)) hC
  have he := guardedTruth_congr C p (fun i => mapName σ (v i)) w hv
  simp only [top_inf_eq] at hc he
  exact he.symm.trans (hc.symm.trans (guardedTruth_covariance σ C p v).symm)

noncomputable def graphQuery (C : Code β) (F : bSet β) (p : FormulaTree)
    {n : ℕ} (v : Fin n → bSet β) (r : bSet β) : β :=
  ⨆ x : bSet β, (pair r x ∈ᴮ F) ⊓ guardedTruth C p (Fin.snoc v x)

theorem graphQuery_ext_real (C : Code β) (F : bSet β) (p : FormulaTree)
    {n : ℕ} (v : Fin n → bSet β) : B_ext (graphQuery C F p v) :=
  B_ext_iSup (h := fun _ => B_ext_inf B_ext_pair_mem_left B_ext_const)

theorem mapName_snoc (σ : β ≃o β) {n : ℕ} (v : Fin n → bSet β) (x : bSet β) :
    (fun i : Fin (n + 1) => mapName σ (Fin.snoc (α := fun _ => bSet β) v x i)) =
      Fin.snoc (fun i => mapName σ (v i)) (mapName σ x) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Fin.snoc_last]
  · simp only [Fin.snoc_castSucc]

theorem graphQuery_covariance (σ : β ≃o β) (C : Code β) (F : bSet β) (p : FormulaTree)
    {n : ℕ} (v : Fin n → bSet β) (r : bSet β) :
    σ (graphQuery C F p v r) =
      graphQuery (mapCode σ C) (mapName σ F) p (fun i => mapName σ (v i)) (mapName σ r) := by
  unfold graphQuery
  rw [map_iSup]
  calc
    _ = ⨆ x : bSet β, (pair (mapName σ r) (mapName σ x) ∈ᴮ mapName σ F) ⊓
        guardedTruth (mapCode σ C) p
          (Fin.snoc (fun i => mapName σ (v i)) (mapName σ x)) := by
      apply iSup_congr
      intro x
      rw [map_inf, ← mapName_mem, Expanded.mapName_pair, guardedTruth_covariance, mapName_snoc]
    _ = _ := (nameEquiv σ).iSup_comp (g := fun x : bSet β =>
      (pair (mapName σ r) x ∈ᴮ mapName σ F) ⊓
        guardedTruth (mapCode σ C) p (Fin.snoc (fun i => mapName σ (v i)) x))

theorem graphQuery_congr (C D : Code β) (F G : bSet β) (p : FormulaTree)
    {n : ℕ} (v w : Fin n → bSet β) (r : bSet β) {Γ : β}
    (hC : EqualFields Γ C D) (hF : Γ ≤ F =ᴮ G) (hv : ∀ i, Γ ≤ v i =ᴮ w i) :
    Γ ⊓ graphQuery C F p v r = Γ ⊓ graphQuery D G p w r := by
  unfold graphQuery
  rw [inf_iSup_eq, inf_iSup_eq]
  apply iSup_congr
  intro x
  have hm : Γ ⊓ (pair r x ∈ᴮ F) = Γ ⊓ (pair r x ∈ᴮ G) :=
    ArithmeticCheckSets.restricted_extensional B_ext_mem_right hF
  have ht := guardedTruth_equalFields C D p (Fin.snoc v x) hC
  have hw := guardedTruth_congr D p (Fin.snoc v x) (Fin.snoc w x) (Γ := Γ) (by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.snoc_last]; exact bv_refl
    · simp only [Fin.snoc_castSucc]; exact hv j)
  exact ArithmeticTermSoundness.restricted_and hm (ht.trans hw)

theorem graphQuery_fixed_covariance (σ : β ≃o β) (C : Code β) (F : bSet β) (p : FormulaTree)
    {n : ℕ} (v : Fin n → bSet β)
    (hC : EqualFields ⊤ (mapCode σ C) C) (hF : (⊤ : β) ≤ mapName σ F =ᴮ F)
    (hv : ∀ i, (⊤ : β) ≤ mapName σ (v i) =ᴮ v i) (r : bSet β) :
    graphQuery C F p v (mapName σ r) = σ (graphQuery C F p v r) := by
  have he := graphQuery_congr (mapCode σ C) C (mapName σ F) F p
    (fun i => mapName σ (v i)) v (mapName σ r) hC hF hv
  simp only [top_inf_eq] at he
  exact he.symm.trans (graphQuery_covariance σ C F p v r).symm

end Scotts.Forcing.BooleanArithmeticGuardedCovariance
end Mod_Scotts_Forcing_BooleanArithmeticGuardedCovariance

section Mod_Scotts_Forcing_InternalDiagonalMap
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! The diagonal elementary embedding as an actual set graph. Its domain and
codomain are the internal omega and the actual quotient domain. -/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.InternalDiagonalMap

open InternalUltrapowerRelations InternalUltrapowerCode InternalUltrapowerTerms
open BooleanArithmeticTruth InternalUltrapowerElementarity BooleanRelations
variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

theorem constantSequence_congr : B_congr (constantSequence (β := β)) := by
  intro x y Γ he
  have hval (b : bSet β) : Γ ⊓ (b =ᴮ x) = Γ ⊓ (b =ᴮ y) :=
    le_antisymm (le_inf inf_le_left (bv_trans inf_le_right (inf_le_left.trans he)))
      (le_inf inf_le_left (bv_trans inf_le_right (bv_symm (inf_le_left.trans he))))
  have hpred (z : bSet β) :
      Γ ⊓ graphPredicate (fun _ b => b =ᴮ x) z = Γ ⊓ graphPredicate (fun _ b => b =ᴮ y) z := by
    simp only [graphPredicate, inf_iSup_eq]
    apply congrArg iSup; funext a
    apply congrArg iSup; funext b
    exact ArithmeticTermSoundness.restricted_and rfl (hval b)
  have hm (z : bSet β) : Γ ⊓ (z ∈ᴮ constantSequence x) = Γ ⊓ (z ∈ᴮ constantSequence y) := by
    rw [constantSequence, constantSequence, graph, graph,
      mem_comprehend_eq _ (graphPredicate_ext _), mem_comprehend_eq _ (graphPredicate_ext _)]
    exact ArithmeticTermSoundness.restricted_and rfl (hpred z)
  apply mem_ext
  · apply le_iInf; intro z; rw [← deduction]; exact (hm z).le.trans inf_le_right
  · apply le_iInf; intro z; rw [← deduction]; exact (hm z).ge.trans inf_le_right

noncomputable def diagonal (U x : bSet β) : bSet β := className U (constantSequence x)

theorem diagonal_congr (U : bSet β) : B_congr (diagonal U) := by
  intro x y Γ he
  exact class_congr U (constantSequence_congr he)

theorem diagonal_mem {U x : bSet β} {Γ : β} (hx : Γ ≤ x ∈ᴮ omega) :
    Γ ≤ diagonal U x ∈ᴮ quotientDomain U := class_mem_quotient (constantSequence_function hx)

theorem diagonal_injective {U x y : bSet β} {Γ : β}
    (hU : Γ ≤ InternalUltrafilter.value U) (hx : Γ ≤ x ∈ᴮ omega) (hy : Γ ≤ y ∈ᴮ omega)
    (he : Γ ≤ diagonal U x =ᴮ diagonal U y) : Γ ≤ x =ᴮ y := by
  have hsource : Γ ⊓ formulaTruth canonical (.equal (.var 0) (.var 1)) ![x, y] = Γ ⊓ (x =ᴮ y) :=
    equality_value hx (fun _ => rfl) (fun _ => rfl)
  have htarget : Γ ⊓ formulaTruth (ultrapower U) (.equal (.var 0) (.var 1))
      (fun i => diagonal U (![x, y] i)) = Γ ⊓ (diagonal U x =ᴮ diagonal U y) :=
    equality_value (diagonal_mem hx) (fun _ => rfl) (fun _ => rfl)
  have hv : ∀ i : Fin 2, Γ ≤ (![x, y] i) ∈ᴮ omega := by intro i; fin_cases i <;> assumption
  exact (((le_inf le_rfl he).trans_eq htarget.symm).trans_eq
    (elementary U (.equal (.var 0) (.var 1)) ![x, y] hU hv)).trans_eq hsource |>.trans inf_le_right

noncomputable def diagonalRelation (U x y : bSet β) : β :=
  (x ∈ᴮ omega) ⊓ (y =ᴮ diagonal U x)

theorem diagonalRelation_ext_left (U y : bSet β) : B_ext (fun x => diagonalRelation U x y) :=
  B_ext_inf B_ext_mem_left (B_ext_term (fun z => y =ᴮ z) (diagonal U) B_ext_bv_eq_right (diagonal_congr U))

theorem diagonalRelation_ext_right (U x : bSet β) : B_ext (diagonalRelation U x) :=
  B_ext_inf B_ext_const B_ext_bv_eq_left

noncomputable def diagonalGraph (U : bSet β) : bSet β :=
  graph omega (quotientDomain U) (diagonalRelation U)

theorem diagonalGraph_function (U : bSet β) :
    (⊤ : β) ≤ is_function omega (quotientDomain U) (diagonalGraph U) := by
  apply graph_is_function _ _ _ (diagonalRelation_ext_left U) (diagonalRelation_ext_right U)
  · intro x
    exact le_iSup_of_le (diagonal U x) (le_inf (diagonal_mem inf_le_right) (le_inf inf_le_right bv_refl))
  · intro x y z
    exact bv_trans (inf_le_right.trans (inf_le_left.trans inf_le_right))
      (bv_symm (inf_le_right.trans (inf_le_right.trans inf_le_right)))

theorem diagonalGraph_inj {U : bSet β} {Γ : β} (hU : Γ ≤ InternalUltrafilter.value U) :
    Γ ≤ is_inj (diagonalGraph U) := by
  apply graph_is_inj _ _ _ (diagonalRelation_ext_left U) (diagonalRelation_ext_right U)
  intro x z y
  exact diagonal_injective (inf_le_left.trans hU)
    (inf_le_right.trans (inf_le_left.trans inf_le_left))
    (inf_le_right.trans (inf_le_right.trans inf_le_left))
    (bv_trans (bv_symm (inf_le_right.trans (inf_le_left.trans inf_le_right)))
      (inf_le_right.trans (inf_le_right.trans inf_le_right)))

theorem diagonalGraph_injection {U : bSet β} {Γ : β} (hU : Γ ≤ InternalUltrafilter.value U) :
    Γ ≤ is_injective_function omega (quotientDomain U) (diagonalGraph U) :=
  le_inf (le_top.trans (diagonalGraph_function U)) (diagonalGraph_inj hU)

theorem diagonalGraph_entry {U x : bSet β} {Γ : β} (hx : Γ ≤ x ∈ᴮ omega) :
    Γ ≤ pair x (diagonal U x) ∈ᴮ diagonalGraph U := by
  rw [diagonalGraph, pair_mem_graph _ _ _ (diagonalRelation_ext_left U) (diagonalRelation_ext_right U)]
  exact le_inf (le_inf hx (diagonal_mem hx)) (le_inf hx bv_refl)

theorem diagonalGraph_value {U x y : bSet β} {Γ : β}
    (hxy : Γ ≤ pair x y ∈ᴮ diagonalGraph U) : Γ ≤ y =ᴮ diagonal U x := by
  rw [diagonalGraph, pair_mem_graph _ _ _ (diagonalRelation_ext_left U) (diagonalRelation_ext_right U)] at hxy
  exact hxy.trans (inf_le_right.trans inf_le_right)

end Scotts.Forcing.InternalDiagonalMap
end Mod_Scotts_Forcing_InternalDiagonalMap

section Mod_Scotts_Cohen_HereditaryZF
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! The actual hereditary ground-real Boolean structure satisfies the explicit
membership-only ZF theory.  Finite parameter closure is supplied by the proved
Cohen support theorem, rather than being an assumption on the class. -/

open Fol bSet Lattice
open scoped Flypitch

namespace Scotts.Cohen.HereditaryZF

set_option backward.isDefEq.respectTransparency false

open Scotts.Forcing GroundRealHereditary HereditaryBooleanModel HereditaryZFBase
open PureBooleanSyntax

variable {I : Type}

noncomputable def insert (a b : Carrier (Algebra I)) : Carrier (Algebra I) :=
  ⟨bSet.insert1 a.val b.val, le_antisymm le_top (hereditary_insert1 _ _ a.property.ge b.property.ge)⟩

theorem mem_insert (a b z : Carrier (Algebra I)) :
    z.val ∈ᴮ (insert a b).val = (z.val =ᴮ a.val) ⊔ (z.val ∈ᴮ b.val) := mem_insert1

theorem truth_pairing : (⊤ : Algebra I) ≤ truth PureZFTheory.pairing Fin.elim0 := by
  simp only [PureZFTheory.pairing, truth, truth_ex, truth_iff, truth_disj,
    Fin.cons_zero, Fin.cons_one]
  apply le_iInf; intro a
  apply le_iInf; intro b
  apply le_iSup_of_le (insert b (insert a HereditaryBooleanModel.empty))
  apply le_iInf; intro z
  change (⊤ : Algebra I) ≤ (z.val ∈ᴮ (insert b (insert a HereditaryBooleanModel.empty)).val ⇔
    (z.val =ᴮ b.val) ⊔ (z.val =ᴮ a.val))
  rw [mem_insert, mem_insert]
  have he : z.val ∈ᴮ (HereditaryBooleanModel.empty : Carrier (Algebra I)).val = ⊥ :=
    le_antisymm (bot_of_mem_empty le_rfl) bot_le
  rw [he, sup_bot_eq]
  simp only [_root_.biimp, ba_imp_self, inf_top_eq, le_top]

noncomputable def omega : Carrier (Algebra I) :=
  ⟨bSet.omega, le_antisymm le_top HereditaryBasicAxioms.omega_hereditary⟩

theorem truth_infinity : (⊤ : Algebra I) ≤ truth PureZFTheory.infinity Fin.elim0 := by
  rw [PureZFTheory.infinity, truth_ex]
  apply le_iSup_of_le omega
  rw [truth_conj]
  apply le_inf
  · rw [truth_ex]
    apply le_iSup_of_le HereditaryBooleanModel.empty
    rw [truth_conj]
    refine le_inf ?_ ?_
    · exact PureFunctionGraphs.omega_inductive.trans inf_le_left
    · simp only [truth_rename, PureZFTheory.isEmpty, truth, truth_neg]
      apply le_iInf; intro z
      exact empty_spec
  · change (⊤ : Algebra I) ≤ ⨅ x : Carrier (Algebra I), imp (x.val ∈ᴮ bSet.omega)
      (truth (Formula.ex ((Formula.mem 0 2).conj (PureZFTheory.insert.rename ![0, 1, 1])))
        (Fin.cons x (Fin.cons omega Fin.elim0)))
    apply le_iInf; intro x
    rw [← _root_.deduction, top_inf_eq, truth_ex]
    apply le_iSup_of_le (insert x x)
    rw [truth_conj]
    refine le_inf ?_ ?_
    · change x.val ∈ᴮ bSet.omega ≤ succ x.val ∈ᴮ bSet.omega
      exact (le_inf (le_top.trans (omega_closed_under_succ.trans (iInf_le _ x.val))) le_rfl).trans
        bv_imp_elim
    · simp only [truth_rename, PureZFTheory.insert, truth, truth_iff, truth_disj]
      apply le_iInf; intro z
      change x.val ∈ᴮ bSet.omega ≤ (z.val ∈ᴮ (insert x x).val ⇔
        (z.val ∈ᴮ x.val) ⊔ (z.val =ᴮ x.val))
      rw [mem_insert, sup_comm (z.val =ᴮ x.val)]
      simp only [_root_.biimp, ba_imp_self, inf_top_eq, le_top]

theorem separation_variables {n} (v : Fin (n + 1) → Carrier (Algebra I))
    (b z : Carrier (Algebra I)) :
    (Fin.cons z (Fin.cons b v)) ∘ PureZFTheory.separationVariables =
      Fin.cons z (fun i => v i.succ) := by
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

theorem unary_truth {n} (p : Formula (n + 1)) (v : Fin n → Carrier (Algebra I))
    (x : Carrier (Algebra I)) :
    truth p (Fin.cons x v) = GroundStructure.realize (HereditaryRelativization.relativize p)
      (.cons x.val (vector (fun i => (v i).val))) := by
  rw [truth_eq_relative, HereditaryRelativization.relativize_realize]
  congr 1
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  exact (vector_nth (fun i => (v i).val) j).symm

theorem truth_separationBody {n} (p : Formula (n + 1)) (v : Fin (n + 1) → Carrier (Algebra I)) :
    (⊤ : Algebra I) ≤ truth (PureZFTheory.separationBody p) v := by
  let params : DVec (bSet (Algebra I)) n := vector (fun i => (v i.succ).val)
  let a := v 0
  let b := separate (HereditaryRelativization.relativize p) params a.val
  have hb : hereditary b = ⊤ := le_antisymm le_top (hereditary_separate _ params a.val
    a.property.ge (fun i => by
      change (⊤ : Algebra I) ≤ hereditary ((vector (fun j => (v j.succ).val)).nth i.val i.isLt)
      rw [vector_nth]
      exact (v i.succ).property.ge))
  let B : Carrier (Algebra I) := ⟨b, hb⟩
  simp only [PureZFTheory.separationBody, truth_ex, truth, truth_iff, truth_conj,
    truth_rename, separation_variables, Fin.cons_zero, Fin.cons_one]
  apply le_iSup_of_le B
  apply le_iInf; intro z
  change (⊤ : Algebra I) ≤ (z.val ∈ᴮ b ⇔ (z.val ∈ᴮ a.val) ⊓
    truth p (Fin.cons z (fun i => v i.succ)))
  rw [unary_truth, separate_mem]
  change (⊤ : Algebra I) ≤ ((z.val ∈ᴮ a.val) ⊓
    GroundStructure.realize (HereditaryRelativization.relativize p) (.cons z.val params) ⇔
    (z.val ∈ᴮ a.val) ⊓ GroundStructure.realize (HereditaryRelativization.relativize p) (.cons z.val params))
  simp only [_root_.biimp, ba_imp_self, inf_top_eq, le_top]

theorem truth_separation {n} (p : Formula (n + 1)) :
    (⊤ : Algebra I) ≤ truth (PureZFTheory.separation p) Fin.elim0 :=
  close_truth _ (truth_separationBody p)

/-- An actual Boolean model of the explicitly stated membership-only ZF
axioms, including every separation and collection instance. -/
theorem models_ZF : (⊤ : Algebra I) ⊩ₜ[model (Algebra I)] PureZFTheory.theory := by
  unfold all_forced_in
  apply le_iInf; intro f
  apply le_iInf; intro hf
  rcases hf with ⟨p, hp, rfl⟩
  rw [sentence_truth]
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq] at hp
  rcases hp with hp | hp
  · rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact truth_empty
    · exact truth_extensionality
    · exact truth_pairing
    · exact truth_union
    · exact truth_powerset
    · exact truth_foundation
    · exact truth_infinity
  · rcases hp with ⟨n, q, rfl⟩ | ⟨n, q, rfl⟩
    · exact truth_separation q
    · exact HereditaryZFCollection.truth_collection q

end Scotts.Cohen.HereditaryZF
end Mod_Scotts_Cohen_HereditaryZF

section Mod_Scotts_Cohen_EquivariantReading
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! The all-generic reading argument uses two semantic properties of its
predicate: extensionality on actual names and covariance under the base
fixer. This formulation permits composition with proved real-name decoding
and Boolean category operations. It asserts no syntactic definability of
those operations. Actual formula covariance is supplied at the end. -/

namespace Scotts.Cohen

open Set bSet Fol Lattice Scotts.Forcing Scotts.Forcing.GroundStructure OpenReading
open scoped Flypitch

variable {I α : Type} [Uncountable I] [NontrivialCompleteBooleanAlgebra α]

theorem equivariant_predicate_transfer
    (j k : CompleteLatticeHom α (Algebra I)) (hk : Function.Injective k)
    (s t : Set I) (hs : s.Countable) (ht : t.Countable)
    (hjs : ∀ a, Supports s (j a).val) (hkt : ∀ a, Supports t (k a).val)
    (E : bSet (Algebra I) → Algebra I) (hE : B_ext E)
    (hcov : ∀ σ : Algebra I ≃o Algebra I,
      (∀ a, j a = k a → σ (k a) = k a) → ∀ r, E (mapName σ r) = σ (E r))
    (x : bSet α) (b : α) (hb : E (homName k x) = k b) :
    E (homName j x) = j b := by
  apply eq_of_dense_local_agreement
  intro Γ hΓ
  obtain ⟨q, σ, hq, hqΓ, hlocal, hcommon⟩ :=
    exists_local_embedding_conjugacy j k hk s t hs ht hjs hkt Γ hΓ
  have hn := mapName_homName_eq_of_local_agreement σ k j q hlocal x
  refine ⟨q, hq, hqΓ, ?_⟩
  calc
    q ⊓ E (homName j x) = q ⊓ E (mapName σ (homName k x)) :=
      (ext_inf_eq_of_eq hE _ _ q hn).symm
    _ = q ⊓ σ (E (homName k x)) := by rw [hcov σ hcommon]
    _ = q ⊓ σ (k b) := by rw [hb]
    _ = q ⊓ j b := hlocal b

omit [Uncountable I] in
theorem equivariant_reference_reading (T : Set I) (s : Set T)
    (ρ : Algebra ℕ ≃o Algebra {i : T // i ∉ s})
    (E : bSet (Algebra I) → Algebra I)
    (hcov : ∀ σ : Algebra I ≃o Algebra I,
      (∀ a : Algebra s, σ (coordinateHom T (coordinateHom s a)) =
        coordinateHom T (coordinateHom s a)) → ∀ r, E (mapName σ r) = σ (E r)) :
    ∃ b : Algebra T, E (homName (coordinateHom T)
      (realName (fun n => complementCohenHom s ρ (coordinateBit n)))) = coordinateHom T b := by
  let x := homName (coordinateHom T) (realName (fun n => complementCohenHom s ρ (coordinateBit n)))
  have hx : Supports T (E x).val := by
    apply supports_of_toggle_fixed
    intro a ha
    have hfixed : mapName (toggleAuto a) x = x := by
      dsimp [x]
      rw [homName_realName]
      exact toggle_realName_fixed (fun n => coordinateProjection_preimage_supported T _) ha
    rw [← hcov (toggleAuto a) (fun b =>
      toggleAuto_eq_of_support (coordinateProjection_preimage_supported T _) ha), hfixed]
  exact ⟨(coordinateFactorIso T).symm ⟨E x, hx⟩,
    (coordinateEmbed_factorIso_symm T ⟨E x, hx⟩).symm⟩

theorem relative_equivariant_reading {J : Type} [Countable J]
    (s : Set J) (ρ : Algebra ℕ ≃o Algebra {i : J // i ∉ s})
    (k : CompleteLatticeHom (Algebra J) (Algebra I)) (hk : Function.Injective k)
    (E : bSet (Algebra I) → Algebra I) (hE : B_ext E)
    (hcov : ∀ σ : Algebra I ≃o Algebra I,
      (∀ a : Algebra s, σ (k (coordinateHom s a)) = k (coordinateHom s a)) →
      ∀ r, E (mapName σ r) = σ (E r))
    (b : Algebra J) (hb : E (homName k
      (realName (fun n => complementCohenHom s ρ (coordinateBit n)))) = k b) :
    ∀ r : bSet (Algebra I), (⊤ : Algebra I) ≤ r ⊆ᴮ omega →
      MeetsBaseDenseNames (k.comp (coordinateHom s)) r →
      E r = ⨆ q, k (coordinateHom s
        (productSection (coordinateHom s) (complementCohenHom s ρ) b q)) ⊓ bitPattern (nameBits r) q := by
  intro r hreal hr
  let l := k.comp (coordinateHom s)
  let j := relativeJointHom s ρ l r hr
  let x := realName (fun n => complementCohenHom s ρ (coordinateBit n))
  obtain ⟨u, hu, hju⟩ := exists_countable_completeHom_range_support j
  obtain ⟨v, hv, hkv⟩ := exists_countable_completeHom_range_support k
  have hcov' : ∀ σ : Algebra I ≃o Algebra I,
      (∀ a, j a = k a → σ (k a) = k a) → ∀ z, E (mapName σ z) = σ (E z) := by
    intro σ hcommon
    apply hcov σ
    intro a
    exact hcommon (coordinateHom s a) (relativeJointHom_base s ρ l r hr a)
  have ht := equivariant_predicate_transfer j k hk u v hu hv hju hkv E hE hcov' x b hb
  have hname : (⊤ : Algebra I) ≤ homName j x =ᴮ r :=
    relativeJointHom_real_name s ρ l r hr hreal
  have he := ext_inf_eq_of_eq hE (homName j x) r ⊤ hname
  simp only [top_inf_eq] at he
  have hresult := he.symm.trans (ht.trans (relativeJointHom_open_reading s ρ l r hr b))
  simpa only [productOpenName, homName_conditionFamilyName, openValue_conditionFamilyName,
    patternValue_eq_bitPattern, l, CompleteLatticeHom.comp_apply] using hresult

theorem exists_equivariant_category_reading (T : Set I) (hT : T.Countable) (s : Set T)
    (ρ : Algebra ℕ ≃o Algebra {i : T // i ∉ s})
    (E : bSet (Algebra I) → Algebra I) (hE : B_ext E)
    (hcov : ∀ σ : Algebra I ≃o Algebra I,
      (∀ a : Algebra s, σ (coordinateHom T (coordinateHom s a)) =
        coordinateHom T (coordinateHom s a)) → ∀ r, E (mapName σ r) = σ (E r)) :
    ∃ d : Condition ℕ → Algebra s, ∀ r : bSet (Algebra I),
      (⊤ : Algebra I) ≤ r ⊆ᴮ omega →
      MeetsBaseDenseNames ((coordinateHom T).comp (coordinateHom s)) r →
      E r = ⨆ q, coordinateHom T (coordinateHom s (d q)) ⊓ bitPattern (nameBits r) q := by
  let : Countable T := hT.to_subtype
  obtain ⟨b, hb⟩ := equivariant_reference_reading T s ρ E hcov
  exact ⟨productSection (coordinateHom s) (complementCohenHom s ρ) b,
    relative_equivariant_reading s ρ (coordinateHom T) (coordinateHom_injective T) E hE hcov b hb⟩

omit [Uncountable I] in
theorem ground_formula_predicate_covariance {n : ℕ}
    (φ : bounded_formula language (n + 1)) (w : DVec (bSet (Algebra I)) n)
    (σ : Algebra I ≃o Algebra I)
    (hw : ∀ i : Fin n, (⊤ : Algebra I) ≤ mapName σ (w.nth i.val i.isLt) =ᴮ w.nth i.val i.isLt)
    (r : bSet (Algebra I)) : realize φ (.cons (mapName σ r) w) = σ (realize φ (.cons r w)) := by
  rw [← realize_covariance]
  have he := realize_congr_below φ (DVec.map (mapName σ) (.cons r w))
    (.cons (mapName σ r) w) ⊤ (fun i => by
      refine Fin.cases ?_ (fun j => ?_) i
      · exact bv_refl
      · change (⊤ : Algebra I) ≤ (DVec.map (mapName σ) w).nth j.val j.isLt =ᴮ w.nth j.val j.isLt
        rw [DVec.map_nth]
        exact hw j)
  simpa only [top_inf_eq] using he.symm

end Scotts.Cohen
end Mod_Scotts_Cohen_EquivariantReading

section Mod_Scotts_Cohen_ProductReferenceCoordinates
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# The actual coordinate presentation of a reference real

Inside any factor containing the reference coordinates, the complement of
the retained coordinates is explicitly equivalent to omega. The resulting
Boolean presentation gives exactly the reference real. Fixing the retained
product base fixes every old supported value disjoint from those reference
coordinates. Local reference readings are obtained by coefficient localization.
-/

namespace Scotts.Cohen.ProductReferenceCoordinates

set_option backward.isDefEq.respectTransparency false

open Set bSet Fol Flypitch Flypitch.RegularOpens Scotts.Forcing
open ProductAlgebra ProductRelativeAutomorphisms ProductCoordinateFactors
open ProductAllGenericTruth GroundStructure OpenReading
open scoped Flypitch

variable {I : Type}

def retained (S : Set I) (e : ℕ ↪ I) : Set S := {i | i.val ∉ Set.range e}

noncomputable def complementEquiv (S : Set I) (e : ℕ ↪ I) (hE : Set.range e ⊆ S) :
    ℕ ≃ {i : S // i ∉ retained S e} :=
  Equiv.ofBijective (fun n => ⟨⟨e n, hE (Set.mem_range_self n)⟩,
    fun h => h (Set.mem_range_self n)⟩) (by
    constructor
    · intro m n h
      exact e.injective (congrArg (fun z => z.val.val) h)
    · rintro ⟨i, hi⟩
      have hir : i.val ∈ Set.range e := by
        change ¬ (i.val ∉ Set.range e) at hi
        exact not_not.mp hi
      obtain ⟨n, hn⟩ := hir
      refine ⟨n, ?_⟩
      apply Subtype.ext
      exact Subtype.ext hn)

noncomputable def complementIso (S : Set I) (e : ℕ ↪ I) (hE : Set.range e ⊆ S) :
    Scotts.Cohen.Algebra ℕ ≃o Scotts.Cohen.Algebra {i : S // i ∉ retained S e} :=
  cohenReindex (complementEquiv S e hE)

variable {X : Type} [TopologicalSpace X] [Nonempty X]

omit [Nonempty X] in
theorem reference_bit (S : Set I) (e : ℕ ↪ I) (hE : Set.range e ⊆ S) (n : ℕ) :
    embedding (X := X) S
      (realHom (retained S e) (complementIso S e hE) (coordinateBit n)) =
      rightHom (coordinateBit (e n)) := by
  change embedding S (rightHom (coordinateHom (retained S e)ᶜ
    (cohenReindex (complementEquiv S e hE) (coordinateBit n)))) = _
  rw [embedding_rightHom, cohenReindex_bit, coordinateHom_coordinateBit,
    coordinateHom_coordinateBit]
  rfl

theorem reference_name (S : Set I) (e : ℕ ↪ I) (hE : Set.range e ⊆ S) :
    homName (embedding (X := X) S)
      (realName (fun n => realHom (retained S e) (complementIso S e hE) (coordinateBit n))) =
      realName (fun n => rightHom (coordinateBit (e n))) := by
  rw [homName_realName]
  simp only [reference_bit]

/-- The reference real is genuinely generic over its retained product base,
including all dense-family names involving the left factor. -/
theorem reference_generic (S : Set I) (e : ℕ ↪ I) (hE : Set.range e ⊆ S) :
    MeetsBaseDenseNames (baseHom (X := X) S (retained S e))
      (realName (fun n => rightHom (coordinateBit (e n)))) := by
  have h := product_real_meets_base_dense_names (embedding (X := X) (retained S e))
    (realHom (X := X) (retained S e) (complementIso S e hE))
    (ProductFreshGenerics.rectanglePresentation (X := X) (retained S e) (complementIso S e hE))
    (embedding (X := X) S)
  simpa only [reference_bit, baseHom] using h

/-- Every old supported right value belongs to the fixed part of the
retained base. This concerns the entire completed factor, not just its bits. -/
theorem fixes_old_factor {T S : Set I} (hTS : T ⊆ S) (e : ℕ ↪ I)
    (he : ∀ n, e n ∉ T) (σ : leftFixer X (Set I))
    (hσ : ∀ a : ProductAlgebra.Algebra X (Set (retained S e)),
      σ.val (baseHom S (retained S e) a) = baseHom S (retained S e) a)
    (b : coordinateFactor T) : σ.val (rightHom b.val) = rightHom b.val := by
  have hbits (i : I) (hi : i ∈ T) :
      σ.val (rightHom (coordinateBit i)) = rightHom (coordinateBit i) := by
    have hir : i ∉ Set.range e := by
      rintro ⟨n, rfl⟩
      exact he n hi
    let z : retained S e := ⟨⟨i, hTS hi⟩, hir⟩
    have hz := hσ (rightHom (coordinateBit z))
    simpa only [baseHom, CompleteLatticeHom.comp_apply, embedding_rightHom,
      coordinateHom_coordinateBit] using hz
  have hb := RelativeCoordinateLimits.cut_eq_on_coordinateFactor_of_bits
    ((CompleteLatticeHom.OrderIso.toCompleteLatticeHom σ.val).comp rightHom)
    (rightHom (X := X)) ⊤ T (fun i hi => by
      change ⊤ ⊓ σ.val (rightHom (coordinateBit i)) = ⊤ ⊓ rightHom (coordinateBit i)
      simpa only [top_inf_eq] using hbits i hi) b
  change ⊤ ⊓ σ.val (rightHom b.val) = ⊤ ⊓ rightHom b.val at hb
  simpa only [top_inf_eq] using hb

/-- The source, its complementary Cohen presentation, and its reference
truth reading are all constructed. Only the old coordinate support and the
reference embedding are inputs. -/
theorem exists_local_reference_presentation {D : Set (RegularOpens X)} (hD : DenseOmegaClosed D)
    (T : Set I) (hT : T.Countable) (e : ℕ ↪ I)
    {n : ℕ} (φ : bounded_formula language (n + 1))
    (w : DVec (bSet (ProductAlgebra.Algebra X (Set I))) n)
    (a : RegularOpens X) (ha : ⊥ < a) :
    ∃ d : RegularOpens X, d ∈ D ∧ ⊥ < d ∧ d ≤ a ∧
      ∃ S : Set I, S.Countable ∧ T ⊆ S ∧ ∃ hE : Set.range e ⊆ S,
        ∃ b : ProductAlgebra.Algebra X (Set S),
          leftHom d ⊓ realize φ (.cons (homName (embedding S)
            (realName (fun m => realHom (retained S e) (complementIso S e hE)
              (coordinateBit m)))) w) = leftHom d ⊓ embedding S b := by
  let r : bSet (ProductAlgebra.Algebra X (Set I)) :=
    realName (fun m => rightHom (coordinateBit (e m)))
  obtain ⟨d, hdD, hd, hda, S, hS, hTS, b, hb⟩ := exists_local_reference_factor hD
    (realize φ (.cons r w)) (T ∪ Set.range e) (hT.union (Set.countable_range e)) a ha
  let hE : Set.range e ⊆ S := Set.subset_union_right.trans hTS
  refine ⟨d, hdD, hd, hda, S, hS, Set.subset_union_left.trans hTS, hE, b, ?_⟩
  rw [reference_name]
  exact hb

end Scotts.Cohen.ProductReferenceCoordinates
end Mod_Scotts_Cohen_ProductReferenceCoordinates

section Mod_Scotts_Cohen_ProductCategoryReading
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Computing product nullity from a conditional open reading

The reading is tested at every actual real generic over the enlarged product
base. Its truth equality may hold only below an arbitrary product condition.
Positive rectangles and fresh coordinates compute the nullity value on that
same condition. No chain condition or closure of the left factor is required.
-/

namespace Scotts.Cohen.ProductCategoryIdeal

set_option backward.isDefEq.respectTransparency false

open Set bSet Lattice Flypitch Flypitch.RegularOpens Scotts.Forcing
open ProductAlgebra ProductCoordinateFactors OpenReading
open scoped Flypitch

variable {I X : Type} [TopologicalSpace X] [Nonempty X] [Uncountable I]

/-- An actual enlarged-base reading computes nullity below the original
condition, even when neither the predicate nor that condition has a global
native countable right support. -/
theorem nullValue_eq_compl_of_reading_below (S : Set I) (hS : S.Countable)
    (E : bSet (ProductAlgebra.Algebra X (Set I)) → ProductAlgebra.Algebra X (Set I))
    (hE : B_ext E) (d : Condition ℕ → ProductAlgebra.Algebra X (Set S))
    (Δ : ProductAlgebra.Algebra X (Set I))
    (hread : ∀ r : bSet (ProductAlgebra.Algebra X (Set I)),
      (⊤ : ProductAlgebra.Algebra X (Set I)) ≤ r ⊆ᴮ omega →
      MeetsBaseDenseNames (embedding S) r →
      Δ ⊓ E r = Δ ⊓ ⨆ q, embedding S (d q) ⊓ bitPattern (nameBits r) q) :
    Δ ⊓ nullValue E = Δ ⊓ (⨆ q, embedding S (d q))ᶜ := by
  classical
  let A : ProductAlgebra.Algebra X (Set I) := ⨆ q, embedding S (d q)
  apply le_antisymm
  · apply le_inf inf_le_left
    rw [nullValue, inf_iSup_eq]
    apply iSup_le
    intro T
    apply le_compl_iff_disjoint_right.mpr
    apply disjoint_iff_inf_le.mpr
    rw [inf_iSup_eq]
    apply iSup_le
    intro q
    by_contra hz
    let Γ := (Δ ⊓ nullOverValue (embedding (X := X) T.val) E) ⊓ embedding S (d q)
    have hΓ : ⊥ < Γ := bot_lt_iff_ne_bot.mpr (fun h => hz h.le)
    obtain ⟨a, b, ha, hb, hab⟩ := exists_positive_rectangle_below Γ hΓ
    obtain ⟨U, hU, hbU⟩ := exists_countable_support b
    obtain ⟨e, he, _, _⟩ := exists_fresh_coordinateReal ((S ∪ T.val) ∪ U)
      ((hS.union T.property).union hU)
    let r : bSet (ProductAlgebra.Algebra X (Set I)) :=
      realName (fun n => rightHom (coordinateBit (e n)))
    have hr : (⊤ : ProductAlgebra.Algebra X (Set I)) ≤ r ⊆ᴮ omega := realName_subset_omega _
    have hgs : MeetsBaseDenseNames (embedding (X := X) S) r :=
      ProductFreshGenerics.fresh_real_meets_base_dense_names S e
        (fun n hn => he n (Or.inl (Or.inl hn)))
    have hgt : (⊤ : ProductAlgebra.Algebra X (Set I)) ≤
        baseGenericValue (embedding T.val) r :=
      (baseGenericValue_top_iff _ _).mpr
        (ProductFreshGenerics.fresh_real_meets_base_dense_names T.val e
          (fun n hn => he n (Or.inl (Or.inr hn))))
    have havoid : nullOverValue (embedding (X := X) T.val) E ≤ (E r)ᶜ :=
      (le_inf le_rfl (le_top.trans (le_inf hr hgt))).trans
        ((le_nullOverValue_iff (embedding (X := X) T.val) E
          (nullOverValue (embedding (X := X) T.val) E)).mp le_rfl r)
    have hpat : bitPattern (nameBits r) q = rightHom (X := X) (coordinateRealHom e q.value) := by
      rw [← patternValue_eq_bitPattern]
      exact patternValue_of_hom_bits (rightHom.comp (coordinateRealHom e)) r
        (fun n => by simp only [r, nameBits_realName, CompleteLatticeHom.comp_apply,
          coordinateRealHom_coordinateBit]) q
    have hqpos : ⊥ < coordinateRealHom e q.value := by
      apply bot_lt_iff_ne_bot.mpr
      intro h
      exact (ne_of_gt q.value_pos) ((coordinateRealHom_injective e)
        (h.trans (map_bot (coordinateRealHom e)).symm))
    have hdisj : Disjoint U (Set.range e) := by
      apply Set.disjoint_left.mpr
      rintro i hi ⟨n, rfl⟩
      exact he n (Or.inr hi)
    have hright : ⊥ < b ⊓ coordinateRealHom e q.value :=
      supported_inf_pos hdisj hbU (coordinateProjection_preimage_supported _ _) hb hqpos
    let Z := rectangle a (b ⊓ coordinateRealHom e q.value)
    have hZ : ⊥ < Z := (rectangle_pos_iff _ _).mpr ⟨ha, hright⟩
    have hZΓ : Z ≤ Γ :=
      (le_inf inf_le_left (inf_le_right.trans
        (OrderHomClass.monotone rightHom inf_le_left))).trans hab
    have hZpat : Z ≤ bitPattern (nameBits r) q := by
      rw [hpat]
      exact inf_le_right.trans (OrderHomClass.monotone rightHom inf_le_right)
    have hinside : Z ≤ E r := by
      have hcut : Z ≤ Δ ⊓ ⨆ p, embedding S (d p) ⊓ bitPattern (nameBits r) p :=
        le_inf (hZΓ.trans (inf_le_left.trans inf_le_left))
          (le_iSup_of_le q (le_inf (hZΓ.trans inf_le_right) hZpat))
      rw [← hread r hr hgs] at hcut
      exact hcut.trans inf_le_right
    exact not_le_of_gt hZ ((le_inf hinside
      (hZΓ.trans (inf_le_left.trans (inf_le_right.trans havoid)))).trans_eq inf_compl_eq_bot)
  · apply le_inf inf_le_left
    apply le_trans ?_ (nullOverValue_le_nullValue S hS E)
    obtain ⟨e, _, hg₀⟩ := ProductFreshGenerics.exists_fresh_real (X := X) S hS
    apply le_nullOverValue_of_top_tests (embedding S) E hE
      (realName (fun n => rightHom (coordinateBit (e n)))) (realName_subset_omega _) hg₀
    intro r hr hg
    apply le_compl_iff_disjoint_right.mpr
    apply disjoint_iff_inf_le.mpr
    have hcoeff : (Δ ⊓ Aᶜ) ⊓ E r ≤ A := by
      have hh : (Δ ⊓ Aᶜ) ⊓ E r ≤
          Δ ⊓ ⨆ q, embedding S (d q) ⊓ bitPattern (nameBits r) q :=
        (le_inf (inf_le_left.trans inf_le_left) inf_le_right).trans_eq (hread r hr hg)
      apply hh.trans
      apply inf_le_right.trans
      exact iSup_le fun q => inf_le_left.trans (le_iSup (fun q => embedding S (d q)) q)
    exact (le_inf hcoeff (inf_le_left.trans inf_le_right)).trans_eq inf_compl_eq_bot

theorem nullValue_eq_compl_of_reading (S : Set I) (hS : S.Countable)
    (E : bSet (ProductAlgebra.Algebra X (Set I)) → ProductAlgebra.Algebra X (Set I))
    (hE : B_ext E) (d : Condition ℕ → ProductAlgebra.Algebra X (Set S))
    (hread : ∀ r : bSet (ProductAlgebra.Algebra X (Set I)),
      (⊤ : ProductAlgebra.Algebra X (Set I)) ≤ r ⊆ᴮ omega →
      MeetsBaseDenseNames (embedding S) r →
      E r = ⨆ q, embedding S (d q) ⊓ bitPattern (nameBits r) q) :
    nullValue E = (⨆ q, embedding S (d q))ᶜ := by
  simpa only [top_inf_eq] using
    nullValue_eq_compl_of_reading_below S hS E hE d ⊤
      (fun r hr hg => by simpa only [top_inf_eq] using hread r hr hg)

end Scotts.Cohen.ProductCategoryIdeal
end Mod_Scotts_Cohen_ProductCategoryReading

section Mod_Scotts_Cohen_RelativeCosetTreeKernels
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Total kernels for a relative coset-tree split

On the predecessor's valid region the kernel chooses a shared local split.
On its complement it still extends the predecessor map, captures the task,
and chooses fresh rows. This keeps the algebraic recursion total without
asserting semantic certificates on invalid input regions.
-/

open bSet collapse_algebra
open scoped Flypitch

namespace Scotts.Cohen.RelativeCosetTree

open Scotts.Forcing ProductRelativeOrbit RelativeConjugacyKernels
open CollapsedRequirementSchedule

variable {I T : Type} {K : Type*}

local instance cosetTreeKernelsTopology : TopologicalSpace (CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals) :=
  Flypitch.collapseSpace CollapseCohen.GroundOmegaOne CollapseCohen.GroundReals

noncomputable def nodeValidity (F : T → RelativeGroup I)
    (name : bSet (CollapseCohen.Algebra I)) (n : NodeData I T) : 𝔹_collapse.{0} :=
  CatalogueWitnessKernels.localValue (fun d n => Certified F name n d) n

theorem Certified.le_nodeValidity {F : T → RelativeGroup I}
    {name : bSet (CollapseCohen.Algebra I)} {n : NodeData I T} {d : 𝔹_collapse.{0}}
    (hn : Certified F name n d) : d ≤ nodeValidity F name n :=
  le_iSup_of_le ⟨d, hn⟩ le_rfl

theorem nodeValidity_le_inside (F : T → RelativeGroup I)
    (name : bSet (CollapseCohen.Algebra I)) (n : NodeData I T) :
    nodeValidity F name n ≤
      orbitEq (CollapseCohen.collapseEmbedding I) name (F (n.edge false)) 1 := by
  apply iSup_le
  intro d
  exact d.property.2.1

theorem nodeValidity_le_outside_compl (F : T → RelativeGroup I)
    (name : bSet (CollapseCohen.Algebra I)) (n : NodeData I T) :
    nodeValidity F name n ≤
      (orbitEq (CollapseCohen.collapseEmbedding I) name (F (n.edge true)) 1)ᶜ := by
  apply iSup_le
  intro d
  exact (disjoint_iff.mpr d.property.2.2).le_compl_right

theorem nodeValidity_le_pair (F : T → RelativeGroup I)
    (name : bSet (CollapseCohen.Algebra I)) (n : NodeData I T) (ε : Bool) :
    nodeValidity F name n ≤
      validityValue (fun _ : Unit => F (n.edge ε)) (fun _ : Unit => F n.target) n.map := by
  apply iSup_le
  intro d
  exact (d.property.1 ε).le_validity

def Resolution (F : T → RelativeGroup I) (name : bSet (CollapseCohen.Algebra I))
    (a : 𝔹_collapse.{0}) (src tgt : K → T) (p : CoordinatePartialAuto I)
    (x : I) (d : 𝔹_collapse.{0}) (n : NodeData I T) : Prop :=
  Algebraic p src tgt x n ∧
    (d ≤ (a ⊓ validityValue (fun k => F (src k)) (fun k => F (tgt k)) p)ᶜ ∨
      Good (fun k => F (src k)) (fun k => F (tgt k)) n.map d ∧ Certified F name n d)

theorem Resolution.restrict {F : T → RelativeGroup I}
    {name : bSet (CollapseCohen.Algebra I)} {a d e : 𝔹_collapse.{0}}
    {src tgt : K → T} {p : CoordinatePartialAuto I} {x : I} {n : NodeData I T}
    (hn : Resolution F name a src tgt p x d n) (hed : e ≤ d) :
    Resolution F name a src tgt p x e n :=
  ⟨hn.1, hn.2.elim (fun hc => Or.inl (hed.trans hc))
    (fun hg => Or.inr ⟨hg.1.restrict hed, hg.2.restrict hed⟩)⟩

variable [Uncountable I] [Countable K]
  (hI : Cardinal.mk I ≤ Cardinal.continuum)
  (F : T → RelativeGroup I) (hF : IsLocallyGenericFamily F)
  (name : bSet (CollapseCohen.Algebra I)) (a : 𝔹_collapse.{0})
  (hinside : ∀ s : Set T, s.Countable → ∃ i, i ∉ s ∧
    a ≤ orbitEq (CollapseCohen.collapseEmbedding I) name (F i) 1)
  (houtside : ∀ C : SmallFactor I, ∀ r : C.val ≃o C.val,
    ∀ s : Set T, s.Countable → ∃ i, i ∉ s ∧
      a ⊓ orbitEq (CollapseCohen.collapseEmbedding I) name (F i) 1 = ⊥ ∧
      ∀ b : C.val, (F i).val (CollapseCohen.cohenEmbedding I b.val) =
        CollapseCohen.cohenEmbedding I (r b).val)
  (src tgt : K → T) (hsrc : Function.Injective src) (htgt : Function.Injective tgt)
  (p : CoordinatePartialAuto I) (x : I)

include hI hF hinside houtside hsrc htgt in
theorem exists_local_resolution (c : 𝔹_collapse.{0}) (hc : ⊥ < c) :
    ∃ (n : NodeData I T) (d : 𝔹_collapse.{0}),
      ⊥ < d ∧ d ≤ c ∧ Resolution F name a src tgt p x d n := by
  classical
  let V := a ⊓ validityValue (fun k => F (src k)) (fun k => F (tgt k)) p
  by_cases hv : ⊥ < c ⊓ V
  · obtain ⟨d, hd, hdcV, hp⟩ := refine_validity
      (fun k => F (src k)) (fun k => F (tgt k)) p hv
        (inf_le_right.trans inf_le_right)
    have hda : d ≤ a := hdcV.trans (inf_le_right.trans inf_le_left)
    obtain ⟨e, he, hed, q, edge, target, hqp, hxq, hgood, hnew, hfresh, ht, hin, hout⟩ :=
      RelativeCosetTreeSplit.exists_split hI F hF name a hinside houtside
        src tgt hsrc htgt p d hd hda hp x
    exact ⟨⟨q, edge, target⟩, e, he, hed.trans (hdcV.trans inf_le_left),
      ⟨hqp, hxq, hfresh, ht⟩, Or.inr ⟨hgood, hnew, hin, hout⟩⟩
  · have hz : c ⊓ V = ⊥ := not_bot_lt_iff.mp hv
    have hcomp : c ≤ Vᶜ := (disjoint_iff.mpr hz).le_compl_right
    obtain ⟨n, hn⟩ := exists_algebraic
      (fun s hs => let ⟨i, hi, _⟩ := hinside s hs; ⟨i, hi⟩) p src tgt x
    exact ⟨n, c, hc, le_rfl, hn, Or.inl hcomp⟩

variable (hT : Cardinal.mk T ≤ Cardinal.continuum)

noncomputable def kernel : bSet 𝔹_collapse.{0} :=
  CatalogueWitnessKernels.localWitnessName (nodeBound hI hT)
    (Resolution F name a src tgt p x)
    (exists_local_resolution hI F hF name a hinside houtside src tgt hsrc htgt p x)

theorem kernel_mem : (⊤ : 𝔹_collapse.{0}) ≤
    kernel hI F hF name a hinside houtside src tgt hsrc htgt p x hT ∈ᴮ
      check (catalogue (nodeBound hI hT)) :=
  CatalogueWitnessKernels.localWitnessName_mem _ _ _

theorem kernel_local_resolution (n : NodeData I T)
    {c : 𝔹_collapse.{0}} (hc : ⊥ < c)
    (hn : c ≤ kernel hI F hF name a hinside houtside src tgt hsrc htgt p x hT =ᴮ
      check (code (nodeBound hI hT) n)) :
    ∃ d : 𝔹_collapse.{0}, ⊥ < d ∧ d ≤ c ∧ Resolution F name a src tgt p x d n :=
  CatalogueWitnessKernels.localWitnessName_refine _ _ _
    (fun _ _ _ hed _ hr => hr.restrict hed) n hc hn

theorem kernel_properties (n : NodeData I T)
    {c : 𝔹_collapse.{0}} (hc : ⊥ < c)
    (hn : c ≤ kernel hI F hF name a hinside houtside src tgt hsrc htgt p x hT =ᴮ
      check (code (nodeBound hI hT) n)) : Algebraic p src tgt x n := by
  obtain ⟨_, _, _, hr⟩ :=
    kernel_local_resolution hI F hF name a hinside houtside src tgt hsrc htgt p x hT n hc hn
  exact hr.1

theorem kernel_invariant_cover : (⊤ : 𝔹_collapse.{0}) ≤
    ⨆ n : {n : NodeData I T // Algebraic p src tgt x n},
      kernel hI F hF name a hinside houtside src tgt hsrc htgt p x hT =ᴮ
        check (code (nodeBound hI hT) n.val) :=
  CatalogueWitnessKernels.localWitnessName_property _ _ _ _ (fun _ _ hr => hr.1)

theorem kernel_local_good (n : NodeData I T)
    {c : 𝔹_collapse.{0}} (hc : ⊥ < c)
    (hn : c ≤ kernel hI F hF name a hinside houtside src tgt hsrc htgt p x hT =ᴮ
      check (code (nodeBound hI hT) n))
    (hvalid : c ≤ a ⊓ validityValue (fun k => F (src k)) (fun k => F (tgt k)) p) :
    ∃ d : 𝔹_collapse.{0}, ⊥ < d ∧ d ≤ c ∧
      Good (fun k => F (src k)) (fun k => F (tgt k)) n.map d ∧ Certified F name n d := by
  obtain ⟨d, hd, hdc, hr⟩ :=
    kernel_local_resolution hI F hF name a hinside houtside src tgt hsrc htgt p x hT n hc hn
  rcases hr.2 with hcomp | hgood
  · have hz : d ≤ ⊥ := bv_absurd _ (hdc.trans hvalid) hcomp
    exact ((not_lt_of_ge hz) hd).elim
  · exact ⟨d, hd, hdc, hgood⟩

theorem kernel_label_validity (n : NodeData I T) :
    (a ⊓ validityValue (fun k => F (src k)) (fun k => F (tgt k)) p) ⊓
      (kernel hI F hF name a hinside houtside src tgt hsrc htgt p x hT =ᴮ
        check (code (nodeBound hI hT) n)) ≤
      validityValue (fun k => F (src k)) (fun k => F (tgt k)) n.map ⊓ nodeValidity F name n := by
  apply FiniteCheck.le_of_locally_le
  intro c hc hle
  obtain ⟨d, hd, hdc, hgood, hcert⟩ :=
    kernel_local_good hI F hF name a hinside houtside src tgt hsrc htgt p x hT n hc
      (hle.trans inf_le_right) (hle.trans inf_le_left)
  exact ⟨d, hd, hdc, le_inf hgood.le_validity hcert.le_nodeValidity⟩

end Scotts.Cohen.RelativeCosetTree
end Mod_Scotts_Cohen_RelativeCosetTreeKernels

section Mod_Scotts_Cohen_HereditaryArithmeticCertificates
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! The concrete general arithmetic certificates are hereditary whenever their
five presentation fields are hereditary. Relative definability follows from
proved local automorphism covariance and countable support; every member is an
actual finite tuple of hereditary objects. -/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Cohen.HereditaryArithmeticCertificates

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open Scotts.Forcing GroundRealHereditary BooleanArithmeticTruth
open BooleanArithmeticCertificateAutomorphisms
open ArithmeticTermCertificates ArithmeticFormulaCertificates ArithmeticCheckSets
open AssignmentLocalization

variable {I : Type}

def fields (C : Code (Algebra I)) : Fin 5 → bSet (Algebra I) :=
  ![C.domain, C.zero, C.one, C.add, C.mul]

theorem term_definable (C : Code (Algebra I)) {Γ : Algebra I}
    (h : ∀ i, Γ ≤ definable (fields C i)) :
    Γ ≤ definable (BooleanArithmeticTermCandidate.certificate C) := by
  apply definable_of_countable_parameters (fields C) _ h
  intro σ hΓ hs
  exact term_fixed σ C hΓ ⟨hs 0, hs 1, hs 2, hs 3, hs 4⟩

theorem formula_definable (C : Code (Algebra I)) {Γ : Algebra I}
    (h : ∀ i, Γ ≤ definable (fields C i)) :
    Γ ≤ definable (BooleanArithmeticFormulaCandidate.certificate C) := by
  apply definable_of_countable_parameters (fields C) _ h
  intro σ hΓ hs
  exact formula_fixed σ C hΓ ⟨hs 0, hs 1, hs 2, hs 3, hs 4⟩

theorem term_members (C : Code (Algebra I)) {Γ : Algebra I}
    (hD : Γ ≤ hereditary C.domain) :
    Γ ≤ HereditaryPredicates.allValue hereditary (BooleanArithmeticTermCandidate.certificate C) := by
  change Γ ≤ ⨅ z : bSet (Algebra I), imp
    (z ∈ᴮ BooleanArithmeticTermCandidate.certificate C) (hereditary z)
  rw [← bounded_forall (h_congr := hereditary_ext)]
  change Γ ≤ ⨅ e : BooleanArithmeticTermCandidate.Entry C, imp
    ((((⨅ i : Fin e.length, C.domain.bval (e.values i)) ⊓ C.domain.bval e.result)) ⊓
      termValue C e.term (fun i => C.domain.func (e.values i)) (C.domain.func e.result))
    (hereditary (pair (termName e.term) (pair (check (domainP e.length))
      (pair (tupleGraph (fun i => C.domain.func (e.values i))) (C.domain.func e.result)))))
  apply le_iInf; intro e; rw [← _root_.deduction]
  have hv (i : Fin e.length) : Γ ⊓
      (((⨅ i : Fin e.length, C.domain.bval (e.values i)) ⊓ C.domain.bval e.result) ⊓
        termValue C e.term (fun i => C.domain.func (e.values i)) (C.domain.func e.result)) ≤
        hereditary (C.domain.func (e.values i)) :=
    (le_inf (inf_le_left.trans hD)
      ((inf_le_right.trans (inf_le_left.trans (inf_le_left.trans (iInf_le _ i)))).trans
        (mem_mk' C.domain (e.values i)))).trans (hereditary_transitive _ _)
  have hz : Γ ⊓
      (((⨅ i : Fin e.length, C.domain.bval (e.values i)) ⊓ C.domain.bval e.result) ⊓
        termValue C e.term (fun i => C.domain.func (e.values i)) (C.domain.func e.result)) ≤
        hereditary (C.domain.func e.result) := (le_inf (inf_le_left.trans hD)
    ((inf_le_right.trans (inf_le_left.trans inf_le_right)).trans (mem_mk' C.domain e.result))).trans
      (hereditary_transitive _ _)
  have ht : (⊤ : Algebra I) ≤ hereditary (termName e.term) :=
    (le_inf (bv_symm (termName_code e.term))
      (check_hereditary e.term.code.out).ge).trans (hereditary_ext _ _)
  exact hereditary_pair _ _ (le_top.trans ht)
    (hereditary_pair _ _ (le_top.trans (check_hereditary (domainP e.length)).ge)
      (hereditary_pair _ _ (HereditaryDefinitionCodes.tuple_hereditary _ hv) hz))

theorem formula_members (C : Code (Algebra I)) {Γ : Algebra I}
    (hD : Γ ≤ hereditary C.domain) :
    Γ ≤ HereditaryPredicates.allValue hereditary (BooleanArithmeticFormulaCandidate.certificate C) := by
  change Γ ≤ ⨅ z : bSet (Algebra I), imp
    (z ∈ᴮ BooleanArithmeticFormulaCandidate.certificate C) (hereditary z)
  rw [← bounded_forall (h_congr := hereditary_ext)]
  change Γ ≤ ⨅ e : (Σ n : ℕ, Scotts.Arithmetic.SyntaxTrees.FormulaTree × (Fin n → C.domain.type)),
    imp ((⨅ i : Fin e.1, C.domain.bval (e.2.2 i)) ⊓
      formulaTruth C e.2.1 (fun i => C.domain.func (e.2.2 i)))
      (hereditary (pair (formulaName e.2.1) (pair (check (domainP e.1))
        (tupleGraph (fun i => C.domain.func (e.2.2 i))))))
  apply le_iInf; intro e; rw [← _root_.deduction]
  have hv (i : Fin e.1) : Γ ⊓
      ((⨅ i : Fin e.1, C.domain.bval (e.2.2 i)) ⊓ formulaTruth C e.2.1
        (fun i => C.domain.func (e.2.2 i))) ≤ hereditary (C.domain.func (e.2.2 i)) :=
    (le_inf (inf_le_left.trans hD)
      ((inf_le_right.trans (inf_le_left.trans (iInf_le _ i))).trans
        (mem_mk' C.domain (e.2.2 i)))).trans (hereditary_transitive _ _)
  have ht : (⊤ : Algebra I) ≤ hereditary (formulaName e.2.1) :=
    (le_inf (bv_symm (formulaName_code e.2.1))
      (check_hereditary e.2.1.code.out).ge).trans (hereditary_ext _ _)
  exact hereditary_pair _ _ (le_top.trans ht)
    (hereditary_pair _ _ (le_top.trans (check_hereditary (domainP e.1)).ge)
      (HereditaryDefinitionCodes.tuple_hereditary _ hv))

theorem term_hereditary (C : Code (Algebra I)) {Γ : Algebra I}
    (h : ∀ i, Γ ≤ hereditary (fields C i)) :
    Γ ≤ hereditary (BooleanArithmeticTermCandidate.certificate C) := by
  rw [hereditary_recursion]
  exact le_inf (term_definable C (fun i => (h i).trans (hereditary_le_definable _)))
    (term_members C (h 0))

theorem formula_hereditary (C : Code (Algebra I)) {Γ : Algebra I}
    (h : ∀ i, Γ ≤ hereditary (fields C i)) :
    Γ ≤ hereditary (BooleanArithmeticFormulaCandidate.certificate C) := by
  rw [hereditary_recursion]
  exact le_inf (formula_definable C (fun i => (h i).trans (hereditary_le_definable _)))
    (formula_members C (h 0))

end Scotts.Cohen.HereditaryArithmeticCertificates
end Mod_Scotts_Cohen_HereditaryArithmeticCertificates

section Mod_Scotts_Forcing_BooleanBinaryGraphQuery
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! Two actual graph inputs to an arithmetic formula. The two output values
are existentially quantified in the Boolean universe. Functionality is not
needed for the extensionality and covariance statements. -/

namespace Scotts.Forcing.BooleanArithmeticGuardedCovariance

open bSet Lattice BooleanArithmeticTruth BooleanArithmeticAutomorphisms
open BooleanArithmeticCodeCongruence
open Scotts.Arithmetic.SyntaxTrees
open scoped Flypitch

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

noncomputable def binaryGraphQuery (C : Code β) (F : bSet β) (p : FormulaTree)
    {n : ℕ} (v : Fin n → bSet β) (r t : bSet β) : β :=
  ⨆ x : bSet β, (pair r x ∈ᴮ F) ⊓ graphQuery C F p (Fin.snoc v x) t

theorem binaryGraphQuery_ext_left (C : Code β) (F : bSet β) (p : FormulaTree)
    {n : ℕ} (v : Fin n → bSet β) (t : bSet β) : B_ext (fun r => binaryGraphQuery C F p v r t) :=
  B_ext_iSup (h := fun _ => B_ext_inf B_ext_pair_mem_left B_ext_const)

theorem binaryGraphQuery_ext_right (C : Code β) (F : bSet β) (p : FormulaTree)
    {n : ℕ} (v : Fin n → bSet β) (r : bSet β) : B_ext (binaryGraphQuery C F p v r) :=
  B_ext_iSup (h := fun x => B_ext_inf B_ext_const (graphQuery_ext_real C F p (Fin.snoc v x)))

theorem binaryGraphQuery_covariance (σ : β ≃o β) (C : Code β) (F : bSet β) (p : FormulaTree)
    {n : ℕ} (v : Fin n → bSet β) (r t : bSet β) :
    σ (binaryGraphQuery C F p v r t) =
      binaryGraphQuery (mapCode σ C) (mapName σ F) p (fun i => mapName σ (v i))
        (mapName σ r) (mapName σ t) := by
  unfold binaryGraphQuery
  rw [map_iSup]
  calc
    _ = ⨆ x : bSet β, (pair (mapName σ r) (mapName σ x) ∈ᴮ mapName σ F) ⊓
        graphQuery (mapCode σ C) (mapName σ F) p
          (Fin.snoc (fun i => mapName σ (v i)) (mapName σ x)) (mapName σ t) := by
      apply iSup_congr
      intro x
      rw [map_inf, ← mapName_mem, Expanded.mapName_pair, graphQuery_covariance, mapName_snoc]
    _ = _ := (nameEquiv σ).iSup_comp (g := fun x : bSet β =>
      (pair (mapName σ r) x ∈ᴮ mapName σ F) ⊓
        graphQuery (mapCode σ C) (mapName σ F) p (Fin.snoc (fun i => mapName σ (v i)) x)
          (mapName σ t))

theorem binaryGraphQuery_congr (C D : Code β) (F G : bSet β) (p : FormulaTree)
    {n : ℕ} (v w : Fin n → bSet β) (r t : bSet β) {Γ : β}
    (hC : EqualFields Γ C D) (hF : Γ ≤ F =ᴮ G) (hv : ∀ i, Γ ≤ v i =ᴮ w i) :
    Γ ⊓ binaryGraphQuery C F p v r t = Γ ⊓ binaryGraphQuery D G p w r t := by
  unfold binaryGraphQuery
  rw [inf_iSup_eq, inf_iSup_eq]
  apply iSup_congr
  intro x
  have hm : Γ ⊓ (pair r x ∈ᴮ F) = Γ ⊓ (pair r x ∈ᴮ G) :=
    ArithmeticCheckSets.restricted_extensional B_ext_mem_right hF
  have ht := graphQuery_congr C D F G p (Fin.snoc v x) (Fin.snoc w x) t hC hF (by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.snoc_last]; exact bv_refl
    · simp only [Fin.snoc_castSucc]; exact hv j)
  exact ArithmeticTermSoundness.restricted_and hm ht

theorem binaryGraphQuery_fixed_covariance (σ : β ≃o β) (C : Code β) (F : bSet β)
    (p : FormulaTree) {n : ℕ} (v : Fin n → bSet β)
    (hC : EqualFields ⊤ (mapCode σ C) C) (hF : (⊤ : β) ≤ mapName σ F =ᴮ F)
    (hv : ∀ i, (⊤ : β) ≤ mapName σ (v i) =ᴮ v i) (r t : bSet β) :
    binaryGraphQuery C F p v (mapName σ r) (mapName σ t) = σ (binaryGraphQuery C F p v r t) := by
  have he := binaryGraphQuery_congr (mapCode σ C) C (mapName σ F) F p
    (fun i => mapName σ (v i)) v (mapName σ r) (mapName σ t) hC hF hv
  simp only [top_inf_eq] at he
  exact he.symm.trans (binaryGraphQuery_covariance σ C F p v r t).symm

end Scotts.Forcing.BooleanArithmeticGuardedCovariance
end Mod_Scotts_Forcing_BooleanBinaryGraphQuery

section Mod_Scotts_Forcing_BooleanDiagonalSaturation
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! The countable diagonal-selection argument inside the Boolean universe.
This theorem applies to arbitrary extensional Boolean coordinate predicates;
it therefore does not require an internal type to have a fixed ground syntax.
The application to the uniform saturation formula remains a separate bridge. -/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.BooleanDiagonalSaturation

open ArithmeticOperations InternalUltrapowerCoordinates InternalUltrapowerTruthSets
open InternalUltrapowerElementarity InternalUltrafilterLogic InternalSequenceChoice
variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

def finiteMeet (a : ℕ → β) : ℕ → β
  | 0 => ⊤
  | k + 1 => finiteMeet a k ⊓ a k

theorem prefix_le {a : ℕ → β} {i k : ℕ} (hi : i < k) : finiteMeet a k ≤ a i := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases he : i = k
    · subst i; exact inf_le_right
    · exact inf_le_left.trans (ih (by omega))

theorem truthName_inf (a b : ℕ → β) :
    (⊤ : β) ≤ truthName (fun m => a m ⊓ b m) =ᴮ truthName a ∩ᴮ truthName b := by
  apply omega_subset_ext (truthName_subset _) (subset_trans' binary_inter_subset_left (truthName_subset a))
  intro n
  have he : numeral n ∈ᴮ truthName a ∩ᴮ truthName b =
      (numeral n ∈ᴮ truthName a) ⊓ (numeral n ∈ᴮ truthName b) :=
    le_antisymm (le_inf (mem_binary_inter_iff.mp le_rfl).1 (mem_binary_inter_iff.mp le_rfl).2)
      (mem_binary_inter_iff.mpr ⟨inf_le_left, inf_le_right⟩)
  rw [he, numeral_mem_truthName, numeral_mem_truthName, numeral_mem_truthName]

theorem prefix_mem {U : bSet β} {Γ : β} (hU : Γ ≤ InternalUltrafilter.value U)
    (a : ℕ → ℕ → β) (k : ℕ) (ha : ∀ i < k, Γ ≤ truthName (a i) ∈ᴮ U) :
    Γ ≤ truthName (fun m => finiteMeet (fun i => a i m) k) ∈ᴮ U := by
  induction k with
  | zero =>
    exact ((le_inf le_rfl le_top).trans_eq (constant_truthName_value hU ⊤).symm).trans inf_le_right
  | succ k ih =>
    have hfirst := ih (fun i hi => ha i (Nat.lt_succ_of_lt hi))
    have hlast := ha k (Nat.lt_succ_self k)
    exact subst_congr_mem_left' (bv_symm (le_top.trans (truthName_inf _ _)))
      (InternalFreeFilters.intersection_of_free (hU.trans inf_le_left) hfirst hlast)

noncomputable def good (P : ℕ → ℕ → bSet β → β) (f : ℕ → bSet β) (k m : ℕ) : β :=
  finiteMeet (fun i => P i m (coordinate (f k) m)) (k + 1)

noncomputable def selected (P : ℕ → ℕ → bSet β → β) (f : ℕ → bSet β) (m : ℕ) : ℕ → bSet β
  | 0 => numeral 0
  | k + 1 => two_term_mixture (good P f k m) (good P f k m)ᶜ inf_compl_eq_bot
      (coordinate (f k) m) (selected P f m k)

theorem selected_mem (P : ℕ → ℕ → bSet β → β) (f : ℕ → bSet β) {Γ : β}
    (hf : ∀ k, Γ ≤ is_function omega omega (f k)) (m k : ℕ) :
    Γ ≤ selected P f m k ∈ᴮ omega := by
  induction k with
  | zero => exact le_top.trans (numeral_mem_omega 0)
  | succ k ih =>
    have he := mixing_lemma_two_term (good P f k m) (good P f k m)ᶜ inf_compl_eq_bot
      (coordinate (f k) m) (selected P f m k)
    have hyes : Γ ⊓ good P f k m ≤ selected P f m (k + 1) ∈ᴮ omega :=
      subst_congr_mem_left' (bv_symm (inf_le_right.trans he.1)) (inf_le_left.trans (at_mem (hf k) m))
    have hno : Γ ⊓ (good P f k m)ᶜ ≤ selected P f m (k + 1) ∈ᴮ omega :=
      subst_congr_mem_left' (bv_symm (inf_le_right.trans he.2)) (inf_le_left.trans ih)
    exact (show Γ = (Γ ⊓ good P f k m) ⊔ (Γ ⊓ (good P f k m)ᶜ) from sup_inf_inf_compl.symm).le.trans
      (sup_le hyes hno)

theorem selected_satisfies (P : ℕ → ℕ → bSet β → β) (hP : ∀ i m, B_ext (P i m))
    (f : ℕ → bSet β) (m k : ℕ) {i : ℕ} (hi : i < k) :
    good P f i m ≤ P i m (selected P f m k) := by
  induction k with
  | zero => omega
  | succ k ih =>
    have he := mixing_lemma_two_term (good P f k m) (good P f k m)ᶜ inf_compl_eq_bot
      (coordinate (f k) m) (selected P f m k)
    have hyes : good P f i m ⊓ good P f k m ≤ P i m (selected P f m (k + 1)) := by
      apply bv_rw' (inf_le_right.trans he.1) (h_congr := hP i m)
      exact inf_le_right.trans (prefix_le hi)
    have hno : good P f i m ⊓ (good P f k m)ᶜ ≤ P i m (selected P f m (k + 1)) := by
      by_cases hik : i < k
      · apply bv_rw' (inf_le_right.trans he.2) (h_congr := hP i m)
        exact inf_le_left.trans (ih hik)
      · have hik' : i = k := by omega
        subst i
        exact (bv_absurd _ inf_le_left inf_le_right).trans bot_le
    exact (show good P f i m = (good P f i m ⊓ good P f k m) ⊔
        (good P f i m ⊓ (good P f k m)ᶜ) from sup_inf_inf_compl.symm).le.trans (sup_le hyes hno)

theorem subset_by_coordinates {A B : bSet β} {Γ : β} (hA : Γ ≤ A ⊆ᴮ omega)
    (h : ∀ n, Γ ⊓ (numeral n ∈ᴮ A) ≤ numeral n ∈ᴮ B) : Γ ≤ A ⊆ᴮ B := by
  rw [subset_unfold']; apply le_iInf; intro x; rw [← deduction]
  apply FiniteCheck.le_of_locally_le; intro Δ hΔ hle
  obtain ⟨i, Θ, hΘ, hΘΔ, hi⟩ := eq_check_of_mem_check hΔ
    (mem_of_mem_subset (hle.trans (inf_le_left.trans hA)) (hle.trans inf_le_right))
  have hx : Θ ≤ numeral i.down ∈ᴮ A := subst_congr_mem_left' hi (hΘΔ.trans (hle.trans inf_le_right))
  exact ⟨Θ, hΘ, hΘΔ, subst_congr_mem_left' (bv_symm hi)
    ((le_inf (hΘΔ.trans (hle.trans inf_le_left)) hx).trans (h i.down))⟩

/-- Countable diagonal selection for actual internal sequences and an actual
internal free ultrafilter. The predicates may have arbitrary Boolean values. -/
theorem realize_coordinates (P : ℕ → ℕ → bSet β → β) (hP : ∀ i m, B_ext (P i m))
    {U : bSet β} {Γ : β} (hU : Γ ≤ InternalUltrafilter.value U)
    (hfin : ∀ k : ℕ, ∃ f : bSet β, Γ ≤ is_function omega omega f ∧
      ∀ i ≤ k, Γ ≤ truthName (fun m => P i m (coordinate f m)) ∈ᴮ U) :
    ∃ f : bSet β, Γ ≤ is_function omega omega f ∧
      ∀ i, Γ ≤ truthName (fun m => P i m (coordinate f m)) ∈ᴮ U := by
  choose f hf hp using hfin
  let g := sequenceName (fun m => selected P f m (m + 1))
  have hg : Γ ≤ is_function omega omega g :=
    sequenceName_function (fun m => selected_mem P f hf m (m + 1))
  refine ⟨g, hg, ?_⟩
  intro i
  have hgood : Γ ≤ truthName (good P f i) ∈ᴮ U :=
    prefix_mem hU (fun j m => P j m (coordinate (f i) m)) (i + 1) (fun j hj => hp i j (by omega))
  have htail := InternalUltrafilter.tail_mem hU (le_top.trans (numeral_mem_omega i))
  have hlarge := InternalFreeFilters.intersection_of_free (hU.trans inf_le_left) hgood htail
  apply InternalFreeFilters.upward_of_free (hU.trans inf_le_left) hlarge (le_top.trans (truthName_subset _))
  apply subset_by_coordinates (subset_trans' binary_inter_subset_left (le_top.trans (truthName_subset _)))
  intro m
  have hm := mem_binary_inter_iff.mp
    (show Γ ⊓ (numeral m ∈ᴮ truthName (good P f i) ∩ᴮ InternalUltrafilter.complement (numeral i)) ≤
      numeral m ∈ᴮ truthName (good P f i) ∩ᴮ InternalUltrafilter.complement (numeral i) from inf_le_right)
  rw [numeral_mem_truthName] at hm
  rw [numeral_mem_truthName]
  by_cases him : i ≤ m
  · have he := sequenceName_at (fun m => selected_mem P f hf m (m + 1)) m
    apply bv_rw' (inf_le_left.trans he) (h_congr := hP i m)
    exact hm.1.trans (selected_satisfies P hP f m (m + 1) (by omega))
  · have hmi : m < i := by omega
    have hmem : (⊤ : β) ≤ numeral m ∈ᴮ numeral i := check_mem (PSet.ofNat_mem_of_lt hmi)
    have hnot := hm.2.trans_eq (InternalUltrafilter.mem_complement (numeral i) (numeral m))
    exact (bv_absurd _ (le_top.trans hmem) (hnot.trans inf_le_right)).trans bot_le

end Scotts.Forcing.BooleanDiagonalSaturation
end Mod_Scotts_Forcing_BooleanDiagonalSaturation

section Mod_Scotts_Forcing_InternalDiagonalElementarity
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! The actual internally quantified elementary-map formula holds for the
diagonal graph into the internal ultrapower. -/

open Fol bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.InternalDiagonalMap

open BooleanArithmeticTruth BooleanArithmeticCongruence

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

theorem diagonalGraph_elementary {U : bSet β} {Γ : β}
    (hU : Γ ≤ InternalUltrafilter.value U) :
    Γ ≤ ElementaryMapValues.value canonical (ultrapower U) (diagonalGraph U) := by
  apply ElementaryMapConstruction.value_of_tuples
    canonical (ultrapower U) (diagonalGraph U) (le_top.trans (diagonalGraph_function U))
  intro n p v w Δ hΔ hv _hw hmap
  exact (InternalUltrapowerElementarity.elementary U p v (hΔ.trans hU) hv).symm.trans
    (formula_congr (ultrapower U) p (fun i => diagonal U (v i)) w
      (fun i => bv_symm (diagonalGraph_value (hmap i))))

theorem diagonalGraph_elementaryFormula {U : bSet β} {Γ : β}
    (hU : Γ ≤ InternalUltrafilter.value U) :
    Γ ≤ boolean_realize_bounded_formula (S := V β)
      (.cons (diagonalGraph U) (.cons (ultrapower U).mul (.cons (ultrapower U).add
        (.cons (ultrapower U).one (.cons (ultrapower U).zero (.cons (ultrapower U).domain
          (.cons (canonical (β := β)).mul (.cons canonical.add (.cons canonical.one
            (.cons canonical.zero (.cons canonical.domain .nil)))))))))))
      (Erdos501.FOL.tr Scotts.Arithmetic.ElementaryMaps.elementaryMapFormula) .nil := by
  rw [ElementaryMapValues.elementaryMapFormula_realize]
  exact diagonalGraph_elementary hU

end Scotts.Forcing.InternalDiagonalMap
end Mod_Scotts_Forcing_InternalDiagonalElementarity

section Mod_Scotts_Cohen_HereditaryFunctionGraphs
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Membership-only graphs of pairing, successor, and omega inside the actual
hereditary model.  These are internal truth calculations, not a transfer of
the ambient interpretation of set-function symbols. -/

open Fol bSet Lattice
open scoped Flypitch

namespace Scotts.Cohen.HereditaryFunctionGraphs

set_option backward.isDefEq.respectTransparency false

open Scotts.Forcing GroundRealHereditary HereditaryBooleanModel HereditaryZFBase
open PureBooleanSyntax PureFunctionGraphs

variable {I : Type} {n : ℕ}

theorem equality_by_membership (a b : Carrier (Algebra I)) :
    (⨅ z : Carrier (Algebra I), (z.val ∈ᴮ a.val ⇔ z.val ∈ᴮ b.val)) = a.val =ᴮ b.val := by
  apply le_antisymm
  · have hP : B_ext (fun z : bSet (Algebra I) => (z ∈ᴮ a.val ⇔ z ∈ᴮ b.val)) :=
      B_ext_inf (B_ext_imp (h₁ := B_ext_mem_left) (h₂ := B_ext_mem_left))
        (B_ext_imp (h₁ := B_ext_mem_left) (h₂ := B_ext_mem_left))
    rw [all_eq _ hP]
    have h := HereditaryBasicAxioms.extensionality a.val b.val
    simpa only [a.property, b.property, top_inf_eq, inf_top_eq] using h
  · apply le_iInf; intro z
    apply le_inf
    · rw [← _root_.deduction]
      exact subst_congr_mem_right' inf_le_left inf_le_right
    · rw [← _root_.deduction]
      exact subst_congr_mem_right' (bv_symm inf_le_left) inf_le_right

theorem mem_empty (z : Carrier (Algebra I)) :
    z.val ∈ᴮ (HereditaryBooleanModel.empty : Carrier (Algebra I)).val = ⊥ :=
  le_antisymm (bot_of_mem_empty le_rfl) bot_le

@[simp] theorem emptyF_truth (i : Fin n) (v : Fin n → Carrier (Algebra I)) :
    truth (emptyF i) v = (v i).val =ᴮ (∅ : bSet (Algebra I)) := by
  simp only [emptyF, truth, truth_neg, Fin.cons_zero, Fin.cons_succ]
  have h := equality_by_membership (v i) HereditaryBooleanModel.empty
  change _ = (v i).val =ᴮ (HereditaryBooleanModel.empty : Carrier (Algebra I)).val
  simpa only [mem_empty, _root_.biimp, imp, sup_bot_eq, compl_bot, top_sup_eq, inf_top_eq] using h

@[simp] theorem subsetF_truth (i j : Fin n) (v : Fin n → Carrier (Algebra I)) :
    truth (subsetF i j) v = (v i).val ⊆ᴮ (v j).val := by
  simp only [subsetF, truth, Fin.cons_zero, Fin.cons_succ]
  exact subset_eq (v i) (v j)

noncomputable def singleton (a : Carrier (Algebra I)) : Carrier (Algebra I) :=
  HereditaryZF.insert a HereditaryBooleanModel.empty

noncomputable def unorderedPair (a b : Carrier (Algebra I)) : Carrier (Algebra I) :=
  HereditaryZF.insert a (singleton b)

noncomputable def orderedPair (a b : Carrier (Algebra I)) : Carrier (Algebra I) :=
  ⟨pair a.val b.val, le_antisymm le_top (hereditary_pair _ _ a.property.ge b.property.ge)⟩

noncomputable def successor (a : Carrier (Algebra I)) : Carrier (Algebra I) :=
  HereditaryZF.insert a a

@[simp] theorem singletonF_truth (i j : Fin n) (v : Fin n → Carrier (Algebra I)) :
    truth (singletonF i j) v = (v j).val =ᴮ (singleton (v i)).val := by
  simp only [singletonF, truth, truth_iff, Fin.cons_zero, Fin.cons_succ]
  have h := equality_by_membership (v j) (singleton (v i))
  simpa only [singleton, HereditaryZF.mem_insert, mem_empty, sup_bot_eq] using h

@[simp] theorem unorderedPairF_truth (i j k : Fin n) (v : Fin n → Carrier (Algebra I)) :
    truth (unorderedPairF i j k) v = (v k).val =ᴮ (unorderedPair (v i) (v j)).val := by
  simp only [unorderedPairF, truth, truth_iff, truth_disj, Fin.cons_zero, Fin.cons_succ]
  have h := equality_by_membership (v k) (unorderedPair (v i) (v j))
  simpa only [unorderedPair, singleton, HereditaryZF.mem_insert, mem_empty, sup_bot_eq] using h

@[simp] theorem pairF_truth (i j k : Fin n) (v : Fin n → Carrier (Algebra I)) :
    truth (pairF i j k) v = (v k).val =ᴮ pair (v i).val (v j).val := by
  simp only [pairF, truth, truth_iff, truth_disj, singletonF_truth, unorderedPairF_truth,
    Fin.cons_zero, Fin.cons_succ]
  have h := equality_by_membership (v k) (orderedPair (v i) (v j))
  have hm (z : Carrier (Algebra I)) : z.val ∈ᴮ (orderedPair (v i) (v j)).val =
      (z.val =ᴮ (singleton (v i)).val) ⊔ (z.val =ᴮ (unorderedPair (v i) (v j)).val) := by
    change z.val ∈ᴮ pair (v i).val (v j).val = _
    simp only [pair, mem_insert1, mem_singleton_bSet]
    have he : z.val ∈ᴮ (∅ : bSet (Algebra I)) = ⊥ := mem_empty z
    rw [he, sup_bot_eq]
    rfl
  simp only [hm] at h
  exact h

@[simp] theorem successorF_truth (i j : Fin n) (v : Fin n → Carrier (Algebra I)) :
    truth (successorF i j) v = (v j).val =ᴮ succ (v i).val := by
  simp only [successorF, truth, truth_iff, truth_disj, Fin.cons_zero, Fin.cons_succ]
  have h := equality_by_membership (v j) (successor (v i))
  simp only [successor, HereditaryZF.mem_insert] at h
  exact h

theorem exists_equal (a : Carrier (Algebra I)) (P : bSet (Algebra I) → Algebra I) (hP : B_ext P) :
    (⨆ x : Carrier (Algebra I), (x.val =ᴮ a.val) ⊓ P x.val) = P a.val := by
  apply le_antisymm
  · apply iSup_le; intro x
    exact hP x.val a.val
  · apply le_iSup_of_le a
    rw [bv_eq_refl, top_inf_eq]

@[simp] theorem inductiveF_truth (i : Fin n) (v : Fin n → Carrier (Algebra I)) :
    truth (inductiveF i) v = inductiveValue (v i).val := by
  simp only [inductiveF, truth, truth_ex, truth_conj, emptyF_truth, successorF_truth,
    Fin.cons_zero, Fin.cons_one, Fin.cons_succ]
  have he := exists_equal HereditaryBooleanModel.empty (fun x => x ∈ᴮ (v i).val) B_ext_mem_left
  have hs (x : Carrier (Algebra I)) := exists_equal (successor x)
    (fun y => y ∈ᴮ (v i).val) B_ext_mem_left
  change ((⨆ x : Carrier (Algebra I), (x.val =ᴮ (HereditaryBooleanModel.empty : Carrier (Algebra I)).val) ⊓
    (x.val ∈ᴮ (v i).val)) ⊓
    ⨅ x : Carrier (Algebra I), imp (x.val ∈ᴮ (v i).val)
      (⨆ y : Carrier (Algebra I), (y.val =ᴮ (successor x).val) ⊓ (y.val ∈ᴮ (v i).val))) = _
  simp only [he, hs]
  change ((∅ : bSet (Algebra I)) ∈ᴮ (v i).val) ⊓
    (⨅ x : Carrier (Algebra I), imp (x.val ∈ᴮ (v i).val) (succ x.val ∈ᴮ (v i).val)) = _
  rw [forall_mem_eq (v i) _ (B_ext_term (fun x => x ∈ᴮ (v i).val) succ B_ext_mem_left B_congr_succ)]
  rfl

@[simp] theorem omegaF_truth (i : Fin n) (v : Fin n → Carrier (Algebra I)) :
    truth (omegaF i) v = (v i).val =ᴮ (bSet.omega : bSet (Algebra I)) := by
  simp only [omegaF, truth_conj, truth, inductiveF_truth, subsetF_truth,
    Fin.cons_zero, Fin.cons_succ]
  apply le_antisymm
  · apply eq_of_subset_subset (v i).val bSet.omega |>.trans'
    apply le_inf
    · exact (le_inf (inf_le_right.trans (iInf_le _ HereditaryZF.omega))
        (le_top.trans omega_inductive)).trans bv_imp_elim
    · exact inf_le_left.trans (omega_least (v i).val)
  · apply le_inf
    · have h := PureFunctionGraphs.omegaF_value (β := Algebra I) i (fun k => (v k).val)
      rw [← h]
      rw [omegaF, PureBooleanSyntax.value_conj, PureFunctionGraphs.inductiveF_value]
      exact inf_le_left
    · apply le_iInf; intro a
      rw [← _root_.deduction]
      exact (le_inf (inf_le_right.trans (omega_least a.val)) inf_le_left).trans subst_congr_subset_left

end Scotts.Cohen.HereditaryFunctionGraphs
end Mod_Scotts_Cohen_HereditaryFunctionGraphs

section Mod_Scotts_Cohen_BooleanCategoryCovariance
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! Full-automorphism covariance of the actual Boolean category operation.
An automorphism need not take a coordinate factor to a coordinate factor.
Its image is instead contained in a countable coordinate factor; this proved
cofinal domination is enough for the supremum defining category nullity. -/

namespace Scotts.Cohen

open Set bSet Fol Lattice Scotts.Forcing OpenReading
open scoped Flypitch

variable {α β : Type} [NontrivialCompleteBooleanAlgebra α]
  [NontrivialCompleteBooleanAlgebra β]

theorem openValue_mapName (σ : β ≃o β) (O r : bSet β) :
    openValue (mapName σ O) (mapName σ r) = σ (openValue O r) := by
  have h := Expanded.boundedFormula_covariance σ (.cons r (.cons O .nil))
    (Erdos501.FOL.tr openFormula) .nil
  exact (openFormula_realize (mapName σ O) (mapName σ r)).symm.trans
    (h.trans (congrArg σ (openFormula_realize O r)))

theorem baseGenericValue_mapName (σ : β ≃o β) (j : CompleteLatticeHom α β) (r : bSet β) :
    baseGenericValue ((CompleteLatticeHom.OrderIso.toCompleteLatticeHom σ).comp j) (mapName σ r) =
      σ (baseGenericValue j r) := by
  unfold baseGenericValue
  rw [map_iInf]
  apply iInf_congr
  intro D
  rw [CompleteLatticeHom.comp_apply, ← homName_comp, homName_orderIso, openValue_mapName, map_imp]
  rfl

theorem nullOverValue_mapName (σ : β ≃o β) (j : CompleteLatticeHom α β)
    (E F : bSet β → β) (h : ∀ r, F (mapName σ r) = σ (E r)) :
    nullOverValue ((CompleteLatticeHom.OrderIso.toCompleteLatticeHom σ).comp j) F =
      σ (nullOverValue j E) := by
  unfold nullOverValue
  rw [map_iInf]
  calc
    _ = ⨅ r : bSet β,
        imp (((mapName σ r) ⊆ᴮ omega) ⊓
          baseGenericValue ((CompleteLatticeHom.OrderIso.toCompleteLatticeHom σ).comp j) (mapName σ r))
          (F (mapName σ r))ᶜ := (nameEquiv σ).iInf_comp.symm
    _ = _ := by
      apply iInf_congr
      intro r
      have hsub : (mapName σ r) ⊆ᴮ omega = σ (r ⊆ᴮ omega) := by
        simpa only [mapName_omega] using mapName_subset σ r omega
      rw [baseGenericValue_mapName, h, hsub, map_imp, map_inf, map_compl']

variable {I : Type}

theorem nullOverValue_mono_below (j : CompleteLatticeHom α (Algebra I))
    (E F : bSet (Algebra I) → Algebra I) (Γ : Algebra I)
    (h : ∀ r, Γ ⊓ F r ≤ E r) :
    Γ ⊓ nullOverValue j E ≤ nullOverValue j F := by
  apply (le_nullOverValue_iff j F _).mpr
  intro r
  apply le_compl_iff_disjoint_right.mpr
  apply disjoint_iff_inf_le.mpr
  have he : ((Γ ⊓ nullOverValue j E) ⊓ ((r ⊆ᴮ omega) ⊓ baseGenericValue j r)) ⊓ F r ≤ E r :=
    (le_inf (inf_le_left.trans (inf_le_left.trans inf_le_left)) inf_le_right).trans (h r)
  have hn : ((Γ ⊓ nullOverValue j E) ⊓ ((r ⊆ᴮ omega) ⊓ baseGenericValue j r)) ⊓ F r ≤ (E r)ᶜ :=
    (le_inf (inf_le_left.trans (inf_le_left.trans inf_le_right))
      (inf_le_left.trans inf_le_right)).trans ((le_nullOverValue_iff j E _).mp le_rfl r)
  exact (le_inf he hn).trans_eq inf_compl_eq_bot

theorem categoryNullValue_mono_below (E F : bSet (Algebra I) → Algebra I) (Γ : Algebra I)
    (h : ∀ r, Γ ⊓ F r ≤ E r) :
    Γ ⊓ categoryNullValue E ≤ categoryNullValue F := by
  rw [categoryNullValue, inf_iSup_eq]
  apply iSup_le
  intro s
  exact (nullOverValue_mono_below (coordinateHom s.val) E F Γ h).trans
    (nullOverValue_le_categoryNullValue s.val s.property F)

theorem categoryNullValue_parameter_ext
    (R : bSet (Algebra I) → bSet (Algebra I) → Algebra I)
    (hR : ∀ y, B_ext (fun x => R x y)) :
    B_ext (fun x => categoryNullValue (R x)) := by
  intro x y
  apply categoryNullValue_mono_below
  intro r
  exact (le_inf (bv_symm inf_le_left) inf_le_right).trans (hR r y x)

theorem nullOverValue_le_categoryNullValue_of_support
    (j : CompleteLatticeHom α (Algebra I)) (s : Set I) (hs : s.Countable)
    (hj : ∀ a, Supports s (j a).val) (E : bSet (Algebra I) → Algebra I) :
    nullOverValue j E ≤ categoryNullValue E := by
  apply le_trans _ (nullOverValue_le_categoryNullValue s hs E)
  apply (le_nullOverValue_iff _ _ _).mpr
  intro r
  exact (inf_le_inf_left _ (inf_le_inf_left _ (baseGenericValue_le_supportedHom j s hj r))).trans
    ((le_nullOverValue_iff j E _).mp le_rfl r)

theorem categoryNullValue_mapName_le (σ : Algebra I ≃o Algebra I)
    (E F : bSet (Algebra I) → Algebra I)
    (h : ∀ r, F (mapName σ r) = σ (E r)) :
    σ (categoryNullValue E) ≤ categoryNullValue F := by
  rw [categoryNullValue, map_iSup]
  apply iSup_le
  intro s
  let : Countable s.val := s.property.to_subtype
  let j := (CompleteLatticeHom.OrderIso.toCompleteLatticeHom σ).comp (coordinateHom s.val)
  obtain ⟨t, ht, hj⟩ := exists_countable_completeHom_range_support j
  rw [← nullOverValue_mapName σ (coordinateHom s.val) E F h]
  exact nullOverValue_le_categoryNullValue_of_support j t ht hj F

theorem categoryNullValue_mapName (σ : Algebra I ≃o Algebra I)
    (E F : bSet (Algebra I) → Algebra I)
    (h : ∀ r, F (mapName σ r) = σ (E r)) :
    categoryNullValue F = σ (categoryNullValue E) := by
  apply le_antisymm _ (categoryNullValue_mapName_le σ E F h)
  have hi : ∀ r, E (mapName σ.symm r) = σ.symm (F r) := by
    intro r
    apply σ.injective
    rw [σ.apply_symm_apply]
    have hh := h (mapName σ.symm r)
    simpa only [mapName_comp, OrderIso.symm_trans_self, mapName_refl] using hh.symm
  have hh := σ.monotone (categoryNullValue_mapName_le σ.symm F E hi)
  simpa only [σ.apply_symm_apply] using hh

end Scotts.Cohen
end Mod_Scotts_Cohen_BooleanCategoryCovariance


