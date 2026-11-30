-- Prove2me | Definitions.hex_a5.hex_26.Def_definable_saturated_scotts_16
-- name    : definable_saturated_scotts_16
-- status  : Definition
-- author  : @kmehltretter82
-- created : 2026-11-30T03:26:22.061175+00:00
-- url     : https://prove2.me/theorems/a526b72d-4d0f-5b17-99e9-12172405cc3b
-- title:
--   Definable saturated arithmetic: forcing and category library (part 16)
-- statement:
--   Part 16 of the Collapse-Cohen forcing, internal saturated ultrapower, and hereditary category-obstruction development proving the relative consistency of CH with a definable saturated arithmetic isomorphism type having no ordinal-definable copy.
--
--   Includes topologically ordered modules: Scotts.Forcing.FullTreeCertificateTruth, Scotts.Forcing.GroundTupleLocalization, Scotts.Forcing.OrdinalDefinitionInvariance, Scotts.Forcing.RelativeDefinitionCatalogue, Scotts.Cohen.CoordinateSandwichLimits, Scotts.Cohen.FactorCounting, Scotts.Cohen.PartialAutomorphisms, Scotts.Cohen.ProjectionSplitting, ... (12 modules).
--
--   **Formalization Note.** Ported under Apache-2.0 from Elliot Glazer's `definable-saturated` (commit `e683bba9e758323b43dd1d6206ed2f6fc9510f06`), reusing `Def_definable_saturated_arithmetic` and `Def_CH_Cohen_Library10`.
-- source:
--   https://github.com/elliotglazer/definable-saturated/tree/e683bba9e758323b43dd1d6206ed2f6fc9510f06/Scotts

import Definitions.hex_5a.hex_8d.Def_definable_saturated_arithmetic
import Definitions.hex_da.hex_77.Def_definable_saturated_erdos501
import Definitions.hex_06.hex_65.Def_definable_saturated_scotts_15
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.PFun
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Countable
import Mathlib.Logic.Small.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.ModelTheory.ElementaryMaps
import Mathlib.ModelTheory.Encoding
import Mathlib.ModelTheory.Satisfiability
import Mathlib.ModelTheory.Semantics
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.GaloisConnection.Basic
import Mathlib.Order.Hom.BoundedLattice
import Mathlib.Order.Hom.CompleteLattice
import Mathlib.Order.PFilter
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
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Topology.Constructions
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.LocallyClosed
import Mathlib.Topology.Sets.Opens

/-!
Ported from Elliot Glazer's Apache-2.0 formalization `definable-saturated`
(commit `e683bba9e758323b43dd1d6206ed2f6fc9510f06`) and `erdos501` / `Flypitch4`
(Jesse Han and Floris van Doorn, Lean 4 port by Ian Klatzco, Apache-2.0).
-/

section Mod_Scotts_Forcing_FullTreeCertificateTruth
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Soundness of actual Boolean satisfaction certificates for every finite tree

The induction includes arbitrary quantifier depth and out-of-range atomic
indices. It works over every named set domain. Existence of Boolean certificates
is a separate assertion and is not assumed in this theorem.
-/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.FullTreeCertificateTruth

open SyntaxGrounding AssignmentLocalization SatisfactionClauses TreeCertificateTruth TupleAssignments
open Scotts.SetTheory.FormulaTrees

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

private theorem relation_inf_congr (R : bSet β → bSet β → β)
    (hR : ∀ {Δ x x' y y'}, Δ ≤ x =ᴮ x' → Δ ≤ y =ᴮ y' → Δ ≤ R x y → Δ ≤ R x' y')
    {Γ : β} {x x' y y' : bSet β} (hx : Γ ≤ x =ᴮ x') (hy : Γ ≤ y =ᴮ y') :
    Γ ⊓ R x y = Γ ⊓ R x' y' := by
  apply le_antisymm
  · exact le_inf inf_le_left (hR (inf_le_left.trans hx) (inf_le_left.trans hy) inf_le_right)
  · exact le_inf inf_le_left (hR (bv_symm (inf_le_left.trans hx))
      (bv_symm (inf_le_left.trans hy)) inf_le_right)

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
      exact (atomicValue_normalized R hR n A (tupleGraph v) hf ⟨i, hi⟩ ⟨j, hj⟩).trans
        (relation_inf_congr R hR (he ⟨i, hi⟩) (he ⟨j, hj⟩))
    · have hj' : n ≤ j := Nat.le_of_not_gt hj
      simp only [dif_pos hi, dif_neg hj, atomicValue,
        tupleGraph_pair_outside v hj', bot_inf_eq, inf_bot_eq, iSup_bot]
  · have hi' : n ≤ i := Nat.le_of_not_gt hi
    simp only [dif_neg hi, atomicValue,
      tupleGraph_pair_outside v hi', bot_inf_eq, inf_bot_eq, iSup_bot]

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

theorem holds_restricted_congr (S : bSet β) {Γ : β} {n m p q g h : bSet β}
    (hn : Γ ≤ n =ᴮ m) (hp : Γ ≤ p =ᴮ q) (hg : Γ ≤ g =ᴮ h) :
    Γ ⊓ holdsValue S n p g = Γ ⊓ holdsValue S m q h :=
  relation_inf_congr (fun x y : bSet β => x ∈ᴮ y)
    (fun hx hy hr => mem_congr hx hy hr)
    (pair_congr hp (pair_congr hn hg)) bv_refl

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

/-- Complete structural certificate soundness, including quantifiers and all raw trees. -/
theorem recursion_tree (A F S : bSet β) (p : Tree) :
    ∀ {n : ℕ} (v : Fin n → bSet β) {Γ : β}, Γ ≤ recursionValue A F S →
      (∀ i, Γ ≤ v i ∈ᴮ A) → Γ ≤ treeName p ∈ᴮ F →
      Γ ⊓ holdsValue S (check (domainP n)) (treeName p) (tupleGraph v) = Γ ⊓ treeTruth A p v := by
  induction p with
  | falsum =>
    intro n v Γ hr hv hF
    change _ = Γ ⊓ ⊥
    rw [inf_bot_eq]
    exact recursion_falsum hr (le_top.trans (domainP_mem_omega n)) (tupleGraph_assignment A v hv) hF
  | equal i j =>
    intro n v Γ hr hv hF
    exact (recursion_equal hr (le_top.trans (domainP_mem_omega n)) (tupleGraph_assignment A v hv)
      (mem_check_of_mem (x := PSet.omega) (i := ULift.up i))
      (mem_check_of_mem (x := PSet.omega) (i := ULift.up j)) hF).trans
      (canonical_atomic _ (fun hx hy he => bv_trans (bv_symm hx) (bv_trans he hy)) A v hv i j)
  | mem i j =>
    intro n v Γ hr hv hF
    exact (recursion_mem hr (le_top.trans (domainP_mem_omega n)) (tupleGraph_assignment A v hv)
      (mem_check_of_mem (x := PSet.omega) (i := ULift.up i))
      (mem_check_of_mem (x := PSet.omega) (i := ULift.up j)) hF).trans
      (canonical_atomic _ (fun hx hy he => mem_congr hx hy he) A v hv i j)
  | imp p q ihp ihq =>
    intro n v Γ hr hv hF
    have hs := recursion_subformulas_imp hr hF
    exact (recursion_imp hr (le_top.trans (domainP_mem_omega n)) (tupleGraph_assignment A v hv) hF).trans
      (restricted_imp_congr (ihp v hr hv (hs.trans inf_le_left)) (ihq v hr hv (hs.trans inf_le_right)))
  | all p ih =>
    intro n v Γ hr hv hF
    have hs := recursion_subformulas_all hr hF
    apply (recursion_all hr (le_top.trans (domainP_mem_omega n)) (tupleGraph_assignment A v hv) hF).trans
    apply bounded_forall_congr
    intro x
    have hv' : ∀ i : Fin (n + 1), Γ ⊓ (x ∈ᴮ A) ≤
        (Fin.snoc v x : Fin (n + 1) → bSet β) i ∈ᴮ A := by
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa only [Fin.snoc_last] using (show Γ ⊓ (x ∈ᴮ A) ≤ x ∈ᴮ A from inf_le_right)
      · simpa only [Fin.snoc_castSucc] using (inf_le_left.trans (hv j))
    exact (holds_restricted_congr S (le_top.trans (successor_domainP n)) bv_refl
      (le_top.trans (append_tupleGraph v x))).trans
      (ih (Fin.snoc v x) (inf_le_left.trans hr) hv' (inf_le_left.trans hs))

/-- Soundness with the original established set code of the genuine tree. -/
theorem recursion_tree_check (A F S : bSet β) (p : Tree) {n : ℕ}
    (v : Fin n → bSet β) {Γ : β} (hr : Γ ≤ recursionValue A F S)
    (hv : ∀ i, Γ ≤ v i ∈ᴮ A) (hF : Γ ≤ check p.code.out ∈ᴮ F) :
    Γ ⊓ holdsValue S (check (domainP n)) (check p.code.out) (tupleGraph v) = Γ ⊓ treeTruth A p v := by
  have he : Γ ≤ treeName p =ᴮ check p.code.out := le_top.trans (treeName_code p)
  exact (holds_restricted_congr S bv_refl he bv_refl).symm.trans
    (recursion_tree A F S p v hr hv (subst_congr_mem_left' (bv_symm he) hF))

/-- Every actual existential satisfaction certificate is sound. This direction
does not assume that a certificate exists. -/
theorem satisfactionValue_sound (A : bSet β) (p : Tree) {n : ℕ}
    (v : Fin n → bSet β) {Γ : β} (hv : ∀ i, Γ ≤ v i ∈ᴮ A) :
    Γ ⊓ satisfactionValue A (check p.code.out) (check (domainP n)) (tupleGraph v) ≤ treeTruth A p v := by
  rw [satisfactionValue, inf_iSup_eq]
  apply iSup_le; intro F
  rw [inf_iSup_eq]
  apply iSup_le; intro S
  let Δ := Γ ⊓ (recursionValue A F S ⊓
    ((check p.code.out ∈ᴮ F) ⊓ holdsValue S (check (domainP n)) (check p.code.out) (tupleGraph v)))
  have hr : Δ ≤ recursionValue A F S := inf_le_right.trans inf_le_left
  have hF : Δ ≤ check p.code.out ∈ᴮ F := inf_le_right.trans (inf_le_right.trans inf_le_left)
  have hh : Δ ≤ holdsValue S (check (domainP n)) (check p.code.out) (tupleGraph v) :=
    inf_le_right.trans (inf_le_right.trans inf_le_right)
  have he := recursion_tree_check A F S p v hr (fun i => inf_le_left.trans (hv i)) hF
  exact ((le_inf le_rfl hh).trans_eq he).trans inf_le_right

/-- The soundness theorem applies to the literal first-order satisfaction formula. -/
theorem satisfactionFormula_sound (A : bSet β) (p : Tree) {n : ℕ}
    (v : Fin n → bSet β) {Γ : β} (hv : ∀ i, Γ ≤ v i ∈ᴮ A) :
    Γ ⊓ Fol.boolean_realize_bounded_formula (S := V β)
      (.cons (tupleGraph v) (.cons (check (domainP n)) (.cons (check p.code.out) (.cons A .nil))))
      (Erdos501.FOL.tr Scotts.FOL.Satisfaction.satisfactionFormula) .nil ≤ treeTruth A p v := by
  rw [satisfactionFormula_realize]
  exact satisfactionValue_sound A p v hv

end Scotts.Forcing.FullTreeCertificateTruth
end Mod_Scotts_Forcing_FullTreeCertificateTruth

section Mod_Scotts_Forcing_GroundTupleLocalization
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! A ground-valued finite assignment graph is locally a genuine check tuple.
The simultaneous finite localization is proved; it is not inferred from an
arbitrary ground catalogue being canonical. -/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.GroundTupleLocalization

open AssignmentLocalization TupleAssignments

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

theorem exists_local_check_tuple : ∀ {n : ℕ} (v : Fin n → bSet β) {Γ : β},
    ⊥ < Γ → (∀ i, Γ ≤ GroundPredicate.value (v i)) →
    ∃ (p : Fin n → PSet) (Δ : β),
      ⊥ < Δ ∧ Δ ≤ Γ ∧ ∀ i, Δ ≤ v i =ᴮ check (p i)
  | 0, _, Γ, hΓ, _ => ⟨Fin.elim0, Γ, hΓ, le_rfl, fun i => Fin.elim0 i⟩
  | n + 1, v, Γ, hΓ, hv => by
      obtain ⟨a, Δ, hΔ, hΔΓ, ha⟩ := GroundPredicate.exists_local_check (v 0) hΓ (hv 0)
      obtain ⟨p, Θ, hΘ, hΘΔ, hp⟩ := exists_local_check_tuple (v ∘ Fin.succ) hΔ
        (fun i => hΔΓ.trans (hv i.succ))
      refine ⟨Fin.cons a p, Θ, hΘ, hΘΔ.trans hΔΓ, ?_⟩
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact hΘΔ.trans ha
      · exact hp j

theorem tupleValues_ground (n : ℕ) (A g : bSet β) {Γ : β}
    (hf : Γ ≤ is_function (check (domainP n)) A g)
    (hg : Γ ≤ GroundPredicate.value g) (i : Fin n) :
    Γ ≤ GroundPredicate.value (tupleValues n A g hf i) := by
  have hp := (le_inf hg (tupleValues_pair_mem n A g hf i)).trans
    (GroundPredicate.transitive g (pair (check (PSet.ofNat i.val)) (tupleValues n A g hf i)))
  exact (hp.trans (ground_pair_components _ _)).trans inf_le_right

theorem exists_local_ground_graph (n : ℕ) (A g : bSet β) {Γ : β}
    (hΓ : ⊥ < Γ) (hf : Γ ≤ is_function (check (domainP n)) A g)
    (hg : Γ ≤ GroundPredicate.value g) :
    ∃ (p : Fin n → PSet) (Δ : β), ⊥ < Δ ∧ Δ ≤ Γ ∧
      (∀ i, Δ ≤ tupleValues n A g hf i =ᴮ check (p i)) ∧
      Δ ≤ g =ᴮ tupleGraph (fun i => check (p i)) := by
  obtain ⟨p, Δ, hΔ, hΔΓ, hp⟩ := exists_local_check_tuple _ hΓ
    (tupleValues_ground n A g hf hg)
  exact ⟨p, Δ, hΔ, hΔΓ, hp,
    bv_trans (hΔΓ.trans (tupleValues_graph n A g hf)) (tupleGraph_congr hp)⟩

theorem tupleGraph_ground {n} (p : Fin n → PSet) :
    (⊤ : β) ≤ GroundPredicate.value (tupleGraph (fun i => check (p i))) :=
  (tupleGraph_check p).trans (GroundPredicate.equality_le_value _ (graphP p))

end Scotts.Forcing.GroundTupleLocalization
end Mod_Scotts_Forcing_GroundTupleLocalization

section Mod_Scotts_Forcing_OrdinalDefinitionInvariance
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Local invariance of the parameters of the uniform OD predicate

An asserted ordinal height, finite syntax code and finite ordinal assignment can
be simultaneously localized. The asserted rank domain is then fixed by the
proved uniqueness of the actual Boolean hierarchy predicate.
-/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.OrdinalDefinitionInvariance

open Fol Erdos501.FOL
open RankLevelUniqueness AssignmentLocalization SyntaxGrounding OrdinalLocalization
open BoundedDefinitions

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

theorem rankLevel_height_congr (θ η A : bSet β) :
    (θ =ᴮ η) ⊓ rankLevelValue θ A ≤ rankLevelValue η A := by
  have he : θ =ᴮ η ≤ ⨅ i : Fin 2, (V β).eq
      ((DVec.cons A (.cons θ .nil)).nth i.val i.isLt)
      ((DVec.cons A (.cons η .nil)).nth i.val i.isLt) := by
    apply le_iInf
    intro i
    fin_cases i
    · exact bv_refl
    · exact le_rfl
  have h := (le_inf (inf_le_left.trans he) inf_le_right).trans
    (boolean_realize_bounded_formula_congr (S := V β) inferInstance
      (.cons A (.cons θ .nil)) (.cons A (.cons η .nil))
      (tr Scotts.FOL.RankLevels.rankLevelFormula) .nil)
  exact (congrArg₂ (· ≤ ·)
    (congrArg ((θ =ᴮ η) ⊓ ·) (rankLevelFormula_realize θ A))
    (rankLevelFormula_realize η A)).mp h

/-- All parameters relevant to the bounded unique-definition clause are fixed on
one common positive condition. The finite graph is the actual assignment graph. -/
theorem exists_local_parameters_fixed (θ A c N g : bSet β) {Γ : β}
    (hΓ : ⊥ < Γ) (hθ : Γ ≤ Ord θ)
    (hA : Γ ≤ rankLevelValue θ A) (hc : Γ ≤ treeValue c)
    (hN : Γ ≤ N ∈ᴮ omega) (hg : Γ ≤ assignmentValue N θ g) :
    ∃ Δ : β, ⊥ < Δ ∧ Δ ≤ Γ ∧ ∀ σ : β ≃o β, σ Δ = Δ →
      (Δ ≤ mapName σ θ =ᴮ θ) ∧ (Δ ≤ mapName σ A =ᴮ A) ∧
      (Δ ≤ mapName σ c =ᴮ c) ∧ (Δ ≤ mapName σ N =ᴮ N) ∧
      (Δ ≤ mapName σ g =ᴮ g) := by
  obtain ⟨α, Δ₁, h₁, h₁Γ, heθ⟩ := exists_local_check_ordinal θ hΓ hθ
  obtain ⟨t, Δ₂, h₂, h₂₁, hec⟩ := exists_local_ground_tree c h₁ (h₁Γ.trans hc)
  obtain ⟨k, Δ₃, h₃, h₃₂, heN⟩ := eq_check_of_mem_check h₂ (h₂₁.trans (h₁Γ.trans hN))
  let n : ℕ := k.down
  have hn : Δ₃ ≤ N =ᴮ check (domainP n) :=
    bv_trans heN (le_top.trans (bv_symm (TupleAssignments.domainP_check_ofNat n)))
  have h₃Γ : Δ₃ ≤ Γ := h₃₂.trans (h₂₁.trans h₁Γ)
  have hf : Δ₃ ≤ is_function (check (domainP n)) θ g :=
    (le_inf hn ((h₃Γ.trans hg).trans (assignmentValue_le_is_function N θ g))).trans
      (B_ext_is_function_left _ _)
  obtain ⟨v, Δ, hΔ, hΔ₃, _, heg⟩ := exists_local_graph_into_ordinal n θ g h₃ hf
    (h₃Γ.trans hθ)
  have hΔΓ : Δ ≤ Γ := hΔ₃.trans h₃Γ
  have heθ' : Δ ≤ θ =ᴮ check α.toPSet := hΔ₃.trans (h₃₂.trans (h₂₁.trans heθ))
  have hA' : Δ ≤ rankLevelValue (check α.toPSet) A :=
    (le_inf heθ' (hΔΓ.trans hA)).trans (rankLevel_height_congr θ _ A)
  refine ⟨Δ, hΔ, hΔΓ, fun σ hσ => ?_⟩
  exact ⟨fixed_below_of_check_equal σ θ α.toPSet hσ heθ',
    rankLevel_fixed σ α A hσ hA',
    fixed_below_of_check_equal σ c (codeP t) hσ (hΔ₃.trans (h₃₂.trans hec)),
    fixed_below_of_check_equal σ N (PSet.ofNat n) hσ (hΔ₃.trans heN),
    fixed_below_of_check_equal σ g (graphP (fun i => (v i).toPSet)) hσ heg⟩

/-- The parameters occur in Flypitch order `(graph,length,code,domain)`. -/
def definitionParameters (A c N g : bSet β) : DVec (bSet β) 4 :=
  .cons g (.cons N (.cons c (.cons A .nil)))

theorem exists_local_bounded_definition_fixed
    (φ : bounded_formula L_ZFC 5) (θ A c N g x : bSet β) {Γ : β}
    (hΓ : ⊥ < Γ) (hθ : Γ ≤ Ord θ)
    (hA : Γ ≤ rankLevelValue θ A) (hc : Γ ≤ treeValue c)
    (hN : Γ ≤ N ∈ᴮ omega) (hg : Γ ≤ assignmentValue N θ g)
    (hx : Γ ≤ boundedCharacterizationValue φ (definitionParameters A c N g) A x) :
    ∃ Δ : β, ⊥ < Δ ∧ Δ ≤ Γ ∧
      ∀ σ : β ≃o β, σ Δ = Δ → Δ ≤ mapName σ x =ᴮ x := by
  obtain ⟨Δ, hΔ, hle, hp⟩ := exists_local_parameters_fixed θ A c N g hΓ hθ hA hc hN hg
  refine ⟨Δ, hΔ, hle, fun σ hσ => ?_⟩
  apply boundedCharacterization_fixed σ φ ⟨3, by decide⟩
    (definitionParameters A c N g) x hσ _ (hle.trans hx)
  intro i
  obtain ⟨_, hA, hc, hN, hg⟩ := hp σ hσ
  fin_cases i
  · exact hg
  · exact hN
  · exact hc
  · exact hA

/-- The five existential witnesses and all clauses of a bounded ordinal definition.
The formula `φ` is the actual formula used in its bounded characterization clause. -/
noncomputable def uniformDefinitionValue (φ : bounded_formula L_ZFC 5) (x : bSet β) : β :=
  ⨆ θ : bSet β, ⨆ A : bSet β, ⨆ c : bSet β, ⨆ N : bSet β, ⨆ g : bSet β,
    Ord θ ⊓ (rankLevelValue θ A ⊓ (treeValue c ⊓ ((N ∈ᴮ omega) ⊓
      (assignmentValue N θ g ⊓
        boundedCharacterizationValue φ (definitionParameters A c N g) A x))))

private theorem local_iSup {ι : Type*} (f : ι → β) {Γ : β} (hΓ : ⊥ < Γ)
    (h : Γ ≤ ⨆ i, f i) : ∃ (i : ι) (Δ : β), ⊥ < Δ ∧ Δ ≤ Γ ∧ Δ ≤ f i := by
  obtain ⟨i, hi⟩ := nonzero_inf_of_nonzero_le_supr hΓ h
  exact ⟨i, Γ ⊓ f i, hi, inf_le_left, inf_le_right⟩

/-- Internally existential witnesses suffice: there is no external witness assumption. -/
theorem exists_local_uniformDefinition_fixed (φ : bounded_formula L_ZFC 5) (x : bSet β)
    {Γ : β} (hΓ : ⊥ < Γ) (hx : Γ ≤ uniformDefinitionValue φ x) :
    ∃ Δ : β, ⊥ < Δ ∧ Δ ≤ Γ ∧
      ∀ σ : β ≃o β, σ Δ = Δ → Δ ≤ mapName σ x =ᴮ x := by
  obtain ⟨θ, Γ₁, h₁, h₁Γ, hθ⟩ := local_iSup _ hΓ hx
  obtain ⟨A, Γ₂, h₂, h₂₁, hA⟩ := local_iSup _ h₁ hθ
  obtain ⟨c, Γ₃, h₃, h₃₂, hc⟩ := local_iSup _ h₂ hA
  obtain ⟨N, Γ₄, h₄, h₄₃, hN⟩ := local_iSup _ h₃ hc
  obtain ⟨g, Γ₅, h₅, h₅₄, hg⟩ := local_iSup _ h₄ hN
  have hhθ := hg.trans inf_le_left
  have hhA := hg.trans (inf_le_right.trans inf_le_left)
  have hhc := hg.trans (inf_le_right.trans (inf_le_right.trans inf_le_left))
  have hhN := hg.trans (inf_le_right.trans (inf_le_right.trans (inf_le_right.trans inf_le_left)))
  have hhg := hg.trans (inf_le_right.trans (inf_le_right.trans (inf_le_right.trans
    (inf_le_right.trans inf_le_left))))
  have hhx := hg.trans (inf_le_right.trans (inf_le_right.trans (inf_le_right.trans
    (inf_le_right.trans inf_le_right))))
  obtain ⟨Δ, hΔ, hle, hfix⟩ :=
    exists_local_bounded_definition_fixed φ θ A c N g x h₅ hhθ hhA hhc hhN hhg hhx
  exact ⟨Δ, hΔ, hle.trans (h₅₄.trans (h₄₃.trans (h₃₂.trans (h₂₁.trans h₁Γ)))), hfix⟩

end Scotts.Forcing.OrdinalDefinitionInvariance
end Mod_Scotts_Forcing_OrdinalDefinitionInvariance

section Mod_Scotts_Forcing_RelativeDefinitionCatalogue
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# A genuine ground catalogue of all finite parameter tuples from a ground set

Membership in its check name locally decides the entire tuple, including its
length and assignment graph, on one condition. The catalogue is explicitly a
small ground set. No choice of representatives in a symmetric model is assumed.
-/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.RelativeDefinitionCatalogue

open AssignmentLocalization FiniteCheck

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

def parameterCatalogue (B : PSet) : PSet :=
  .mk (Σ n : ℕ, Fin n → B.Type)
    (fun v => PSet.pSet_pair (domainP v.1) (graphP (fun i => B.Func (v.2 i))))

theorem pair_tuple_check (B : PSet) {n} (v : Fin n → B.Type) :
    (⊤ : β) ≤ pair (check (domainP n)) (tupleGraph (fun i => check (B.Func (v i)))) =ᴮ
      check (PSet.pSet_pair (domainP n) (graphP (fun i => B.Func (v i)))) :=
  bv_trans (pair_congr bv_refl (tupleGraph_check _)) (bv_symm check_pset_pair)

theorem parameterCatalogue_member (B : PSet) {n} (v : Fin n → B.Type) :
    (⊤ : β) ≤ pair (check (domainP n)) (tupleGraph (fun i => check (B.Func (v i)))) ∈ᴮ
      check (parameterCatalogue B) :=
  subst_congr_mem_left' (bv_symm (pair_tuple_check B v))
    (mem_check_of_mem (x := parameterCatalogue B) (i := ⟨n, v⟩))

/-- Both the length and the complete graph are decided on the same stronger condition. -/
theorem exists_local_parameter_tuple (B : PSet) (N g : bSet β) {Γ : β}
    (hΓ : ⊥ < Γ) (hg : Γ ≤ pair N g ∈ᴮ check (parameterCatalogue B)) :
    ∃ (n : ℕ) (v : Fin n → B.Type) (Δ : β), ⊥ < Δ ∧ Δ ≤ Γ ∧
      Δ ≤ N =ᴮ check (domainP n) ∧
      Δ ≤ g =ᴮ tupleGraph (fun i => check (B.Func (v i))) := by
  obtain ⟨v, Δ, hΔ, hΔΓ, hv⟩ := eq_check_of_mem_check hΓ hg
  let he := bv_trans hv (bv_symm (le_top.trans (pair_tuple_check B v.2)))
  exact ⟨v.1, v.2, Δ, hΔ, hΔΓ, eq_of_eq_pair_left.trans' he, eq_of_eq_pair_right.trans' he⟩

/-- Exact reduction of an internally bounded parameter search to the ground tuple catalogue. -/
theorem catalogue_exists (B : PSet) (P : bSet β → bSet β → β)
    (hN : ∀ g, B_ext (fun N => P N g)) (hg : ∀ N, B_ext (P N)) :
    (⨆ N : bSet β, ⨆ g : bSet β,
      (pair N g ∈ᴮ check (parameterCatalogue B)) ⊓ P N g) =
      ⨆ n : ℕ, ⨆ v : Fin n → B.Type,
        P (check (domainP n)) (tupleGraph (fun i => check (B.Func (v i)))) := by
  apply le_antisymm
  · apply iSup_le
    intro N
    apply iSup_le
    intro g
    apply le_of_locally_le
    intro Γ hΓ hle
    obtain ⟨n, v, Δ, hΔ, hΔΓ, hNv, hgv⟩ :=
      exists_local_parameter_tuple B N g hΓ (hle.trans inf_le_left)
    have hp : Δ ≤ P (check (domainP n)) g :=
      (le_inf hNv (hΔΓ.trans (hle.trans inf_le_right))).trans (hN g _ _)
    refine ⟨Δ, hΔ, hΔΓ, le_iSup_of_le n (le_iSup_of_le v ?_)⟩
    exact (le_inf hgv hp).trans (hg (check (domainP n)) _ _)
  · apply iSup_le
    intro n
    apply iSup_le
    intro v
    apply le_iSup_of_le (check (domainP n))
    apply le_iSup_of_le (tupleGraph (fun i => check (B.Func (v i))))
    exact le_inf (le_top.trans (parameterCatalogue_member B v)) le_rfl

end Scotts.Forcing.RelativeDefinitionCatalogue
end Mod_Scotts_Forcing_RelativeDefinitionCatalogue

section Mod_Scotts_Cohen_CoordinateSandwichLimits
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Ordinary Cohen limits through interleaved coordinate factors

The source and target stages may be arbitrary presented factors. Cofinal literal coordinate
factors supply relative density by finite-condition restriction. Completing the coherent
union therefore gives the actual isomorphism between the two coordinate-union factors.
-/

open Scotts.Forcing

namespace Scotts.Cohen

universe u v
variable {I : Type u} {K : Type v}

theorem finite_coordinates_captured [SemilatticeSup K] [Nonempty K]
    (S : K → Set I) (hS : Monotone S) (p : Finset I)
    (hp : (↑p : Set I) ⊆ ⋃ k, S k) : ∃ k, (↑p : Set I) ⊆ S k := by
  classical
  induction p using Finset.induction_on with
  | empty => exact ⟨Classical.arbitrary K, by simp⟩
  | @insert i p _ ih =>
    obtain ⟨k, hik⟩ := Set.mem_iUnion.mp (hp (Finset.mem_insert_self i p))
    obtain ⟨l, hpl⟩ := ih (fun _ hj => hp (Finset.mem_insert_of_mem hj))
    refine ⟨k ⊔ l, ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hS le_sup_left hik
    · exact hS le_sup_right (hpl hj)

def positivePart (C : Set (Algebra I)) : Set (Algebra I) := {b | b ∈ C ∧ ⊥ < b}

/-- Cofinal coordinate factors make the positive stage union relatively dense. All density
claims are proved using actual finite conditions below supported Boolean values. -/
theorem relativePositiveDense_iUnion_of_coordinate_factors
    [SemilatticeSup K] [Nonempty K]
    (C : K → Set (Algebra I)) (S : K → Set I) (hS : Monotone S)
    (hupper : ∀ k, C k ⊆ coordinateFactor (⋃ i, S i))
    (hcofinal : ∀ k, ∃ j, coordinateFactor (S k) ⊆ C j) :
    RelativePositiveDense (⋃ k, S k) (⋃ k, positivePart (C k)) := by
  classical
  constructor
  · intro a
    obtain ⟨k, hak⟩ := Set.mem_iUnion.mp a.property
    exact hupper k hak.1
  · intro a
    obtain ⟨k, hak⟩ := Set.mem_iUnion.mp a.property
    exact hak.2
  · intro b hb
    obtain ⟨p, hp⟩ := exists_condition_below hb
    let q := p.restrict (⋃ k, S k)
    have hqsupp : (↑q.positive ∪ ↑q.negative : Set I) ⊆ ⋃ k, S k := p.restrict_support _
    obtain ⟨k, hk⟩ := finite_coordinates_captured S hS (q.positive ∪ q.negative)
      (by simpa only [Finset.coe_union] using hqsupp)
    have hqk : Supports (S k) q.value.val := q.supports_cylinder.mono
      (by simpa only [Finset.coe_union] using hk)
    obtain ⟨j, hj⟩ := hcofinal k
    exact ⟨⟨q.value, Set.mem_iUnion.mpr ⟨j, hj hqk, q.value_pos⟩⟩,
      p.restrict_le b.property hp⟩

theorem image_positivePart (g : Algebra I ≃o Algebra I) (C D : Set (Algebra I))
    (himage : g '' C = D) : g '' positivePart C = positivePart D := by
  ext b
  constructor
  · rintro ⟨a, ⟨haC, hapos⟩, rfl⟩
    refine ⟨himage ▸ Set.mem_image_of_mem g haC, ?_⟩
    have h := g.strictMono hapos
    rwa [g.map_bot] at h
  · rintro ⟨hbD, hbpos⟩
    have hbimage : b ∈ g '' C := by rw [himage]; exact hbD
    obtain ⟨a, haC, hab⟩ := hbimage
    refine ⟨a, ⟨haC, ?_⟩, hab⟩
    have h := g.symm.strictMono hbpos
    rw [g.symm.map_bot, ← hab, OrderIso.symm_apply_apply] at h
    exact h

theorem coordinateFactorIso_map_zero {U V : Set I}
    (Φ : coordinateFactor U ≃o coordinateFactor V) (b : coordinateFactor U)
    (hb : b.val = ⊥) : (Φ b).val = ⊥ := by
  let z := coordinateFactorIso V ⊥
  have hle : b ≤ Φ.symm z := by
    change b.val ≤ _
    rw [hb]
    exact bot_le
  have h := Φ.monotone hle
  rw [OrderIso.apply_symm_apply] at h
  change (Φ b).val ≤ coordinateEmbed V ⊥ at h
  rw [coordinateEmbed_bot] at h
  exact le_antisymm h bot_le

/-- Complete a coherent chain of presented-factor isomorphisms through cofinal coordinate
factors on both sides. The proof discharges relative density and extends all stage values,
including zero. The stage sets need not themselves be literal coordinate factors. -/
theorem exists_coordinate_sandwich_limit [Uncountable I]
    [SemilatticeSup K] [Nonempty K]
    (C D : K → PresentedFactor I)
    (hCmono : Monotone (fun k => (C k).carrier))
    (hDmono : Monotone (fun k => (D k).carrier))
    (S T : K → Set I) (hS : Monotone S) (hT : Monotone T)
    (hCupper : ∀ k, (C k).carrier ⊆ coordinateFactor (S k))
    (hDupper : ∀ k, (D k).carrier ⊆ coordinateFactor (T k))
    (hCcofinal : ∀ k, ∃ j, coordinateFactor (S k) ⊆ (C j).carrier)
    (hDcofinal : ∀ k, ∃ j, coordinateFactor (T k) ⊆ (D j).carrier)
    (p : ∀ k, (C k).carrier ≃o (D k).carrier)
    (hp : ∀ i j (hij : i ≤ j) (b : (C i).carrier),
      (p j ⟨b.val, hCmono hij b.property⟩).val = (p i b).val) :
    ∃ Φ : coordinateFactor (⋃ k, S k) ≃o coordinateFactor (⋃ k, T k),
      ∀ k (b : (C k).carrier) (hb : b.val ∈ coordinateFactor (⋃ k, S k)),
        (Φ ⟨b.val, hb⟩).val = (p k b).val := by
  classical
  choose g hg using fun k => PresentedFactor.exists_extension (C k) (D k) (p k)
  have hgi : ∀ k, g k '' (C k).carrier = (D k).carrier :=
    fun k => extension_image (p k) (g k) (hg k)
  let F : CoherentSystem (Algebra I) (Algebra I) K := {
    source := fun k => positivePart (C k).carrier
    target := fun k => positivePart (D k).carrier
    source_mono := fun _ _ hij _ hb => ⟨hCmono hij hb.1, hb.2⟩
    target_mono := fun _ _ hij _ hb => ⟨hDmono hij hb.1, hb.2⟩
    iso := fun k => imageOntoOrderIso (g k) _ _ (image_positivePart (g k) _ _ (hgi k))
    coherent := by
      intro i j hij b
      change g j b.val = g i b.val
      rw [hg j ⟨b.val, hCmono hij b.property.1⟩, hg i ⟨b.val, b.property.1⟩]
      exact hp i j hij ⟨b.val, b.property.1⟩ }
  have hsd : RelativePositiveDense (⋃ k, S k) F.sourceUnion :=
    relativePositiveDense_iUnion_of_coordinate_factors (fun k => (C k).carrier) S hS
      (fun k _ hb => (hCupper k hb).mono (Set.subset_iUnion S k)) hCcofinal
  have htd : RelativePositiveDense (⋃ k, T k) F.targetUnion :=
    relativePositiveDense_iUnion_of_coordinate_factors (fun k => (D k).carrier) T hT
      (fun k _ hb => (hDupper k hb).mono (Set.subset_iUnion T k)) hDcofinal
  obtain ⟨Φ, hΦ⟩ := exists_relative_coherent_extension F _ _ hsd htd
  refine ⟨Φ, ?_⟩
  intro k b hb
  by_cases hbzero : b.val = ⊥
  · rw [coordinateFactorIso_map_zero Φ ⟨b.val, hb⟩ hbzero, ← hg k b, hbzero, (g k).map_bot]
  · have h := hΦ k ⟨b.val, b.property, bot_lt_iff_ne_bot.mpr hbzero⟩
    exact h.trans (hg k b)

end Scotts.Cohen
end Mod_Scotts_Cohen_CoordinateSandwichLimits

section Mod_Scotts_Cohen_FactorCounting
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Counting actual small factor carriers and their local maps

Ambient presentations have many redundant witnesses and are not counted.
Instead a countable sequence of complete generators determines the actual
carrier; images of those generators determine each actual local map.
-/

namespace Scotts.Cohen

universe u
variable {I : Type u}

structure CompleteCarrier {β : Type u} [CompleteBooleanAlgebra β] (C : Set β) : Prop where
  sup_mem : ∀ s : Set β, s ⊆ C → sSup s ∈ C
  inf_mem : ∀ s : Set β, s ⊆ C → sInf s ∈ C
  compl_mem : ∀ a ∈ C, aᶜ ∈ C

namespace CompleteCarrier

variable {β : Type u} [CompleteBooleanAlgebra β] {C : Set β} (h : CompleteCarrier C)
include h

theorem iSup_mem {J : Sort*} (f : J → β) (hf : ∀ j, f j ∈ C) : (⨆ j, f j) ∈ C := by
  simpa only [sSup_range] using h.sup_mem (Set.range f) (by rintro _ ⟨j, rfl⟩; exact hf j)

theorem iInf_mem {J : Sort*} (f : J → β) (hf : ∀ j, f j ∈ C) : (⨅ j, f j) ∈ C := by
  simpa only [sInf_range] using h.inf_mem (Set.range f) (by rintro _ ⟨j, rfl⟩; exact hf j)

theorem bot_mem : (⊥ : β) ∈ C := by
  simpa only [sSup_empty] using h.sup_mem ∅ (Set.empty_subset C)

theorem inf₂_mem {a b : β} (ha : a ∈ C) (hb : b ∈ C) : a ⊓ b ∈ C := by
  have hs : ({a, b} : Set β) ⊆ C := by
    intro c hc
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc
    rcases hc with rfl | rfl <;> assumption
  simpa using h.inf_mem {a, b} hs

end CompleteCarrier

theorem coordinateFactor_complete (s : Set I) : CompleteCarrier (coordinateFactor s) := by
  constructor
  · intro A hA
    rw [sSup_eq_iSup']
    exact Supports.boolean_iSup (fun a : A => hA a.property)
  · intro A hA
    rw [sInf_eq_iInf']
    exact Supports.boolean_iInf (fun a : A => hA a.property)
  · intro a ha
    change Supports s (aᶜ : Algebra I).val
    rw [Flypitch.RegularOpens.compl_val]
    exact ha.perp

theorem complete_image {β : Type u} [CompleteBooleanAlgebra β]
    (C : Set β) (hC : CompleteCarrier C) (g : β ≃o β) : CompleteCarrier (g '' C) := by
  have hinv : ∀ a ∈ g '' C, g.symm a ∈ C := by
    rintro a ⟨b, hb, rfl⟩
    simpa only [OrderIso.symm_apply_apply] using hb
  constructor
  · intro A hA
    refine ⟨g.symm (sSup A), ?_, g.apply_symm_apply _⟩
    rw [sSup_eq_iSup', OrderIso.map_iSup]
    exact hC.iSup_mem _ (fun a : A => hinv a.val (hA a.property))
  · intro A hA
    refine ⟨g.symm (sInf A), ?_, g.apply_symm_apply _⟩
    rw [sInf_eq_iInf', OrderIso.map_iInf]
    exact hC.iInf_mem _ (fun a : A => hinv a.val (hA a.property))
  · intro a ha
    refine ⟨g.symm (aᶜ), ?_, g.apply_symm_apply _⟩
    rw [map_compl']
    exact hC.compl_mem _ (hinv a ha)

theorem coordinateFactor_least {s : Set I} {C : Set (Algebra I)}
    (hC : CompleteCarrier C) (hbits : ∀ i ∈ s, coordinateBit i ∈ C) : coordinateFactor s ⊆ C := by
  intro b hb
  rw [eq_iSup_supported_conditions b hb]
  apply hC.iSup_mem
  intro p
  rw [Condition.value_eq_bits]
  apply hC.inf₂_mem
  · exact hC.iInf_mem _ (fun i => hbits i.val (p.property.1 (Or.inl i.property)))
  · exact hC.iInf_mem _ (fun i => hC.compl_mem _ (hbits i.val (p.property.1 (Or.inr i.property))))

namespace PresentedFactor

theorem complete (p : PresentedFactor I) : CompleteCarrier p.carrier :=
  complete_image _ (coordinateFactor_complete p.coordinates) p.presentation

theorem least (p : PresentedFactor I) {C : Set (Algebra I)}
    (hC : CompleteCarrier C)
    (hbits : ∀ i ∈ p.coordinates, p.presentation (coordinateBit i) ∈ C) : p.carrier ⊆ C := by
  have hpre : CompleteCarrier (p.presentation.symm '' C) := complete_image C hC p.presentation.symm
  have hle : coordinateFactor p.coordinates ⊆ p.presentation.symm '' C :=
    coordinateFactor_least hpre (fun i hi =>
      ⟨p.presentation (coordinateBit i), hbits i hi, p.presentation.symm_apply_apply _⟩)
  rintro a ⟨b, hb, rfl⟩
  obtain ⟨c, hc, hcb⟩ := hle hb
  rw [← hcb, OrderIso.apply_symm_apply]
  exact hc

/-- Padding by bottom makes the generator set nonempty even for the trivial factor. -/
def generators (p : PresentedFactor I) : Set (Algebra I) :=
  insert ⊥ ((fun i => p.presentation (coordinateBit i)) '' p.coordinates)

theorem generators_countable (p : PresentedFactor I) : p.generators.Countable :=
  (p.countable_coordinates.image _).insert _

theorem generators_nonempty (p : PresentedFactor I) : p.generators.Nonempty :=
  ⟨⊥, Set.mem_insert _ _⟩

theorem generators_subset (p : PresentedFactor I) : p.generators ⊆ p.carrier := by
  intro a ha
  rcases ha with rfl | ⟨i, hi, rfl⟩
  · exact p.complete.bot_mem
  · exact ⟨coordinateBit i, coordinateBit_supported hi, rfl⟩

noncomputable def generatorSequence (p : PresentedFactor I) : ℕ → Algebra I :=
  (p.generators_countable.exists_eq_range p.generators_nonempty).choose

theorem generatorSequence_range (p : PresentedFactor I) :
    Set.range p.generatorSequence = p.generators :=
  (p.generators_countable.exists_eq_range p.generators_nonempty).choose_spec.symm

theorem generatorSequence_mem (p : PresentedFactor I) (n : ℕ) :
    p.generatorSequence n ∈ p.carrier :=
  p.generators_subset (p.generatorSequence_range ▸ Set.mem_range_self n)

theorem generatorSequence_least (p : PresentedFactor I) {C : Set (Algebra I)}
    (hC : CompleteCarrier C) (hseq : ∀ n, p.generatorSequence n ∈ C) : p.carrier ⊆ C := by
  apply p.least hC
  intro i hi
  have hmem : p.presentation (coordinateBit i) ∈ p.generators := Or.inr ⟨i, hi, rfl⟩
  rw [← p.generatorSequence_range] at hmem
  obtain ⟨n, hn⟩ := hmem
  exact hn ▸ hseq n

end PresentedFactor

/-- Actual carriers, with existence of a presentation as a proposition only. -/
def SmallFactor (I : Type u) :=
  {C : Set (Algebra I) // ∃ p : PresentedFactor I, p.carrier = C}

namespace SmallFactor

noncomputable def presentation (C : SmallFactor I) : PresentedFactor I := C.property.choose

theorem presentation_carrier (C : SmallFactor I) : C.presentation.carrier = C.val :=
  C.property.choose_spec

theorem complete (C : SmallFactor I) : CompleteCarrier C.val :=
  C.presentation_carrier ▸ C.presentation.complete

noncomputable def code (C : SmallFactor I) : ℕ → Algebra I := C.presentation.generatorSequence

theorem code_mem (C : SmallFactor I) (n : ℕ) : C.code n ∈ C.val :=
  C.presentation_carrier ▸ C.presentation.generatorSequence_mem n

theorem code_least (C : SmallFactor I) {D : Set (Algebra I)}
    (hD : CompleteCarrier D) (hcode : ∀ n, C.code n ∈ D) : C.val ⊆ D := by
  rw [← C.presentation_carrier]
  exact C.presentation.generatorSequence_least hD hcode

theorem code_injective : Function.Injective (code : SmallFactor I → ℕ → Algebra I) := by
  intro C D h
  apply Subtype.ext
  apply Set.Subset.antisymm
  · exact C.code_least D.complete (fun n => h ▸ D.code_mem n)
  · exact D.code_least C.complete (fun n => h ▸ C.code_mem n)

end SmallFactor

theorem sequence_cardinal_le_continuum {β : Type u}
    (hβ : Cardinal.mk β ≤ Cardinal.continuum) :
    Cardinal.mk (ℕ → β) ≤ Cardinal.continuum := by
  calc
    Cardinal.mk (ℕ → β) = Cardinal.mk β ^ Cardinal.aleph0 := by
      simp only [Cardinal.mk_arrow, Cardinal.mk_nat, Cardinal.lift_id', Cardinal.lift_aleph0]
    _ ≤ Cardinal.continuum ^ Cardinal.aleph0 := Cardinal.power_le_power_right hβ
    _ = Cardinal.continuum := Cardinal.continuum_power_aleph0

theorem smallFactor_cardinal_le_continuum [Infinite I]
    (hI : Cardinal.mk I ≤ Cardinal.continuum) :
    Cardinal.mk (SmallFactor I) ≤ Cardinal.continuum :=
  (Cardinal.mk_le_of_injective SmallFactor.code_injective).trans
    (sequence_cardinal_le_continuum (algebra_cardinal_le_continuum hI))

theorem complete_equalizer {β : Type u} [CompleteBooleanAlgebra β] (g h : β ≃o β) :
    CompleteCarrier {b | g b = h b} := by
  constructor
  · intro A hA
    change g (sSup A) = h (sSup A)
    rw [sSup_eq_iSup', OrderIso.map_iSup, OrderIso.map_iSup]
    exact iSup_congr (fun a : A => hA a.property)
  · intro A hA
    change g (sInf A) = h (sInf A)
    rw [sInf_eq_iInf', OrderIso.map_iInf, OrderIso.map_iInf]
    exact iInf_congr (fun a : A => hA a.property)
  · intro a ha
    change g aᶜ = h aᶜ
    rw [map_compl', map_compl', show g a = h a from ha]

namespace SmallFactor

theorem exists_extension [Uncountable I] (C D : SmallFactor I)
    (σ : C.val ≃o D.val) :
    ∃ g : Algebra I ≃o Algebra I, ∀ a : C.val, g a.val = (σ a).val := by
  rcases C with ⟨C, ⟨p, rfl⟩⟩
  rcases D with ⟨D, ⟨q, rfl⟩⟩
  exact p.exists_extension q σ

noncomputable def localMapCode (C D : SmallFactor I) (σ : C.val ≃o D.val) : ℕ → Algebra I :=
  fun n => (σ ⟨C.code n, C.code_mem n⟩).val

theorem localMapCode_injective [Uncountable I] (C D : SmallFactor I) :
    Function.Injective (localMapCode C D) := by
  intro σ τ hcode
  obtain ⟨g, hg⟩ := C.exists_extension D σ
  obtain ⟨h, hh⟩ := C.exists_extension D τ
  have hseq : ∀ n, g (C.code n) = h (C.code n) := by
    intro n
    rw [hg ⟨C.code n, C.code_mem n⟩, hh ⟨C.code n, C.code_mem n⟩]
    exact congrFun hcode n
  have heq : C.val ⊆ {b | g b = h b} := C.code_least (complete_equalizer g h) hseq
  apply OrderIso.ext
  funext a
  apply Subtype.ext
  rw [← hg a, ← hh a]
  exact heq a.property

end SmallFactor

/-- Both carriers are part of the data; their presentation witnesses are not. -/
def LocalIso (I : Type u) := Σ C : SmallFactor I, Σ D : SmallFactor I, C.val ≃o D.val

noncomputable def localIsoCode (f : LocalIso I) :
    (ℕ → Algebra I) × ((ℕ → Algebra I) × (ℕ → Algebra I)) :=
  (f.1.code, f.2.1.code, SmallFactor.localMapCode f.1 f.2.1 f.2.2)

theorem localIsoCode_injective [Uncountable I] :
    Function.Injective (localIsoCode : LocalIso I → _) := by
  rintro ⟨C, D, σ⟩ ⟨C', D', τ⟩ heq
  have hC : C = C' := SmallFactor.code_injective (congrArg Prod.fst heq)
  subst C'
  have hD : D = D' := SmallFactor.code_injective (congrArg (fun a => a.2.1) heq)
  subst D'
  have hστ : σ = τ := SmallFactor.localMapCode_injective C D
    (congrArg (fun a => a.2.2) heq)
  subst τ
  rfl

theorem localIso_cardinal_le_continuum [Uncountable I]
    (hI : Cardinal.mk I ≤ Cardinal.continuum) :
    Cardinal.mk (LocalIso I) ≤ Cardinal.continuum := by
  have hs := sequence_cardinal_le_continuum (algebra_cardinal_le_continuum hI)
  apply (Cardinal.mk_le_of_injective localIsoCode_injective).trans
  simp only [Cardinal.mk_prod, Cardinal.lift_id]
  simpa only [Cardinal.continuum_mul_self] using mul_le_mul' hs (mul_le_mul' hs hs)

theorem localIso_sequences_cardinal_le_continuum [Uncountable I]
    (hI : Cardinal.mk I ≤ Cardinal.continuum) :
    Cardinal.mk (ℕ → LocalIso I) ≤ Cardinal.continuum :=
  sequence_cardinal_le_continuum (localIso_cardinal_le_continuum hI)

theorem smallFactor_cardinal_le_aleph_one [Infinite I]
    (hCH : Cardinal.continuum.{u} = Cardinal.aleph 1)
    (hI : Cardinal.mk I ≤ Cardinal.aleph 1) :
    Cardinal.mk (SmallFactor I) ≤ Cardinal.aleph 1 := by
  have h := smallFactor_cardinal_le_continuum (I := I)
    (show Cardinal.mk I ≤ Cardinal.continuum.{u} by rw [hCH]; exact hI)
  exact h.trans_eq hCH

theorem localIso_cardinal_le_aleph_one [Uncountable I]
    (hCH : Cardinal.continuum.{u} = Cardinal.aleph 1)
    (hI : Cardinal.mk I ≤ Cardinal.aleph 1) :
    Cardinal.mk (LocalIso I) ≤ Cardinal.aleph 1 := by
  have h := localIso_cardinal_le_continuum (I := I)
    (show Cardinal.mk I ≤ Cardinal.continuum.{u} by rw [hCH]; exact hI)
  exact h.trans_eq hCH

end Scotts.Cohen
end Mod_Scotts_Cohen_FactorCounting

section Mod_Scotts_Cohen_PartialAutomorphisms
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Countable coordinate partial automorphisms

Partial maps are actual automorphisms of complete coordinate factors. Increasing countable
chains have completed unions, including empty predecessor families with a specified base.
-/

namespace Scotts.Cohen

universe u v
variable {I : Type u}

structure CoordinatePartialAuto (I : Type u) where
  coordinates : Set I
  countable_coordinates : coordinates.Countable
  iso : coordinateFactor coordinates ≃o coordinateFactor coordinates

namespace CoordinatePartialAuto

def Extends (q p : CoordinatePartialAuto I) : Prop :=
  ∃ h : p.coordinates ⊆ q.coordinates,
    ∀ b : coordinateFactor p.coordinates,
      (q.iso (includeCoordinateFactor h b)).val = (p.iso b).val

theorem extends_refl (p : CoordinatePartialAuto I) : p.Extends p := ⟨Set.Subset.rfl, fun _ => rfl⟩

theorem Extends.trans {p q r : CoordinatePartialAuto I}
    (hpq : r.Extends q) (hqp : q.Extends p) : r.Extends p := by
  obtain ⟨hqr, hqrmap⟩ := hpq
  obtain ⟨hpq, hpqmap⟩ := hqp
  refine ⟨hpq.trans hqr, ?_⟩
  intro b
  exact (hqrmap (includeCoordinateFactor hpq b)).trans (hpqmap b)

theorem Extends.coordinates {p q : CoordinatePartialAuto I} (h : q.Extends p) :
    p.coordinates ⊆ q.coordinates := h.choose

theorem Extends.apply {p q : CoordinatePartialAuto I} (h : q.Extends p)
    (b : coordinateFactor p.coordinates) (hb : b.val ∈ coordinateFactor q.coordinates) :
    (q.iso ⟨b.val, hb⟩).val = (p.iso b).val := h.choose_spec b

/-- Completion of a coherent countable directed family of partial automorphisms. -/
noncomputable def directedUnion {K : Type v} [SemilatticeSup K] [Nonempty K] [Countable K]
    (p : K → CoordinatePartialAuto I)
    (hmono : ∀ ⦃i j⦄, i ≤ j → (p j).Extends (p i)) : CoordinatePartialAuto I where
  coordinates := ⋃ k, (p k).coordinates
  countable_coordinates := Set.countable_iUnion (fun k => (p k).countable_coordinates)
  iso := (exists_coordinate_union_auto (fun k => (p k).coordinates)
    (fun _ _ hij => (hmono hij).coordinates) (fun k => (p k).iso)
    (fun _ _ hij b => (hmono hij).apply b _)).choose

theorem directedUnion_extends {K : Type v} [SemilatticeSup K] [Nonempty K] [Countable K]
    (p : K → CoordinatePartialAuto I)
    (hmono : ∀ ⦃i j⦄, i ≤ j → (p j).Extends (p i)) (k : K) :
    (directedUnion p hmono).Extends (p k) := by
  refine ⟨Set.subset_iUnion (fun k => (p k).coordinates) k, ?_⟩
  exact (exists_coordinate_union_auto (fun k => (p k).coordinates)
    (fun _ _ hij => (hmono hij).coordinates) (fun k => (p k).iso)
    (fun _ _ hij b => (hmono hij).apply b _)).choose_spec k

section UnionWithBase

variable {K : Type v} [LinearOrder K] [Countable K]
variable (p₀ : CoordinatePartialAuto I) (p : K → CoordinatePartialAuto I)
variable (hbase : ∀ k, (p k).Extends p₀)
variable (hmono : ∀ ⦃i j⦄, i ≤ j → (p j).Extends (p i))

def familyWithBase : WithBot K → CoordinatePartialAuto I := WithBot.recBotCoe p₀ p

include hbase hmono in
omit [Countable K] in
theorem familyWithBase_monotone : ∀ ⦃i j : WithBot K⦄, i ≤ j →
    (familyWithBase p₀ p j).Extends (familyWithBase p₀ p i) := by
  intro i j hij
  cases i using WithBot.recBotCoe with
  | bot =>
    cases j using WithBot.recBotCoe with
    | bot => exact p₀.extends_refl
    | coe j => exact hbase j
  | coe i =>
    cases j using WithBot.recBotCoe with
    | bot => simp at hij
    | coe j => exact hmono (WithBot.coe_le_coe.mp hij)

/-- Completed predecessor union with a base, also defined when there are no predecessors. -/
noncomputable def unionWithBase : CoordinatePartialAuto I :=
  directedUnion (familyWithBase p₀ p) (familyWithBase_monotone p₀ p hbase hmono)

theorem unionWithBase_extends_base : (unionWithBase p₀ p hbase hmono).Extends p₀ :=
  directedUnion_extends _ _ (⊥ : WithBot K)

theorem unionWithBase_extends (k : K) : (unionWithBase p₀ p hbase hmono).Extends (p k) :=
  directedUnion_extends _ _ (k : WithBot K)

end UnionWithBase

/-- Cover any prescribed countable set of additional coordinates in one coherent step. -/
theorem exists_extension_covering [Uncountable I] (p : CoordinatePartialAuto I)
    (s : Set I) (hs : s.Countable) :
    ∃ q : CoordinatePartialAuto I, q.Extends p ∧ s ⊆ q.coordinates := by
  obtain ⟨g, hg⟩ := exists_countable_coordinateFactor_extension
    p.coordinates p.coordinates p.countable_coordinates p.countable_coordinates p.iso
  obtain ⟨t, ht, hpst, hinv⟩ := exists_countable_invariant_coordinateFactor
    {g} (Set.countable_singleton g) (p.coordinates ∪ s) (p.countable_coordinates.union hs)
  have hpt : p.coordinates ⊆ t := Set.subset_union_left.trans hpst
  let q : CoordinatePartialAuto I := ⟨t, ht, imageOntoOrderIso g _ _ (hinv g rfl)⟩
  exact ⟨q, ⟨hpt, hg⟩, Set.subset_union_right.trans hpst⟩

/-- Complete a coherent directed chain to a full ambient automorphism, using the identity
outside its coordinate union. Neither countability of the chain nor coordinate coverage is
required at this last completion. -/
theorem exists_full_extension {K : Type v} [SemilatticeSup K] [Nonempty K]
    (p : K → CoordinatePartialAuto I)
    (hmono : ∀ ⦃i j⦄, i ≤ j → (p j).Extends (p i)) :
    ∃ g : Algebra I ≃o Algebra I,
      ∀ k (b : coordinateFactor (p k).coordinates), g b.val = ((p k).iso b).val := by
  obtain ⟨g, hg, _, _⟩ := exists_coordinate_union_extension
    (fun k => (p k).coordinates) (fun _ _ hij => (hmono hij).coordinates)
    (fun k => (p k).iso) (fun _ _ hij b => (hmono hij).apply b _)
  exact ⟨g, hg⟩

end CoordinatePartialAuto
end Scotts.Cohen
end Mod_Scotts_Cohen_PartialAutomorphisms

section Mod_Scotts_Cohen_ProjectionSplitting
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! Fresh coordinates split quotient conditions without changing their
projection onto an arbitrary supported complete subalgebra. This is the first
relative atomlessness step toward absorbing a countably dense quotient into a
Cohen factor. The subalgebra need not itself be a coordinate factor. -/

namespace Scotts.Cohen

open Set Scotts.Forcing Flypitch.RegularOpens

variable {I β : Type} [CompleteBooleanAlgebra β]

/-- Intersecting with an independent positive value cannot make a false
inequality between supported values true. -/
theorem le_of_independent_inf_le (s : Set I) {a b c : Algebra I}
    (ha : Supports s a.val) (hc : Supports s c.val)
    (hb : Supports sᶜ b.val) (hbp : ⊥ < b) (h : a ⊓ b ≤ c) : a ≤ c := by
  by_contra hn
  have hap : ⊥ < a ⊓ cᶜ := by
    apply bot_lt_iff_ne_bot.mpr
    intro hz
    apply hn
    calc
      a = (a ⊓ c) ⊔ (a ⊓ cᶜ) := sup_inf_inf_compl.symm
      _ = a ⊓ c := by rw [hz, sup_bot_eq]
      _ ≤ c := inf_le_right
  have hac : Supports s (a ⊓ cᶜ).val := by
    apply Supports.inter ha
    rw [compl_val]
    exact hc.perp
  have hpos := supported_inf_pos disjoint_compl_right hac hb hap hbp
  have hle : (a ⊓ cᶜ) ⊓ b ≤ c :=
    (inf_le_inf_right b inf_le_left).trans h
  exact not_le_of_gt hpos ((le_inf hle (inf_le_left.trans inf_le_right)).trans_eq inf_compl_eq_bot)

/-- Relative projection is unchanged by a positive independent restriction. -/
theorem projection_inf_independent (j : CompleteLatticeHom β (Algebra I))
    (s : Set I) (hj : ∀ b : β, Supports s (j b).val)
    {a c : Algebra I} (ha : Supports s a.val) (hc : Supports sᶜ c.val) (hcp : ⊥ < c) :
    completeProjection j (a ⊓ c) = completeProjection j a := by
  apply le_antisymm
  · exact projection_mono j inf_le_left
  · apply (projection_gc j _ _).mpr
    exact le_of_independent_inf_le s ha (hj _) hc hcp (le_embed_projection j _)

theorem coordinateBit_pos (i : I) : ⊥ < coordinateBit i :=
  bot_lt_iff.mpr ⟨Set.univ, Set.mem_univ i⟩

theorem compl_coordinateBit_pos (i : I) : ⊥ < (coordinateBit i)ᶜ :=
  bot_lt_iff.mpr ⟨∅, (mem_compl_coordinateBit i ∅).mpr (by simp)⟩

/-- Both halves of a fresh-coordinate split have exactly the original
projection. Consequently both are nonzero whenever the original value is. -/
theorem fresh_coordinate_projection_split (j : CompleteLatticeHom β (Algebra I))
    (s : Set I) (hj : ∀ b : β, Supports s (j b).val)
    (a : Algebra I) (ha : Supports s a.val) (i : I) (hi : i ∉ s) :
    completeProjection j (a ⊓ coordinateBit i) = completeProjection j a ∧
      completeProjection j (a ⊓ (coordinateBit i)ᶜ) = completeProjection j a := by
  have hs : Supports sᶜ (coordinateBit i).val := coordinateBit_supported hi
  refine ⟨projection_inf_independent j s hj ha hs (coordinateBit_pos i), ?_⟩
  apply projection_inf_independent j s hj ha _ (compl_coordinateBit_pos i)
  rw [compl_val]
  exact hs.perp

theorem fresh_coordinate_split_positive (s : Set I) (a : Algebra I)
    (ha : Supports s a.val) (hap : ⊥ < a) (i : I) (hi : i ∉ s) :
    ⊥ < a ⊓ coordinateBit i ∧ ⊥ < a ⊓ (coordinateBit i)ᶜ := by
  have hs : Supports sᶜ (coordinateBit i).val := coordinateBit_supported hi
  refine ⟨supported_inf_pos disjoint_compl_right ha hs hap (coordinateBit_pos i), ?_⟩
  apply supported_inf_pos disjoint_compl_right ha _ hap (compl_coordinateBit_pos i)
  rw [compl_val]
  exact hs.perp

end Scotts.Cohen
end Mod_Scotts_Cohen_ProjectionSplitting

section Mod_Scotts_Cohen_RelativeGenericity
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! A coordinate Cohen real meets Boolean-valued dense families supported on
the complementary coordinates. Unlike original-ground cover genericity, the
family may vary with the entire complementary generic. The proof uses actual
positive rectangles and Boolean coefficients, without an intermediate-model
or hereditary-support axiom. -/

namespace Scotts.Cohen

open Set bSet Scotts.Forcing Flypitch.RegularOpens OpenReading
open scoped Flypitch

variable {I : Type}

/-- The coordinate real meets every dense finite-condition family whose
membership coefficients are supported away from its coordinates. -/
theorem coordinateReal_meets_supported_dense (e : ℕ ↪ I)
    (d : Condition ℕ → Algebra I)
    (hs : ∀ q, Supports (Set.range e)ᶜ (d q).val)
    (hdense : ∀ p : Condition ℕ,
      (⨆ q : {q : Condition ℕ // q.value ≤ p.value}, d q.val) = ⊤) :
    (⨆ q : Condition ℕ, d q ⊓ coordinateRealHom e q.value) = ⊤ := by
  classical
  let s : Set I := Set.range e
  let j := coordinateRealHom e
  let k := cohenReindex (Equiv.ofInjective e e.injective)
  let hit : Algebra I := ⨆ q : Condition ℕ, d q ⊓ j q.value
  apply top_unique
  by_contra h
  have hh : ⊥ < hitᶜ := by
    apply bot_lt_iff_ne_bot.mpr
    intro hz
    have he : hit = ⊤ := by
      apply compl_injective
      simpa only [compl_top] using hz
    exact h he.ge
  obtain ⟨⟨_, ⟨ab, rfl⟩⟩, hab⟩ := (positiveDense_rectangles s).dense hitᶜ hh
  have ha : ⊥ < k.symm ab.1.val := by
    simpa only [map_bot] using k.symm.strictMono ab.1.property
  obtain ⟨p, hp⟩ := exists_condition_below ha
  let c : Algebra I := coordinateEmbed (sᶜ) ab.2.val
  have hcpos : ⊥ < c := (coordinateEmbed_pos_iff (sᶜ) _).mpr ab.2.property
  have hcs : Supports sᶜ c.val := coordinateProjection_preimage_supported _ _
  have hex : ∃ q : {q : Condition ℕ // q.value ≤ p.value}, ⊥ < c ⊓ d q.val := by
    by_contra hn
    have hz : ∀ q : {q : Condition ℕ // q.value ≤ p.value}, c ⊓ d q.val = ⊥ := by
      intro q
      apply not_ne_iff.mp
      intro hne
      exact hn ⟨q, bot_lt_iff_ne_bot.mpr hne⟩
    have hc0 : c = ⊥ := by
      calc
        c = c ⊓ ⊤ := (inf_top_eq c).symm
        _ = c ⊓ (⨆ q : {q : Condition ℕ // q.value ≤ p.value}, d q.val) := by
          rw [hdense p]
        _ = ⨆ q : {q : Condition ℕ // q.value ≤ p.value}, c ⊓ d q.val := inf_iSup_eq _ _
        _ = ⊥ := by simp only [hz, iSup_bot]
    exact (ne_of_gt hcpos) hc0
  obtain ⟨q, hqpos⟩ := hex
  have hjpos : ⊥ < j q.val.value := by
    apply bot_lt_iff_ne_bot.mpr
    intro hz
    have hzero : q.val.value = ⊥ := (coordinateRealHom_injective e)
      (hz.trans (map_bot j).symm)
    exact (ne_of_gt q.val.value_pos) hzero
  have hjs : Supports s (j q.val.value).val :=
    coordinateProjection_preimage_supported _ _
  have hgpos : ⊥ < j q.val.value ⊓ (c ⊓ d q.val) :=
    supported_inf_pos disjoint_compl_right hjs (hcs.inter (hs q.val)) hjpos hqpos
  have hjle : j q.val.value ≤ coordinateEmbed s ab.1.val := by
    apply coordinateEmbed_mono
    exact (k.monotone (q.property.trans hp)).trans_eq (k.apply_symm_apply _)
  have hrect : j q.val.value ⊓ (c ⊓ d q.val) ≤ rectangleValue s ab :=
    le_inf (inf_le_left.trans hjle) (inf_le_right.trans inf_le_left)
  have hhit : j q.val.value ⊓ (c ⊓ d q.val) ≤ hit :=
    (le_inf (inf_le_right.trans inf_le_right) inf_le_left).trans
      (le_iSup (fun q : Condition ℕ => d q ⊓ j q.value) q.val)
  exact not_le_of_gt hgpos ((le_inf hhit (hrect.trans hab)).trans_eq inf_compl_eq_bot)

/-- The dense-family coefficients can be the actual membership truth values
of a name for a set of finite-pattern codes. Its internal open reading at the
fresh coordinate real is then forced true. -/
theorem coordinateReal_meets_dense_name (e : ℕ ↪ I) (D : bSet (Algebra I))
    (hs : ∀ q : Condition ℕ,
      Supports (Set.range e)ᶜ (check (conditionCode q) ∈ᴮ D).val)
    (hdense : ∀ p : Condition ℕ,
      (⨆ q : {q : Condition ℕ // q.value ≤ p.value}, check (conditionCode q.val) ∈ᴮ D) = ⊤) :
    (⊤ : Algebra I) ≤ openValue D (coordinateReal e) := by
  rw [← coordinateReal_meets_supported_dense e _ hs hdense]
  apply iSup_le
  intro q
  apply le_iSup_of_le (check (finiteCode q.positive))
  apply le_iSup_of_le (check (finiteCode q.negative))
  apply le_inf
  · have he : (⊤ : Algebra I) ≤ check (conditionCode q) =ᴮ
        pair (check (finiteCode q.positive)) (check (finiteCode q.negative)) := check_pset_pair
    exact mem_congr (le_top.trans he) bv_refl inf_le_left
  · rw [patternValue_of_hom_bits (coordinateRealHom e) (coordinateReal e)
      (fun n => by rw [coordinateReal, nameBits_realName, coordinateRealHom_coordinateBit])]
    exact inf_le_right

end Scotts.Cohen
end Mod_Scotts_Cohen_RelativeGenericity

section Mod_Scotts_Forcing_InvariantPresentationDefinition
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! An invariant name is uniquely described by its ground evaluation code and
the fixed ground Boolean tables, using the original-ground predicate. This is a
definition in the extension. It does not place the defined set in the ground or
assert elimination of the ground parameters or the additional ground predicate. -/

namespace Scotts.Forcing.EvaluationCertificates

open bSet
open scoped Flypitch

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

/-- Choose a generic presentation generating the universe from ground codes,
then evaluate the specified code in that presentation. -/
noncomputable def presentationDefinitionValue (c y : bSet β) : β :=
  ⨆ H : bSet β, genericPresentationValue H ⊓
    (generatesValue H ⊓ evaluatesValue H c y)

/-- Every internally admitted presentation defines the same arbitrary-rank
invariant name. Conversely the canonical generic presentation witnesses the
definition. The resulting Boolean truth value is exactly equality with `x`. -/
theorem invariant_presentation_definition_value
    (x : bSet β) (hx : ∀ σ : β ≃o β, (⊤ : β) ≤ mapName σ x =ᴮ x)
    (y : bSet β) : presentationDefinitionValue (check (nameCode x)) y = y =ᴮ x := by
  apply le_antisymm
  · apply iSup_le
    intro H
    let p := genericPresentationValue H ⊓
      (generatesValue H ⊓ evaluatesValue H (check (nameCode x)) y)
    have hpH : p ≤ genericPresentationValue H := inf_le_left
    obtain ⟨K, hK, hHK⟩ := exists_global_generic_presentation H p hpH
    have hgen : p ≤ generatesValue K :=
      (le_inf hHK (inf_le_right.trans inf_le_left)).trans (generates_ext_filter H K)
    have heval : p ≤ evaluatesValue K (check (nameCode x)) y :=
      (le_inf hHK (inf_le_right.trans inf_le_right)).trans
        (evaluates_ext_filter (check (nameCode x)) y H K)
    rw [evaluates_check_value K y (nameCode x) hK.1] at heval
    exact bv_trans heval (invariant_evaluation_eq_of_internal_generation x hx K hK p hgen)
  · apply le_iSup_of_le (genericFilterName (β := β))
    apply le_inf (le_top.trans GenericPresentationFormula.genericFilterName_value)
    apply le_inf (le_top.trans genericFilterName_generates)
    rw [evaluates_generic_nameCode]

end Scotts.Forcing.EvaluationCertificates
end Mod_Scotts_Forcing_InvariantPresentationDefinition

section Mod_Scotts_Forcing_RelativeSameExtension
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! Same-extension descent relative to a ground family of Boolean values. The
parameter `R` reads the canonical generic on that family; only automorphisms
fixing those Boolean values are required to fix the arbitrary-rank target name. -/

namespace Scotts.Forcing

open bSet Lattice
open scoped Flypitch

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

noncomputable def factorAgreementValue (S : Set β) (R H : bSet β) : β :=
  ⨅ b : S, _root_.biimp (check (coefficientCode b.val) ∈ᴮ H)
    (check (coefficientCode b.val) ∈ᴮ R)

theorem factorAgreement_ext_filter (S : Set β) (R : bSet β) :
    B_ext (factorAgreementValue S R : bSet β → β) :=
  B_ext_iInf (h := fun _ => B_ext_inf
    (B_ext_imp (h₁ := B_ext_mem_right) (h₂ := B_ext_const))
    (B_ext_imp (h₁ := B_ext_const) (h₂ := B_ext_mem_right)))

theorem canonical_factorAgreement (S : Set β) (R : bSet β)
    (hR : ∀ b : S, check (coefficientCode b.val) ∈ᴮ R = b.val) :
    (⊤ : β) ≤ factorAgreementValue S R genericFilterName := by
  apply le_iInf
  intro b
  rw [code_mem_genericFilterName, hR]
  apply bv_biimp_iff.mpr
  intro Γ hΓ
  exact Iff.rfl

theorem factorAgreement_fixed (S : Set β) (R H : bSet β)
    (hR : ∀ b : S, check (coefficientCode b.val) ∈ᴮ R = b.val)
    (h : (⊤ : β) ≤ factorAgreementValue S R H) :
    ∀ b : S, check (coefficientCode b.val) ∈ᴮ H = b.val := by
  intro b
  have hh := h.trans (iInf_le _ b)
  rw [hR b] at hh
  exact le_antisymm ((bv_biimp_iff.mp hh le_top).mp le_rfl)
    ((bv_biimp_iff.mp hh le_top).mpr le_rfl)

/-- Mixing makes both genericity and factor agreement global, while preserving
the candidate presentation on the condition where it was admitted. -/
theorem exists_global_generic_agreeing (S : Set β) (R H : bSet β)
    (hR : ∀ b : S, check (coefficientCode b.val) ∈ᴮ R = b.val)
    (p : β) (hH : p ≤ genericPresentationValue H) (hA : p ≤ factorAgreementValue S R H) :
    ∃ K : bSet β, IsGenericPresentation K ∧
      (∀ b : S, check (coefficientCode b.val) ∈ᴮ K = b.val) ∧ p ≤ H =ᴮ K := by
  let K := two_term_mixture p pᶜ inf_compl_eq_bot H genericFilterName
  obtain ⟨hKH, hKG⟩ := mixing_lemma_two_term p pᶜ inf_compl_eq_bot H
    (genericFilterName (β := β))
  let ψ : bSet β → β := fun F => genericPresentationValue F ⊓ factorAgreementValue S R F
  have hψ : B_ext ψ := B_ext_inf (GenericPresentationFormula.value_ext _ _ _ _)
    (factorAgreement_ext_filter S R)
  have hcanonical : (⊤ : β) ≤ ψ genericFilterName :=
    le_inf GenericPresentationFormula.genericFilterName_value (canonical_factorAgreement S R hR)
  have hpK : p ≤ ψ K := (le_inf (bv_symm hKH) (le_inf hH hA)).trans (hψ H K)
  have hpcK : pᶜ ≤ ψ K :=
    (le_inf (bv_symm hKG) (le_top.trans hcanonical)).trans (hψ genericFilterName K)
  have hK : (⊤ : β) ≤ ψ K := by
    rw [← sup_compl_eq_top (x := p)]
    exact sup_le hpK hpcK
  exact ⟨K, GenericPresentationFormula.isGenericPresentation_of_value K (hK.trans inf_le_left),
    factorAgreement_fixed S R K hR (hK.trans inf_le_right), bv_symm hKH⟩

theorem exists_local_factor_fixing_generic_of_reconstruction
    (S : Set β) (H : bSet β) (hH : IsGenericPresentation H)
    (hfix : ∀ b : S, check (coefficientCode b.val) ∈ᴮ H = b.val)
    (c : PSet) (p : β) (hp : ⊥ < p) (hc : p ≤ evalCode H c =ᴮ genericFilterName) :
    ∃ q : β, ⊥ < q ∧ q ≤ p ∧ ∃ σ : β ≃o β,
      (∀ b : S, σ b.val = b.val) ∧ q ≤ H =ᴮ mapName σ genericFilterName := by
  let j := genericPresentationHom H hH
  obtain ⟨q, hq, hqp, σ, hσ, hσfix⟩ :=
    exists_local_auto_fixing_of_local_surjective j p (ne_of_gt hp)
      (local_surjective_of_evaluation_reconstruction j H (fun _ => rfl) c p hc)
  refine ⟨q, bot_lt_iff_ne_bot.mpr hq, hqp, σ, fun b => hσfix b.val (hfix b), ?_⟩
  apply eq_of_coefficient_membership_agreement H (mapName σ genericFilterName) q
    (le_top.trans hH.1) (le_top.trans (mapName_genericFilterName_subset_carrier σ))
  intro b
  rw [code_mem_mapped_genericFilterName]
  exact hσ b

theorem relative_invariant_evaluation_of_reconstruction
    (S : Set β) (x : bSet β)
    (hx : ∀ σ : β ≃o β, (∀ b : S, σ b.val = b.val) → (⊤ : β) ≤ mapName σ x =ᴮ x)
    (H : bSet β) (hH : IsGenericPresentation H)
    (hfix : ∀ b : S, check (coefficientCode b.val) ∈ᴮ H = b.val)
    (c : PSet) (p : β) (hc : p ≤ evalCode H c =ᴮ genericFilterName) :
    p ≤ evalCode H (nameCode x) =ᴮ x := by
  apply FiniteCheck.le_of_locally_le
  intro Γ hΓ hΓp
  obtain ⟨Δ, hΔ, hΔΓ, σ, hσfix, hσ⟩ :=
    exists_local_factor_fixing_generic_of_reconstruction S H hH hfix c Γ hΓ (hΓp.trans hc)
  have h₁ := evalCode_filter_congr H (mapName σ genericFilterName) (nameCode x) hσ
  have h₂ : Δ ≤ evalCode (mapName σ genericFilterName) (nameCode x) =ᴮ mapName σ x :=
    le_top.trans (evalCode_mapped_generic σ x)
  have h₃ : Δ ≤ mapName σ x =ᴮ x := le_top.trans (hx σ hσfix)
  exact ⟨Δ, hΔ, hΔΓ, bv_trans h₁ (bv_trans h₂ h₃)⟩

namespace EvaluationCertificates

theorem relative_invariant_evaluation_of_internal_generation
    (S : Set β) (x : bSet β)
    (hx : ∀ σ : β ≃o β, (∀ b : S, σ b.val = b.val) → (⊤ : β) ≤ mapName σ x =ᴮ x)
    (H : bSet β) (hH : IsGenericPresentation H)
    (hfix : ∀ b : S, check (coefficientCode b.val) ∈ᴮ H = b.val)
    (p : β) (hc : p ≤ generatesValue H) : p ≤ evalCode H (nameCode x) =ᴮ x := by
  have hr : p ≤ ⨆ c : PSet, evalCode H c =ᴮ genericFilterName := by
    rw [← ground_evaluation_eq_reconstruction H hH.1]
    exact hc.trans (iInf_le _ genericFilterName)
  apply FiniteCheck.le_of_locally_le
  intro Γ hΓ hΓp
  obtain ⟨c, hpos⟩ := nonzero_inf_of_nonzero_le_supr hΓ (hΓp.trans hr)
  exact ⟨Γ ⊓ (evalCode H c =ᴮ genericFilterName), hpos, inf_le_left,
    relative_invariant_evaluation_of_reconstruction S x hx H hH hfix c _ inf_le_right⟩

theorem relative_invariant_evaluation_of_local_generation
    (S : Set β) (R x : bSet β)
    (hR : ∀ b : S, check (coefficientCode b.val) ∈ᴮ R = b.val)
    (hx : ∀ σ : β ≃o β, (∀ b : S, σ b.val = b.val) → (⊤ : β) ≤ mapName σ x =ᴮ x)
    (H : bSet β) (p : β) (hH : p ≤ genericPresentationValue H)
    (hA : p ≤ factorAgreementValue S R H) (hc : p ≤ generatesValue H) :
    p ≤ evalCode H (nameCode x) =ᴮ x := by
  obtain ⟨K, hK, hfix, hHK⟩ := exists_global_generic_agreeing S R H hR p hH hA
  have hgen : p ≤ generatesValue K :=
    (le_inf hHK hc).trans (generates_ext_filter H K)
  exact bv_trans (evalCode_filter_congr H K (nameCode x) hHK)
    (relative_invariant_evaluation_of_internal_generation S x hx K hK hfix p hgen)

end EvaluationCertificates
end Scotts.Forcing
end Mod_Scotts_Forcing_RelativeSameExtension

section Mod_Scotts_Forcing_GroundTraceSemantics
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Replacing the original ground predicate inside a reflected rank

The replacement is membership in one actual ground set, the ground rank segment.
The native set functions cause no exception: witness closure proves their values
belong to the reflected rank as well.
-/

open Fol bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.GroundStructure

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

noncomputable def traceRelation (G : bSet β) :
    ∀ {l}, language.relations l → DVec (bSet β) l → β
  | _, .mem, .cons x (.cons y .nil) => x ∈ᴮ y
  | _, .ground, .cons x .nil => x ∈ᴮ G

noncomputable def traceValue (A G : bSet β) : ∀ {n l}, DVec (bSet β) n →
    bounded_preformula language n l → DVec (bSet β) l → β
  | _, _, _, .bd_falsum, _ => ⊥
  | _, _, v, .bd_equal t s, _ =>
      boolean_realize_bounded_term (S := model β) v t .nil =ᴮ
        boolean_realize_bounded_term (S := model β) v s .nil
  | _, _, _, .bd_rel r, xs => traceRelation G r xs
  | _, _, v, .bd_apprel φ t, xs => traceValue A G v φ
      (.cons (boolean_realize_bounded_term (S := model β) v t .nil) xs)
  | _, _, v, .bd_imp φ ψ, xs => imp (traceValue A G v φ xs) (traceValue A G v ψ xs)
  | _, _, v, .bd_all φ, xs => ⨅ x : bSet β, imp (x ∈ᴮ A) (traceValue A G (.cons x v) φ xs)

theorem reflectionOrdinal_trace (α : Ordinal) :
    ∀ {n l} (φ : bounded_preformula language n l) (v : DVec (bSet β) n)
      (xs : DVec (bSet β) l) {Γ : β},
      (∀ i : Fin n, Γ ≤ v.nth i.val i.isLt ∈ᴮ
        RankHierarchy.stage (reflectionOrdinal (β := β) α)) →
      (∀ i : Fin l, Γ ≤ xs.nth i.val i.isLt ∈ᴮ
        RankHierarchy.stage (reflectionOrdinal (β := β) α)) →
      Γ ≤ (relativeValue (RankHierarchy.stage (reflectionOrdinal (β := β) α)) v φ xs ⇔
        traceValue (RankHierarchy.stage (reflectionOrdinal (β := β) α))
          (check (RankHierarchy.groundRank (reflectionOrdinal (β := β) α))) v φ xs)
  | _, _, .bd_falsum, _, _, Γ, _, _ => by
      simp only [relativeValue, traceValue, _root_.biimp, ba_imp_self, inf_top_eq]
      exact le_top
  | _, _, .bd_equal t s, _, _, Γ, _, _ => by
      simp only [relativeValue, traceValue, _root_.biimp, ba_imp_self, inf_top_eq]
      exact le_top
  | _, _, .bd_rel .mem, _, .cons x (.cons y .nil), Γ, _, _ => by
      simp only [relativeValue, traceValue, relationMap, traceRelation,
        _root_.biimp, ba_imp_self, inf_top_eq]
      exact le_top
  | _, _, .bd_rel .ground, _, .cons x .nil, Γ, _, hx => by
      apply bv_biimp_iff.mpr
      intro Δ hΔ
      constructor
      · intro h
        exact (le_inf h (hΔ.trans (hx 0))).trans_eq
          (RankHierarchy.ground_value_on_stage (reflectionOrdinal (β := β) α) x)
      · intro h
        exact h.trans (GroundPredicate.mem_check_le_value _ x)
  | _, _, .bd_apprel φ t, v, xs, Γ, hm, hx =>
      reflectionOrdinal_trace α φ v
        (.cons (boolean_realize_bounded_term (S := model β) v t .nil) xs) hm
        (fun i => Fin.cases (reflectionOrdinal_term_mem α t v hm) (fun j => hx j) i)
  | _, _, .bd_imp φ ψ, v, xs, Γ, hm, hx => by
      have hφ := reflectionOrdinal_trace α φ v xs hm hx
      have hψ := reflectionOrdinal_trace α ψ v xs hm hx
      apply bv_biimp_iff.mpr
      intro Δ hΔ
      constructor
      · intro h
        apply bv_imp_iff.mpr
        intro Θ hΘ ha
        exact (bv_biimp_iff.mp hψ (hΘ.trans hΔ)).mp
          (bv_imp_iff.mp h hΘ ((bv_biimp_iff.mp hφ (hΘ.trans hΔ)).mpr ha))
      · intro h
        apply bv_imp_iff.mpr
        intro Θ hΘ ha
        exact (bv_biimp_iff.mp hψ (hΘ.trans hΔ)).mpr
          (bv_imp_iff.mp h hΘ ((bv_biimp_iff.mp hφ (hΘ.trans hΔ)).mp ha))
  | _, _, .bd_all φ, v, xs, Γ, hm, _ => by
      cases xs
      apply bv_biimp_iff.mpr
      intro Δ hΔ
      constructor
      · intro h
        apply le_iInf
        intro x
        apply bv_imp_iff.mpr
        intro Θ hΘ hx
        have hi := reflectionOrdinal_trace α φ (.cons x v) .nil
          (Γ := Θ) (fun i => Fin.cases hx (fun j => (hΘ.trans hΔ).trans (hm j)) i)
          (fun i => Fin.elim0 i)
        exact (bv_biimp_iff.mp hi le_rfl).mp
          (bv_imp_iff.mp (h.trans (iInf_le _ x)) hΘ hx)
      · intro h
        apply le_iInf
        intro x
        apply bv_imp_iff.mpr
        intro Θ hΘ hx
        have hi := reflectionOrdinal_trace α φ (.cons x v) .nil
          (Γ := Θ) (fun i => Fin.cases hx (fun j => (hΘ.trans hΔ).trans (hm j)) i)
          (fun i => Fin.elim0 i)
        exact (bv_biimp_iff.mp hi le_rfl).mpr
          (bv_imp_iff.mp (h.trans (iInf_le _ x)) hΘ hx)

theorem reflectionOrdinal_full_trace (α : Ordinal) {n}
    (φ : bounded_formula language n) (v : DVec (bSet β) n) {Γ : β}
    (hm : ∀ i : Fin n, Γ ≤ v.nth i.val i.isLt ∈ᴮ
      RankHierarchy.stage (reflectionOrdinal (β := β) α)) :
    Γ ≤ (realize φ v ⇔
      traceValue (RankHierarchy.stage (reflectionOrdinal (β := β) α))
        (check (RankHierarchy.groundRank (reflectionOrdinal (β := β) α))) v φ .nil) := by
  apply bv_biimp_iff.mpr
  intro Δ hΔ
  exact (bv_biimp_iff.mp (reflectionOrdinal_formula α φ v .nil hm) hΔ).trans
    (bv_biimp_iff.mp (reflectionOrdinal_trace α φ v .nil hm (fun i => Fin.elim0 i)) hΔ)

end Scotts.Forcing.GroundStructure
end Mod_Scotts_Forcing_GroundTraceSemantics


