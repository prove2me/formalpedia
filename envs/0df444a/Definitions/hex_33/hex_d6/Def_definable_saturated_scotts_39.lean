-- Prove2me | Definitions.hex_33.hex_d6.Def_definable_saturated_scotts_39
-- name    : definable_saturated_scotts_39
-- status  : Definition
-- author  : @kmehltretter82
-- created : 2026-11-30T04:30:10.870562+00:00
-- url     : https://prove2.me/theorems/33d658f7-62e9-550b-9601-a25fa07c8631
-- title:
--   Definable saturated arithmetic: forcing and category library (part 39)
-- statement:
--   Part 39 of the Collapse-Cohen forcing, internal saturated ultrapower, and hereditary category-obstruction development proving the relative consistency of CH with a definable saturated arithmetic isomorphism type having no ordinal-definable copy.
--
--   Includes topologically ordered modules: Scotts.Forcing.ProductRelativeWitness, Scotts.Cohen.HereditaryArithmeticGuards, Scotts.Cohen.BooleanFlips, Scotts.Cohen.BooleanFormulaKU, Scotts.Cohen.ProductEquivariantReading, Scotts.Cohen.ProductKuratowskiUlam, Scotts.Forcing.BooleanBranchPrefixes, Scotts.Forcing.ProductRelativeOrbitDiagonal, ... (14 modules).
--
--   **Formalization Note.** Ported under Apache-2.0 from Elliot Glazer's `definable-saturated` (commit `e683bba9e758323b43dd1d6206ed2f6fc9510f06`), reusing `Def_definable_saturated_arithmetic` and `Def_CH_Cohen_Library10`.
-- source:
--   https://github.com/elliotglazer/definable-saturated/tree/e683bba9e758323b43dd1d6206ed2f6fc9510f06/Scotts

import Definitions.hex_5a.hex_8d.Def_definable_saturated_arithmetic
import Definitions.hex_da.hex_77.Def_definable_saturated_erdos501
import Definitions.hex_61.hex_a1.Def_definable_saturated_scotts_38
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Order.Group.End
import Mathlib.Data.Countable.Defs
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Preimage
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Order
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.PFun
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Countable
import Mathlib.Data.Set.Prod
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
import Mathlib.Order.SetNotation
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

section Mod_Scotts_Forcing_ProductRelativeWitness
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! A relative fixer witnessing dense local movement can be glued into one
fixer whose stabilizer value is zero on the retained base condition. This is
an algebraic selection result, not a small-index or support theorem. -/

open bSet Flypitch
open scoped Flypitch

namespace Scotts.Forcing.ProductRelativeWitness

open ProductRelativeAutomorphisms

set_option backward.isDefEq.respectTransparency false

variable {α β : Type} [NontrivialCompleteBooleanAlgebra α]
  [NontrivialCompleteBooleanAlgebra β]

/-- Relative automorphisms which additionally fix a specified set of values. -/
def Fixed (L : CompleteLatticeHom α β) (S : Set β) :=
  {σ : fixer L // ∀ b ∈ S, σ.val b = b}

noncomputable def identity (L : CompleteLatticeHom α β) (S : Set β) : Fixed L S :=
  ⟨1, fun _ _ => rfl⟩

noncomputable def stabilizerValue (L : CompleteLatticeHom α β) (x : bSet β)
    (σ : fixer L) : α := completeInterior L (mapName σ.val x =ᴮ x)

/-- The infimum of all stabilizer truth values within a relative pointwise
fixer is attained. The arbitrary base partition is essential. -/
theorem exists_minimizer (L : CompleteLatticeHom α β) (S : Set β) (x : bSet β) :
    ∃ σ : Fixed L S, stabilizerValue L x σ.val =
      ⨅ τ : Fixed L S, stabilizerValue L x τ.val := by
  classical
  let m : α := ⨅ τ : Fixed L S, stabilizerValue L x τ.val
  let q : Option (Fixed L S) → α :=
    fun o => o.elim m (fun τ => (stabilizerValue L x τ.val)ᶜ)
  have hq : (⨆ i, q i) = ⊤ := by
    rw [iSup_option]
    change m ⊔ (⨆ τ : Fixed L S, (stabilizerValue L x τ.val)ᶜ) = ⊤
    rw [← compl_iInf]
    exact sup_compl_eq_top
  obtain ⟨p, hp, hpd, hpc⟩ := BooleanDisjointRefinement.exists_refinement q
  have hd : Pairwise (fun i j => Disjoint (p i) (p j)) :=
    fun i j hij => disjoint_iff.mpr (hpd i j hij)
  have hc : (⨆ i, p i) = ⊤ := hpc.trans hq
  let t : Option (Fixed L S) → fixer L :=
    fun o => o.elim (identity L S).val (fun τ => τ.val)
  let g : fixer L := glue L p hd hc t
  have ht (i : Option (Fixed L S)) (b : β) (hb : b ∈ S) : (t i).val b = b := by
    cases i with
    | none => rfl
    | some τ => exact τ.property b hb
  have hg (b : β) (hb : b ∈ S) : g.val b = b := by
    apply PartitionAutomorphisms.eq_of_cuts (fun i => L (p i))
      (image_partition_cover L p hc)
    intro i
    change L (p i) ⊓ (glue L p hd hc t).val b = L (p i) ⊓ b
    rw [glue_cut, ht i b hb]
  let σ : Fixed L S := ⟨g, hg⟩
  have hlocal (i : Option (Fixed L S)) :
      p i ⊓ stabilizerValue L x g ≤ stabilizerValue L x (t i) := by
    apply (le_interior_iff L _ _).mpr
    rw [map_inf]
    exact bv_trans
      (bv_symm (inf_le_left.trans (glue_name_cut L p hd hc t i x)))
      (inf_le_right.trans (embed_interior_le L (mapName g.val x =ᴮ x)))
  have hupper : stabilizerValue L x g ≤ m := by
    calc
      stabilizerValue L x g = (⨆ i, p i) ⊓ stabilizerValue L x g := by
        rw [hc, top_inf_eq]
      _ = ⨆ i, p i ⊓ stabilizerValue L x g := iSup_inf_eq _ _
      _ ≤ m := by
        apply iSup_le
        intro i
        cases i with
        | none => exact inf_le_left.trans (hp none)
        | some τ =>
          have hneg : p (some τ) ⊓ stabilizerValue L x g ≤
              (stabilizerValue L x τ.val)ᶜ := inf_le_left.trans (hp (some τ))
          have hz : p (some τ) ⊓ stabilizerValue L x g ≤ ⊥ := by
            exact (le_inf (hlocal (some τ)) hneg).trans_eq inf_compl_eq_bot
          exact hz.trans bot_le
  exact ⟨σ, le_antisymm hupper (iInf_le _ σ)⟩

/-- Dense failure of invariance is witnessed by a single relative automorphism
on the entire retained base condition. The specified fixed set may be arbitrary. -/
theorem exists_zero_stabilizer_of_dense_movement
    (L : CompleteLatticeHom α β) (S : Set β) (x : bSet β) (a : α)
    (hmove : ∀ d : α, ⊥ < d → d ≤ a →
      ∃ τ : Fixed L S, ¬ d ≤ stabilizerValue L x τ.val) :
    ∃ σ : Fixed L S, a ⊓ stabilizerValue L x σ.val = ⊥ := by
  obtain ⟨σ, hσ⟩ := exists_minimizer L S x
  refine ⟨σ, ?_⟩
  by_contra hn
  have hp : ⊥ < a ⊓ stabilizerValue L x σ.val := bot_lt_iff_ne_bot.mpr hn
  obtain ⟨τ, hτ⟩ := hmove _ hp inf_le_left
  apply hτ
  exact inf_le_right.trans (hσ.le.trans (iInf_le _ τ))

/-- The same endpoint stated entirely using actual forcing-name equality. -/
theorem exists_zero_stabilizer_of_dense_name_movement
    (L : CompleteLatticeHom α β) (S : Set β) (x : bSet β) (a : α)
    (hmove : ∀ d : α, ⊥ < d → d ≤ a →
      ∃ τ : Fixed L S, ¬ L d ≤ mapName τ.val.val x =ᴮ x) :
    ∃ σ : Fixed L S,
      a ⊓ completeInterior L (mapName σ.val.val x =ᴮ x) = ⊥ := by
  apply exists_zero_stabilizer_of_dense_movement L S x a
  intro d hd hda
  obtain ⟨τ, hτ⟩ := hmove d hd hda
  exact ⟨τ, fun h => hτ ((le_interior_iff L _ _).mp h)⟩

end Scotts.Forcing.ProductRelativeWitness
end Mod_Scotts_Forcing_ProductRelativeWitness

section Mod_Scotts_Cohen_HereditaryArithmeticGuards
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Quantifier domains used by the arithmetic certificates remain inside H:
finite assignments, constructor components, and finite syntax tags. -/

open Fol bSet Lattice
open scoped Flypitch

namespace Scotts.Cohen.HereditaryArithmeticGuards

set_option backward.isDefEq.respectTransparency false

open Scotts.Forcing GroundRealHereditary HereditaryBooleanModel HereditaryZFBase
open AssignmentLocalization SyntaxGrounding FiniteCheck

variable {I : Type}

theorem forall_guard_eq (P Q : bSet (Algebra I) → Algebra I) (hP : B_ext P) (hQ : B_ext Q)
    (hH : ∀ x, P x ≤ hereditary x) :
    (⨅ x : Carrier (Algebra I), imp (P x.val) (Q x.val)) =
      ⨅ x : bSet (Algebra I), imp (P x) (Q x) := by
  rw [all_eq _ (B_ext_imp (h₁ := hP) (h₂ := hQ))]
  apply le_antisymm
  · apply le_iInf; intro x; rw [← _root_.deduction]
    have h : (⨅ y : bSet (Algebra I), imp (hereditary y) (imp (P y) (Q y))) ⊓ P x ≤
        imp (P x) (Q x) := (le_inf (inf_le_left.trans (iInf_le _ x))
      (inf_le_right.trans (hH x))).trans bv_imp_elim
    exact (le_inf h inf_le_right).trans bv_imp_elim
  · apply le_iInf; intro x; rw [← _root_.deduction]
    exact inf_le_left.trans (iInf_le _ x)

theorem exists_guard_eq (P Q : bSet (Algebra I) → Algebra I) (hP : B_ext P) (hQ : B_ext Q)
    (hH : ∀ x, P x ≤ hereditary x) :
    (⨆ x : Carrier (Algebra I), P x.val ⊓ Q x.val) =
      ⨆ x : bSet (Algebra I), P x ⊓ Q x := by
  rw [exists_eq _ (B_ext_inf hP hQ)]
  apply iSup_congr; intro x
  exact le_antisymm inf_le_right (le_inf (inf_le_left.trans (hH x)) le_rfl)

theorem pair_components (a b : bSet (Algebra I)) :
    hereditary (pair a b) ≤ hereditary a ⊓ hereditary b := by
  have hp : (⊤ : Algebra I) ≤ ({a, b} : bSet (Algebra I)) ∈ᴮ pair a b := by
    simp only [pair, mem_insert1, mem_singleton_bSet, bv_eq_refl, top_sup_eq,
      sup_top_eq, le_refl]
  have hab := (le_inf le_rfl (le_top.trans hp)).trans
    (hereditary_transitive (pair a b) ({a, b} : bSet (Algebra I)))
  have ha : (⊤ : Algebra I) ≤ a ∈ᴮ ({a, b} : bSet (Algebra I)) := by
    simp only [mem_insert1, bv_eq_refl, top_sup_eq, le_refl]
  have hb : (⊤ : Algebra I) ≤ b ∈ᴮ ({a, b} : bSet (Algebra I)) := by
    simp only [mem_insert1, mem_singleton_bSet, bv_eq_refl, top_sup_eq, sup_top_eq, le_refl]
  exact le_inf ((le_inf hab (le_top.trans ha)).trans (hereditary_transitive _ _))
    ((le_inf hab (le_top.trans hb)).trans (hereditary_transitive _ _))

theorem binary_components (k : ℕ) (t s : bSet (Algebra I)) (T : Carrier (Algebra I)) :
    binaryB k t s ∈ᴮ T.val ≤ hereditary t ⊓ hereditary s :=
  (members_hereditary T _).trans
    ((pair_components _ _).trans (inf_le_right.trans (pair_components t s)))

theorem assignment_hereditary (N D g : bSet (Algebra I)) {Γ : Algebra I}
    (hN : Γ ≤ N ∈ᴮ omega) (hD : Γ ≤ hereditary D)
    (hg : Γ ≤ assignmentValue N D g) : Γ ≤ hereditary g := by
  apply le_of_locally_le; intro Δ hΔ hΔΓ
  obtain ⟨i, Θ, hΘ, hΘΔ, hi⟩ := eq_check_of_mem_check hΔ (hΔΓ.trans hN)
  let n : ℕ := i.down
  have hlen : Θ ≤ N =ᴮ check (domainP n) :=
    bv_trans hi (le_top.trans (bv_symm (TupleAssignments.domainP_check_ofNat n)))
  have hf : Θ ≤ is_function (check (domainP n)) D g :=
    (le_inf hlen ((hΘΔ.trans (hΔΓ.trans hg)).trans
      (assignmentValue_le_is_function N D g))).trans (B_ext_is_function_left _ _)
  let v := tupleValues n D g hf
  have hv : ∀ j, Θ ≤ hereditary (v j) := fun j =>
    (le_inf (hΘΔ.trans (hΔΓ.trans hD)) (tupleValues_mem n D g hf j)).trans
      (hereditary_transitive D (v j))
  exact ⟨Θ, hΘ, hΘΔ, (le_inf (bv_symm (tupleValues_graph n D g hf))
    (HereditaryDefinitionCodes.tuple_hereditary v hv)).trans (hereditary_ext _ g)⟩

noncomputable def tag : ℕ → Carrier (Algebra I)
  | 0 => HereditaryBooleanModel.empty
  | n + 1 => powerset (tag n)

theorem tag_check (n : ℕ) : (⊤ : Algebra I) ≤ (tag (I := I) n).val =ᴮ check (tagP n) := by
  induction n with
  | zero => change (⊤ : Algebra I) ≤ (∅ : bSet (Algebra I)) =ᴮ check (∅ : PSet)
            simp only [check_empty_eq_empty]; exact bv_refl
  | succ n ih =>
    have hp := ih.trans (HereditaryAxioms.operation_congr HereditaryAxioms.internalPowersetFormula
      HereditaryAxioms.internalPowerset HereditaryAxioms.internalPowersetFormula_realize _ _)
    exact bv_trans hp (bv_trans (HereditaryNativeModel.internalPowerset_check (tagP n))
      (FiniteCheck.powerset_check (tagP n)))

theorem tag_eq_ambient (n : ℕ) : (⊤ : Algebra I) ≤ (tag (I := I) n).val =ᴮ tagB n :=
  bv_trans (tag_check n) (bv_symm (tagB_check n))

end Scotts.Cohen.HereditaryArithmeticGuards
end Mod_Scotts_Cohen_HereditaryArithmeticGuards

section Mod_Scotts_Cohen_BooleanFlips
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! The concrete finite, infinite and tail flips on actual Boolean real
names. Only the ground masks are shared with the ordinary topological proof;
the identities, cylinder preservation and nullity laws are proved here in
the actual Boolean semantics. -/

namespace Scotts.Cohen

open Set bSet Scotts.Forcing OpenReading
open scoped Flypitch Classical

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

noncomputable def finiteFlipName (n : ℕ) (r : bSet β) : bSet β :=
  toggleReal (Scotts.Category.CantorFlips.finiteMask n) r

noncomputable def infiniteFlipName (r : bSet β) : bSet β :=
  toggleReal Scotts.Category.CantorFlips.infiniteMask r

noncomputable def tailFlipName (n : ℕ) (r : bSet β) : bSet β :=
  toggleReal (Scotts.Category.CantorFlips.tailMask n) r

theorem infiniteFlipName_tailFlipName (n : ℕ) (r : bSet β) :
    infiniteFlipName (tailFlipName n r) = finiteFlipName n r := by
  unfold infiniteFlipName tailFlipName finiteFlipName toggleReal
  congr 1
  funext i
  simp only [nameBits_realName, Scotts.Category.CantorFlips.finiteMask,
    Scotts.Category.CantorFlips.infiniteMask, Scotts.Category.CantorFlips.tailMask,
    Set.mem_ofPred_eq]
  by_cases hi : 0 < i
  · by_cases hin : i ≤ n
    · simp only [hi, hin, not_lt.mpr hin, and_self, ite_true, ite_false]
    · simp only [hi, hin, Nat.lt_of_not_ge hin, true_and, ite_true, ite_false, compl_compl]
  · have hit : ¬ n < i := by omega
    simp only [hi, hit, false_and, ite_false]

theorem bitPattern_eq_of_agreement (p : Condition ℕ) (a b : ℕ → β)
    (h : ∀ i, i ∈ p.positive ∨ i ∈ p.negative → a i = b i) :
    bitPattern a p = bitPattern b p := by
  unfold bitPattern
  congr 1
  · exact Finset.inf_congr rfl (fun i hi => h i (Or.inl hi))
  · exact Finset.inf_congr rfl (fun i hi => congrArg (fun c : β => cᶜ) (h i (Or.inr hi)))

theorem tailFlipName_preserves_pattern (p : Condition ℕ) :
    ∃ n : ℕ, ∀ r : bSet β,
      bitPattern (nameBits (tailFlipName n r)) p = bitPattern (nameBits r) p := by
  let n := (p.positive ∪ p.negative).sup id
  refine ⟨n, fun r => bitPattern_eq_of_agreement p _ _ (fun i hi => ?_)⟩
  have hin : i ≤ n := Finset.le_sup (f := id) (Finset.mem_union.mpr hi)
  change nameBits (toggleReal (Scotts.Category.CantorFlips.tailMask n) r) i = _
  rw [toggleReal_bits, if_neg]
  exact not_lt.mpr hin

theorem tailFlipName_involutive (n : ℕ) (r : bSet β) {Γ : β} (hr : Γ ≤ r ⊆ᴮ omega) :
    Γ ≤ tailFlipName n (tailFlipName n r) =ᴮ r := by
  unfold tailFlipName
  rw [toggleReal_twice]
  exact bv_symm (eq_realName_of_subset_omega hr)

variable {I : Type} [Uncountable I]

theorem categoryNullValue_tailFlipName (n : ℕ)
    (E : bSet (Algebra I) → Algebra I) (hE : B_ext E) :
    categoryNullValue (fun r => E (tailFlipName n r)) = categoryNullValue E :=
  categoryNullValue_toggle _ E hE

theorem categoryNullValue_infiniteFlipName
    (E : bSet (Algebra I) → Algebra I) (hE : B_ext E) :
    categoryNullValue (fun r => E (infiniteFlipName r)) = categoryNullValue E :=
  categoryNullValue_toggle _ E hE

end Scotts.Cohen
end Mod_Scotts_Cohen_BooleanFlips

section Mod_Scotts_Cohen_BooleanFormulaKU
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! The actual formula instance of Boolean Kuratowski--Ulam. Its reading and
covariance hypotheses are discharged from the proved full-automorphism
semantics and base-fixer invariance of the displayed parameters. -/

namespace Scotts.Cohen

open Set bSet Fol Lattice Scotts.Forcing Scotts.Forcing.GroundStructure OpenReading
open scoped Flypitch

variable {I : Type}

theorem ground_formula_pair_covariance {n : ℕ}
    (φ : bounded_formula language (n + 2)) (w : DVec (bSet (Algebra I)) n)
    (σ : Algebra I ≃o Algebra I)
    (hw : ∀ i : Fin n, (⊤ : Algebra I) ≤ mapName σ (w.nth i.val i.isLt) =ᴮ w.nth i.val i.isLt)
    (x y : bSet (Algebra I)) :
    realize φ (.cons (mapName σ x) (.cons (mapName σ y) w)) =
      σ (realize φ (.cons x (.cons y w))) := by
  rw [← realize_covariance]
  have he := realize_congr_below φ (DVec.map (mapName σ) (.cons x (.cons y w)))
    (.cons (mapName σ x) (.cons (mapName σ y) w)) ⊤ (fun i => by
      refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
      · exact bv_refl
      · exact bv_refl
      · change (⊤ : Algebra I) ≤ (DVec.map (mapName σ) w).nth k.val k.isLt =ᴮ w.nth k.val k.isLt
        rw [DVec.map_nth]
        exact hw k)
  simpa only [top_inf_eq] using he.symm

variable [Uncountable I]

theorem ground_formula_category_null_of_null_sections
    (T : Set I) (hT : T.Countable) (s : Set T)
    (ρ : Algebra ℕ ≃o Algebra {i : T // i ∉ s})
    {n : ℕ} (φ : bounded_formula language (n + 2)) (w : DVec (bSet (Algebra I)) n)
    (hw : ∀ σ : Algebra I ≃o Algebra I,
      (∀ a : Algebra s, σ (coordinateHom T (coordinateHom s a)) =
        coordinateHom T (coordinateHom s a)) →
      ∀ i : Fin n, (⊤ : Algebra I) ≤ mapName σ (w.nth i.val i.isLt) =ᴮ w.nth i.val i.isLt)
    (Δ : Algebra I)
    (hsections : ∀ x : bSet (Algebra I), (⊤ : Algebra I) ≤ x ⊆ᴮ omega →
      Δ ≤ categoryNullValue (fun y => realize φ (.cons x (.cons y w)))) :
    Δ ≤ categoryNullValue (pairPredicate (fun x y => realize φ (.cons x (.cons y w)))) := by
  let R := fun x y => realize φ (.cons x (.cons y w))
  have hl : ∀ y, B_ext (fun x => R x y) := fun y => realize_first_ext φ (.cons y w)
  have hr : ∀ x, B_ext (R x) := fun x => realize_second_ext φ w x
  have hcov : ∀ σ : Algebra I ≃o Algebra I,
      (∀ a : Algebra s, σ (coordinateHom T (coordinateHom s a)) =
        coordinateHom T (coordinateHom s a)) →
      ∀ z, pairPredicate R (mapName σ z) = σ (pairPredicate R z) := by
    intro σ hσ z
    unfold pairPredicate
    rw [realPairRow_covariance, realPairRow_covariance]
    exact ground_formula_pair_covariance φ w σ (hw σ hσ) _ _
  obtain ⟨d, hd⟩ := exists_equivariant_category_reading T hT s ρ (pairPredicate R)
    (pairPredicate_ext R hl hr) hcov
  exact category_null_of_null_sections ((coordinateHom T).comp (coordinateHom s))
    T hT (fun a => coordinateProjection_preimage_supported T _) R hl hr d hd Δ hsections

/-- The universally quantified premise is itself an explicit Boolean value.
The quantifier ranges over all actual names, with realhood in the antecedent. -/
theorem ground_formula_category_KU
    (T : Set I) (hT : T.Countable) (s : Set T)
    (ρ : Algebra ℕ ≃o Algebra {i : T // i ∉ s})
    {n : ℕ} (φ : bounded_formula language (n + 2)) (w : DVec (bSet (Algebra I)) n)
    (hw : ∀ σ : Algebra I ≃o Algebra I,
      (∀ a : Algebra s, σ (coordinateHom T (coordinateHom s a)) =
        coordinateHom T (coordinateHom s a)) →
      ∀ i : Fin n, (⊤ : Algebra I) ≤ mapName σ (w.nth i.val i.isLt) =ᴮ w.nth i.val i.isLt) :
    (⨅ x : bSet (Algebra I), imp (x ⊆ᴮ omega)
      (categoryNullValue (fun y => realize φ (.cons x (.cons y w))))) ≤
      categoryNullValue (pairPredicate (fun x y => realize φ (.cons x (.cons y w)))) := by
  apply ground_formula_category_null_of_null_sections T hT s ρ φ w hw
  intro x hx
  have h := iInf_le (fun x : bSet (Algebra I) => imp (x ⊆ᴮ omega)
    (categoryNullValue (fun y => realize φ (.cons x (.cons y w))))) x
  exact (le_inf h (le_top.trans hx)).trans bv_imp_elim

end Scotts.Cohen
end Mod_Scotts_Cohen_BooleanFormulaKU

section Mod_Scotts_Cohen_ProductEquivariantReading
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Conditional readings of extensional product predicates

Extensionality and conditional covariance suffice for the actual joint-map
argument. Local comparison is supplied by proved relative automorphisms, not
by elementarity of a complete homomorphism. This permits genuine pair decoding
and other semantic operations without assuming a syntactic coding theorem.
-/

namespace Scotts.Cohen.ProductEquivariantReading

set_option backward.isDefEq.respectTransparency false

open Set bSet Fol Flypitch Flypitch.RegularOpens Scotts.Forcing
open ProductAlgebra ProductRelativeAutomorphisms ProductCoordinateFactors
open ProductAllGenericTruth ProductReferenceCoordinates GroundStructure OpenReading
open scoped Flypitch

variable {I X : Type} [Uncountable I] [TopologicalSpace X] [Nonempty X]

theorem predicate_transfer_below {D : Set (RegularOpens X)} (hD : DenseOmegaClosed D)
    (S : Set I) (hS : S.Countable)
    (j : CompleteLatticeHom (ProductAlgebra.Algebra X (Set S)) (ProductAlgebra.Algebra X (Set I)))
    (hj : ∀ a : RegularOpens X, j (leftHom a) = leftHom a)
    (Δ : ProductAlgebra.Algebra X (Set I))
    (E : bSet (ProductAlgebra.Algebra X (Set I)) → ProductAlgebra.Algebra X (Set I)) (hE : B_ext E)
    (hcov : ∀ σ : leftFixer X (Set I),
      (∀ c : Scotts.Cohen.Algebra S,
        j (rightHom c) = rightHom (coordinateHom S c) →
        σ.val (rightHom (coordinateHom S c)) = rightHom (coordinateHom S c)) →
      σ.val Δ = Δ ∧ ∀ r, Δ ⊓ E (mapName σ.val r) = Δ ⊓ σ.val (E r))
    (x : bSet (ProductAlgebra.Algebra X (Set S))) (b : ProductAlgebra.Algebra X (Set S))
    (hb : Δ ⊓ E (homName (embedding S) x) = Δ ⊓ embedding S b) :
    Δ ⊓ E (homName j x) = Δ ⊓ j b := by
  apply cut_eq_of_dense_refinements
  intro Γ hΓ hΓΔ
  obtain ⟨q, σ, hq, hqΓ, hlocal, hcommon⟩ :=
    ProductLocalConjugacy.exists_local_conjugacy hD S hS j hj Γ hΓ
  obtain ⟨hΔ, hc⟩ := hcov σ hcommon
  have hqΔ : q ≤ Δ := hqΓ.trans hΓΔ
  have hn := mapName_homName_eq_of_local_agreement σ.val (embedding S) j q hlocal x
  have hcq := congrArg (fun z => q ⊓ z) (hc (homName (embedding S) x))
  simp only [← inf_assoc, inf_eq_left.mpr hqΔ] at hcq
  have hσb := congrArg σ.val hb
  rw [map_inf, map_inf, hΔ] at hσb
  have hbq := congrArg (fun z => q ⊓ z) hσb
  simp only [← inf_assoc, inf_eq_left.mpr hqΔ] at hbq
  refine ⟨q, hq, hqΓ, ?_⟩
  calc
    q ⊓ E (homName j x) = q ⊓ E (mapName σ.val (homName (embedding S) x)) :=
      (ext_inf_eq_of_eq hE _ _ q hn).symm
    _ = q ⊓ σ.val (E (homName (embedding S) x)) := hcq
    _ = q ⊓ σ.val (embedding S b) := hbq
    _ = q ⊓ j b := hlocal b

theorem all_generic_open_reading_below {D : Set (RegularOpens X)} (hD : DenseOmegaClosed D)
    (S : Set I) (hS : S.Countable) (t : Set S)
    (ρ : Scotts.Cohen.Algebra ℕ ≃o Scotts.Cohen.Algebra {i : S // i ∉ t})
    (Δ : ProductAlgebra.Algebra X (Set I))
    (E : bSet (ProductAlgebra.Algebra X (Set I)) → ProductAlgebra.Algebra X (Set I)) (hE : B_ext E)
    (hcov : ∀ σ : leftFixer X (Set I),
      (∀ a : ProductAlgebra.Algebra X (Set t), σ.val (baseHom S t a) = baseHom S t a) →
      σ.val Δ = Δ ∧ ∀ r, Δ ⊓ E (mapName σ.val r) = Δ ⊓ σ.val (E r))
    (b : ProductAlgebra.Algebra X (Set S))
    (hb : Δ ⊓ E (homName (embedding S)
      (realName (fun n => realHom t ρ (coordinateBit n)))) = Δ ⊓ embedding S b) :
    ∀ r : bSet (ProductAlgebra.Algebra X (Set I)),
      (⊤ : ProductAlgebra.Algebra X (Set I)) ≤ r ⊆ᴮ omega →
      MeetsBaseDenseNames (baseHom S t) r →
      Δ ⊓ E r = Δ ⊓ openValue
        (homName (baseHom S t) (productOpenName (embedding t) (realHom t ρ) b)) r := by
  intro r hreal hr
  let j := jointHom S t ρ r hr
  let x : bSet (ProductAlgebra.Algebra X (Set S)) :=
    realName (fun n => realHom t ρ (coordinateBit n))
  have ht := predicate_transfer_below hD S hS j (jointHom_left S t ρ r hr) Δ E hE
    (fun σ hc => hcov σ (fixes_base_of_common_right S t ρ r hr σ hc)) x b hb
  have he := ext_inf_eq_of_eq hE (homName j x) r Δ
    (le_top.trans (jointHom_real S t ρ r hr hreal))
  exact he.symm.trans (ht.trans (congrArg (fun z => Δ ⊓ z) (jointHom_open_reading S t ρ r hr b)))

theorem all_generic_section_reading_below {D : Set (RegularOpens X)} (hD : DenseOmegaClosed D)
    (S : Set I) (hS : S.Countable) (t : Set S)
    (ρ : Scotts.Cohen.Algebra ℕ ≃o Scotts.Cohen.Algebra {i : S // i ∉ t})
    (Δ : ProductAlgebra.Algebra X (Set I))
    (E : bSet (ProductAlgebra.Algebra X (Set I)) → ProductAlgebra.Algebra X (Set I)) (hE : B_ext E)
    (hcov : ∀ σ : leftFixer X (Set I),
      (∀ a : ProductAlgebra.Algebra X (Set t), σ.val (baseHom S t a) = baseHom S t a) →
      σ.val Δ = Δ ∧ ∀ r, Δ ⊓ E (mapName σ.val r) = Δ ⊓ σ.val (E r))
    (b : ProductAlgebra.Algebra X (Set S))
    (hb : Δ ⊓ E (homName (embedding S)
      (realName (fun n => realHom t ρ (coordinateBit n)))) = Δ ⊓ embedding S b) :
    ∀ r : bSet (ProductAlgebra.Algebra X (Set I)),
      (⊤ : ProductAlgebra.Algebra X (Set I)) ≤ r ⊆ᴮ omega →
      MeetsBaseDenseNames (baseHom S t) r →
      Δ ⊓ E r = Δ ⊓ ⨆ q : Condition ℕ,
        baseHom S t (productSection (embedding t) (realHom t ρ) b q) ⊓ bitPattern (nameBits r) q := by
  intro r hr hg
  have h := all_generic_open_reading_below hD S hS t ρ Δ E hE hcov b hb r hr hg
  simpa only [productOpenName, homName_conditionFamilyName, openValue_conditionFamilyName,
    patternValue_eq_bitPattern] using h

omit [Uncountable I] in
/-- Coefficient localization constructs the reference reading for an
arbitrary actual predicate; no covariance or formula encoding is needed. -/
theorem exists_local_reference_presentation {D : Set (RegularOpens X)} (hD : DenseOmegaClosed D)
    (T : Set I) (hT : T.Countable) (e : ℕ ↪ I)
    (E : bSet (ProductAlgebra.Algebra X (Set I)) → ProductAlgebra.Algebra X (Set I))
    (a : RegularOpens X) (ha : ⊥ < a) :
    ∃ d : RegularOpens X, d ∈ D ∧ ⊥ < d ∧ d ≤ a ∧
      ∃ S : Set I, S.Countable ∧ T ⊆ S ∧ ∃ hE : Set.range e ⊆ S,
        ∃ b : ProductAlgebra.Algebra X (Set S),
          leftHom d ⊓ E (homName (embedding S)
            (realName (fun m => realHom (retained S e) (complementIso S e hE)
              (coordinateBit m)))) = leftHom d ⊓ embedding S b := by
  let r : bSet (ProductAlgebra.Algebra X (Set I)) :=
    realName (fun m => rightHom (coordinateBit (e m)))
  obtain ⟨d, hdD, hd, hda, S, hS, hTS, b, hb⟩ := exists_local_reference_factor hD
    (E r) (T ∪ Set.range e) (hT.union (Set.countable_range e)) a ha
  let hE : Set.range e ⊆ S := Set.subset_union_right.trans hTS
  refine ⟨d, hdD, hd, hda, S, hS, Set.subset_union_left.trans hTS, hE, b, ?_⟩
  rw [reference_name]
  exact hb

section Covariance

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

theorem formula_covariance_below {n : ℕ} (φ : bounded_formula language (n + 1))
    (w : DVec (bSet β) n) (σ : β ≃o β) (Δ : β)
    (hw : ∀ i : Fin n, Δ ≤ mapName σ (w.nth i.val i.isLt) =ᴮ w.nth i.val i.isLt)
    (r : bSet β) :
    Δ ⊓ realize φ (.cons (mapName σ r) w) = Δ ⊓ σ (realize φ (.cons r w)) := by
  rw [← realize_covariance]
  apply (realize_congr_below φ (DVec.map (mapName σ) (.cons r w))
    (.cons (mapName σ r) w) Δ ?_).symm
  intro i
  refine Fin.cases (le_top.trans bv_refl) (fun j => ?_) i
  change Δ ≤ (DVec.map (mapName σ) w).nth j.val j.isLt =ᴮ w.nth j.val j.isLt
  rw [DVec.map_nth]
  exact hw j

theorem formula_pair_covariance_below {n : ℕ} (φ : bounded_formula language (n + 2))
    (w : DVec (bSet β) n) (σ : β ≃o β) (Δ : β)
    (hw : ∀ i : Fin n, Δ ≤ mapName σ (w.nth i.val i.isLt) =ᴮ w.nth i.val i.isLt)
    (x y : bSet β) :
    Δ ⊓ realize φ (.cons (mapName σ x) (.cons (mapName σ y) w)) =
      Δ ⊓ σ (realize φ (.cons x (.cons y w))) := by
  rw [← realize_covariance]
  apply (realize_congr_below φ (DVec.map (mapName σ) (.cons x (.cons y w)))
    (.cons (mapName σ x) (.cons (mapName σ y) w)) Δ ?_).symm
  intro i
  refine Fin.cases (le_top.trans bv_refl)
    (fun j => Fin.cases (le_top.trans bv_refl) (fun k => ?_) j) i
  change Δ ≤ (DVec.map (mapName σ) w).nth k.val k.isLt =ᴮ w.nth k.val k.isLt
  rw [DVec.map_nth]
  exact hw k

theorem pairPredicate_covariance_below (R : bSet β → bSet β → β)
    (σ : β ≃o β) (Δ : β)
    (hR : ∀ x y, Δ ⊓ R (mapName σ x) (mapName σ y) = Δ ⊓ σ (R x y))
    (z : bSet β) :
    Δ ⊓ ProductRealPairGenerics.pairPredicate R (mapName σ z) =
      Δ ⊓ σ (ProductRealPairGenerics.pairPredicate R z) := by
  unfold ProductRealPairGenerics.pairPredicate
  rw [realPairRow_covariance, realPairRow_covariance]
  exact hR _ _

end Covariance

end Scotts.Cohen.ProductEquivariantReading
end Mod_Scotts_Cohen_ProductEquivariantReading

section Mod_Scotts_Cohen_ProductKuratowskiUlam
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Null sections in the actual product category ideal

After choosing the first real, its section's nullity base is attained on a
positive left refinement. The right rectangle and its first-coordinate pattern
remain positive on that refinement. A second real fresh from the attained base
then contradicts any positive coefficient of a reading of the pair relation.
No CCC assumption on the full product or global nullity-base choice is used.
-/

namespace Scotts.Cohen.ProductCategoryIdeal

set_option backward.isDefEq.respectTransparency false

open Set bSet Lattice Flypitch Flypitch.RegularOpens Scotts.Forcing
open ProductAlgebra ProductCoordinateFactors OpenReading
open scoped Flypitch

variable {I X : Type} [TopologicalSpace X] [Nonempty X] [Uncountable I]

/-- The all-sections-null implication of Kuratowski--Ulam below the original
product condition, from an actual conditional all-generic reading. -/
theorem null_of_null_sections_of_reading_below
    {D : Set (RegularOpens X)} (hD : DenseOmegaClosed D)
    (S : Set I) (hS : S.Countable)
    (R : bSet (ProductAlgebra.Algebra X (Set I)) →
      bSet (ProductAlgebra.Algebra X (Set I)) → ProductAlgebra.Algebra X (Set I))
    (hl : ∀ y, B_ext (fun x => R x y)) (hr : ∀ x, B_ext (R x))
    (d : Condition ℕ → ProductAlgebra.Algebra X (Set S))
    (Δ : ProductAlgebra.Algebra X (Set I))
    (hread : ∀ z : bSet (ProductAlgebra.Algebra X (Set I)),
      (⊤ : ProductAlgebra.Algebra X (Set I)) ≤ z ⊆ᴮ omega →
      MeetsBaseDenseNames (embedding S) z →
      Δ ⊓ ProductRealPairGenerics.pairPredicate R z =
        Δ ⊓ ⨆ q, embedding S (d q) ⊓ bitPattern (nameBits z) q)
    (hsections : ∀ x : bSet (ProductAlgebra.Algebra X (Set I)),
      (⊤ : ProductAlgebra.Algebra X (Set I)) ≤ x ⊆ᴮ omega → Δ ≤ nullValue (R x)) :
    Δ ≤ nullValue (ProductRealPairGenerics.pairPredicate R) := by
  classical
  have hN := nullValue_eq_compl_of_reading_below S hS _
    (ProductRealPairGenerics.pairPredicate_ext R hl hr) d Δ hread
  have hA : Δ ≤ (⨆ q, embedding S (d q))ᶜ := by
    apply le_compl_iff_disjoint_right.mpr
    apply disjoint_iff_inf_le.mpr
    rw [inf_iSup_eq]
    apply iSup_le
    intro q
    by_contra hzero
    let Γ := Δ ⊓ embedding S (d q)
    have hΓ : ⊥ < Γ := bot_lt_iff_ne_bot.mpr (fun h => hzero h.le)
    obtain ⟨a, b, ha, hb, hab⟩ := exists_positive_rectangle_below Γ hΓ
    obtain ⟨U, hU, hbU⟩ := exists_countable_support b
    obtain ⟨e, he, _, _⟩ := exists_fresh_coordinateReal (S ∪ U) (hS.union hU)
    let x : bSet (ProductAlgebra.Algebra X (Set I)) := ProductRealPairGenerics.coordinateReal e
    have hxr : (⊤ : ProductAlgebra.Algebra X (Set I)) ≤ x ⊆ᴮ omega :=
      ProductRealPairGenerics.coordinateReal_real e
    let px := coordinateRealHom e (realPairCondition q false).value
    have hxsource : ⊥ < px :=
      ProductRealPairGenerics.coordinate_pattern_source_pos e (realPairCondition q false)
    have hUe : Disjoint U (Set.range e) := by
      apply Set.disjoint_left.mpr
      rintro i hi ⟨n, rfl⟩
      exact he n (Or.inr hi)
    have hbx : ⊥ < b ⊓ px :=
      supported_inf_pos hUe hbU (coordinateProjection_preimage_supported _ _) hb hxsource
    obtain ⟨c, _hcD, hc, hca, T, hT, hnull⟩ := exists_local_base hD (R x) a ha
    have hnullT : leftHom (Y := Set I) c ⊓ Δ ≤ nullOverValue (embedding T) (R x) :=
      ((inf_le_inf_left _ (hsections x hxr)).trans_eq hnull).trans inf_le_right
    obtain ⟨f, hf, _, _⟩ := exists_fresh_coordinateReal (((S ∪ U) ∪ Set.range e) ∪ T)
      (((hS.union hU).union (Set.countable_range e)).union hT)
    let y : bSet (ProductAlgebra.Algebra X (Set I)) := ProductRealPairGenerics.coordinateReal f
    have hyr : (⊤ : ProductAlgebra.Algebra X (Set I)) ≤ y ⊆ᴮ omega :=
      ProductRealPairGenerics.coordinateReal_real f
    have hfy : (⊤ : ProductAlgebra.Algebra X (Set I)) ≤ baseGenericValue (embedding T) y :=
      (baseGenericValue_top_iff _ _).mpr
        (ProductFreshGenerics.fresh_real_meets_base_dense_names T f (fun n hn => hf n (Or.inr hn)))
    have havoid : leftHom (Y := Set I) c ⊓ Δ ≤ (R x y)ᶜ :=
      (le_inf hnullT (le_top.trans (le_inf hyr hfy))).trans
        ((le_nullOverValue_iff (embedding (X := X) T) (R x)
          (nullOverValue (embedding (X := X) T) (R x))).mp le_rfl y)
    let py := coordinateRealHom f (realPairCondition q true).value
    have hysource : ⊥ < py :=
      ProductRealPairGenerics.coordinate_pattern_source_pos f (realPairCondition q true)
    have hUf : Disjoint (U ∪ Set.range e) (Set.range f) := by
      apply Set.disjoint_left.mpr
      rintro i hi ⟨n, rfl⟩
      rcases hi with hi | hi
      · exact hf n (Or.inl (Or.inl (Or.inr hi)))
      · exact hf n (Or.inl (Or.inr hi))
    have hright : ⊥ < (b ⊓ px) ⊓ py := supported_inf_pos hUf
      ((hbU.mono Set.subset_union_left).inter
        ((coordinateProjection_preimage_supported _ _).mono Set.subset_union_right))
      (coordinateProjection_preimage_supported _ _) hbx hysource
    let Q := rectangle c ((b ⊓ px) ⊓ py)
    have hQ : ⊥ < Q := (rectangle_pos_iff _ _).mpr ⟨hc, hright⟩
    have hQΓ : Q ≤ Γ :=
      (inf_le_inf (OrderHomClass.monotone leftHom hca)
        (OrderHomClass.monotone rightHom (inf_le_left.trans inf_le_left))).trans hab
    have hQΔ : Q ≤ leftHom c ⊓ Δ := le_inf inf_le_left (hQΓ.trans inf_le_left)
    have hef : Disjoint (Set.range e) (Set.range f) := hUf.mono_left Set.subset_union_right
    let rs : Bool → bSet (ProductAlgebra.Algebra X (Set I)) := fun b => if b then y else x
    let z := realPairCode rs
    have hzreal : (⊤ : ProductAlgebra.Algebra X (Set I)) ≤ z ⊆ᴮ omega := realPairCode_real rs
    have hzg : MeetsBaseDenseNames (embedding (X := X) S) z :=
      ProductRealPairGenerics.realPairCode_coordinate_generic S e f hef
        (fun n hn => he n (Or.inl hn)) (fun n hn => hf n (Or.inl (Or.inl (Or.inl hn))))
    have hzR : ProductRealPairGenerics.pairPredicate R z = R x y :=
      ProductRealPairGenerics.pairPredicate_code R hl hr rs (fun b => by
        cases b <;> first | exact hxr | exact hyr)
    have hQpattern : Q ≤ bitPattern (nameBits z) q := by
      apply le_trans ?_ (bitPattern_pair_rows_le rs q)
      change Q ≤ bitPattern (nameBits x) (realPairCondition q false) ⊓
        bitPattern (nameBits y) (realPairCondition q true)
      rw [ProductRealPairGenerics.coordinateReal_pattern, ProductRealPairGenerics.coordinateReal_pattern]
      exact le_inf
        (inf_le_right.trans (OrderHomClass.monotone rightHom (inf_le_left.trans inf_le_right)))
        (inf_le_right.trans (OrderHomClass.monotone rightHom inf_le_right))
    have hinside : Q ≤ R x y := by
      have hcut : Q ≤ Δ ⊓ ⨆ p, embedding S (d p) ⊓ bitPattern (nameBits z) p :=
        le_inf (hQΓ.trans inf_le_left)
          (le_iSup_of_le q (le_inf (hQΓ.trans inf_le_right) hQpattern))
      rw [← hread z hzreal hzg, hzR] at hcut
      exact hcut.trans inf_le_right
    exact not_le_of_gt hQ ((le_inf hinside (hQΔ.trans havoid)).trans_eq inf_compl_eq_bot)
  exact ((le_inf le_rfl hA).trans_eq hN.symm).trans inf_le_right

end Scotts.Cohen.ProductCategoryIdeal
end Mod_Scotts_Cohen_ProductKuratowskiUlam

section Mod_Scotts_Forcing_BooleanBranchPrefixes
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Prefix agreement and the first difference of Boolean branches

First differences form a disjoint cover of the complement of full agreement.
Only well-foundedness is used: no distributivity over an uncountable family
of choices, or common ground reading of an entire branch, is assumed.
-/

open Lattice
open scoped Flypitch

namespace Scotts.Forcing.BooleanBranchPrefixes

open BooleanBranchDiagonal

variable {β κ : Type} [NontrivialCompleteBooleanAlgebra β]
  [LinearOrder κ]

noncomputable def prefixEq (η ζ : κ → β) (i : κ) : β :=
  ⨅ j : Set.Iio i, biimp (η j.val) (ζ j.val)

noncomputable def firstDifference (η ζ : κ → β) (i : κ) : β :=
  prefixEq η ζ i ⊓ (biimp (η i) (ζ i))ᶜ

theorem branchEq_le_prefixEq (η ζ : κ → β) (i : κ) :
    branchEq η ζ ≤ prefixEq η ζ i := by
  apply le_iInf
  intro j
  exact iInf_le _ j.val

theorem prefixEq_antitone (η ζ : κ → β) {i j : κ} (hij : i ≤ j) :
    prefixEq η ζ j ≤ prefixEq η ζ i := by
  apply le_iInf
  intro k
  exact iInf_le (fun l : Set.Iio j => biimp (η l.val) (ζ l.val))
    ⟨k.val, lt_of_lt_of_le k.property hij⟩

variable [WellFoundedLT κ]

/-- Disjointness from every first-difference piece forces full agreement. -/
theorem le_branchEq_of_firstDifference_disjoint (η ζ : κ → β) (a : β)
    (h : ∀ i, a ⊓ firstDifference η ζ i = ⊥) : a ≤ branchEq η ζ := by
  apply le_iInf
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have hp : a ≤ prefixEq η ζ i := by
      apply le_iInf
      intro j
      exact ih j.val j.property
    have hd : a ⊓ (biimp (η i) (ζ i))ᶜ = ⊥ := by
      apply bot_unique
      apply le_trans ?_ (h i).le
      exact le_inf inf_le_left (le_inf (inf_le_left.trans hp) inf_le_right)
    simpa only [compl_compl] using (disjoint_iff.mpr hd).le_compl_right

omit [WellFoundedLT κ] in
theorem firstDifference_disjoint (η ζ : κ → β) {i j : κ} (hne : i ≠ j) :
    firstDifference η ζ i ⊓ firstDifference η ζ j = ⊥ := by
  apply bot_unique
  rcases lt_or_gt_of_ne hne with hij | hji
  · have he : prefixEq η ζ j ≤ biimp (η i) (ζ i) :=
      iInf_le (fun l : Set.Iio j => biimp (η l.val) (ζ l.val)) ⟨i, hij⟩
    exact bv_absurd _ ((inf_le_right.trans inf_le_left).trans he)
      (inf_le_left.trans inf_le_right)
  · have he : prefixEq η ζ i ≤ biimp (η j) (ζ j) :=
      iInf_le (fun l : Set.Iio i => biimp (η l.val) (ζ l.val)) ⟨j, hji⟩
    exact bv_absurd _ ((inf_le_left.trans inf_le_left).trans he)
      (inf_le_right.trans inf_le_right)

omit [WellFoundedLT κ] in
theorem firstDifference_le_compl_branchEq (η ζ : κ → β) (i : κ) :
    firstDifference η ζ i ≤ (branchEq η ζ)ᶜ := by
  apply inf_le_right.trans
  exact compl_le_compl (iInf_le _ i)

/-- Every failure of full agreement occurs on a first-difference piece. -/
theorem iSup_firstDifference (η ζ : κ → β) :
    (⨆ i, firstDifference η ζ i) = (branchEq η ζ)ᶜ := by
  apply le_antisymm (iSup_le (firstDifference_le_compl_branchEq η ζ))
  have h : (⨆ i, firstDifference η ζ i)ᶜ ≤ branchEq η ζ := by
    apply le_branchEq_of_firstDifference_disjoint
    intro i
    apply bot_unique
    exact bv_absurd _ (inf_le_right.trans (le_iSup _ i)) inf_le_left
  simpa only [compl_compl] using compl_le_compl h

/-- A relation separated on each possible first split is separated for
arbitrary Boolean-valued branches. -/
theorem relation_le_branchEq (η ζ : κ → β) (a e : β)
    (h : ∀ i, (a ⊓ e) ⊓ firstDifference η ζ i = ⊥) :
    a ⊓ e ≤ branchEq η ζ :=
  le_branchEq_of_firstDifference_disjoint η ζ (a ⊓ e) h

end Scotts.Forcing.BooleanBranchPrefixes
end Mod_Scotts_Forcing_BooleanBranchPrefixes

section Mod_Scotts_Forcing_ProductRelativeOrbitDiagonal
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Relative orbit covers exclude a Boolean branch isometry

This is a conditional endpoint: the map from all Boolean-valued branches to
actual relative automorphisms is an explicit input, as are its locality and
separation laws. The theorem does not construct that map.
-/

open Lattice
open scoped Flypitch

namespace Scotts.Forcing.ProductRelativeOrbitDiagonal

open ProductRelativeAutomorphisms ProductRelativeOrbit BooleanBranchDiagonal

variable {α β κ : Type} [NontrivialCompleteBooleanAlgebra α]
  [NontrivialCompleteBooleanAlgebra β]

/-- Locality and separation of a branch map suffice separately. The orbit
representatives only need to cover below the retained condition. -/
theorem cover_le_bot_of_branch_bounds
    (L : CompleteLatticeHom α β) (x : bSet β) (ρ : κ → fixer L)
    (a : α) (Φ : (κ → α) → fixer L)
    (hcover : ∀ σ : fixer L, a ≤ ⨆ i, orbitEq L x σ (ρ i))
    (hlocal : ∀ η ζ, a ⊓ branchEq η ζ ≤ orbitEq L x (Φ η) (Φ ζ))
    (hseparate : ∀ η ζ, a ⊓ orbitEq L x (Φ η) (Φ ζ) ≤ branchEq η ζ) : a ≤ ⊥ := by
  apply BooleanBranchDiagonal.cover_le_bot a (fun η i => orbitEq L x (Φ η) (ρ i))
  · intro η ζ i
    have hreverse : (a ⊓ branchEq η ζ) ⊓ orbitEq L x (Φ η) (ρ i) ≤
        orbitEq L x (Φ ζ) (Φ η) :=
      (inf_le_left.trans (hlocal η ζ)).trans_eq (orbitEq_symm L x (Φ η) (Φ ζ))
    exact (le_inf hreverse inf_le_right).trans (orbitEq_trans L x (Φ ζ) (Φ η) (ρ i))
  · intro η ζ i
    have heq : (a ⊓ orbitEq L x (Φ η) (ρ i)) ⊓ orbitEq L x (Φ ζ) (ρ i) ≤
        orbitEq L x (Φ η) (Φ ζ) :=
      (le_inf (inf_le_left.trans inf_le_right)
        (inf_le_right.trans_eq (orbitEq_symm L x (Φ ζ) (ρ i)))).trans
          (orbitEq_trans L x (Φ η) (ρ i) (Φ ζ))
    exact (le_inf (inf_le_left.trans inf_le_left) heq).trans (hseparate η ζ)
  · intro η
    exact hcover (Φ η)

/-- An isometry on a retained Boolean condition forces that condition to be
zero whenever its target orbit has the indexed cover. -/
theorem isometric_cover_le_bot
    (L : CompleteLatticeHom α β) (x : bSet β) (ρ : κ → fixer L)
    (a : α) (Φ : (κ → α) → fixer L)
    (hcover : ∀ σ : fixer L, a ≤ ⨆ i, orbitEq L x σ (ρ i))
    (hisometry : ∀ η ζ,
      a ⊓ orbitEq L x (Φ η) (Φ ζ) = a ⊓ branchEq η ζ) : a ≤ ⊥ :=
  cover_le_bot_of_branch_bounds L x ρ a Φ hcover
    (fun η ζ => (hisometry η ζ).symm.le.trans inf_le_right)
    (fun η ζ => (hisometry η ζ).le.trans inf_le_right)

theorem no_isometric_cover_below
    (L : CompleteLatticeHom α β) (x : bSet β) (ρ : κ → fixer L)
    {a : α} (ha : ⊥ < a) (Φ : (κ → α) → fixer L)
    (hcover : ∀ σ : fixer L, a ≤ ⨆ i, orbitEq L x σ (ρ i))
    (hisometry : ∀ η ζ,
      a ⊓ orbitEq L x (Φ η) (Φ ζ) = a ⊓ branchEq η ζ) : False :=
  (not_lt_of_ge (isometric_cover_le_bot L x ρ a Φ hcover hisometry)) ha

/-- The global orbit-cover formulation used by the relative-index argument.
The branch isometry is still an explicit, indispensable hypothesis. -/
theorem no_isometric_cover
    (L : CompleteLatticeHom α β) (x : bSet β) (ρ : κ → fixer L)
    (hcover : ∀ σ : fixer L, (⨆ i, orbitEq L x σ (ρ i)) = ⊤)
    {a : α} (ha : ⊥ < a) (Φ : (κ → α) → fixer L)
    (hisometry : ∀ η ζ,
      a ⊓ orbitEq L x (Φ η) (Φ ζ) = a ⊓ branchEq η ζ) : False :=
  no_isometric_cover_below L x ρ ha Φ
    (fun σ => le_top.trans_eq (hcover σ).symm) hisometry

end Scotts.Forcing.ProductRelativeOrbitDiagonal
end Mod_Scotts_Forcing_ProductRelativeOrbitDiagonal

section Mod_Scotts_Forcing_MixedArithmeticRows
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Disjoint Boolean presentations of arbitrary internally recognized rows.
Their coordinate interpretation satisfies Łoś without globally fixing syntax,
arity, or parameter representatives. -/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.MixedArithmeticRows

open ArithmeticRowValues InternalRowNormalization InternalArithmeticDiagonal
open InternalUltrapowerRelations InternalUltrapowerCode BooleanArithmeticTruth
open InternalUltrapowerCoordinates InternalUltrafilterLogic BooleanDisjointRefinement
variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

structure Presentation (U r : bSet β) (Γ : β) where
  Index : Type
  weight : Index → β
  row : Index → Row β
  below : ∀ i, weight i ≤ Γ
  disjoint : ∀ i j, i ≠ j → weight i ⊓ weight j = ⊥
  covers : Γ ≤ ⨆ i, weight i
  functions : ∀ i j, weight i ≤ is_function omega omega ((row i).parameters j)
  code : ∀ i, weight i ≤ r =ᴮ quotientRowCode U (row i)

theorem exists_presentation {U r : bSet β} {Γ : β} (hr : Γ ≤ validRow (quotientDomain U) r) :
    Nonempty (Presentation U r Γ) := by
  classical
  let good (a : β) : Prop := a ≤ Γ ∧ ∃ q : Row β,
    (∀ j, a ≤ is_function omega omega (q.parameters j)) ∧ a ≤ r =ᴮ quotientRowCode U q
  let I := {a : β // good a}
  let q : I → Row β := fun i => Classical.choose i.property.2
  have hq (i : I) : (∀ j, i.val ≤ is_function omega omega ((q i).parameters j)) ∧
      i.val ≤ r =ᴮ quotientRowCode U (q i) := Classical.choose_spec i.property.2
  have hcover : Γ ≤ ⨆ i : I, i.val := by
    apply FiniteCheck.le_of_locally_le; intro Δ hΔ hΔΓ
    obtain ⟨r', Θ, hΘ, hΘΔ, hfun, hcode⟩ := exists_local_row hΔ (hΔΓ.trans hr)
    let i : I := ⟨Θ, hΘΔ.trans hΔΓ, r', hfun, hcode⟩
    exact ⟨Θ, hΘ, hΘΔ, le_iSup_of_le i le_rfl⟩
  obtain ⟨w, hle, hdis, hsup⟩ := exists_refinement (fun i : I => i.val)
  exact ⟨⟨I, w, q, fun i => (hle i).trans i.property.1, hdis, hcover.trans_eq hsup.symm,
    fun i j => (hle i).trans ((hq i).1 j), fun i => (hle i).trans (hq i).2⟩⟩

noncomputable def coordinateValue {U r : bSet β} {Γ : β} (S : Presentation U r Γ)
    (m : ℕ) (x : bSet β) : β := ⨆ i, S.weight i ⊓ coordinateTruth (S.row i) m x

theorem coordinateValue_ext {U r : bSet β} {Γ : β} (S : Presentation U r Γ) (m : ℕ) :
    B_ext (coordinateValue S m) :=
  B_ext_iSup (h := fun i => B_ext_inf B_ext_const (coordinateTruth_ext (S.row i) m))

theorem piece_value {U r : bSet β} {Γ : β} (S : Presentation U r Γ) (i : S.Index)
    (m : ℕ) (x : bSet β) :
    S.weight i ⊓ coordinateValue S m x = S.weight i ⊓ coordinateTruth (S.row i) m x :=
  disjoint_piece S.weight S.disjoint _ i

theorem equality_of_cover {ι : Type} (w : ι → β) {Γ a b : β}
    (hc : Γ ≤ ⨆ i, w i) (he : ∀ i, w i ⊓ a = w i ⊓ b) : Γ ⊓ a = Γ ⊓ b := by
  apply le_antisymm
  · apply le_inf inf_le_left
    apply (inf_le_inf_right a hc).trans
    rw [iSup_inf_eq]; apply iSup_le; intro i
    exact (he i).le.trans inf_le_right
  · apply le_inf inf_le_left
    apply (inf_le_inf_right b hc).trans
    rw [iSup_inf_eq]; apply iSup_le; intro i
    exact (he i).ge.trans inf_le_right

/-- Uniform Łoś for an arbitrary internally recognized row, presented by a
disjoint Boolean mixture of actual formulas and actual quotient parameters. -/
theorem row_los {U r f : bSet β} {Γ : β} (S : Presentation U r Γ)
    (hU : Γ ≤ InternalUltrafilter.value U) (hf : Γ ≤ is_function omega omega f) :
    Γ ⊓ ArithmeticRowValues.rowTruth (ultrapower U) r (className U f) =
      Γ ⊓ (truthName (fun m => coordinateValue S m (coordinate f m)) ∈ᴮ U) := by
  apply equality_of_cover S.weight S.covers
  intro i
  have hfi := (S.below i).trans hf
  have he := ArithmeticCheckSets.restricted_extensional
    (rowTruth_ext_row (ultrapower U) (className U f)) (S.code i)
  have hcanonical := quotient_truth U (S.row i) (className U f) (S.functions i) (class_mem_quotient hfi)
  have hlos := InternalArithmeticDiagonal.row_los (S.row i) ((S.below i).trans hU) (S.functions i) hfi
  have hset := truthName_congr (fun m => piece_value S i m (coordinate f m))
  exact he.trans (hcanonical.trans (hlos.trans (restricted_mem_congr hset).symm))

end Scotts.Forcing.MixedArithmeticRows
end Mod_Scotts_Forcing_MixedArithmeticRows

section Mod_Scotts_Cohen_CollapseCohenOrbitCover
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! An actual ground-omega-one family of relative automorphisms covers the
orbit of a small-family member in the collapse Boolean sense. This replaces
the invalid native global orbit-cardinality estimate for the product. -/

open bSet collapse_algebra
open scoped Flypitch

namespace Scotts.Cohen.CollapseCohenOrbitCover

open Scotts.Forcing Scotts.Forcing.ProductRelativeAutomorphisms
open Scotts.Forcing.ProductRelativeOrbit

variable {I ι : Type} [Infinite I]

local instance collapseTopology :
    TopologicalSpace (CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals) :=
  Flypitch.collapseSpace CollapseCohen.GroundOmegaOne CollapseCohen.GroundReals

noncomputable abbrev RelativeGroup (I : Type) := fixer (CollapseCohen.collapseEmbedding I)

/-- Orbit membership is sufficient. The representatives belong to the full
relative automorphism group, not just the lifted ground Cohen subgroup. -/
theorem exists_omegaOne_cover_of_orbit_members
    (hI : Cardinal.mk I ≤ Cardinal.continuum) (hι : Cardinal.mk ι ≤ Cardinal.continuum)
    (e : ι → bSet (CollapseCohen.Algebra I)) (x : bSet (CollapseCohen.Algebra I))
    (hx : ∀ σ : RelativeGroup I,
      (⊤ : CollapseCohen.Algebra I) ≤ mapName σ.val x ∈ᴮ familyName e) :
    ∃ ρ : CollapseCohen.GroundOmegaOne → RelativeGroup I, ∀ σ : RelativeGroup I,
      (⨆ i, orbitEq (CollapseCohen.collapseEmbedding I) x σ (ρ i)) = ⊤ := by
  have hm := hx 1
  rw [mem_familyName] at hm
  obtain ⟨i, _⟩ := nonzero_inf_of_nonzero_le_supr
    (show (⊥ : CollapseCohen.Algebra I) < ⊤ from bot_lt_top) hm
  let : Nonempty ι := ⟨i⟩
  let C := ℕ → Scotts.Cohen.Algebra I × ι
  have hC : Cardinal.mk C ≤ Cardinal.continuum :=
    sequence_code_cardinal_le_continuum (algebra_cardinal_le_continuum hI) hι
  let code : RelativeGroup I → C → 𝔹_collapse.{0} := fun σ c =>
    ProductMemberCodeValues.codeValue e (mapName σ.val x) c
  have hsame (σ τ : RelativeGroup I) (c : C) :
      code σ c ⊓ code τ c ≤ orbitEq (CollapseCohen.collapseEmbedding I) x σ τ :=
    ProductMemberCodeValues.same_code e (mapName σ.val x) (mapName τ.val x) c
  have hcover (σ : RelativeGroup I) : (⨆ c, code σ c) = ⊤ :=
    ProductMemberCodeValues.codes_cover Flypitch.principalOpens_denseOmegaClosed
      (Scotts.Cohen.ccc I) e (mapName σ.val x) (hx σ)
  obtain ⟨q, hd, hr, hc⟩ := CollapsedCataloguePartitions.exists_partitions hC
  exact ProductRelativeOrbitCover.exists_reindexed_cover
    (CollapseCohen.collapseEmbedding I) x code hsame hcover q hd hr hc

/-- Apply the cover to any actual member of an invariant enumerated family;
the entries and the member have unrestricted rank. No ambient CH is assumed. -/
theorem exists_omegaOne_cover
    (hI : Cardinal.mk I ≤ Cardinal.continuum) (hι : Cardinal.mk ι ≤ Cardinal.continuum)
    (e : ι → bSet (CollapseCohen.Algebra I)) (A x : bSet (CollapseCohen.Algebra I))
    (he : (⊤ : CollapseCohen.Algebra I) ≤ A =ᴮ familyName e)
    (hA : ∀ σ : RelativeGroup I, (⊤ : CollapseCohen.Algebra I) ≤ mapName σ.val A =ᴮ A)
    (hx : (⊤ : CollapseCohen.Algebra I) ≤ x ∈ᴮ A) :
    ∃ ρ : CollapseCohen.GroundOmegaOne → RelativeGroup I, ∀ σ : RelativeGroup I,
      (⨆ i, orbitEq (CollapseCohen.collapseEmbedding I) x σ (ρ i)) = ⊤ := by
  apply exists_omegaOne_cover_of_orbit_members hI hι e x
  intro σ
  exact subst_congr_mem_right' he (mapName_mem_of_family_invariant σ.val A x (hA σ) hx)

end Scotts.Cohen.CollapseCohenOrbitCover
end Mod_Scotts_Cohen_CollapseCohenOrbitCover

section Mod_Scotts_Forcing_RelativeCosetSeparation
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Local coset separation for the actual relative name action

For every retained base condition the name's stabilizer is a subgroup of the
full relative automorphism group. Local equality of conjugated Boolean actions
therefore transfers stabilizer membership, without assuming normality. All
name comparisons use the actual recursive automorphism action.
-/

open bSet
open scoped Flypitch

namespace Scotts.Forcing.RelativeCosetSeparation

open ProductRelativeAutomorphisms ProductRelativeOrbit ProductRelativeWitness

variable {α β : Type} [NontrivialCompleteBooleanAlgebra α]
  [NontrivialCompleteBooleanAlgebra β]

theorem stabilizer_eq_orbitEq (L : CompleteLatticeHom α β) (n : bSet β)
    (σ : fixer L) : stabilizerValue L n σ = orbitEq L n σ 1 := by
  change completeInterior L (mapName σ.val n =ᴮ n) =
    completeInterior L (mapName σ.val n =ᴮ mapName (OrderIso.refl β) n)
  rw [mapName_refl]

theorem orbitEq_one_eq_stabilizer (L : CompleteLatticeHom α β) (n : bSet β)
    (σ : fixer L) : orbitEq L n σ 1 = stabilizerValue L n σ :=
  (stabilizer_eq_orbitEq L n σ).symm

@[simp] theorem stabilizer_one (L : CompleteLatticeHom α β) (n : bSet β) :
    stabilizerValue L n 1 = ⊤ := by
  rw [stabilizer_eq_orbitEq, orbitEq_refl]

theorem orbitEq_eq_stabilizer_inv_mul (L : CompleteLatticeHom α β) (n : bSet β)
    (σ τ : fixer L) : orbitEq L n σ τ = stabilizerValue L n (σ⁻¹ * τ) := by
  calc
    orbitEq L n σ τ = orbitEq L n (σ⁻¹ * σ) (σ⁻¹ * τ) :=
      (orbitEq_mul_left L n σ⁻¹ σ τ).symm
    _ = orbitEq L n (σ⁻¹ * τ) 1 := by rw [inv_mul_cancel, orbitEq_symm]
    _ = _ := (stabilizer_eq_orbitEq L n _).symm

@[simp] theorem stabilizer_inv (L : CompleteLatticeHom α β) (n : bSet β)
    (σ : fixer L) : stabilizerValue L n σ⁻¹ = stabilizerValue L n σ := by
  have he := orbitEq_eq_stabilizer_inv_mul L n σ 1
  simpa only [mul_one, ← stabilizer_eq_orbitEq] using he.symm

theorem stabilizer_mul (L : CompleteLatticeHom α β) (n : bSet β)
    (σ τ : fixer L) :
    stabilizerValue L n σ ⊓ stabilizerValue L n τ ≤ stabilizerValue L n (σ * τ) := by
  have he : orbitEq L n (σ * τ) σ = orbitEq L n τ 1 := by
    simpa only [mul_one] using orbitEq_mul_left L n σ τ 1
  have ht := orbitEq_trans L n (σ * τ) σ 1
  rw [he, ← stabilizer_eq_orbitEq, ← stabilizer_eq_orbitEq,
    ← stabilizer_eq_orbitEq] at ht
  simpa only [inf_comm] using ht

/-- Stabilizing the actual name on a fixed base cut is a subgroup. -/
def localStabilizer (L : CompleteLatticeHom α β) (n : bSet β) (a : α) :
    Subgroup (fixer L) where
  carrier := {σ | a ≤ stabilizerValue L n σ}
  one_mem' := by
    change a ≤ stabilizerValue L n 1
    rw [stabilizer_one]
    exact le_top
  mul_mem' := fun hσ hτ => (le_inf hσ hτ).trans (stabilizer_mul L n _ _)
  inv_mem' := by
    intro σ hσ
    change a ≤ stabilizerValue L n σ⁻¹
    rw [stabilizer_inv]
    exact hσ

@[simp] theorem mem_localStabilizer (L : CompleteLatticeHom α β) (n : bSet β)
    (a : α) (σ : fixer L) :
    σ ∈ localStabilizer L n a ↔ a ≤ stabilizerValue L n σ := Iff.rfl

theorem orbit_inverse_eq_stabilizer_product (L : CompleteLatticeHom α β) (n : bSet β)
    (u v : fixer L) : orbitEq L n u⁻¹ v = stabilizerValue L n (u * v) := by
  rw [orbitEq_eq_stabilizer_inv_mul, inv_inv]

theorem orbit_inverse_implies_stabilizer_product
    (L : CompleteLatticeHom α β) (n : bSet β) (u v : fixer L) {a : α}
    (ha : a ≤ orbitEq L n u⁻¹ v) : a ≤ stabilizerValue L n (u * v) := by
  rwa [orbit_inverse_eq_stabilizer_product] at ha

/-- If `v` moves the name throughout a region, the two candidates `u*q` and
`u*q*v` cannot both stabilize it anywhere in that region. -/
theorem one_of_two_outside (L : CompleteLatticeHom α β) (n : bSet β)
    (a : α) (u q v : fixer L) (hv : a ⊓ stabilizerValue L n v = ⊥) :
    a ≤ (stabilizerValue L n (u * q))ᶜ ⊔ (stabilizerValue L n (u * q * v))ᶜ := by
  have hpair := stabilizer_mul L n (u * q)⁻¹ (u * q * v)
  rw [stabilizer_inv, inv_mul_cancel_left] at hpair
  have hd : Disjoint a
      (stabilizerValue L n (u * q) ⊓ stabilizerValue L n (u * q * v)) :=
    (disjoint_iff.mpr hv).mono_right hpair
  simpa only [compl_inf] using hd.le_compl_right

/-- Applying a relative automorphism preserves the same retained cut. -/
theorem apply_cut (L : CompleteLatticeHom α β) (σ : fixer L) (a : α)
    {b c : β} (h : L a ⊓ b = L a ⊓ c) :
    L a ⊓ σ.val b = L a ⊓ σ.val c := by
  have he := congrArg σ.val h
  simpa only [map_inf, σ.property a] using he

/-- Local Boolean-action equality gives local membership in the same
name stabilizer, for arbitrary-rank names. -/
theorem stabilizer_of_local_agreement (L : CompleteLatticeHom α β) (n : bSet β)
    (a : α) (σ τ : fixer L)
    (heq : ∀ b : β, L a ⊓ σ.val b = L a ⊓ τ.val b)
    (hσ : a ≤ stabilizerValue L n σ) : a ≤ stabilizerValue L n τ := by
  apply (le_interior_iff L a _).mpr
  exact bv_trans (bv_symm (mapName_eq_of_local_agreement σ.val τ.val (L a) heq n))
    ((le_interior_iff L a _).mp hσ)

/-- The nonnormal-subgroup coset calculation remains valid when conjugated
actions agree only below the retained base condition. -/
theorem stabilizer_of_local_conjugate_eq
    (L : CompleteLatticeHom α β) (n : bSet β) (a : α) (A B X Y : fixer L)
    (hab : a ≤ orbitEq L n A B) (hx : a ≤ stabilizerValue L n X)
    (hconj : ∀ b : β,
      L a ⊓ (A * X * A⁻¹).val b = L a ⊓ (B * Y * B⁻¹).val b) :
    a ≤ stabilizerValue L n Y := by
  let Z := A⁻¹ * B
  have hz : Z ∈ localStabilizer L n a := by
    change a ≤ stabilizerValue L n (A⁻¹ * B)
    rwa [← orbitEq_eq_stabilizer_inv_mul]
  have hX : X ∈ localStabilizer L n a := hx
  have hC : Z⁻¹ * X * Z ∈ localStabilizer L n a :=
    (localStabilizer L n a).mul_mem
      ((localStabilizer L n a).mul_mem ((localStabilizer L n a).inv_mem hz) hX) hz
  apply stabilizer_of_local_agreement L n a (Z⁻¹ * X * Z) Y _ hC
  intro b
  have he : L a ⊓ (B⁻¹ * (A * X * A⁻¹) * B).val b =
      L a ⊓ (B⁻¹ * (B * Y * B⁻¹) * B).val b := by
    change L a ⊓ B.val.symm ((A * X * A⁻¹).val (B.val b)) =
      L a ⊓ B.val.symm ((B * Y * B⁻¹).val (B.val b))
    exact apply_cut L B⁻¹ a (hconj (B.val b))
  have hleft : B⁻¹ * (A * X * A⁻¹) * B = Z⁻¹ * X * Z := by
    dsimp only [Z]
    group
  have hright : B⁻¹ * (B * Y * B⁻¹) * B = Y := by group
  rwa [hleft, hright] at he

theorem eq_bot_of_local_conjugate_split
    (L : CompleteLatticeHom α β) (n : bSet β) (a : α) (A B X Y : fixer L)
    (hab : a ≤ orbitEq L n A B) (hx : a ≤ stabilizerValue L n X)
    (hy : a ⊓ stabilizerValue L n Y = ⊥)
    (hconj : ∀ b : β,
      L a ⊓ (A * X * A⁻¹).val b = L a ⊓ (B * Y * B⁻¹).val b) : a = ⊥ := by
  have hY := stabilizer_of_local_conjugate_eq L n a A B X Y hab hx hconj
  exact (inf_eq_left.mpr hY).symm.trans hy

/-- An inside/outside stabilizer split separates the orbit values on the
whole retained region, provided the conjugated actions agree there. -/
theorem orbitEq_separated_of_local_conjugate_split
    (L : CompleteLatticeHom α β) (n : bSet β) (a : α) (A B X Y : fixer L)
    (hx : a ≤ stabilizerValue L n X) (hy : a ⊓ stabilizerValue L n Y = ⊥)
    (hconj : ∀ b : β,
      L a ⊓ (A * X * A⁻¹).val b = L a ⊓ (B * Y * B⁻¹).val b) :
    a ⊓ orbitEq L n A B = ⊥ := by
  apply eq_bot_of_local_conjugate_split L n (a ⊓ orbitEq L n A B) A B X Y
    inf_le_right (inf_le_left.trans hx)
  · rw [inf_right_comm, hy, bot_inf_eq]
  · intro b
    have he := congrArg (fun z => L (a ⊓ orbitEq L n A B) ⊓ z) (hconj b)
    have hle : L (a ⊓ orbitEq L n A B) ≤ L a := OrderHomClass.monotone L inf_le_left
    simpa only [← inf_assoc, inf_eq_left.mpr hle] using he

end Scotts.Forcing.RelativeCosetSeparation
end Mod_Scotts_Forcing_RelativeCosetSeparation

section Mod_Scotts_Cohen_HereditaryCertificateValues
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Exact values of the original literal arithmetic certificate formulas in
 the actual hereditary native structure. Every displayed quantifier ranges
 over hereditary names and powerset uses the internal operation. -/

open Fol bSet Lattice
open scoped Flypitch

namespace Scotts.Cohen.HereditaryCertificateValues

set_option backward.isDefEq.respectTransparency false
open Scotts.Forcing HereditaryBooleanModel
variable {I : Type}

noncomputable abbrev pair := HereditaryFunctionGraphs.orderedPair (I := I)
noncomputable abbrev omega : Carrier (Algebra I) := HereditaryZF.omega
noncomputable abbrev empty : Carrier (Algebra I) := HereditaryBooleanModel.empty
noncomputable abbrev tagB := HereditaryArithmeticGuards.tag (I := I)
noncomputable def memv (x y : Carrier (Algebra I)) : Algebra I := x.val ∈ᴮ y.val
noncomputable def eqv (x y : Carrier (Algebra I)) : Algebra I := x.val =ᴮ y.val
local infixl:80 " ∈ᴴ " => memv
local infixl:79 " =ᴴ " => eqv
noncomputable def binaryB (k : ℕ) (x y : Carrier (Algebra I)) := pair (tagB k) (pair x y)

@[simp] theorem native_forall {P : HereditaryNativeModel.model I → Algebra I} :
    (⨅ x : HereditaryNativeModel.model I, P x) = ⨅ x : Carrier (Algebra I), P x := rfl
@[simp] theorem native_exists {P : HereditaryNativeModel.model I → Algebra I} :
    (⨆ x : HereditaryNativeModel.model I, P x) = ⨆ x : Carrier (Algebra I), P x := rfl
@[simp] theorem native_eq {x y : HereditaryNativeModel.model I} :
    (HereditaryNativeModel.model I).eq x y = x =ᴴ y := rfl
@[simp] theorem native_mem {n} {v : DVec (HereditaryNativeModel.model I) n} (t s : bounded_term L_ZFC n) :
    boolean_realize_bounded_formula v (mem' t s) .nil =
      boolean_realize_bounded_term v t .nil ∈ᴴ boolean_realize_bounded_term v s .nil := rfl
@[simp] theorem native_pair {n} {v : DVec (HereditaryNativeModel.model I) n} (t s : bounded_term L_ZFC n) :
    boolean_realize_bounded_term v (pair' t s) .nil =
      pair (boolean_realize_bounded_term v t .nil) (boolean_realize_bounded_term v s .nil) := rfl
@[simp] theorem native_P {n} {v : DVec (HereditaryNativeModel.model I) n} (t : bounded_term L_ZFC n) :
    boolean_realize_bounded_term v (Powerset t) .nil =
      HereditaryZFBase.powerset (boolean_realize_bounded_term v t .nil) := rfl
@[simp] theorem native_omega {n} {v : DVec (HereditaryNativeModel.model I) n} :
    boolean_realize_bounded_term v omega' .nil = omega := rfl
@[simp] theorem native_empty {n} {v : DVec (HereditaryNativeModel.model I) n} :
    boolean_realize_bounded_term v emptyset' .nil = empty := rfl

@[simp] theorem native_var {n} (v : DVec (HereditaryNativeModel.model I) n) (i : Fin n) :
    boolean_realize_bounded_term v (.bd_var i) .nil = v.nth i.val i.isLt := rfl
@[simp] theorem native_falsum {n} (v : DVec (HereditaryNativeModel.model I) n) :
    boolean_realize_bounded_formula v .bd_falsum .nil = (⊥ : Algebra I) := rfl
@[simp] theorem native_equal {n} (v : DVec (HereditaryNativeModel.model I) n)
    (t s : bounded_term L_ZFC n) :
    boolean_realize_bounded_formula v (.bd_equal t s) .nil =
      (boolean_realize_bounded_term v t .nil) =ᴴ (boolean_realize_bounded_term v s .nil) := rfl
@[simp] theorem native_imp {n} (v : DVec (HereditaryNativeModel.model I) n)
    (p q : bounded_formula L_ZFC n) :
    boolean_realize_bounded_formula v (.bd_imp p q) .nil =
      imp (boolean_realize_bounded_formula v p .nil) (boolean_realize_bounded_formula v q .nil) := rfl
@[simp] theorem native_all {n} (v : DVec (HereditaryNativeModel.model I) n)
    (p : bounded_formula L_ZFC (n + 1)) :
    boolean_realize_bounded_formula v (.bd_all p) .nil =
      ⨅ x : Carrier (Algebra I), boolean_realize_bounded_formula (.cons x v) p .nil := rfl

noncomputable def functionValue (D A f : Carrier (Algebra I)) : Algebra I :=
  ⨅ x : Carrier (Algebra I), imp (x ∈ᴴ D) (⨆ y : Carrier (Algebra I), y ∈ᴴ A ⊓
    (pair x y ∈ᴴ f ⊓ ⨅ z : Carrier (Algebra I), imp (pair x z ∈ᴴ f) (z =ᴴ y)))
noncomputable def shapeValue (D A f : Carrier (Algebra I)) : Algebra I :=
  ⨅ z : Carrier (Algebra I), imp (z ∈ᴴ f) (⨆ x : Carrier (Algebra I), x ∈ᴴ D ⊓
    ⨆ y : Carrier (Algebra I), y ∈ᴴ A ⊓ z =ᴴ pair x y)
noncomputable def assignmentValue (D A f : Carrier (Algebra I)) : Algebra I :=
  functionValue D A f ⊓ shapeValue D A f
noncomputable def holdsValue (S n p g : Carrier (Algebra I)) : Algebra I := pair p (pair n g) ∈ᴴ S
noncomputable def successorValue (n m : Carrier (Algebra I)) : Algebra I :=
  ⨅ z : Carrier (Algebra I), _root_.biimp (z ∈ᴴ m) ((z ∈ᴴ n) ⊔ (z =ᴴ n))
noncomputable def appendValue (n g x w : Carrier (Algebra I)) : Algebra I :=
  ⨅ z : Carrier (Algebra I), _root_.biimp (z ∈ᴴ w) ((z ∈ᴴ g) ⊔ (z =ᴴ pair n x))
noncomputable def varCode (i : Carrier (Algebra I)) : Carrier (Algebra I) := pair (tagB 0) i
noncomputable def zeroCode : Carrier (Algebra I) := pair (tagB 1) empty
noncomputable def oneCode : Carrier (Algebra I) := pair (tagB 2) empty

noncomputable def value (E t N g z : Carrier (Algebra I)) : Algebra I := pair t (pair N (pair g z)) ∈ᴴ E

noncomputable def termClosed (T : Carrier (Algebra I)) : Algebra I :=
  (⨅ t : Carrier (Algebra I), ⨅ s : Carrier (Algebra I), imp (binaryB 3 t s ∈ᴴ T) ((t ∈ᴴ T) ⊓ (s ∈ᴴ T))) ⊓
  (⨅ t : Carrier (Algebra I), ⨅ s : Carrier (Algebra I), imp (binaryB 4 t s ∈ᴴ T) ((t ∈ᴴ T) ⊓ (s ∈ᴴ T)))

noncomputable def binaryClause (E t s N g f z D : Carrier (Algebra I)) : Algebra I :=
  ⨆ x : Carrier (Algebra I), (x ∈ᴴ D) ⊓ ⨆ y : Carrier (Algebra I), (y ∈ᴴ D) ⊓
    (value E t N g x ⊓ (value E s N g y ⊓ (pair (pair x y) z ∈ᴴ f)))

noncomputable def termClauses (D z₀ z₁ plus times T E N g z : Carrier (Algebra I)) : Algebra I :=
  (⨅ i : Carrier (Algebra I), imp (i ∈ᴴ omega) (imp (varCode i ∈ᴴ T)
    (_root_.biimp (value E (varCode i) N g z)
      ((pair i z ∈ᴴ g) ⊔ ((i ∈ᴴ N)ᶜ ⊓ (z =ᴴ z₀)))))) ⊓
  ((imp (zeroCode ∈ᴴ T) (_root_.biimp (value E zeroCode N g z) (z =ᴴ z₀))) ⊓
  ((imp (oneCode ∈ᴴ T) (_root_.biimp (value E oneCode N g z) (z =ᴴ z₁))) ⊓
  ((⨅ t : Carrier (Algebra I), ⨅ s : Carrier (Algebra I), imp (binaryB 3 t s ∈ᴴ T)
    (_root_.biimp (value E (binaryB 3 t s) N g z) (binaryClause E t s N g plus z D))) ⊓
  (⨅ t : Carrier (Algebra I), ⨅ s : Carrier (Algebra I), imp (binaryB 4 t s ∈ᴴ T)
    (_root_.biimp (value E (binaryB 4 t s) N g z) (binaryClause E t s N g times z D))))))

noncomputable def termRecursion (D z₀ z₁ plus times T E : Carrier (Algebra I)) : Algebra I :=
  termClosed T ⊓ ⨅ N : Carrier (Algebra I), imp (N ∈ᴴ omega) (⨅ g : Carrier (Algebra I),
    imp (assignmentValue N D g) (⨅ z : Carrier (Algebra I), imp (z ∈ᴴ D)
      (termClauses D z₀ z₁ plus times T E N g z)))

noncomputable def evaluation (D z₀ z₁ plus times t N g z : Carrier (Algebra I)) : Algebra I :=
  ⨆ T : Carrier (Algebra I), ⨆ E : Carrier (Algebra I), termRecursion D z₀ z₁ plus times T E ⊓
    ((t ∈ᴴ T) ⊓ value E t N g z)

section Formula

open Fol Erdos501.FOL
open Scotts.Arithmetic.TermEvaluation

set_option backward.isDefEq.respectTransparency false

private theorem material_biimp (a b : Algebra I) : _root_.biimp a b = bihimp a b := by
  simp only [_root_.biimp, bihimp, himp_eq, imp, sup_comm, inf_comm]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem termRecursionFormula_realize (D z₀ z₁ plus times T E : Carrier (Algebra I)) :
    boolean_realize_bounded_formula (S := HereditaryNativeModel.model I)
      (.cons E (.cons T (.cons times (.cons plus (.cons z₁ (.cons z₀ (.cons D .nil)))))))
      (tr recursionFormula) .nil = termRecursion D z₀ z₁ plus times T E := by
  simp only [recursionFormula, recursionF, closedF, binaryClauseF, valueF,
    varT', zeroT, oneT, addT, mulT, Scotts.FOL.Satisfaction.assignmentF,
    appF, isFunF, andsF, allIn, exIn, allF, exF, andF, orF, impF, iffF,
    notF, memF, eqF, varT, pairT, omT, empT, Scotts.FOL.Satisfaction.tagT, powT,
    tr_inf, tr_sup, tr_equal, tr_iff, tr, trT,
    FirstOrder.Language.Relations.boundedFormula₂, FirstOrder.Language.Relations.boundedFormula,
    Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, dif_pos,
    Matrix.cons_val_zero, Matrix.cons_val_one,
    boolean_realize_bounded_formula_and, boolean_realize_bounded_formula_or,
    boolean_realize_bounded_formula_biimp, native_mem,
    native_falsum, native_equal, native_imp, native_all, native_pair,
    native_P, native_omega,
    native_empty, native_var, DVec.nth,
    imp_bot, compl_iInf, compl_compl]
  simp only [← material_biimp]
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem evaluationFormula_realize (D z₀ z₁ plus times t N g z : Carrier (Algebra I)) :
    boolean_realize_bounded_formula (S := HereditaryNativeModel.model I)
      (.cons z (.cons g (.cons N (.cons t (.cons times (.cons plus
        (.cons z₁ (.cons z₀ (.cons D .nil)))))))))
      (tr evaluationFormula) .nil = evaluation D z₀ z₁ plus times t N g z := by
  simp only [evaluationFormula, evaluationF, recursionF, closedF, binaryClauseF, valueF,
    varT', zeroT, oneT, addT, mulT, Scotts.FOL.Satisfaction.assignmentF,
    appF, isFunF, andsF, allIn, exIn, allF, exF, andF, orF, impF, iffF,
    notF, memF, eqF, varT, pairT, omT, empT, Scotts.FOL.Satisfaction.tagT, powT,
    tr_inf, tr_sup, tr_equal, tr_iff, tr, trT,
    FirstOrder.Language.Relations.boundedFormula₂, FirstOrder.Language.Relations.boundedFormula,
    Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, dif_pos,
    Matrix.cons_val_zero, Matrix.cons_val_one,
    boolean_realize_bounded_formula_and, boolean_realize_bounded_formula_or,
    boolean_realize_bounded_formula_biimp, native_mem,
    native_falsum, native_equal, native_imp, native_all, native_pair,
    native_P, native_omega,
    native_empty, native_var, DVec.nth,
    imp_bot, compl_iInf, compl_compl]
  simp only [← material_biimp]
  rfl

end Formula

noncomputable def botCode : Carrier (Algebra I) := pair (tagB 5) empty
noncomputable def allCode (p : Carrier (Algebra I)) : Carrier (Algebra I) := pair (tagB 8) p

noncomputable def formulaClosed (T F : Carrier (Algebra I)) : Algebra I :=
  (⨅ t : Carrier (Algebra I), ⨅ s : Carrier (Algebra I), imp (binaryB 6 t s ∈ᴴ F) ((t ∈ᴴ T) ⊓ (s ∈ᴴ T))) ⊓
  ((⨅ p : Carrier (Algebra I), ⨅ q : Carrier (Algebra I), imp (binaryB 7 p q ∈ᴴ F) ((p ∈ᴴ F) ⊓ (q ∈ᴴ F))) ⊓
  (⨅ p : Carrier (Algebra I), imp (allCode p ∈ᴴ F) (p ∈ᴴ F)))

noncomputable def equalClause (D E t s N g : Carrier (Algebra I)) : Algebra I :=
  ⨆ x : Carrier (Algebra I), (x ∈ᴴ D) ⊓ (value E t N g x ⊓ value E s N g x)

noncomputable def formulaClauses (D E F S N g : Carrier (Algebra I)) : Algebra I :=
  imp (botCode ∈ᴴ F) (holdsValue S N botCode g)ᶜ ⊓
  ((⨅ t : Carrier (Algebra I), ⨅ s : Carrier (Algebra I), imp (binaryB 6 t s ∈ᴴ F)
    (_root_.biimp (holdsValue S N (binaryB 6 t s) g) (equalClause D E t s N g))) ⊓
  ((⨅ p : Carrier (Algebra I), ⨅ q : Carrier (Algebra I), imp (binaryB 7 p q ∈ᴴ F)
    (_root_.biimp (holdsValue S N (binaryB 7 p q) g)
      (imp (holdsValue S N p g) (holdsValue S N q g)))) ⊓
  (⨅ p : Carrier (Algebra I), imp (allCode p ∈ᴴ F) (_root_.biimp (holdsValue S N (allCode p) g)
    (⨅ x : Carrier (Algebra I), imp (x ∈ᴴ D) (⨆ m : Carrier (Algebra I), ⨆ w : Carrier (Algebra I),
      successorValue N m ⊓ (appendValue N g x w ⊓ holdsValue S m p w)))))))

noncomputable def formulaRecursion (D z₀ z₁ plus times T F E S : Carrier (Algebra I)) : Algebra I :=
  termRecursion D z₀ z₁ plus times T E ⊓ (formulaClosed T F ⊓
    ⨅ N : Carrier (Algebra I), imp (N ∈ᴴ omega) (⨅ g : Carrier (Algebra I),
      imp (assignmentValue N D g) (formulaClauses D E F S N g)))

noncomputable def satisfaction (D z₀ z₁ plus times p N g : Carrier (Algebra I)) : Algebra I :=
  ⨆ T : Carrier (Algebra I), ⨆ F : Carrier (Algebra I), ⨆ E : Carrier (Algebra I), ⨆ S : Carrier (Algebra I),
    formulaRecursion D z₀ z₁ plus times T F E S ⊓ ((p ∈ᴴ F) ⊓ holdsValue S N p g)

section Formula

open Fol Erdos501.FOL Scotts.Arithmetic.Satisfaction

set_option backward.isDefEq.respectTransparency false

private theorem context_surjective {α : Type*} {n : ℕ} (v : DVec α n) :
    ∃ xs : Fin n → α, dvecOfCtx xs = v := by
  induction v with
  | nil => exact ⟨Fin.elim0, rfl⟩
  | @cons n x v ih => obtain ⟨xs, rfl⟩ := ih; exact ⟨Fin.snoc xs x, dvecOfCtx_snoc xs x⟩

private theorem termPredicate_realize {n : ℕ} (ts : Fin 7 → Tm) (v : DVec (Carrier (Algebra I)) n) :
    boolean_realize_bounded_formula (S := HereditaryNativeModel.model I) v
      (tr (Scotts.FOL.Composition.predicateF Scotts.Arithmetic.TermEvaluation.recursionFormula ts n)) .nil =
    termRecursion (boolean_realize_bounded_term (S := HereditaryNativeModel.model I) v (trT (ts 0 n)) .nil)
      (boolean_realize_bounded_term (S := HereditaryNativeModel.model I) v (trT (ts 1 n)) .nil)
      (boolean_realize_bounded_term (S := HereditaryNativeModel.model I) v (trT (ts 2 n)) .nil)
      (boolean_realize_bounded_term (S := HereditaryNativeModel.model I) v (trT (ts 3 n)) .nil)
      (boolean_realize_bounded_term (S := HereditaryNativeModel.model I) v (trT (ts 4 n)) .nil)
      (boolean_realize_bounded_term (S := HereditaryNativeModel.model I) v (trT (ts 5 n)) .nil)
      (boolean_realize_bounded_term (S := HereditaryNativeModel.model I) v (trT (ts 6 n)) .nil) := by
  obtain ⟨xs, rfl⟩ := context_surjective v
  rw [HereditaryComposition.predicateF_realize]
  exact termRecursionFormula_realize _ _ _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem formulaRecursionFormula_realize (D z₀ z₁ plus times T F E S : Carrier (Algebra I)) :
    boolean_realize_bounded_formula (S := HereditaryNativeModel.model I)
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
    boolean_realize_bounded_formula_biimp, native_mem,
    native_falsum, native_equal, native_imp, native_all, native_pair,
    native_P, native_omega,
    native_empty, native_var, DVec.nth,
    imp_bot, compl_iInf, compl_compl]
  simp only [← material_biimp]
  rfl

private theorem recursionPredicate_realize {n : ℕ} (ts : Fin 9 → Tm) (v : DVec (Carrier (Algebra I)) n) :
    boolean_realize_bounded_formula (S := HereditaryNativeModel.model I) v
      (tr (Scotts.FOL.Composition.predicateF recursionFormula ts n)) .nil =
    formulaRecursion (boolean_realize_bounded_term (S := HereditaryNativeModel.model I) v (trT (ts 0 n)) .nil)
      (boolean_realize_bounded_term (S := HereditaryNativeModel.model I) v (trT (ts 1 n)) .nil)
      (boolean_realize_bounded_term (S := HereditaryNativeModel.model I) v (trT (ts 2 n)) .nil)
      (boolean_realize_bounded_term (S := HereditaryNativeModel.model I) v (trT (ts 3 n)) .nil)
      (boolean_realize_bounded_term (S := HereditaryNativeModel.model I) v (trT (ts 4 n)) .nil)
      (boolean_realize_bounded_term (S := HereditaryNativeModel.model I) v (trT (ts 5 n)) .nil)
      (boolean_realize_bounded_term (S := HereditaryNativeModel.model I) v (trT (ts 6 n)) .nil)
      (boolean_realize_bounded_term (S := HereditaryNativeModel.model I) v (trT (ts 7 n)) .nil)
      (boolean_realize_bounded_term (S := HereditaryNativeModel.model I) v (trT (ts 8 n)) .nil) := by
  obtain ⟨xs, rfl⟩ := context_surjective v
  rw [HereditaryComposition.predicateF_realize]
  exact formulaRecursionFormula_realize _ _ _ _ _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem satisfactionFormula_realize (D z₀ z₁ plus times p N g : Carrier (Algebra I)) :
    boolean_realize_bounded_formula (S := HereditaryNativeModel.model I)
      (.cons g (.cons N (.cons p (.cons times (.cons plus (.cons z₁ (.cons z₀ (.cons D .nil))))))))
      (tr satisfactionFormula) .nil = satisfaction D z₀ z₁ plus times p N g := by
  simp only [satisfactionFormula, satisfactionF, exF, andsF, andF, tr_inf, tr_ex,
    boolean_realize_bounded_formula_ex, native_exists, boolean_realize_bounded_formula_and,
    recursionPredicate_realize]
  simp only [holdsF, Scotts.FOL.Satisfaction.holdsF, memF, varT, pairT,
    tr, trT, FirstOrder.Language.Relations.boundedFormula₂, FirstOrder.Language.Relations.boundedFormula,
    Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, dif_pos,
    Matrix.cons_val_zero, Matrix.cons_val_one,
    native_mem,
    native_pair, native_var, DVec.nth]
  rfl

end Formula


end Scotts.Cohen.HereditaryCertificateValues
end Mod_Scotts_Cohen_HereditaryCertificateValues

section Mod_Scotts_Cohen_BooleanFlipCovariance
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! The actual input flips commute with every full Boolean automorphism.
The masks are ground data; no coordinate-permutation restriction is used. -/

namespace Scotts.Cohen

open bSet Scotts.Forcing
open scoped Flypitch Classical

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

theorem toggleReal_covariance (A : Set ℕ) (σ : β ≃o β) (r : bSet β) :
    toggleReal A (mapName σ r) = mapName σ (toggleReal A r) := by
  simp only [toggleReal, nameBits_mapName, mapName_realName]
  congr 1
  funext n
  by_cases hn : n ∈ A <;> simp only [hn, ite_true, ite_false, map_compl']

theorem finiteFlipName_covariance (n : ℕ) (σ : β ≃o β) (r : bSet β) :
    finiteFlipName n (mapName σ r) = mapName σ (finiteFlipName n r) :=
  toggleReal_covariance _ σ r

theorem infiniteFlipName_covariance (σ : β ≃o β) (r : bSet β) :
    infiniteFlipName (mapName σ r) = mapName σ (infiniteFlipName r) :=
  toggleReal_covariance _ σ r

theorem tailFlipName_covariance (n : ℕ) (σ : β ≃o β) (r : bSet β) :
    tailFlipName n (mapName σ r) = mapName σ (tailFlipName n r) :=
  toggleReal_covariance _ σ r

theorem finiteFlipName_congr (n : ℕ) {r t : bSet β} {Γ : β}
    (h : Γ ≤ r =ᴮ t) : Γ ≤ finiteFlipName n r =ᴮ finiteFlipName n t :=
  toggleReal_congr _ h

theorem infiniteFlipName_congr {r t : bSet β} {Γ : β}
    (h : Γ ≤ r =ᴮ t) : Γ ≤ infiniteFlipName r =ᴮ infiniteFlipName t :=
  toggleReal_congr _ h

theorem tailFlipName_congr (n : ℕ) {r t : bSet β} {Γ : β}
    (h : Γ ≤ r =ᴮ t) : Γ ≤ tailFlipName n r =ᴮ tailFlipName n t :=
  toggleReal_congr _ h

end Scotts.Cohen
end Mod_Scotts_Cohen_BooleanFlipCovariance

section Mod_Scotts_Cohen_BooleanPairPositivity
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! Every nonempty finite rectangle is positive for the actual Boolean pair
category ideal. The witnesses are two coordinate generics, both chosen fresh
from the proposed nullity base and the support of its positive condition. -/

namespace Scotts.Cohen

open Set bSet Lattice Scotts.Forcing OpenReading
open scoped Flypitch

variable {I : Type} [Uncountable I]

theorem categoryNullValue_pair_rectangle_eq_bot (p q : Condition ℕ) :
    categoryNullValue (I := I) (pairPredicate (fun x y =>
      bitPattern (nameBits x) p ⊓ bitPattern (nameBits y) q)) = ⊥ := by
  classical
  apply le_antisymm _ bot_le
  apply iSup_le
  intro t
  let R := fun x y : bSet (Algebra I) => bitPattern (nameBits x) p ⊓ bitPattern (nameBits y) q
  let Γ := nullOverValue (coordinateHom t.val) (pairPredicate R)
  by_contra hzero
  have hΓ : ⊥ < Γ := bot_lt_iff_ne_bot.mpr (fun hz => hzero hz.le)
  obtain ⟨u, hu, hsΓ⟩ := exists_countable_support Γ
  obtain ⟨e, he, hxr, _⟩ := exists_fresh_coordinateReal (t.val ∪ u) (t.property.union hu)
  let x := coordinateReal e
  let px := bitPattern (nameBits x) p
  have hue : Disjoint u (Set.range e) := by
    apply Set.disjoint_left.mpr
    rintro i hi ⟨n, rfl⟩
    exact he n (Or.inr hi)
  have hxpos : ⊥ < Γ ⊓ px := supported_inf_pos hue hsΓ
    (coordinateReal_pattern_support e p) hΓ (coordinateReal_pattern_pos e p)
  obtain ⟨f, hf, hyr, _⟩ := exists_fresh_coordinateReal ((t.val ∪ u) ∪ Set.range e)
    ((t.property.union hu).union (Set.countable_range e))
  let y := coordinateReal f
  let py := bitPattern (nameBits y) q
  have huf : Disjoint (u ∪ Set.range e) (Set.range f) := by
    apply Set.disjoint_left.mpr
    rintro i hi ⟨n, rfl⟩
    rcases hi with hi | hi
    · exact hf n (Or.inl (Or.inr hi))
    · exact hf n (Or.inr hi)
  have hpositive : ⊥ < (Γ ⊓ px) ⊓ py := supported_inf_pos huf
    ((hsΓ.mono Set.subset_union_left).inter
      ((coordinateReal_pattern_support e p).mono Set.subset_union_right))
    (coordinateReal_pattern_support f q) hxpos (coordinateReal_pattern_pos f q)
  have hef : Disjoint (Set.range e) (Set.range f) := huf.mono_left Set.subset_union_right
  let rs : Bool → bSet (Algebra I) := fun b => if b then y else x
  let z := realPairCode rs
  have hzg : (⊤ : Algebra I) ≤ baseGenericValue (coordinateHom t.val) z :=
    (baseGenericValue_top_iff _ _).mpr (realPairCode_coordinate_generic t.val e f hef
      (fun n hn => he n (Or.inl hn)) (fun n hn => hf n (Or.inl (Or.inl hn))))
  have havoid : Γ ≤ (pairPredicate R z)ᶜ :=
    (le_inf le_rfl (le_top.trans (le_inf (realPairCode_real rs) hzg))).trans
      ((le_nullOverValue_iff (coordinateHom t.val) (pairPredicate R) Γ).mp le_rfl z)
  have hread : pairPredicate R z = px ⊓ py := pairPredicate_code R
    (fun _ => B_ext_inf (bitPattern_ext_real p) B_ext_const)
    (fun _ => B_ext_inf B_ext_const (bitPattern_ext_real q)) rs
    (fun b => by cases b <;> first | exact hxr | exact hyr)
  rw [hread] at havoid
  have hbad : (Γ ⊓ px) ⊓ py ≤ ⊥ := by
    rw [inf_assoc]
    exact (inf_le_inf_right _ havoid).trans_eq compl_inf_eq_bot
  exact not_le_of_gt hpositive hbad

end Scotts.Cohen
end Mod_Scotts_Cohen_BooleanPairPositivity


