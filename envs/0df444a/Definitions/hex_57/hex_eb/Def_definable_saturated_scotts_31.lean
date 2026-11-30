-- Prove2me | Definitions.hex_57.hex_eb.Def_definable_saturated_scotts_31
-- name    : definable_saturated_scotts_31
-- status  : Definition
-- author  : @kmehltretter82
-- created : 2026-11-30T04:09:55.738032+00:00
-- url     : https://prove2.me/theorems/57eb9d7e-92fb-576f-86c8-558f9f9902fb
-- title:
--   Definable saturated arithmetic: forcing and category library (part 31)
-- statement:
--   Part 31 of the Collapse-Cohen forcing, internal saturated ultrapower, and hereditary category-obstruction development proving the relative consistency of CH with a definable saturated arithmetic isomorphism type having no ordinal-definable copy.
--
--   Includes topologically ordered modules: Scotts.Cohen.HereditaryDefinitionCodes, Scotts.Cohen.CollapsedStateCoherence, Scotts.Cohen.RelativeResolvingKernels, Scotts.Cohen.CollapsedGenericConstruction, Scotts.Forcing.CollapseKernelInvariants, Scotts.Forcing.CollapseKernelLocalInvariants, Scotts.Forcing.NaturalArithmeticSatisfaction, Scotts.Forcing.BooleanArithmeticRenaming, ... (14 modules).
--
--   **Formalization Note.** Ported under Apache-2.0 from Elliot Glazer's `definable-saturated` (commit `e683bba9e758323b43dd1d6206ed2f6fc9510f06`), reusing `Def_definable_saturated_arithmetic` and `Def_CH_Cohen_Library10`.
-- source:
--   https://github.com/elliotglazer/definable-saturated/tree/e683bba9e758323b43dd1d6206ed2f6fc9510f06/Scotts

import Definitions.hex_5a.hex_8d.Def_definable_saturated_arithmetic
import Definitions.hex_da.hex_77.Def_definable_saturated_erdos501
import Definitions.hex_16.hex_0e.Def_definable_saturated_scotts_30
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

section Mod_Scotts_Cohen_HereditaryDefinitionCodes
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Actual hereditary finite codes for relative definitions. These are the
starting objects for an all-codes presentation of an arbitrary-rank family. -/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Cohen.HereditaryDefinitionCodes

open Scotts.Forcing GroundRealHereditary AssignmentLocalization TupleAssignments
open GroundRelativeFormula RelativeDefinitionEquivalence RelativeDefinitionUniform

variable {I : Type}

theorem tuple_hereditary {n : ℕ} (v : Fin n → bSet (Algebra I)) {Γ : Algebra I}
    (hv : ∀ i, Γ ≤ hereditary (v i)) : Γ ≤ hereditary (tupleGraph v) := by
  change Γ ≤ hereditary (familyName (fun i : Fin n => pair (check (PSet.ofNat i.val)) (v i)))
  apply hereditary_family
  intro i
  have hi : Γ ≤ hereditary (check (PSet.ofNat i.val) : bSet (Algebra I)) :=
    le_top.trans (check_hereditary (β := Algebra I) (PSet.ofNat i.val)).ge
  exact hereditary_pair (I := I) (Γ := Γ) (check (PSet.ofNat i.val)) (v i) hi (hv i)

noncomputable def code (θ c N g r : bSet (Algebra I)) : bSet (Algebra I) :=
  pair θ (pair c (pair N (pair g r)))

noncomputable def witness (θ c N g r x : bSet (Algebra I)) : Algebra I :=
  (r ⊆ᴮ omega) ⊓ (Ord θ ⊓ (SyntaxGrounding.treeValue c ⊓ ((N ∈ᴮ omega) ⊓
    (GroundPredicate.value g ⊓ rankClauseValue θ c N g r x))))

theorem ordinal_ground (θ : bSet (Algebra I)) : Ord θ ≤ GroundPredicate.value θ := by
  rw [OrdinalLocalization.ordinal_value]
  exact iSup_le fun α => GroundPredicate.equality_le_value θ α.toPSet

theorem tree_ground (c : bSet (Algebra I)) :
    SyntaxGrounding.treeValue c ≤ GroundPredicate.value c := by
  rw [SyntaxGrounding.treeValue_eq_mem_catalogue]
  exact GroundPredicate.mem_check_le_value _ c

theorem witness_code_hereditary (θ c N g r x : bSet (Algebra I)) :
    witness θ c N g r x ≤ hereditary (code θ c N g r) := by
  let Γ := witness θ c N g r x
  have hθ : Γ ≤ hereditary θ := (inf_le_right.trans inf_le_left).trans
      ((ordinal_ground θ).trans (ground_le_hereditary θ))
  have hc : Γ ≤ hereditary c := (inf_le_right.trans (inf_le_right.trans inf_le_left)).trans
      ((tree_ground c).trans (ground_le_hereditary c))
  have hN : Γ ≤ hereditary N := (inf_le_right.trans (inf_le_right.trans (inf_le_right.trans inf_le_left))).trans
      ((GroundPredicate.mem_check_le_value PSet.omega N).trans (ground_le_hereditary N))
  have hg : Γ ≤ hereditary g := (inf_le_right.trans (inf_le_right.trans (inf_le_right.trans
      (inf_le_right.trans inf_le_left)))).trans (ground_le_hereditary g)
  have hr : Γ ≤ hereditary r := inf_le_left.trans (real_le_hereditary r)
  exact hereditary_pair (I := I) θ (pair c (pair N (pair g r))) hθ
    (hereditary_pair (I := I) c (pair N (pair g r)) hc
      (hereditary_pair (I := I) N (pair g r) hN (hereditary_pair (I := I) g r hg hr)))

theorem definable_eq_witnesses (x : bSet (Algebra I)) :
    definable x = ⨆ r : bSet (Algebra I), ⨆ θ : bSet (Algebra I),
      ⨆ c : bSet (Algebra I), ⨆ N : bSet (Algebra I), ⨆ g : bSet (Algebra I),
        witness θ c N g r x := by
  unfold definable
  simp only [← GroundRelativeFormula.ordinal_bodyValue_eq_pure,
    GroundRelativeFormula.bodyValue, inf_iSup_eq, witness]

noncomputable def decodes (q x : bSet (Algebra I)) : Algebra I :=
  ⨆ r : bSet (Algebra I), ⨆ θ : bSet (Algebra I), ⨆ c : bSet (Algebra I),
    ⨆ N : bSet (Algebra I), ⨆ g : bSet (Algebra I),
      (q =ᴮ code θ c N g r) ⊓ witness θ c N g r x

theorem decodes_hereditary (q x : bSet (Algebra I)) : decodes q x ≤ hereditary q := by
  unfold decodes
  apply iSup_le; intro r
  apply iSup_le; intro θ
  apply iSup_le; intro c
  apply iSup_le; intro N
  apply iSup_le; intro g
  exact (le_inf (inf_le_left.trans_eq bv_eq_symm)
    (inf_le_right.trans (witness_code_hereditary θ c N g r x))).trans
      (hereditary_ext (code θ c N g r) q)

theorem exists_hereditary_code (x : bSet (Algebra I)) :
    definable x ≤ ⨆ q : bSet (Algebra I), hereditary q ⊓ decodes q x := by
  rw [definable_eq_witnesses]
  apply iSup_le; intro r
  apply iSup_le; intro θ
  apply iSup_le; intro c
  apply iSup_le; intro N
  apply iSup_le; intro g
  apply le_iSup_of_le (code θ c N g r)
  refine le_inf (witness_code_hereditary θ c N g r x) ?_
  exact le_iSup_of_le r (le_iSup_of_le θ (le_iSup_of_le c (le_iSup_of_le N
    (le_iSup_of_le g (le_inf bv_refl le_rfl)))))

theorem witness_clause (θ c N g r x : bSet (Algebra I)) :
    witness θ c N g r x ≤ rankClauseValue θ c N g r x :=
  inf_le_right.trans (inf_le_right.trans (inf_le_right.trans (inf_le_right.trans inf_le_right)))

theorem code_unique (v w : Fin 5 → bSet (Algebra I)) (x y : bSet (Algebra I)) {Γ : Algebra I}
    (he : Γ ≤ code (v 0) (v 1) (v 2) (v 3) (v 4) =ᴮ code (w 0) (w 1) (w 2) (w 3) (w 4))
    (hx : Γ ≤ witness (v 0) (v 1) (v 2) (v 3) (v 4) x)
    (hy : Γ ≤ witness (w 0) (w 1) (w 2) (w 3) (w 4) y) : Γ ≤ x =ᴮ y := by
  have h₁ := he.trans eq_of_eq_pair_right
  have h₂ := h₁.trans eq_of_eq_pair_right
  have h₃ := h₂.trans eq_of_eq_pair_right
  have hc : ∀ i, Γ ≤ v i =ᴮ w i := by
    intro i
    fin_cases i
    · exact he.trans eq_of_eq_pair_left
    · exact h₁.trans eq_of_eq_pair_left
    · exact h₂.trans eq_of_eq_pair_left
    · exact h₃.trans eq_of_eq_pair_left
    · exact h₃.trans eq_of_eq_pair_right
  have hx' : Γ ≤ rankClauseValue (w 0) (w 1) (w 2) (w 3) (w 4) x :=
    (le_inf le_rfl (hx.trans (witness_clause _ _ _ _ _ _))).trans
      (RelativeCodeUniqueness.rankClause_congr v w x hc)
  exact RelativeCodeUniqueness.rankClause_unique _ _ _ _ _ x y
    (hy.trans (inf_le_right.trans inf_le_left)) hx' (hy.trans (witness_clause _ _ _ _ _ _))

/-- A code has at most one decoded object, even when all its entries and both
candidate objects are mixed names. -/
theorem decodes_unique (q x y : bSet (Algebra I)) :
    decodes q x ⊓ decodes q y ≤ x =ᴮ y := by
  unfold decodes
  simp only [iSup_inf_eq, inf_iSup_eq]
  apply iSup_le; intro r
  apply iSup_le; intro θ
  apply iSup_le; intro c
  apply iSup_le; intro N
  apply iSup_le; intro g
  apply iSup_le; intro r'
  apply iSup_le; intro θ'
  apply iSup_le; intro c'
  apply iSup_le; intro N'
  apply iSup_le; intro g'
  exact code_unique ![θ', c', N', g', r'] ![θ, c, N, g, r] x y
    (bv_trans (bv_symm (inf_le_left.trans inf_le_left)) (inf_le_right.trans inf_le_left))
    (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right)

end Scotts.Cohen.HereditaryDefinitionCodes
end Mod_Scotts_Cohen_HereditaryDefinitionCodes

section Mod_Scotts_Cohen_CollapsedStateCoherence
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Local agreement from Boolean-valued state coherence

Once an earlier state is read, the top-valued coherence join covers the same
condition by readings of later states extending it. Distributivity then gives
agreement of the two actual relative actions without choosing a later reading.
The same earlier factor is preserved by both inverse actions. These statements
also apply to arbitrary-rank names over that factor.
-/

open bSet Lattice collapse_algebra
open scoped Flypitch

namespace Scotts.Cohen

namespace CoordinatePartialAuto

/-- Inverses of compatible completions agree on the earlier invariant factor. -/
theorem complete_symm_extends {I : Type*} (p q : CoordinatePartialAuto I)
    (hpq : q.Extends p) (b : coordinateFactor p.coordinates) :
    q.complete.symm b.val = p.complete.symm b.val := by
  rw [complete_symm_apply p b]
  apply q.complete.injective
  rw [OrderIso.apply_symm_apply]
  have h := complete_extends p q hpq (p.iso.symm b)
  rw [complete_apply, OrderIso.apply_symm_apply] at h
  exact h.symm

end CoordinatePartialAuto

namespace CollapsedStateCoherence

open Scotts.Forcing CollapsedRequirementSchedule CollapsedPartialAutoActions
open CountableRowStates

variable {I R : Type} [Uncountable I]

omit [Uncountable I] in
/-- Cut equality can be checked on any Boolean cover of the base condition. -/
theorem cut_eq_of_cover {K : Type} (a : 𝔹_collapse.{0}) (w : K → 𝔹_collapse.{0})
    (hcover : a ≤ ⨆ k, w k) (b c : CollapseCohen.Algebra I)
    (h : ∀ k, CollapseCohen.collapseEmbedding I (a ⊓ w k) ⊓ b =
      CollapseCohen.collapseEmbedding I (a ⊓ w k) ⊓ c) :
    CollapseCohen.collapseEmbedding I a ⊓ b =
      CollapseCohen.collapseEmbedding I a ⊓ c := by
  have hdecomp : CollapseCohen.collapseEmbedding I a =
      ⨆ k, CollapseCohen.collapseEmbedding I (a ⊓ w k) := by
    rw [← map_iSup, ← inf_iSup_eq, inf_eq_left.mpr hcover]
  rw [hdecomp, iSup_inf_eq, iSup_inf_eq]
  exact iSup_congr h

omit [Uncountable I] in
/-- Inverting a relative action preserves the same base cut. -/
theorem inverse_cut (σ : RelativeGroup I) (a : 𝔹_collapse.{0})
    (b c : CollapseCohen.Algebra I)
    (h : CollapseCohen.collapseEmbedding I a ⊓ σ.val b =
      CollapseCohen.collapseEmbedding I a ⊓ c) :
    CollapseCohen.collapseEmbedding I a ⊓ σ.val.symm c =
      CollapseCohen.collapseEmbedding I a ⊓ b := by
  have hfixed : σ.val.symm (CollapseCohen.collapseEmbedding I a) =
      CollapseCohen.collapseEmbedding I a := by
    apply σ.val.injective
    rw [OrderIso.apply_symm_apply, σ.property a]
  have hi := congrArg σ.val.symm h
  rw [OrderIso.map_inf, OrderIso.map_inf, hfixed, OrderIso.symm_apply_apply] at hi
  exact hi.symm

section States

variable (hI : Cardinal.mk I ≤ Cardinal.continuum)
  (hR : Cardinal.mk R ≤ Cardinal.continuum) (p₀ : R → CoordinatePartialAuto I)
  (x y : bSet 𝔹_collapse.{0})
  (hx : (⊤ : 𝔹_collapse.{0}) ≤ x ∈ᴮ check (catalogue (stateBound hI hR p₀)))
  (hy : (⊤ : 𝔹_collapse.{0}) ≤ y ∈ᴮ check (catalogue (stateBound hI hR p₀)))
  (hcoh : (⊤ : 𝔹_collapse.{0}) ≤
    ⨆ p : State p₀, ⨆ s : {s : State p₀ // Extends s p},
      (x =ᴮ check (code (stateBound hI hR p₀) p)) ⊓
      (y =ᴮ check (code (stateBound hI hR p₀) s.val)))

/-- A ground state reading computes its row action on every ground Cohen
Boolean value, including values outside the partial domain. -/
theorem rowAction_cohen_cut (p : State p₀) {a : 𝔹_collapse.{0}}
    (hp : a ≤ x =ᴮ check (code (stateBound hI hR p₀) p)) (r : R)
    (b : Algebra I) :
    CollapseCohen.collapseEmbedding I a ⊓
        (rowAction hI hR p₀ x hx r).val (CollapseCohen.cohenEmbedding I b) =
      CollapseCohen.collapseEmbedding I a ⊓
        CollapseCohen.cohenEmbedding I ((p.val r).complete b) :=
  action_cohen_cut hI _ _ (p.val r) (rowName_computes hI hR p₀ x hx p hp r) b

theorem rowAction_symm_cohen_cut (p : State p₀) {a : 𝔹_collapse.{0}}
    (hp : a ≤ x =ᴮ check (code (stateBound hI hR p₀) p)) (r : R)
    (b : Algebra I) :
    CollapseCohen.collapseEmbedding I a ⊓
        (rowAction hI hR p₀ x hx r).val.symm (CollapseCohen.cohenEmbedding I b) =
      CollapseCohen.collapseEmbedding I a ⊓
        CollapseCohen.cohenEmbedding I ((p.val r).complete.symm b) := by
  have hc : CollapseCohen.collapseEmbedding I a ⊓
        (rowAction hI hR p₀ x hx r).val
          (CollapseCohen.cohenEmbedding I ((p.val r).complete.symm b)) =
      CollapseCohen.collapseEmbedding I a ⊓ CollapseCohen.cohenEmbedding I b := by
    simpa only [OrderIso.apply_symm_apply] using
      rowAction_cohen_cut hI hR p₀ x hx p hp r ((p.val r).complete.symm b)
  exact inverse_cut _ a _ _ hc

include hcoh

/-- Grounding only the earlier state leaves a cover by all compatible later
readings, not a selected later reading. -/
theorem extension_cover (p : State p₀) {a : 𝔹_collapse.{0}}
    (hp : a ≤ x =ᴮ check (code (stateBound hI hR p₀) p)) :
    a ≤ ⨆ s : {s : State p₀ // Extends s p},
      y =ᴮ check (code (stateBound hI hR p₀) s.val) := by
  classical
  apply (le_inf le_rfl (le_top.trans hcoh)).trans
  rw [inf_iSup_eq]
  apply iSup_le
  intro t
  rw [inf_iSup_eq]
  apply iSup_le
  intro s
  by_cases htp : t = p
  · subst t
    exact le_iSup_of_le s (inf_le_right.trans inf_le_right)
  · have he : a ⊓ ((x =ᴮ check (code (stateBound hI hR p₀) t)) ⊓
        (y =ᴮ check (code (stateBound hI hR p₀) s.val))) ≤
        check (code (stateBound hI hR p₀) p) =ᴮ
          check (code (stateBound hI hR p₀) t) :=
      bv_trans (bv_symm (inf_le_left.trans hp)) (inf_le_right.trans inf_le_left)
    exact (he.trans_eq (check_code_distinct _ (Ne.symm htp))).trans bot_le

/-- Actual row actions agree on an earlier factor from the coherence join
alone; the later state need not be grounded on the whole condition. -/
theorem rowActions_agree (p : State p₀) {a : 𝔹_collapse.{0}}
    (hp : a ≤ x =ᴮ check (code (stateBound hI hR p₀) p)) (r : R)
    (b : coordinateFactor (p.val r).coordinates) :
    CollapseCohen.collapseEmbedding I a ⊓
        (rowAction hI hR p₀ x hx r).val (CollapseCohen.cohenEmbedding I b.val) =
      CollapseCohen.collapseEmbedding I a ⊓
        (rowAction hI hR p₀ y hy r).val (CollapseCohen.cohenEmbedding I b.val) := by
  apply cut_eq_of_cover a
    (fun s : {s : State p₀ // Extends s p} =>
      y =ᴮ check (code (stateBound hI hR p₀) s.val))
    (extension_cover hI hR p₀ x y hcoh p hp)
  intro s
  exact rowActions_coherent_below hI hR p₀ x y hx hy p s.val
    (inf_le_left.trans hp) inf_le_right s.property r b

/-- The inverse actions agree on the same earlier factor, since the earlier
partial map is an automorphism of that factor. -/
theorem rowActions_symm_agree (p : State p₀) {a : 𝔹_collapse.{0}}
    (hp : a ≤ x =ᴮ check (code (stateBound hI hR p₀) p)) (r : R)
    (b : coordinateFactor (p.val r).coordinates) :
    CollapseCohen.collapseEmbedding I a ⊓
        (rowAction hI hR p₀ x hx r).val.symm (CollapseCohen.cohenEmbedding I b.val) =
      CollapseCohen.collapseEmbedding I a ⊓
        (rowAction hI hR p₀ y hy r).val.symm (CollapseCohen.cohenEmbedding I b.val) := by
  let c := (p.val r).iso.symm b
  have hc : CollapseCohen.collapseEmbedding I a ⊓
        (rowAction hI hR p₀ x hx r).val (CollapseCohen.cohenEmbedding I c.val) =
      CollapseCohen.collapseEmbedding I a ⊓ CollapseCohen.cohenEmbedding I b.val := by
    simpa only [c, OrderIso.apply_symm_apply] using
      rowAction_factor_cut hI hR p₀ x hx p hp r c
  have he := rowActions_agree hI hR p₀ x y hx hy hcoh p hp r c
  exact (inverse_cut _ a _ _ hc).trans (inverse_cut _ a _ _ (he.symm.trans hc)).symm

/-- Coherence is retained by recursive name action at arbitrary ranks over
the earlier coordinate factor. -/
theorem rowActions_agree_factor_names (p : State p₀) {a : 𝔹_collapse.{0}}
    (hp : a ≤ x =ᴮ check (code (stateBound hI hR p₀) p)) (r : R)
    (z : bSet (Algebra (p.val r).coordinates)) :
    CollapseCohen.collapseEmbedding I a ≤
      mapName (rowAction hI hR p₀ x hx r).val
        (homName ((CollapseCohen.cohenEmbedding I).comp (coordinateHom (p.val r).coordinates)) z) =ᴮ
      mapName (rowAction hI hR p₀ y hy r).val
        (homName ((CollapseCohen.cohenEmbedding I).comp (coordinateHom (p.val r).coordinates)) z) := by
  rw [mapName_homName, mapName_homName]
  apply homName_eq_of_local_agreement
  intro b
  exact rowActions_agree hI hR p₀ x y hx hy hcoh p hp r
    ⟨coordinateHom (p.val r).coordinates b,
      coordinateProjection_preimage_supported (p.val r).coordinates b.val⟩

theorem rowActions_symm_agree_factor_names (p : State p₀) {a : 𝔹_collapse.{0}}
    (hp : a ≤ x =ᴮ check (code (stateBound hI hR p₀) p)) (r : R)
    (z : bSet (Algebra (p.val r).coordinates)) :
    CollapseCohen.collapseEmbedding I a ≤
      mapName (rowAction hI hR p₀ x hx r).val.symm
        (homName ((CollapseCohen.cohenEmbedding I).comp (coordinateHom (p.val r).coordinates)) z) =ᴮ
      mapName (rowAction hI hR p₀ y hy r).val.symm
        (homName ((CollapseCohen.cohenEmbedding I).comp (coordinateHom (p.val r).coordinates)) z) := by
  rw [mapName_homName, mapName_homName]
  apply homName_eq_of_local_agreement
  intro b
  exact rowActions_symm_agree hI hR p₀ x y hx hy hcoh p hp r
    ⟨coordinateHom (p.val r).coordinates b,
      coordinateProjection_preimage_supported (p.val r).coordinates b.val⟩

end States

end CollapsedStateCoherence
end Scotts.Cohen
end Mod_Scotts_Cohen_CollapsedStateCoherence

section Mod_Scotts_Cohen_RelativeResolvingKernels
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Actual collapse-valued resolving operations for a relative matrix

The local resolving extension keeps countable row support. Dense local
certificates then give a total state-catalogue name. Any positive grounding
of that output refines to a certificate for the same selected ground state;
its extension and unchanged-row properties already hold at top.
-/

open bSet collapse_algebra
open scoped Flypitch

namespace Scotts.Cohen.RelativeResolvingKernels

open CountableRowStates CollapsedPartialAutoActions CollapsedRequirementSchedule
open Scotts.Forcing

variable {I R L : Type} [Uncountable I]

local instance : TopologicalSpace (CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals) :=
  Flypitch.collapseSpace CollapseCohen.GroundOmegaOne CollapseCohen.GroundReals

variable {p₀ : R → CoordinatePartialAuto I}

def Resolution (d : GenericRequirement I R L) (Q : R → L → RelativeGroup I)
    (p : State p₀) (a : 𝔹_collapse.{0}) (s : State p₀) : Prop :=
  Extends s p ∧ d.RelativeResolved Q a s.val ∧ ∀ r, r ∉ d.rows → s.val r = p.val r

omit [Uncountable I] in
theorem Resolution.restrict (d : GenericRequirement I R L) (Q : R → L → RelativeGroup I)
    (p s : State p₀) {a b : 𝔹_collapse.{0}} (h : Resolution d Q p a s) (hba : b ≤ a) :
    Resolution d Q p b s :=
  ⟨h.1, h.2.1.restrict d Q a hba, h.2.2⟩

/-- The general local resolver changes only countably many participating
rows, hence stays inside the same small ground state catalogue. -/
theorem exists_local_extension (d : GenericRequirement I R L) (Q : R → L → RelativeGroup I)
    (p : State p₀) (a : 𝔹_collapse.{0}) (ha : ⊥ < a) :
    ∃ (s : State p₀) (δ : 𝔹_collapse.{0}), ⊥ < δ ∧ δ ≤ a ∧ Resolution d Q p δ s := by
  obtain ⟨δ, _, hδ, hδa, f, hf, hresolved, hunchanged⟩ :=
    d.exists_relative_resolving_extension Flypitch.principalOpens_denseOmegaClosed Q p.val a ha
  have hsupport : {r | f r ≠ p₀ r} ⊆ changed p ∪ d.rows := by
    intro r hr
    by_cases hrd : r ∈ d.rows
    · exact Or.inr hrd
    · exact Or.inl (by
        change p.val r ≠ p₀ r
        rw [← hunchanged r hrd]
        exact hr)
  let s : State p₀ := ⟨f, (p.property.union d.countable_rows).mono hsupport⟩
  exact ⟨s, δ, hδ, hδa, hf, hresolved, hunchanged⟩

variable (hI : Cardinal.mk I ≤ Cardinal.continuum)
  (hR : Cardinal.mk R ≤ Cardinal.continuum)
variable (d : GenericRequirement I R L) (Q : R → L → RelativeGroup I) (p : State p₀)

noncomputable def kernel : bSet 𝔹_collapse.{0} :=
  CatalogueWitnessKernels.localWitnessName (stateBound hI hR p₀) (Resolution d Q p)
    (exists_local_extension d Q p)

theorem kernel_mem : (⊤ : 𝔹_collapse.{0}) ≤ kernel hI hR d Q p ∈ᴮ
    check (catalogue (stateBound hI hR p₀)) :=
  CatalogueWitnessKernels.localWitnessName_mem _ _ _

theorem kernel_label_le (s : State p₀) :
    (kernel hI hR d Q p =ᴮ check (code (stateBound hI hR p₀) s)) ≤
      CatalogueWitnessKernels.localValue (Resolution d Q p) s :=
  CatalogueWitnessKernels.localWitnessName_label_le _ _ _ s

theorem kernel_local_certificate (s : State p₀) {a : 𝔹_collapse.{0}} (ha : ⊥ < a)
    (hs : a ≤ kernel hI hR d Q p =ᴮ check (code (stateBound hI hR p₀) s)) :
    ∃ δ : 𝔹_collapse.{0}, ⊥ < δ ∧ δ ≤ a ∧ Resolution d Q p δ s :=
  CatalogueWitnessKernels.localWitnessName_refine _ _ _
    (fun s _a _b hba _ h => h.restrict d Q p s hba) s ha hs

theorem kernel_extends (s : State p₀) {a : 𝔹_collapse.{0}} (ha : ⊥ < a)
    (hs : a ≤ kernel hI hR d Q p =ᴮ check (code (stateBound hI hR p₀) s)) : Extends s p := by
  obtain ⟨_, _, _, h⟩ := kernel_local_certificate hI hR d Q p s ha hs
  exact h.1

/-- Both native invariants hold at top even though the resolving certificate
may still require a positive refinement of a particular output label. -/
theorem kernel_invariant_cover : (⊤ : 𝔹_collapse.{0}) ≤
    ⨆ s : {s : State p₀ // Extends s p ∧ ∀ r, r ∉ d.rows → s.val r = p.val r},
      kernel hI hR d Q p =ᴮ check (code (stateBound hI hR p₀) s.val) :=
  CatalogueWitnessKernels.localWitnessName_property _ _ _ _ (fun _ _ h => ⟨h.1, h.2.2⟩)

end Scotts.Cohen.RelativeResolvingKernels
end Mod_Scotts_Cohen_RelativeResolvingKernels

section Mod_Scotts_Cohen_CollapsedGenericConstruction
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Actual collapse-valued coherent partial states

For a fixed ground matrix, evaluate the supported native construction along an
actual collapse-valued requirement schedule. Each fixed prefix can be grounded
on a stronger positive condition, which proves Boolean coherence and resolution.
There is no grounding of the whole schedule and no ambient CH assumption.
-/

open bSet Lattice collapse_algebra
open scoped Flypitch

namespace Scotts.Cohen.CollapsedGenericConstruction

open CountableRowStates CollapsedRequirementSchedule SparseGenericConstruction
open Scotts.Forcing

variable {I R L ι : Type}

theorem stateBound [Uncountable I] (p₀ : R → CoordinatePartialAuto I)
    (hI : Cardinal.mk I ≤ Cardinal.continuum)
    (hR : Cardinal.mk R ≤ Cardinal.continuum) :
    Cardinal.mk (State p₀) ≤ Cardinal.continuum :=
  CountableRowStates.cardinal_le_continuum p₀ hR
    (coordinatePartialAuto_cardinal_le_continuum hI)

theorem alphabetBound (p₀ : R → CoordinatePartialAuto I)
    (hD : Cardinal.mk (GenericRequirement I R L) ≤ Cardinal.continuum)
    (hS : Cardinal.mk (State p₀) ≤ Cardinal.continuum) :
    Cardinal.mk (Alphabet (L := L) p₀) ≤ Cardinal.continuum := by
  rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
  exact (add_le_add hD hS).trans_eq Cardinal.continuum_add_self

section Construction

variable [Uncountable I] [LinearOrder ι] [WellFoundedLT ι]
  [∀ i : ι, Countable (Set.Iio i)]
variable (p₀ : R → CoordinatePartialAuto I) (q : R → L → Algebra I ≃o Algebra I)
variable (hD : Cardinal.mk (GenericRequirement I R L) ≤ Cardinal.continuum)
  (hS : Cardinal.mk (State p₀) ≤ Cardinal.continuum)
variable (u : ι → bSet 𝔹_collapse.{0})
  (hu : ∀ i, (⊤ : 𝔹_collapse.{0}) ≤ u i ∈ᴮ check (catalogue hD))

noncomputable def taggedInput (i : ι) : bSet 𝔹_collapse.{0} :=
  CollapseCatalogueMaps.map hD (alphabetBound p₀ hD hS) Sum.inl (u i) (hu i)

omit [Uncountable I] [LinearOrder ι] [WellFoundedLT ι]
  [∀ i : ι, Countable (Set.Iio i)] in
theorem taggedInput_mem (i : ι) : (⊤ : 𝔹_collapse.{0}) ≤
    taggedInput p₀ hD hS u hu i ∈ᴮ check (catalogue (alphabetBound p₀ hD hS)) :=
  CollapseCatalogueMaps.map_mem _ _ _ _ _

noncomputable def taggedState (i : ι) : bSet 𝔹_collapse.{0} :=
  (CollapseCountableRecursion.stage (alphabetBound p₀ hD hS)
    (taggedInput p₀ hD hS u hu) (taggedInput_mem p₀ hD hS u hu)
    (SparseGenericConstruction.step p₀ q) i).val

theorem taggedState_mem (i : ι) : (⊤ : 𝔹_collapse.{0}) ≤
    taggedState p₀ q hD hS u hu i ∈ᴮ check (catalogue (alphabetBound p₀ hD hS)) :=
  (CollapseCountableRecursion.stage _ _ _ _ i).property

noncomputable def stateName (i : ι) : bSet 𝔹_collapse.{0} :=
  CollapseCatalogueMaps.map (alphabetBound p₀ hD hS) hS (stateOf p₀)
    (taggedState p₀ q hD hS u hu i) (taggedState_mem p₀ q hD hS u hu i)

theorem stateName_mem (i : ι) : (⊤ : 𝔹_collapse.{0}) ≤
    stateName p₀ q hD hS u hu i ∈ᴮ check (catalogue hS) :=
  CollapseCatalogueMaps.map_mem _ _ _ _ _

theorem stateName_on_prefix (tasks : ι → GenericRequirement I R L) (i : ι)
    {Γ : 𝔹_collapse.{0}}
    (ha : ∀ j, j ≤ i → Γ ≤ u j =ᴮ check (code hD (tasks j))) :
    Γ ≤ stateName p₀ q hD hS u hu i =ᴮ
      check (code hS (nativeState p₀ q tasks i)) := by
  have ht := CollapseCountableRecursion.stage_eq_native_on_prefix
    (alphabetBound p₀ hD hS) (taggedInput p₀ hD hS u hu)
    (taggedInput_mem p₀ hD hS u hu) (SparseGenericConstruction.step p₀ q)
    (fun j => Sum.inl (tasks j)) i
    (fun j hj => CollapseCatalogueMaps.map_computes hD (alphabetBound p₀ hD hS)
      Sum.inl (u j) (hu j) (tasks j) (ha j hj))
  rw [nativeStage_eq_inr] at ht
  exact CollapseCatalogueMaps.map_computes _ hS (stateOf p₀) _
    (taggedState_mem p₀ q hD hS u hu i) (Sum.inr (nativeState p₀ q tasks i)) ht

/-- A fixed countable prefix is read at once; outside it the native tasks are
only an arbitrary extension of that reading. -/
theorem exists_local_prefix (i : ι) {Γ : 𝔹_collapse.{0}} (hΓ : ⊥ < Γ) :
    ∃ (tasks : ι → GenericRequirement I R L) (Δ : 𝔹_collapse.{0}),
      ⊥ < Δ ∧ Δ ≤ Γ ∧
      (∀ j, j ≤ i → Δ ≤ u j =ᴮ check (code hD (tasks j))) ∧
      ∀ j, j ≤ i → Δ ≤ stateName p₀ q hD hS u hu j =ᴮ
        check (code hS (nativeState p₀ q tasks j)) := by
  classical
  have hcount : (Set.Iic i).Countable := by
    rw [← Set.Iio_insert]
    exact (Set.to_countable (Set.Iio i)).insert i
  let : Countable (Set.Iic i) := hcount.to_subtype
  obtain ⟨b, Δ, hΔ, hΔΓ, hb⟩ :=
    CollapsedRequirementPrefixes.exists_local_decode_countable hD
      (fun j : Set.Iic i => u j.val) hΓ (fun j => le_top.trans (hu j.val))
  let tasks : ι → GenericRequirement I R L :=
    fun j => if h : j ≤ i then b ⟨j, h⟩ else b ⟨i, le_rfl⟩
  have ha : ∀ j, j ≤ i → Δ ≤ u j =ᴮ check (code hD (tasks j)) := by
    intro j hj
    simpa only [tasks, dif_pos hj] using hb ⟨j, hj⟩
  refine ⟨tasks, Δ, hΔ, hΔΓ, ha, ?_⟩
  intro j hj
  exact stateName_on_prefix p₀ q hD hS u hu tasks j
    (fun k hk => ha k (hk.trans hj))

theorem state_extends_base (i : ι) : (⊤ : 𝔹_collapse.{0}) ≤
    ⨆ p : {p : State p₀ // Extends p (base p₀)},
      stateName p₀ q hD hS u hu i =ᴮ check (code hS p.val) := by
  apply FiniteCheck.le_of_locally_le
  intro Γ hΓ _
  obtain ⟨tasks, Δ, hΔ, hΔΓ, _, hs⟩ := exists_local_prefix p₀ q hD hS u hu i hΓ
  exact ⟨Δ, hΔ, hΔΓ, (hs i le_rfl).trans
    (le_iSup_of_le ⟨nativeState p₀ q tasks i,
      (nativeState_properties p₀ q tasks i).1⟩ le_rfl)⟩

theorem states_coherent {i j : ι} (hij : i ≤ j) : (⊤ : 𝔹_collapse.{0}) ≤
    ⨆ p : State p₀, ⨆ s : {s : State p₀ // Extends s p},
      (stateName p₀ q hD hS u hu i =ᴮ check (code hS p)) ⊓
      (stateName p₀ q hD hS u hu j =ᴮ check (code hS s.val)) := by
  apply FiniteCheck.le_of_locally_le
  intro Γ hΓ _
  obtain ⟨tasks, Δ, hΔ, hΔΓ, _, hs⟩ := exists_local_prefix p₀ q hD hS u hu j hΓ
  refine ⟨Δ, hΔ, hΔΓ, ?_⟩
  exact (le_inf (hs i hij) (hs j le_rfl)).trans
    (le_iSup_of_le (nativeState p₀ q tasks i)
      (le_iSup_of_le ⟨nativeState p₀ q tasks j,
        nativeState_monotone p₀ q tasks hij⟩ le_rfl))

/-- Whenever the task at a stage is a particular ground requirement, the
actual state at that stage resolves it, with the same Boolean strength. -/
theorem resolves_task (i : ι) (d : GenericRequirement I R L) :
    (u i =ᴮ check (code hD d)) ≤
      ⨆ p : {p : State p₀ // d.Resolved q p.val},
        stateName p₀ q hD hS u hu i =ᴮ check (code hS p.val) := by
  apply FiniteCheck.le_of_locally_le
  intro Γ hΓ hΓd
  obtain ⟨tasks, Δ, hΔ, hΔΓ, ht, hs⟩ := exists_local_prefix p₀ q hD hS u hu i hΓ
  have hid : tasks i = d := local_decode_unique hD (u i) hΔ
    (ht i le_rfl) (hΔΓ.trans hΓd)
  have hp : d.Resolved q (nativeState p₀ q tasks i).val :=
    hid ▸ (nativeState_properties p₀ q tasks i).2.1
  exact ⟨Δ, hΔ, hΔΓ, (hs i le_rfl).trans
    (le_iSup_of_le ⟨nativeState p₀ q tasks i, hp⟩ le_rfl)⟩

theorem every_task_resolved
    (hcover : ∀ d, (⊤ : 𝔹_collapse.{0}) ≤ ⨆ i, u i =ᴮ check (code hD d))
    (d : GenericRequirement I R L) : (⊤ : 𝔹_collapse.{0}) ≤
      ⨆ i, ⨆ p : {p : State p₀ // d.Resolved q p.val},
        stateName p₀ q hD hS u hu i =ᴮ check (code hS p.val) :=
  (hcover d).trans (iSup_mono (fun i => resolves_task p₀ q hD hS u hu i d))

end Construction

end Scotts.Cohen.CollapsedGenericConstruction
end Mod_Scotts_Cohen_CollapsedGenericConstruction

section Mod_Scotts_Forcing_CollapseKernelInvariants
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Invariants of countable-predecessor, name-valued collapse recursion

Every positive native reading of a kernel output preserves the invariant when
its predecessor readings are good. Well-founded induction transfers this to
the actual recursively constructed names. Only one countable predecessor
family is read at a time. Reflexivity handles equal stages; transitivity of the
relation and a native reading of the entire schedule are not assumed.
-/

open bSet Lattice collapse_algebra
open scoped Flypitch

namespace Scotts.Forcing.CollapseKernelInvariants

open Scotts.Cohen.CollapsedRequirementSchedule
open CollapseCountableRecursion (TotalName)
open CollapseKernelRecursion

universe v w
variable {α : Type} {ι : Type v}

/-- All predecessor values extend the base and form a coherent family. -/
def Good {J : Type w} [Preorder J] (E : α → α → Prop) (base : α)
    (prev : J → α) : Prop :=
  (∀ j, E (prev j) base) ∧ ∀ j k, j ≤ k → E (prev k) (prev j)

section Recursion

variable [LinearOrder ι] [WellFoundedLT ι] [∀ i : ι, Countable (Set.Iio i)]
variable (hα : Cardinal.mk α ≤ Cardinal.continuum)
  (u : ι → bSet 𝔹_collapse.{0})
  (hu : ∀ i, (⊤ : 𝔹_collapse.{0}) ≤ u i ∈ᴮ check (catalogue hα))
  (F : ∀ i : ι, α → (Set.Iio i → α) → TotalName hα)
  (E : α → α → Prop) (base : α) (hE : ∀ z, E z z)
  (hF : ∀ (i : ι) (input : α) (prev : Set.Iio i → α), Good E base prev →
    ∀ (z : α) (Γ : 𝔹_collapse.{0}), ⊥ < Γ →
      Γ ≤ (F i input prev).val =ᴮ check (code hα z) →
        E z base ∧ ∀ j, E z (prev j))

include hE hF

/-- Every positive reading extends the base, and simultaneous readings at
strictly ordered stages satisfy the relation in the prescribed direction. -/
theorem stage_local_properties (i : ι) :
    (∀ (z : α) (Γ : 𝔹_collapse.{0}), ⊥ < Γ →
      Γ ≤ (stage hα u hu F i).val =ᴮ check (code hα z) → E z base) ∧
    ∀ j, j < i → ∀ (z w : α) (Γ : 𝔹_collapse.{0}), ⊥ < Γ →
      Γ ≤ (stage hα u hu F i).val =ᴮ check (code hα z) →
      Γ ≤ (stage hα u hu F j).val =ᴮ check (code hα w) → E z w := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have hgood (prev : Set.Iio i → α) (Δ : 𝔹_collapse.{0}) (hΔ : ⊥ < Δ)
        (hp : ∀ j, Δ ≤ (stage hα u hu F j.val).val =ᴮ check (code hα (prev j))) :
        Good E base prev := by
      refine ⟨fun j => (ih j.val j.property).1 (prev j) Δ hΔ (hp j), ?_⟩
      intro j k hjk
      rcases lt_or_eq_of_le hjk with hjk | rfl
      · exact (ih k.val k.property).2 j.val hjk (prev k) (prev j) Δ hΔ (hp k) (hp j)
      · exact hE (prev j)
    have hread (z : α) (Γ : 𝔹_collapse.{0}) (hΓ : ⊥ < Γ)
        (hz : Γ ≤ (stage hα u hu F i).val =ᴮ check (code hα z)) :
        ∃ (prev : Set.Iio i → α) (Δ : 𝔹_collapse.{0}), ⊥ < Δ ∧ Δ ≤ Γ ∧
          (∀ j, Δ ≤ (stage hα u hu F j.val).val =ᴮ check (code hα (prev j))) ∧
          E z base ∧ ∀ j, E z (prev j) := by
      obtain ⟨input, prev, Δ, hΔ, hΔΓ, _, hp, hc⟩ :=
        exists_local_computation hα u hu F i hΓ
      have hout := hF i input prev (hgood prev Δ hΔ hp) z Δ hΔ
        (bv_trans (bv_symm hc) (hΔΓ.trans hz))
      exact ⟨prev, Δ, hΔ, hΔΓ, hp, hout⟩
    constructor
    · intro z Γ hΓ hz
      obtain ⟨_, _, _, _, _, hb, _⟩ := hread z Γ hΓ hz
      exact hb
    · intro j hji z w Γ hΓ hz hw
      obtain ⟨prev, Δ, hΔ, hΔΓ, hp, _, he⟩ := hread z Γ hΓ hz
      have hj : prev ⟨j, hji⟩ = w :=
        local_decode_unique hα (stage hα u hu F j).val hΔ
          (hp ⟨j, hji⟩) (hΔΓ.trans hw)
      exact hj ▸ he ⟨j, hji⟩

theorem stage_label_base (i : ι) (z : α) {Γ : 𝔹_collapse.{0}} (hΓ : ⊥ < Γ)
    (hz : Γ ≤ (stage hα u hu F i).val =ᴮ check (code hα z)) : E z base :=
  (stage_local_properties hα u hu F E base hE hF i).1 z Γ hΓ hz

/-- Simultaneously read values at non-strictly ordered stages are coherent. -/
theorem stage_labels_related {i j : ι} (hij : i ≤ j) (z w : α)
    {Γ : 𝔹_collapse.{0}} (hΓ : ⊥ < Γ)
    (hz : Γ ≤ (stage hα u hu F i).val =ᴮ check (code hα z))
    (hw : Γ ≤ (stage hα u hu F j).val =ᴮ check (code hα w)) : E w z := by
  rcases lt_or_eq_of_le hij with hij | rfl
  · exact (stage_local_properties hα u hu F E base hE hF j).2 i hij w z Γ hΓ hw hz
  · have hzw := local_decode_unique hα (stage hα u hu F i).val hΓ hz hw
    subst w
    exact hE z

/-- A simultaneous positive reading of one predecessor family is good for
the native kernel, as needed when applying its other local properties. -/
theorem predecessor_reading_good (i : ι) (prev : Set.Iio i → α)
    {Γ : 𝔹_collapse.{0}} (hΓ : ⊥ < Γ)
    (hp : ∀ j, Γ ≤ (stage hα u hu F j.val).val =ᴮ check (code hα (prev j))) :
    Good E base prev := by
  refine ⟨fun j => stage_label_base hα u hu F E base hE hF j.val (prev j) hΓ (hp j), ?_⟩
  intro j k hjk
  exact stage_labels_related hα u hu F E base hE hF hjk (prev j) (prev k) hΓ (hp j) (hp k)

/-- The full Boolean universe is covered by labels extending the base. -/
theorem stage_base_cover (i : ι) : (⊤ : 𝔹_collapse.{0}) ≤
    ⨆ z : {z : α // E z base}, (stage hα u hu F i).val =ᴮ check (code hα z.val) := by
  apply FiniteCheck.le_of_locally_le
  intro Γ hΓ _
  obtain ⟨z, Δ, hΔ, hΔΓ, hz⟩ := exists_local_decode hα (stage hα u hu F i).val hΓ
    (le_top.trans (stage_mem hα u hu F i))
  exact ⟨Δ, hΔ, hΔΓ, le_iSup_of_le
    ⟨z, stage_label_base hα u hu F E base hE hF i z hΔ hz⟩ hz⟩

/-- Actual pairwise coherent label joins have top value. The two readings are
chosen only locally, below each arbitrary positive condition. -/
theorem stages_coherent {i j : ι} (hij : i ≤ j) : (⊤ : 𝔹_collapse.{0}) ≤
    ⨆ z : α, ⨆ w : {w : α // E w z},
      ((stage hα u hu F i).val =ᴮ check (code hα z)) ⊓
      ((stage hα u hu F j).val =ᴮ check (code hα w.val)) := by
  apply FiniteCheck.le_of_locally_le
  intro Γ hΓ _
  obtain ⟨z, Δ, hΔ, hΔΓ, hz⟩ := exists_local_decode hα (stage hα u hu F i).val hΓ
    (le_top.trans (stage_mem hα u hu F i))
  obtain ⟨w, Θ, hΘ, hΘΔ, hw⟩ := exists_local_decode hα (stage hα u hu F j).val hΔ
    (le_top.trans (stage_mem hα u hu F j))
  have hz' := hΘΔ.trans hz
  have he := stage_labels_related hα u hu F E base hE hF hij z w hΘ hz' hw
  exact ⟨Θ, hΘ, hΘΔ.trans hΔΓ,
    le_iSup_of_le z (le_iSup_of_le ⟨w, he⟩ (le_inf hz' hw))⟩

end Recursion

end Scotts.Forcing.CollapseKernelInvariants
end Mod_Scotts_Forcing_CollapseKernelInvariants

section Mod_Scotts_Forcing_CollapseKernelLocalInvariants
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Dense local invariants of collapse-valued recursion

The property of a decoded state may depend on the retained collapse
condition. Well-founded induction preserves dense local certificates rather
than claiming one common ground certificate on a whole Boolean label.
-/

open bSet collapse_algebra
open scoped Flypitch

namespace Scotts.Forcing.CollapseKernelLocalInvariants

open Scotts.Cohen.CollapsedRequirementSchedule
open CollapseCountableRecursion (TotalName)
open CollapseKernelRecursion

variable {α : Type} {ι : Type*}
variable [LinearOrder ι] [WellFoundedLT ι] [∀ i : ι, Countable (Set.Iio i)]
variable (hα : Cardinal.mk α ≤ Cardinal.continuum)
  (u : ι → bSet 𝔹_collapse.{0})
  (hu : ∀ i, (⊤ : 𝔹_collapse.{0}) ≤ u i ∈ᴮ check (catalogue hα))
  (F : ∀ i : ι, α → (Set.Iio i → α) → TotalName hα)
  (P : α → 𝔹_collapse.{0} → Prop) (Γ₀ : 𝔹_collapse.{0})
  (hF : ∀ (i : ι) (input : α) (prev : Set.Iio i → α)
    (a : 𝔹_collapse.{0}), ⊥ < a → a ≤ Γ₀ →
    (∀ j (d : 𝔹_collapse.{0}), ⊥ < d → d ≤ a →
      ∃ e, ⊥ < e ∧ e ≤ d ∧ P (prev j) e) →
    ∀ z, a ≤ (F i input prev).val =ᴮ check (code hα z) →
      ∃ d, ⊥ < d ∧ d ≤ a ∧ P z d)

include hF

/-- Below any positive piece of a decoded stage and the retained region,
there is an actual certificate on a positive refinement. -/
theorem stage_local_certificate (i : ι) (z : α) {a : 𝔹_collapse.{0}}
    (ha : ⊥ < a) (haΓ : a ≤ Γ₀)
    (hz : a ≤ (stage hα u hu F i).val =ᴮ check (code hα z)) :
    ∃ d, ⊥ < d ∧ d ≤ a ∧ P z d := by
  induction i using WellFoundedLT.induction generalizing z a with
  | ind i ih =>
    obtain ⟨input, prev, Δ, hΔ, hΔa, _, hp, hc⟩ :=
      exists_local_computation hα u hu F i ha
    have hprev : ∀ j (d : 𝔹_collapse.{0}), ⊥ < d → d ≤ Δ →
        ∃ e, ⊥ < e ∧ e ≤ d ∧ P (prev j) e := by
      intro j d hd hdΔ
      exact ih j.val j.property (prev j) hd (hdΔ.trans (hΔa.trans haΓ)) (hdΔ.trans (hp j))
    obtain ⟨d, hd, hdΔ, hPd⟩ := hF i input prev Δ hΔ (hΔa.trans haΓ) hprev z
      (bv_trans (bv_symm hc) (hΔa.trans hz))
    exact ⟨d, hd, hdΔ.trans hΔa, hPd⟩

/-- A label lies below the join of its certificate conditions. This is a
dense coverage law, not a certificate on the join itself. -/
theorem stage_label_le_localValue (i : ι) (z : α) :
    Γ₀ ⊓ ((stage hα u hu F i).val =ᴮ check (code hα z)) ≤
      CatalogueWitnessKernels.localValue (fun a z => P z a) z := by
  apply FiniteCheck.le_of_locally_le
  intro a ha hle
  obtain ⟨d, hd, hda, hP⟩ := stage_local_certificate hα u hu F P Γ₀ hF i z ha
    (hle.trans inf_le_left) (hle.trans inf_le_right)
  exact ⟨d, hd, hda, le_iSup_of_le ⟨d, hP⟩ le_rfl⟩

end Scotts.Forcing.CollapseKernelLocalInvariants
end Mod_Scotts_Forcing_CollapseKernelLocalInvariants

section Mod_Scotts_Forcing_NaturalArithmeticSatisfaction
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! The literal uniform arithmetic satisfaction predicate on the canonical
Boolean natural-number structure agrees with ordinary arithmetic truth. -/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.NaturalArithmeticSatisfaction

open ArithmeticCheckSets ArithmeticOperations ArithmeticTermCertificates ArithmeticSatisfaction
open ArithmeticFormulaConstruction AssignmentLocalization TupleAssignments FiniteCheck
open Scotts.SetTheory.SatisfactionCodes Scotts.SetTheory.AssignmentGraphs
open Scotts.Arithmetic.SyntaxTrees

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

theorem name_omega : (⊤ : β) ≤ name ZFSet.omega =ᴮ omega :=
  check_bv_eq (ZFSet.exact (ZFSet.mk_out ZFSet.omega))

theorem named_triple_naturals (m n k : ℕ) :
    (⊤ : β) ≤ name (Scotts.Arithmetic.SetCodes.triple (natSet m) (natSet n) (natSet k)) =ᴮ
      triple (numeral m) (numeral n) (numeral k) :=
  bv_trans (bv_symm (triple_name _ _ _))
    (pair_congr (pair_congr (bv_symm (numeral_name m)) (bv_symm (numeral_name n)))
      (bv_symm (numeral_name k)))

/-- Equality of the entire checked graph with the concrete Boolean operation
name, including its no-junk condition. -/
theorem checked_natural_operation {f : ZFSet.{0}}
    (hf : Scotts.Arithmetic.SetCodes.BinaryOperation ZFSet.omega f) (op : ℕ → ℕ → ℕ)
    (hv : ∀ m n k, Scotts.Arithmetic.SetCodes.triple (natSet m) (natSet n) (natSet k) ∈ f ↔ k = op m n) :
    (⊤ : β) ≤ name f =ᴮ operation op := by
  apply mem_ext
  · apply le_iInf; intro t; rw [← deduction]
    apply le_of_locally_le; intro Γ hΓ hle
    obtain ⟨a, Δ, hΔ, hΔΓ, ha⟩ := exists_local_name f t hΓ (hle.trans inf_le_right)
    obtain ⟨x, hx, y, hy, z, hz, he⟩ := hf.2 a.val a.property
    obtain ⟨m, rfl⟩ := mem_omega_iff_natSet.mp hx
    obtain ⟨n, rfl⟩ := mem_omega_iff_natSet.mp hy
    obtain ⟨k, rfl⟩ := mem_omega_iff_natSet.mp hz
    have hk : k = op m n := (hv m n k).mp (he ▸ a.property)
    rw [he, hk] at ha
    exact ⟨Δ, hΔ, hΔΓ, subst_congr_mem_left'
      (bv_symm (bv_trans ha (le_top.trans (named_triple_naturals m n (op m n)))))
      (le_top.trans (operation_entry op m n))⟩
  · apply le_iInf; intro t; rw [← deduction, mem_operation, inf_iSup_eq]
    apply iSup_le; rintro ⟨m, n⟩
    exact subst_congr_mem_left' (bv_symm (bv_trans inf_le_right
      (le_top.trans (bv_symm (named_triple_naturals m n (op m n))))))
      (le_top.trans (name_mem_of_mem ((hv m n (op m n)).mpr rfl)))

theorem checked_addition : (⊤ : β) ≤ name Scotts.Arithmetic.NaturalNumbers.code.add =ᴮ operation (· + ·) :=
  checked_natural_operation Scotts.Arithmetic.NaturalNumbers.code.valid.2.2.1 _
    Scotts.Arithmetic.NaturalNumbers.code_add

theorem checked_multiplication : (⊤ : β) ≤ name Scotts.Arithmetic.NaturalNumbers.code.mul =ᴮ operation (· * ·) :=
  checked_natural_operation Scotts.Arithmetic.NaturalNumbers.code.valid.2.2.2 _
    Scotts.Arithmetic.NaturalNumbers.code_mul

theorem checked_natural_equalities : (⊤ : β) ≤ NaturalArithmeticUniqueness.canonicalEqualities
    (name Scotts.Arithmetic.NaturalNumbers.code.domain) (name Scotts.Arithmetic.NaturalNumbers.code.zero)
    (name Scotts.Arithmetic.NaturalNumbers.code.one) (name Scotts.Arithmetic.NaturalNumbers.code.add)
    (name Scotts.Arithmetic.NaturalNumbers.code.mul) :=
  le_inf name_omega (le_inf (bv_symm (numeral_name 0))
    (le_inf (bv_symm (numeral_name 1)) (le_inf checked_addition checked_multiplication)))

open Fol Erdos501.FOL
set_option backward.isDefEq.respectTransparency false

theorem formula_value_congr_top {n : ℕ} (v w : DVec (bSet β) n)
    (h : ∀ i : Fin n, (⊤ : β) ≤ v.nth i.val i.isLt =ᴮ w.nth i.val i.isLt)
    (φ : bounded_formula L_ZFC n) :
    boolean_realize_bounded_formula (S := V β) v φ .nil =
      boolean_realize_bounded_formula (S := V β) w φ .nil := by
  apply le_antisymm
  · exact (le_inf (le_iInf fun i => le_top.trans (h i)) le_rfl).trans
      (boolean_realize_bounded_formula_congr (S := V β) inferInstance v w φ .nil)
  · exact (le_inf (le_iInf fun i => le_top.trans (bv_symm (h i))) le_rfl).trans
      (boolean_realize_bounded_formula_congr (S := V β) inferInstance w v φ .nil)

attribute [local instance] Scotts.Arithmetic.SetCodes.Code.decodedStructure

/-- Every genuine Mathlib arithmetic formula receives its ordinary truth value
from the literal satisfaction predicate on the canonical Boolean naturals. -/
theorem canonical_satisfaction {n : ℕ} (φ : Scotts.Arithmetic.language.Formula (Fin n))
    (v : Fin n → ℕ) :
    boolean_realize_bounded_formula (S := V β)
      (.cons (tupleGraph (fun i => numeral (v i))) (.cons (check (domainP n))
        (.cons (name (ofFormula (FirstOrder.Language.BoundedFormula.relabel Sum.inr φ)).code)
          (.cons (operation (· * ·)) (.cons (operation (· + ·)) (.cons (numeral 1)
            (.cons (numeral 0) (.cons omega .nil))))))))
      (tr Scotts.Arithmetic.Satisfaction.satisfactionFormula) .nil = truth (φ.Realize v) := by
  have hc := satisfactionFormula_native (β := β) Scotts.Arithmetic.NaturalNumbers.code φ
    (Scotts.Arithmetic.NaturalNumbers.structureEquiv ∘ v)
  have hg : (⊤ : β) ≤ tupleGraph (fun i => name ((Scotts.Arithmetic.NaturalNumbers.structureEquiv ∘ v) i).val) =ᴮ
      tupleGraph (fun i => numeral (v i)) :=
    tupleGraph_congr (fun i => bv_symm (numeral_name (v i)))
  have he := formula_value_congr_top
    (.cons (tupleGraph (fun i => name ((Scotts.Arithmetic.NaturalNumbers.structureEquiv ∘ v) i).val))
      (.cons (check (domainP n)) (.cons (name (ofFormula (FirstOrder.Language.BoundedFormula.relabel Sum.inr φ)).code)
        (.cons (name Scotts.Arithmetic.NaturalNumbers.code.mul) (.cons (name Scotts.Arithmetic.NaturalNumbers.code.add)
          (.cons (name Scotts.Arithmetic.NaturalNumbers.code.one) (.cons (name Scotts.Arithmetic.NaturalNumbers.code.zero)
            (.cons (name Scotts.Arithmetic.NaturalNumbers.code.domain) .nil))))))))
    (.cons (tupleGraph (fun i => numeral (v i))) (.cons (check (domainP n))
      (.cons (name (ofFormula (FirstOrder.Language.BoundedFormula.relabel Sum.inr φ)).code)
        (.cons (operation (· * ·)) (.cons (operation (· + ·)) (.cons (numeral 1)
          (.cons (numeral 0) (.cons omega .nil))))))))
    (by
      intro i; fin_cases i
      · exact hg
      · exact bv_refl
      · exact bv_refl
      · exact checked_multiplication
      · exact checked_addition
      · exact bv_symm (numeral_name 1)
      · exact bv_symm (numeral_name 0)
      · exact name_omega)
    (tr Scotts.Arithmetic.Satisfaction.satisfactionFormula)
  exact he.symm.trans (hc.trans (truth_iff
    (FirstOrder.Language.StrongHomClass.realize_formula Scotts.Arithmetic.NaturalNumbers.structureEquiv φ)))

end Scotts.Forcing.NaturalArithmeticSatisfaction
end Mod_Scotts_Forcing_NaturalArithmeticSatisfaction

section Mod_Scotts_Forcing_BooleanArithmeticRenaming
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Finite-variable reindexing for the actual Boolean arithmetic semantics.
Variables outside the source context retain their specified zero interpretation. -/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.BooleanArithmeticRenaming

open BooleanArithmeticTruth Scotts.Arithmetic.SyntaxTrees

def termRename {n m : ℕ} (ρ : Fin n → Fin m) : TermTree → TermTree
  | .var i => if hi : i < n then .var (ρ ⟨i, hi⟩).val else .zero
  | .zero => .zero
  | .one => .one
  | .add t s => .add (termRename ρ t) (termRename ρ s)
  | .mul t s => .mul (termRename ρ t) (termRename ρ s)

def liftRename {n m : ℕ} (ρ : Fin n → Fin m) : Fin (n + 1) → Fin (m + 1) :=
  Fin.lastCases (Fin.last m) (fun i => (ρ i).castSucc)

def formulaRename : {n m : ℕ} → (Fin n → Fin m) → FormulaTree → FormulaTree
  | _, _, _, .falsum => .falsum
  | _, _, ρ, .equal t s => .equal (termRename ρ t) (termRename ρ s)
  | _, _, ρ, .imp p q => .imp (formulaRename ρ p) (formulaRename ρ q)
  | _, _, ρ, .all p => .all (formulaRename (liftRename ρ) p)

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

theorem termRename_value (C : Code β) (t : TermTree) {n m : ℕ}
    (ρ : Fin n → Fin m) (w : Fin m → bSet β) (z : bSet β) :
    termValue C (termRename ρ t) w z = termValue C t (w ∘ ρ) z := by
  induction t generalizing z with
  | var i =>
    by_cases hi : i < n
    · simp only [termRename, hi, dite_true, termValue, (ρ ⟨i, hi⟩).isLt, Function.comp_apply]
    · simp only [termRename, hi, dite_false, termValue]
  | zero => rfl
  | one => rfl
  | add t s iht ihs => simp only [termRename, termValue, iht, ihs]
  | mul t s iht ihs => simp only [termRename, termValue, iht, ihs]

theorem snoc_liftRename {n m : ℕ} (ρ : Fin n → Fin m) (w : Fin m → bSet β) (x : bSet β) :
    (Fin.snoc (α := fun _ => bSet β) w x) ∘ liftRename ρ =
      Fin.snoc (α := fun _ => bSet β) (w ∘ ρ) x := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [Function.comp_def, liftRename]
  · simp [Function.comp_def, liftRename]

theorem formulaRename_truth (C : Code β) (p : FormulaTree) :
    ∀ {n m : ℕ} (ρ : Fin n → Fin m) (w : Fin m → bSet β),
      formulaTruth C (formulaRename ρ p) w = formulaTruth C p (w ∘ ρ) := by
  induction p with
  | falsum => intros; rfl
  | equal t s => intros; simp only [formulaRename, formulaTruth, termRename_value]
  | imp p q ihp ihq => intros; simp only [formulaRename, formulaTruth, ihp, ihq]
  | all p ih =>
    intro n m ρ w
    simp only [formulaRename, formulaTruth, ih, snoc_liftRename]

end Scotts.Forcing.BooleanArithmeticRenaming
end Mod_Scotts_Forcing_BooleanArithmeticRenaming

section Mod_Scotts_Forcing_BooleanArithmeticTermCandidate
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! A small actual term-evaluation certificate for an arbitrary Boolean
arithmetic code. Its indices are finite tuples of indices of the domain name,
with Boolean weights; they are not all names or all external assignments. -/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.BooleanArithmeticTermCandidate

open BooleanArithmeticTruth BooleanArithmeticCongruence
open ArithmeticCheckSets ArithmeticCertificateValues ArithmeticTermCertificates
open AssignmentLocalization SyntaxGrounding TupleAssignments FiniteCheck TreeCertificateTruth
open SatisfactionConstruction Scotts.Arithmetic.SyntaxTrees

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

structure Entry (C : Code β) : Type where
  length : ℕ
  term : TermTree
  values : Fin length → C.domain.type
  result : C.domain.type

noncomputable def certificate (C : Code β) : bSet β :=
  .mk (Entry C)
    (fun e => pair (termName e.term) (pair (check (domainP e.length))
      (pair (tupleGraph (fun i => C.domain.func (e.values i))) (C.domain.func e.result))))
    (fun e => ((⨅ i : Fin e.length, C.domain.bval (e.values i)) ⊓ C.domain.bval e.result) ⊓
      termValue C e.term (fun i => C.domain.func (e.values i)) (C.domain.func e.result))

theorem termName_reflect {t s : TermTree} {Γ : β} (hΓ : ⊥ < Γ)
    (h : Γ ≤ termName t =ᴮ termName s) : t = s :=
  TermTree.code_injective (name_eq_reflect hΓ
    (bv_trans (le_top.trans (bv_symm (termName_code t)))
      (bv_trans h (le_top.trans (termName_code s)))))

theorem candidate_value (C : Code β) (t : TermTree) {n : ℕ}
    (v : Fin n → bSet β) (z : bSet β) {Γ : β}
    (hv : ∀ i, Γ ≤ v i ∈ᴮ C.domain) (hz : Γ ≤ z ∈ᴮ C.domain) :
    Γ ⊓ value (certificate C) (termName t) (check (domainP n)) (tupleGraph v) z =
      Γ ⊓ termValue C t v z := by
  apply le_antisymm
  · apply le_inf inf_le_left
    change Γ ⊓ (⨆ e : Entry C,
      (((⨅ i : Fin e.length, C.domain.bval (e.values i)) ⊓ C.domain.bval e.result) ⊓
        termValue C e.term (fun i => C.domain.func (e.values i)) (C.domain.func e.result)) ⊓
      (pair (termName t) (pair (check (domainP n)) (pair (tupleGraph v) z)) =ᴮ
        pair (termName e.term) (pair (check (domainP e.length))
          (pair (tupleGraph (fun i => C.domain.func (e.values i))) (C.domain.func e.result))))) ≤ _
    rw [inf_iSup_eq]
    apply iSup_le
    rintro ⟨m, s, w, j⟩
    apply le_of_locally_le; intro Δ hΔ hle
    have hts : Δ ≤ termName t =ᴮ termName s :=
      (hle.trans (inf_le_right.trans inf_le_right)).trans eq_of_eq_pair_left
    have hnm : Δ ≤ check (domainP n) =ᴮ check (domainP m) :=
      ((hle.trans (inf_le_right.trans inf_le_right)).trans eq_of_eq_pair_right).trans eq_of_eq_pair_left
    have ets := termName_reflect hΔ hts
    have enm := domainP_reflect hΔ hnm
    subst s
    subst m
    have htail : Δ ≤ pair (tupleGraph v) z =ᴮ
        pair (tupleGraph (fun i => C.domain.func (w i))) (C.domain.func j) :=
      ((hle.trans (inf_le_right.trans inf_le_right)).trans eq_of_eq_pair_right).trans eq_of_eq_pair_right
    have he := htail.trans eq_of_eq_pair_left
    have hez := htail.trans eq_of_eq_pair_right
    have ht : Δ ≤ termValue C t (fun i => C.domain.func (w i)) (C.domain.func j) :=
      hle.trans (inf_le_right.trans (inf_le_left.trans inf_le_right))
    have hc := (term_congr C t v (fun i => C.domain.func (w i))
      (tupleGraph_eq_values _ _ he) z).trans
      (restricted_extensional (termValue_ext_result C t (fun i => C.domain.func (w i))) hez)
    exact ⟨Δ, hΔ, le_rfl, ((le_inf le_rfl ht).trans_eq hc.symm).trans inf_le_right⟩
  · apply le_inf inf_le_left
    apply le_of_locally_le; intro Δ hΔ hle
    have htuple : ∀ i : Fin (n + 1), Δ ≤ (Fin.snoc v z : Fin (n + 1) → bSet β) i ∈ᴮ C.domain := by
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa only [Fin.snoc_last] using hle.trans (inf_le_left.trans hz)
      · simpa only [Fin.snoc_castSucc] using hle.trans (inf_le_left.trans (hv j))
    obtain ⟨w, Θ, hΘ, hΘΔ, hw⟩ := exists_local_member_tuple C.domain (Fin.snoc v z) hΔ htuple
    let u : Fin n → C.domain.type := fun i => w i.castSucc
    let j := w (Fin.last n)
    have he (i : Fin n) : Θ ≤ v i =ᴮ C.domain.func (u i) := by
      simpa only [Fin.snoc_castSucc] using (hw i.castSucc).2
    have hez : Θ ≤ z =ᴮ C.domain.func j := by
      simpa only [Fin.snoc_last] using (hw (Fin.last n)).2
    have hc := (term_congr C t v (fun i => C.domain.func (u i)) he z).trans
      (restricted_extensional (termValue_ext_result C t (fun i => C.domain.func (u i))) hez)
    have ht : Θ ≤ termValue C t (fun i => C.domain.func (u i)) (C.domain.func j) :=
      ((le_inf le_rfl (hΘΔ.trans (hle.trans inf_le_right))).trans_eq hc).trans inf_le_right
    have hm : Θ ≤ value (certificate C) (termName t) (check (domainP n))
        (tupleGraph (fun i => C.domain.func (u i))) (C.domain.func j) :=
      (le_inf (le_inf (le_iInf (fun i : Fin n => (hw i.castSucc).1)) (hw (Fin.last n)).1) ht).trans
        (mem_mk' (certificate C) ⟨n, t, u, j⟩)
    refine ⟨Θ, hΘ, hΘΔ, ?_⟩
    exact subst_congr_mem_left' (bv_symm (pair_congr bv_refl
      (pair_congr bv_refl (pair_congr (tupleGraph_congr he) hez)))) hm

end Scotts.Forcing.BooleanArithmeticTermCandidate
end Mod_Scotts_Forcing_BooleanArithmeticTermCandidate

section Mod_Scotts_Forcing_BooleanArithmeticFormulaCandidate
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! A small actual satisfaction-certificate candidate for an arbitrary Boolean
arithmetic code, with exact values on all mixed finite assignments. -/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.BooleanArithmeticFormulaCandidate

open BooleanArithmeticTruth BooleanArithmeticCongruence
open ArithmeticCheckSets ArithmeticFormulaCertificates
open AssignmentLocalization SyntaxGrounding TupleAssignments FiniteCheck TreeCertificateTruth SatisfactionClauses
open SatisfactionConstruction Scotts.Arithmetic.SyntaxTrees

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

noncomputable def certificate (C : Code β) : bSet β :=
  .mk (Σ n : ℕ, FormulaTree × (Fin n → C.domain.type))
    (fun t => pair (formulaName t.2.1)
      (pair (check (domainP t.1)) (tupleGraph (fun i => C.domain.func (t.2.2 i)))))
    (fun t => (⨅ i : Fin t.1, C.domain.bval (t.2.2 i)) ⊓
      formulaTruth C t.2.1 (fun i => C.domain.func (t.2.2 i)))

theorem formulaName_reflect {p q : FormulaTree} {Γ : β} (hΓ : ⊥ < Γ)
    (h : Γ ≤ formulaName p =ᴮ formulaName q) : p = q :=
  FormulaTree.code_injective (name_eq_reflect hΓ
    (bv_trans (le_top.trans (bv_symm (formulaName_code p)))
      (bv_trans h (le_top.trans (formulaName_code q)))))

private theorem certificate_entry (C : Code β) (n : ℕ) (p : FormulaTree) (w : Fin n → C.domain.type) :
    (⨅ i : Fin n, C.domain.bval (w i)) ⊓ formulaTruth C p (fun i => C.domain.func (w i)) ≤
      holdsValue (certificate C) (check (domainP n)) (formulaName p)
        (tupleGraph (fun i => C.domain.func (w i))) :=
  mem_mk' (certificate C) ⟨n, p, w⟩

theorem candidate_holds (C : Code β) (p : FormulaTree) {n : ℕ}
    (v : Fin n → bSet β) {Γ : β} (hv : ∀ i, Γ ≤ v i ∈ᴮ C.domain) :
    Γ ⊓ holdsValue (certificate C) (check (domainP n)) (formulaName p) (tupleGraph v) =
      Γ ⊓ formulaTruth C p v := by
  apply le_antisymm
  · apply le_inf inf_le_left
    change Γ ⊓ (⨆ t : (Σ m : ℕ, FormulaTree × (Fin m → C.domain.type)),
      ((⨅ i : Fin t.1, C.domain.bval (t.2.2 i)) ⊓
        formulaTruth C t.2.1 (fun i => C.domain.func (t.2.2 i))) ⊓
      (pair (formulaName p) (pair (check (domainP n)) (tupleGraph v)) =ᴮ
        pair (formulaName t.2.1) (pair (check (domainP t.1))
          (tupleGraph (fun i => C.domain.func (t.2.2 i)))))) ≤ _
    rw [inf_iSup_eq]
    apply iSup_le
    rintro ⟨m, q, w⟩
    apply le_of_locally_le; intro Δ hΔ hle
    have hpq : Δ ≤ formulaName p =ᴮ formulaName q :=
      (hle.trans (inf_le_right.trans inf_le_right)).trans eq_of_eq_pair_left
    have hnm : Δ ≤ check (domainP n) =ᴮ check (domainP m) :=
      ((hle.trans (inf_le_right.trans inf_le_right)).trans eq_of_eq_pair_right).trans eq_of_eq_pair_left
    have epq := formulaName_reflect hΔ hpq
    have enm := domainP_reflect hΔ hnm
    subst q
    subst m
    have he : Δ ≤ tupleGraph v =ᴮ tupleGraph (fun i => C.domain.func (w i)) :=
      ((hle.trans (inf_le_right.trans inf_le_right)).trans eq_of_eq_pair_right).trans eq_of_eq_pair_right
    have ht : Δ ≤ formulaTruth C p (fun i => C.domain.func (w i)) :=
      hle.trans (inf_le_right.trans (inf_le_left.trans inf_le_right))
    have hc := formula_congr C p v (fun i => C.domain.func (w i)) (tupleGraph_eq_values _ _ he)
    exact ⟨Δ, hΔ, le_rfl, ((le_inf le_rfl ht).trans_eq hc.symm).trans inf_le_right⟩
  · apply le_inf inf_le_left
    apply le_of_locally_le; intro Δ hΔ hle
    obtain ⟨w, Θ, hΘ, hΘΔ, hw⟩ := exists_local_member_tuple C.domain v hΔ
      (fun i => hle.trans (inf_le_left.trans (hv i)))
    have he (i : Fin n) : Θ ≤ v i =ᴮ C.domain.func (w i) := (hw i).2
    have ht : Θ ≤ formulaTruth C p (fun i => C.domain.func (w i)) :=
      ((le_inf le_rfl (hΘΔ.trans (hle.trans inf_le_right))).trans_eq
        (formula_congr C p v _ he)).trans inf_le_right
    have hm := (le_inf (le_iInf fun i => (hw i).1) ht).trans (certificate_entry C n p w)
    refine ⟨Θ, hΘ, hΘΔ, ?_⟩
    exact subst_congr_mem_left' (bv_symm (pair_congr bv_refl
      (pair_congr bv_refl (tupleGraph_congr he)))) hm

end Scotts.Forcing.BooleanArithmeticFormulaCandidate
end Mod_Scotts_Forcing_BooleanArithmeticFormulaCandidate

section Mod_Scotts_Forcing_InternalUltrapowerTerms
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Actual term evaluation in the internal quotient. Every term is represented
by its pointwise sequence, and atomic truth is membership of an agreement set
in the actual internal ultrafilter. -/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.InternalUltrapowerTerms

open ArithmeticOperations InternalUltrapowerRelations InternalUltrapowerOperations
open InternalUltrapowerCode BooleanArithmeticTruth BooleanArithmeticSemantics
open Scotts.Arithmetic.SyntaxTrees
variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

theorem descended_entry {U op f g : bSet β} {Γ : β}
    (hop : Γ ≤ binaryValue omega op)
    (hf : Γ ≤ is_function omega omega f) (hg : Γ ≤ is_function omega omega g) :
    Γ ≤ triple (className U f) (className U g) (className U (pointwise op f g)) ∈ᴮ descended U op := by
  rw [descended, triple, BooleanRelations.pair_mem_graph _ _ _
    (operationRelation_ext_left U op) (operationRelation_ext_right U op)]
  apply le_inf
  · exact le_inf (mem_prod (class_mem_quotient hf) (class_mem_quotient hg))
      (class_mem_quotient (pointwise_function hop hf hg))
  · exact le_iSup_of_le f (le_inf (mem_functions_iff.mpr hf)
      (le_iSup_of_le g (le_inf (mem_functions_iff.mpr hg) (le_inf bv_refl bv_refl))))

noncomputable def termSequence : TermTree → {n : ℕ} → (Fin n → bSet β) → bSet β
  | .var i, n, v => if hi : i < n then v ⟨i, hi⟩ else constantSequence (numeral 0)
  | .zero, _, _ => constantSequence (numeral 0)
  | .one, _, _ => constantSequence (numeral 1)
  | .add t s, _, v => pointwise (operation (· + ·)) (termSequence t v) (termSequence s v)
  | .mul t s, _, v => pointwise (operation (· * ·)) (termSequence t v) (termSequence s v)

theorem termSequence_function (t : TermTree) {n : ℕ} (v : Fin n → bSet β) {Γ : β}
    (hv : ∀ i, Γ ≤ is_function omega omega (v i)) :
    Γ ≤ is_function omega omega (termSequence t v) := by
  induction t with
  | var i =>
    unfold termSequence; split
    · exact hv _
    · exact constantSequence_function (le_top.trans (numeral_mem_omega 0))
  | zero => exact constantSequence_function (le_top.trans (numeral_mem_omega 0))
  | one => exact constantSequence_function (le_top.trans (numeral_mem_omega 1))
  | add t s ht hs => exact pointwise_function (le_top.trans (operation_binary (· + ·))) ht hs
  | mul t s ht hs => exact pointwise_function (le_top.trans (operation_binary (· * ·))) ht hs

theorem termValue_class (U : bSet β) (t : TermTree) {n : ℕ} (v : Fin n → bSet β) {Γ : β}
    (hU : Γ ≤ InternalUltrafilter.value U) (hv : ∀ i, Γ ≤ is_function omega omega (v i))
    (z : bSet β) :
    Γ ⊓ termValue (ultrapower U) t (fun i => className U (v i)) z =
      Γ ⊓ (z =ᴮ className U (termSequence t v)) := by
  induction t generalizing z with
  | var i =>
    by_cases hi : i < n
    · simp only [termValue, termSequence, dif_pos hi]
    · simp only [termValue, termSequence, dif_neg hi, ultrapower, constantClass]
  | zero => rfl
  | one => rfl
  | add t s ht hs =>
    exact binary_composition
      (descended_binary hU (le_top.trans (operation_binary (· + ·))))
      (class_mem_quotient (termSequence_function t v hv))
      (class_mem_quotient (termSequence_function s v hv))
      (descended_entry (le_top.trans (operation_binary (· + ·)))
        (termSequence_function t v hv) (termSequence_function s v hv))
      _ _ ht hs z
  | mul t s ht hs =>
    exact binary_composition
      (descended_binary hU (le_top.trans (operation_binary (· * ·))))
      (class_mem_quotient (termSequence_function t v hv))
      (class_mem_quotient (termSequence_function s v hv))
      (descended_entry (le_top.trans (operation_binary (· * ·)))
        (termSequence_function t v hv) (termSequence_function s v hv))
      _ _ ht hs z

theorem equality_value {C : Code β} {t s : TermTree} {n : ℕ} {v : Fin n → bSet β}
    {r q : bSet β} {Γ : β} (hr : Γ ≤ r ∈ᴮ C.domain)
    (ht : ∀ z, Γ ⊓ termValue C t v z = Γ ⊓ (z =ᴮ r))
    (hs : ∀ z, Γ ⊓ termValue C s v z = Γ ⊓ (z =ᴮ q)) :
    Γ ⊓ formulaTruth C (.equal t s) v = Γ ⊓ (r =ᴮ q) := by
  change Γ ⊓ (⨆ z : bSet β, (z ∈ᴮ C.domain) ⊓ (termValue C t v z ⊓ termValue C s v z)) = _
  apply le_antisymm
  · apply le_inf inf_le_left
    rw [inf_iSup_eq]; apply iSup_le; intro z
    have ht' : Γ ⊓ ((z ∈ᴮ C.domain) ⊓ (termValue C t v z ⊓ termValue C s v z)) ≤ z =ᴮ r :=
      ((le_inf inf_le_left (inf_le_right.trans (inf_le_right.trans inf_le_left))).trans_eq (ht z)).trans inf_le_right
    have hs' : Γ ⊓ ((z ∈ᴮ C.domain) ⊓ (termValue C t v z ⊓ termValue C s v z)) ≤ z =ᴮ q :=
      ((le_inf inf_le_left (inf_le_right.trans (inf_le_right.trans inf_le_right))).trans_eq (hs z)).trans inf_le_right
    exact bv_trans (bv_symm ht') hs'
  · apply le_inf inf_le_left
    apply le_iSup_of_le r
    apply le_inf (inf_le_left.trans hr)
    exact le_inf
      (((le_inf inf_le_left bv_refl).trans_eq (ht r).symm).trans inf_le_right)
      (((le_inf inf_le_left inf_le_right).trans_eq (hs r).symm).trans inf_le_right)

theorem class_equality_value {U f g : bSet β} {Γ : β}
    (hU : Γ ≤ InternalUltrafilter.value U)
    (hf : Γ ≤ is_function omega omega f) (hg : Γ ≤ is_function omega omega g) :
    Γ ⊓ (className U f =ᴮ className U g) = Γ ⊓ (agreement f g ∈ᴮ U) := by
  apply le_antisymm
  · exact le_inf inf_le_left (related_of_class_eq (inf_le_left.trans hU) (inf_le_left.trans hf) inf_le_right)
  · exact le_inf inf_le_left (class_eq_of_related (inf_le_left.trans hU) (inf_le_left.trans hf)
      (inf_le_left.trans hg) inf_le_right)

/-- The atomic Łoś equivalence for the actual quotient code. -/
theorem atomic_los (U : bSet β) (t s : TermTree) {n : ℕ} (v : Fin n → bSet β) {Γ : β}
    (hU : Γ ≤ InternalUltrafilter.value U) (hv : ∀ i, Γ ≤ is_function omega omega (v i)) :
    Γ ⊓ formulaTruth (ultrapower U) (.equal t s) (fun i => className U (v i)) =
      Γ ⊓ (agreement (termSequence t v) (termSequence s v) ∈ᴮ U) :=
  (equality_value (class_mem_quotient (termSequence_function t v hv))
    (termValue_class U t v hU hv) (termValue_class U s v hU hv)).trans
    (class_equality_value hU (termSequence_function t v hv) (termSequence_function s v hv))

end Scotts.Forcing.InternalUltrapowerTerms
end Mod_Scotts_Forcing_InternalUltrapowerTerms

section Mod_Scotts_Cohen_HereditarySeparation
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Separation for the actual hereditary ground-real class in Cohen forcing.
Finite parameter closure follows from proved countable stabilizer support, and
the separating predicate is the literal class-relativized membership formula. -/

open Fol bSet Lattice
open scoped Flypitch

namespace Scotts.Cohen

open Scotts.Forcing GroundStructure GroundRealHereditary

variable {I : Type}

theorem definable_of_uniqueDefinition {n} (φ : bounded_formula language (n + 1))
    (p : DVec (bSet (Algebra I)) n) (y : bSet (Algebra I)) {Γ : Algebra I}
    (hp : ∀ i : Fin n, Γ ≤ definable (p.nth i.val i.isLt))
    (hy : Γ ≤ GroundStructure.uniqueDefinitionValue φ p y) : Γ ≤ definable y :=
  definable_of_countable_parameters (fun i : Fin n => p.nth i.val i.isLt) y hp
    (fun σ hΓ he => uniquely_defined_fixed_of_forced_parameters σ φ p y hΓ he hy)

def separationVariables {n} : Fin (n + 1) → Fin (n + 3) :=
  Fin.cases 0 (fun i => i.succ.succ.succ)

def separationFormula {n} (φ : bounded_formula language (n + 1)) :
    bounded_formula language (n + 2) :=
  bd_all (bd_biimp (memFormula (bd_var 0) (bd_var 1))
    (bd_and (memFormula (bd_var 0) (bd_var 2))
      (NativeRenaming.formula φ separationVariables)))

noncomputable def separate {n} (φ : bounded_formula language (n + 1))
    (p : DVec (bSet (Algebra I)) n) (a : bSet (Algebra I)) : bSet (Algebra I) :=
  comprehend (GroundStructure.definitionValue φ p) a

theorem separate_mem {n} (φ : bounded_formula language (n + 1))
    (p : DVec (bSet (Algebra I)) n) (a z : bSet (Algebra I)) :
    z ∈ᴮ separate φ p a = (z ∈ᴮ a) ⊓ GroundStructure.definitionValue φ p z :=
  BooleanRelations.mem_comprehend_eq (GroundStructure.definitionValue φ p) (realize_first_ext φ p) a z

theorem separationFormula_realize {n} (φ : bounded_formula language (n + 1))
    (p : DVec (bSet (Algebra I)) n) (a b : bSet (Algebra I)) :
    realize (separationFormula φ) (.cons b (.cons a p)) = b =ᴮ separate φ p a := by
  unfold separationFormula realize
  change (⨅ z : bSet (Algebra I), boolean_realize_bounded_formula (S := model (Algebra I))
    (.cons z (.cons b (.cons a p))) _ .nil) = _
  have hh (z : bSet (Algebra I)) : boolean_realize_bounded_formula (S := model (Algebra I))
      (.cons z (.cons b (.cons a p)))
      (bd_biimp (memFormula (bd_var 0) (bd_var 1))
        (bd_and (memFormula (bd_var 0) (bd_var 2))
          (NativeRenaming.formula φ separationVariables))) .nil =
      ((z ∈ᴮ b) ⇔ (z ∈ᴮ a) ⊓ GroundStructure.definitionValue φ p z) := by
    erw [boolean_realize_bounded_formula_biimp, boolean_realize_bounded_formula_and]
    have hr := NativeRenaming.formula_realize (S := model (Algebra I))
      φ separationVariables (.cons z (.cons b (.cons a p))) (.cons z p) .nil
      (fun i => Fin.cases rfl (fun _ => rfl) i)
    erw [hr]
    change bihimp (z ∈ᴮ b) ((z ∈ᴮ a) ⊓ GroundStructure.definitionValue φ p z) = _
    simp only [_root_.biimp, bihimp, himp_eq, imp, sup_comm, inf_comm]
  simp only [hh, ← separate_mem]
  exact PureFunctionGraphs.equality_by_membership b (separate φ p a)

theorem separate_unique {n} (φ : bounded_formula language (n + 1))
    (p : DVec (bSet (Algebra I)) n) (a : bSet (Algebra I)) :
    (⊤ : Algebra I) ≤ GroundStructure.uniqueDefinitionValue (separationFormula φ) (.cons a p) (separate φ p a) := by
  unfold GroundStructure.uniqueDefinitionValue GroundStructure.definitionValue
  rw [separationFormula_realize]
  refine le_inf bv_refl ?_
  apply le_iInf; intro b
  rw [separationFormula_realize]
  exact le_of_eq ba_imp_self.symm

theorem hereditary_separate {n} (φ : bounded_formula language (n + 1))
    (p : DVec (bSet (Algebra I)) n) (a : bSet (Algebra I)) {Γ : Algebra I}
    (ha : Γ ≤ hereditary a) (hp : ∀ i : Fin n, Γ ≤ hereditary (p.nth i.val i.isLt)) :
    Γ ≤ hereditary (separate φ p a) := by
  apply HereditaryPredicates.adjoin_le_value definable hereditary definable_ext hereditary_ext
    hereditary_transitive hereditary_le_definable (separate φ p a)
  · apply definable_of_uniqueDefinition (separationFormula φ) (.cons a p) _ _
      (le_top.trans (separate_unique φ p a))
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact ha.trans (hereditary_le_definable a)
    · exact (hp j).trans (hereditary_le_definable _)
  · intro z
    rw [separate_mem]
    exact (le_inf (inf_le_left.trans ha) (inf_le_right.trans inf_le_left)).trans
      (hereditary_transitive a z)

/-- The separation scheme for the actual membership-formula interpretation in
the hereditary class, with arbitrary finite hereditary parameters. -/
theorem hereditary_separation {n} (φ : PureBooleanSyntax.Formula (n + 1))
    (p : DVec (bSet (Algebra I)) n) (a : bSet (Algebra I)) {Γ : Algebra I}
    (ha : Γ ≤ hereditary a) (hp : ∀ i : Fin n, Γ ≤ hereditary (p.nth i.val i.isLt)) :
    Γ ≤ ⨆ b : bSet (Algebra I), hereditary b ⊓ ⨅ z : bSet (Algebra I),
      (z ∈ᴮ b ⇔ (z ∈ᴮ a) ⊓ HereditaryRelativization.value φ
        (fun i => (DVec.cons z p).nth i.val i.isLt)) := by
  apply le_iSup_of_le (separate (HereditaryRelativization.relativize φ) p a)
  refine le_inf (hereditary_separate _ p a ha hp) ?_
  apply le_iInf; intro z
  rw [separate_mem]
  change Γ ≤ (((z ∈ᴮ a) ⊓ realize (HereditaryRelativization.relativize φ) (.cons z p)) ⇔ _)
  rw [HereditaryRelativization.relativize_realize]
  simp only [_root_.biimp, ba_imp_self, inf_top_eq, le_top]

end Scotts.Cohen
end Mod_Scotts_Cohen_HereditarySeparation

section Mod_Scotts_Forcing_HereditaryBooleanModel
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! The actual Boolean-valued membership structure on globally hereditary names.
Local hereditary names are completed by mixing with the empty set.  This proves
that quantification in the structure is exactly the previously used restricted
class quantification, even at nontrivial Boolean conditions. -/

open Fol bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.HereditaryBooleanModel

set_option backward.isDefEq.respectTransparency false

open GroundRealHereditary PureBooleanSyntax

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

def Carrier (β : Type) [NontrivialCompleteBooleanAlgebra β] :=
  { x : bSet β // hereditary x = ⊤ }

noncomputable def empty : Carrier β :=
  ⟨∅, le_antisymm le_top HereditaryBasicAxioms.empty_hereditary⟩

instance : Nonempty (Carrier β) := ⟨empty⟩

/-- A locally hereditary name has a globally hereditary representative on the
same condition.  It is not necessary to assume that the original name is
globally in the class. -/
theorem local_completion (x : bSet β) {Γ : β} (hx : Γ ≤ hereditary x) :
    ∃ y : Carrier β, Γ ≤ (y.val =ᴮ x) := by
  let y := two_term_mixture Γ Γᶜ inf_compl_eq_bot x (∅ : bSet β)
  have he := mixing_lemma_two_term Γ Γᶜ inf_compl_eq_bot x (∅ : bSet β)
  have hΓ : Γ ≤ hereditary y :=
    (le_inf (he.1.trans_eq bv_eq_symm) hx).trans (hereditary_ext x y)
  have hc : Γᶜ ≤ hereditary y :=
    (le_inf (he.2.trans_eq bv_eq_symm)
      (le_top.trans HereditaryBasicAxioms.empty_hereditary)).trans (hereditary_ext ∅ y)
  have hy : hereditary y = ⊤ := le_antisymm le_top (by
    exact (sup_le hΓ hc).trans' (le_of_eq sup_compl_eq_top.symm))
  exact ⟨⟨y, hy⟩, he.1⟩

theorem all_eq (P : bSet β → β) (hP : B_ext P) :
    (⨅ x : Carrier β, P x.val) = ⨅ x : bSet β, imp (hereditary x) (P x) := by
  apply le_antisymm
  · apply le_iInf; intro x
    rw [← _root_.deduction]
    obtain ⟨y, hy⟩ := local_completion x le_rfl
    exact (le_inf (inf_le_right.trans hy) (inf_le_left.trans (iInf_le _ y))).trans (hP y.val x)
  · apply le_iInf; intro x
    have h := iInf_le (fun y : bSet β => imp (hereditary y) (P y)) x.val
    simpa only [x.property, imp, compl_top, bot_sup_eq] using h

theorem exists_eq (P : bSet β → β) (hP : B_ext P) :
    (⨆ x : Carrier β, P x.val) = ⨆ x : bSet β, hereditary x ⊓ P x := by
  apply le_antisymm
  · apply iSup_le; intro x
    apply le_iSup_of_le x.val
    simp only [x.property, top_inf_eq, le_refl]
  · apply iSup_le; intro x
    obtain ⟨y, hy⟩ := local_completion x (Γ := hereditary x) le_rfl
    apply le_iSup_of_le y
    exact (le_inf (inf_le_left.trans (hy.trans_eq bv_eq_symm)) inf_le_right).trans (hP x y.val)

/-- The hereditary structure retains the maximum principle.  This uses an
actual mixed representative, not a choice of a name only on a positive part. -/
theorem exists_max (P : bSet β → β) (hP : B_ext P) :
    ∃ x : Carrier β, (⨆ y : Carrier β, P y.val) = P x.val := by
  obtain ⟨x, hx⟩ := maximum_principle (fun x => hereditary x ⊓ P x)
    (B_ext_inf hereditary_ext hP)
  have hΓ : (⨆ y : Carrier β, P y.val) = hereditary x ⊓ P x := (exists_eq P hP).trans hx
  obtain ⟨y, hy⟩ := local_completion x (hΓ.le.trans inf_le_left)
  refine ⟨y, le_antisymm ?_ (le_iSup (fun z : Carrier β => P z.val) y)⟩
  exact (le_inf (hy.trans_eq bv_eq_symm) (hΓ.le.trans inf_le_right)).trans (hP x y.val)

/-- The pure membership language has no ambient set-function symbols. -/
def language : Language.{1} where
  functions := fun _ => PEmpty
  relations := ZFC_rel

noncomputable def relationMap : ∀ {n}, language.relations n → DVec (Carrier β) n → β
  | _, .ε, .cons x (.cons y .nil) => x.val ∈ᴮ y.val

noncomputable def model (β : Type) [NontrivialCompleteBooleanAlgebra β] :
    bStructure language β where
  carrier := Carrier β
  fun_map := fun f => PEmpty.elim f
  rel_map := relationMap
  eq := fun x y => x.val =ᴮ y.val
  eq_refl := fun x => bv_eq_refl x.val
  eq_symm := fun _ _ => bv_eq_symm
  eq_trans := fun _ => bv_eq_trans
  fun_congr := fun f => PEmpty.elim f
  rel_congr := by
    intro n R xs ys
    cases R
    match xs, ys with
    | .cons a (.cons b .nil), .cons c (.cons d .nil) =>
      simp only [DVec.map2, DVec.fInf_cons, DVec.fInf_nil, inf_top_eq, relationMap]
      exact mem_congr (inf_le_left.trans inf_le_left)
        (inf_le_left.trans inf_le_right) inf_le_right

instance : Nonempty (model β) := ⟨empty⟩

def native : ∀ {n}, Formula n → bounded_formula language n
  | _, .falsum => .bd_falsum
  | _, .equal i j => .bd_equal (.bd_var i) (.bd_var j)
  | _, .mem i j => .bd_apprel (.bd_apprel (.bd_rel .ε) (.bd_var i)) (.bd_var j)
  | _, .imp p q => .bd_imp (native p) (native q)
  | _, .all p => .bd_all (native p)

theorem class_all {n} (p : Formula (n + 1)) (v : DVec (bSet β) n) :
    GroundStructure.realize (HereditaryRelativization.relativize (.all p)) v =
      ⨅ x : bSet β, imp (hereditary x)
        (GroundStructure.realize (HereditaryRelativization.relativize p) (.cons x v)) := by
  rw [HereditaryRelativization.relativize_realize]
  change (⨅ x : bSet β, imp (hereditary x)
    (HereditaryRelativization.value p (Fin.cons x (fun i => v.nth i.val i.isLt)))) = _
  apply iInf_congr; intro x
  rw [HereditaryRelativization.relativize_realize]
  congr 2
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  rfl

/-- Literal bounded-formula truth in the actual structure agrees with the
uniform first-order relativization defining the hereditary interpretation. -/
theorem native_realize : ∀ {n} (p : Formula n) (v : DVec (Carrier β) n),
    boolean_realize_bounded_formula (S := model β) v (native p) .nil =
      GroundStructure.realize (HereditaryRelativization.relativize p) (v.map Subtype.val)
  | _, .falsum, _ => rfl
  | _, .equal i j, v => by
      change (v.nth i.val i.isLt).val =ᴮ (v.nth j.val j.isLt).val = _
      simp only [HereditaryRelativization.relativize, GroundStructure.realize,
        boolean_realize_bounded_formula, boolean_realize_bounded_term]
      change _ = (v.map Subtype.val).nth i.val i.isLt =ᴮ (v.map Subtype.val).nth j.val j.isLt
      erw [DVec.map_nth, DVec.map_nth]
  | _, .mem i j, v => by
      change (v.nth i.val i.isLt).val ∈ᴮ (v.nth j.val j.isLt).val = _
      simp only [HereditaryRelativization.relativize, GroundStructure.realize,
        GroundStructure.memFormula, boolean_realize_bounded_formula,
        boolean_realize_bounded_term]
      change _ = (v.map Subtype.val).nth i.val i.isLt ∈ᴮ (v.map Subtype.val).nth j.val j.isLt
      erw [DVec.map_nth, DVec.map_nth]
  | _, .imp p q, v => by
      change imp (boolean_realize_bounded_formula (S := model β) v (native p) .nil)
        (boolean_realize_bounded_formula (S := model β) v (native q) .nil) = _
      rw [native_realize p v, native_realize q v]
      rfl
  | _, .all p, v => by
      change (⨅ x : Carrier β, boolean_realize_bounded_formula (S := model β)
        (.cons x v) (native p) .nil) = _
      calc
        _ = ⨅ x : Carrier β, GroundStructure.realize
            (HereditaryRelativization.relativize p) (.cons x.val (v.map Subtype.val)) :=
          iInf_congr (fun x => native_realize p (.cons x v))
        _ = _ := (all_eq _ (GroundStructure.realize_first_ext
          (HereditaryRelativization.relativize p) (v.map Subtype.val))).trans (class_all p _).symm

theorem native_exists_max {n} (p : Formula (n + 1)) (v : DVec (Carrier β) n) :
    ∃ x : Carrier β,
      (⨆ y : Carrier β, boolean_realize_bounded_formula (S := model β)
        (.cons y v) (native p) .nil) =
      boolean_realize_bounded_formula (S := model β) (.cons x v) (native p) .nil := by
  simp only [native_realize, DVec.map]
  exact exists_max _ (GroundStructure.realize_first_ext
    (HereditaryRelativization.relativize p) (v.map Subtype.val))

end Scotts.Forcing.HereditaryBooleanModel
end Mod_Scotts_Forcing_HereditaryBooleanModel

section Mod_Scotts_Cohen_RelativeLocalDecision
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! A direct Boolean local-decision consequence of relative open reading.
Positive truth at the reference generic yields a positive base condition and
a finite real pattern on which the formula holds for every base-generic input.
This is proved in the actual forcing semantics, not by applying an external
ordinary-set category theorem to a Boolean-valued structure. -/

namespace Scotts.Cohen

open Set bSet Fol Scotts.Forcing Scotts.Forcing.GroundStructure OpenReading
open scoped Flypitch

variable {I : Type} [Uncountable I]

theorem exists_relative_local_decision (T : Set I) (hT : T.Countable) (s : Set T)
    (ρ : Algebra ℕ ≃o Algebra {i : T // i ∉ s})
    {n : ℕ} (φ : bounded_formula language (n + 1)) (w : DVec (bSet (Algebra I)) n)
    (hw : ∀ σ : Algebra I ≃o Algebra I,
      (∀ a : Algebra s, σ (coordinateHom T (coordinateHom s a)) =
        coordinateHom T (coordinateHom s a)) →
      ∀ i : Fin n, (⊤ : Algebra I) ≤ mapName σ (w.nth i.val i.isLt) =ᴮ w.nth i.val i.isLt)
    (hpositive : ⊥ < realize φ (.cons (homName (coordinateHom T)
      (realName (fun n => complementCohenHom s ρ (coordinateBit n)))) w)) :
    ∃ (a : Algebra s) (q : Condition ℕ), ⊥ < a ∧
      ∀ r : bSet (Algebra I), (⊤ : Algebra I) ≤ r ⊆ᴮ omega →
        MeetsBaseDenseNames ((coordinateHom T).comp (coordinateHom s)) r →
        coordinateHom T (coordinateHom s a) ⊓ bitPattern (nameBits r) q ≤ realize φ (.cons r w) := by
  let : Countable T := hT.to_subtype
  let k := coordinateHom T
  let l := k.comp (coordinateHom s)
  obtain ⟨b, hb⟩ := coordinate_reference_reading T s ρ φ w hw
  have hbpos : ⊥ < b := by
    apply bot_lt_iff_ne_bot.mpr
    intro hz
    rw [hb, hz, map_bot] at hpositive
    exact (lt_irrefl _) hpositive
  obtain ⟨a, q, ha, haq⟩ := (cohenRectanglePresentation s ρ).dense b hbpos
  refine ⟨a, q, ha, fun r hreal hr => ?_⟩
  have hread := relative_all_generic_open_reading s ρ k (coordinateHom_injective T)
    φ w hw b hb r hreal hr
  rw [← relativeJointHom_open_reading s ρ l r hr b] at hread
  rw [hread]
  change l a ⊓ bitPattern (nameBits r) q ≤ productReading (coordinateHom s)
    (complementCohenHom s ρ) l (nameBits r) b
  exact le_iSup_of_le a (le_iSup_of_le q (le_iSup_of_le haq le_rfl))

end Scotts.Cohen
end Mod_Scotts_Cohen_RelativeLocalDecision


