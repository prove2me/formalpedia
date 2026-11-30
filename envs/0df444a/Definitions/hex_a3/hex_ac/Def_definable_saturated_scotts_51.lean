-- Prove2me | Definitions.hex_a3.hex_ac.Def_definable_saturated_scotts_51
-- name    : definable_saturated_scotts_51
-- status  : Definition
-- author  : @kmehltretter82
-- created : 2026-11-30T05:01:50.512161+00:00
-- url     : https://prove2.me/theorems/a3acba37-0b9c-54a9-ab9c-3eb2bb8d7d8a
-- title:
--   Definable saturated arithmetic: forcing and category library (part 51)
-- statement:
--   Part 51 of the Collapse-Cohen forcing, internal saturated ultrapower, and hereditary category-obstruction development proving the relative consistency of CH with a definable saturated arithmetic isomorphism type having no ordinal-definable copy.
--
--   Includes topologically ordered modules: Scotts.Cohen.ProductHereditaryPrefixCover, Scotts.Cohen.ProductScottReductionDefs.
--
--   **Formalization Note.** Ported under Apache-2.0 from Elliot Glazer's `definable-saturated` (commit `e683bba9e758323b43dd1d6206ed2f6fc9510f06`), reusing `Def_definable_saturated_arithmetic` and `Def_CH_Cohen_Library10`.
-- source:
--   https://github.com/elliotglazer/definable-saturated/tree/e683bba9e758323b43dd1d6206ed2f6fc9510f06/Scotts

import Definitions.hex_5a.hex_8d.Def_definable_saturated_arithmetic
import Definitions.hex_da.hex_77.Def_definable_saturated_erdos501
import Definitions.hex_84.hex_63.Def_definable_saturated_scotts_50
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
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.PFun
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Countable
import Mathlib.Data.Set.Prod
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.GroupTheory.GroupAction.Quotient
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
import Mathlib.Tactic.DeriveCountable
import Mathlib.Tactic.FinCases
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

section Mod_Scotts_Cohen_ProductHereditaryPrefixCover
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! From local infinite-flip prefix bounds to the countable cover by
finite-flip prefix failures, and hence to the actual saturation
contradiction in the collapse--Cohen product. -/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Cohen.ProductHereditaryPrefixCover

set_option backward.isDefEq.respectTransparency false

open Scotts.Forcing BooleanArithmeticTruth BooleanArithmeticGuardedCovariance
open BooleanPrefixRelation BooleanOrderTypes BooleanPowerTwoPositions
open ElementaryMapExtraction ProductODPresentations
open OpenReading
open Scotts.Arithmetic.SyntaxTrees

variable {I : Type} [Uncountable I]

local instance productHereditaryPrefixCoverTopology :
    TopologicalSpace (CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals) :=
  Flypitch.collapseSpace CollapseCohen.GroundOmegaOne CollapseCohen.GroundReals

local notation "N" => ProductCategoryIdeal.nullValue (I := I)
  (X := CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals)

/-- Abstract assembly of a checked flip cover. Keeping the ideal operation
as a parameter prevents product-algebra elaboration from obscuring the
simple Boolean argument. -/
theorem finite_cover_of_bit_comparisons_generic
    {β Q : Type} [NontrivialCompleteBooleanAlgebra β]
    (Null : (bSet β → β) → β)
    (b B : bSet β → β) (P : ℕ → bSet β → β)
    (W : bSet β → β) (Wq : Q → bSet β → β)
    (infiniteFlip : bSet β → bSet β) (finiteFlip : ℕ → bSet β → bSet β)
    (Δ : β)
    (hmono : ∀ E F : bSet β → β, (∀ r, Δ ⊓ F r ≤ E r) →
      Δ ⊓ Null E ≤ Null F)
    (hB : ∀ r : bSet β, Δ ⊓ B r ≤
      (_root_.biimp (b (infiniteFlip r)) (b r))ᶜ)
    (hP : ∀ (n : ℕ) (r : bSet β), Δ ⊓ P n r ≤
      _root_.biimp (b (finiteFlip n r)) (b r))
    (hn : Δ ≤ Null (fun r => W r ⊓ (B r)ᶜ))
    (hflip : Δ ⊓ Null (fun r => W r ⊓
      _root_.biimp (b (infiniteFlip r)) (b r)) ≤
      ⨆ n : ℕ, ⨆ q : Q, Null (fun r => Wq q r ⊓
        _root_.biimp (b (finiteFlip n r)) (b r))) :
    Δ ≤ ⨆ n : ℕ, ⨆ q : Q, Null (fun r => Wq q r ⊓ P n r) := by
  have hinfinite : Δ ≤ Null (fun r => W r ⊓
      _root_.biimp (b (infiniteFlip r)) (b r)) := by
    apply (le_inf le_rfl hn).trans
    apply hmono
    intro r
    apply le_inf (inf_le_right.trans inf_le_left)
    apply le_compl_iff_disjoint_right.mpr
    apply disjoint_iff_inf_le.mpr
    exact (le_inf (inf_le_left.trans (inf_le_right.trans inf_le_right))
      ((le_inf (inf_le_left.trans inf_le_left) inf_le_right).trans (hB r))).trans_eq
        inf_compl_eq_bot
  have hs := (le_inf le_rfl hinfinite).trans hflip
  apply (le_inf le_rfl hs).trans
  rw [inf_iSup_eq]
  apply iSup_mono
  intro n
  rw [inf_iSup_eq]
  apply iSup_le
  intro q
  apply le_iSup_of_le q
  apply hmono
  intro r
  exact le_inf (inf_le_right.trans inf_le_left)
    ((le_inf inf_le_left (inf_le_right.trans inf_le_right)).trans (hP n r))

noncomputable def predicate (C : Code (CollapseCohen.Algebra I))
    (F : bSet (CollapseCohen.Algebra I))
    (c : Bool → ℕ → bSet (CollapseCohen.Algebra I))
    (agree : Bool) (n : ℕ) (H r : bSet (CollapseCohen.Algebra I)) :
    CollapseCohen.Algebra I :=
  ProductHereditaryBoundRelation.query C F (prefixTree agree) (c agree n) agree n r H

set_option maxHeartbeats 600000 in
theorem cover_at_position
    (C : Code (CollapseCohen.Algebra I))
    (hC : ∀ i, (⊤ : CollapseCohen.Algebra I) ≤ ProductHereditary.hereditary (fields C i))
    (F : bSet (CollapseCohen.Algebra I))
    (hFH : (⊤ : CollapseCohen.Algebra I) ≤ ProductHereditary.hereditary F)
    (c : Bool → ℕ → bSet (CollapseCohen.Algebra I))
    (hcH : ∀ (agree : Bool) (n : ℕ), (⊤ : CollapseCohen.Algebra I) ≤
      ProductHereditary.hereditary (c agree n))
    (hF : (⊤ : CollapseCohen.Algebra I) ≤ is_func F)
    (m : bSet (CollapseCohen.Algebra I))
    (hmH : (⊤ : CollapseCohen.Algebra I) ≤ ProductHereditary.hereditary m)
    (H d : bSet (CollapseCohen.Algebra I)) (Δ : CollapseCohen.Algebra I)
    (hm : Δ ≤ m ∈ᴮ C.domain) (hpow : Δ ≤ power C m)
    (hc : ∀ agree n, Δ ≤ less C (c agree n) m)
    (hH : Δ ≤ less C m H) (hd : Δ ≤ less C m d)
    (p : Condition ℕ)
    (hn : Δ ≤ N (fun r => bitPattern (nameBits r) p ⊓
      (predicate C F c false 0 H r)ᶜ)) :
    Δ ≤ ⨆ n : ℕ, ⨆ q : {q : Condition ℕ // q.value ≤ p.value},
      N (fun r => bitPattern (nameBits r) q.val ⊓
        predicate C F c true n d r) := by
  have hfields (i) : (⊤ : CollapseCohen.Algebra I) ≤ ProductHereditary.hereditary
      (ProductArithmeticGraphRegularity.fields C i) := by
    fin_cases i
    · exact hC 0
    · exact hC 1
    · exact hC 2
    · exact hC 3
    · exact hC 4
  let b := graphQuery C F (BooleanBitAt.bitAt (1 : Fin 2) 0) ![m]
  let B := predicate C F c false 0 H
  let P := fun n => predicate C F c true n d
  let W := fun r : bSet (CollapseCohen.Algebra I) => bitPattern (nameBits r) p
  let Wq := fun q : {q : Condition ℕ // q.value ≤ p.value} =>
    fun r : bSet (CollapseCohen.Algebra I) => bitPattern (nameBits r) q.val
  have hflip : Δ ⊓ N (fun r => W r ⊓
      _root_.biimp (b (infiniteFlipName r)) (b r)) ≤
      ⨆ n : ℕ, ⨆ q : {q : Condition ℕ // q.value ≤ p.value},
        N (fun r => Wq q r ⊓ _root_.biimp (b (finiteFlipName n r)) (b r)) := by
    dsimp only [b, W, Wq]
    exact ProductArithmeticGraphFlips.graphQuery_finiteFlip_null_cover
      C F (BooleanBitAt.bitAt (1 : Fin 2) 0) ![m] Δ
      (fun i => (le_top.trans (hfields i)).trans
        (ProductHereditary.hereditary_le_definitionValue _))
      ((le_top.trans hFH).trans (ProductHereditary.hereditary_le_definitionValue _))
      (by intro i; fin_cases i
          exact (le_top.trans hmH).trans
            (ProductHereditary.hereditary_le_definitionValue _)) p
  have hB : ∀ r : bSet (CollapseCohen.Algebra I), Δ ⊓ B r ≤
      (_root_.biimp (b (infiniteFlipName r)) (b r))ᶜ := by
    intro r
    dsimp only [B, b]
    rw [_root_.biimp_comm]
    exact BooleanPrefixBitQuery.prefix_le_bitRelation false (le_top.trans hF)
      hm hpow (hc false 0) hH
  have hP : ∀ (n : ℕ) (r : bSet (CollapseCohen.Algebra I)), Δ ⊓ P n r ≤
      _root_.biimp (b (finiteFlipName n r)) (b r) := by
    intro n r
    dsimp only [P, b]
    rw [_root_.biimp_comm]
    exact BooleanPrefixBitQuery.prefix_le_bitRelation true (le_top.trans hF)
      hm hpow (hc true n) hd
  have hn' : Δ ≤ N (fun r => W r ⊓ (B r)ᶜ) := by
    simpa only [W, B] using hn
  exact finite_cover_of_bit_comparisons_generic N b B P W Wq
    infiniteFlipName finiteFlipName Δ
    (fun E G h => ProductCategoryIdeal.nullValue_mono_below E G Δ h)
    hB hP hn' hflip

theorem prefix_cover_from_local_bounds
    (C : Code (CollapseCohen.Algebra I))
    (hC : ∀ i, (⊤ : CollapseCohen.Algebra I) ≤ ProductHereditary.hereditary (fields C i))
    (F : bSet (CollapseCohen.Algebra I))
    (hFH : (⊤ : CollapseCohen.Algebra I) ≤ ProductHereditary.hereditary F)
    (c : Bool → ℕ → bSet (CollapseCohen.Algebra I))
    (hcH : ∀ agree n, (⊤ : CollapseCohen.Algebra I) ≤
      ProductHereditary.hereditary (c agree n))
    {f : bSet (CollapseCohen.Algebra I)} {Γ : CollapseCohen.Algebra I}
    (hf : Γ ≤ ElementaryMapValues.value canonical C f)
    (hsat : Γ ≤ ArithmeticRowValues.saturated C)
    (hF : (⊤ : CollapseCohen.Algebra I) ≤ is_func F)
    (hc : ∀ (agree : Bool) (n : ℕ), Γ ≤ c agree n =ᴮ naturalImage C f hf (2 ^ n))
    (hlocal : ∀ (agree : Bool) (n : ℕ) (p : Condition ℕ),
      Γ ≤ ⨆ H : bSet (CollapseCohen.Algebra I),
      position C (naturalImage C f hf) H ⊓
        ⨆ q : {q : Condition ℕ // q.value ≤ p.value},
          N (fun r => bitPattern (nameBits r) q.val ⊓
            (predicate C F c agree n H r)ᶜ))
    (d : bSet (CollapseCohen.Algebra I)) :
    Γ ⊓ position C (naturalImage C f hf) d ≤
      ⨆ n : ℕ, ⨆ p : Condition ℕ,
        N (fun r => bitPattern (nameBits r) p ⊓
          predicate C F c true n d r) := by
  let p₀ : Condition ℕ := ⟨∅, ∅, Finset.disjoint_empty_left ∅⟩
  apply (le_inf le_rfl (inf_le_left.trans (hlocal false 0 p₀))).trans
  rw [inf_iSup_eq]
  apply iSup_le
  intro H
  rw [← inf_assoc, inf_iSup_eq]
  apply iSup_le
  intro q
  let Δ := ((Γ ⊓ position C (naturalImage C f hf) d) ⊓
      position C (naturalImage C f hf) H) ⊓
        N (fun r => bitPattern (nameBits r) q.val ⊓
          (predicate C F c false 0 H r)ᶜ)
  have hΔ : Δ ≤ Γ := inf_le_left.trans (inf_le_left.trans inf_le_left)
  have hd : Δ ≤ position C (naturalImage C f hf) d :=
    inf_le_left.trans (inf_le_left.trans inf_le_right)
  have hH : Δ ≤ position C (naturalImage C f hf) H := inf_le_left.trans inf_le_right
  obtain ⟨x, hx, hxd, hxH⟩ := BooleanCommonPosition.exists_common_position_below
    hf hsat hΔ d H hd hH
  have hxHereditary : Δ ≤ ProductHereditary.hereditary x :=
    (le_inf (le_top.trans (hC 0)) (hx.trans inf_le_left)).trans
      (ProductHereditary.hereditary_transitive C.domain x)
  obtain ⟨m, hmH, hm⟩ := ProductHereditaryCandidate.local_completion x hxHereditary
  have hmpos : Δ ≤ position C (naturalImage C f hf) m :=
    (le_inf (bv_symm hm) hx).trans (position_ext C (naturalImage C f hf) x m)
  have hmd : Δ ≤ less C m d :=
    bv_rw' hm (h_congr := BooleanCommonPosition.less_left_ext C d) (H_new := hxd)
  have hmH' : Δ ≤ less C m H :=
    bv_rw' hm (h_congr := BooleanCommonPosition.less_left_ext C H) (H_new := hxH)
  have hcut (agree : Bool) (n : ℕ) : Δ ≤ less C (c agree n) m :=
    BooleanCommonPosition.standard_cutoff_less_below C (naturalImage C f hf)
      (c agree n) m n hΔ (hc agree n) hmpos
  have hcover := cover_at_position C hC F hFH c hcH hF m hmH H d Δ
    (hmpos.trans inf_le_left) (hmpos.trans (inf_le_right.trans inf_le_left))
    hcut hmH' hmd q.val
    (show Δ ≤ N (fun r => bitPattern (nameBits r) q.val ⊓
      (predicate C F c false 0 H r)ᶜ) from inf_le_right)
  apply hcover.trans
  apply iSup_mono
  intro n
  apply iSup_le
  intro w
  exact le_iSup_of_le w.val le_rfl

/-- The fully assembled product category argument rules out the raw
globally hereditary saturated arithmetic presentation. -/
theorem obstruction_of_local_bounds
    (C : Code (CollapseCohen.Algebra I))
    (hC : ∀ i, (⊤ : CollapseCohen.Algebra I) ≤ ProductHereditary.hereditary (fields C i))
    (F : bSet (CollapseCohen.Algebra I))
    (hFH : (⊤ : CollapseCohen.Algebra I) ≤ ProductHereditary.hereditary F)
    (c : Bool → ℕ → bSet (CollapseCohen.Algebra I))
    (hcH : ∀ (agree : Bool) (n : ℕ), (⊤ : CollapseCohen.Algebra I) ≤
      ProductHereditary.hereditary (c agree n))
    {f : bSet (CollapseCohen.Algebra I)} {Γ : CollapseCohen.Algebra I}
    (hf : Γ ≤ ElementaryMapValues.value canonical C f)
    (hsat : Γ ≤ ArithmeticRowValues.saturated C)
    (hF : (⊤ : CollapseCohen.Algebra I) ≤ is_func F)
    (hc : ∀ (agree : Bool) (n : ℕ), Γ ≤ c agree n =ᴮ naturalImage C f hf (2 ^ n))
    (hlocal : ∀ (agree : Bool) (n : ℕ) (p : Condition ℕ),
      Γ ≤ ⨆ H : bSet (CollapseCohen.Algebra I),
      position C (naturalImage C f hf) H ⊓
        ⨆ q : {q : Condition ℕ // q.value ≤ p.value},
          N (fun r => bitPattern (nameBits r) q.val ⊓
            (predicate C F c agree n H r)ᶜ)) : Γ ≤ ⊥ := by
  apply ProductBooleanCategoryFinalSegments.saturated_category_final_cover_obstruction
    Flypitch.principalOpens_denseOmegaClosed hf hsat
    (fun n => predicate C F c true n)
  · intro n r
    exact ProductHereditaryBoundRelation.query_ext_bound C F (prefixTree true)
      (c true n) true n r
  · intro n a b r
    exact BooleanPrefixGraphQuery.query_antitone_positions hf true
      (naturalImage C f hf) F (c true n) a b r
      (ProductHereditaryBoundRelation.flip true n r)
  · exact hlocal true
  · exact prefix_cover_from_local_bounds C hC F hFH c hcH hf hsat hF hc hlocal

end Scotts.Cohen.ProductHereditaryPrefixCover
end Mod_Scotts_Cohen_ProductHereditaryPrefixCover

section Mod_Scotts_Cohen_ProductScottReductionDefs
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
open Fol bSet Lattice Erdos501.FOL
open scoped Flypitch

namespace Scotts.Cohen.ProductScottReduction

open Scotts.Forcing BooleanArithmeticTruth ProductHereditary ProductDefinitionCodes
open ProductHereditaryCandidate ProductODPresentations Scotts.FOL.ScottStatement

/-- An ambient literal saturated-extension assertion is impossible for a
globally hereditary presentation. No H-internal interpretation is used. -/
def HereditaryObstruction (I : Type) : Prop :=
  ∀ D : Code (CollapseCohen.Algebra I),
    (⊤ : CollapseCohen.Algebra I) ≤ hereditary (presentation D) → extensionValue D ≤ ⊥

/-- Equivalent arithmetic-facing input for the remaining category argument.
All names are actual ambient names, and the condition is arbitrary. -/
def ArithmeticObstruction (I : Type) : Prop :=
  ∀ (D : Code (CollapseCohen.Algebra I)) (f : bSet (CollapseCohen.Algebra I))
    (Γ : CollapseCohen.Algebra I),
    (∀ i, (⊤ : CollapseCohen.Algebra I) ≤ hereditary (fields D i)) →
    Γ ≤ valid D → Γ ≤ ArithmeticRowValues.saturated D →
    Γ ≤ ElementaryMapValues.value canonical D f → Γ ≤ ⊥

end Scotts.Cohen.ProductScottReduction
end Mod_Scotts_Cohen_ProductScottReductionDefs


