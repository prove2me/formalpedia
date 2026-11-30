-- Prove2me | Definitions.hex_44.hex_94.Def_definable_saturated_scotts_48
-- name    : definable_saturated_scotts_48
-- status  : Definition
-- author  : @kmehltretter82
-- created : 2026-11-30T04:59:23.803053+00:00
-- url     : https://prove2.me/theorems/4494af82-9d57-58ab-a86e-a16fc15cb883
-- title:
--   Definable saturated arithmetic: forcing and category library (part 48)
-- statement:
--   Part 48 of the Collapse-Cohen forcing, internal saturated ultrapower, and hereditary category-obstruction development proving the relative consistency of CH with a definable saturated arithmetic isomorphism type having no ordinal-definable copy.
--
--   Includes topologically ordered modules: Scotts.Cohen.ProductHereditaryCodeFibers, Scotts.Cohen.ProductHereditaryBoundRelation, Scotts.Cohen.ProductHereditaryGraphTotalization, Scotts.Cohen.ProductHereditaryRealCodingRelation, Scotts.Cohen.ProductHereditaryCodeCarrier, Scotts.Cohen.ProductUniformizationConullDomain, Scotts.Cohen.ProductHereditaryCodeOperations, Scotts.Cohen.ProductHereditaryCodeOperationFormula, ... (11 modules).
--
--   **Formalization Note.** Ported under Apache-2.0 from Elliot Glazer's `definable-saturated` (commit `e683bba9e758323b43dd1d6206ed2f6fc9510f06`), reusing `Def_definable_saturated_arithmetic` and `Def_CH_Cohen_Library10`.
-- source:
--   https://github.com/elliotglazer/definable-saturated/tree/e683bba9e758323b43dd1d6206ed2f6fc9510f06/Scotts

import Definitions.hex_5a.hex_8d.Def_definable_saturated_arithmetic
import Definitions.hex_da.hex_77.Def_definable_saturated_erdos501
import Definitions.hex_ac.hex_37.Def_definable_saturated_scotts_47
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

section Mod_Scotts_Cohen_ProductHereditaryCodeFibers
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Whole fibers of product definition codes

The original object need only be supported-definable and can have arbitrary
rank. Its entire fiber in the collecting catalogue is hereditary. The fixed
collapse generic stays an explicit parameter of the literal decoding formula;
no representative code is selected to define the fiber.
-/

open Fol bSet Lattice
open scoped Flypitch

namespace Scotts.Cohen.ProductDefinitionCodes

set_option backward.isDefEq.respectTransparency false

open Scotts.Forcing GroundStructure ProductHereditary
open ProductHereditarySeparation

variable {I : Type}

local instance productHereditaryCodeFibersTopology :
    TopologicalSpace (CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals) :=
  Flypitch.collapseSpace CollapseCohen.GroundOmegaOne CollapseCohen.GroundReals

theorem leftGeneric_definitionValue :
    (⊤ : CollapseCohen.Algebra I) ≤
      ProductMemberDefinitions.definitionValue (ProductSupportFilterCodes.leftGeneric I) :=
  homName_definitionValue (I := I) Scotts.Forcing.genericFilterName

noncomputable def fiber (B x : bSet (CollapseCohen.Algebra I)) : bSet (CollapseCohen.Algebra I) :=
  ProductHereditarySeparation.separate decodingFormula
    (.cons x (.cons (ProductSupportFilterCodes.leftGeneric I) .nil)) B

theorem mem_fiber (B x q : bSet (CollapseCohen.Algebra I)) :
    q ∈ᴮ fiber B x = (q ∈ᴮ B) ⊓ decodes (ProductSupportFilterCodes.leftGeneric I) q x := by
  rw [fiber, ProductHereditarySeparation.separate_mem]
  exact congrArg ((q ∈ᴮ B) ⊓ ·) (decodingFormula_realize _ q x)

theorem fiber_definable (B x : bSet (CollapseCohen.Algebra I)) {Γ : CollapseCohen.Algebra I}
    (hB : Γ ≤ ProductMemberDefinitions.definitionValue B)
    (hx : Γ ≤ ProductMemberDefinitions.definitionValue x) :
    Γ ≤ ProductMemberDefinitions.definitionValue (fiber B x) := by
  have hp : ∀ i : Fin 3, Γ ≤ ProductMemberDefinitions.definitionValue
      ((DVec.cons B (.cons x (.cons (ProductSupportFilterCodes.leftGeneric I) .nil))).nth i.val i.isLt) := by
    intro i
    fin_cases i
    · exact hB
    · exact hx
    · exact le_top.trans (leftGeneric_definitionValue (I := I))
  exact ProductHereditarySeparation.definitionValue_of_uniqueDefinition (I := I)
    (Scotts.Cohen.separationFormula decodingFormula)
    (.cons B (.cons x (.cons (ProductSupportFilterCodes.leftGeneric I) .nil))) (fiber B x) hp
    (le_top.trans (ProductHereditarySeparation.separate_unique decodingFormula
      (.cons x (.cons (ProductSupportFilterCodes.leftGeneric I) .nil)) B))

theorem fiber_hereditary (B x : bSet (CollapseCohen.Algebra I)) {Γ : CollapseCohen.Algebra I}
    (hB : Γ ≤ ProductMemberDefinitions.definitionValue B)
    (hx : Γ ≤ ProductMemberDefinitions.definitionValue x) : Γ ≤ hereditary (fiber B x) := by
  apply hereditary_of_members (fiber B x) (fiber_definable B x hB hx)
  intro q
  rw [mem_fiber]
  exact (inf_le_right.trans inf_le_right).trans (decodes_hereditary _ q x)

/-- Equality of whole fibers identifies their decoded objects whenever the
first fiber is inhabited. This holds on arbitrary product conditions. -/
theorem fiber_injective_on_coded (B x y : bSet (CollapseCohen.Algebra I)) {Γ : CollapseCohen.Algebra I}
    (hx : Γ ≤ ⨆ q : bSet (CollapseCohen.Algebra I), (q ∈ᴮ B) ⊓
      decodes (ProductSupportFilterCodes.leftGeneric I) q x)
    (he : Γ ≤ fiber B x =ᴮ fiber B y) : Γ ≤ x =ᴮ y := by
  obtain ⟨q, hq⟩ := exists_convert hx
    (B_ext_inf B_ext_mem_left (decodes_code_ext (ProductSupportFilterCodes.leftGeneric I) x))
  have hm : Γ ≤ q ∈ᴮ fiber B x := hq.trans_eq (mem_fiber B x q).symm
  have hy : Γ ≤ decodes (ProductSupportFilterCodes.leftGeneric I) q y :=
    ((subst_congr_mem_right' he hm).trans_eq (mem_fiber B y q)).trans inf_le_right
  exact (le_inf (hq.trans inf_le_right) hy).trans (decodes_unique _ q x y)

end Scotts.Cohen.ProductDefinitionCodes
end Mod_Scotts_Cohen_ProductHereditaryCodeFibers

section Mod_Scotts_Cohen_ProductHereditaryBoundRelation
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Actual product-hereditary relations for arithmetic prefix bounds on
finite and infinite flips of real inputs. All arithmetic guards are retained. -/

namespace Scotts.Cohen.ProductHereditaryBoundRelation

set_option backward.isDefEq.respectTransparency false

open Set bSet Lattice Scotts.Forcing
open BooleanArithmeticTruth BooleanArithmeticGuardedCovariance
open BooleanArithmeticAutomorphisms BooleanArithmeticCodeCongruence
open ProductODPresentations
open Scotts.Arithmetic.SyntaxTrees
open scoped Flypitch

variable {I : Type}

noncomputable def flip (agree : Bool) (n : ℕ) (r : bSet (CollapseCohen.Algebra I)) : bSet (CollapseCohen.Algebra I) :=
  if agree then finiteFlipName n r else infiniteFlipName r

theorem flip_congr (agree : Bool) (n : ℕ) {r t : bSet (CollapseCohen.Algebra I)} {Γ : CollapseCohen.Algebra I}
    (h : Γ ≤ r =ᴮ t) : Γ ≤ flip agree n r =ᴮ flip agree n t := by
  cases agree
  · exact infiniteFlipName_congr h
  · exact finiteFlipName_congr n h

theorem flip_covariance (agree : Bool) (n : ℕ) (σ : CollapseCohen.Algebra I ≃o CollapseCohen.Algebra I)
    (r : bSet (CollapseCohen.Algebra I)) : flip agree n (mapName σ r) = mapName σ (flip agree n r) := by
  cases agree
  · exact infiniteFlipName_covariance σ r
  · exact finiteFlipName_covariance n σ r

theorem flip_real (agree : Bool) (n : ℕ) (r : bSet (CollapseCohen.Algebra I)) :
    (⊤ : CollapseCohen.Algebra I) ≤ flip agree n r ⊆ᴮ omega := by
  cases agree <;> exact toggleReal_real _ _

noncomputable def query (C : Code (CollapseCohen.Algebra I)) (F : bSet (CollapseCohen.Algebra I)) (p : FormulaTree)
    (cutoff : bSet (CollapseCohen.Algebra I)) (agree : Bool) (n : ℕ) (r H : bSet (CollapseCohen.Algebra I)) : CollapseCohen.Algebra I :=
  binaryGraphQuery C F p ![cutoff, H] r (flip agree n r)

theorem query_ext_real (C : Code (CollapseCohen.Algebra I)) (F : bSet (CollapseCohen.Algebra I)) (p : FormulaTree)
    (cutoff : bSet (CollapseCohen.Algebra I)) (agree : Bool) (n : ℕ) (H : bSet (CollapseCohen.Algebra I)) :
    B_ext (fun r => query C F p cutoff agree n r H) := by
  intro r t
  have hleft := binaryGraphQuery_ext_left C F p ![cutoff, H] (flip agree n r) r t
  have hright := binaryGraphQuery_ext_right C F p ![cutoff, H] t
    (flip agree n r) (flip agree n t)
  exact (le_inf (inf_le_left.trans (flip_congr agree n le_rfl)) hleft).trans hright

theorem query_ext_bound (C : Code (CollapseCohen.Algebra I)) (F : bSet (CollapseCohen.Algebra I)) (p : FormulaTree)
    (cutoff : bSet (CollapseCohen.Algebra I)) (agree : Bool) (n : ℕ) (r : bSet (CollapseCohen.Algebra I)) :
    B_ext (query C F p cutoff agree n r) := by
  intro H K
  have he := binaryGraphQuery_congr C C F F p ![cutoff, H] ![cutoff, K]
    r (flip agree n r) (Γ := H =ᴮ K) ⟨bv_refl, bv_refl, bv_refl, bv_refl, bv_refl⟩ bv_refl
    (by intro i; fin_cases i; exact bv_refl; exact le_rfl)
  exact he.le.trans inf_le_right

theorem query_covariance (σ : CollapseCohen.Algebra I ≃o CollapseCohen.Algebra I)
    (C : Code (CollapseCohen.Algebra I)) (F : bSet (CollapseCohen.Algebra I)) (p : FormulaTree)
    (cutoff : bSet (CollapseCohen.Algebra I)) (agree : Bool) (n : ℕ)
    (hC : EqualFields ⊤ (mapCode σ C) C)
    (hF : (⊤ : CollapseCohen.Algebra I) ≤ mapName σ F =ᴮ F)
    (hc : (⊤ : CollapseCohen.Algebra I) ≤ mapName σ cutoff =ᴮ cutoff)
    (r H : bSet (CollapseCohen.Algebra I)) :
    query C F p cutoff agree n (mapName σ r) (mapName σ H) =
      σ (query C F p cutoff agree n r H) := by
  unfold query
  rw [flip_covariance]
  have he := binaryGraphQuery_congr (mapCode σ C) C (mapName σ F) F p
    (fun i => mapName σ ((![cutoff, H] : Fin 2 → bSet (CollapseCohen.Algebra I)) i))
    ![cutoff, mapName σ H] (mapName σ r) (mapName σ (flip agree n r)) hC hF
    (by intro i; fin_cases i; exact hc; exact bv_refl)
  simp only [top_inf_eq] at he
  exact he.symm.trans (binaryGraphQuery_covariance σ C F p ![cutoff, H] r (flip agree n r)).symm

noncomputable def relation (C : Code (CollapseCohen.Algebra I)) (F A : bSet (CollapseCohen.Algebra I)) (p : FormulaTree)
    (cutoff : bSet (CollapseCohen.Algebra I)) (agree : Bool) (n : ℕ) : bSet (CollapseCohen.Algebra I) :=
  BooleanRelations.graph (bv_powerset omega) A (query C F p cutoff agree n)

theorem pair_mem_relation (C : Code (CollapseCohen.Algebra I)) (F A : bSet (CollapseCohen.Algebra I)) (p : FormulaTree)
    (cutoff : bSet (CollapseCohen.Algebra I)) (agree : Bool) (n : ℕ) (r H : bSet (CollapseCohen.Algebra I)) :
    pair r H ∈ᴮ relation C F A p cutoff agree n =
      ((r ⊆ᴮ omega) ⊓ (H ∈ᴮ A)) ⊓ query C F p cutoff agree n r H := by
  rw [relation, BooleanRelations.pair_mem_graph _ _ _
    (query_ext_real C F p cutoff agree n) (query_ext_bound C F p cutoff agree n)]
  congr 2
  exact le_antisymm (bv_powerset_spec.mpr le_rfl) (bv_powerset_spec.mp le_rfl)

theorem relation_hereditary (C : Code (CollapseCohen.Algebra I)) (F A : bSet (CollapseCohen.Algebra I)) (p : FormulaTree)
    (cutoff : bSet (CollapseCohen.Algebra I)) (agree : Bool) (n : ℕ)
    (hC : ∀ i, (⊤ : CollapseCohen.Algebra I) ≤ ProductHereditary.hereditary (fields C i))
    (hF : (⊤ : CollapseCohen.Algebra I) ≤ ProductHereditary.hereditary F) (hA : (⊤ : CollapseCohen.Algebra I) ≤ ProductHereditary.hereditary A)
    (hc : (⊤ : CollapseCohen.Algebra I) ≤ ProductHereditary.hereditary cutoff) :
    (⊤ : CollapseCohen.Algebra I) ≤ ProductHereditary.hereditary (relation C F A p cutoff agree n) := by
  let params : Fin 5 ⊕ Bool → bSet (CollapseCohen.Algebra I) :=
    Sum.elim (fields C) (fun b => if b then F else cutoff)
  have hp (j) : (⊤ : CollapseCohen.Algebra I) ≤ ProductMemberDefinitions.definitionValue (params j) := by
    cases j with
    | inl i => exact (hC i).trans (ProductHereditary.hereditary_le_definitionValue _)
    | inr b =>
      cases b
      · exact hc.trans (ProductHereditary.hereditary_le_definitionValue _)
      · exact hF.trans (ProductHereditary.hereditary_le_definitionValue _)
  have hcov : ∀ σ : CollapseCohen.Algebra I ≃o CollapseCohen.Algebra I,
      (∀ j : Fin 5 ⊕ Bool, (⊤ : CollapseCohen.Algebra I) ≤ mapName σ (params j) =ᴮ params j) →
      ∀ r H : bSet (CollapseCohen.Algebra I), query C F p cutoff agree n (mapName σ r) (mapName σ H) =
        σ (query C F p cutoff agree n r H) := by
    intro σ hσ r H
    exact query_covariance σ C F p cutoff agree n
      ⟨hσ (.inl 0), hσ (.inl 1), hσ (.inl 2), hσ (.inl 3), hσ (.inl 4)⟩
      (hσ (.inr true)) (hσ (.inr false)) r H
  exact ProductSupportedGraphs.hereditary_graph_of_countable_parameters_top (I := I) (J := Fin 5 ⊕ Bool)
    (bv_powerset (omega : bSet (CollapseCohen.Algebra I))) A
    (ProductUniformizationBelow.hereditary_reals (I := I)) hA params hp
    (query C F p cutoff agree n) hcov

end Scotts.Cohen.ProductHereditaryBoundRelation
end Mod_Scotts_Cohen_ProductHereditaryBoundRelation

section Mod_Scotts_Cohen_ProductHereditaryGraphTotalization
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Actual product graphs completed by a hereditary default. Heredity,
range bounds, and null error estimates retain their arbitrary condition. -/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Cohen.ProductHereditaryGraphTotalization

set_option backward.isDefEq.respectTransparency false

open Scotts.Forcing GraphTotalization

variable {I : Type}

local instance productHereditaryGraphTotalizationTopology :
    TopologicalSpace (CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals) :=
  Flypitch.collapseSpace CollapseCohen.GroundOmegaOne CollapseCohen.GroundReals

theorem missing_hereditary (F : bSet (CollapseCohen.Algebra I))
    {Γ : CollapseCohen.Algebra I} (hF : Γ ≤ ProductHereditary.hereditary F) :
    Γ ≤ ProductHereditary.hereditary (missing F) := by
  apply ProductSupportedComprehension.hereditary_comprehend_of_countable_parameters
    (fun _ : Unit => F) (bv_powerset omega) (fun r => (domainValue F r)ᶜ)
    (B_ext_neg (h := domainValue_ext F))
    (le_top.trans ProductUniformizationBelow.hereditary_reals)
    (fun _ => hF.trans (ProductHereditary.hereditary_le_definitionValue F))
  intro σ _ _ hf r
  have hext : B_ext (fun G : bSet (CollapseCohen.Algebra I) =>
      (domainValue G (mapName σ.val r))ᶜ) :=
    B_ext_neg (h := B_ext_iSup (h := fun _ => B_ext_mem_right))
  have h := ArithmeticCheckSets.restricted_extensional hext (hf ())
  change Γ ⊓ (domainValue (mapName σ.val F) (mapName σ.val r))ᶜ =
    Γ ⊓ (domainValue F (mapName σ.val r))ᶜ at h
  rw [domainValue_mapName, ← map_compl'] at h
  exact h.symm

noncomputable def totalize (F a₀ : bSet (CollapseCohen.Algebra I)) :
    bSet (CollapseCohen.Algebra I) := GraphTotalization.graph F a₀

theorem totalize_hereditary (F a₀ : bSet (CollapseCohen.Algebra I))
    {Γ : CollapseCohen.Algebra I}
    (hF : Γ ≤ ProductHereditary.hereditary F)
    (ha₀ : Γ ≤ ProductHereditary.hereditary a₀) :
    Γ ≤ ProductHereditary.hereditary (totalize F a₀) := by
  have h0 : Γ ≤ ProductHereditary.hereditary (∅ : bSet (CollapseCohen.Algebra I)) :=
    le_top.trans ProductUniformizationBelow.hereditary_empty
  have hd : Γ ≤ ProductHereditary.hereditary
      (prod (missing F) (bSet.insert1 a₀ ∅)) :=
    ProductHereditarySeparation.hereditary_prod _ _ (missing_hereditary F hF)
      (ProductCountableDefinability.hereditary_insert1 _ _ ha₀ h0)
  apply le_trans _ (ProductHereditarySeparation.hereditary_union _)
  exact ProductCountableDefinability.hereditary_insert1 _ _ hF
    (ProductCountableDefinability.hereditary_insert1 _ _ hd h0)

theorem totalize_functional (F a₀ : bSet (CollapseCohen.Algebra I))
    (hf : (⊤ : CollapseCohen.Algebra I) ≤ is_func F) :
    (⊤ : CollapseCohen.Algebra I) ≤ is_func (totalize F a₀) :=
  GraphTotalization.functional F a₀ hf

theorem totalize_real_total (F a₀ r : bSet (CollapseCohen.Algebra I)) :
    r ⊆ᴮ omega ≤ ⨆ y : bSet (CollapseCohen.Algebra I), pair r y ∈ᴮ totalize F a₀ :=
  GraphTotalization.total_on_reals F a₀ r

theorem totalize_preserves_pair (F a₀ r y : bSet (CollapseCohen.Algebra I)) :
    pair r y ∈ᴮ F ≤ pair r y ∈ᴮ totalize F a₀ :=
  GraphTotalization.original_pair F a₀ r y

theorem totalize_pair_on_domain (F a₀ r y : bSet (CollapseCohen.Algebra I)) :
    domainValue F r ⊓ (pair r y ∈ᴮ totalize F a₀) = pair r y ∈ᴮ F :=
  GraphTotalization.pair_mem_on_domain F a₀ r y

theorem totalize_outputs_in (F a₀ Y : bSet (CollapseCohen.Algebra I))
    {Γ : CollapseCohen.Algebra I}
    (hF : ∀ r y : bSet (CollapseCohen.Algebra I), Γ ⊓ (pair r y ∈ᴮ F) ≤ y ∈ᴮ Y)
    (ha₀ : Γ ≤ a₀ ∈ᴮ Y) (r y : bSet (CollapseCohen.Algebra I)) :
    Γ ⊓ (pair r y ∈ᴮ totalize F a₀) ≤ y ∈ᴮ Y :=
  GraphTotalization.outputs_in F a₀ Y hF ha₀ r y

theorem totalize_disagreement_null (F a₀ : bSet (CollapseCohen.Algebra I))
    {Γ : CollapseCohen.Algebra I}
    (hconull : Γ ≤ ProductCategoryIdeal.nullValue (I := I)
      (X := CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals)
      (fun r => (domainValue F r)ᶜ)) :
    Γ ≤ ProductCategoryIdeal.nullValue (I := I)
      (X := CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals)
      (fun r => ⨆ y : bSet (CollapseCohen.Algebra I),
        (pair r y ∈ᴮ totalize F a₀) ⊓ (pair r y ∈ᴮ F)ᶜ) :=
  hconull.trans (ProductCategoryIdeal.nullValue_antitone
    (fun r => iSup_le (fun y => GraphTotalization.new_pair_le_missing F a₀ r y)))

theorem totalize_query_disagreement_null (F a₀ : bSet (CollapseCohen.Algebra I))
    (P : bSet (CollapseCohen.Algebra I) → bSet (CollapseCohen.Algebra I) → CollapseCohen.Algebra I)
    {Γ : CollapseCohen.Algebra I}
    (hconull : Γ ≤ ProductCategoryIdeal.nullValue (I := I)
      (X := CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals)
      (fun r => (domainValue F r)ᶜ)) :
    Γ ≤ ProductCategoryIdeal.nullValue (I := I)
      (X := CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals)
      (fun r => (_root_.biimp
        (⨆ y : bSet (CollapseCohen.Algebra I), (pair r y ∈ᴮ totalize F a₀) ⊓ P r y)
        (⨆ y : bSet (CollapseCohen.Algebra I), (pair r y ∈ᴮ F) ⊓ P r y))ᶜ) :=
  hconull.trans (ProductCategoryIdeal.nullValue_antitone (fun r =>
    compl_le_compl (GraphTotalization.query_agreement_on_domain F a₀ r (P r))))

/-- Any locally null exceptional output predicate remains null after adding
the default, provided the original graph has locally conull domain. -/
theorem totalize_bad_query_null (F a₀ : bSet (CollapseCohen.Algebra I))
    (P : bSet (CollapseCohen.Algebra I) → bSet (CollapseCohen.Algebra I) → CollapseCohen.Algebra I)
    {Γ : CollapseCohen.Algebra I}
    (hconull : Γ ≤ ProductCategoryIdeal.nullValue (I := I)
      (X := CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals)
      (fun r => (domainValue F r)ᶜ))
    (hbad : Γ ≤ ProductCategoryIdeal.nullValue (I := I)
      (X := CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals)
      (fun r => ⨆ y : bSet (CollapseCohen.Algebra I), (pair r y ∈ᴮ F) ⊓ P r y)) :
    Γ ≤ ProductCategoryIdeal.nullValue (I := I)
      (X := CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals)
      (fun r => ⨆ y : bSet (CollapseCohen.Algebra I),
        (pair r y ∈ᴮ totalize F a₀) ⊓ P r y) := by
  apply (le_inf le_rfl (le_inf hconull hbad)).trans
  apply ProductCategoryIdeal.nullValue_of_cover Flypitch.principalOpens_denseOmegaClosed
  intro r
  apply inf_le_right.trans
  apply iSup_le
  intro y
  rw [totalize, GraphTotalization.pair_mem_graph, inf_sup_right]
  apply sup_le
  · exact (le_iSup (fun z : bSet (CollapseCohen.Algebra I) =>
      (pair r z ∈ᴮ F) ⊓ P r z) y).trans le_sup_right
  · exact (inf_le_left.trans (inf_le_left.trans inf_le_right)).trans le_sup_left

end Scotts.Cohen.ProductHereditaryGraphTotalization
end Mod_Scotts_Cohen_ProductHereditaryGraphTotalization

section Mod_Scotts_Cohen_ProductHereditaryRealCodingRelation
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! The actual hereditary relation assigning arithmetic codes to reals in
 the product model. Guarded arithmetic truth and countable parameter closure
 establish hereditary membership before conull uniformization is used. -/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Cohen.ProductHereditaryRealCodingRelation

set_option backward.isDefEq.respectTransparency false

open Scotts.Forcing BooleanArithmeticTruth BooleanArithmeticGuardedCovariance
open ProductODPresentations BooleanBitAt ArithmeticOperations

variable {I : Type}

noncomputable def guard (C : Code (CollapseCohen.Algebra I)) (e : ℕ → bSet (CollapseCohen.Algebra I))
    (r a : bSet (CollapseCohen.Algebra I)) : CollapseCohen.Algebra I :=
  ⨅ n : ℕ, _root_.biimp (numeral n ∈ᴮ r)
    (guardedTruth C Scotts.Arithmetic.PowerTwoPositions.bitAtTree ![a, e n])

theorem guarded_bit_ext (C : Code (CollapseCohen.Algebra I)) (t : bSet (CollapseCohen.Algebra I)) :
    B_ext (fun a => guardedTruth C Scotts.Arithmetic.PowerTwoPositions.bitAtTree ![a, t]) := by
  intro a b
  exact (guardedTruth_congr C _ ![a, t] ![b, t] (Γ := a =ᴮ b)
    (by intro i; fin_cases i; exact le_rfl; exact bv_refl)).le.trans inf_le_right

theorem guard_ext_left (C : Code (CollapseCohen.Algebra I)) (e : ℕ → bSet (CollapseCohen.Algebra I))
    (a : bSet (CollapseCohen.Algebra I)) : B_ext (fun r => guard C e r a) := by
  apply B_ext_iInf; intro n
  exact B_ext_inf (B_ext_imp (h₁ := B_ext_mem_right) (h₂ := B_ext_const))
    (B_ext_imp (h₁ := B_ext_const) (h₂ := B_ext_mem_right))

theorem guard_ext_right (C : Code (CollapseCohen.Algebra I)) (e : ℕ → bSet (CollapseCohen.Algebra I))
    (r : bSet (CollapseCohen.Algebra I)) : B_ext (guard C e r) := by
  apply B_ext_iInf; intro n
  exact B_ext_inf (B_ext_imp (h₁ := B_ext_const) (h₂ := guarded_bit_ext C (e n)))
    (B_ext_imp (h₁ := guarded_bit_ext C (e n)) (h₂ := B_ext_const))

noncomputable def relation (C : Code (CollapseCohen.Algebra I)) (e : ℕ → bSet (CollapseCohen.Algebra I)) :
    bSet (CollapseCohen.Algebra I) := BooleanRelations.graph (bv_powerset omega) C.domain (guard C e)

theorem pair_mem_relation (C : Code (CollapseCohen.Algebra I)) (e : ℕ → bSet (CollapseCohen.Algebra I))
    (r a : bSet (CollapseCohen.Algebra I)) :
    pair r a ∈ᴮ relation C e = ((r ⊆ᴮ omega) ⊓ (a ∈ᴮ C.domain)) ⊓ guard C e r a := by
  rw [relation, BooleanRelations.pair_mem_graph _ _ _ (guard_ext_left C e) (guard_ext_right C e)]
  congr 2
  exact le_antisymm (bv_powerset_spec.mpr le_rfl) (bv_powerset_spec.mp le_rfl)

theorem guard_covariance (σ : CollapseCohen.Algebra I ≃o CollapseCohen.Algebra I) (C : Code (CollapseCohen.Algebra I))
    (e : ℕ → bSet (CollapseCohen.Algebra I))
    (hC : BooleanArithmeticCodeCongruence.EqualFields ⊤ (BooleanArithmeticAutomorphisms.mapCode σ C) C)
    (he : ∀ n, (⊤ : CollapseCohen.Algebra I) ≤ mapName σ (e n) =ᴮ e n)
    (r a : bSet (CollapseCohen.Algebra I)) :
    guard C e (mapName σ r) (mapName σ a) = σ (guard C e r a) := by
  unfold guard
  rw [map_iInf]
  apply iInf_congr; intro n
  have hb := guardedTruth_fixed_covariance σ C Scotts.Arithmetic.PowerTwoPositions.bitAtTree
    ![a, e n] ![mapName σ a, e n] hC
    (by intro i; fin_cases i; exact bv_refl; exact he n)
  have hm : numeral n ∈ᴮ mapName σ r = σ (numeral n ∈ᴮ r) := by
    rw [← mapName_mem, numeral, mapName_check]
  rw [hb, hm]
  simp only [_root_.biimp, map_inf, map_imp]

theorem graphPredicate_covariance (σ : CollapseCohen.Algebra I ≃o CollapseCohen.Algebra I) (C : Code (CollapseCohen.Algebra I))
    (e : ℕ → bSet (CollapseCohen.Algebra I))
    (hC : BooleanArithmeticCodeCongruence.EqualFields ⊤ (BooleanArithmeticAutomorphisms.mapCode σ C) C)
    (he : ∀ n, (⊤ : CollapseCohen.Algebra I) ≤ mapName σ (e n) =ᴮ e n)
    (z : bSet (CollapseCohen.Algebra I)) :
    BooleanRelations.graphPredicate (guard C e) (mapName σ z) =
      σ (BooleanRelations.graphPredicate (guard C e) z) := by
  unfold BooleanRelations.graphPredicate
  rw [← (nameEquiv σ).iSup_comp, map_iSup]
  apply iSup_congr; intro r
  rw [← (nameEquiv σ).iSup_comp, map_iSup]
  apply iSup_congr; intro a
  change (mapName σ z =ᴮ pair (mapName σ r) (mapName σ a)) ⊓
    guard C e (mapName σ r) (mapName σ a) = _
  rw [← Expanded.mapName_pair, mapName_bv_eq, guard_covariance σ C e hC he, map_inf]

theorem relation_hereditary (C : Code (CollapseCohen.Algebra I)) (e : ℕ → bSet (CollapseCohen.Algebra I))
    (hC : ∀ i, (⊤ : CollapseCohen.Algebra I) ≤ ProductHereditary.hereditary (fields C i))
    (he : ∀ n, (⊤ : CollapseCohen.Algebra I) ≤ ProductHereditary.hereditary (e n)) :
    (⊤ : CollapseCohen.Algebra I) ≤ ProductHereditary.hereditary (relation C e) := by
  let A := prod (bv_powerset omega) C.domain
  have hA : (⊤ : CollapseCohen.Algebra I) ≤ ProductHereditary.hereditary A :=
    ProductHereditarySeparation.hereditary_prod _ _ ProductUniformizationBelow.hereditary_reals (hC 0)
  let params : Fin 5 ⊕ ℕ → bSet (CollapseCohen.Algebra I) := Sum.elim (fields C) e
  have hp : ∀ i, (⊤ : CollapseCohen.Algebra I) ≤ ProductMemberDefinitions.definitionValue (params i) := by
    intro i
    rcases i with j | n
    · exact (hC j).trans (ProductHereditary.hereditary_le_definitionValue _)
    · exact (he n).trans (ProductHereditary.hereditary_le_definitionValue _)
  apply ProductSupportedComprehension.hereditary_comprehend_of_countable_parameters
    params A (BooleanRelations.graphPredicate (guard C e)) (BooleanRelations.graphPredicate_ext _) hA hp
  intro σ _ _ hf z
  exact congrArg (⊤ ⊓ ·) (graphPredicate_covariance σ.val C e
    ⟨hf (.inl 0), hf (.inl 1), hf (.inl 2), hf (.inl 3), hf (.inl 4)⟩
    (fun n => hf (.inr n)) z)

theorem guard_bit_eq {C : Code (CollapseCohen.Algebra I)} {e d : ℕ → bSet (CollapseCohen.Algebra I)}
    {Γ : CollapseCohen.Algebra I} (he : ∀ n, Γ ≤ e n =ᴮ d n)
    (hd : ∀ n, Γ ≤ d n ∈ᴮ C.domain) {a : bSet (CollapseCohen.Algebra I)}
    (ha : Γ ≤ a ∈ᴮ C.domain) (n : ℕ) :
    Γ ⊓ guardedTruth C Scotts.Arithmetic.PowerTwoPositions.bitAtTree ![a, e n] =
      Γ ⊓ bit C a (d n) := by
  have hem : Γ ≤ e n ∈ᴮ C.domain := subst_congr_mem_left' (bv_symm (he n)) (hd n)
  exact (guardedTruth_eq_below C _ ![a, e n]
    (by intro i; fin_cases i; exact ha; exact hem)).trans
      (BooleanArithmeticCongruence.formula_congr C _ ![a, e n] ![a, d n]
        (by intro i; fin_cases i; exact bv_refl; exact he n))

theorem coding_of_pair {C : Code (CollapseCohen.Algebra I)} {e d : ℕ → bSet (CollapseCohen.Algebra I)}
    {Γ : CollapseCohen.Algebra I} (he : ∀ n, Γ ≤ e n =ᴮ d n)
    (hd : ∀ n, Γ ≤ d n ∈ᴮ C.domain) (r a : bSet (CollapseCohen.Algebra I)) :
    ∀ n, Γ ⊓ (pair r a ∈ᴮ relation C e) ≤
      _root_.biimp (numeral n ∈ᴮ r) (bit C a (d n)) := by
  intro n
  let Δ := Γ ⊓ (pair r a ∈ᴮ relation C e)
  have hm : Δ ≤ a ∈ᴮ C.domain := by
    change Γ ⊓ (pair r a ∈ᴮ relation C e) ≤ _
    rw [pair_mem_relation]
    exact inf_le_right.trans (inf_le_left.trans inf_le_right)
  have hc : Δ ≤ _root_.biimp (numeral n ∈ᴮ r)
      (guardedTruth C Scotts.Arithmetic.PowerTwoPositions.bitAtTree ![a, e n]) := by
    change Γ ⊓ (pair r a ∈ᴮ relation C e) ≤ _
    rw [pair_mem_relation]
    exact inf_le_right.trans (inf_le_right.trans (iInf_le _ n))
  apply ArithmeticCheckSets.biimp_of_restricted
  exact (ArithmeticTermSoundness.restricted_of_biimp hc).trans
    (guard_bit_eq (fun n => inf_le_left.trans (he n))
      (fun n => inf_le_left.trans (hd n)) hm n)

theorem pair_mem_of_bits {C : Code (CollapseCohen.Algebra I)} {e d : ℕ → bSet (CollapseCohen.Algebra I)}
    {Γ : CollapseCohen.Algebra I} (he : ∀ n, Γ ≤ e n =ᴮ d n)
    (hd : ∀ n, Γ ≤ d n ∈ᴮ C.domain) {r a : bSet (CollapseCohen.Algebra I)}
    (hr : Γ ≤ r ⊆ᴮ omega) (ha : Γ ≤ a ∈ᴮ C.domain)
    (hb : ∀ n, Γ ⊓ bit C a (d n) = Γ ⊓ (numeral n ∈ᴮ r)) :
    Γ ≤ pair r a ∈ᴮ relation C e := by
  rw [pair_mem_relation]
  refine le_inf (le_inf hr ha) ?_
  apply le_iInf; intro n
  apply ArithmeticCheckSets.biimp_of_restricted
  exact (hb n).symm.trans (guard_bit_eq he hd ha n).symm


end Scotts.Cohen.ProductHereditaryRealCodingRelation
end Mod_Scotts_Cohen_ProductHereditaryRealCodingRelation

section Mod_Scotts_Cohen_ProductHereditaryCodeCarrier
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# The hereditary whole-code carrier in the collapse-Cohen product

An arbitrary-rank supported-definable set with supported-definable members
has an actual internal bijection onto a hereditary carrier of whole code
fibers. The ambient powerset used as a bound need only be definable. The
construction does not choose a preferred code or assume a hereditary
powerset axiom, ambient CH, or positivity of the original condition.
-/

open Fol bSet Lattice
open scoped Flypitch

namespace Scotts.Cohen.ProductDefinitionCodes

set_option backward.isDefEq.respectTransparency false

open Scotts.Forcing GroundStructure ProductHereditary ProductHereditaryCodeCatalogue
open ProductHereditarySeparation

variable {I : Type}

theorem fiber_subset (B x : bSet (CollapseCohen.Algebra I)) :
    (⊤ : CollapseCohen.Algebra I) ≤ fiber B x ⊆ᴮ B :=
  @comprehend_subset (CollapseCohen.Algebra I) _
    (GroundStructure.definitionValue decodingFormula
      (.cons x (.cons (ProductSupportFilterCodes.leftGeneric I) .nil))) B ⊤

theorem fiber_congr (B : bSet (CollapseCohen.Algebra I)) : B_congr (fiber B) := by
  intro x y Γ he
  apply mem_ext
  · apply le_iInf; intro q; rw [← _root_.deduction, mem_fiber, mem_fiber]
    exact le_inf (inf_le_right.trans inf_le_left)
      ((le_inf (inf_le_left.trans he) (inf_le_right.trans inf_le_right)).trans
        (decodes_object_ext _ q x y))
  · apply le_iInf; intro q; rw [← _root_.deduction, mem_fiber, mem_fiber]
    exact le_inf (inf_le_right.trans inf_le_left)
      ((le_inf (bv_symm (inf_le_left.trans he)) (inf_le_right.trans inf_le_right)).trans
        (decodes_object_ext _ q y x))

/-- Context: fiber, original carrier, catalogue, fixed left parameter. -/
def carrierFormula : bounded_formula language 4 :=
  bd_ex (bd_and (memFormula (bd_var 0) (bd_var 2))
    (NativeRenaming.formula (Scotts.Cohen.separationFormula decodingFormula) ![1, 3, 0, 4]))

noncomputable def carrierPredicate (A B y : bSet (CollapseCohen.Algebra I)) : CollapseCohen.Algebra I :=
  ⨆ x : bSet (CollapseCohen.Algebra I), (x ∈ᴮ A) ⊓ (y =ᴮ fiber B x)

theorem carrierFormula_realize (A B y : bSet (CollapseCohen.Algebra I)) :
    realize carrierFormula
      (.cons y (.cons A (.cons B (.cons (ProductSupportFilterCodes.leftGeneric I) .nil)))) =
      carrierPredicate A B y := by
  unfold carrierFormula realize carrierPredicate
  erw [boolean_realize_bounded_formula_ex]
  apply iSup_congr; intro x
  erw [boolean_realize_bounded_formula_and]
  have h := NativeRenaming.formula_realize (S := model (CollapseCohen.Algebra I))
    (Scotts.Cohen.separationFormula decodingFormula) ![1, 3, 0, 4]
    (.cons x (.cons y (.cons A (.cons B (.cons (ProductSupportFilterCodes.leftGeneric I) .nil)))))
    (.cons y (.cons B (.cons x (.cons (ProductSupportFilterCodes.leftGeneric I) .nil)))) .nil
    (fun i => by fin_cases i <;> rfl)
  erw [h]
  exact congrArg ((x ∈ᴮ A) ⊓ ·) (ProductHereditarySeparation.separationFormula_realize
    decodingFormula (.cons x (.cons (ProductSupportFilterCodes.leftGeneric I) .nil)) B y)

noncomputable def carrier (A B : bSet (CollapseCohen.Algebra I)) : bSet (CollapseCohen.Algebra I) :=
  ProductHereditarySeparation.separate carrierFormula
    (.cons A (.cons B (.cons (ProductSupportFilterCodes.leftGeneric I) .nil))) (bv_powerset B)

theorem mem_carrier (A B y : bSet (CollapseCohen.Algebra I)) :
    y ∈ᴮ carrier A B = carrierPredicate A B y := by
  rw [carrier, ProductHereditarySeparation.separate_mem]
  change (y ∈ᴮ bv_powerset B) ⊓ realize carrierFormula
    (.cons y (.cons A (.cons B (.cons (ProductSupportFilterCodes.leftGeneric I) .nil)))) = _
  rw [carrierFormula_realize]
  apply inf_eq_right.mpr
  apply mem_powerset_iff.mpr
  apply iSup_le; intro x
  exact subset_trans' (subset_of_eq inf_le_right) (le_top.trans (fiber_subset B x))

theorem fiber_mem_carrier (A B x : bSet (CollapseCohen.Algebra I)) :
    x ∈ᴮ A ≤ fiber B x ∈ᴮ carrier A B := by
  rw [mem_carrier]
  exact le_iSup_of_le x (le_inf le_rfl bv_refl)

def powersetFormula : bounded_formula language 2 :=
  .bd_equal (.bd_var 0) (.bd_app (.bd_func .P) (.bd_var 1))

theorem powersetFormula_realize (y x : bSet (CollapseCohen.Algebra I)) :
    realize powersetFormula (.cons y (.cons x .nil)) = y =ᴮ bv_powerset x := rfl

theorem carrier_definable (A B : bSet (CollapseCohen.Algebra I)) {Γ : CollapseCohen.Algebra I}
    (hA : Γ ≤ ProductMemberDefinitions.definitionValue A)
    (hB : Γ ≤ ProductMemberDefinitions.definitionValue B) :
    Γ ≤ ProductMemberDefinitions.definitionValue (carrier A B) := by
  have hP : Γ ≤ ProductMemberDefinitions.definitionValue (bv_powerset B) := hB.trans
    (ProductHereditarySeparation.definitionValue_operation (I := I) powersetFormula
      (bv_powerset (𝔹 := CollapseCohen.Algebra I))
      (powersetFormula_realize (I := I)) B)
  apply ProductHereditarySeparation.definitionValue_of_uniqueDefinition (I := I)
    (Scotts.Cohen.separationFormula carrierFormula)
    (.cons (bv_powerset B) (.cons A (.cons B (.cons (ProductSupportFilterCodes.leftGeneric I) .nil))))
    (carrier A B) _ (le_top.trans (ProductHereditarySeparation.separate_unique carrierFormula
      (.cons A (.cons B (.cons (ProductSupportFilterCodes.leftGeneric I) .nil))) (bv_powerset B)))
  intro i
  fin_cases i
  · exact hP
  · exact hA
  · exact hB
  · exact le_top.trans (leftGeneric_definitionValue (I := I))

theorem carrier_hereditary (A B : bSet (CollapseCohen.Algebra I)) {Γ : CollapseCohen.Algebra I}
    (hA : Γ ≤ ProductMemberDefinitions.definitionValue A)
    (hB : Γ ≤ ProductMemberDefinitions.definitionValue B)
    (hm : Γ ≤ HereditaryPredicates.allValue ProductMemberDefinitions.definitionValue A) :
    Γ ≤ hereditary (carrier A B) := by
  apply hereditary_of_members (carrier A B) (carrier_definable A B hA hB)
  intro y
  rw [mem_carrier, carrierPredicate, inf_iSup_eq]
  apply iSup_le; intro x
  have hx : Γ ⊓ ((x ∈ᴮ A) ⊓ (y =ᴮ fiber B x)) ≤ ProductMemberDefinitions.definitionValue x :=
    HereditaryPredicates.allValue_member (inf_le_left.trans hm) (inf_le_right.trans inf_le_left)
  have hf : Γ ⊓ ((x ∈ᴮ A) ⊓ (y =ᴮ fiber B x)) ≤ hereditary (fiber B x) :=
    fiber_hereditary B x (inf_le_left.trans hB) hx
  exact (le_inf (bv_symm (inf_le_right.trans inf_le_right)) hf).trans
    (hereditary_ext (fiber B x) y)

theorem fiberRelation_ext_left (B y : bSet (CollapseCohen.Algebra I)) :
    B_ext (fun x => y =ᴮ fiber B x) :=
  B_ext_term (fun z => y =ᴮ z) (fiber B) B_ext_bv_eq_right (fiber_congr B)

noncomputable def carrierMap (A B : bSet (CollapseCohen.Algebra I)) : bSet (CollapseCohen.Algebra I) :=
  BooleanRelations.graph A (carrier A B) (fun x y => y =ᴮ fiber B x)

theorem pair_mem_carrierMap (A B x y : bSet (CollapseCohen.Algebra I)) :
    pair x y ∈ᴮ carrierMap A B =
      ((x ∈ᴮ A) ⊓ (y ∈ᴮ carrier A B)) ⊓ (y =ᴮ fiber B x) :=
  BooleanRelations.pair_mem_graph _ _ _ (fiberRelation_ext_left B)
    (fun _ => B_ext_bv_eq_left) x y

theorem carrierMap_function (A B : bSet (CollapseCohen.Algebra I)) :
    (⊤ : CollapseCohen.Algebra I) ≤ is_function A (carrier A B) (carrierMap A B) := by
  apply BooleanRelations.graph_is_function _ _ _ (fiberRelation_ext_left B)
    (fun _ => B_ext_bv_eq_left)
  · intro x
    apply le_iSup_of_le (fiber B x)
    exact le_inf (inf_le_right.trans (fiber_mem_carrier A B x)) bv_refl
  · intro x y z
    exact bv_trans (inf_le_right.trans inf_le_left) (bv_symm (inf_le_right.trans inf_le_right))

theorem carrierMap_surjective (A B : bSet (CollapseCohen.Algebra I)) :
    (⊤ : CollapseCohen.Algebra I) ≤ is_surj A (carrier A B) (carrierMap A B) := by
  apply le_iInf; intro y; rw [← _root_.deduction]
  have hy : (⊤ : CollapseCohen.Algebra I) ⊓ (y ∈ᴮ carrier A B) ≤ carrierPredicate A B y :=
    inf_le_right.trans_eq (mem_carrier A B y)
  apply (le_inf le_rfl hy).trans
  rw [carrierPredicate, inf_iSup_eq]
  apply iSup_le; intro x
  apply le_iSup_of_le x
  rw [pair_mem_carrierMap]
  exact le_inf (inf_le_right.trans inf_le_left)
    (le_inf (le_inf (inf_le_right.trans inf_le_left) (inf_le_left.trans inf_le_right))
      (inf_le_right.trans inf_le_right))

theorem carrierMap_injective (A B : bSet (CollapseCohen.Algebra I)) {Γ : CollapseCohen.Algebra I}
    (hc : Γ ≤ covers A B) : Γ ≤ is_inj (carrierMap A B) := by
  apply le_iInf; intro x
  apply le_iInf; intro x'
  apply le_iInf; intro y
  apply le_iInf; intro y'
  rw [← _root_.deduction, pair_mem_carrierMap, pair_mem_carrierMap]
  apply fiber_injective_on_coded B x x'
  · exact (le_inf (inf_le_left.trans (hc.trans (iInf_le _ x)))
      (inf_le_right.trans (inf_le_left.trans (inf_le_left.trans (inf_le_left.trans inf_le_left))))).trans
      bv_imp_elim
  · exact bv_trans (bv_symm (inf_le_right.trans (inf_le_left.trans (inf_le_left.trans inf_le_right))))
      (bv_trans (inf_le_right.trans inf_le_right)
        (inf_le_right.trans (inf_le_left.trans (inf_le_right.trans inf_le_right))))

theorem carrierMap_bijection (A B : bSet (CollapseCohen.Algebra I)) {Γ : CollapseCohen.Algebra I}
    (hc : Γ ≤ covers A B) :
    Γ ≤ is_injective_function A (carrier A B) (carrierMap A B) ⊓
      is_surj A (carrier A B) (carrierMap A B) :=
  le_inf (le_inf (le_top.trans (carrierMap_function A B)) (carrierMap_injective A B hc))
    (le_top.trans (carrierMap_surjective A B))

/-- An actual internal bijection onto a hereditary set, defined from whole
fibers. Neither the original elements nor the ambient graph are asserted H. -/
theorem exists_hereditary_copy (A : bSet (CollapseCohen.Algebra I)) {Γ : CollapseCohen.Algebra I}
    (hA : Γ ≤ ProductMemberDefinitions.definitionValue A)
    (hm : Γ ≤ HereditaryPredicates.allValue ProductMemberDefinitions.definitionValue A) :
    ∃ D f : bSet (CollapseCohen.Algebra I), Γ ≤ hereditary D ∧
      Γ ≤ is_injective_function A D f ⊓ is_surj A D f := by
  obtain ⟨B, hB, hc⟩ := exists_catalogue A hm
  exact ⟨carrier A B, carrierMap A B,
    carrier_hereditary A B hA (hB.trans (hereditary_le_definitionValue B)) hm,
    carrierMap_bijection A B hc⟩

end Scotts.Cohen.ProductDefinitionCodes
end Mod_Scotts_Cohen_ProductHereditaryCodeCarrier

section Mod_Scotts_Cohen_ProductUniformizationConullDomain
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Product uniformization for an actual hereditary relation whose restricted
domain is merely conull. Errors are bounded pointwise by that missing domain,
and the final range and nullity assertions retain the original condition. -/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Cohen.ProductUniformizationConullDomain

set_option backward.isDefEq.respectTransparency false

open Scotts.Forcing BooleanRelations ProductHereditaryGraphTotalization

variable {I : Type}

local instance productUniformizationConullDomainTopology :
    TopologicalSpace (CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals) :=
  Flypitch.collapseSpace CollapseCohen.GroundOmegaOne CollapseCohen.GroundReals

noncomputable def restrictOutputs (Y R : bSet (CollapseCohen.Algebra I)) :
    bSet (CollapseCohen.Algebra I) :=
  comprehend (graphPredicate (fun _ y => y ∈ᴮ Y)) R

theorem pair_mem_restrictOutputs (Y R r y : bSet (CollapseCohen.Algebra I)) :
    pair r y ∈ᴮ restrictOutputs Y R = (pair r y ∈ᴮ R) ⊓ (y ∈ᴮ Y) := by
  rw [restrictOutputs, mem_comprehend_eq _ (graphPredicate_ext _)]
  rw [graphPredicate_pair (fun _ y => y ∈ᴮ Y) (fun _ => B_ext_const) (fun _ => B_ext_mem_left)]

theorem domain_restrictOutputs (Y R r : bSet (CollapseCohen.Algebra I)) :
    GraphTotalization.domainValue (restrictOutputs Y R) r =
      ⨆ y : bSet (CollapseCohen.Algebra I), (y ∈ᴮ Y) ⊓ (pair r y ∈ᴮ R) := by
  unfold GraphTotalization.domainValue
  simp only [pair_mem_restrictOutputs, inf_comm]

theorem restrictOutputs_hereditary (Y R : bSet (CollapseCohen.Algebra I))
    {Γ : CollapseCohen.Algebra I}
    (hY : Γ ≤ ProductHereditary.hereditary Y) (hR : Γ ≤ ProductHereditary.hereditary R) :
    Γ ≤ ProductHereditary.hereditary (restrictOutputs Y R) := by
  apply ProductSupportedComprehension.hereditary_comprehend_of_countable_parameters
    (fun _ : Unit => Y) R (graphPredicate (fun _ y => y ∈ᴮ Y)) (graphPredicate_ext _) hR
    (fun _ => hY.trans (ProductHereditary.hereditary_le_definitionValue Y))
  intro σ _ _ hf z
  unfold graphPredicate
  rw [← (nameEquiv σ.val).iSup_comp, map_iSup, inf_iSup_eq, inf_iSup_eq]
  apply iSup_congr
  intro x
  rw [← (nameEquiv σ.val).iSup_comp, map_iSup, inf_iSup_eq, inf_iSup_eq]
  apply iSup_congr
  intro y
  change Γ ⊓ ((mapName σ.val z =ᴮ pair (mapName σ.val x) (mapName σ.val y)) ⊓
    (mapName σ.val y ∈ᴮ Y)) = _
  rw [← Expanded.mapName_pair, mapName_bv_eq, map_inf]
  apply ArithmeticTermSoundness.restricted_and rfl
  have h := ArithmeticCheckSets.restricted_extensional
    (B_ext_mem_right (x := mapName σ.val y)) (hf ())
  rw [mapName_mem] at h
  exact h.symm

theorem completed_bad_pair (Y R a₀ r y : bSet (CollapseCohen.Algebra I)) :
    (pair r y ∈ᴮ totalize (restrictOutputs Y R) a₀) ⊓ (pair r y ∈ᴮ R)ᶜ ≤
      (⨆ z : bSet (CollapseCohen.Algebra I), (z ∈ᴮ Y) ⊓ (pair r z ∈ᴮ R))ᶜ := by
  rw [← domain_restrictOutputs]
  apply le_trans _ (GraphTotalization.new_pair_le_missing (restrictOutputs Y R) a₀ r y)
  apply inf_le_inf_left
  apply compl_le_compl
  rw [pair_mem_restrictOutputs]
  exact inf_le_left

/-- The error estimate is pointwise and does not assume any nullity yet. -/
theorem exists_approximate_uniformization [Uncountable I]
    (Y R a₀ : bSet (CollapseCohen.Algebra I))
    (hY : (⊤ : CollapseCohen.Algebra I) ≤ ProductHereditary.hereditary Y)
    (hR : (⊤ : CollapseCohen.Algebra I) ≤ ProductHereditary.hereditary R)
    (ha₀ : (⊤ : CollapseCohen.Algebra I) ≤ ProductHereditary.hereditary a₀) :
    ∃ F : bSet (CollapseCohen.Algebra I),
      (⊤ : CollapseCohen.Algebra I) ≤ ProductHereditary.hereditary F ∧
      (⊤ : CollapseCohen.Algebra I) ≤ is_func F ∧
      ProductCategoryIdeal.nullValue (I := I)
        (X := CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals)
        (fun r => (⨆ y : bSet (CollapseCohen.Algebra I), pair r y ∈ᴮ F)ᶜ) = ⊤ ∧
      (∀ r y : bSet (CollapseCohen.Algebra I), pair r y ∈ᴮ F ≤ y ∈ᴮ bSet.insert1 a₀ Y) ∧
      ∀ r : bSet (CollapseCohen.Algebra I),
        (⨆ y : bSet (CollapseCohen.Algebra I), (pair r y ∈ᴮ F) ⊓ (pair r y ∈ᴮ R)ᶜ) ≤
          (⨆ y : bSet (CollapseCohen.Algebra I), (y ∈ᴮ Y) ⊓ (pair r y ∈ᴮ R))ᶜ := by
  let B := bSet.insert1 a₀ Y
  have hB : (⊤ : CollapseCohen.Algebra I) ≤ ProductHereditary.hereditary B :=
    ProductCountableDefinability.hereditary_insert1 _ _ ha₀ hY
  let T := totalize (restrictOutputs Y R) a₀
  have hT : (⊤ : CollapseCohen.Algebra I) ≤ ProductHereditary.hereditary T :=
    totalize_hereditary _ _ (restrictOutputs_hereditary Y R hY hR) ha₀
  have hout (r y : bSet (CollapseCohen.Algebra I)) : pair r y ∈ᴮ T ≤ y ∈ᴮ B := by
    have h := totalize_outputs_in (restrictOutputs Y R) a₀ B (Γ := ⊤)
      (fun r y => by
        rw [top_inf_eq, pair_mem_restrictOutputs]
        change _ ≤ y ∈ᴮ bSet.insert1 a₀ Y
        erw [mem_insert1]
        exact inf_le_right.trans le_sup_right)
      (by
        change (⊤ : CollapseCohen.Algebra I) ≤ a₀ ∈ᴮ bSet.insert1 a₀ Y
        erw [mem_insert1]
        exact bv_refl.trans le_sup_left) r y
    simpa only [top_inf_eq] using h
  have ht : (⊤ : CollapseCohen.Algebra I) ≤
      ⨅ r : bSet (CollapseCohen.Algebra I), imp (r ⊆ᴮ omega)
        (⨆ y : bSet (CollapseCohen.Algebra I), (y ∈ᴮ B) ⊓ (pair r y ∈ᴮ T)) := by
    apply le_iInf
    intro r
    rw [← deduction, top_inf_eq]
    apply (totalize_real_total (restrictOutputs Y R) a₀ r).trans
    apply iSup_mono
    intro y
    exact le_inf (hout r y) le_rfl
  obtain ⟨F, hFH, hF, hsub, hnull⟩ :=
    ProductUniformizationBelow.exists_conull_uniformization_below B T ⊤ hB hT ht
  have hp (r y : bSet (CollapseCohen.Algebra I)) : pair r y ∈ᴮ F ≤ pair r y ∈ᴮ T :=
    mem_of_mem_subset (le_top.trans hsub) le_rfl
  refine ⟨F, hFH, hF, hnull, fun r y => (hp r y).trans (hout r y), fun r => ?_⟩
  apply iSup_le
  intro y
  exact (inf_le_inf_right _ (hp r y)).trans (completed_bad_pair Y R a₀ r y)

/-- A conull-domain relation admits a global hereditary conull graph whose
range stays in the requested target and whose errors are null below `Γ`. -/
theorem exists_conull_domain_uniformization [Uncountable I]
    (Y R a₀ : bSet (CollapseCohen.Algebra I))
    (hY : (⊤ : CollapseCohen.Algebra I) ≤ ProductHereditary.hereditary Y)
    (hR : (⊤ : CollapseCohen.Algebra I) ≤ ProductHereditary.hereditary R)
    (haH : (⊤ : CollapseCohen.Algebra I) ≤ ProductHereditary.hereditary a₀)
    {Γ : CollapseCohen.Algebra I} (ha₀ : Γ ≤ a₀ ∈ᴮ Y)
    (hconull : Γ ≤ ProductCategoryIdeal.nullValue (I := I)
      (X := CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals) (fun r =>
        (⨆ y : bSet (CollapseCohen.Algebra I), (y ∈ᴮ Y) ⊓ (pair r y ∈ᴮ R))ᶜ)) :
    ∃ F : bSet (CollapseCohen.Algebra I),
      (⊤ : CollapseCohen.Algebra I) ≤ ProductHereditary.hereditary F ∧
      (⊤ : CollapseCohen.Algebra I) ≤ is_func F ∧
      ProductCategoryIdeal.nullValue (I := I)
        (X := CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals)
        (fun r => (⨆ y : bSet (CollapseCohen.Algebra I), pair r y ∈ᴮ F)ᶜ) = ⊤ ∧
      (∀ r y : bSet (CollapseCohen.Algebra I), Γ ⊓ (pair r y ∈ᴮ F) ≤ y ∈ᴮ Y) ∧
      Γ ≤ ProductCategoryIdeal.nullValue (I := I)
        (X := CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals)
        (fun r => ⨆ y : bSet (CollapseCohen.Algebra I),
          (pair r y ∈ᴮ F) ⊓ (pair r y ∈ᴮ R)ᶜ) := by
  obtain ⟨F, hFH, hF, hnull, hout, hbad⟩ := exists_approximate_uniformization Y R a₀ hY hR haH
  refine ⟨F, hFH, hF, hnull, ?_, hconull.trans (ProductCategoryIdeal.nullValue_antitone hbad)⟩
  intro r y
  apply (inf_le_inf_left Γ (hout r y)).trans
  erw [mem_insert1]
  rw [inf_sup_left]
  apply sup_le _ inf_le_right
  exact subst_congr_mem_left' (bv_symm inf_le_right) (inf_le_left.trans ha₀)

/-- Completing the selected graph gives a globally hereditary function on
all real names, with its range and null error estimate on the unchanged `Γ`. -/
theorem exists_total_conull_domain_uniformization [Uncountable I]
    (Y R a₀ : bSet (CollapseCohen.Algebra I))
    (hY : (⊤ : CollapseCohen.Algebra I) ≤ ProductHereditary.hereditary Y)
    (hR : (⊤ : CollapseCohen.Algebra I) ≤ ProductHereditary.hereditary R)
    (haH : (⊤ : CollapseCohen.Algebra I) ≤ ProductHereditary.hereditary a₀)
    {Γ : CollapseCohen.Algebra I} (ha₀ : Γ ≤ a₀ ∈ᴮ Y)
    (hconull : Γ ≤ ProductCategoryIdeal.nullValue (I := I)
      (X := CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals) (fun r =>
        (⨆ y : bSet (CollapseCohen.Algebra I), (y ∈ᴮ Y) ⊓ (pair r y ∈ᴮ R))ᶜ)) :
    ∃ F : bSet (CollapseCohen.Algebra I),
      (⊤ : CollapseCohen.Algebra I) ≤ ProductHereditary.hereditary F ∧
      (⊤ : CollapseCohen.Algebra I) ≤ is_func F ∧
      (∀ r : bSet (CollapseCohen.Algebra I), r ⊆ᴮ omega ≤
        ⨆ y : bSet (CollapseCohen.Algebra I), pair r y ∈ᴮ F) ∧
      (∀ r y : bSet (CollapseCohen.Algebra I), Γ ⊓ (pair r y ∈ᴮ F) ≤ y ∈ᴮ Y) ∧
      Γ ≤ ProductCategoryIdeal.nullValue (I := I)
        (X := CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals)
        (fun r => ⨆ y : bSet (CollapseCohen.Algebra I),
          (pair r y ∈ᴮ F) ⊓ (pair r y ∈ᴮ R)ᶜ) := by
  obtain ⟨F, hFH, hF, hnull, hout, hbad⟩ :=
    exists_conull_domain_uniformization Y R a₀ hY hR haH ha₀ hconull
  exact ⟨totalize F a₀, totalize_hereditary F a₀ hFH haH,
    totalize_functional F a₀ hF, totalize_real_total F a₀,
    totalize_outputs_in F a₀ Y hout ha₀,
    totalize_bad_query_null F a₀ (fun r y => (pair r y ∈ᴮ R)ᶜ)
      (le_top.trans hnull.ge) hbad⟩

end Scotts.Cohen.ProductUniformizationConullDomain
end Mod_Scotts_Cohen_ProductUniformizationConullDomain

section Mod_Scotts_Cohen_ProductHereditaryCodeOperations
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Transport of actual internal binary operations to the all-codes carrier.
The defining relation uses entire fibers and is independent of representatives. -/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Cohen.ProductDefinitionCodes

set_option backward.isDefEq.respectTransparency false

open Scotts.Forcing ArithmeticOperations BooleanArithmeticSemantics NaturalArithmeticUniqueness
open ProductHereditaryCodeCatalogue

variable {I : Type}

theorem carrier_representative {A B c : bSet (CollapseCohen.Algebra I)} {Γ : CollapseCohen.Algebra I}
    (hc : Γ ≤ c ∈ᴮ carrier A B) :
    ∃ x : bSet (CollapseCohen.Algebra I), Γ ≤ x ∈ᴮ A ∧ Γ ≤ c =ᴮ fiber B x := by
  obtain ⟨x, hx⟩ := exists_convert (hc.trans_eq (mem_carrier A B c))
    (B_ext_inf B_ext_mem_left (fiberRelation_ext_left B c))
  exact ⟨x, hx.trans inf_le_left, hx.trans inf_le_right⟩

theorem fiber_eq_imp_eq {A B x y : bSet (CollapseCohen.Algebra I)} {Γ : CollapseCohen.Algebra I}
    (hc : Γ ≤ covers A B) (hx : Γ ≤ x ∈ᴮ A) (he : Γ ≤ fiber B x =ᴮ fiber B y) :
    Γ ≤ x =ᴮ y :=
  fiber_injective_on_coded B x y ((le_inf (hc.trans (iInf_le _ x)) hx).trans bv_imp_elim) he

noncomputable def operationRelation (A B op p c : bSet (CollapseCohen.Algebra I)) : CollapseCohen.Algebra I :=
  ⨆ x : bSet (CollapseCohen.Algebra I), ⨆ y : bSet (CollapseCohen.Algebra I), ⨆ z : bSet (CollapseCohen.Algebra I),
    (((x ∈ᴮ A) ⊓ (y ∈ᴮ A)) ⊓ (z ∈ᴮ A)) ⊓
      ((triple x y z ∈ᴮ op) ⊓ ((p =ᴮ pair (fiber B x) (fiber B y)) ⊓ (c =ᴮ fiber B z)))

theorem operationRelation_ext_left (A B op c : bSet (CollapseCohen.Algebra I)) :
    B_ext (fun p => operationRelation A B op p c) :=
  B_ext_iSup (h := fun _ => B_ext_iSup (h := fun _ => B_ext_iSup (h := fun _ =>
    B_ext_inf B_ext_const (B_ext_inf B_ext_const (B_ext_inf B_ext_bv_eq_left B_ext_const)))))

theorem operationRelation_ext_right (A B op p : bSet (CollapseCohen.Algebra I)) :
    B_ext (operationRelation A B op p) :=
  B_ext_iSup (h := fun _ => B_ext_iSup (h := fun _ => B_ext_iSup (h := fun _ =>
    B_ext_inf B_ext_const (B_ext_inf B_ext_const (B_ext_inf B_ext_const B_ext_bv_eq_left)))))

theorem operationRelation_intro {A B op p c x y z : bSet (CollapseCohen.Algebra I)} {Γ : CollapseCohen.Algebra I}
    (hx : Γ ≤ x ∈ᴮ A) (hy : Γ ≤ y ∈ᴮ A) (hz : Γ ≤ z ∈ᴮ A)
    (he : Γ ≤ triple x y z ∈ᴮ op) (hp : Γ ≤ p =ᴮ pair (fiber B x) (fiber B y))
    (hv : Γ ≤ c =ᴮ fiber B z) : Γ ≤ operationRelation A B op p c :=
  le_iSup_of_le x (le_iSup_of_le y (le_iSup_of_le z
    (le_inf (le_inf (le_inf hx hy) hz) (le_inf he (le_inf hp hv)))))

theorem operationRelation_value {A B op p x y z : bSet (CollapseCohen.Algebra I)} {Γ : CollapseCohen.Algebra I}
    (hc : Γ ≤ covers A B) (hop : Γ ≤ binaryValue A op)
    (hx : Γ ≤ x ∈ᴮ A) (hy : Γ ≤ y ∈ᴮ A) (hz : Γ ≤ z ∈ᴮ A)
    (he : Γ ≤ triple x y z ∈ᴮ op) (hp : Γ ≤ p =ᴮ pair (fiber B x) (fiber B y))
    (c : bSet (CollapseCohen.Algebra I)) :
    Γ ⊓ operationRelation A B op p c = Γ ⊓ (c =ᴮ fiber B z) := by
  apply le_antisymm
  · apply le_inf inf_le_left
    unfold operationRelation
    rw [inf_iSup_eq]; apply iSup_le; intro x'
    rw [inf_iSup_eq]; apply iSup_le; intro y'
    rw [inf_iSup_eq]; apply iSup_le; intro z'
    let Δ := Γ ⊓ ((((x' ∈ᴮ A) ⊓ (y' ∈ᴮ A)) ⊓ (z' ∈ᴮ A)) ⊓
      ((triple x' y' z' ∈ᴮ op) ⊓ ((p =ᴮ pair (fiber B x') (fiber B y')) ⊓ (c =ᴮ fiber B z'))))
    have hΔΓ : Δ ≤ Γ := inf_le_left
    have hentry : Δ ≤ triple x' y' z' ∈ᴮ op := inf_le_right.trans (inf_le_right.trans inf_le_left)
    have hpair : Δ ≤ p =ᴮ pair (fiber B x') (fiber B y') :=
      inf_le_right.trans (inf_le_right.trans (inf_le_right.trans inf_le_left))
    have hval : Δ ≤ c =ᴮ fiber B z' :=
      inf_le_right.trans (inf_le_right.trans (inf_le_right.trans inf_le_right))
    have hpairs : Δ ≤ pair (fiber B x) (fiber B y) =ᴮ pair (fiber B x') (fiber B y') :=
      bv_trans (bv_symm (hΔΓ.trans hp)) hpair
    have hxx := fiber_eq_imp_eq (hΔΓ.trans hc) (hΔΓ.trans hx) (hpairs.trans eq_of_eq_pair_left)
    have hyy := fiber_eq_imp_eq (hΔΓ.trans hc) (hΔΓ.trans hy) (hpairs.trans eq_of_eq_pair_right)
    have hentry' : Δ ≤ triple x y z' ∈ᴮ op :=
      subst_congr_mem_left' (pair_congr (pair_congr (bv_symm hxx) (bv_symm hyy)) bv_refl) hentry
    have hzz := binary_unique (hΔΓ.trans hop) (hΔΓ.trans hx) (hΔΓ.trans hy) hentry' (hΔΓ.trans he)
    exact bv_trans hval (fiber_congr B hzz)
  · exact le_inf inf_le_left (operationRelation_intro (inf_le_left.trans hx)
      (inf_le_left.trans hy) (inf_le_left.trans hz) (inf_le_left.trans he)
      (inf_le_left.trans hp) inf_le_right)

noncomputable def copiedOperation (A B op : bSet (CollapseCohen.Algebra I)) : bSet (CollapseCohen.Algebra I) :=
  BooleanRelations.graph (prod (carrier A B) (carrier A B)) (carrier A B) (operationRelation A B op)

theorem pair_mem_copiedOperation (A B op p c : bSet (CollapseCohen.Algebra I)) :
    pair p c ∈ᴮ copiedOperation A B op =
      ((p ∈ᴮ prod (carrier A B) (carrier A B)) ⊓ (c ∈ᴮ carrier A B)) ⊓
        operationRelation A B op p c :=
  BooleanRelations.pair_mem_graph _ _ _ (operationRelation_ext_left A B op)
    (operationRelation_ext_right A B op) p c

theorem copiedOperation_function {A B op : bSet (CollapseCohen.Algebra I)} {Γ : CollapseCohen.Algebra I}
    (hc : Γ ≤ covers A B) (hop : Γ ≤ binaryValue A op) :
    Γ ≤ is_function (prod (carrier A B) (carrier A B)) (carrier A B) (copiedOperation A B op) := by
  apply BooleanRelations.graph_is_function _ _ _ (operationRelation_ext_left A B op)
    (operationRelation_ext_right A B op)
  · intro p
    let Δ := Γ ⊓ (p ∈ᴮ prod (carrier A B) (carrier A B))
    obtain ⟨a, ha, b, hb, hp⟩ := mem_prod_iff₂.mp (show Δ ≤ p ∈ᴮ prod (carrier A B) (carrier A B) from inf_le_right)
    obtain ⟨x, hx, hax⟩ := carrier_representative ha
    obtain ⟨y, hy, hby⟩ := carrier_representative hb
    obtain ⟨z, hz, he⟩ := binary_witness (inf_le_left.trans hop) hx hy
    apply le_iSup_of_le (fiber B z)
    exact le_inf (hz.trans (fiber_mem_carrier A B z))
      (operationRelation_intro hx hy hz he (bv_trans hp (pair_congr hax hby)) bv_refl)
  · intro p c d
    conv_lhs => arg 2; arg 1; unfold operationRelation
    rw [iSup_inf_eq, inf_iSup_eq]; apply iSup_le; intro x
    rw [iSup_inf_eq, inf_iSup_eq]; apply iSup_le; intro y
    rw [iSup_inf_eq, inf_iSup_eq]; apply iSup_le; intro z
    let Δ := Γ ⊓ (((((x ∈ᴮ A) ⊓ (y ∈ᴮ A)) ⊓ (z ∈ᴮ A)) ⊓
      ((triple x y z ∈ᴮ op) ⊓ ((p =ᴮ pair (fiber B x) (fiber B y)) ⊓ (c =ᴮ fiber B z)))) ⊓
        operationRelation A B op p d)
    change Δ ≤ c =ᴮ d
    have hΔΓ : Δ ≤ Γ := inf_le_left
    have hfirst : Δ ≤ (((x ∈ᴮ A) ⊓ (y ∈ᴮ A)) ⊓ (z ∈ᴮ A)) ⊓
        ((triple x y z ∈ᴮ op) ⊓ ((p =ᴮ pair (fiber B x) (fiber B y)) ⊓ (c =ᴮ fiber B z))) :=
      inf_le_right.trans inf_le_left
    have hx : Δ ≤ x ∈ᴮ A := hfirst.trans (inf_le_left.trans (inf_le_left.trans inf_le_left))
    have hy : Δ ≤ y ∈ᴮ A := hfirst.trans (inf_le_left.trans (inf_le_left.trans inf_le_right))
    have hz : Δ ≤ z ∈ᴮ A := hfirst.trans (inf_le_left.trans inf_le_right)
    have he : Δ ≤ triple x y z ∈ᴮ op := hfirst.trans (inf_le_right.trans inf_le_left)
    have hp : Δ ≤ p =ᴮ pair (fiber B x) (fiber B y) := hfirst.trans (inf_le_right.trans (inf_le_right.trans inf_le_left))
    have hcv : Δ ≤ c =ᴮ fiber B z := hfirst.trans (inf_le_right.trans (inf_le_right.trans inf_le_right))
    have hdv : Δ ≤ d =ᴮ fiber B z :=
      ((le_inf le_rfl (inf_le_right.trans inf_le_right)).trans_eq
        (operationRelation_value (hΔΓ.trans hc) (hΔΓ.trans hop) hx hy hz he hp d)).trans inf_le_right
    exact bv_trans hcv (bv_symm hdv)

end Scotts.Cohen.ProductDefinitionCodes
end Mod_Scotts_Cohen_ProductHereditaryCodeOperations

section Mod_Scotts_Cohen_ProductHereditaryCodeOperationFormula
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Literal definitions of transported product operation graphs

Every formula keeps the lifted collapse generic as an explicit parameter.
The copied graph is hereditary on the original condition even when the
original domain and operation have arbitrary rank and are only supported
definable. No representative code is selected to define the operations.
-/

open Fol bSet Lattice
open scoped Flypitch

namespace Scotts.Cohen.ProductDefinitionCodes

set_option backward.isDefEq.respectTransparency false

open Scotts.Forcing GroundStructure ArithmeticOperations ProductHereditary
open ProductHereditarySeparation

variable {I : Type}

private theorem and_realize {n : ℕ} (φ ψ : bounded_formula language n)
    (v : DVec (bSet (CollapseCohen.Algebra I)) n) :
    realize (bd_and φ ψ) v = realize φ v ⊓ realize ψ v :=
  boolean_realize_bounded_formula_and

/-- Context: pair, first original object, second original object, catalogue,
fixed left parameter. -/
def fiberPairFormula : bounded_formula language 5 :=
  bd_ex (bd_ex (bd_and
    (NativeRenaming.formula (Scotts.Cohen.separationFormula decodingFormula) ![1, 5, 3, 6])
    (bd_and (NativeRenaming.formula (Scotts.Cohen.separationFormula decodingFormula) ![0, 5, 4, 6])
      (embedPureFormula (bd_equal (bd_var 2) (pair' (bd_var 1) (bd_var 0)))))))

theorem fiberPairFormula_realize (p x y B : bSet (CollapseCohen.Algebra I)) :
    realize fiberPairFormula (.cons p (.cons x (.cons y (.cons B
      (.cons (ProductSupportFilterCodes.leftGeneric I) .nil))))) =
      p =ᴮ pair (fiber B x) (fiber B y) := by
  have h (a b : bSet (CollapseCohen.Algebra I)) : realize
      (bd_and (NativeRenaming.formula (Scotts.Cohen.separationFormula decodingFormula) ![1, 5, 3, 6])
        (bd_and (NativeRenaming.formula (Scotts.Cohen.separationFormula decodingFormula) ![0, 5, 4, 6])
          (embedPureFormula (bd_equal (bd_var 2) (pair' (bd_var 1) (bd_var 0))))))
      (.cons b (.cons a (.cons p (.cons x (.cons y (.cons B
        (.cons (ProductSupportFilterCodes.leftGeneric I) .nil))))))) =
      (a =ᴮ fiber B x) ⊓ ((b =ᴮ fiber B y) ⊓ (p =ᴮ pair a b)) := by
    let v : DVec (bSet (CollapseCohen.Algebra I)) 7 :=
      .cons b (.cons a (.cons p (.cons x (.cons y (.cons B
        (.cons (ProductSupportFilterCodes.leftGeneric I) .nil))))))
    have ha := NativeRenaming.formula_realize (S := model (CollapseCohen.Algebra I))
      (Scotts.Cohen.separationFormula decodingFormula) ![1, 5, 3, 6] v
      (.cons a (.cons B (.cons x (.cons (ProductSupportFilterCodes.leftGeneric I) .nil)))) .nil
      (fun i => by fin_cases i <;> rfl)
    have hb := NativeRenaming.formula_realize (S := model (CollapseCohen.Algebra I))
      (Scotts.Cohen.separationFormula decodingFormula) ![0, 5, 4, 6] v
      (.cons b (.cons B (.cons y (.cons (ProductSupportFilterCodes.leftGeneric I) .nil)))) .nil
      (fun i => by fin_cases i <;> rfl)
    have he := embedPureFormula_realize (β := CollapseCohen.Algebra I)
      (bd_equal (bd_var 2) (pair' (bd_var 1) (bd_var 0))) v .nil
    simp only [and_realize]
    exact congrArg₂ (· ⊓ ·)
      (ha.trans (ProductHereditarySeparation.separationFormula_realize decodingFormula
        (.cons x (.cons (ProductSupportFilterCodes.leftGeneric I) .nil)) B a))
      (congrArg₂ (· ⊓ ·)
        (hb.trans (ProductHereditarySeparation.separationFormula_realize decodingFormula
          (.cons y (.cons (ProductSupportFilterCodes.leftGeneric I) .nil)) B b)) he)
  unfold fiberPairFormula realize
  erw [boolean_realize_bounded_formula_ex]
  trans (⨆ a : bSet (CollapseCohen.Algebra I), ⨆ b : bSet (CollapseCohen.Algebra I),
    (a =ᴮ fiber B x) ⊓ ((b =ᴮ fiber B y) ⊓ (p =ᴮ pair a b)))
  · apply iSup_congr; intro a
    erw [boolean_realize_bounded_formula_ex]
    apply iSup_congr; intro b
    exact h a b
  · apply le_antisymm
    · apply iSup_le; intro a
      apply iSup_le; intro b
      exact bv_trans (inf_le_right.trans inf_le_right)
        (pair_congr inf_le_left (inf_le_right.trans inf_le_left))
    · apply le_iSup_of_le (fiber B x)
      apply le_iSup_of_le (fiber B y)
      exact le_inf bv_refl (le_inf bv_refl le_rfl)

/-- Context: third original, second original, first original, pair, output,
original carrier, catalogue, original operation, fixed left parameter. -/
def operationBodyFormula : bounded_formula language 9 :=
  bd_and (embedPureFormula (bd_and
    (bd_and (mem' (bd_var 2) (bd_var 5)) (mem' (bd_var 1) (bd_var 5)))
    (mem' (bd_var 0) (bd_var 5))))
    (bd_and (embedPureFormula
      (mem' (pair' (pair' (bd_var 2) (bd_var 1)) (bd_var 0)) (bd_var 7)))
      (bd_and (NativeRenaming.formula fiberPairFormula ![3, 2, 1, 6, 8])
        (NativeRenaming.formula (Scotts.Cohen.separationFormula decodingFormula) ![4, 6, 0, 8])))

theorem operationBodyFormula_realize (A B op p c x y z : bSet (CollapseCohen.Algebra I)) :
    realize operationBodyFormula (.cons z (.cons y (.cons x (.cons p (.cons c (.cons A
      (.cons B (.cons op (.cons (ProductSupportFilterCodes.leftGeneric I) .nil))))))))) =
      (((x ∈ᴮ A) ⊓ (y ∈ᴮ A)) ⊓ (z ∈ᴮ A)) ⊓
        ((triple x y z ∈ᴮ op) ⊓ ((p =ᴮ pair (fiber B x) (fiber B y)) ⊓ (c =ᴮ fiber B z))) := by
  let v : DVec (bSet (CollapseCohen.Algebra I)) 9 :=
    .cons z (.cons y (.cons x (.cons p (.cons c (.cons A
      (.cons B (.cons op (.cons (ProductSupportFilterCodes.leftGeneric I) .nil))))))))
  have hp := NativeRenaming.formula_realize (S := model (CollapseCohen.Algebra I)) fiberPairFormula
    ![3, 2, 1, 6, 8] v (.cons p (.cons x (.cons y (.cons B
      (.cons (ProductSupportFilterCodes.leftGeneric I) .nil))))) .nil
    (fun i => by fin_cases i <;> rfl)
  have hc := NativeRenaming.formula_realize (S := model (CollapseCohen.Algebra I))
    (Scotts.Cohen.separationFormula decodingFormula)
    ![4, 6, 0, 8] v (.cons c (.cons B (.cons z
      (.cons (ProductSupportFilterCodes.leftGeneric I) .nil)))) .nil
    (fun i => by fin_cases i <;> rfl)
  have hdom : realize (embedPureFormula (bd_and
      (bd_and (mem' (bd_var 2) (bd_var 5)) (mem' (bd_var 1) (bd_var 5)))
      (mem' (bd_var 0) (bd_var 5)))) v = ((x ∈ᴮ A) ⊓ (y ∈ᴮ A)) ⊓ (z ∈ᴮ A) := by
    unfold realize
    erw [embedPureFormula_realize, boolean_realize_bounded_formula_and,
      boolean_realize_bounded_formula_and]
    rfl
  have he := embedPureFormula_realize (β := CollapseCohen.Algebra I)
    (mem' (pair' (pair' (bd_var 2) (bd_var 1)) (bd_var 0)) (bd_var 7)) v .nil
  change realize operationBodyFormula v = _
  simp only [operationBodyFormula, and_realize]
  exact congrArg₂ (· ⊓ ·) hdom (congrArg₂ (· ⊓ ·) he
    (congrArg₂ (· ⊓ ·) (hp.trans (fiberPairFormula_realize p x y B))
      (hc.trans (ProductHereditarySeparation.separationFormula_realize decodingFormula
        (.cons z (.cons (ProductSupportFilterCodes.leftGeneric I) .nil)) B c))))

/-- Context: input pair, output, original carrier, catalogue, operation,
fixed left parameter. -/
def operationRelationFormula : bounded_formula language 6 :=
  bd_ex (bd_ex (bd_ex operationBodyFormula))

theorem operationRelationFormula_realize (A B op p c : bSet (CollapseCohen.Algebra I)) :
    realize operationRelationFormula (.cons p (.cons c (.cons A (.cons B (.cons op
      (.cons (ProductSupportFilterCodes.leftGeneric I) .nil)))))) =
      operationRelation A B op p c := by
  unfold operationRelationFormula realize operationRelation
  erw [boolean_realize_bounded_formula_ex]
  apply iSup_congr; intro x
  erw [boolean_realize_bounded_formula_ex]
  apply iSup_congr; intro y
  erw [boolean_realize_bounded_formula_ex]
  apply iSup_congr; intro z
  exact operationBodyFormula_realize A B op p c x y z

/-- Context: graph member, original carrier, catalogue, original operation,
fixed left parameter. -/
def operationGraphFormula : bounded_formula language 5 :=
  bd_ex (bd_ex (bd_and
    (embedPureFormula (bd_equal (bd_var 2) (pair' (bd_var 1) (bd_var 0))))
    (NativeRenaming.formula operationRelationFormula ![1, 0, 3, 4, 5, 6])))

theorem operationGraphFormula_realize (A B op t : bSet (CollapseCohen.Algebra I)) :
    realize operationGraphFormula (.cons t (.cons A (.cons B (.cons op
      (.cons (ProductSupportFilterCodes.leftGeneric I) .nil))))) =
      BooleanRelations.graphPredicate (operationRelation A B op) t := by
  unfold operationGraphFormula realize BooleanRelations.graphPredicate
  erw [boolean_realize_bounded_formula_ex]
  apply iSup_congr; intro p
  erw [boolean_realize_bounded_formula_ex]
  apply iSup_congr; intro c
  erw [boolean_realize_bounded_formula_and, embedPureFormula_realize]
  have hr := NativeRenaming.formula_realize (S := model (CollapseCohen.Algebra I)) operationRelationFormula
    ![1, 0, 3, 4, 5, 6] (.cons c (.cons p (.cons t (.cons A (.cons B (.cons op
      (.cons (ProductSupportFilterCodes.leftGeneric I) .nil)))))))
    (.cons p (.cons c (.cons A (.cons B (.cons op
      (.cons (ProductSupportFilterCodes.leftGeneric I) .nil)))))) .nil
    (fun i => by fin_cases i <;> rfl)
  erw [hr]
  exact congrArg ((t =ᴮ pair p c) ⊓ ·) (operationRelationFormula_realize A B op p c)

theorem copiedOperation_eq_separate (A B op : bSet (CollapseCohen.Algebra I)) :
    copiedOperation A B op = ProductHereditarySeparation.separate operationGraphFormula
      (.cons A (.cons B (.cons op (.cons (ProductSupportFilterCodes.leftGeneric I) .nil))))
      (prod (prod (carrier A B) (carrier A B)) (carrier A B)) := by
  unfold copiedOperation BooleanRelations.graph ProductHereditarySeparation.separate
  congr 1
  funext t
  exact (operationGraphFormula_realize A B op t).symm

theorem copiedOperation_definable (A B op : bSet (CollapseCohen.Algebra I))
    {Γ : CollapseCohen.Algebra I}
    (hA : Γ ≤ ProductMemberDefinitions.definitionValue A)
    (hB : Γ ≤ ProductMemberDefinitions.definitionValue B)
    (hop : Γ ≤ ProductMemberDefinitions.definitionValue op) :
    Γ ≤ ProductMemberDefinitions.definitionValue (copiedOperation A B op) := by
  have hC := carrier_definable A B hA hB
  have hbound := definitionValue_prod (prod (carrier A B) (carrier A B)) (carrier A B)
    (definitionValue_prod _ _ hC hC) hC
  rw [copiedOperation_eq_separate]
  apply ProductHereditarySeparation.definitionValue_of_uniqueDefinition (I := I)
    (Scotts.Cohen.separationFormula operationGraphFormula)
    (.cons (prod (prod (carrier A B) (carrier A B)) (carrier A B))
      (.cons A (.cons B (.cons op (.cons (ProductSupportFilterCodes.leftGeneric I) .nil))))) _ _
    (le_top.trans (ProductHereditarySeparation.separate_unique operationGraphFormula
      (.cons A (.cons B (.cons op (.cons (ProductSupportFilterCodes.leftGeneric I) .nil)))) _))
  intro i
  fin_cases i
  · exact hbound
  · exact hA
  · exact hB
  · exact hop
  · exact le_top.trans (leftGeneric_definitionValue (I := I))

theorem copiedOperation_hereditary (A B op : bSet (CollapseCohen.Algebra I))
    {Γ : CollapseCohen.Algebra I}
    (hA : Γ ≤ ProductMemberDefinitions.definitionValue A)
    (hB : Γ ≤ ProductMemberDefinitions.definitionValue B)
    (hop : Γ ≤ ProductMemberDefinitions.definitionValue op)
    (hm : Γ ≤ HereditaryPredicates.allValue ProductMemberDefinitions.definitionValue A) :
    Γ ≤ hereditary (copiedOperation A B op) := by
  have hC := carrier_hereditary A B hA hB hm
  apply hereditary_of_definable_subset (prod (prod (carrier A B) (carrier A B)) (carrier A B))
    (copiedOperation A B op) (hereditary_prod _ _ (hereditary_prod _ _ hC hC) hC)
    (copiedOperation_definable A B op hA hB hop)
  exact le_top.trans (BooleanRelations.graph_subset_prod _ _ _)

end Scotts.Cohen.ProductDefinitionCodes
end Mod_Scotts_Cohen_ProductHereditaryCodeOperationFormula

section Mod_Scotts_Cohen_ProductHereditaryArithmeticCopy
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! An actual arithmetic copy whose entire presentation is hereditary.
The carrier map is an internal bijection, and both operation graphs agree
exactly on corresponding triples. -/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Cohen.ProductDefinitionCodes

set_option backward.isDefEq.respectTransparency false

open Scotts.Forcing ProductHereditary ArithmeticOperations BooleanArithmeticTruth
open ProductHereditaryCodeCatalogue
open BooleanArithmeticSemantics

variable {I : Type}

theorem copiedOperation_binary {A B op : bSet (CollapseCohen.Algebra I)} {Γ : CollapseCohen.Algebra I}
    (hc : Γ ≤ covers A B) (hop : Γ ≤ binaryValue A op) :
    Γ ≤ binaryValue (carrier A B) (copiedOperation A B op) :=
  InternalUltrapowerCode.binaryValue_of_function (copiedOperation_function hc hop)

theorem copiedOperation_entry {A B op x y z : bSet (CollapseCohen.Algebra I)} {Γ : CollapseCohen.Algebra I}
    (hx : Γ ≤ x ∈ᴮ A) (hy : Γ ≤ y ∈ᴮ A) (hz : Γ ≤ z ∈ᴮ A)
    (he : Γ ≤ triple x y z ∈ᴮ op) :
    Γ ≤ triple (fiber B x) (fiber B y) (fiber B z) ∈ᴮ copiedOperation A B op := by
  rw [triple, pair_mem_copiedOperation]
  exact le_inf (le_inf (mem_prod (hx.trans (fiber_mem_carrier A B x))
      (hy.trans (fiber_mem_carrier A B y))) (hz.trans (fiber_mem_carrier A B z)))
    (operationRelation_intro hx hy hz he bv_refl bv_refl)

theorem originalOperation_entry {A B op x y z : bSet (CollapseCohen.Algebra I)} {Γ : CollapseCohen.Algebra I}
    (hc : Γ ≤ covers A B) (hop : Γ ≤ binaryValue A op)
    (hx : Γ ≤ x ∈ᴮ A) (hy : Γ ≤ y ∈ᴮ A) (hz : Γ ≤ z ∈ᴮ A)
    (he : Γ ≤ triple (fiber B x) (fiber B y) (fiber B z) ∈ᴮ copiedOperation A B op) :
    Γ ≤ triple x y z ∈ᴮ op := by
  obtain ⟨w, hw, hrow⟩ := binary_witness hop hx hy
  have hrel := (he.trans_eq (pair_mem_copiedOperation A B op (pair (fiber B x) (fiber B y)) (fiber B z))).trans inf_le_right
  have hzw : Γ ≤ fiber B z =ᴮ fiber B w :=
    ((le_inf le_rfl hrel).trans_eq (operationRelation_value hc hop hx hy hw hrow bv_refl (fiber B z))).trans inf_le_right
  have heq := fiber_eq_imp_eq hc hz hzw
  exact subst_congr_mem_left' (pair_congr bv_refl (bv_symm heq)) hrow

theorem copiedOperation_entry_value {A B op x y z : bSet (CollapseCohen.Algebra I)} {Γ : CollapseCohen.Algebra I}
    (hc : Γ ≤ covers A B) (hop : Γ ≤ binaryValue A op)
    (hx : Γ ≤ x ∈ᴮ A) (hy : Γ ≤ y ∈ᴮ A) (hz : Γ ≤ z ∈ᴮ A) :
    Γ ⊓ (triple x y z ∈ᴮ op) =
      Γ ⊓ (triple (fiber B x) (fiber B y) (fiber B z) ∈ᴮ copiedOperation A B op) :=
  le_antisymm (le_inf inf_le_left (copiedOperation_entry (inf_le_left.trans hx)
    (inf_le_left.trans hy) (inf_le_left.trans hz) inf_le_right))
    (le_inf inf_le_left (originalOperation_entry (inf_le_left.trans hc) (inf_le_left.trans hop)
      (inf_le_left.trans hx) (inf_le_left.trans hy) (inf_le_left.trans hz) inf_le_right))

noncomputable def arithmeticCopy (C : Code (CollapseCohen.Algebra I)) (B : bSet (CollapseCohen.Algebra I)) : Code (CollapseCohen.Algebra I) :=
  ⟨carrier C.domain B, fiber B C.zero, fiber B C.one,
    copiedOperation C.domain B C.add, copiedOperation C.domain B C.mul⟩

theorem arithmeticCopy_valid (C : Code (CollapseCohen.Algebra I)) (B : bSet (CollapseCohen.Algebra I)) {Γ : CollapseCohen.Algebra I}
    (hc : Γ ≤ covers C.domain B) (hC : Γ ≤ valid C) : Γ ≤ valid (arithmeticCopy C B) :=
  le_inf ((hC.trans inf_le_left).trans (fiber_mem_carrier C.domain B C.zero))
    (le_inf ((hC.trans (inf_le_right.trans inf_le_left)).trans (fiber_mem_carrier C.domain B C.one))
      (le_inf (copiedOperation_binary hc (hC.trans (inf_le_right.trans (inf_le_right.trans inf_le_left))))
        (copiedOperation_binary hc (hC.trans (inf_le_right.trans (inf_le_right.trans inf_le_right))))))

noncomputable def presentation (C : Code (CollapseCohen.Algebra I)) : bSet (CollapseCohen.Algebra I) :=
  pair C.domain (pair C.zero (pair C.one (pair C.add C.mul)))

theorem presentation_hereditary (C : Code (CollapseCohen.Algebra I)) {Γ : CollapseCohen.Algebra I}
    (hD : Γ ≤ hereditary C.domain) (hz : Γ ≤ hereditary C.zero) (h1 : Γ ≤ hereditary C.one)
    (ha : Γ ≤ hereditary C.add) (hm : Γ ≤ hereditary C.mul) : Γ ≤ hereditary (presentation C) :=
  ProductCountableDefinability.hereditary_orderedPair C.domain _ hD (ProductCountableDefinability.hereditary_orderedPair C.zero _ hz
    (ProductCountableDefinability.hereditary_orderedPair C.one _ h1 (ProductCountableDefinability.hereditary_orderedPair C.add C.mul ha hm)))

theorem arithmeticCopy_hereditary (C : Code (CollapseCohen.Algebra I)) (B : bSet (CollapseCohen.Algebra I)) {Γ : CollapseCohen.Algebra I}
    (hC : Γ ≤ valid C) (hD : Γ ≤ ProductMemberDefinitions.definitionValue C.domain) (hB : Γ ≤ ProductMemberDefinitions.definitionValue B)
    (ha : Γ ≤ ProductMemberDefinitions.definitionValue C.add) (hm : Γ ≤ ProductMemberDefinitions.definitionValue C.mul)
    (he : Γ ≤ HereditaryPredicates.allValue ProductMemberDefinitions.definitionValue C.domain) :
    Γ ≤ hereditary (presentation (arithmeticCopy C B)) := by
  apply presentation_hereditary
  · exact carrier_hereditary C.domain B hD hB he
  · exact fiber_hereditary B C.zero hB (HereditaryPredicates.allValue_member he (hC.trans inf_le_left))
  · exact fiber_hereditary B C.one hB
      (HereditaryPredicates.allValue_member he (hC.trans (inf_le_right.trans inf_le_left)))
  · exact copiedOperation_hereditary C.domain B C.add hD hB ha he
  · exact copiedOperation_hereditary C.domain B C.mul hD hB hm he

/-- The catalogue, whole arithmetic presentation, and genuine internal
bijection exist together. Satisfaction transport is proved separately. -/
theorem exists_hereditary_arithmetic_copy (C : Code (CollapseCohen.Algebra I)) {Γ : CollapseCohen.Algebra I}
    (hC : Γ ≤ valid C) (hD : Γ ≤ ProductMemberDefinitions.definitionValue C.domain)
    (ha : Γ ≤ ProductMemberDefinitions.definitionValue C.add) (hm : Γ ≤ ProductMemberDefinitions.definitionValue C.mul)
    (he : Γ ≤ HereditaryPredicates.allValue ProductMemberDefinitions.definitionValue C.domain) :
    ∃ B f : bSet (CollapseCohen.Algebra I), Γ ≤ covers C.domain B ∧
      Γ ≤ hereditary (presentation (arithmeticCopy C B)) ∧
      Γ ≤ valid (arithmeticCopy C B) ∧
      Γ ≤ is_injective_function C.domain (arithmeticCopy C B).domain f ⊓
        is_surj C.domain (arithmeticCopy C B).domain f := by
  obtain ⟨B, hB, hc⟩ := exists_catalogue C.domain he
  exact ⟨B, carrierMap C.domain B, hc,
    arithmeticCopy_hereditary C B hC hD (hB.trans (hereditary_le_definitionValue B)) ha hm he,
    arithmeticCopy_valid C B hc hC, carrierMap_bijection C.domain B hc⟩

end Scotts.Cohen.ProductDefinitionCodes
end Mod_Scotts_Cohen_ProductHereditaryArithmeticCopy

section Mod_Scotts_Cohen_ProductHereditaryCopyTruth
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Full arithmetic truth, including quantifiers over mixed elements, is
preserved by the whole-fiber copy. This is a direct internal semantics theorem. -/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Cohen.ProductDefinitionCodes

set_option backward.isDefEq.respectTransparency false

open Scotts.Forcing ArithmeticOperations BooleanArithmeticTruth BooleanArithmeticSemantics
open ProductHereditaryCodeCatalogue
open BooleanArithmeticCongruence ArithmeticFormulaSoundness
open Scotts.Arithmetic.SyntaxTrees

variable {I : Type}

theorem copy_term_witness (C : Code (CollapseCohen.Algebra I)) (B : bSet (CollapseCohen.Algebra I))
    (t : TermTree) {n : ℕ} (v : Fin n → bSet (CollapseCohen.Algebra I)) {Γ : CollapseCohen.Algebra I}
    (hc : Γ ≤ covers C.domain B) (hC : Γ ≤ valid C) (hv : ∀ i, Γ ≤ v i ∈ᴮ C.domain) :
    ∃ r : bSet (CollapseCohen.Algebra I), Γ ≤ r ∈ᴮ C.domain ∧
      (∀ z, Γ ⊓ termValue C t v z = Γ ⊓ (z =ᴮ r)) ∧
      (∀ z, Γ ⊓ termValue (arithmeticCopy C B) t (fun i => fiber B (v i)) z = Γ ⊓ (z =ᴮ fiber B r)) := by
  induction t with
  | var i =>
    by_cases hi : i < n
    · exact ⟨v ⟨i, hi⟩, hv _, (fun z => by simp only [termValue, dif_pos hi]),
        (fun z => by simp only [termValue, dif_pos hi])⟩
    · exact ⟨C.zero, hC.trans inf_le_left, (fun z => by simp only [termValue, dif_neg hi]),
        (fun z => by simp only [termValue, dif_neg hi, arithmeticCopy])⟩
  | zero => exact ⟨C.zero, hC.trans inf_le_left, (fun _ => rfl), (fun _ => rfl)⟩
  | one => exact ⟨C.one, hC.trans (inf_le_right.trans inf_le_left), (fun _ => rfl), (fun _ => rfl)⟩
  | add t s iht ihs =>
    obtain ⟨i, hi, hti, hti'⟩ := iht
    obtain ⟨j, hj, hsj, hsj'⟩ := ihs
    have hop := hC.trans (inf_le_right.trans (inf_le_right.trans inf_le_left))
    obtain ⟨k, hk, he⟩ := binary_witness hop hi hj
    refine ⟨k, hk, (fun z => binary_composition hop hi hj he _ _ hti hsj z), ?_⟩
    intro z
    exact binary_composition (copiedOperation_binary hc hop)
      (hi.trans (fiber_mem_carrier C.domain B i)) (hj.trans (fiber_mem_carrier C.domain B j))
      (copiedOperation_entry hi hj hk he) _ _ hti' hsj' z
  | mul t s iht ihs =>
    obtain ⟨i, hi, hti, hti'⟩ := iht
    obtain ⟨j, hj, hsj, hsj'⟩ := ihs
    have hop := hC.trans (inf_le_right.trans (inf_le_right.trans inf_le_right))
    obtain ⟨k, hk, he⟩ := binary_witness hop hi hj
    refine ⟨k, hk, (fun z => binary_composition hop hi hj he _ _ hti hsj z), ?_⟩
    intro z
    exact binary_composition (copiedOperation_binary hc hop)
      (hi.trans (fiber_mem_carrier C.domain B i)) (hj.trans (fiber_mem_carrier C.domain B j))
      (copiedOperation_entry hi hj hk he) _ _ hti' hsj' z

theorem fiber_snoc {n : ℕ} (B : bSet (CollapseCohen.Algebra I)) (v : Fin n → bSet (CollapseCohen.Algebra I)) (x : bSet (CollapseCohen.Algebra I)) :
    (fun i : Fin (n + 1) => fiber B (Fin.snoc (α := fun _ => bSet (CollapseCohen.Algebra I)) v x i)) = Fin.snoc (α := fun _ => bSet (CollapseCohen.Algebra I)) (fun i => fiber B (v i)) (fiber B x) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Fin.snoc_last]
  · simp only [Fin.snoc_castSucc]

theorem formula_copy (C : Code (CollapseCohen.Algebra I)) (B : bSet (CollapseCohen.Algebra I)) (p : FormulaTree) :
    ∀ {n : ℕ} (v : Fin n → bSet (CollapseCohen.Algebra I)) {Γ : CollapseCohen.Algebra I},
      Γ ≤ covers C.domain B → Γ ≤ valid C → (∀ i, Γ ≤ v i ∈ᴮ C.domain) →
        Γ ⊓ formulaTruth C p v = Γ ⊓ formulaTruth (arithmeticCopy C B) p (fun i => fiber B (v i)) := by
  induction p with
  | falsum => intros; rfl
  | equal t s =>
    intro n v Γ hc hC hv
    obtain ⟨r, hr, ht, ht'⟩ := copy_term_witness C B t v hc hC hv
    obtain ⟨q, _, hs, hs'⟩ := copy_term_witness C B s v hc hC hv
    rw [InternalUltrapowerTerms.equality_value hr ht hs,
      InternalUltrapowerTerms.equality_value (hr.trans (fiber_mem_carrier C.domain B r)) ht' hs']
    exact le_antisymm (le_inf inf_le_left (fiber_congr B inf_le_right))
      (le_inf inf_le_left (fiber_eq_imp_eq (inf_le_left.trans hc) (inf_le_left.trans hr) inf_le_right))
  | imp p q ihp ihq =>
    intro n v Γ hc hC hv
    exact restricted_imp (ihp v hc hC hv) (ihq v hc hC hv)
  | all p ih =>
    intro n v Γ hc hC hv
    apply le_antisymm
    · apply le_inf inf_le_left
      apply le_iInf; intro c; rw [← deduction]
      let Δ := (Γ ⊓ formulaTruth C (.all p) v) ⊓ (c ∈ᴮ (arithmeticCopy C B).domain)
      have hΔΓ : Δ ≤ Γ := inf_le_left.trans inf_le_left
      obtain ⟨x, hx, he⟩ := carrier_representative
        (show Δ ≤ c ∈ᴮ carrier C.domain B from inf_le_right)
      have hpx : Δ ≤ formulaTruth C p (Fin.snoc (α := fun _ => bSet (CollapseCohen.Algebra I)) v x) :=
        (le_inf (inf_le_left.trans (inf_le_right.trans (iInf_le _ x))) hx).trans bv_imp_elim
      have hvx : ∀ i : Fin (n + 1), Δ ≤ Fin.snoc (α := fun _ => bSet (CollapseCohen.Algebra I)) v x i ∈ᴮ C.domain := by
        intro i; refine Fin.lastCases ?_ (fun j => ?_) i
        · simpa only [Fin.snoc_last] using hx
        · simpa only [Fin.snoc_castSucc] using hΔΓ.trans (hv j)
      have hih := ih (Fin.snoc (α := fun _ => bSet (CollapseCohen.Algebra I)) v x) (hΔΓ.trans hc) (hΔΓ.trans hC) hvx
      rw [fiber_snoc] at hih
      have hpF := ((le_inf le_rfl hpx).trans_eq hih).trans inf_le_right
      have heq : ∀ i : Fin (n + 1), Δ ≤ Fin.snoc (α := fun _ => bSet (CollapseCohen.Algebra I)) (fun j => fiber B (v j)) (fiber B x) i =ᴮ
          Fin.snoc (α := fun _ => bSet (CollapseCohen.Algebra I)) (fun j => fiber B (v j)) c i := by
        intro i; refine Fin.lastCases ?_ (fun j => ?_) i
        · simpa only [Fin.snoc_last] using bv_symm he
        · simp only [Fin.snoc_castSucc]; exact bv_refl
      exact ((le_inf le_rfl hpF).trans_eq (formula_congr (arithmeticCopy C B) p _ _ heq)).trans inf_le_right
    · apply le_inf inf_le_left
      apply le_iInf; intro x; rw [← deduction]
      let Δ := (Γ ⊓ formulaTruth (arithmeticCopy C B) (.all p) (fun i => fiber B (v i))) ⊓ (x ∈ᴮ C.domain)
      have hΔΓ : Δ ≤ Γ := inf_le_left.trans inf_le_left
      have hx : Δ ≤ x ∈ᴮ C.domain := inf_le_right
      have hpx : Δ ≤ formulaTruth (arithmeticCopy C B) p (Fin.snoc (α := fun _ => bSet (CollapseCohen.Algebra I)) (fun i => fiber B (v i)) (fiber B x)) :=
        (le_inf (inf_le_left.trans (inf_le_right.trans (iInf_le _ (fiber B x))))
          (hx.trans (fiber_mem_carrier C.domain B x))).trans bv_imp_elim
      have hvx : ∀ i : Fin (n + 1), Δ ≤ Fin.snoc (α := fun _ => bSet (CollapseCohen.Algebra I)) v x i ∈ᴮ C.domain := by
        intro i; refine Fin.lastCases ?_ (fun j => ?_) i
        · simpa only [Fin.snoc_last] using hx
        · simpa only [Fin.snoc_castSucc] using hΔΓ.trans (hv j)
      have hih := ih (Fin.snoc (α := fun _ => bSet (CollapseCohen.Algebra I)) v x) (hΔΓ.trans hc) (hΔΓ.trans hC) hvx
      rw [fiber_snoc] at hih
      exact ((le_inf le_rfl hpx).trans_eq hih.symm).trans inf_le_right

theorem satisfaction_copy (C : Code (CollapseCohen.Algebra I)) (B : bSet (CollapseCohen.Algebra I))
    (p : FormulaTree) {n : ℕ} (v : Fin n → bSet (CollapseCohen.Algebra I)) {Γ : CollapseCohen.Algebra I}
    (hc : Γ ≤ covers C.domain B) (hC : Γ ≤ valid C) (hv : ∀ i, Γ ≤ v i ∈ᴮ C.domain) :
    Γ ⊓ ArithmeticFormulaValues.satisfaction C.domain C.zero C.one C.add C.mul
      (ArithmeticFormulaCertificates.formulaName p) (check (AssignmentLocalization.domainP n))
      (AssignmentLocalization.tupleGraph v) =
    Γ ⊓ ArithmeticFormulaValues.satisfaction (arithmeticCopy C B).domain
      (arithmeticCopy C B).zero (arithmeticCopy C B).one (arithmeticCopy C B).add (arithmeticCopy C B).mul
      (ArithmeticFormulaCertificates.formulaName p) (check (AssignmentLocalization.domainP n))
      (AssignmentLocalization.tupleGraph (fun i => fiber B (v i))) :=
  (BooleanArithmeticFormulaConstruction.satisfaction_eq_formulaTruth C p v hv).trans
    ((formula_copy C B p v hc hC hv).trans
      (BooleanArithmeticFormulaConstruction.satisfaction_eq_formulaTruth (arithmeticCopy C B) p
        (fun i => fiber B (v i)) (fun i => (hv i).trans (fiber_mem_carrier C.domain B (v i)))).symm)

theorem literal_satisfaction_copy (C : Code (CollapseCohen.Algebra I)) (B : bSet (CollapseCohen.Algebra I))
    (p : FormulaTree) {n : ℕ} (v : Fin n → bSet (CollapseCohen.Algebra I)) {Γ : CollapseCohen.Algebra I}
    (hc : Γ ≤ covers C.domain B) (hC : Γ ≤ valid C) (hv : ∀ i, Γ ≤ v i ∈ᴮ C.domain) :
    Γ ⊓ Fol.boolean_realize_bounded_formula (S := V (CollapseCohen.Algebra I))
      (.cons (AssignmentLocalization.tupleGraph v) (.cons (check (AssignmentLocalization.domainP n))
        (.cons (ArithmeticCheckSets.name p.code) (.cons C.mul (.cons C.add (.cons C.one (.cons C.zero (.cons C.domain .nil))))))))
      (Erdos501.FOL.tr Scotts.Arithmetic.Satisfaction.satisfactionFormula) .nil =
    Γ ⊓ Fol.boolean_realize_bounded_formula (S := V (CollapseCohen.Algebra I))
      (.cons (AssignmentLocalization.tupleGraph (fun i => fiber B (v i))) (.cons (check (AssignmentLocalization.domainP n))
        (.cons (ArithmeticCheckSets.name p.code) (.cons (arithmeticCopy C B).mul
          (.cons (arithmeticCopy C B).add (.cons (arithmeticCopy C B).one
            (.cons (arithmeticCopy C B).zero (.cons (arithmeticCopy C B).domain .nil))))))))
      (Erdos501.FOL.tr Scotts.Arithmetic.Satisfaction.satisfactionFormula) .nil :=
  (BooleanArithmeticFormulaConstruction.satisfactionFormula_eq_formulaTruth C p v hv).trans
    ((formula_copy C B p v hc hC hv).trans
      (BooleanArithmeticFormulaConstruction.satisfactionFormula_eq_formulaTruth (arithmeticCopy C B) p
        (fun i => fiber B (v i)) (fun i => (hv i).trans (fiber_mem_carrier C.domain B (v i)))).symm)

end Scotts.Cohen.ProductDefinitionCodes
end Mod_Scotts_Cohen_ProductHereditaryCopyTruth

section Mod_Scotts_Cohen_ProductHereditaryCopyElementarity
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! The entire-fiber copy map satisfies the actual internally quantified
elementary-map formula in the ambient Boolean universe. -/

open Fol bSet Lattice
open scoped Flypitch

namespace Scotts.Cohen.ProductDefinitionCodes

set_option backward.isDefEq.respectTransparency false

open Scotts.Forcing BooleanArithmeticTruth BooleanArithmeticCongruence
open ProductHereditaryCodeCatalogue

variable {I : Type}

theorem carrierMap_elementary (C : Code (CollapseCohen.Algebra I)) (B : bSet (CollapseCohen.Algebra I)) {Γ : CollapseCohen.Algebra I}
    (hc : Γ ≤ covers C.domain B) (hC : Γ ≤ valid C) :
    Γ ≤ ElementaryMapValues.value C (arithmeticCopy C B) (carrierMap C.domain B) := by
  apply ElementaryMapConstruction.value_of_tuples
    C (arithmeticCopy C B) (carrierMap C.domain B) (le_top.trans (carrierMap_function C.domain B))
  intro n p v w Δ hΔ hv _hw hmap
  exact (formula_copy C B p v (hΔ.trans hc) (hΔ.trans hC) hv).trans
    (formula_congr (arithmeticCopy C B) p (fun i => fiber B (v i)) w
      (fun i => bv_symm (((hmap i).trans_eq (pair_mem_carrierMap C.domain B (v i) (w i))).trans inf_le_right)))

theorem carrierMap_elementaryFormula (C : Code (CollapseCohen.Algebra I)) (B : bSet (CollapseCohen.Algebra I)) {Γ : CollapseCohen.Algebra I}
    (hc : Γ ≤ covers C.domain B) (hC : Γ ≤ valid C) :
    Γ ≤ boolean_realize_bounded_formula (S := V (CollapseCohen.Algebra I))
      (.cons (carrierMap C.domain B) (.cons (arithmeticCopy C B).mul (.cons (arithmeticCopy C B).add
        (.cons (arithmeticCopy C B).one (.cons (arithmeticCopy C B).zero (.cons (arithmeticCopy C B).domain
          (.cons C.mul (.cons C.add (.cons C.one (.cons C.zero (.cons C.domain .nil)))))))))))
      (Erdos501.FOL.tr Scotts.Arithmetic.ElementaryMaps.elementaryMapFormula) .nil := by
  rw [ElementaryMapValues.elementaryMapFormula_realize]
  exact carrierMap_elementary C B hc hC

end Scotts.Cohen.ProductDefinitionCodes
end Mod_Scotts_Cohen_ProductHereditaryCopyElementarity


