-- Prove2me | Definitions.hex_e6.hex_75.Def_definable_saturated_scotts_29
-- name    : definable_saturated_scotts_29
-- status  : Definition
-- author  : @kmehltretter82
-- created : 2026-11-30T04:08:04.938784+00:00
-- url     : https://prove2.me/theorems/e675aed8-baa2-54d8-97d9-dedb123edb67
-- title:
--   Definable saturated arithmetic: forcing and category library (part 29)
-- statement:
--   Part 29 of the Collapse-Cohen forcing, internal saturated ultrapower, and hereditary category-obstruction development proving the relative consistency of CH with a definable saturated arithmetic isomorphism type having no ordinal-definable copy.
--
--   Includes topologically ordered modules: Scotts.Cohen.ProductSupportFilterCodes, Scotts.Cohen.RelativeOrbitSelections, Scotts.Forcing.CollapseCatalogueMaps, Scotts.Forcing.CollapseCountableKernels, Scotts.Forcing.CollapseCountableRecursion, Scotts.Forcing.ArithmeticFormulaSoundness, Scotts.Forcing.HereditaryBasicAxioms, Scotts.Forcing.HereditaryRankStages, ... (12 modules).
--
--   **Formalization Note.** Ported under Apache-2.0 from Elliot Glazer's `definable-saturated` (commit `e683bba9e758323b43dd1d6206ed2f6fc9510f06`), reusing `Def_definable_saturated_arithmetic` and `Def_CH_Cohen_Library10`.
-- source:
--   https://github.com/elliotglazer/definable-saturated/tree/e683bba9e758323b43dd1d6206ed2f6fc9510f06/Scotts

import Definitions.hex_5a.hex_8d.Def_definable_saturated_arithmetic
import Definitions.hex_da.hex_77.Def_definable_saturated_erdos501
import Definitions.hex_62.hex_ea.Def_definable_saturated_scotts_28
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

section Mod_Scotts_Cohen_ProductSupportFilterCodes
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Decoding the supported product filter from two parameters

A ground relation relabels the lifted collapse generic, while a ground dense
factor relation reads the Cohen part from one real. Their union, restricted
to the ground support carrier, is exactly the supported generic-filter name.
-/

open Fol bSet collapse_algebra
open scoped Flypitch

namespace Scotts.Cohen.ProductSupportFilterCodes

open Scotts.Forcing DefinablePreimages ProductSupportDefinitions GroundStructure

section Decoder

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

noncomputable def labelGraph {J : Type} (out input : J → PSet) : PSet :=
  .mk J (fun j => PSet.pSet_pair (out j) (input j))

theorem lookup_labelGraph {J : Type} (out input : J → PSet) (H x : bSet β) :
    lookup (check (labelGraph out input)) H x =
      ⨆ j, (x =ᴮ check (out j)) ⊓ (check (input j) ∈ᴮ H) := by
  unfold lookup
  change (⨆ y : bSet β, (⨆ j : J, ⊤ ⊓
    (pair x y =ᴮ check (PSet.pSet_pair (out j) (input j)))) ⊓ (y ∈ᴮ H)) = _
  simp only [top_inf_eq, iSup_inf_eq]
  apply le_antisymm
  · apply iSup_le; intro y
    apply iSup_le; intro j
    apply le_iSup_of_le j
    have he := bv_trans (inf_le_left :
      (pair x y =ᴮ check (PSet.pSet_pair (out j) (input j))) ⊓ (y ∈ᴮ H) ≤ _)
      (le_top.trans check_pset_pair)
    exact le_inf (he.trans eq_of_eq_pair_left)
      (subst_congr_mem_left' (he.trans eq_of_eq_pair_right) inf_le_right)
  · apply iSup_le; intro j
    apply le_iSup_of_le (check (input j))
    apply le_iSup_of_le j
    exact le_inf (bv_trans (pair_congr inf_le_left bv_refl)
      (le_top.trans (bv_symm check_pset_pair))) inf_le_right

noncomputable def decoded (A f g C r : bSet β) : bSet β :=
  comprehend (fun z => lookup f C z ⊔ lookup g r z) A

theorem mem_decoded (A f g C r z : bSet β) :
    z ∈ᴮ decoded A f g C r = (z ∈ᴮ A) ⊓ (lookup f C z ⊔ lookup g r z) :=
  BooleanRelations.mem_comprehend_eq _
    (B_ext_sup (h₁ := lookup_ext f C) (h₂ := lookup_ext g r)) A z

/-- Context: member, candidate, left parameter, real parameter, left graph,
right graph, ground domain. -/
def memberFormula : bounded_formula L_ZFC 7 :=
  bd_and (mem' (bd_var 0) (bd_var 6))
    (bd_or
      (bd_ex (bd_and (mem' (pair' (bd_var 1) (bd_var 0)) (bd_var 5))
        (mem' (bd_var 0) (bd_var 3))))
      (bd_ex (bd_and (mem' (pair' (bd_var 1) (bd_var 0)) (bd_var 6))
        (mem' (bd_var 0) (bd_var 4)))))

def decoderFormula : bounded_formula L_ZFC 6 :=
  bd_and (bd_all (bd_imp (mem' (bd_var 0) (bd_var 1)) memberFormula))
    (bd_all (bd_imp memberFormula (mem' (bd_var 0) (bd_var 1))))

theorem memberFormula_realize (A f g C r z x : bSet β) :
    boolean_realize_bounded_formula (S := V β)
      (.cons x (.cons z (.cons C (.cons r (.cons f (.cons g (.cons A .nil)))))))
      memberFormula .nil = (x ∈ᴮ A) ⊓ (lookup f C x ⊔ lookup g r x) := by
  unfold memberFormula
  erw [boolean_realize_bounded_formula_and, boolean_realize_bounded_formula_or]
  congr 1
  apply congrArg₂ (· ⊔ ·)
  · erw [boolean_realize_bounded_formula_ex]
    apply iSup_congr; intro y
    erw [boolean_realize_bounded_formula_and]
    rfl
  · erw [boolean_realize_bounded_formula_ex]
    apply iSup_congr; intro y
    erw [boolean_realize_bounded_formula_and]
    rfl

theorem decoderFormula_realize (A f g C r z : bSet β) :
    boolean_realize_bounded_formula (S := V β)
      (.cons z (.cons C (.cons r (.cons f (.cons g (.cons A .nil))))))
      decoderFormula .nil = z =ᴮ decoded A f g C r := by
  unfold decoderFormula
  erw [boolean_realize_bounded_formula_and]
  change (⨅ x : bSet β, imp (x ∈ᴮ z)
      (boolean_realize_bounded_formula (S := V β)
        (.cons x (.cons z (.cons C (.cons r (.cons f (.cons g (.cons A .nil)))))))
        memberFormula .nil)) ⊓
    (⨅ x : bSet β, imp
      (boolean_realize_bounded_formula (S := V β)
        (.cons x (.cons z (.cons C (.cons r (.cons f (.cons g (.cons A .nil)))))))
        memberFormula .nil) (x ∈ᴮ z)) = _
  simp only [memberFormula_realize, bv_eq_unfold', mem_decoded]

theorem decoded_congr (A f g C D r s : bSet β) {Γ : β}
    (hC : Γ ≤ C =ᴮ D) (hr : Γ ≤ r =ᴮ s) :
    Γ ≤ decoded A f g C r =ᴮ decoded A f g D s := by
  let z := decoded A f g C r
  let v := DVec.cons z (.cons C (.cons r (.cons f (.cons g (.cons A .nil)))))
  let w := DVec.cons z (.cons D (.cons s (.cons f (.cons g (.cons A .nil)))))
  have hvw : Γ ≤ ⨅ i : Fin 6,
      (V β).eq (v.nth i.val i.isLt) (w.nth i.val i.isLt) := by
    apply le_iInf; intro i
    fin_cases i
    · exact bv_refl
    · exact hC
    · exact hr
    · exact bv_refl
    · exact bv_refl
    · exact bv_refl
  have hv : Γ ≤ boolean_realize_bounded_formula (S := V β) v decoderFormula .nil := by
    change Γ ≤ boolean_realize_bounded_formula (S := V β)
      (.cons z (.cons C (.cons r (.cons f (.cons g (.cons A .nil)))))) decoderFormula .nil
    rw [decoderFormula_realize]
    exact bv_refl
  have h := (le_inf hvw hv).trans
    (boolean_realize_bounded_formula_congr (S := V β) inferInstance v w decoderFormula .nil)
  exact h.trans_eq (decoderFormula_realize A f g D s z)

def pairedBodyFormula : bounded_formula L_ZFC 7 :=
  bd_and (bd_equal (bd_var 3) (pair' (bd_var 1) (bd_var 0)))
    (NativeRenaming.formula decoderFormula ![2, 1, 0, 4, 5, 6])

/-- Context: candidate, ordered pair of parameters, left graph, right graph,
and ground domain. -/
def pairedDecoderFormula : bounded_formula L_ZFC 5 := bd_ex (bd_ex pairedBodyFormula)

set_option backward.isDefEq.respectTransparency false in
theorem pairedBodyFormula_realize (A f g P z C r : bSet β) :
    boolean_realize_bounded_formula (S := V β)
      (.cons r (.cons C (.cons z (.cons P (.cons f (.cons g (.cons A .nil)))))))
      pairedBodyFormula .nil = (P =ᴮ pair C r) ⊓ (z =ᴮ decoded A f g C r) := by
  unfold pairedBodyFormula
  erw [boolean_realize_bounded_formula_and]
  have h := NativeRenaming.formula_realize (S := V β) decoderFormula ![2, 1, 0, 4, 5, 6]
    (.cons r (.cons C (.cons z (.cons P (.cons f (.cons g (.cons A .nil)))))))
    (.cons z (.cons C (.cons r (.cons f (.cons g (.cons A .nil)))))) .nil
    (fun i => by fin_cases i <;> rfl)
  erw [h, decoderFormula_realize]
  rfl

theorem pairedDecoderFormula_realize (A f g C r z : bSet β) :
    boolean_realize_bounded_formula (S := V β)
      (.cons z (.cons (pair C r) (.cons f (.cons g (.cons A .nil)))))
      pairedDecoderFormula .nil = z =ᴮ decoded A f g C r := by
  unfold pairedDecoderFormula
  simp only [boolean_realize_bounded_formula_ex]
  apply le_antisymm
  · apply iSup_le; intro D
    apply iSup_le; intro s
    erw [pairedBodyFormula_realize]
    exact bv_trans inf_le_right (decoded_congr A f g D C s r
      (bv_symm (inf_le_left.trans eq_of_eq_pair_left))
      (bv_symm (inf_le_left.trans eq_of_eq_pair_right)))
  · apply le_iSup_of_le C
    apply le_iSup_of_le r
    erw [pairedBodyFormula_realize]
    exact le_inf bv_refl le_rfl

theorem paired_decoder_definable (A f g : PSet) (C r : bSet β) :
    (⊤ : β) ≤ pureGroundRealValue (pair C r)
      (decoded (check A) (check f) (check g) C r) := by
  apply le_iSup_of_le 3
  apply le_iSup_of_le (.cons f (.cons g (.cons A .nil)))
  apply le_iSup_of_le pairedDecoderFormula
  apply le_inf
  · change (⊤ : β) ≤ boolean_realize_bounded_formula (S := V β)
      (.cons (decoded (check A) (check f) (check g) C r)
        (.cons (pair C r) (.cons (check f) (.cons (check g) (.cons (check A) .nil)))))
      pairedDecoderFormula .nil
    rw [pairedDecoderFormula_realize]
    exact bv_refl
  · apply le_iInf; intro z
    change (⊤ : β) ≤ imp (boolean_realize_bounded_formula (S := V β)
      (.cons z (.cons (pair C r) (.cons (check f) (.cons (check g) (.cons (check A) .nil)))))
      pairedDecoderFormula .nil) (z =ᴮ decoded (check A) (check f) (check g) C r)
    rw [pairedDecoderFormula_realize, ← _root_.deduction]
    exact inf_le_right

end Decoder

variable {I : Type}

local instance productSupportFilterCodesTopology :
    TopologicalSpace (CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals) :=
  Flypitch.collapseSpace CollapseCohen.GroundOmegaOne CollapseCohen.GroundReals

noncomputable def leftGeneric (I : Type) : bSet (CollapseCohen.Algebra I) :=
  homName (CollapseCohen.collapseEmbedding I) genericFilterName

theorem code_mem_leftGeneric (b : 𝔹_collapse.{0}) :
    (check (coefficientCode b) : bSet (CollapseCohen.Algebra I)) ∈ᴮ leftGeneric I =
      CollapseCohen.collapseEmbedding I b := by
  unfold leftGeneric
  rw [← homName_check (CollapseCohen.collapseEmbedding I), homName_mem, code_mem_genericFilterName]

noncomputable def leftGraph (I : Type) : PSet :=
  labelGraph (fun b : 𝔹_collapse.{0} => coefficientCode (CollapseCohen.collapseEmbedding I b))
    coefficientCode

theorem left_lookup_le (c : CollapseCohen.Algebra I) :
    lookup (check (leftGraph I)) (leftGeneric I) (check (coefficientCode c)) ≤ c := by
  rw [leftGraph, lookup_labelGraph]
  apply iSup_le; intro b
  rw [code_mem_leftGeneric]
  by_cases hc : c = CollapseCohen.collapseEmbedding I b
  · rw [hc]
    exact inf_le_right
  · rw [check_bv_eq_bot_of_not_equiv (coefficientCode_equiv.not.mpr hc), bot_inf_eq]
    exact bot_le

theorem left_lookup_collapse (b : 𝔹_collapse.{0}) :
    lookup (check (leftGraph I)) (leftGeneric I)
      (check (coefficientCode (CollapseCohen.collapseEmbedding I b))) =
        CollapseCohen.collapseEmbedding I b := by
  apply le_antisymm (left_lookup_le _)
  rw [leftGraph, lookup_labelGraph]
  apply le_iSup_of_le b
  rw [bv_eq_refl, top_inf_eq, code_mem_leftGeneric]

noncomputable def rightReal (b : ℕ → Algebra I) : bSet (CollapseCohen.Algebra I) :=
  realName (fun n => CollapseCohen.cohenEmbedding I (b n))

theorem rightReal_subset_omega (b : ℕ → Algebra I) :
    (⊤ : CollapseCohen.Algebra I) ≤ rightReal b ⊆ᴮ omega :=
  realName_subset_omega _

noncomputable def rightGraph (S : Set I) (b : ℕ → Algebra I) : PSet :=
  CountableGenericCodes.graph (supportFamily S) (fun n => CollapseCohen.cohenEmbedding I (b n))

theorem right_lookup (S : Set I) (b : ℕ → Algebra I) (c : supportFamily S) :
    lookup (check (rightGraph S b)) (rightReal b) (check (coefficientCode c.val)) =
      ⨆ n : {n : ℕ // CollapseCohen.cohenEmbedding I (b n) ≤ c.val},
        CollapseCohen.cohenEmbedding I (b n.val) := by
  rw [rightGraph, CountableGenericCodes.lookup_graph]
  change (⨆ n : {n : ℕ // CollapseCohen.cohenEmbedding I (b n) ≤ c.val},
    nameBits (realName (fun k => CollapseCohen.cohenEmbedding I (b k))) n.val) = _
  simp only [nameBits_realName]

theorem right_lookup_le (S : Set I) (b : ℕ → Algebra I) (c : supportFamily S) :
    lookup (check (rightGraph S b)) (rightReal b) (check (coefficientCode c.val)) ≤ c.val := by
  rw [right_lookup]
  exact iSup_le fun n => n.property

theorem combined_lookup (S : Set I) (b : ℕ → Algebra I)
    (hb : ∀ c : coordinateFactor S, (⨆ n : {n : ℕ // b n ≤ c.val}, b n.val) = c.val)
    (c : supportFamily S) :
    lookup (check (leftGraph I)) (leftGeneric I) (check (coefficientCode c.val)) ⊔
      lookup (check (rightGraph S b)) (rightReal b) (check (coefficientCode c.val)) = c.val := by
  apply le_antisymm (sup_le (left_lookup_le c.val) (right_lookup_le S b c))
  rcases c.property with ⟨v, hv⟩ | ⟨v, hv⟩
  · apply le_sup_of_le_left
    rw [← hv, left_lookup_collapse]
  · apply le_sup_of_le_right
    rw [right_lookup]
    have hle : CollapseCohen.cohenEmbedding I v.val ≤
        ⨆ n : {n : ℕ // CollapseCohen.cohenEmbedding I (b n) ≤ c.val},
          CollapseCohen.cohenEmbedding I (b n.val) := by
      rw [← hb v, map_iSup]
      apply iSup_le; intro n
      exact le_iSup_of_le ⟨n.val, (OrderHomClass.monotone
        (CollapseCohen.cohenEmbedding I) n.property).trans_eq hv⟩ le_rfl
    exact hv ▸ hle

/-- The decoder gives the very same actual name, not merely a suggested
external coding of its interpreted set. -/
theorem decoded_eq_supportFilter (S : Set I) (b : ℕ → Algebra I)
    (hb : ∀ c : coordinateFactor S, (⨆ n : {n : ℕ // b n ≤ c.val}, b n.val) = c.val) :
    decoded (check (CountableGenericCodes.carrier (supportFamily S)))
      (check (leftGraph I)) (check (rightGraph S b)) (leftGeneric I) (rightReal b) =
        supportFilter S := by
  change bSet.mk (supportFamily S) (fun c => check (coefficientCode c.val))
    (fun c => (lookup (check (leftGraph I)) (leftGeneric I) (check (coefficientCode c.val)) ⊔
      lookup (check (rightGraph S b)) (rightReal b) (check (coefficientCode c.val))) ⊓ ⊤) = _
  simp only [inf_top_eq, combined_lookup S b hb]
  rfl

theorem exists_decoder (S : Set I) (hS : S.Countable) :
    ∃ b : ℕ → Algebra I, (⊤ : CollapseCohen.Algebra I) ≤ rightReal b ⊆ᴮ omega ∧
      decoded (check (CountableGenericCodes.carrier (supportFamily S)))
        (check (leftGraph I)) (check (rightGraph S b)) (leftGeneric I) (rightReal b) =
          supportFilter S := by
  obtain ⟨b, hb⟩ := exists_countable_dense_factor S hS
  exact ⟨b, rightReal_subset_omega b, decoded_eq_supportFilter S b hb⟩

/-- The distinguished parameter is explicitly an ordered pair, consisting
of the lifted canonical collapse generic and one actual Cohen-factor real.
The supported filter is literally first-order definable from that pair and
three specified ground sets. -/
theorem exists_real_supportFilter_definition (S : Set I) (hS : S.Countable) :
    ∃ r : bSet (CollapseCohen.Algebra I),
      (⊤ : CollapseCohen.Algebra I) ≤ r ⊆ᴮ omega ∧
      (⊤ : CollapseCohen.Algebra I) ≤
        pureGroundRealValue (pair (leftGeneric I) r) (supportFilter S) := by
  obtain ⟨b, hb⟩ := exists_countable_dense_factor S hS
  refine ⟨rightReal b, rightReal_subset_omega b, ?_⟩
  have h := paired_decoder_definable (CountableGenericCodes.carrier (supportFamily S))
    (leftGraph I) (rightGraph S b) (leftGeneric I) (rightReal b)
  rwa [decoded_eq_supportFilter S b hb] at h

end Scotts.Cohen.ProductSupportFilterCodes
end Mod_Scotts_Cohen_ProductSupportFilterCodes

section Mod_Scotts_Cohen_RelativeOrbitSelections
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Actual catalogue selections for signed relative orbit conditions

A covered positive or negative orbit condition is realized by an actual
catalogue-valued collapse name. The selected relative automorphism is glued
over its label partition; equality of orbit values on each label also
preserves their Boolean complements.
-/

open bSet collapse_algebra
open scoped Flypitch

namespace Scotts.Cohen.RelativeOrbitSelections

open Scotts.Forcing ProductRelativeAutomorphisms ProductRelativeOrbit
open CollapsedRequirementSchedule CollapsedTemplateSelections

variable {I C : Type}

/-- The selected action inherits any common value of all its columns, on
an arbitrary element of the full product algebra. -/
theorem select_apply_of_forall (hC : Cardinal.mk C ≤ Cardinal.continuum)
    (Q : C → RelativeGroup I) (e : bSet 𝔹_collapse.{0})
    (he : (⊤ : 𝔹_collapse.{0}) ≤ e ∈ᴮ check (catalogue hC))
    (b c : CollapseCohen.Algebra I) (hQ : ∀ l, (Q l).val b = c) :
    (select hC Q e he).val b = c := by
  apply PartitionAutomorphisms.eq_of_cuts
    (fun l => CollapseCohen.collapseEmbedding I (label hC e l))
    (image_partition_cover (CollapseCohen.collapseEmbedding I) (label hC e)
      (labels_cover hC e he))
  intro l
  exact (select_cut hC Q e he l le_rfl b).trans
    (congrArg (fun z => CollapseCohen.collapseEmbedding I (label hC e l) ⊓ z) (hQ l))

/-- Left multiplication preserves the orbit comparison between a selected
map and its decoded column, on that column's whole equality value. -/
theorem select_orbitEq_mul_cut (hC : Cardinal.mk C ≤ Cardinal.continuum)
    (Q : C → RelativeGroup I) (e : bSet 𝔹_collapse.{0})
    (he : (⊤ : 𝔹_collapse.{0}) ≤ e ∈ᴮ check (catalogue hC))
    (u : RelativeGroup I) (x : bSet (CollapseCohen.Algebra I)) (c : C) :
    label hC e c ⊓ orbitEq (CollapseCohen.collapseEmbedding I) x (u * select hC Q e he) 1 =
      label hC e c ⊓ orbitEq (CollapseCohen.collapseEmbedding I) x (u * Q c) 1 := by
  have hs := orbitEq_mul_left (CollapseCohen.collapseEmbedding I) x u (select hC Q e he) u⁻¹
  have hc := orbitEq_mul_left (CollapseCohen.collapseEmbedding I) x u (Q c) u⁻¹
  simp only [mul_inv_cancel] at hs hc
  rw [hs, hc]
  exact glue_orbitEq_cut (CollapseCohen.collapseEmbedding I) x (label hC e)
    (labels_disjoint hC e) (labels_cover hC e he) Q c u⁻¹

/-- Signed orbit values agree on a decoded branch, for either Boolean sign. -/
theorem select_signed_orbitEq_cut (hC : Cardinal.mk C ≤ Cardinal.continuum)
    (Q : C → RelativeGroup I) (e : bSet 𝔹_collapse.{0})
    (he : (⊤ : 𝔹_collapse.{0}) ≤ e ∈ᴮ check (catalogue hC))
    (u : RelativeGroup I) (x : bSet (CollapseCohen.Algebra I)) (ε : Bool) (c : C) :
    label hC e c ⊓ (if ε then
      orbitEq (CollapseCohen.collapseEmbedding I) x (u * select hC Q e he) 1 else
      (orbitEq (CollapseCohen.collapseEmbedding I) x (u * select hC Q e he) 1)ᶜ) =
    label hC e c ⊓ (if ε then
      orbitEq (CollapseCohen.collapseEmbedding I) x (u * Q c) 1 else
      (orbitEq (CollapseCohen.collapseEmbedding I) x (u * Q c) 1)ᶜ) := by
  have hcut := select_orbitEq_mul_cut hC Q e he u x c
  cases ε with
  | false =>
    have hh := congrArg (fun z => label hC e c ⊓ zᶜ) hcut
    simpa only [Bool.false_eq_true, ↓reduceIte, compl_inf, inf_sup_left,
      inf_compl_eq_bot, bot_sup_eq] using hh
  | true => simpa only [↓reduceIte] using hcut

/-- A covered signed orbit condition has an actual catalogue-valued
selection satisfying it on the full retained left condition. -/
theorem exists_actual_signed_selection [Nonempty C]
    (hC : Cardinal.mk C ≤ Cardinal.continuum) (Q : C → RelativeGroup I)
    (u : RelativeGroup I) (x : bSet (CollapseCohen.Algebra I))
    (a : 𝔹_collapse.{0}) (ε : Bool)
    (hcover : a ≤ ⨆ c, if ε then
      orbitEq (CollapseCohen.collapseEmbedding I) x (u * Q c) 1 else
      (orbitEq (CollapseCohen.collapseEmbedding I) x (u * Q c) 1)ᶜ) :
    ∃ (e : bSet 𝔹_collapse.{0}) (he : (⊤ : 𝔹_collapse.{0}) ≤ e ∈ᴮ check (catalogue hC)),
      a ≤ if ε then orbitEq (CollapseCohen.collapseEmbedding I) x (u * select hC Q e he) 1
        else (orbitEq (CollapseCohen.collapseEmbedding I) x (u * select hC Q e he) 1)ᶜ := by
  classical
  let S : C → 𝔹_collapse.{0} := fun c => if ε then
    orbitEq (CollapseCohen.collapseEmbedding I) x (u * Q c) 1 else
    (orbitEq (CollapseCohen.collapseEmbedding I) x (u * Q c) 1)ᶜ
  let W : C → 𝔹_collapse.{0} := fun c => S c ⊔ aᶜ
  have hW : (⊤ : 𝔹_collapse.{0}) ≤ ⨆ c, W c := by
    have ha : a ≤ ⨆ c, W c := hcover.trans (iSup_mono (fun _ => le_sup_left))
    have hcompl : aᶜ ≤ ⨆ c, W c :=
      le_iSup_of_le (Classical.choice inferInstance) le_sup_right
    simpa only [sup_compl_eq_top] using sup_le ha hcompl
  let e := CatalogueWitnessKernels.selectName hC W hW
  have he : (⊤ : 𝔹_collapse.{0}) ≤ e ∈ᴮ check (catalogue hC) :=
    CatalogueWitnessKernels.selectName_mem hC W hW
  have hlabel (c : C) : a ⊓ label hC e c ≤ S c := by
    have hw : label hC e c ≤ W c := CatalogueWitnessKernels.selectName_label_le hC W hW c
    have hh := inf_le_inf_left a hw
    change a ⊓ label hC e c ≤ a ⊓ (S c ⊔ aᶜ) at hh
    rw [inf_sup_left, inf_compl_eq_bot, sup_bot_eq] at hh
    exact hh.trans inf_le_right
  refine ⟨e, he, ?_⟩
  have ha : a = ⨆ c, a ⊓ label hC e c := by
    rw [← inf_iSup_eq, labels_cover hC e he, inf_top_eq]
  rw [ha]
  apply iSup_le
  intro c
  exact ((le_inf inf_le_right (hlabel c)).trans_eq
    (select_signed_orbitEq_cut hC Q e he u x ε c).symm).trans inf_le_right

end Scotts.Cohen.RelativeOrbitSelections
end Mod_Scotts_Cohen_RelativeOrbitSelections

section Mod_Scotts_Forcing_CollapseCatalogueMaps
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Relabelling actual collapse names between checked ground catalogues.
The operation is evaluated on local ground readings; it does not choose one
ground value for a mixed name. -/

open bSet Lattice collapse_algebra
open scoped Flypitch

namespace Scotts.Forcing.CollapseCatalogueMaps

open Scotts.Cohen.CollapsedRequirementSchedule
open CollapseCountableOperations

variable {α δ ε : Type}

noncomputable def map (hα : Cardinal.mk α ≤ Cardinal.continuum)
    (hδ : Cardinal.mk δ ≤ Cardinal.continuum) (f : α → δ)
    (x : bSet 𝔹_collapse.{0}) (hx : (⊤ : 𝔹_collapse.{0}) ≤ x ∈ᴮ check (catalogue hα)) :
    bSet 𝔹_collapse.{0} :=
  resultName hα hδ (fun a : Unit → α => f (a ())) (fun _ : Unit => x) (fun _ => hx)

theorem map_mem (hα : Cardinal.mk α ≤ Cardinal.continuum)
    (hδ : Cardinal.mk δ ≤ Cardinal.continuum) (f : α → δ)
    (x : bSet 𝔹_collapse.{0}) (hx : (⊤ : 𝔹_collapse.{0}) ≤ x ∈ᴮ check (catalogue hα)) :
    (⊤ : 𝔹_collapse.{0}) ≤ map hα hδ f x hx ∈ᴮ check (catalogue hδ) :=
  resultName_mem hα hδ _ _ _

theorem map_computes (hα : Cardinal.mk α ≤ Cardinal.continuum)
    (hδ : Cardinal.mk δ ≤ Cardinal.continuum) (f : α → δ)
    (x : bSet 𝔹_collapse.{0}) (hx : (⊤ : 𝔹_collapse.{0}) ≤ x ∈ᴮ check (catalogue hα))
    (a : α) {Γ : 𝔹_collapse.{0}} (ha : Γ ≤ x =ᴮ check (code hα a)) :
    Γ ≤ map hα hδ f x hx =ᴮ check (code hδ (f a)) :=
  resultName_computes hα hδ _ _ _ (fun _ : Unit => a) (fun _ => ha)

theorem map_congr (hα : Cardinal.mk α ≤ Cardinal.continuum)
    (hδ : Cardinal.mk δ ≤ Cardinal.continuum) (f : α → δ)
    (x y : bSet 𝔹_collapse.{0})
    (hx : (⊤ : 𝔹_collapse.{0}) ≤ x ∈ᴮ check (catalogue hα))
    (hy : (⊤ : 𝔹_collapse.{0}) ≤ y ∈ᴮ check (catalogue hα))
    {Γ : 𝔹_collapse.{0}} (hxy : Γ ≤ x =ᴮ y) :
    Γ ≤ map hα hδ f x hx =ᴮ map hα hδ f y hy := by
  apply FiniteCheck.le_of_locally_le
  intro Δ hΔ hΔΓ
  obtain ⟨a, Θ, hΘ, hΘΔ, ha⟩ := exists_local_decode hα x hΔ (le_top.trans hx)
  have hya : Θ ≤ y =ᴮ check (code hα a) :=
    bv_trans (bv_symm ((hΘΔ.trans hΔΓ).trans hxy)) ha
  exact ⟨Θ, hΘ, hΘΔ, bv_trans (map_computes hα hδ f x hx a ha)
    (bv_symm (map_computes hα hδ f y hy a hya))⟩

theorem map_comp (hα : Cardinal.mk α ≤ Cardinal.continuum)
    (hδ : Cardinal.mk δ ≤ Cardinal.continuum) (hε : Cardinal.mk ε ≤ Cardinal.continuum)
    (f : α → δ) (g : δ → ε) (x : bSet 𝔹_collapse.{0})
    (hx : (⊤ : 𝔹_collapse.{0}) ≤ x ∈ᴮ check (catalogue hα)) :
    (⊤ : 𝔹_collapse.{0}) ≤
      map hδ hε g (map hα hδ f x hx) (map_mem hα hδ f x hx) =ᴮ
        map hα hε (g ∘ f) x hx := by
  apply FiniteCheck.le_of_locally_le
  intro Γ hΓ _
  obtain ⟨a, Δ, hΔ, hΔΓ, ha⟩ := exists_local_decode hα x hΓ (le_top.trans hx)
  refine ⟨Δ, hΔ, hΔΓ, ?_⟩
  exact bv_trans
    (map_computes hδ hε g _ (map_mem hα hδ f x hx) (f a) (map_computes hα hδ f x hx a ha))
    (bv_symm (map_computes hα hε (g ∘ f) x hx a ha))

theorem map_id (hα : Cardinal.mk α ≤ Cardinal.continuum)
    (x : bSet 𝔹_collapse.{0}) (hx : (⊤ : 𝔹_collapse.{0}) ≤ x ∈ᴮ check (catalogue hα)) :
    (⊤ : 𝔹_collapse.{0}) ≤ map hα hα id x hx =ᴮ x := by
  apply FiniteCheck.le_of_locally_le
  intro Γ hΓ _
  obtain ⟨a, Δ, hΔ, hΔΓ, ha⟩ := exists_local_decode hα x hΓ (le_top.trans hx)
  exact ⟨Δ, hΔ, hΔΓ, bv_trans (map_computes hα hα id x hx a ha) (bv_symm ha)⟩

end Scotts.Forcing.CollapseCatalogueMaps
end Mod_Scotts_Forcing_CollapseCatalogueMaps

section Mod_Scotts_Forcing_CollapseCountableKernels
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Countable operations with Boolean-name outputs

A locally grounded input tuple may produce a mixed output name, rather than
a ground catalogue entry. This allows a local relative construction to choose
different witnesses on different collapse conditions. The output is assembled
using the maximum principle, with exact computation on every grounding branch.
-/

open bSet Lattice collapse_algebra
open scoped Flypitch

namespace Scotts.Forcing.CollapseCountableKernels

open Scotts.Cohen.CollapsedRequirementSchedule CollapseCountableOperations

universe v
variable {J : Type v} {α δ : Type}

noncomputable def outputValue (hα : Cardinal.mk α ≤ Cardinal.continuum)
    (F : (J → α) → bSet 𝔹_collapse.{0}) (e : J → bSet 𝔹_collapse.{0})
    (y : bSet 𝔹_collapse.{0}) : 𝔹_collapse.{0} :=
  ⨆ a : J → α, branch hα e a ⊓ (y =ᴮ F a)

theorem outputValue_ext (hα : Cardinal.mk α ≤ Cardinal.continuum)
    (F : (J → α) → bSet 𝔹_collapse.{0}) (e : J → bSet 𝔹_collapse.{0}) :
    B_ext (outputValue hα F e) :=
  B_ext_iSup (h := fun _ => B_ext_inf B_ext_const B_ext_bv_eq_left)

theorem outputValue_on_branch (hα : Cardinal.mk α ≤ Cardinal.continuum)
    (F : (J → α) → bSet 𝔹_collapse.{0}) (e : J → bSet 𝔹_collapse.{0})
    (y : bSet 𝔹_collapse.{0}) (a : J → α) :
    branch hα e a ⊓ outputValue hα F e y ≤ y =ᴮ F a := by
  unfold outputValue
  rw [inf_iSup_eq]
  apply iSup_le
  intro b
  by_cases hab : a = b
  · subst b
    exact inf_le_right.trans inf_le_right
  · exact ((le_inf inf_le_left (inf_le_right.trans inf_le_left)).trans
      (branch_disjoint hα e hab)).trans bot_le

theorem exists_output [Countable J] (hα : Cardinal.mk α ≤ Cardinal.continuum)
    (F : (J → α) → bSet 𝔹_collapse.{0}) (e : J → bSet 𝔹_collapse.{0})
    (he : ∀ j, (⊤ : 𝔹_collapse.{0}) ≤ e j ∈ᴮ check (catalogue hα)) :
    ∃ y : bSet 𝔹_collapse.{0}, (⊤ : 𝔹_collapse.{0}) ≤ outputValue hα F e y := by
  apply exists_convert ?_ (outputValue_ext hα F e)
  apply (branches_cover hα e he).trans
  apply iSup_le
  intro a
  exact le_iSup_of_le (F a) (le_iSup_of_le a (le_inf le_rfl bv_refl))

noncomputable def resultName [Countable J] (hα : Cardinal.mk α ≤ Cardinal.continuum)
    (F : (J → α) → bSet 𝔹_collapse.{0}) (e : J → bSet 𝔹_collapse.{0})
    (he : ∀ j, (⊤ : 𝔹_collapse.{0}) ≤ e j ∈ᴮ check (catalogue hα)) :
    bSet 𝔹_collapse.{0} := (exists_output hα F e he).choose

theorem resultName_value [Countable J] (hα : Cardinal.mk α ≤ Cardinal.continuum)
    (F : (J → α) → bSet 𝔹_collapse.{0}) (e : J → bSet 𝔹_collapse.{0})
    (he : ∀ j, (⊤ : 𝔹_collapse.{0}) ≤ e j ∈ᴮ check (catalogue hα)) :
    (⊤ : 𝔹_collapse.{0}) ≤ outputValue hα F e (resultName hα F e he) :=
  (exists_output hα F e he).choose_spec

theorem resultName_computes [Countable J] (hα : Cardinal.mk α ≤ Cardinal.continuum)
    (F : (J → α) → bSet 𝔹_collapse.{0}) (e : J → bSet 𝔹_collapse.{0})
    (he : ∀ j, (⊤ : 𝔹_collapse.{0}) ≤ e j ∈ᴮ check (catalogue hα))
    (a : J → α) {Γ : 𝔹_collapse.{0}}
    (ha : ∀ j, Γ ≤ e j =ᴮ check (code hα (a j))) :
    Γ ≤ resultName hα F e he =ᴮ F a :=
  (le_inf (le_iInf ha) (le_top.trans (resultName_value hα F e he))).trans
    (outputValue_on_branch hα F e _ a)

/-- Catalogue totality of each kernel value passes to the actual output. -/
theorem resultName_mem [Countable J] (hα : Cardinal.mk α ≤ Cardinal.continuum)
    (hδ : Cardinal.mk δ ≤ Cardinal.continuum)
    (F : (J → α) → bSet 𝔹_collapse.{0})
    (hF : ∀ a, (⊤ : 𝔹_collapse.{0}) ≤ F a ∈ᴮ check (catalogue hδ))
    (e : J → bSet 𝔹_collapse.{0})
    (he : ∀ j, (⊤ : 𝔹_collapse.{0}) ≤ e j ∈ᴮ check (catalogue hα)) :
    (⊤ : 𝔹_collapse.{0}) ≤ resultName hα F e he ∈ᴮ check (catalogue hδ) := by
  apply (branches_cover hα e he).trans
  apply iSup_le
  intro a
  exact subst_congr_mem_left'
    (bv_symm (resultName_computes hα F e he a (fun j => iInf_le _ j)))
    (le_top.trans (hF a))

theorem resultName_unique [Countable J] (hα : Cardinal.mk α ≤ Cardinal.continuum)
    (F : (J → α) → bSet 𝔹_collapse.{0}) (e : J → bSet 𝔹_collapse.{0})
    (he : ∀ j, (⊤ : 𝔹_collapse.{0}) ≤ e j ∈ᴮ check (catalogue hα))
    (z : bSet 𝔹_collapse.{0})
    (hz : ∀ a, branch hα e a ≤ z =ᴮ F a) :
    (⊤ : 𝔹_collapse.{0}) ≤ z =ᴮ resultName hα F e he := by
  apply (branches_cover hα e he).trans
  apply iSup_le
  intro a
  exact bv_trans (hz a)
    (bv_symm (resultName_computes hα F e he a (fun j => iInf_le _ j)))

/-- Extensionality retains the original condition, both for input equality
and for the possibly mixed kernel outputs. -/
theorem resultName_congr [Countable J] (hα : Cardinal.mk α ≤ Cardinal.continuum)
    (F G : (J → α) → bSet 𝔹_collapse.{0}) (e f : J → bSet 𝔹_collapse.{0})
    (he : ∀ j, (⊤ : 𝔹_collapse.{0}) ≤ e j ∈ᴮ check (catalogue hα))
    (hf : ∀ j, (⊤ : 𝔹_collapse.{0}) ≤ f j ∈ᴮ check (catalogue hα))
    {Γ : 𝔹_collapse.{0}} (hef : ∀ j, Γ ≤ e j =ᴮ f j)
    (hFG : ∀ a, Γ ≤ F a =ᴮ G a) :
    Γ ≤ resultName hα F e he =ᴮ resultName hα G f hf := by
  apply FiniteCheck.le_of_locally_le
  intro Δ hΔ hΔΓ
  obtain ⟨a, Θ, hΘ, hΘΔ, ha⟩ :=
    Scotts.Cohen.CollapsedRequirementPrefixes.exists_local_decode_countable
      hα e hΔ (fun j => le_top.trans (he j))
  have hb : ∀ j, Θ ≤ f j =ᴮ check (code hα (a j)) :=
    fun j => bv_trans (bv_symm ((hΘΔ.trans hΔΓ).trans (hef j))) (ha j)
  exact ⟨Θ, hΘ, hΘΔ, bv_trans (resultName_computes hα F e he a ha)
    (bv_trans ((hΘΔ.trans hΔΓ).trans (hFG a))
      (bv_symm (resultName_computes hα G f hf a hb)))⟩

end Scotts.Forcing.CollapseCountableKernels
end Mod_Scotts_Forcing_CollapseCountableKernels

section Mod_Scotts_Forcing_CollapseCountableRecursion
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Recursion with countable predecessor sets in the collapse Boolean universe

Each input and output is an actual Boolean name taking values in a checked
ground catalogue. At a stage, the collapse can simultaneously read its input
and its countably many preceding outputs; the native step is evaluated on
these branches by `resultName`. Well-founded recursion is performed on the
subtype of total catalogue names, so totality is maintained at every stage.

The comparison with native recursion is local: one condition must ground all
inputs through the stage in question. No native grounding of the entire
possibly uncountable input sequence is asserted.
-/

open bSet Lattice collapse_algebra
open scoped Flypitch

namespace Scotts.Forcing.CollapseCountableRecursion

open Scotts.Cohen.CollapsedRequirementSchedule
open CollapseCountableOperations

universe v
variable {α : Type} {ι : Type v}

/-- Actual names which take values in the catalogue at top Boolean value. -/
abbrev TotalName (hα : Cardinal.mk α ≤ Cardinal.continuum) :=
  {x : bSet 𝔹_collapse.{0} //
    (⊤ : 𝔹_collapse.{0}) ≤ x ∈ᴮ check (catalogue hα)}

section Steps

variable [LinearOrder ι] [∀ i : ι, Countable (Set.Iio i)]

/-- The current input and the already constructed outputs form a countable
input tuple. -/
noncomputable def step
    (hα : Cardinal.mk α ≤ Cardinal.continuum)
    (u : ι → bSet 𝔹_collapse.{0})
    (hu : ∀ i, (⊤ : 𝔹_collapse.{0}) ≤ u i ∈ᴮ check (catalogue hα))
    (F : ∀ i : ι, α → (Set.Iio i → α) → α)
    (i : ι) (prev : ∀ j, j < i → TotalName hα) : TotalName hα := by
  let e : Option (Set.Iio i) → bSet 𝔹_collapse.{0} :=
    fun o => o.elim (u i) (fun j => (prev j.val j.property).val)
  have he : ∀ j, (⊤ : 𝔹_collapse.{0}) ≤ e j ∈ᴮ check (catalogue hα) := by
    intro j
    cases j with
    | none => exact hu i
    | some j => exact (prev j.val j.property).property
  let op : (Option (Set.Iio i) → α) → α :=
    fun a => F i (a none) (fun j => a (some j))
  exact ⟨resultName hα hα op e he, resultName_mem hα hα op e he⟩

/-- Every grounding of the stage's input and all preceding outputs gives the
specified native computation on the same condition. -/
theorem step_computes
    (hα : Cardinal.mk α ≤ Cardinal.continuum)
    (u : ι → bSet 𝔹_collapse.{0})
    (hu : ∀ i, (⊤ : 𝔹_collapse.{0}) ≤ u i ∈ᴮ check (catalogue hα))
    (F : ∀ i : ι, α → (Set.Iio i → α) → α)
    (i : ι) (prev : ∀ j, j < i → TotalName hα)
    (a : α) (b : Set.Iio i → α) {Γ : 𝔹_collapse.{0}}
    (ha : Γ ≤ u i =ᴮ check (code hα a))
    (hb : ∀ j : Set.Iio i,
      Γ ≤ (prev j.val j.property).val =ᴮ check (code hα (b j))) :
    Γ ≤ (step hα u hu F i prev).val =ᴮ check (code hα (F i a b)) := by
  let e : Option (Set.Iio i) → bSet 𝔹_collapse.{0} :=
    fun o => o.elim (u i) (fun j => (prev j.val j.property).val)
  have he : ∀ j, (⊤ : 𝔹_collapse.{0}) ≤ e j ∈ᴮ check (catalogue hα) := by
    intro j
    cases j with
    | none => exact hu i
    | some j => exact (prev j.val j.property).property
  let op : (Option (Set.Iio i) → α) → α :=
    fun c => F i (c none) (fun j => c (some j))
  exact resultName_computes hα hα op e he (fun o => o.elim a b) (by
    intro j
    cases j with
    | none => exact ha
    | some j => exact hb j)

end Steps

section Recursion

variable [LinearOrder ι] [WellFoundedLT ι]
  [∀ i : ι, Countable (Set.Iio i)]

/-- Well-founded recursion in total catalogue names, not a native decoding of
the possibly uncountable input sequence. -/
noncomputable def stage
    (hα : Cardinal.mk α ≤ Cardinal.continuum)
    (u : ι → bSet 𝔹_collapse.{0})
    (hu : ∀ i, (⊤ : 𝔹_collapse.{0}) ≤ u i ∈ᴮ check (catalogue hα))
    (F : ∀ i : ι, α → (Set.Iio i → α) → α) : ι → TotalName hα :=
  wellFounded_lt.fix (step hα u hu F)

theorem stage_eq
    (hα : Cardinal.mk α ≤ Cardinal.continuum)
    (u : ι → bSet 𝔹_collapse.{0})
    (hu : ∀ i, (⊤ : 𝔹_collapse.{0}) ≤ u i ∈ᴮ check (catalogue hα))
    (F : ∀ i : ι, α → (Set.Iio i → α) → α) (i : ι) :
    stage hα u hu F i =
      step hα u hu F i (fun j _ => stage hα u hu F j) :=
  WellFounded.fix_eq _ _ _

theorem stage_mem
    (hα : Cardinal.mk α ≤ Cardinal.continuum)
    (u : ι → bSet 𝔹_collapse.{0})
    (hu : ∀ i, (⊤ : 𝔹_collapse.{0}) ≤ u i ∈ᴮ check (catalogue hα))
    (F : ∀ i : ι, α → (Set.Iio i → α) → α) (i : ι) :
    (⊤ : 𝔹_collapse.{0}) ≤ (stage hα u hu F i).val ∈ᴮ check (catalogue hα) :=
  (stage hα u hu F i).property

theorem stage_computes
    (hα : Cardinal.mk α ≤ Cardinal.continuum)
    (u : ι → bSet 𝔹_collapse.{0})
    (hu : ∀ i, (⊤ : 𝔹_collapse.{0}) ≤ u i ∈ᴮ check (catalogue hα))
    (F : ∀ i : ι, α → (Set.Iio i → α) → α)
    (i : ι) (a : α) (b : Set.Iio i → α) {Γ : 𝔹_collapse.{0}}
    (ha : Γ ≤ u i =ᴮ check (code hα a))
    (hb : ∀ j : Set.Iio i,
      Γ ≤ (stage hα u hu F j.val).val =ᴮ check (code hα (b j))) :
    Γ ≤ (stage hα u hu F i).val =ᴮ check (code hα (F i a b)) := by
  rw [stage_eq hα u hu F i]
  exact step_computes hα u hu F i _ a b ha hb

/-- Native comparison recursion. This is not asserted to decode the entire
Boolean sequence; the comparison theorem has an explicit prefix hypothesis. -/
noncomputable def nativeStage
    (F : ∀ i : ι, α → (Set.Iio i → α) → α) (a : ι → α) : ι → α :=
  wellFounded_lt.fix
    (fun i prev => F i (a i) (fun j => prev j.val j.property))

omit [∀ i : ι, Countable (Set.Iio i)] in
theorem nativeStage_eq
    (F : ∀ i : ι, α → (Set.Iio i → α) → α) (a : ι → α) (i : ι) :
    nativeStage F a i = F i (a i) (fun j => nativeStage F a j.val) :=
  WellFounded.fix_eq _ _ _

/-- Grounding every input through a stage on one condition identifies that
stage with the native recursion on the same condition. -/
theorem stage_eq_native_on_prefix
    (hα : Cardinal.mk α ≤ Cardinal.continuum)
    (u : ι → bSet 𝔹_collapse.{0})
    (hu : ∀ i, (⊤ : 𝔹_collapse.{0}) ≤ u i ∈ᴮ check (catalogue hα))
    (F : ∀ i : ι, α → (Set.Iio i → α) → α)
    (a : ι → α) (i : ι) {Γ : 𝔹_collapse.{0}}
    (ha : ∀ j, j ≤ i → Γ ≤ u j =ᴮ check (code hα (a j))) :
    Γ ≤ (stage hα u hu F i).val =ᴮ check (code hα (nativeStage F a i)) := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rw [nativeStage_eq]
    apply stage_computes hα u hu F i (a i) _ (ha i le_rfl)
    intro j
    apply ih j.val j.property
    intro k hk
    exact ha k (hk.trans j.property.le)

/-- Each fixed prefix can be read on a stronger positive condition, and every
output through that prefix then agrees with native recursion. The native
family outside this prefix is merely an arbitrary extension of the reading. -/
theorem exists_local_native_prefix
    (hα : Cardinal.mk α ≤ Cardinal.continuum)
    (u : ι → bSet 𝔹_collapse.{0})
    (hu : ∀ i, (⊤ : 𝔹_collapse.{0}) ≤ u i ∈ᴮ check (catalogue hα))
    (F : ∀ i : ι, α → (Set.Iio i → α) → α)
    (i : ι) {Γ : 𝔹_collapse.{0}} (hΓ : ⊥ < Γ) :
    ∃ (a : ι → α) (Δ : 𝔹_collapse.{0}), ⊥ < Δ ∧ Δ ≤ Γ ∧
      (∀ j, j ≤ i → Δ ≤ u j =ᴮ check (code hα (a j))) ∧
      ∀ j, j ≤ i →
        Δ ≤ (stage hα u hu F j).val =ᴮ check (code hα (nativeStage F a j)) := by
  classical
  have hcount : (Set.Iic i).Countable := by
    rw [← Set.Iio_insert]
    exact (Set.to_countable (Set.Iio i)).insert i
  let : Countable (Set.Iic i) := hcount.to_subtype
  obtain ⟨b, Δ, hΔ, hΔΓ, hb⟩ :=
    Scotts.Cohen.CollapsedRequirementPrefixes.exists_local_decode_countable
      hα (fun j : Set.Iic i => u j.val) hΓ (fun j => le_top.trans (hu j.val))
  let a : ι → α := fun j => if h : j ≤ i then b ⟨j, h⟩ else b ⟨i, le_rfl⟩
  have ha : ∀ j, j ≤ i → Δ ≤ u j =ᴮ check (code hα (a j)) := by
    intro j hj
    simpa only [a, dif_pos hj] using hb ⟨j, hj⟩
  refine ⟨a, Δ, hΔ, hΔΓ, ha, ?_⟩
  intro j hj
  exact stage_eq_native_on_prefix hα u hu F a j
    (fun k hk => ha k (hk.trans hj))

end Recursion

end Scotts.Forcing.CollapseCountableRecursion
end Mod_Scotts_Forcing_CollapseCountableRecursion

section Mod_Scotts_Forcing_ArithmeticFormulaSoundness
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Soundness of arbitrary genuine arithmetic satisfaction certificates in the Boolean universe. -/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.ArithmeticFormulaSoundness

open ArithmeticCheckSets ArithmeticCertificateValues ArithmeticTermCertificates ArithmeticTermSoundness
open ArithmeticTermConstruction ArithmeticSatisfaction ArithmeticFormulaValues ArithmeticFormulaCertificates
open AssignmentLocalization SyntaxGrounding TupleAssignments FiniteCheck SatisfactionClauses
open TreeCertificateTruth FullTreeCertificateTruth Scotts.Arithmetic.SyntaxTrees

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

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

theorem restricted_imp {Γ a a' b b' : β}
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

theorem bounded_forall_restricted (A : bSet β) (P Q : bSet β → β) {Γ : β}
    (h : ∀ x, (Γ ⊓ (x ∈ᴮ A)) ⊓ P x = (Γ ⊓ (x ∈ᴮ A)) ⊓ Q x) :
    Γ ⊓ (⨅ x : bSet β, imp (x ∈ᴮ A) (P x)) =
      Γ ⊓ (⨅ x : bSet β, imp (x ∈ᴮ A) (Q x)) :=
  le_antisymm (bounded_forall_le A P Q h) (bounded_forall_le A Q P (fun x => (h x).symm))

theorem clauses_of_recursion {D z₀ z₁ plus times T F E S N g : bSet β} {Γ : β}
    (hr : Γ ≤ formulaRecursion D z₀ z₁ plus times T F E S)
    (hN : Γ ≤ N ∈ᴮ omega) (hg : Γ ≤ assignmentValue N D g) :
    Γ ≤ formulaClauses D E F S N g := by
  have h₁ := (le_inf (hr.trans (inf_le_right.trans (inf_le_right.trans (iInf_le _ N)))) hN).trans bv_imp_elim
  exact (le_inf (h₁.trans (iInf_le _ g)) hg).trans bv_imp_elim

/-- Full structural soundness for actual arithmetic formula certificates, including all quantifiers. -/
theorem recursion_formulaTruth (c : Scotts.Arithmetic.SetCodes.Code.{0}) (p : FormulaTree)
    (T F E S : bSet β) : ∀ {n : ℕ} (v : Fin n → bSet β) (Γ : β),
      Γ ≤ formulaRecursion (name c.domain) (name c.zero) (name c.one) (name c.add) (name c.mul) T F E S →
      (∀ i, Γ ≤ v i ∈ᴮ name c.domain) → Γ ≤ formulaName p ∈ᴮ F →
      Γ ⊓ holdsValue S (check (domainP n)) (formulaName p) (tupleGraph v) = Γ ⊓ formulaTruth c p v := by
  induction p with
  | falsum =>
    intro n v Γ hr hv hp
    have hc := clauses_of_recursion hr (le_top.trans (domainP_mem_omega n)) (tupleGraph_assignment _ v hv)
    have hn := (le_inf (hc.trans inf_le_left) hp).trans bv_imp_elim
    change _ = Γ ⊓ ⊥
    rw [inf_bot_eq]
    exact le_antisymm (bv_absurd _ inf_le_right (inf_le_left.trans hn)) bot_le
  | equal t s =>
    intro n v Γ hr hv hp
    have hs := (le_inf (hr.trans (inf_le_right.trans (inf_le_left.trans
      (inf_le_left.trans ((iInf_le _ (termName t)).trans (iInf_le _ (termName s))))))) hp).trans bv_imp_elim
    have hc := clauses_of_recursion hr (le_top.trans (domainP_mem_omega n)) (tupleGraph_assignment _ v hv)
    have he := restricted_of_biimp ((le_inf (hc.trans (inf_le_right.trans (inf_le_left.trans
      ((iInf_le _ (termName t)).trans (iInf_le _ (termName s)))))) hp).trans bv_imp_elim)
    apply he.trans
    apply bounded_exists_restricted; intro z
    apply restricted_and
    · exact recursion_termValue c t v T E _ (inf_le_left.trans (hr.trans inf_le_left))
        (fun i => inf_le_left.trans (hv i)) (inf_le_left.trans (hs.trans inf_le_left)) z inf_le_right
    · exact recursion_termValue c s v T E _ (inf_le_left.trans (hr.trans inf_le_left))
        (fun i => inf_le_left.trans (hv i)) (inf_le_left.trans (hs.trans inf_le_right)) z inf_le_right
  | imp p q ihp ihq =>
    intro n v Γ hr hv hp
    have hs := (le_inf (hr.trans (inf_le_right.trans (inf_le_left.trans (inf_le_right.trans
      (inf_le_left.trans ((iInf_le _ (formulaName p)).trans (iInf_le _ (formulaName q)))))))) hp).trans bv_imp_elim
    have hc := clauses_of_recursion hr (le_top.trans (domainP_mem_omega n)) (tupleGraph_assignment _ v hv)
    have he := restricted_of_biimp ((le_inf (hc.trans (inf_le_right.trans (inf_le_right.trans
      (inf_le_left.trans ((iInf_le _ (formulaName p)).trans (iInf_le _ (formulaName q))))))) hp).trans bv_imp_elim)
    exact he.trans (restricted_imp (ihp v Γ hr hv (hs.trans inf_le_left)) (ihq v Γ hr hv (hs.trans inf_le_right)))
  | all p ih =>
    intro n v Γ hr hv hp
    have hs := (le_inf (hr.trans (inf_le_right.trans (inf_le_left.trans
      (inf_le_right.trans (inf_le_right.trans (iInf_le _ (formulaName p))))))) hp).trans bv_imp_elim
    have hc := clauses_of_recursion hr (le_top.trans (domainP_mem_omega n)) (tupleGraph_assignment _ v hv)
    have he := restricted_of_biimp ((le_inf (hc.trans (inf_le_right.trans (inf_le_right.trans
      (inf_le_right.trans (iInf_le _ (formulaName p)))))) hp).trans bv_imp_elim)
    apply he.trans
    simp_rw [successor_append_holds]
    apply bounded_forall_restricted; intro x
    have hvx : ∀ i, Γ ⊓ (x ∈ᴮ name c.domain) ≤ (Fin.snoc v x : Fin (n + 1) → bSet β) i ∈ᴮ name c.domain := by
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa only [Fin.snoc_last] using (show Γ ⊓ (x ∈ᴮ name c.domain) ≤ x ∈ᴮ name c.domain from inf_le_right)
      · simpa only [Fin.snoc_castSucc] using inf_le_left.trans (hv j)
    exact (holds_restricted_congr S (le_top.trans (successor_domainP n))
      (p := formulaName p) bv_refl (le_top.trans (append_tupleGraph v x))).trans
      (ih (Fin.snoc v x) _ (inf_le_left.trans hr) hvx (inf_le_left.trans hs))

end Scotts.Forcing.ArithmeticFormulaSoundness
end Mod_Scotts_Forcing_ArithmeticFormulaSoundness

section Mod_Scotts_Forcing_HereditaryBasicAxioms
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Basic set-theoretic axioms restricted to the actual hereditary class.
These Boolean inequalities include mixed elements and use its proved transitivity. -/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.HereditaryBasicAxioms

open GroundRealHereditary

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

theorem empty_hereditary : (⊤ : β) ≤ hereditary (∅ : bSet β) := by
  have h := (check_hereditary (β := β) (∅ : PSet)).ge
  simpa only [check_empty_eq_empty] using h

theorem omega_hereditary : (⊤ : β) ≤ hereditary (omega : bSet β) :=
  (check_hereditary PSet.omega).ge

theorem empty_axiom : (⊤ : β) ≤ ⨆ a : bSet β,
    hereditary a ⊓ ⨅ x : bSet β, imp (hereditary x) (x ∈ᴮ a)ᶜ := by
  apply le_iSup_of_le (∅ : bSet β)
  refine le_inf empty_hereditary ?_
  apply le_iInf; intro x
  rw [← deduction]
  exact empty_spec

theorem extensionality (a b : bSet β) :
    (hereditary a ⊓ hereditary b) ⊓
      (⨅ x : bSet β, imp (hereditary x) (x ∈ᴮ a ⇔ x ∈ᴮ b)) ≤ a =ᴮ b := by
  apply le_trans _ (bSet_axiom_of_extensionality a b)
  apply le_iInf; intro x
  apply le_inf
  · rw [← deduction]
    have hx : ((hereditary a ⊓ hereditary b) ⊓
        (⨅ x : bSet β, imp (hereditary x) (x ∈ᴮ a ⇔ x ∈ᴮ b))) ⊓ (x ∈ᴮ a) ≤
        hereditary x :=
      (le_inf (inf_le_left.trans (inf_le_left.trans inf_le_left)) inf_le_right).trans
        (hereditary_transitive a x)
    have hh := (le_inf (inf_le_left.trans (inf_le_right.trans (iInf_le _ x))) hx).trans bv_imp_elim
    exact (le_inf (hh.trans inf_le_left) inf_le_right).trans bv_imp_elim
  · rw [← deduction]
    have hx : ((hereditary a ⊓ hereditary b) ⊓
        (⨅ x : bSet β, imp (hereditary x) (x ∈ᴮ a ⇔ x ∈ᴮ b))) ⊓ (x ∈ᴮ b) ≤
        hereditary x :=
      (le_inf (inf_le_left.trans (inf_le_left.trans inf_le_right)) inf_le_right).trans
        (hereditary_transitive b x)
    have hh := (le_inf (inf_le_left.trans (inf_le_right.trans (iInf_le _ x))) hx).trans bv_imp_elim
    exact (le_inf (hh.trans inf_le_right) inf_le_right).trans bv_imp_elim

theorem infinity_axiom : (⊤ : β) ≤ ⨆ a : bSet β,
    hereditary a ⊓ ((∅ ∈ᴮ a) ⊓
      ⨅ x : bSet β, imp (hereditary x ⊓ (x ∈ᴮ a)) (succ x ∈ᴮ a)) := by
  apply le_iSup_of_le omega
  refine le_inf omega_hereditary (le_inf ?_ ?_)
  · exact PureFunctionGraphs.omega_inductive.trans inf_le_left
  · apply le_iInf; intro x
    rw [← deduction]
    exact (le_inf (le_top.trans (omega_closed_under_succ.trans (iInf_le _ x)))
      (inf_le_right.trans inf_le_right)).trans bv_imp_elim

theorem foundation_axiom (a : bSet β) : hereditary a ⊓ (a =ᴮ ∅)ᶜ ≤
    ⨆ x : bSet β, hereditary x ⊓ ((x ∈ᴮ a) ⊓
      ⨅ y : bSet β, imp (hereditary y ⊓ (y ∈ᴮ a)) (y ∈ᴮ x)ᶜ) := by
  have h := bSet_axiom_of_regularity a (Γ := (a =ᴮ ∅)ᶜ) le_rfl
  apply (inf_le_inf_left (hereditary a) h).trans
  rw [inf_iSup_eq]
  apply iSup_le; intro x
  apply le_iSup_of_le x
  refine le_inf ?_ (le_inf (inf_le_right.trans inf_le_left) ?_)
  · exact (le_inf inf_le_left (inf_le_right.trans inf_le_left)).trans (hereditary_transitive a x)
  · apply le_iInf; intro y
    rw [← deduction]
    exact (le_inf (inf_le_left.trans (inf_le_right.trans (inf_le_right.trans (iInf_le _ y))))
      (inf_le_right.trans inf_le_right)).trans bv_imp_elim

theorem union_axiom (a : bSet β) : hereditary a ≤
    ⨆ b : bSet β, hereditary b ⊓ ⨅ x : bSet β,
      (x ∈ᴮ b ⇔ ⨆ y : bSet β, hereditary y ⊓ ((y ∈ᴮ a) ⊓ (x ∈ᴮ y))) := by
  apply le_iSup_of_le (bv_union a)
  refine le_inf (HereditaryAxioms.hereditary_union a) ?_
  apply le_iInf; intro x
  have hm : x ∈ᴮ bv_union a = ⨆ y, (y ∈ᴮ a) ⊓ (x ∈ᴮ y) :=
    le_antisymm ((bv_union_spec_split _ _).mp le_rfl) ((bv_union_spec_split _ _).mpr le_rfl)
  apply le_inf
  · rw [← deduction, hm, inf_iSup_eq]
    apply iSup_le; intro y
    apply le_iSup_of_le y
    exact le_inf ((le_inf inf_le_left (inf_le_right.trans inf_le_left)).trans
      (hereditary_transitive a y)) inf_le_right
  · rw [← deduction, inf_iSup_eq]
    apply iSup_le; intro y
    rw [hm]
    exact le_iSup_of_le y (inf_le_right.trans inf_le_right)

end Scotts.Forcing.HereditaryBasicAxioms
end Mod_Scotts_Forcing_HereditaryBasicAxioms

section Mod_Scotts_Forcing_HereditaryRankStages
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Each actual rank segment of the hereditary class belongs to that class.
Consequently any ambient set of hereditary witnesses admits a hereditary
collecting set. Separation is a separate closure obligation. -/

open Fol bSet Lattice Erdos501.FOL
open scoped Flypitch

namespace Scotts.Forcing.HereditaryRankStages

open GroundStructure GroundRealHereditary HereditaryAxioms

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

def rankDefinition : bounded_formula L_ZFC 3 :=
  NativeRenaming.formula (tr Scotts.FOL.RankLevels.rankLevelFormula) ![0, 2]

theorem rankDefinition_realize (θ r A : bSet β) :
    boolean_realize_bounded_formula (S := V β) (.cons A (.cons r (.cons θ .nil)))
      rankDefinition .nil = RankLevelUniqueness.rankLevelValue θ A := by
  have h := NativeRenaming.formula_realize (S := V β)
    (tr Scotts.FOL.RankLevels.rankLevelFormula) ![0, 2]
    (.cons A (.cons r (.cons θ .nil))) (.cons A (.cons θ .nil)) .nil
    (fun i => by fin_cases i <;> rfl)
  exact h.trans (RankLevelUniqueness.rankLevelFormula_realize θ A)

theorem rank_pureGroundReal (θ : Ordinal) (r : bSet β) :
    (⊤ : β) ≤ pureGroundRealValue r (RankHierarchy.stage θ) := by
  apply le_iSup_of_le 1
  apply le_iSup_of_le (DVec.cons θ.toPSet .nil)
  apply le_iSup_of_le rankDefinition
  unfold pureUniqueDefinitionValue
  erw [rankDefinition_realize]
  refine le_inf (RankHierarchy.stage_rankLevel θ) ?_
  apply le_iInf; intro A
  erw [rankDefinition_realize]
  rw [← _root_.deduction, top_inf_eq]
  exact (le_inf le_rfl (le_top.trans (RankHierarchy.stage_rankLevel θ))).trans
    (RankLevelUniqueness.rankLevel_unique θ A (RankHierarchy.stage θ))

theorem rank_definable (θ : Ordinal) : (⊤ : β) ≤ definable (RankHierarchy.stage θ) := by
  apply le_iSup_of_le (∅ : bSet β)
  exact le_inf empty_subset (rank_pureGroundReal θ ∅)

noncomputable def hereditaryPart (A : bSet β) : bSet β := comprehend hereditary A

theorem mem_hereditaryPart (A z : bSet β) :
    z ∈ᴮ hereditaryPart A = (z ∈ᴮ A) ⊓ hereditary z :=
  BooleanRelations.mem_comprehend_eq hereditary hereditary_ext A z

def hereditaryPartFormula : bounded_formula language 2 :=
  bd_all (bd_biimp (memFormula (bd_var 0) (bd_var 1))
    (bd_and (memFormula (bd_var 0) (bd_var 2))
      (NativeRenaming.formula HereditaryStructure.hereditaryFormula ![0])))

theorem hereditaryPartFormula_realize (y A : bSet β) :
    realize hereditaryPartFormula (.cons y (.cons A .nil)) = y =ᴮ hereditaryPart A := by
  unfold hereditaryPartFormula realize
  change (⨅ z : bSet β, boolean_realize_bounded_formula (S := model β)
    (.cons z (.cons y (.cons A .nil))) _ .nil) = _
  have hh (z : bSet β) : boolean_realize_bounded_formula (S := model β)
      (.cons z (.cons y (.cons A .nil)))
      (bd_biimp (memFormula (bd_var 0) (bd_var 1))
        (bd_and (memFormula (bd_var 0) (bd_var 2))
          (NativeRenaming.formula HereditaryStructure.hereditaryFormula ![0]))) .nil =
      ((z ∈ᴮ y) ⇔ (z ∈ᴮ A) ⊓ hereditary z) := by
    erw [boolean_realize_bounded_formula_biimp, boolean_realize_bounded_formula_and]
    have hr := NativeRenaming.formula_realize (S := model β)
      HereditaryStructure.hereditaryFormula ![0] (.cons z (.cons y (.cons A .nil)))
      (.cons z .nil) .nil (fun i => by fin_cases i; rfl)
    have hH := HereditaryStructure.hereditaryFormula_realize (β := β) z
    unfold realize at hH
    erw [hr, hH]
    change bihimp (z ∈ᴮ y) ((z ∈ᴮ A) ⊓ hereditary z) = _
    simp only [_root_.biimp, bihimp, himp_eq, imp, sup_comm, inf_comm]
  simp only [hh, ← mem_hereditaryPart]
  exact PureFunctionGraphs.equality_by_membership y (hereditaryPart A)

theorem hereditaryPart_hereditary (A : bSet β) : definable A ≤ hereditary (hereditaryPart A) := by
  apply HereditaryPredicates.adjoin_le_value definable hereditary definable_ext hereditary_ext
    hereditary_transitive hereditary_le_definable (hereditaryPart A)
    (definable_operation hereditaryPartFormula hereditaryPart hereditaryPartFormula_realize A)
  intro z
  rw [mem_hereditaryPart]
  exact inf_le_right.trans inf_le_right

noncomputable def stage (θ : Ordinal) : bSet β := hereditaryPart (RankHierarchy.stage θ)

theorem stage_hereditary (θ : Ordinal) : (⊤ : β) ≤ hereditary (stage θ) :=
  (rank_definable θ).trans (hereditaryPart_hereditary (RankHierarchy.stage θ))

theorem mem_stage (θ : Ordinal) (z : bSet β) :
    z ∈ᴮ stage θ = (z ∈ᴮ RankHierarchy.stage θ) ⊓ hereditary z :=
  mem_hereditaryPart _ _

theorem stage_transitive (θ : Ordinal) : (⊤ : β) ≤ is_transitive (stage θ) :=
  HereditaryPredicates.comprehend_stage_transitive hereditary hereditary_ext hereditary_transitive θ

theorem hereditary_mem_succ_rank (x : bSet β) :
    hereditary x ≤ x ∈ᴮ stage (Order.succ (dom x).rank) := by
  rw [mem_stage]
  exact le_inf (le_top.trans (RankHierarchy.name_mem_succ_rank x)) le_rfl

/-- A rank-bounded hereditary collecting set for any actual extensional
relation. The witnesses supplied by collection need not be chosen definably. -/
theorem collect_hereditary_values (R : bSet β → bSet β → β)
    (hleft : ∀ y, B_ext (fun x => R x y)) (hright : ∀ x, B_ext (R x)) (a : bSet β) :
    (⨅ x : bSet β, imp (x ∈ᴮ a) (⨆ y : bSet β, hereditary y ⊓ R x y)) ≤
      ⨆ b : bSet β, hereditary b ⊓
        ⨅ x : bSet β, imp (x ∈ᴮ a)
          (⨆ y : bSet β, (y ∈ᴮ b) ⊓ (hereditary y ⊓ R x y)) := by
  let Q : bSet β → bSet β → β := fun x y => hereditary y ⊓ R x y
  have hc := bSet_axiom_of_collection Q
    (fun x y z => (B_ext_inf hereditary_ext (hright z)) x y)
    (fun x y z => (B_ext_inf B_ext_const (hleft z)) x y)
  have hb : (⨅ x : bSet β, imp (x ∈ᴮ a) (⨆ y : bSet β, Q x y)) ≤
      ⨆ b : bSet β, (⨅ x : bSet β, imp (x ∈ᴮ a)
        (⨆ y : bSet β, (y ∈ᴮ b) ⊓ Q x y)) ⊓
        (⨅ y : bSet β, imp (y ∈ᴮ b) (⨆ x : bSet β, (x ∈ᴮ a) ⊓ Q x y)) := by
    exact bv_imp_iff.mp (hc.trans (iInf_le _ a)) le_top le_rfl
  apply hb.trans
  apply iSup_le; intro b
  apply le_iSup_of_le (stage (dom b).rank)
  refine le_inf (le_top.trans (stage_hereditary _)) ?_
  apply le_iInf; intro x
  rw [← _root_.deduction]
  apply le_trans (b := ⨆ y : bSet β, (y ∈ᴮ b) ⊓ Q x y)
  · exact (le_inf (inf_le_left.trans (inf_le_left.trans (iInf_le _ x))) inf_le_right).trans
      bv_imp_elim
  apply iSup_le; intro y
  apply le_iSup_of_le y
  refine le_inf ?_ inf_le_right
  rw [mem_stage]
  exact le_inf
    (mem_of_mem_subset (le_top.trans (RankHierarchy.name_subset_rank b)) inf_le_left)
    (inf_le_right.trans inf_le_left)

end Scotts.Forcing.HereditaryRankStages
end Mod_Scotts_Forcing_HereditaryRankStages

section Mod_Scotts_Cohen_UniformizationReading
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Freezing a real-name table outside the reference Cohen factor. Each output
bit is read by an actual open-code name in the retained base. The same tables
work at every generic input over that base, with exact Boolean equalities.
This module concerns describing reals, not arbitrary-rank witness names. -/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Cohen.UniformizationReading

open Scotts.Forcing OpenReading
variable {α β γ : Type} [NontrivialCompleteBooleanAlgebra α]
  [NontrivialCompleteBooleanAlgebra β] [NontrivialCompleteBooleanAlgebra γ]

private theorem bits_realName (b : ℕ → γ) : nameBits (realName b) = b :=
  funext (nameBits_realName b)

theorem value_eq_rectangles (L : CompleteLatticeHom α β)
    (R : CompleteLatticeHom (Algebra ℕ) β) (hP : CohenRectanglePresentation L R) (c : β) :
    (⨆ a : α, ⨆ q : Condition ℕ, ⨆ (_ : productCondition L R a q ≤ c),
      productCondition L R a q) = c := by
  apply le_antisymm
  · exact iSup_le fun _ => iSup_le fun _ => iSup_le fun h => h
  · apply FiniteCheck.le_of_locally_le
    intro Δ hΔ hΔc
    obtain ⟨a, q, ha, haq⟩ := hP.dense Δ hΔ
    exact ⟨productCondition L R a q, hP.positive a ha q, haq,
      le_iSup_of_le a (le_iSup_of_le q (le_iSup_of_le (haq.trans hΔc) le_rfl))⟩

/-- Reading at the original reference generic recovers every source Boolean
coefficient. No transfer of unrestricted first-order truth is used. -/
theorem productReading_reference (L : CompleteLatticeHom α β)
    (R : CompleteLatticeHom (Algebra ℕ) β) (hP : CohenRectanglePresentation L R)
    (k : CompleteLatticeHom β γ) (c : β) :
    productReading L R (k.comp L) (fun n => k (R (coordinateBit n))) c = k c := by
  have hpattern (q : Condition ℕ) :
      bitPattern (fun n => k (R (coordinateBit n))) q = k (R q.value) := by
    have h := patternValue_of_hom_bits (k.comp R)
      (realName (fun n => k (R (coordinateBit n)))) (fun n => nameBits_realName _ n) q
    simpa only [patternValue_eq_bitPattern, bits_realName,
      CompleteLatticeHom.comp_apply] using h
  simp only [productReading, CompleteLatticeHom.comp_apply, hpattern, ← map_inf]
  have h := congrArg k (value_eq_rectangles L R hP c)
  simpa only [map_iSup, productCondition] using h

variable {J : Type}

/-- A sequence of genuine open-code names in the frozen base, one per bit. -/
noncomputable def tables (s : Set J) (ρ : Algebra ℕ ≃o Algebra {i : J // i ∉ s})
    (b : ℕ → Algebra J) (n : ℕ) : bSet (Algebra s) :=
  productOpenName (coordinateHom s) (complementCohenHom s ρ) (b n)

/-- Evaluate the retained tables at any input. Correctness is asserted on
generic inputs; later uniformization additionally checks the actual relation. -/
noncomputable def read (s : Set J) (ρ : Algebra ℕ ≃o Algebra {i : J // i ∉ s})
    (j : CompleteLatticeHom (Algebra s) γ) (b : ℕ → Algebra J) (r : bSet γ) : bSet γ :=
  realName (fun n => openValue (homName j (tables s ρ b n)) r)

theorem read_real (s : Set J) (ρ : Algebra ℕ ≃o Algebra {i : J // i ∉ s})
    (j : CompleteLatticeHom (Algebra s) γ) (b : ℕ → Algebra J) (r : bSet γ) :
    (⊤ : γ) ≤ read s ρ j b r ⊆ᴮ omega := realName_subset_omega _

theorem read_eq_joint (s : Set J) (ρ : Algebra ℕ ≃o Algebra {i : J // i ∉ s})
    (j : CompleteLatticeHom (Algebra s) γ) (b : ℕ → Algebra J) (r : bSet γ)
    (hr : MeetsBaseDenseNames j r) :
    read s ρ j b r = homName (relativeJointHom s ρ j r hr) (realName b) := by
  rw [homName_realName]
  unfold read tables
  congr 1
  funext n
  exact (relativeJointHom_open_reading s ρ j r hr (b n)).symm

theorem read_reference (s : Set J) (ρ : Algebra ℕ ≃o Algebra {i : J // i ∉ s})
    (k : CompleteLatticeHom (Algebra J) γ) (b : ℕ → Algebra J) :
    read s ρ (k.comp (coordinateHom s)) b
      (realName (fun n => k (complementCohenHom s ρ (coordinateBit n)))) =
      homName k (realName b) := by
  rw [homName_realName]
  unfold read tables
  congr 1
  funext n
  rw [productOpenName_reading, bits_realName]
  exact productReading_reference (coordinateHom s) (complementCohenHom s ρ)
    (cohenRectanglePresentation s ρ) k (b n)

end Scotts.Cohen.UniformizationReading
end Mod_Scotts_Cohen_UniformizationReading

section Mod_Scotts_Cohen_RelativeOpenReading
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! Relative open reading with every algebraic and initial-reading premise
discharged for actual coordinate presentations. Parameters can be arbitrary
rank names invariant under the pointwise base fixer. A single actual open-code
name in the base Boolean universe reads the formula at every real generic
over that base. -/

namespace Scotts.Cohen

open Set bSet Fol Scotts.Forcing Scotts.Forcing.GroundStructure OpenReading
open scoped Flypitch

variable {I : Type} [Uncountable I]

omit [Uncountable I] in
theorem coordinate_reference_reading (T : Set I) (s : Set T)
    (ρ : Algebra ℕ ≃o Algebra {i : T // i ∉ s})
    {n : ℕ} (φ : bounded_formula language (n + 1)) (w : DVec (bSet (Algebra I)) n)
    (hw : ∀ σ : Algebra I ≃o Algebra I,
      (∀ a : Algebra s, σ (coordinateHom T (coordinateHom s a)) =
        coordinateHom T (coordinateHom s a)) →
      ∀ i : Fin n, (⊤ : Algebra I) ≤ mapName σ (w.nth i.val i.isLt) =ᴮ w.nth i.val i.isLt) :
    ∃ b : Algebra T, realize φ (.cons (homName (coordinateHom T)
      (realName (fun n => complementCohenHom s ρ (coordinateBit n)))) w) = coordinateHom T b := by
  suffices hsupport : Supports T (realize φ (.cons (homName (coordinateHom T)
      (realName (fun n => complementCohenHom s ρ (coordinateBit n)))) w)).val by
    let b := (coordinateFactorIso T).symm ⟨_, hsupport⟩
    refine ⟨b, ?_⟩
    exact (coordinateEmbed_factorIso_symm T ⟨_, hsupport⟩).symm
  apply ground_formula_value_support
  intro a ha ⟨i, hi⟩
  cases i with
  | zero =>
      change (⊤ : Algebra I) ≤ mapName (toggleAuto a)
        (homName (coordinateHom T) (realName _)) =ᴮ homName (coordinateHom T) (realName _)
      rw [homName_realName]
      have hfixed := toggle_realName_fixed
        (b := fun n => coordinateHom T (complementCohenHom s ρ (coordinateBit n)))
        (fun n => coordinateProjection_preimage_supported T
          (complementCohenHom s ρ (coordinateBit n)).val) ha
      rw [hfixed]
      exact bv_refl
  | succ i =>
      change (⊤ : Algebra I) ≤ mapName (toggleAuto a) (w.nth i (by omega)) =ᴮ w.nth i (by omega)
      apply hw (toggleAuto a) _ ⟨i, by omega⟩
      intro b
      exact toggleAuto_eq_of_support (coordinateProjection_preimage_supported T _) ha

/-- Uniform relative reading, for all generic real names and arbitrary-rank
base-invariant parameters, in the actual uncountable Cohen algebra. -/
theorem exists_relative_all_generic_open_reading (T : Set I) (hT : T.Countable) (s : Set T)
    (ρ : Algebra ℕ ≃o Algebra {i : T // i ∉ s})
    {n : ℕ} (φ : bounded_formula language (n + 1)) (w : DVec (bSet (Algebra I)) n)
    (hw : ∀ σ : Algebra I ≃o Algebra I,
      (∀ a : Algebra s, σ (coordinateHom T (coordinateHom s a)) =
        coordinateHom T (coordinateHom s a)) →
      ∀ i : Fin n, (⊤ : Algebra I) ≤ mapName σ (w.nth i.val i.isLt) =ᴮ w.nth i.val i.isLt) :
    ∃ O : bSet (Algebra s), ∀ r : bSet (Algebra I),
      (⊤ : Algebra I) ≤ r ⊆ᴮ omega →
      MeetsBaseDenseNames ((coordinateHom T).comp (coordinateHom s)) r →
      realize φ (.cons r w) =
        openValue (homName ((coordinateHom T).comp (coordinateHom s)) O) r := by
  let : Countable T := hT.to_subtype
  obtain ⟨b, hb⟩ := coordinate_reference_reading T s ρ φ w hw
  exact ⟨productOpenName (coordinateHom s) (complementCohenHom s ρ) b,
    relative_all_generic_open_reading s ρ (coordinateHom T) (coordinateHom_injective T)
      φ w hw b hb⟩

end Scotts.Cohen
end Mod_Scotts_Cohen_RelativeOpenReading

section Mod_Scotts_Cohen_RelativeCoordinateIntertwinerUnions
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Completed unions of local coordinate intertwiners

The same positive left condition is used for every stage. It identifies
the ground readings on overlaps, so they extend to the completed coordinate
union. The union with an initial map also covers an empty predecessor family.
-/

namespace Scotts.Cohen.RelativeCoordinateIntertwiner

open Flypitch Flypitch.RegularOpens Scotts.Forcing
open ProductAlgebra ProductRelativeAutomorphisms RelativeCoordinateLimits

variable {I X : Type} {J : Type*} [TopologicalSpace X] [Nonempty X]
variable {g h : J → leftFixer X (Set I)} {a : RegularOpens X}

/-- Complete coherent local intertwiners on their exact coordinate union.
The underlying partial automorphism remains definitionally `q`. -/
noncomputable def of_completed_union {K : Type*} [SemilatticeSup K] [Nonempty K]
    (ha : ⊥ < a) (p : K → RelativeCoordinateIntertwiner g h a)
    (hmono : ∀ ⦃i j⦄, i ≤ j →
      (p j).toCoordinatePartialAuto.Extends (p i).toCoordinatePartialAuto)
    (q : CoordinatePartialAuto I) (hext : ∀ k, q.Extends (p k).toCoordinatePartialAuto)
    (hcoords : q.coordinates = ⋃ k, (p k).coordinates) :
    RelativeCoordinateIntertwiner g h a := by
  classical
  have hS : Monotone (fun k => (p k).coordinates) := fun _ _ hij =>
    (hmono hij).coordinates
  have hGexists (j : J) :
      ∃ U : coordinateFactor q.coordinates ≃o coordinateFactor q.coordinates,
        ∀ b : coordinateFactor q.coordinates,
          leftHom a ⊓ (g j).val (rightHom b.val) = leftHom a ⊓ rightHom (U b).val := by
    rw [hcoords]
    obtain ⟨U, _, hU⟩ := exists_union_reading (g j) a ha (fun k => (p k).coordinates) hS
      (fun k => (p k).gAction j) (fun k b => (p k).g_read j b)
    exact ⟨U, hU⟩
  have hHexists (j : J) :
      ∃ V : coordinateFactor q.coordinates ≃o coordinateFactor q.coordinates,
        ∀ b : coordinateFactor q.coordinates,
          leftHom a ⊓ (h j).val (rightHom b.val) = leftHom a ⊓ rightHom (V b).val := by
    rw [hcoords]
    obtain ⟨V, _, hV⟩ := exists_union_reading (h j) a ha (fun k => (p k).coordinates) hS
      (fun k => (p k).hAction j) (fun k b => (p k).h_read j b)
    exact ⟨V, hV⟩
  choose U hU using hGexists
  choose V hV using hHexists
  let w := factorAutoExtension q.coordinates q.iso
  let G := fun j => factorAutoExtension q.coordinates (U j)
  let H := fun j => factorAutoExtension q.coordinates (V j)
  have hw (k : K) (b : coordinateFactor (p k).coordinates) :
      w b.val = ((p k).iso b).val :=
    (factorAutoExtension_apply q.coordinates q.iso
      ⟨b.val, b.property.mono (hext k).coordinates⟩).trans
      ((hext k).apply b (b.property.mono (hext k).coordinates))
  have hG (k : K) (j : J) (b : coordinateFactor (p k).coordinates) :
      G j b.val = ((p k).gAction j b).val := by
    calc
      G j b.val = (U j ⟨b.val, b.property.mono (hext k).coordinates⟩).val :=
        factorAutoExtension_apply q.coordinates (U j)
          ⟨b.val, b.property.mono (hext k).coordinates⟩
      _ = ((p k).gAction j b).val := cut_right_injective a ha
        ((hU j ⟨b.val, b.property.mono (hext k).coordinates⟩).symm.trans
          ((p k).g_read j b))
  have hH (k : K) (j : J) (b : coordinateFactor (p k).coordinates) :
      H j b.val = ((p k).hAction j b).val := by
    calc
      H j b.val = (V j ⟨b.val, b.property.mono (hext k).coordinates⟩).val :=
        factorAutoExtension_apply q.coordinates (V j)
          ⟨b.val, b.property.mono (hext k).coordinates⟩
      _ = ((p k).hAction j b).val := cut_right_injective a ha
        ((hV j ⟨b.val, b.property.mono (hext k).coordinates⟩).symm.trans
          ((p k).h_read j b))
  have hinter (j : J) (b : coordinateFactor q.coordinates) :
      w (G j b.val) = H j (w b.val) := by
    apply eq_on_coordinateFactor_of_bits q.coordinates ((G j).trans w) (w.trans (H j)) _ b
    intro i hi
    rw [hcoords] at hi
    obtain ⟨k, hik⟩ := Set.mem_iUnion.mp hi
    let b₀ : coordinateFactor (p k).coordinates := ⟨coordinateBit i, coordinateBit_supported hik⟩
    change w (G j b₀.val) = H j (w b₀.val)
    rw [hG k j b₀, hw k ((p k).gAction j b₀), hw k b₀, hH k j ((p k).iso b₀)]
    exact congrArg Subtype.val ((p k).intertwines j b₀)
  exact {
    toCoordinatePartialAuto := q
    gAction := U
    hAction := V
    g_read := hU
    h_read := hV
    intertwines := by
      intro j b
      apply Subtype.ext
      have hb := hinter j b
      change factorAutoExtension q.coordinates q.iso
          (factorAutoExtension q.coordinates (U j) b.val) =
        factorAutoExtension q.coordinates (V j)
          (factorAutoExtension q.coordinates q.iso b.val) at hb
      rw [factorAutoExtension_apply q.coordinates (U j) b,
        factorAutoExtension_apply q.coordinates q.iso (U j b),
        factorAutoExtension_apply q.coordinates q.iso b,
        factorAutoExtension_apply q.coordinates (V j) (q.iso b)] at hb
      exact hb }

section UnionWithBase

variable {K : Type*} [LinearOrder K] [Countable K]
variable (ha : ⊥ < a) (p₀ : RelativeCoordinateIntertwiner g h a)
variable (p : K → RelativeCoordinateIntertwiner g h a)
variable (hbase : ∀ k, (p k).toCoordinatePartialAuto.Extends p₀.toCoordinatePartialAuto)
variable (hmono : ∀ ⦃i j⦄, i ≤ j →
  (p j).toCoordinatePartialAuto.Extends (p i).toCoordinatePartialAuto)

/-- Completed countable union retaining its initial map, even when `K` is empty. -/
noncomputable def unionWithBase : RelativeCoordinateIntertwiner g h a :=
  let q := CoordinatePartialAuto.unionWithBase p₀.toCoordinatePartialAuto
    (fun k => (p k).toCoordinatePartialAuto) hbase hmono
  of_completed_union ha (WithBot.recBotCoe p₀ p)
    (by
      intro i j hij
      have hm := CoordinatePartialAuto.familyWithBase_monotone p₀.toCoordinatePartialAuto
        (fun k => (p k).toCoordinatePartialAuto) hbase hmono hij
      cases i using WithBot.recBotCoe <;> cases j using WithBot.recBotCoe <;> exact hm) q (by
      intro k
      cases k using WithBot.recBotCoe with
      | bot => exact CoordinatePartialAuto.unionWithBase_extends_base _ _ _ _
      | coe k => exact CoordinatePartialAuto.unionWithBase_extends _ _ _ _ k) (by
        change (⋃ k, (CoordinatePartialAuto.familyWithBase p₀.toCoordinatePartialAuto
          (fun k => (p k).toCoordinatePartialAuto) k).coordinates) = _
        apply Set.iUnion_congr
        intro k
        cases k using WithBot.recBotCoe <;> rfl)

theorem unionWithBase_extends_base :
    (unionWithBase ha p₀ p hbase hmono).toCoordinatePartialAuto.Extends
      p₀.toCoordinatePartialAuto :=
  CoordinatePartialAuto.unionWithBase_extends_base p₀.toCoordinatePartialAuto
    (fun k => (p k).toCoordinatePartialAuto) hbase hmono

theorem unionWithBase_extends (k : K) :
    (unionWithBase ha p₀ p hbase hmono).toCoordinatePartialAuto.Extends
      (p k).toCoordinatePartialAuto :=
  CoordinatePartialAuto.unionWithBase_extends p₀.toCoordinatePartialAuto
    (fun k => (p k).toCoordinatePartialAuto) hbase hmono k

end UnionWithBase

end Scotts.Cohen.RelativeCoordinateIntertwiner
end Mod_Scotts_Cohen_RelativeCoordinateIntertwinerUnions

section Mod_Scotts_Cohen_RelativeCoordinateExtension
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Local coordinate extension for relative generic tuples

Countable forth-and-back in a dense countably closed set provides one common
positive condition for every stage. Completing its coordinate sandwich gives
an actual coordinate intertwiner covering the prescribed countable seed.
-/

namespace Scotts.Cohen

open Flypitch Flypitch.RegularOpens Scotts.Forcing
open ProductAlgebra ProductRelativeAutomorphisms

variable {I X : Type} {J : Type*} [TopologicalSpace X] [Nonempty X]
  [Uncountable I] [Countable J]

namespace RelativeFactorIntertwiner

private structure FusionState (g h : J → leftFixer X (Set I))
    (D : Set (RegularOpens X)) (a : RegularOpens X) where
  condition : RegularOpens X
  mem_dense : condition ∈ D
  below : condition ≤ a
  envelope : RelativeEnvelopedIntertwiner g h condition

/-- Enlarge any local factor intertwiner to an intertwiner of a common
countable coordinate factor, on a positive refinement and covering a given
countable set of coordinates. -/
theorem exists_coordinate_extension
    {g h : J → leftFixer X (Set I)} {a : RegularOpens X}
    (p : RelativeFactorIntertwiner g h a)
    {D : Set (RegularOpens X)} (hD : DenseOmegaClosed D) (ha : ⊥ < a)
    (hg : IsLocallyGenericFamily g) (hh : IsLocallyGenericFamily h)
    (s : Set I) (hs : s.Countable) :
    ∃ d : RegularOpens X, d ∈ D ∧ ⊥ < d ∧ d ≤ a ∧
      ∃ q : RelativeCoordinateIntertwiner g h d,
        s ⊆ q.coordinates ∧ q.toFactor.Extends p := by
  classical
  obtain ⟨a₀, ha₀D, _ha₀, ha₀a, e₀, he₀, hs₀⟩ := p.exists_envelope hD ha s hs
  have hstep (t : FusionState g h D a) :
      ∃ t' : FusionState g h D a,
        t'.condition ≤ t.condition ∧ t'.envelope.core.Extends t.envelope.core ∧
        t.envelope.coordinates ⊆ t'.envelope.coordinates ∧
        coordinateFactor t.envelope.coordinates ⊆ t'.envelope.core.source.carrier ∧
        coordinateFactor t.envelope.coordinates ⊆ t'.envelope.core.target.carrier := by
    obtain ⟨d, hdD, _hd, hdt, e, he, hcoords, hsource, htarget⟩ :=
      t.envelope.exists_next hD (nonzero_of_mem_DenseOmegaClosed hD t.mem_dense) hg hh
    exact ⟨⟨d, hdD, hdt.trans t.below, e⟩, hdt, he, hcoords, hsource, htarget⟩
  choose next hnext using hstep
  let t : ℕ → FusionState g h D a := Nat.rec ⟨a₀, ha₀D, ha₀a, e₀⟩ (fun _ e => next e)
  let e := fun n => (t n).envelope
  let S := fun n => (e n).coordinates
  have hcore : ∀ {m n : ℕ}, m ≤ n → (e n).core.Extends (e m).core := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => exact (e m).core.extends_refl
    | succ n _ ih => exact (hnext (t n)).2.1.trans ih
  have hS : Monotone S := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => exact Set.Subset.rfl
    | succ n _ ih => exact ih.trans (hnext (t n)).2.2.1
  let d := ⨅ n, (t n).condition
  have hdD : d ∈ D := hD.2 (fun n => (t n).condition) (fun n => (t n).mem_dense)
    (fun n => nonzero_of_mem_DenseOmegaClosed hD (t n).mem_dense)
    (fun n => (hnext (t n)).1)
  have hd : ⊥ < d := nonzero_of_mem_DenseOmegaClosed hD hdD
  obtain ⟨Φ, U, V, hΦ, hU, hV, hinter⟩ :=
    RelativeIntertwinerLimits.exists_sandwich_intertwiner g h d hd
      (fun n => (e n).core.source) (fun n => (e n).core.target)
      (fun _ _ h => (hcore h).1) (fun _ _ h => (hcore h).2.1) S hS
      (fun n => (e n).source_subset) (fun n => (e n).target_subset)
      (fun n => ⟨n + 1, (hnext (t n)).2.2.2.1⟩)
      (fun n => ⟨n + 1, (hnext (t n)).2.2.2.2⟩)
      (fun n => (e n).core.iso) (fun _ _ h b => (hcore h).2.2 b _)
      (fun n => (e n).core.sourceAction) (fun n => (e n).core.targetAction)
      (fun n j b => GenericRequirement.restrict_relative_cut (iInf_le _ n)
        ((e n).core.source_read j b))
      (fun n j b => GenericRequirement.restrict_relative_cut (iInf_le _ n)
        ((e n).core.target_read j b))
      (fun n => (e n).core.intertwines)
      (fun n => (e n).gAction) (fun n => (e n).hAction)
      (fun n j b => GenericRequirement.restrict_relative_cut (iInf_le _ n) ((e n).g_read j b))
      (fun n j b => GenericRequirement.restrict_relative_cut (iInf_le _ n) ((e n).h_read j b))
  let q : RelativeCoordinateIntertwiner g h d := {
    coordinates := ⋃ n, S n
    countable_coordinates := Set.countable_iUnion (fun n => (e n).countable_coordinates)
    iso := Φ
    gAction := U
    hAction := V
    g_read := hU
    h_read := hV
    intertwines := hinter }
  have hsource₀ : e₀.core.source.carrier ⊆ coordinateFactor q.coordinates :=
    fun _ hb => (e₀.source_subset hb).mono (Set.subset_iUnion S 0)
  have htarget₀ : e₀.core.target.carrier ⊆ coordinateFactor q.coordinates :=
    fun _ hb => (e₀.target_subset hb).mono (Set.subset_iUnion S 0)
  have hqe : q.toFactor.Extends e₀.core := by
    refine ⟨?_, ?_, ?_⟩
    · rw [RelativeCoordinateIntertwiner.toFactor_source]
      exact hsource₀
    · rw [RelativeCoordinateIntertwiner.toFactor_target]
      exact htarget₀
    · intro b hb
      rw [q.toFactor_iso_val ⟨b.val, hb⟩ (hsource₀ b.property)]
      exact hΦ 0 b (hsource₀ b.property)
  exact ⟨d, hdD, hd, (iInf_le _ 0).trans ha₀a, q,
    hs₀.trans (Set.subset_iUnion S 0), hqe.trans he₀⟩

end RelativeFactorIntertwiner

namespace RelativeCoordinateIntertwiner

/-- Cover a prescribed countable coordinate set while preserving the given
coordinate partial automorphism. -/
theorem exists_extension_covering
    {g h : J → leftFixer X (Set I)} {a : RegularOpens X}
    (p : RelativeCoordinateIntertwiner g h a)
    {D : Set (RegularOpens X)} (hD : DenseOmegaClosed D) (ha : ⊥ < a)
    (hg : IsLocallyGenericFamily g) (hh : IsLocallyGenericFamily h)
    (s : Set I) (hs : s.Countable) :
    ∃ d : RegularOpens X, d ∈ D ∧ ⊥ < d ∧ d ≤ a ∧
      ∃ q : RelativeCoordinateIntertwiner g h d,
        q.toCoordinatePartialAuto.Extends p.toCoordinatePartialAuto ∧ s ⊆ q.coordinates := by
  obtain ⟨d, hdD, hd, hda, q, hcoords, hext⟩ :=
    p.toFactor.exists_coordinate_extension hD ha hg hh
      (p.coordinates ∪ s) (p.countable_coordinates.union hs)
  have hpq : p.coordinates ⊆ q.coordinates := Set.subset_union_left.trans hcoords
  refine ⟨d, hdD, hd, hda, q, ⟨hpq, ?_⟩, Set.subset_union_right.trans hcoords⟩
  intro b
  have hb : b.val ∈ p.toFactor.source.carrier := p.toFactor_source.symm.le b.property
  have hbq : b.val ∈ coordinateFactor q.coordinates := b.property.mono hpq
  have heq := hext.2.2 ⟨b.val, hb⟩ (hext.1 hb)
  rw [q.toFactor_iso_val _ hbq, p.toFactor_iso_val _ b.property] at heq
  exact heq

end RelativeCoordinateIntertwiner

end Scotts.Cohen
end Mod_Scotts_Cohen_RelativeCoordinateExtension


