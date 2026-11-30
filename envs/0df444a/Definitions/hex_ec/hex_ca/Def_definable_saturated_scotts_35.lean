-- Prove2me | Definitions.hex_ec.hex_ca.Def_definable_saturated_scotts_35
-- name    : definable_saturated_scotts_35
-- status  : Definition
-- author  : @kmehltretter82
-- created : 2026-11-30T04:26:43.702188+00:00
-- url     : https://prove2.me/theorems/eccac42a-6887-59cb-b6a4-5525f36692cf
-- title:
--   Definable saturated arithmetic: forcing and category library (part 35)
-- statement:
--   Part 35 of the Collapse-Cohen forcing, internal saturated ultrapower, and hereditary category-obstruction development proving the relative consistency of CH with a definable saturated arithmetic isomorphism type having no ordinal-definable copy.
--
--   Includes topologically ordered modules: Scotts.Cohen.ProductCategoryIdeal, Scotts.Cohen.RelativeGenericConjugacy, Scotts.Forcing.ElementaryMapValues, Scotts.Forcing.BooleanArithmeticAutomorphisms, Scotts.Forcing.InternalUltrapowerElementarity, Scotts.Forcing.HereditaryZFCollection, Scotts.Cohen.BooleanLocalDecision, Scotts.Cohen.ProductAllGenericTruthBelow, ... (14 modules).
--
--   **Formalization Note.** Ported under Apache-2.0 from Elliot Glazer's `definable-saturated` (commit `e683bba9e758323b43dd1d6206ed2f6fc9510f06`), reusing `Def_definable_saturated_arithmetic` and `Def_CH_Cohen_Library10`.
-- source:
--   https://github.com/elliotglazer/definable-saturated/tree/e683bba9e758323b43dd1d6206ed2f6fc9510f06/Scotts

import Definitions.hex_5a.hex_8d.Def_definable_saturated_arithmetic
import Definitions.hex_da.hex_77.Def_definable_saturated_erdos501
import Definitions.hex_dd.hex_51.Def_definable_saturated_scotts_34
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

section Mod_Scotts_Cohen_ProductCategoryIdeal
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# The category ideal over enlarged product-coordinate bases

The bases include the entire left factor. Closed-by-CCC local countable
subcovers attain each nullity value on a positive left refinement; fusion
gives one native countable base for countably many values on the same region.
Testing positive rectangles then proves the global countable-union law.
No CCC assumption on the product or global native base attainment is used.
-/

open Set bSet Lattice Flypitch Flypitch.RegularOpens
open scoped Flypitch

namespace Scotts.Cohen.ProductCategoryIdeal

set_option backward.isDefEq.respectTransparency false

open Scotts.Forcing ProductAlgebra ProductCoordinateFactors OpenReading

variable {I X : Type} [TopologicalSpace X] [Nonempty X]

abbrev CountableBase (I : Type) := {S : Set I // S.Countable}

noncomputable def nullValue
    (E : bSet (ProductAlgebra.Algebra X (Set I)) → ProductAlgebra.Algebra X (Set I)) :
    ProductAlgebra.Algebra X (Set I) :=
  ⨆ S : CountableBase I, nullOverValue (embedding (X := X) S.val) E

theorem baseGenericValue_mono {S T : Set I} (hST : S ⊆ T)
    (r : bSet (ProductAlgebra.Algebra X (Set I))) :
    baseGenericValue (embedding (X := X) T) r ≤ baseGenericValue (embedding S) r := by
  have h := baseGenericValue_comp_le (inclusion (X := X) hST) (embedding (X := X) T) r
  simpa only [embedding_comp_inclusion] using h

theorem nullOverValue_mono {S T : Set I} (hST : S ⊆ T)
    (E : bSet (ProductAlgebra.Algebra X (Set I)) → ProductAlgebra.Algebra X (Set I)) :
    nullOverValue (embedding (X := X) S) E ≤ nullOverValue (embedding T) E := by
  have h := nullOverValue_comp_le (inclusion (X := X) hST) (embedding (X := X) T) E
  simpa only [embedding_comp_inclusion] using h

theorem nullOverValue_le_nullValue (S : Set I) (hS : S.Countable)
    (E : bSet (ProductAlgebra.Algebra X (Set I)) → ProductAlgebra.Algebra X (Set I)) :
    nullOverValue (embedding (X := X) S) E ≤ nullValue E :=
  le_iSup_of_le ⟨S, hS⟩ le_rfl

theorem nullValue_antitone
    {E F : bSet (ProductAlgebra.Algebra X (Set I)) → ProductAlgebra.Algebra X (Set I)}
    (h : ∀ r, E r ≤ F r) : nullValue F ≤ nullValue E :=
  iSup_mono (fun S : CountableBase I => nullOverValue_antitone (embedding (X := X) S.val) h)

/-- Local attainment on every positive left region, with the actual
countable native base and the retained cut both explicit. -/
theorem exists_local_base {D : Set (RegularOpens X)} (hD : DenseOmegaClosed D)
    (E : bSet (ProductAlgebra.Algebra X (Set I)) → ProductAlgebra.Algebra X (Set I))
    (a : RegularOpens X) (ha : ⊥ < a) :
    ∃ d : RegularOpens X, d ∈ D ∧ ⊥ < d ∧ d ≤ a ∧
      ∃ S : Set I, S.Countable ∧
        leftHom d ⊓ nullValue E = leftHom d ⊓ nullOverValue (embedding S) E := by
  classical
  let U : CountableBase I → ProductAlgebra.Algebra X (Set I) :=
    fun S => (nullValue E)ᶜ ⊔ nullOverValue (embedding S.val) E
  have hcover : (⨆ S, U S) = ⊤ := by
    apply top_unique
    rw [← sup_compl_eq_top (x := nullValue E)]
    apply sup_le
    · exact iSup_mono (fun _ => le_sup_right)
    · exact le_iSup_of_le ⟨∅, Set.countable_empty⟩ le_sup_left
  obtain ⟨d, hdD, hd, hda, B, hB, hselected⟩ :=
    exists_countable_subcover hD (ccc I) U hcover a ha
  let S : Set I := ⋃ T ∈ B, T.val
  have hS : S.Countable := hB.biUnion (fun T _ => T.property)
  have hbound : leftHom (Y := Set I) d ≤ (nullValue E)ᶜ ⊔ nullOverValue (embedding S) E := by
    apply hselected.trans
    apply iSup_le
    intro T
    apply iSup_le
    intro hT
    apply sup_le_sup_left
    apply nullOverValue_mono
    intro i hi
    exact Set.mem_iUnion.mpr ⟨T, Set.mem_iUnion.mpr ⟨hT, hi⟩⟩
  refine ⟨d, hdD, hd, hda, S, hS, le_antisymm ?_ ?_⟩
  · apply le_inf inf_le_left
    change leftHom d ≤ imp (nullValue E) (nullOverValue (embedding S) E) at hbound
    exact (le_inf (inf_le_left.trans hbound) inf_le_right).trans bv_imp_elim
  · exact inf_le_inf_left _ (nullOverValue_le_nullValue S hS E)

/-- Countable fusion yields one local base for a whole countable family.
The family may be empty, and its index may live in a larger universe. -/
theorem exists_common_local_base {K : Type*} [Countable K]
    {D : Set (RegularOpens X)} (hD : DenseOmegaClosed D)
    (E : K → bSet (ProductAlgebra.Algebra X (Set I)) → ProductAlgebra.Algebra X (Set I))
    (a : RegularOpens X) (ha : ⊥ < a) :
    ∃ d : RegularOpens X, d ∈ D ∧ ⊥ < d ∧ d ≤ a ∧
      ∃ S : Set I, S.Countable ∧ ∀ k,
        leftHom d ⊓ nullValue (E k) = leftHom d ⊓ nullOverValue (embedding S) (E k) := by
  classical
  let P : K → RegularOpens X → Prop := fun k d =>
    ∃ S : Set I, S.Countable ∧
      leftHom d ⊓ nullValue (E k) = leftHom d ⊓ nullOverValue (embedding S) (E k)
  have hmono (k : K) (b d : RegularOpens X) (hdb : d ≤ b) (_hd : ⊥ < d) : P k b → P k d := by
    rintro ⟨S, hS, hE⟩
    refine ⟨S, hS, ?_⟩
    have he := congrArg (fun z => leftHom (Y := Set I) d ⊓ z) hE
    have hcut : leftHom (Y := Set I) d ⊓ leftHom b = leftHom d :=
      inf_eq_left.mpr (OrderHomClass.monotone leftHom hdb)
    simpa only [← inf_assoc, hcut] using he
  obtain ⟨d, hdD, hd, hda, hP⟩ := LocalCertificateFusion.exists_common_refinement hD P a ha
    hmono (fun k b hb _ => by
      obtain ⟨d, _, hd, hdb, S, hS, hE⟩ := exists_local_base hD (E k) b hb
      exact ⟨d, hd, hdb, S, hS, hE⟩)
  choose S hS hE using hP
  let T := ⋃ k, S k
  have hT : T.Countable := Set.countable_iUnion hS
  refine ⟨d, hdD, hd, hda, T, hT, fun k => le_antisymm ?_ ?_⟩
  · rw [hE k]
    exact inf_le_inf_left _ (nullOverValue_mono (Set.subset_iUnion S k) (E k))
  · exact inf_le_inf_left _ (nullOverValue_le_nullValue T hT (E k))

/-- The countable-union law holds globally although common-base attainment
is only local in the closed left factor. -/
theorem nullValue_iSup {K : Type*} [Countable K]
    {D : Set (RegularOpens X)} (hD : DenseOmegaClosed D)
    (E : K → bSet (ProductAlgebra.Algebra X (Set I)) → ProductAlgebra.Algebra X (Set I)) :
    nullValue (fun r => ⨆ k, E k r) = ⨅ k, nullValue (E k) := by
  apply le_antisymm
  · exact le_iInf (fun k => nullValue_antitone (fun r => le_iSup (fun k => E k r) k))
  · apply FiniteCheck.le_of_locally_le
    intro Γ hΓ hΓE
    obtain ⟨a, b, ha, hb, hab⟩ := exists_positive_rectangle_below Γ hΓ
    obtain ⟨d, _, hd, hda, S, hS, hE⟩ := exists_common_local_base hD E a ha
    let Δ := rectangle d b
    have hΔ : ⊥ < Δ := (rectangle_pos_iff d b).mpr ⟨hd, hb⟩
    have hΔΓ : Δ ≤ Γ :=
      (inf_le_inf (OrderHomClass.monotone leftHom hda) le_rfl).trans hab
    refine ⟨Δ, hΔ, hΔΓ, ?_⟩
    apply le_trans ?_ (nullOverValue_le_nullValue S hS _)
    rw [nullOverValue_iSup]
    apply le_iInf
    intro k
    have hk : Δ ≤ leftHom d ⊓ nullValue (E k) :=
      le_inf inf_le_left (hΔΓ.trans (hΓE.trans (iInf_le _ k)))
    exact (hk.trans_eq (hE k)).trans inf_le_right

theorem nullValue_bot : nullValue (X := X) (I := I) (fun _ => ⊥) = ⊤ := by
  apply top_unique
  apply le_trans ?_ (nullOverValue_le_nullValue ∅ Set.countable_empty _)
  apply (le_nullOverValue_iff _ _ _).mpr
  intro r
  rw [compl_bot]
  exact le_top

end Scotts.Cohen.ProductCategoryIdeal
end Mod_Scotts_Cohen_ProductCategoryIdeal

section Mod_Scotts_Cohen_RelativeGenericConjugacy
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Conjugacy of locally generic relative tuples

An actual collapse-valued omega-one schedule captures every coordinate.
Completing the coherent partial-map names yields a full relative automorphism
preserving a prescribed base map. Its conjugacy equations hold on the base
map's retained validity region. At top this gives actual group conjugacy.
Neither ambient CH nor a preexisting ground schedule is assumed.
-/

open bSet collapse_algebra
open scoped Flypitch

namespace Scotts.Cohen.RelativeGenericConjugacy

open Scotts.Forcing CollapsedRequirementSchedule CollapsedRequirementPrefixes
open CollapsedOmegaOneSchedule RelativeConjugacyConstruction RelativeConjugacyKernels

variable {I : Type} {J : Type*} [Uncountable I] [Countable J]

local instance :
    TopologicalSpace (CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals) :=
  Flypitch.collapseSpace CollapseCohen.GroundOmegaOne CollapseCohen.GroundReals

/-- Complete a prescribed partial map exactly, and intertwine two locally
generic relative tuples on any region where that map is locally valid. -/
theorem exists_intertwiner_extending
    (hI : Cardinal.mk I ≤ Cardinal.continuum) (p₀ : CoordinatePartialAuto I)
    (g h : J → RelativeGroup I) (hg : IsLocallyGenericFamily g) (hh : IsLocallyGenericFamily h)
    (Γ : 𝔹_collapse.{0}) (hbase : Γ ≤ validityValue g h p₀) :
    ∃ Φ : RelativeGroup I,
      (∀ b : coordinateFactor p₀.coordinates,
        Φ.val (CollapseCohen.cohenEmbedding I b.val) =
          CollapseCohen.cohenEmbedding I (p₀.iso b).val) ∧
      ∀ (j : J) (z : CollapseCohen.Algebra I),
        CollapseCohen.collapseEmbedding I Γ ⊓ Φ.val ((g j).val z) =
          CollapseCohen.collapseEmbedding I Γ ⊓ (h j).val (Φ.val z) := by
  classical
  let : ∀ i : OmegaOne, Countable (Set.Iio i) := initialSegment_countable
  let : Nonempty OmegaOne := Cardinal.mk_ne_zero_iff.mp (by
    change Cardinal.mk ((Cardinal.aleph 1 : Cardinal.{0}).ord.ToType) ≠ 0
    rw [Cardinal.mk_ord_toType]
    exact ne_of_gt (Cardinal.aleph_pos 1))
  obtain ⟨u, hu, hcover⟩ := exists_schedule_values hI
  let v := stateName p₀ hI g h hg hh u hu
  have hv : ∀ i, (⊤ : 𝔹_collapse.{0}) ≤
      v i ∈ᴮ check (catalogue (stateBound hI)) :=
    stateName_mem p₀ hI g h hg hh u hu
  have hcoh : ∀ i j, i ≤ j → (⊤ : 𝔹_collapse.{0}) ≤
      ⨆ p : CoordinatePartialAuto I, ⨆ q : {q : CoordinatePartialAuto I // q.Extends p},
        (v i =ᴮ check (code (stateBound hI) p)) ⊓
        (v j =ᴮ check (code (stateBound hI) q.val)) :=
    fun _ _ hij => states_coherent p₀ hI g h hg hh u hu hij
  obtain ⟨Φ, hΦ⟩ := CollapsedPartialAutoLimits.exists_completion hI p₀ v hv hcoh
  let w : OmegaOne → CoordinatePartialAuto I → 𝔹_collapse.{0} :=
    fun i p => v i =ᴮ check (code (stateBound hI) p)
  have hcapture (x : I) : (⊤ : 𝔹_collapse.{0}) ≤
      ⨆ i, ⨆ p : {p : CoordinatePartialAuto I // x ∈ p.coordinates}, w i p.val := by
    apply (hcover x).trans
    apply iSup_le
    intro i
    exact (stage_captures p₀ hI g h hg hh u hu i x).trans (le_iSup_of_le i le_rfl)
  refine ⟨Φ, ?_, ?_⟩
  · intro b
    let i : OmegaOne := Classical.choice inferInstance
    exact CollapsedPartialAutoLimits.preserves_base_of_cover hI p₀ v Φ hΦ i
      (state_extends_base p₀ hI g h hg hh u hu i) b
  · exact RelativeConjugacyCompletion.intertwines_of_capture g h Φ Γ w
      (fun i p b => hΦ i p (w i p) le_rfl b)
      (state_label_validity p₀ hI g h hg hh u hu Γ hbase)
      (fun x => le_top.trans (hcapture x))

/-- A base map valid at top extends to an actual conjugacy in the full
relative group, with its prescribed factor action preserved exactly. -/
theorem exists_conjugacy_extending
    (hI : Cardinal.mk I ≤ Cardinal.continuum) (p₀ : CoordinatePartialAuto I)
    (g h : J → RelativeGroup I) (hg : IsLocallyGenericFamily g) (hh : IsLocallyGenericFamily h)
    (hbase : (⊤ : 𝔹_collapse.{0}) ≤ validityValue g h p₀) :
    ∃ Φ : RelativeGroup I,
      (∀ b : coordinateFactor p₀.coordinates,
        Φ.val (CollapseCohen.cohenEmbedding I b.val) =
          CollapseCohen.cohenEmbedding I (p₀.iso b).val) ∧
      ∀ j : J, Φ * g j * Φ⁻¹ = h j := by
  obtain ⟨Φ, hΦ, hinter⟩ := exists_intertwiner_extending hI p₀ g h hg hh ⊤ hbase
  refine ⟨Φ, hΦ, ?_⟩
  intro j
  have heq : Φ * g j = h j * Φ := by
    apply Subtype.ext
    apply DFunLike.ext
    intro z
    change Φ.val ((g j).val z) = (h j).val (Φ.val z)
    simpa only [map_top, top_inf_eq] using hinter j z
  rw [heq, mul_assoc, mul_inv_cancel, mul_one]

/-- Any two countable locally generic tuples are conjugate by an actual
automorphism fixing the collapse factor pointwise. -/
theorem exists_conjugacy (hI : Cardinal.mk I ≤ Cardinal.continuum)
    (g h : J → RelativeGroup I) (hg : IsLocallyGenericFamily g) (hh : IsLocallyGenericFamily h) :
    ∃ Φ : RelativeGroup I, ∀ j : J, Φ * g j * Φ⁻¹ = h j := by
  obtain ⟨Φ, _, hΦ⟩ := exists_conjugacy_extending hI (CoordinatePartialAuto.empty I)
    g h hg hh (by rw [validity_empty])
  exact ⟨Φ, hΦ⟩

end Scotts.Cohen.RelativeGenericConjugacy
end Mod_Scotts_Cohen_RelativeGenericConjugacy

section Mod_Scotts_Forcing_ElementaryMapValues
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Exact Boolean values of the literal elementary-map formula. The syntax,
finite assignment graphs, and satisfaction certificates are internally quantified. -/

open Fol bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.ElementaryMapValues

open AssignmentLocalization BooleanArithmeticTruth ArithmeticFormulaValues ArithmeticSyntaxGrounding

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

noncomputable def assignmentMapValue (N v w f : bSet β) : β :=
  ⨅ i : bSet β, imp (i ∈ᴮ N) (⨅ x : bSet β, ⨅ y : bSet β,
    imp (pair i x ∈ᴮ v) (imp (pair i y ∈ᴮ w) (pair x y ∈ᴮ f)))

noncomputable def sat (C : Code β) (p N g : bSet β) : β :=
  satisfaction C.domain C.zero C.one C.add C.mul p N g

noncomputable def value (C D : Code β) (f : bSet β) : β :=
  assignmentValue C.domain D.domain f ⊓
    ⨅ N : bSet β, imp (N ∈ᴮ omega) (⨅ v : bSet β, imp (assignmentValue N C.domain v)
      (⨅ w : bSet β, imp (assignmentValue N D.domain w)
        (imp (assignmentMapValue N v w f) (⨅ p : bSet β, imp (formulaCodeValue p)
          (_root_.biimp (sat C p N v) (sat D p N w))))))

theorem assignmentMap_entry {N v w f i x y : bSet β} {Γ : β}
    (hmap : Γ ≤ assignmentMapValue N v w f) (hi : Γ ≤ i ∈ᴮ N)
    (hx : Γ ≤ pair i x ∈ᴮ v) (hy : Γ ≤ pair i y ∈ᴮ w) : Γ ≤ pair x y ∈ᴮ f :=
  (le_inf ((le_inf (((le_inf (hmap.trans (iInf_le _ i)) hi).trans bv_imp_elim).trans
    ((iInf_le _ x).trans (iInf_le _ y))) hx).trans bv_imp_elim) hy).trans bv_imp_elim

theorem assignmentMap_tuple_entries {n : ℕ} (v w : Fin n → bSet β) (f : bSet β) {Γ : β}
    (hmap : Γ ≤ assignmentMapValue (check (domainP n)) (tupleGraph v) (tupleGraph w) f) :
    ∀ i, Γ ≤ pair (v i) (w i) ∈ᴮ f := by
  intro i
  apply assignmentMap_entry (i := check (PSet.ofNat i.val)) hmap
  · exact mem_check_of_mem (x := domainP n) (i := i)
  · exact bv_refl.trans_eq (TupleAssignments.tupleGraph_pair_value v i (v i)).symm
  · exact bv_refl.trans_eq (TupleAssignments.tupleGraph_pair_value w i (w i)).symm

section Formula

open Erdos501.FOL Scotts.Arithmetic.ElementaryMaps

set_option backward.isDefEq.respectTransparency false

private theorem context_surjective {α : Type*} {n : ℕ} (v : DVec α n) :
    ∃ xs : Fin n → α, dvecOfCtx xs = v := by
  induction v with
  | nil => exact ⟨Fin.elim0, rfl⟩
  | @cons n x v ih => obtain ⟨xs, rfl⟩ := ih; exact ⟨Fin.snoc xs x, dvecOfCtx_snoc xs x⟩

private theorem syntaxF_realize {n : ℕ} (t : Tm) (v : DVec (bSet β) n) :
    boolean_realize_bounded_formula (S := V β) v (tr (syntaxF t n)) .nil =
      formulaCodeValue (boolean_realize_bounded_term (S := V β) v (trT (t n)) .nil) := by
  obtain ⟨xs, rfl⟩ := context_surjective v
  rw [syntaxF, BooleanComposition.predicateF_one_realize]
  exact formulaCodeFormula_realize _

private theorem satF_realize {n : ℕ} (D z₀ z₁ plus times p N g : Tm) (v : DVec (bSet β) n) :
    boolean_realize_bounded_formula (S := V β) v (tr (satF D z₀ z₁ plus times p N g n)) .nil =
      satisfaction (boolean_realize_bounded_term (S := V β) v (trT (D n)) .nil)
        (boolean_realize_bounded_term (S := V β) v (trT (z₀ n)) .nil)
        (boolean_realize_bounded_term (S := V β) v (trT (z₁ n)) .nil)
        (boolean_realize_bounded_term (S := V β) v (trT (plus n)) .nil)
        (boolean_realize_bounded_term (S := V β) v (trT (times n)) .nil)
        (boolean_realize_bounded_term (S := V β) v (trT (p n)) .nil)
        (boolean_realize_bounded_term (S := V β) v (trT (N n)) .nil)
        (boolean_realize_bounded_term (S := V β) v (trT (g n)) .nil) := by
  obtain ⟨xs, rfl⟩ := context_surjective v
  rw [satF, BooleanComposition.predicateF_realize]
  exact ArithmeticFormulaValues.satisfactionFormula_realize _ _ _ _ _ _ _ _

private theorem material_biimp (a b : β) : _root_.biimp a b = bihimp a b := by
  simp only [_root_.biimp, bihimp, himp_eq, imp, sup_comm, inf_comm]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem elementaryMapFormula_realize (C D : Code β) (f : bSet β) :
    boolean_realize_bounded_formula (S := V β)
      (.cons f (.cons D.mul (.cons D.add (.cons D.one (.cons D.zero (.cons D.domain
        (.cons C.mul (.cons C.add (.cons C.one (.cons C.zero (.cons C.domain .nil)))))))))))
      (tr elementaryMapFormula) .nil = value C D f := by
  simp only [elementaryMapFormula, elementaryMapF, allIn, allF, impF, iffF, andF,
    tr_inf, tr_all, tr_imp, tr_iff, boolean_realize_bounded_formula_and,
    boolean_realize_bounded_formula_biimp, boolean_realize_bounded_formula,
    syntaxF_realize, satF_realize]
  simp only [Scotts.FOL.Satisfaction.assignmentF, isFunF, assignmentMapF, appF,
    allIn, exIn, allF, exF, andF, impF, memF, eqF, varT, pairT, omT,
    tr_inf, tr_equal, tr, trT, FirstOrder.Language.Relations.boundedFormula₂,
    FirstOrder.Language.Relations.boundedFormula,
    Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, dif_pos, Matrix.cons_val_zero, Matrix.cons_val_one,
    boolean_realize_bounded_formula_and, boolean_realize_bounded_formula_mem',
    boolean_realize_bounded_formula, boolean_realize_bounded_term, DVec.nth, V_forall,
    imp_bot, compl_iInf, compl_compl]
  simp only [← material_biimp]
  rfl

end Formula
end Scotts.Forcing.ElementaryMapValues
end Mod_Scotts_Forcing_ElementaryMapValues

section Mod_Scotts_Forcing_BooleanArithmeticAutomorphisms
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Actual automorphism covariance of arithmetic truth, localized to genuine
finite assignments. This follows from covariance of the literal certificate
formula, whose correctness has already been proved for arbitrary names. -/

open Fol bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.BooleanArithmeticAutomorphisms

set_option backward.isDefEq.respectTransparency false

open BooleanArithmeticTruth ArithmeticCheckSets AssignmentLocalization
open Scotts.Arithmetic.SyntaxTrees

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

noncomputable def mapCode (σ : β ≃o β) (C : Code β) : Code β :=
  ⟨mapName σ C.domain, mapName σ C.zero, mapName σ C.one,
    mapName σ C.add, mapName σ C.mul⟩

theorem mapName_tupleGraph (σ : β ≃o β) {n} (v : Fin n → bSet β) :
    mapName σ (tupleGraph v) = tupleGraph (fun i => mapName σ (v i)) := by
  simp only [tupleGraph, Scotts.Cohen.familyName, mapName_mk,
    Expanded.mapName_pair, mapName_check, map_top]

theorem term_covariance (σ : β ≃o β) (C : Code β) (t : TermTree) {n}
    (v : Fin n → bSet β) (z : bSet β) {Γ : β}
    (hv : ∀ i, Γ ≤ v i ∈ᴮ C.domain) (hz : Γ ≤ z ∈ᴮ C.domain) :
    σ (Γ ⊓ termValue C t v z) = σ Γ ⊓ termValue (mapCode σ C) t
      (fun i => mapName σ (v i)) (mapName σ z) := by
  have hv' (i) : σ Γ ≤ mapName σ (v i) ∈ᴮ (mapCode σ C).domain := by
    rw [mapCode, mapName_mem]
    exact σ.monotone (hv i)
  have hz' : σ Γ ≤ mapName σ z ∈ᴮ (mapCode σ C).domain := by
    rw [mapCode, mapName_mem]
    exact σ.monotone hz
  rw [← BooleanArithmeticTermConstruction.evaluationFormula_eq_termValue C t v z hv hz,
    ← BooleanArithmeticTermConstruction.evaluationFormula_eq_termValue (mapCode σ C) t
      (fun i => mapName σ (v i)) (mapName σ z) hv' hz', OrderIso.map_inf]
  congr 1
  rw [← Expanded.boundedFormula_covariance]
  simp only [DVec.map, mapName_tupleGraph, name, mapName_check, mapCode]

theorem formula_covariance (σ : β ≃o β) (C : Code β) (p : FormulaTree) {n}
    (v : Fin n → bSet β) {Γ : β} (hv : ∀ i, Γ ≤ v i ∈ᴮ C.domain) :
    σ (Γ ⊓ formulaTruth C p v) = σ Γ ⊓ formulaTruth (mapCode σ C) p
      (fun i => mapName σ (v i)) := by
  have hv' (i) : σ Γ ≤ mapName σ (v i) ∈ᴮ (mapCode σ C).domain := by
    rw [mapCode, mapName_mem]
    exact σ.monotone (hv i)
  rw [← BooleanArithmeticFormulaConstruction.satisfactionFormula_eq_formulaTruth C p v hv,
    ← BooleanArithmeticFormulaConstruction.satisfactionFormula_eq_formulaTruth (mapCode σ C) p
      (fun i => mapName σ (v i)) hv', OrderIso.map_inf]
  congr 1
  rw [← Expanded.boundedFormula_covariance]
  simp only [DVec.map, mapName_tupleGraph, name, mapName_check, mapCode]

end Scotts.Forcing.BooleanArithmeticAutomorphisms
end Mod_Scotts_Forcing_BooleanArithmeticAutomorphisms

section Mod_Scotts_Forcing_InternalUltrapowerElementarity
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! The diagonal map into the actual Boolean ultrapower is elementary for all
finite arithmetic formulas, including mixed natural-number parameters. -/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.InternalUltrapowerElementarity

open ArithmeticOperations InternalUltrapowerRelations InternalUltrapowerCode InternalUltrapowerTerms
open InternalUltrapowerCoordinates InternalUltrapowerTruthSets InternalUltrafilterLogic
open BooleanArithmeticTruth BooleanArithmeticCongruence InternalLos
open Scotts.Arithmetic.SyntaxTrees
variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

theorem constant_truthName_omega (a : β) : a ≤ truthName (fun _ => a) =ᴮ omega := by
  apply omega_subset_ext (le_top.trans (truthName_subset _)) (bSet.subset_of_eq bv_refl)
  intro n
  rw [numeral_mem_truthName, top_unique (numeral_mem_omega n), inf_idem, inf_top_eq]

theorem constant_truthName_empty (a : β) : aᶜ ≤ truthName (fun _ => a) =ᴮ ∅ := by
  apply omega_subset_ext (le_top.trans (truthName_subset _)) empty_subset
  intro n
  have hem : numeral n ∈ᴮ (∅ : bSet β) = ⊥ := le_antisymm (bot_of_mem_empty le_rfl) bot_le
  rw [numeral_mem_truthName, hem, inf_bot_eq, compl_inf_self]

theorem constant_truthName_value {U : bSet β} {Γ : β} (hU : Γ ≤ InternalUltrafilter.value U) (a : β) :
    Γ ⊓ (truthName (fun _ => a) ∈ᴮ U) = Γ ⊓ a := by
  apply le_antisymm
  · apply le_inf inf_le_left
    conv_rhs => rw [← compl_compl a]
    apply le_compl_iff_disjoint_left.mpr
    apply disjoint_iff_inf_le.mpr
    exact bv_absurd _ (subst_congr_mem_left' (inf_le_left.trans (constant_truthName_empty a))
      (inf_le_right.trans inf_le_right))
      (inf_le_right.trans (inf_le_left.trans (InternalUltrafilter.empty_not_mem hU)))
  · exact le_inf inf_le_left (subst_congr_mem_left' (bv_symm (inf_le_right.trans (constant_truthName_omega a)))
      (inf_le_left.trans (hU.trans (inf_le_right.trans inf_le_left))))

theorem constant_formulaSet (p : FormulaTree) {n : ℕ} (v : Fin n → bSet β) {Γ : β}
    (hv : ∀ i, Γ ≤ v i ∈ᴮ omega) :
    Γ ≤ formulaSet p (fun i => constantSequence (v i)) =ᴮ
      truthName (fun _ => formulaTruth canonical p v) := by
  apply truthName_congr
  intro m
  exact formula_congr canonical p _ v (fun i => constant_at (hv i) m)

/-- Elementarity of the actual diagonal map for every actual finite formula
and every tuple of internally natural parameters. -/
theorem elementary (U : bSet β) (p : FormulaTree) {n : ℕ} (v : Fin n → bSet β) {Γ : β}
    (hU : Γ ≤ InternalUltrafilter.value U) (hv : ∀ i, Γ ≤ v i ∈ᴮ omega) :
    Γ ⊓ formulaTruth (ultrapower U) p (fun i => className U (constantSequence (v i))) =
      Γ ⊓ formulaTruth canonical p v :=
  (los U p (fun i => constantSequence (v i)) hU (fun i => constantSequence_function (hv i))).trans
    ((restricted_mem_congr (constant_formulaSet p v hv)).trans
      (constant_truthName_value hU (formulaTruth canonical p v)))

open ArithmeticCheckSets AssignmentLocalization

/-- The elementary equality uses the original literal set-theoretic
satisfaction predicate on both sides. -/
theorem literal_elementary (U : bSet β) (p : FormulaTree) {n : ℕ} (v : Fin n → bSet β) {Γ : β}
    (hU : Γ ≤ InternalUltrafilter.value U) (hv : ∀ i, Γ ≤ v i ∈ᴮ omega) :
    Γ ⊓ Fol.boolean_realize_bounded_formula (S := V β)
      (.cons (tupleGraph (fun i => className U (constantSequence (v i))))
        (.cons (check (domainP n)) (.cons (name p.code)
          (.cons (ultrapower U).mul (.cons (ultrapower U).add (.cons (ultrapower U).one
            (.cons (ultrapower U).zero (.cons (ultrapower U).domain .nil))))))))
      (Erdos501.FOL.tr Scotts.Arithmetic.Satisfaction.satisfactionFormula) .nil =
    Γ ⊓ Fol.boolean_realize_bounded_formula (S := V β)
      (.cons (tupleGraph v) (.cons (check (domainP n)) (.cons (name p.code)
        (.cons (canonical (β := β)).mul (.cons canonical.add (.cons canonical.one
          (.cons canonical.zero (.cons canonical.domain .nil))))))))
      (Erdos501.FOL.tr Scotts.Arithmetic.Satisfaction.satisfactionFormula) .nil :=
  (BooleanArithmeticFormulaConstruction.satisfactionFormula_eq_formulaTruth (ultrapower U) p
    (fun i => className U (constantSequence (v i)))
    (fun i => class_mem_quotient (constantSequence_function (hv i)))).trans
      ((elementary U p v hU hv).trans
        (BooleanArithmeticFormulaConstruction.satisfactionFormula_eq_formulaTruth canonical p v hv).symm)

end Scotts.Forcing.InternalUltrapowerElementarity
end Mod_Scotts_Forcing_InternalUltrapowerElementarity

section Mod_Scotts_Forcing_HereditaryZFCollection
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Collection in the actual hereditary Boolean structure, followed by the
literal membership-formula collection scheme with all parameters retained. -/

open Fol bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.HereditaryZFCollection

set_option backward.isDefEq.respectTransparency false

open GroundRealHereditary HereditaryBooleanModel HereditaryZFBase PureBooleanSyntax

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

theorem collection (a : Carrier β) (R : bSet β → bSet β → β)
    (hleft : ∀ y, B_ext (fun x => R x y)) (hright : ∀ x, B_ext (R x)) :
    (⨅ x : Carrier β, imp (x.val ∈ᴮ a.val) (⨆ y : Carrier β, R x.val y.val)) ≤
      ⨆ b : Carrier β, ⨅ x : Carrier β, imp (x.val ∈ᴮ a.val)
        (⨆ y : Carrier β, (y.val ∈ᴮ b.val) ⊓ R x.val y.val) := by
  let P : bSet β → β := fun x => ⨆ y : bSet β, hereditary y ⊓ R x y
  have hP : B_ext P := B_ext_iSup (h := fun y => B_ext_inf B_ext_const (hleft y))
  have hprem : (⨅ x : Carrier β, imp (x.val ∈ᴮ a.val) (⨆ y : Carrier β, R x.val y.val)) =
      ⨅ x : bSet β, imp (x ∈ᴮ a.val) (P x) := by
    calc
      _ = ⨅ x : Carrier β, imp (x.val ∈ᴮ a.val) (P x.val) := by
        apply iInf_congr; intro x
        rw [exists_eq _ (hright x.val)]
      _ = _ := forall_mem_eq a P hP
  let Q : bSet β → β := fun b => ⨅ x : bSet β, imp (x ∈ᴮ a.val)
    (⨆ y : bSet β, hereditary y ⊓ ((y ∈ᴮ b) ⊓ R x y))
  have hQ : B_ext Q := B_ext_iInf (h := fun x => B_ext_imp (h₁ := B_ext_const)
    (h₂ := B_ext_iSup (h := fun y => B_ext_inf B_ext_const
      (B_ext_inf B_ext_mem_right B_ext_const))))
  have hconcl : (⨆ b : Carrier β, ⨅ x : Carrier β, imp (x.val ∈ᴮ a.val)
      (⨆ y : Carrier β, (y.val ∈ᴮ b.val) ⊓ R x.val y.val)) =
      ⨆ b : bSet β, hereditary b ⊓ Q b := by
    rw [← exists_eq Q hQ]
    apply iSup_congr; intro b
    let T : bSet β → β := fun x => ⨆ y : bSet β, hereditary y ⊓ ((y ∈ᴮ b.val) ⊓ R x y)
    have hT : B_ext T := B_ext_iSup (h := fun y => B_ext_inf B_ext_const
      (B_ext_inf B_ext_const (hleft y)))
    calc
      _ = ⨅ x : Carrier β, imp (x.val ∈ᴮ a.val) (T x.val) := by
        apply iInf_congr; intro x
        rw [exists_eq _ (B_ext_inf B_ext_mem_left (hright x.val))]
      _ = _ := forall_mem_eq a T hT
  rw [hprem, hconcl]
  have h := HereditaryRankStages.collect_hereditary_values R hleft hright a.val
  simpa only [P, Q, inf_assoc, inf_left_comm, inf_comm] using h

theorem premise_variables {n} (v : Fin (n + 1) → Carrier β) (x y : Carrier β) :
    (Fin.cons y (Fin.cons x v)) ∘ PureZFTheory.collectionPremiseVariables =
      Fin.cons y (Fin.cons x (fun i => v i.succ)) := by
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  exact Fin.cases rfl (fun _ => rfl) j

theorem conclusion_variables {n} (v : Fin (n + 1) → Carrier β) (b x y : Carrier β) :
    (Fin.cons y (Fin.cons x (Fin.cons b v))) ∘ PureZFTheory.collectionConclusionVariables =
      Fin.cons y (Fin.cons x (fun i => v i.succ)) := by
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  exact Fin.cases rfl (fun _ => rfl) j

theorem relation_truth {n} (p : Formula (n + 2)) (v : Fin n → Carrier β) (x y : Carrier β) :
    truth p (Fin.cons y (Fin.cons x v)) =
      HereditaryRelativization.relationValue p (vector (fun i => (v i).val)) x.val y.val := by
  rw [truth_eq_relative]
  unfold HereditaryRelativization.relationValue
  rw [HereditaryRelativization.relativize_realize]
  congr 1
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  refine Fin.cases rfl (fun k => ?_) j
  exact (vector_nth (fun i => (v i).val) k).symm

theorem truth_collectionBody {n} (p : Formula (n + 2)) (v : Fin (n + 1) → Carrier β) :
    (⊤ : β) ≤ truth (PureZFTheory.collectionBody p) v := by
  simp only [PureZFTheory.collectionBody, truth, truth_ex, truth_conj, truth_rename,
    premise_variables, conclusion_variables, Fin.cons_zero, Fin.cons_one]
  change (⊤ : β) ≤ imp
    (⨅ x : Carrier β, imp (x.val ∈ᴮ (v 0).val)
      (⨆ y : Carrier β, truth p (Fin.cons y (Fin.cons x (fun i => v i.succ)))))
    (⨆ b : Carrier β, ⨅ x : Carrier β, imp (x.val ∈ᴮ (v 0).val)
      (⨆ y : Carrier β, (y.val ∈ᴮ b.val) ⊓
        truth p (Fin.cons y (Fin.cons x (fun i => v i.succ)))))
  simp only [relation_truth]
  rw [← _root_.deduction, top_inf_eq]
  exact collection (v 0) _ (HereditaryRelativization.relationValue_left_ext p _)
    (HereditaryRelativization.relationValue_right_ext p _)

theorem truth_collection {n} (p : Formula (n + 2)) :
    (⊤ : β) ≤ truth (PureZFTheory.collection p) Fin.elim0 :=
  close_truth _ (truth_collectionBody p)

end Scotts.Forcing.HereditaryZFCollection
end Mod_Scotts_Forcing_HereditaryZFCollection

section Mod_Scotts_Cohen_BooleanLocalDecision
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! Boolean local decision from the proved all-generic reading. The result is
an inequality of actual Boolean truth values, covering all conditions at
once. The final endpoint discharges the reading hypothesis for actual formulas
with arbitrary-rank parameters invariant under a countable base fixer. -/

namespace Scotts.Cohen

open Set bSet Fol Lattice Scotts.Forcing Scotts.Forcing.GroundStructure OpenReading
open scoped Flypitch

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

theorem bitPattern_ext_real (q : Condition ℕ) :
    B_ext (fun r : bSet β => bitPattern (nameBits r) q) := by
  have he : (fun r : bSet β => bitPattern (nameBits r) q) =
      patternValue (check (finiteCode q.positive)) (check (finiteCode q.negative)) :=
    funext fun r => (patternValue_eq_bitPattern q r).symm
  rw [he]
  exact patternValue_ext_real _ _

variable {α : Type} [NontrivialCompleteBooleanAlgebra α]
variable {I : Type} [Uncountable I]

theorem coefficient_le_categoryNullValue (j : CompleteLatticeHom α (Algebra I))
    (s : Set I) (hs : s.Countable) (hj : ∀ a, Supports s (j a).val)
    (E : bSet (Algebra I) → Algebra I) (hE : B_ext E) (a : α) (q : Condition ℕ)
    (hread : ∀ r : bSet (Algebra I), (⊤ : Algebra I) ≤ r ⊆ᴮ omega →
      MeetsBaseDenseNames j r → j a ⊓ bitPattern (nameBits r) q ≤ E r) :
    j a ≤ categoryNullValue (fun r => bitPattern (nameBits r) q ⊓ (E r)ᶜ) := by
  obtain ⟨e, he, hreal, _⟩ := exists_fresh_coordinateReal s hs
  apply le_trans _ (nullOverValue_le_categoryNullValue s hs _)
  apply le_nullOverValue_of_top_tests (coordinateHom s) _
    (B_ext_inf (bitPattern_ext_real q) (B_ext_neg (h := hE))) (coordinateReal e) hreal
    (relativeGenericOver_coordinateReal s e he)
  intro r hr hg
  have hgj : MeetsBaseDenseNames j r := (baseGenericValue_top_iff j r).mp
    (((baseGenericValue_top_iff _ _).mpr hg).trans (baseGenericValue_le_supportedHom j s hj r))
  apply le_compl_iff_disjoint_right.mpr
  apply disjoint_iff_inf_le.mpr
  rw [← inf_assoc]
  exact (inf_le_inf_right _ (hread r hr hgj)).trans_eq inf_compl_eq_bot

/-- Wherever `E` is not null, some finite cylinder is conull in `E`.
The existential over cylinders is the displayed Boolean supremum. -/
theorem category_local_decision_of_reading (j : CompleteLatticeHom α (Algebra I))
    (s : Set I) (hs : s.Countable) (hj : ∀ a, Supports s (j a).val)
    (E : bSet (Algebra I) → Algebra I) (hE : B_ext E) (d : Condition ℕ → α)
    (hread : ∀ r : bSet (Algebra I), (⊤ : Algebra I) ≤ r ⊆ᴮ omega →
      MeetsBaseDenseNames j r → E r = ⨆ q, j (d q) ⊓ bitPattern (nameBits r) q) :
    (categoryNullValue E)ᶜ ≤ ⨆ q : Condition ℕ,
      categoryNullValue (fun r => bitPattern (nameBits r) q ⊓ (E r)ᶜ) := by
  rw [categoryNullValue_eq_compl_of_reading j s hs hj E hE d hread, compl_compl]
  apply iSup_mono
  intro q
  apply coefficient_le_categoryNullValue j s hs hj E hE (d q) q
  intro r hr hg
  rw [hread r hr hg]
  exact le_iSup (fun q => j (d q) ⊓ bitPattern (nameBits r) q) q

/-- Actual expanded-ground formulas with base-invariant parameters have a
coefficient reading to which the Boolean category computations apply. -/
theorem ground_formula_category_reading (T : Set I) (hT : T.Countable) (s : Set T)
    (ρ : Algebra ℕ ≃o Algebra {i : T // i ∉ s})
    {n : ℕ} (φ : bounded_formula language (n + 1)) (w : DVec (bSet (Algebra I)) n)
    (hw : ∀ σ : Algebra I ≃o Algebra I,
      (∀ a : Algebra s, σ (coordinateHom T (coordinateHom s a)) =
        coordinateHom T (coordinateHom s a)) →
      ∀ i : Fin n, (⊤ : Algebra I) ≤ mapName σ (w.nth i.val i.isLt) =ᴮ w.nth i.val i.isLt) :
    ∃ d : Condition ℕ → Algebra s, ∀ r : bSet (Algebra I),
      (⊤ : Algebra I) ≤ r ⊆ᴮ omega →
      MeetsBaseDenseNames ((coordinateHom T).comp (coordinateHom s)) r →
      realize φ (.cons r w) = ⨆ q,
        coordinateHom T (coordinateHom s (d q)) ⊓ bitPattern (nameBits r) q := by
  let : Countable T := hT.to_subtype
  obtain ⟨b, hb⟩ := coordinate_reference_reading T s ρ φ w hw
  refine ⟨productSection (coordinateHom s) (complementCohenHom s ρ) b, ?_⟩
  intro r hr hg
  have hread := relative_all_generic_open_reading s ρ (coordinateHom T)
    (coordinateHom_injective T) φ w hw b hb r hr hg
  simpa only [productOpenName, homName_conditionFamilyName, openValue_conditionFamilyName,
    patternValue_eq_bitPattern, CompleteLatticeHom.comp_apply] using hread

theorem ground_formula_category_local_decision (T : Set I) (hT : T.Countable) (s : Set T)
    (ρ : Algebra ℕ ≃o Algebra {i : T // i ∉ s})
    {n : ℕ} (φ : bounded_formula language (n + 1)) (w : DVec (bSet (Algebra I)) n)
    (hw : ∀ σ : Algebra I ≃o Algebra I,
      (∀ a : Algebra s, σ (coordinateHom T (coordinateHom s a)) =
        coordinateHom T (coordinateHom s a)) →
      ∀ i : Fin n, (⊤ : Algebra I) ≤ mapName σ (w.nth i.val i.isLt) =ᴮ w.nth i.val i.isLt) :
    (categoryNullValue (fun r => realize φ (.cons r w)))ᶜ ≤ ⨆ q : Condition ℕ,
      categoryNullValue (fun r => bitPattern (nameBits r) q ⊓ (realize φ (.cons r w))ᶜ) := by
  obtain ⟨d, hd⟩ := ground_formula_category_reading T hT s ρ φ w hw
  exact category_local_decision_of_reading ((coordinateHom T).comp (coordinateHom s))
    T hT (fun a => coordinateProjection_preimage_supported T _) _ (realize_first_ext φ w) d hd

end Scotts.Cohen
end Mod_Scotts_Cohen_BooleanLocalDecision

section Mod_Scotts_Cohen_ProductAllGenericTruthBelow
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Product truth readings below retained conditions

Both parameter invariance and the reference reading may hold only below the
retained condition. That condition is required to be fixed by the actual base
fixers; arbitrary left conditions satisfy this automatically. A separate
coefficient-localization theorem supplies actual local reference readings in
countable product factors containing prescribed coordinates.
-/

namespace Scotts.Cohen.ProductAllGenericTruth

set_option backward.isDefEq.respectTransparency false

open Set bSet Fol Flypitch Flypitch.RegularOpens Scotts.Forcing
open ProductAlgebra ProductRelativeAutomorphisms ProductCoordinateFactors
open GroundStructure OpenReading
open scoped Flypitch

theorem cut_eq_of_dense_refinements {β : Type} [NontrivialCompleteBooleanAlgebra β]
    (Δ b c : β)
    (h : ∀ Γ : β, ⊥ < Γ → Γ ≤ Δ → ∃ q : β, ⊥ < q ∧ q ≤ Γ ∧ q ⊓ b = q ⊓ c) :
    Δ ⊓ b = Δ ⊓ c := by
  apply eq_of_dense_local_agreement
  intro Γ hΓ
  by_cases hz : Γ ⊓ Δ = ⊥
  · refine ⟨Γ, hΓ, le_rfl, ?_⟩
    simp only [← inf_assoc, hz, bot_inf_eq]
  · obtain ⟨q, hq, hqΓ, hbc⟩ := h (Γ ⊓ Δ) (bot_lt_iff_ne_bot.mpr hz) inf_le_right
    refine ⟨q, hq, hqΓ.trans inf_le_left, ?_⟩
    simpa only [← inf_assoc, inf_eq_left.mpr (hqΓ.trans inf_le_right)] using hbc

variable {I X : Type} [Uncountable I] [TopologicalSpace X] [Nonempty X]

theorem truth_transfer_below {D : Set (RegularOpens X)} (hD : DenseOmegaClosed D)
    (S : Set I) (hS : S.Countable)
    (j : CompleteLatticeHom (ProductAlgebra.Algebra X (Set S)) (ProductAlgebra.Algebra X (Set I)))
    (hj : ∀ a : RegularOpens X, j (leftHom a) = leftHom a)
    (Δ : ProductAlgebra.Algebra X (Set I))
    {n : ℕ} (φ : bounded_formula language (n + 1))
    (x : bSet (ProductAlgebra.Algebra X (Set S)))
    (w : DVec (bSet (ProductAlgebra.Algebra X (Set I))) n)
    (hfixed : ∀ σ : leftFixer X (Set I),
      (∀ b : Scotts.Cohen.Algebra S,
        j (rightHom b) = rightHom (coordinateHom S b) →
        σ.val (rightHom (coordinateHom S b)) = rightHom (coordinateHom S b)) →
      σ.val Δ = Δ ∧ ∀ i : Fin n, Δ ≤ mapName σ.val (w.nth i.val i.isLt) =ᴮ w.nth i.val i.isLt)
    (b : ProductAlgebra.Algebra X (Set S))
    (hb : Δ ⊓ realize φ (.cons (homName (embedding S) x) w) = Δ ⊓ embedding S b) :
    Δ ⊓ realize φ (.cons (homName j x) w) = Δ ⊓ j b := by
  apply cut_eq_of_dense_refinements
  intro Γ hΓ hΓΔ
  obtain ⟨q, σ, hq, hqΓ, hlocal, hcommon⟩ :=
    ProductLocalConjugacy.exists_local_conjugacy hD S hS j hj Γ hΓ
  obtain ⟨hΔ, hw⟩ := hfixed σ hcommon
  have hqΔ : q ≤ Δ := hqΓ.trans hΓΔ
  have hn := mapName_homName_eq_of_local_agreement σ.val (embedding S) j q hlocal x
  have henv : ∀ i : Fin (n + 1),
      q ≤ (DVec.map (mapName σ.val) (.cons (homName (embedding S) x) w)).nth i.val i.isLt =ᴮ
        (DVec.cons (homName j x) w).nth i.val i.isLt := by
    intro ⟨i, hi⟩
    cases i with
    | zero => exact hn
    | succ i =>
        change q ≤ (DVec.map (mapName σ.val) w).nth i (by omega) =ᴮ w.nth i (by omega)
        rw [DVec.map_nth]
        exact hqΔ.trans (hw ⟨i, by omega⟩)
  have hcov := congrArg σ.val hb
  rw [map_inf, map_inf, hΔ] at hcov
  have hcovq := congrArg (fun z => q ⊓ z) hcov
  simp only [← inf_assoc, inf_eq_left.mpr hqΔ] at hcovq
  refine ⟨q, hq, hqΓ, ?_⟩
  calc
    q ⊓ realize φ (.cons (homName j x) w) =
        q ⊓ realize φ (DVec.map (mapName σ.val) (.cons (homName (embedding S) x) w)) :=
      (realize_congr_below φ _ _ q henv).symm
    _ = q ⊓ σ.val (realize φ (.cons (homName (embedding S) x) w)) := by rw [realize_covariance]
    _ = q ⊓ σ.val (embedding S b) := hcovq
    _ = q ⊓ j b := hlocal b

omit [Uncountable I] in
theorem fixes_base_of_common_right (S : Set I) (t : Set S)
    (ρ : Scotts.Cohen.Algebra ℕ ≃o Scotts.Cohen.Algebra {i : S // i ∉ t})
    (r : bSet (ProductAlgebra.Algebra X (Set I))) (hr : MeetsBaseDenseNames (baseHom S t) r)
    (σ : leftFixer X (Set I))
    (hcommon : ∀ c : Scotts.Cohen.Algebra S,
      jointHom S t ρ r hr (rightHom c) = rightHom (coordinateHom S c) →
      σ.val (rightHom (coordinateHom S c)) = rightHom (coordinateHom S c))
    (a : ProductAlgebra.Algebra X (Set t)) : σ.val (baseHom S t a) = baseHom S t a := by
  have heq := ProductLocalConjugacy.cut_eq_of_factor_agreement
    ((CompleteLatticeHom.OrderIso.toCompleteLatticeHom σ.val).comp (baseHom S t))
    (baseHom S t) ⊤ (fun c => by
      change ⊤ ⊓ σ.val (embedding S (embedding t (leftHom c))) =
        ⊤ ⊓ embedding S (embedding t (leftHom c))
      simp only [embedding_leftHom, top_inf_eq]
      exact σ.property c) (fun c => by
      change ⊤ ⊓ σ.val (embedding S (embedding t (rightHom c))) =
        ⊤ ⊓ embedding S (embedding t (rightHom c))
      simp only [embedding_rightHom, top_inf_eq]
      apply hcommon (coordinateHom t c)
      have hc := jointHom_base S t ρ r hr (rightHom c)
      simpa only [baseHom, CompleteLatticeHom.comp_apply, embedding_rightHom] using hc) a
  change ⊤ ⊓ σ.val (baseHom S t a) = ⊤ ⊓ baseHom S t a at heq
  simpa only [top_inf_eq] using heq

/-- The same base open-code name works on the retained condition, with
only local parameter invariance and a local reference truth equality. -/
theorem all_generic_open_reading_below {D : Set (RegularOpens X)} (hD : DenseOmegaClosed D)
    (S : Set I) (hS : S.Countable) (t : Set S)
    (ρ : Scotts.Cohen.Algebra ℕ ≃o Scotts.Cohen.Algebra {i : S // i ∉ t})
    (Δ : ProductAlgebra.Algebra X (Set I))
    {n : ℕ} (φ : bounded_formula language (n + 1))
    (w : DVec (bSet (ProductAlgebra.Algebra X (Set I))) n)
    (hfixed : ∀ σ : leftFixer X (Set I),
      (∀ a : ProductAlgebra.Algebra X (Set t), σ.val (baseHom S t a) = baseHom S t a) →
      σ.val Δ = Δ ∧ ∀ i : Fin n, Δ ≤ mapName σ.val (w.nth i.val i.isLt) =ᴮ w.nth i.val i.isLt)
    (b : ProductAlgebra.Algebra X (Set S))
    (hb : Δ ⊓ realize φ (.cons (homName (embedding S)
      (realName (fun n => realHom t ρ (coordinateBit n)))) w) = Δ ⊓ embedding S b) :
    ∀ r : bSet (ProductAlgebra.Algebra X (Set I)),
      (⊤ : ProductAlgebra.Algebra X (Set I)) ≤ r ⊆ᴮ omega →
      MeetsBaseDenseNames (baseHom S t) r →
      Δ ⊓ realize φ (.cons r w) = Δ ⊓ openValue
        (homName (baseHom S t) (productOpenName (embedding t) (realHom t ρ) b)) r := by
  intro r hreal hr
  let j := jointHom S t ρ r hr
  let x : bSet (ProductAlgebra.Algebra X (Set S)) :=
    realName (fun n => realHom t ρ (coordinateBit n))
  have ht := truth_transfer_below hD S hS j (jointHom_left S t ρ r hr) Δ φ x w
    (fun σ hc => hfixed σ (fixes_base_of_common_right S t ρ r hr σ hc)) b hb
  have he := ext_inf_eq_of_eq (realize_first_ext φ w) (homName j x) r Δ
    (le_top.trans (jointHom_real S t ρ r hr hreal))
  exact he.symm.trans (ht.trans (congrArg (fun z => Δ ⊓ z) (jointHom_open_reading S t ρ r hr b)))

omit [Uncountable I] in
/-- Actual coefficient localization gives a local reference reading in a
countable product factor containing any prescribed countable coordinates. -/
theorem exists_local_reference_factor {D : Set (RegularOpens X)} (hD : DenseOmegaClosed D)
    (A : ProductAlgebra.Algebra X (Set I)) (T : Set I) (hT : T.Countable)
    (a : RegularOpens X) (ha : ⊥ < a) :
    ∃ d : RegularOpens X, d ∈ D ∧ ⊥ < d ∧ d ≤ a ∧
      ∃ S : Set I, S.Countable ∧ T ⊆ S ∧ ∃ b : ProductAlgebra.Algebra X (Set S),
        leftHom d ⊓ A = leftHom d ⊓ embedding S b := by
  obtain ⟨d, hdD, hd, hda, U, hU, b, hb⟩ :=
    ProductParameterSupport.exists_local_coefficient_support hD (fun _ : Unit => A) a ha
  let S := T ∪ U
  let c : coordinateFactor S := ⟨(b ()).val, (b ()).property.mono Set.subset_union_right⟩
  let v := (coordinateFactorIso S).symm c
  have hv : coordinateHom S v = (b ()).val := coordinateEmbed_factorIso_symm S c
  refine ⟨d, hdD, hd, hda, S, hT.union hU, Set.subset_union_left, rightHom v, ?_⟩
  rw [embedding_rightHom, hv]
  exact hb ()

end Scotts.Cohen.ProductAllGenericTruth
end Mod_Scotts_Cohen_ProductAllGenericTruthBelow

section Mod_Scotts_Cohen_ProductCategoryLocality
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Conditional laws for product category nullity

All localization coefficients are arbitrary conditions in the full product.
The basic conditional laws do not need closure of the left factor. Its dense
countable closure is used only for finite unions, through the already proved
countable-union law. These laws allow locally supported parameters and readings
to be used without replacing the original condition by top.
-/

namespace Scotts.Cohen.ProductCategoryIdeal

set_option backward.isDefEq.respectTransparency false

open Set bSet Lattice Flypitch Flypitch.RegularOpens Scotts.Forcing
open ProductAlgebra ProductCoordinateFactors OpenReading
open scoped Flypitch

variable {I X : Type} [TopologicalSpace X] [Nonempty X]

theorem nullOverValue_mono_below {α : Type} [NontrivialCompleteBooleanAlgebra α]
    (j : CompleteLatticeHom α (ProductAlgebra.Algebra X (Set I)))
    (E F : bSet (ProductAlgebra.Algebra X (Set I)) → ProductAlgebra.Algebra X (Set I))
    (Γ : ProductAlgebra.Algebra X (Set I)) (h : ∀ r, Γ ⊓ F r ≤ E r) :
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

theorem nullValue_mono_below
    (E F : bSet (ProductAlgebra.Algebra X (Set I)) → ProductAlgebra.Algebra X (Set I))
    (Γ : ProductAlgebra.Algebra X (Set I)) (h : ∀ r, Γ ⊓ F r ≤ E r) :
    Γ ⊓ nullValue E ≤ nullValue F := by
  rw [nullValue, inf_iSup_eq]
  apply iSup_le
  intro S
  exact (nullOverValue_mono_below (embedding (X := X) S.val) E F Γ h).trans
    (nullOverValue_le_nullValue S.val S.property F)

theorem nullValue_parameter_ext
    (R : bSet (ProductAlgebra.Algebra X (Set I)) →
      bSet (ProductAlgebra.Algebra X (Set I)) → ProductAlgebra.Algebra X (Set I))
    (hR : ∀ y, B_ext (fun x => R x y)) :
    B_ext (fun x => nullValue (R x)) := by
  intro x y
  apply nullValue_mono_below
  intro r
  exact (le_inf (bv_symm inf_le_left) inf_le_right).trans (hR r y x)

theorem nullValue_const_inf (Γ : ProductAlgebra.Algebra X (Set I))
    (E : bSet (ProductAlgebra.Algebra X (Set I)) → ProductAlgebra.Algebra X (Set I)) :
    nullValue (fun r => Γ ⊓ E r) = imp Γ (nullValue E) := by
  apply le_antisymm
  · rw [← _root_.deduction, inf_comm]
    exact nullValue_mono_below (fun r => Γ ⊓ E r) E Γ (fun _ => le_rfl)
  · have h₁ : nullValue E ≤ nullValue (fun r => Γ ⊓ E r) :=
      nullValue_antitone (fun _ => inf_le_right)
    have h₂ : Γᶜ ≤ nullValue (fun r => Γ ⊓ E r) := by
      have h := nullValue_mono_below (fun _ => ⊥) (fun r => Γ ⊓ E r) Γᶜ
        (fun r => by simp only [← inf_assoc, compl_inf_eq_bot, bot_inf_eq, le_refl])
      simpa only [nullValue_bot, inf_top_eq] using h
    exact sup_le h₂ h₁

theorem nullValue_congr_below (Γ : ProductAlgebra.Algebra X (Set I))
    (E F : bSet (ProductAlgebra.Algebra X (Set I)) → ProductAlgebra.Algebra X (Set I))
    (h : ∀ r, Γ ⊓ E r = Γ ⊓ F r) :
    Γ ⊓ nullValue E = Γ ⊓ nullValue F := by
  apply le_antisymm
  · exact le_inf inf_le_left (nullValue_mono_below E F Γ
      (fun r => (h r).symm.le.trans inf_le_right))
  · exact le_inf inf_le_left (nullValue_mono_below F E Γ
      (fun r => (h r).le.trans inf_le_right))

theorem nullValue_sup {D : Set (RegularOpens X)} (hD : DenseOmegaClosed D)
    (E F : bSet (ProductAlgebra.Algebra X (Set I)) → ProductAlgebra.Algebra X (Set I)) :
    nullValue (fun r => E r ⊔ F r) = nullValue E ⊓ nullValue F := by
  simpa only [iSup_bool_eq, iInf_bool_eq, Bool.false_eq_true, ite_false, ite_true] using
    (nullValue_iSup hD (fun b : Bool => if b then E else F))

theorem nullValue_of_cover {D : Set (RegularOpens X)} (hD : DenseOmegaClosed D)
    (Γ : ProductAlgebra.Algebra X (Set I))
    (B E F : bSet (ProductAlgebra.Algebra X (Set I)) → ProductAlgebra.Algebra X (Set I))
    (h : ∀ r, Γ ⊓ B r ≤ E r ⊔ F r) :
    Γ ⊓ (nullValue E ⊓ nullValue F) ≤ nullValue B := by
  rw [← nullValue_sup hD]
  exact nullValue_mono_below _ _ Γ h

/-- A conull part of a positive domain is positive in every containing
domain, with all containments and assertions retained below `Γ`. -/
theorem positive_of_local_conull_value {D : Set (RegularOpens X)} (hD : DenseOmegaClosed D)
    (Γ : ProductAlgebra.Algebra X (Set I))
    (U W P : bSet (ProductAlgebra.Algebra X (Set I)) → ProductAlgebra.Algebra X (Set I))
    (hWU : ∀ r, Γ ⊓ W r ≤ U r) :
    Γ ⊓ (nullValue W)ᶜ ⊓ nullValue (fun r => W r ⊓ (P r)ᶜ) ≤
      (nullValue (fun r => U r ⊓ P r))ᶜ := by
  apply le_compl_iff_disjoint_right.mpr
  apply disjoint_iff_inf_le.mpr
  have hcover : ∀ r, Γ ⊓ W r ≤ (U r ⊓ P r) ⊔ (W r ⊓ (P r)ᶜ) := by
    intro r
    calc
      Γ ⊓ W r = (Γ ⊓ W r) ⊓ (P r ⊔ (P r)ᶜ) := by
        rw [sup_compl_eq_top, inf_top_eq]
      _ = ((Γ ⊓ W r) ⊓ P r) ⊔ ((Γ ⊓ W r) ⊓ (P r)ᶜ) := inf_sup_left _ _ _
      _ ≤ _ := sup_le_sup (inf_le_inf_right _ (hWU r)) (inf_le_inf_right _ inf_le_right)
  have hn : ((Γ ⊓ (nullValue W)ᶜ) ⊓ nullValue (fun r => W r ⊓ (P r)ᶜ)) ⊓
      nullValue (fun r => U r ⊓ P r) ≤ nullValue W :=
    (le_inf (inf_le_left.trans (inf_le_left.trans inf_le_left))
      (le_inf inf_le_right (inf_le_left.trans inf_le_right))).trans
      (nullValue_of_cover hD Γ _ _ _ hcover)
  exact (le_inf hn (inf_le_left.trans (inf_le_left.trans inf_le_right))).trans_eq inf_compl_eq_bot

end Scotts.Cohen.ProductCategoryIdeal
end Mod_Scotts_Cohen_ProductCategoryLocality

section Mod_Scotts_Cohen_ProductCategoryPositivity
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Positive cylinders for the product category ideal

A fresh real is chosen outside both the proposed category base and the
countable right support of a positive rectangle. Its full-base genericity
and independence from that rectangle exclude positive cylinder nullity.
No closure or chain condition on the left factor is needed for this lemma.
-/

open Set bSet Flypitch Flypitch.RegularOpens
open scoped Flypitch

namespace Scotts.Cohen.ProductCategoryIdeal

set_option backward.isDefEq.respectTransparency false

open Scotts.Forcing ProductAlgebra ProductCoordinateFactors OpenReading

variable {I X : Type} [TopologicalSpace X] [Nonempty X] [Uncountable I]

/-- Each nonempty finite cylinder has bottom nullity over every countable
enlarged base, even when the left algebra is arbitrary. -/
theorem nullOverValue_pattern_eq_bot (S : Set I) (hS : S.Countable) (q : Condition ℕ) :
    nullOverValue (embedding (X := X) S)
      (fun r => bitPattern (nameBits r) q) = ⊥ := by
  classical
  let Γ := nullOverValue (embedding (X := X) S) (fun r => bitPattern (nameBits r) q)
  apply not_ne_iff.mp
  intro hne
  have hΓ : ⊥ < Γ := bot_lt_iff_ne_bot.mpr hne
  obtain ⟨a, b, ha, hb, hab⟩ := exists_positive_rectangle_below Γ hΓ
  obtain ⟨T, hT, hbT⟩ := exists_countable_support b
  obtain ⟨e, he, _, _⟩ := exists_fresh_coordinateReal (S ∪ T) (hS.union hT)
  let r : bSet (ProductAlgebra.Algebra X (Set I)) :=
    realName (fun n => rightHom (coordinateBit (e n)))
  have hreal : (⊤ : ProductAlgebra.Algebra X (Set I)) ≤ r ⊆ᴮ omega := realName_subset_omega _
  have hgen : (⊤ : ProductAlgebra.Algebra X (Set I)) ≤ baseGenericValue (embedding S) r :=
    (baseGenericValue_top_iff _ _).mpr
      (ProductFreshGenerics.fresh_real_meets_base_dense_names S e (fun n hn => he n (Or.inl hn)))
  have havoid : Γ ≤ (bitPattern (nameBits r) q)ᶜ := by
    have hn := (le_nullOverValue_iff (embedding (X := X) S)
      (fun r => bitPattern (nameBits r) q) Γ).mp le_rfl r
    exact (le_inf le_rfl (le_top.trans (le_inf hreal hgen))).trans hn
  have hpat : bitPattern (nameBits r) q = rightHom (X := X) (coordinateRealHom e q.value) := by
    rw [← patternValue_eq_bitPattern]
    exact patternValue_of_hom_bits (rightHom.comp (coordinateRealHom e)) r
      (fun n => by simp only [r, nameBits_realName, CompleteLatticeHom.comp_apply,
        coordinateRealHom_coordinateBit]) q
  rw [hpat] at havoid
  have hqpos : ⊥ < coordinateRealHom e q.value := by
    apply bot_lt_iff_ne_bot.mpr
    intro hz
    exact (ne_of_gt q.value_pos) ((coordinateRealHom_injective e)
      (hz.trans (map_bot (coordinateRealHom e)).symm))
  have hdisj : Disjoint T (Set.range e) := by
    apply Set.disjoint_left.mpr
    rintro i hi ⟨n, rfl⟩
    exact he n (Or.inr hi)
  have hright : ⊥ < b ⊓ coordinateRealHom e q.value :=
    supported_inf_pos hdisj hbT (coordinateProjection_preimage_supported _ _) hb hqpos
  have hpos : ⊥ < rectangle a (b ⊓ coordinateRealHom e q.value) :=
    (rectangle_pos_iff _ _).mpr ⟨ha, hright⟩
  have hle : rectangle a (b ⊓ coordinateRealHom e q.value) ≤
      Γ ⊓ rightHom (coordinateRealHom e q.value) := by
    rw [rectangle, map_inf]
    exact le_inf ((le_inf inf_le_left (inf_le_right.trans inf_le_left)).trans hab)
      (inf_le_right.trans inf_le_right)
  exact not_le_of_gt hpos
    (hle.trans ((inf_le_inf_right _ havoid).trans_eq compl_inf_eq_bot))

theorem nullValue_pattern_eq_bot (q : Condition ℕ) :
    nullValue (X := X) (I := I) (fun r => bitPattern (nameBits r) q) = ⊥ := by
  apply bot_unique
  apply iSup_le
  intro S
  exact (nullOverValue_pattern_eq_bot S.val S.property q).le

end Scotts.Cohen.ProductCategoryIdeal
end Mod_Scotts_Cohen_ProductCategoryPositivity

section Mod_Scotts_Cohen_RelativeCosetTreeSplit
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# A shared local split for the relative coset tree

A full relative conjugator first extends the old partial map. One common
invariant reading then gives a ground coordinate map. Fresh outside rows can
match the read inside action and its conjugate, so both new edges share that
same map and target while retaining opposite orbit signs.
-/

open bSet collapse_algebra
open scoped Flypitch

namespace Scotts.Cohen.RelativeCosetTreeSplit

open Scotts.Forcing ProductRelativeAutomorphisms ProductRelativeOrbit
open RelativeConjugacyKernels

variable {I T : Type} {K : Type*} [Uncountable I] [Countable K]

local instance :
    TopologicalSpace (CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals) :=
  Flypitch.collapseSpace CollapseCohen.GroundOmegaOne CollapseCohen.GroundReals

/-- A genuine shared-node split below a positive retained condition. Both
new singleton pairs and every old pair are certified by the same native
partial map; source and target freshness are native and explicit. -/
theorem exists_split
    (hI : Cardinal.mk I ≤ Cardinal.continuum)
    (F : T → RelativeGroup I) (hF : IsLocallyGenericFamily F)
    (name : bSet (CollapseCohen.Algebra I)) (a : 𝔹_collapse.{0})
    (hinside : ∀ s : Set T, s.Countable → ∃ i, i ∉ s ∧
      a ≤ orbitEq (CollapseCohen.collapseEmbedding I) name (F i) 1)
    (houtside : ∀ C : SmallFactor I, ∀ σ : C.val ≃o C.val,
      ∀ s : Set T, s.Countable → ∃ i, i ∉ s ∧
        a ⊓ orbitEq (CollapseCohen.collapseEmbedding I) name (F i) 1 = ⊥ ∧
        ∀ b : C.val, (F i).val (CollapseCohen.cohenEmbedding I b.val) =
          CollapseCohen.cohenEmbedding I (σ b).val)
    (src tgt : K → T) (hsrc : Function.Injective src) (htgt : Function.Injective tgt)
    (p : CoordinatePartialAuto I) (d : 𝔹_collapse.{0}) (hd : ⊥ < d) (hda : d ≤ a)
    (hp : Good (fun k => F (src k)) (fun k => F (tgt k)) p d) (task : I) :
    ∃ e : 𝔹_collapse.{0}, ⊥ < e ∧ e ≤ d ∧
      ∃ (q : CoordinatePartialAuto I) (edge : Bool → T) (target : T),
        q.Extends p ∧ task ∈ q.coordinates ∧
        Good (fun k => F (src k)) (fun k => F (tgt k)) q e ∧
        (∀ ε, Good (fun _ : Unit => F (edge ε)) (fun _ : Unit => F target) q e) ∧
        (∀ ε, edge ε ∉ Set.range src) ∧ target ∉ Set.range tgt ∧
        e ≤ orbitEq (CollapseCohen.collapseEmbedding I) name (F (edge false)) 1 ∧
        e ⊓ orbitEq (CollapseCohen.collapseEmbedding I) name (F (edge true)) 1 = ⊥ := by
  classical
  obtain ⟨v, hvp, hinter⟩ := RelativeGenericConjugacy.exists_intertwiner_extending hI p
    (fun k => F (src k)) (fun k => F (tgt k))
    (hF.restrict src hsrc) (hF.restrict tgt htgt) d hp.le_validity
  obtain ⟨i₀, hi₀fresh, hi₀inside⟩ := hinside (Set.range src) (Set.countable_range src)
  let family : K ⊕ (K ⊕ Bool) → RelativeGroup I :=
    Sum.elim (fun k => F (src k))
      (Sum.elim (fun k => F (tgt k)) (fun b => if b then F i₀ else v))
  obtain ⟨e, _heD, he, hed, E, hE, hseed, z, hread⟩ :=
    ProductRelativeInvariantReadings.exists_local_invariant_factor
      Flypitch.principalOpens_denseOmegaClosed family (p.coordinates ∪ {task})
      (p.countable_coordinates.union (Set.countable_singleton task)) d hd
  have hpE : p.coordinates ⊆ E := Set.subset_union_left.trans hseed
  have htask : task ∈ E := hseed (Or.inr (Set.mem_singleton task))
  let V := z (Sum.inr (Sum.inr false))
  let A := z (Sum.inr (Sum.inr true))
  let G := fun k => z (Sum.inl k)
  let H := fun k => z (Sum.inr (Sum.inl k))
  have hV (b : coordinateFactor E) :
      CollapseCohen.collapseEmbedding I e ⊓ v.val (CollapseCohen.cohenEmbedding I b.val) =
        CollapseCohen.collapseEmbedding I e ⊓ CollapseCohen.cohenEmbedding I (V b).val :=
    hread (Sum.inr (Sum.inr false)) b
  have hA (b : coordinateFactor E) :
      CollapseCohen.collapseEmbedding I e ⊓ (F i₀).val (CollapseCohen.cohenEmbedding I b.val) =
        CollapseCohen.collapseEmbedding I e ⊓ CollapseCohen.cohenEmbedding I (A b).val :=
    hread (Sum.inr (Sum.inr true)) b
  have hG (k : K) (b : coordinateFactor E) :
      CollapseCohen.collapseEmbedding I e ⊓ (F (src k)).val (CollapseCohen.cohenEmbedding I b.val) =
        CollapseCohen.collapseEmbedding I e ⊓ CollapseCohen.cohenEmbedding I (G k b).val :=
    hread (Sum.inl k) b
  have hH (k : K) (b : coordinateFactor E) :
      CollapseCohen.collapseEmbedding I e ⊓ (F (tgt k)).val (CollapseCohen.cohenEmbedding I b.val) =
        CollapseCohen.collapseEmbedding I e ⊓ CollapseCohen.cohenEmbedding I (H k b).val :=
    hread (Sum.inr (Sum.inl k)) b
  have hnative (k : K) (b : coordinateFactor E) : V (G k b) = H k (V b) := by
    apply Subtype.ext
    apply ProductAlgebra.cut_right_injective e he
    calc
      _ = CollapseCohen.collapseEmbedding I e ⊓
          v.val (CollapseCohen.cohenEmbedding I (G k b).val) := (hV (G k b)).symm
      _ = CollapseCohen.collapseEmbedding I e ⊓
          v.val ((F (src k)).val (CollapseCohen.cohenEmbedding I b.val)) :=
        (GenericRequirement.apply_relative_cut v e (hG k b)).symm
      _ = CollapseCohen.collapseEmbedding I e ⊓
          (F (tgt k)).val (v.val (CollapseCohen.cohenEmbedding I b.val)) :=
        GenericRequirement.restrict_relative_cut hed (hinter k (CollapseCohen.cohenEmbedding I b.val))
      _ = CollapseCohen.collapseEmbedding I e ⊓
          (F (tgt k)).val (CollapseCohen.cohenEmbedding I (V b).val) :=
        GenericRequirement.apply_relative_cut (F (tgt k)) e (hV b)
      _ = _ := hH k (V b)
  let q : CoordinatePartialAuto I := ⟨E, hE, V⟩
  have hqp : q.Extends p := by
    refine ⟨hpE, ?_⟩
    intro b
    apply ProductAlgebra.cut_right_injective e he
    exact (hV (includeCoordinateFactor hpE b)).symm.trans
      (congrArg (fun y => CollapseCohen.collapseEmbedding I e ⊓ y) (hvp b))
  have hgoodOld : Good (fun k => F (src k)) (fun k => F (tgt k)) q e := by
    refine ⟨{
      toCoordinatePartialAuto := q
      gAction := G
      hAction := H
      g_read := hG
      h_read := hH
      intertwines := hnative }, rfl⟩
  let C : SmallFactor I := ⟨coordinateFactor E, ⟨⟨E, hE, OrderIso.refl _⟩, by
    ext b
    simp [PresentedFactor.carrier]⟩⟩
  obtain ⟨i₁, hi₁fresh, hi₁outside, hi₁map⟩ :=
    houtside C A (insert i₀ (Set.range src)) ((Set.countable_range src).insert i₀)
  let B : coordinateFactor E ≃o coordinateFactor E := V.symm.trans (A.trans V)
  obtain ⟨target, htargetfresh, _htargetoutside, htargetmap⟩ :=
    houtside C B (Set.range tgt) (Set.countable_range tgt)
  have hconj (b : coordinateFactor E) : V (A b) = B (V b) := by
    change V (A b) = V (A (V.symm (V b)))
    rw [OrderIso.symm_apply_apply]
  have htarget (b : coordinateFactor E) :
      CollapseCohen.collapseEmbedding I e ⊓ (F target).val (CollapseCohen.cohenEmbedding I b.val) =
        CollapseCohen.collapseEmbedding I e ⊓ CollapseCohen.cohenEmbedding I (B b).val :=
    congrArg (fun y => CollapseCohen.collapseEmbedding I e ⊓ y) (htargetmap b)
  have hgoodNew (ε : Bool) :
      Good (fun _ : Unit => F (if ε then i₁ else i₀)) (fun _ : Unit => F target) q e := by
    refine ⟨{
      toCoordinatePartialAuto := q
      gAction := fun _ => A
      hAction := fun _ => B
      g_read := ?_
      h_read := fun _ => htarget
      intertwines := fun _ => hconj }, rfl⟩
    intro _ b
    cases ε with
    | false => exact hA b
    | true => exact congrArg (fun y => CollapseCohen.collapseEmbedding I e ⊓ y) (hi₁map b)
  refine ⟨e, he, hed, q, (fun ε => if ε then i₁ else i₀), target,
    hqp, htask, hgoodOld, hgoodNew, ?_, htargetfresh, (hed.trans hda).trans hi₀inside, ?_⟩
  · intro ε
    cases ε with
    | false => exact hi₀fresh
    | true => exact fun h => hi₁fresh (Set.mem_insert_of_mem i₀ h)
  · apply bot_unique
    exact (inf_le_inf_right _ (hed.trans hda)).trans_eq hi₁outside

end Scotts.Cohen.RelativeCosetTreeSplit
end Mod_Scotts_Cohen_RelativeCosetTreeSplit

section Mod_Scotts_Forcing_ElementaryMapConstruction
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Finite-tuple preservation implies the actual internally quantified elementary
map predicate. Mixed syntax and finite assignment graphs are normalized locally. -/

open Fol bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.ElementaryMapConstruction

open AssignmentLocalization BooleanArithmeticTruth ElementaryMapValues ArithmeticFormulaValues FiniteCheck
open ArithmeticCheckSets ArithmeticTermSoundness FullTreeCertificateTruth ArithmeticFormulaCertificates
open BooleanArithmeticFormulaConstruction ArithmeticSyntaxGrounding Scotts.Arithmetic.SyntaxTrees

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

theorem sat_congr (C : Code β) {p q N M v w : bSet β} {Γ : β}
    (hp : Γ ≤ p =ᴮ q) (hN : Γ ≤ N =ᴮ M) (hv : Γ ≤ v =ᴮ w) :
    Γ ⊓ sat C p N v = Γ ⊓ sat C q M w := by
  unfold sat satisfaction
  simp_rw [inf_iSup_eq]
  apply iSup_congr; intro T
  apply iSup_congr; intro F
  apply iSup_congr; intro E
  apply iSup_congr; intro S
  exact restricted_and rfl (restricted_and (restricted_extensional B_ext_mem_left hp)
    (holds_restricted_congr S hN hp hv))

theorem satisfaction_preserved (C D : Code β) (f : bSet β) {Γ : β}
    (hpres : ∀ (n : ℕ) (p : FormulaTree) (v w : Fin n → bSet β) (Δ : β), Δ ≤ Γ →
      (∀ i, Δ ≤ v i ∈ᴮ C.domain) → (∀ i, Δ ≤ w i ∈ᴮ D.domain) →
      (∀ i, Δ ≤ pair (v i) (w i) ∈ᴮ f) →
      Δ ⊓ formulaTruth C p v = Δ ⊓ formulaTruth D p w)
    {N v w p : bSet β} {Δ : β} (hΔΓ : Δ ≤ Γ)
    (hN : Δ ≤ N ∈ᴮ omega) (hv : Δ ≤ assignmentValue N C.domain v)
    (hw : Δ ≤ assignmentValue N D.domain w)
    (hmap : Δ ≤ assignmentMapValue N v w f) (hp : Δ ≤ formulaCodeValue p) :
    Δ ≤ _root_.biimp (sat C p N v) (sat D p N w) := by
  apply le_of_locally_le
  intro Λ hΛ hΛΔ
  obtain ⟨k, Θ, hΘ, hΘΛ, hk⟩ := eq_check_of_mem_check hΛ (hΛΔ.trans hN)
  let n : ℕ := k.down
  have hN' : Θ ≤ N =ᴮ check (domainP n) :=
    bv_trans hk (le_top.trans (bv_symm (TupleAssignments.domainP_check_ofNat n)))
  obtain ⟨q, Ξ, hΞ, hΞΘ, hq⟩ := exists_local_formula p hΘ (hΘΛ.trans (hΛΔ.trans hp))
  have hΞΔ : Ξ ≤ Δ := hΞΘ.trans (hΘΛ.trans hΛΔ)
  have hNΞ : Ξ ≤ N =ᴮ check (domainP n) := hΞΘ.trans hN'
  have hvf : Ξ ≤ is_function (check (domainP n)) C.domain v :=
    (le_inf hNΞ ((hΞΔ.trans hv).trans (assignmentValue_le_is_function _ _ _))).trans
      (B_ext_is_function_left _ _)
  have hwf : Ξ ≤ is_function (check (domainP n)) D.domain w :=
    (le_inf hNΞ ((hΞΔ.trans hw).trans (assignmentValue_le_is_function _ _ _))).trans
      (B_ext_is_function_left _ _)
  let a := tupleValues n C.domain v hvf
  let b := tupleValues n D.domain w hwf
  have ha (i) : Ξ ≤ a i ∈ᴮ C.domain := tupleValues_mem n C.domain v hvf i
  have hb (i) : Ξ ≤ b i ∈ᴮ D.domain := tupleValues_mem n D.domain w hwf i
  have hab (i) : Ξ ≤ pair (a i) (b i) ∈ᴮ f := by
    apply assignmentMap_entry (i := check (PSet.ofNat i.val)) (hΞΔ.trans hmap)
    · exact (le_inf (bv_symm hNΞ) (mem_check_of_mem (x := domainP n) (i := i))).trans
        (B_ext_mem_right (check (domainP n)) N)
    · exact tupleValues_pair_mem n C.domain v hvf i
    · exact tupleValues_pair_mem n D.domain w hwf i
  have heC := (sat_congr C hq hNΞ (tupleValues_graph n C.domain v hvf)).trans
    (satisfaction_eq_formulaTruth C q a ha)
  have heD := (sat_congr D hq hNΞ (tupleValues_graph n D.domain w hwf)).trans
    (satisfaction_eq_formulaTruth D q b hb)
  exact ⟨Ξ, hΞ, hΞΘ.trans hΘΛ, biimp_of_restricted
    (heC.trans ((hpres n q a b Ξ (hΞΔ.trans hΔΓ) ha hb hab).trans heD.symm))⟩

/-- No global choice of ground formula codes or assignments is assumed. -/
theorem value_of_tuples (C D : Code β) (f : bSet β) {Γ : β}
    (hf : Γ ≤ is_function C.domain D.domain f)
    (hpres : ∀ (n : ℕ) (p : FormulaTree) (v w : Fin n → bSet β) (Δ : β), Δ ≤ Γ →
      (∀ i, Δ ≤ v i ∈ᴮ C.domain) → (∀ i, Δ ≤ w i ∈ᴮ D.domain) →
      (∀ i, Δ ≤ pair (v i) (w i) ∈ᴮ f) →
      Δ ⊓ formulaTruth C p v = Δ ⊓ formulaTruth D p w) :
    Γ ≤ ElementaryMapValues.value C D f := by
  apply le_inf (hf.trans (FunctionPredicates.is_function_le_assignmentValue _ _ _))
  apply le_iInf; intro N; rw [← _root_.deduction]
  apply le_iInf; intro v; rw [← _root_.deduction]
  apply le_iInf; intro w; rw [← _root_.deduction, ← _root_.deduction]
  apply le_iInf; intro p; rw [← _root_.deduction]
  apply satisfaction_preserved C D f hpres
  · exact inf_le_left.trans (inf_le_left.trans (inf_le_left.trans (inf_le_left.trans inf_le_left)))
  · exact inf_le_left.trans (inf_le_left.trans (inf_le_left.trans (inf_le_left.trans inf_le_right)))
  · exact inf_le_left.trans (inf_le_left.trans (inf_le_left.trans inf_le_right))
  · exact inf_le_left.trans (inf_le_left.trans inf_le_right)
  · exact inf_le_left.trans inf_le_right
  · exact inf_le_right

end Scotts.Forcing.ElementaryMapConstruction
end Mod_Scotts_Forcing_ElementaryMapConstruction

section Mod_Scotts_Forcing_NaturalEmbeddingValues
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! The literal natural-embedding formula is exactly existence of an actual
elementary-map graph from canonical omega arithmetic. Internally quantified
natural fields are normalized by the proved Boolean uniqueness theorem. -/

open Fol bSet Lattice Erdos501.FOL
open scoped Flypitch

namespace Scotts.Forcing.NaturalEmbeddingValues

open BooleanArithmeticTruth ElementaryMapValues NaturalArithmeticUniqueness
open Scotts.Arithmetic.SaturatedExtensions

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

set_option backward.isDefEq.respectTransparency false

def mapContext (C D : Code β) (f : bSet β) : DVec (bSet β) 11 :=
  .cons f (.cons D.mul (.cons D.add (.cons D.one (.cons D.zero (.cons D.domain
    (.cons C.mul (.cons C.add (.cons C.one (.cons C.zero (.cons C.domain .nil))))))))))

theorem mapContext_realize (C D : Code β) (f : bSet β) :
    boolean_realize_bounded_formula (S := V β) (mapContext C D f)
      (tr Scotts.Arithmetic.ElementaryMaps.elementaryMapFormula) .nil = value C D f :=
  elementaryMapFormula_realize C D f

theorem value_graph_ext (C D : Code β) : B_ext (value C D) := by
  intro f g
  have he : (f =ᴮ g) ≤ ⨅ i : Fin 11, (V β).eq
      ((mapContext C D f).nth i.val i.isLt) ((mapContext C D g).nth i.val i.isLt) := by
    apply le_iInf; intro i
    fin_cases i
    · exact le_rfl
    all_goals exact bv_refl
  have ht := (le_inf (inf_le_left.trans he) inf_le_right).trans
    (boolean_realize_bounded_formula_congr (S := V β) inferInstance
      (mapContext C D f) (mapContext C D g)
      (tr Scotts.Arithmetic.ElementaryMaps.elementaryMapFormula) .nil)
  simpa only [mapContext_realize] using ht

theorem value_canonical_source (C D : Code β) (f : bSet β) {Γ : β}
    (hc : Γ ≤ canonicalEqualities C.domain C.zero C.one C.add C.mul)
    (hf : Γ ≤ value C D f) : Γ ≤ value canonical D f := by
  have henv : Γ ≤ ⨅ i : Fin 11, (V β).eq
      ((mapContext C D f).nth i.val i.isLt)
      ((mapContext canonical D f).nth i.val i.isLt) := by
    apply le_iInf; intro i
    fin_cases i
    all_goals first
      | exact bv_refl
      | exact hc.trans (inf_le_right.trans (inf_le_right.trans (inf_le_right.trans inf_le_right)))
      | exact hc.trans (inf_le_right.trans (inf_le_right.trans (inf_le_right.trans inf_le_left)))
      | exact hc.trans (inf_le_right.trans (inf_le_right.trans inf_le_left))
      | exact hc.trans (inf_le_right.trans inf_le_left)
      | exact hc.trans inf_le_left
  have hreal : Γ ≤ boolean_realize_bounded_formula (S := V β) (mapContext C D f)
      (tr Scotts.Arithmetic.ElementaryMaps.elementaryMapFormula) .nil := by
    simpa only [mapContext_realize] using hf
  have ht := (le_inf henv hreal).trans
    (boolean_realize_bounded_formula_congr (S := V β) inferInstance
      (mapContext C D f) (mapContext canonical D f)
      (tr Scotts.Arithmetic.ElementaryMaps.elementaryMapFormula) .nil)
  simpa only [mapContext_realize] using ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem naturalEmbeddingFormula_unfold (C : Code β) :
    boolean_realize_bounded_formula (S := V β)
      (.cons C.mul (.cons C.add (.cons C.one (.cons C.zero (.cons C.domain .nil)))))
      (tr naturalEmbeddingFormula) .nil =
    ⨆ z₀ : bSet β, ⨆ z₁ : bSet β, ⨆ add : bSet β, ⨆ mul : bSet β,
      canonicalEqualities omega z₀ z₁ add mul ⊓
        ⨆ f : bSet β, value (⟨omega, z₀, z₁, add, mul⟩ : Code β) C f := by
  simp only [naturalEmbeddingFormula, naturalEmbeddingF, exF, andF, tr_ex, tr_inf,
    boolean_realize_bounded_formula_ex, boolean_realize_bounded_formula_and, V_exists]
  apply iSup_congr; intro z₀
  apply iSup_congr; intro z₁
  apply iSup_congr; intro add
  apply iSup_congr; intro mul
  apply congrArg₂ (· ⊓ ·)
  · change boolean_realize_bounded_formula (S := V β)
      (dvecOfCtx ![C.domain, C.zero, C.one, C.add, C.mul, z₀, z₁, add, mul])
      (tr (Scotts.FOL.Composition.predicateF Scotts.Arithmetic.NaturalCode.naturalCodeFormula
        ![omT, varT 5, varT 6, varT 7, varT 8] 9)) .nil = _
    rw [BooleanComposition.predicateF_realize]
    exact naturalCodeFormula_eq_canonical omega z₀ z₁ add mul
  · apply iSup_congr; intro f
    change boolean_realize_bounded_formula (S := V β)
      (dvecOfCtx ![C.domain, C.zero, C.one, C.add, C.mul, z₀, z₁, add, mul, f])
      (tr (Scotts.FOL.Composition.predicateF Scotts.Arithmetic.ElementaryMaps.elementaryMapFormula
        ![omT, varT 5, varT 6, varT 7, varT 8, varT 0, varT 1, varT 2, varT 3, varT 4, varT 9] 10)) .nil = _
    rw [BooleanComposition.predicateF_realize]
    exact elementaryMapFormula_realize (⟨omega, z₀, z₁, add, mul⟩ : Code β) C f

/-- Exact genuine Boolean semantics, with arbitrary-name quantifiers and no
assumed validity or top condition. -/
theorem naturalEmbeddingFormula_realize (C : Code β) :
    boolean_realize_bounded_formula (S := V β)
      (.cons C.mul (.cons C.add (.cons C.one (.cons C.zero (.cons C.domain .nil)))))
      (tr naturalEmbeddingFormula) .nil = ⨆ f : bSet β, value canonical C f := by
  rw [naturalEmbeddingFormula_unfold]
  apply le_antisymm
  · apply iSup_le; intro z₀
    apply iSup_le; intro z₁
    apply iSup_le; intro add
    apply iSup_le; intro mul
    rw [inf_iSup_eq]
    apply iSup_le; intro f
    exact le_iSup_of_le f (value_canonical_source (⟨omega, z₀, z₁, add, mul⟩ : Code β)
      C f inf_le_left inf_le_right)
  · apply iSup_le; intro f
    apply le_iSup_of_le canonical.zero
    apply le_iSup_of_le canonical.one
    apply le_iSup_of_le canonical.add
    apply le_iSup_of_le canonical.mul
    apply le_inf
    · exact le_inf bv_refl (le_inf bv_refl (le_inf bv_refl (le_inf bv_refl bv_refl)))
    · exact le_iSup_of_le f le_rfl

/-- The maximum principle supplies a single actual elementary-map graph
below any condition asserting the original natural-embedding formula. -/
theorem exists_elementary_graph (C : Code β) {Γ : β}
    (hc : Γ ≤ boolean_realize_bounded_formula (S := V β)
      (.cons C.mul (.cons C.add (.cons C.one (.cons C.zero (.cons C.domain .nil)))))
      (tr naturalEmbeddingFormula) .nil) :
    ∃ f : bSet β, Γ ≤ value canonical C f :=
  exists_convert (hc.trans_eq (naturalEmbeddingFormula_realize C)) (value_graph_ext canonical C)

/-- Direct extraction from the actual candidate predicate used in the
existence, uniqueness, and nondefinability sentences. -/
theorem exists_elementary_graph_of_candidate (C : Code β) {Γ : β}
    (hc : Γ ≤ boolean_realize_bounded_formula (S := V β)
      (.cons C.mul (.cons C.add (.cons C.one (.cons C.zero (.cons C.domain .nil)))))
      (tr Scotts.Arithmetic.Isomorphisms.saturatedAlephOneFormula) .nil) :
    ∃ f : bSet β, Γ ≤ value canonical C f := by
  simp only [Scotts.Arithmetic.Isomorphisms.saturatedAlephOneFormula,
    saturatedExtensionFormula, tr_inf, boolean_realize_bounded_formula_and] at hc
  exact exists_elementary_graph C
    (hc.trans (inf_le_left.trans (inf_le_right.trans inf_le_left)))

end Scotts.Forcing.NaturalEmbeddingValues
end Mod_Scotts_Forcing_NaturalEmbeddingValues

section Mod_Scotts_Forcing_BooleanArithmeticCertificateAutomorphisms
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! The actual finite-tuple certificate names are fixed locally whenever the
five arithmetic presentation names are fixed locally. Both domain weights and
Boolean truth coefficients are transported; no global fixedness is assumed. -/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.BooleanArithmeticCertificateAutomorphisms

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open BooleanArithmeticTruth BooleanArithmeticCodeCongruence BooleanArithmeticAutomorphisms
open ArithmeticTermCertificates ArithmeticFormulaCertificates ArithmeticCheckSets
open AssignmentLocalization

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

theorem fixed_of_check (σ : β ≃o β) (x : bSet β) (a : PSet)
    (h : (⊤ : β) ≤ x =ᴮ check a) : (⊤ : β) ≤ mapName σ x =ᴮ x := by
  have hm := σ.monotone h
  rw [← mapName_bv_eq, mapName_check, map_top] at hm
  exact bv_trans hm (bv_symm h)

theorem inverse_fixed (σ : β ≃o β) {Γ : β} (hΓ : σ Γ = Γ) (x : bSet β)
    (hx : Γ ≤ mapName σ x =ᴮ x) : Γ ≤ mapName σ.symm x =ᴮ x := by
  have hg : σ.symm Γ = Γ := by
    apply σ.injective
    simpa only [OrderIso.apply_symm_apply] using hΓ.symm
  have h := σ.symm.monotone hx
  rw [hg, ← mapName_bv_eq, mapName_symm_mapName] at h
  exact bv_symm h

theorem inverse_fields (σ : β ≃o β) {Γ : β} (hΓ : σ Γ = Γ) (C : Code β)
    (h : EqualFields Γ (mapCode σ C) C) : EqualFields Γ (mapCode σ.symm C) C :=
  ⟨inverse_fixed σ hΓ C.domain h.domain, inverse_fixed σ hΓ C.zero h.zero,
    inverse_fixed σ hΓ C.one h.one, inverse_fixed σ hΓ C.add h.add,
    inverse_fixed σ hΓ C.mul h.mul⟩

theorem fixed_of_subsets (σ : β ≃o β) {Γ : β} (hΓ : σ Γ = Γ) (x : bSet β)
    (hf : Γ ≤ mapName σ x ⊆ᴮ x) (hb : Γ ≤ mapName σ.symm x ⊆ᴮ x) :
    Γ ≤ mapName σ x =ᴮ x := by
  have h := σ.monotone hb
  rw [hΓ, ← mapName_subset] at h
  have hi : mapName σ (mapName σ.symm x) = x := by
    simpa only [OrderIso.symm_symm] using mapName_symm_mapName σ.symm x
  rw [hi] at h
  exact (le_inf hf h).trans (eq_of_subset_subset _ _)

theorem term_map_subset (σ : β ≃o β) (C : Code β) {Γ : β}
    (h : EqualFields Γ (mapCode σ C) C) :
    Γ ≤ mapName σ (BooleanArithmeticTermCandidate.certificate C) ⊆ᴮ
      BooleanArithmeticTermCandidate.certificate C := by
  change Γ ≤ ⨅ e : BooleanArithmeticTermCandidate.Entry C,
    imp (σ ((((⨅ i : Fin e.length, C.domain.bval (e.values i)) ⊓ C.domain.bval e.result)) ⊓
      termValue C e.term (fun i => C.domain.func (e.values i)) (C.domain.func e.result)))
      (mapName σ (pair (termName e.term) (pair (check (domainP e.length))
        (pair (tupleGraph (fun i => C.domain.func (e.values i))) (C.domain.func e.result)))) ∈ᴮ
          BooleanArithmeticTermCandidate.certificate C)
  apply le_iInf; intro e; rw [← _root_.deduction]
  let v := fun i : Fin e.length => C.domain.func (e.values i)
  let z := C.domain.func e.result
  let Δ := (⨅ i : Fin e.length, C.domain.bval (e.values i)) ⊓ C.domain.bval e.result
  have hv (i) : Δ ≤ v i ∈ᴮ C.domain :=
    (inf_le_left.trans (iInf_le _ i)).trans (mem_mk' C.domain (e.values i))
  have hz : Δ ≤ z ∈ᴮ C.domain := inf_le_right.trans (mem_mk' C.domain e.result)
  let Θ := Γ ⊓ σ (Δ ⊓ termValue C e.term v z)
  change Θ ≤ _
  have hd : Θ ≤ σ Δ := inf_le_right.trans (by rw [OrderIso.map_inf]; exact inf_le_left)
  have ht : Θ ≤ termValue (mapCode σ C) e.term (fun i => mapName σ (v i)) (mapName σ z) :=
    (inf_le_right.trans_eq (term_covariance σ C e.term v z hv hz)).trans inf_le_right
  have hv' (i) : Θ ≤ mapName σ (v i) ∈ᴮ (mapCode σ C).domain := by
    change Θ ≤ mapName σ (v i) ∈ᴮ mapName σ C.domain
    rw [mapName_mem]
    exact hd.trans (σ.monotone (hv i))
  have hz' : Θ ≤ mapName σ z ∈ᴮ (mapCode σ C).domain := by
    change Θ ≤ mapName σ z ∈ᴮ mapName σ C.domain
    rw [mapName_mem]
    exact hd.trans (σ.monotone hz)
  have h' : EqualFields Θ (mapCode σ C) C :=
    ⟨inf_le_left.trans h.domain, inf_le_left.trans h.zero, inf_le_left.trans h.one,
      inf_le_left.trans h.add, inf_le_left.trans h.mul⟩
  have hc := term_equalFields (mapCode σ C) C e.term (fun i => mapName σ (v i))
    (mapName σ z) h' hv' hz'
  have htruth : Θ ≤ termValue C e.term (fun i => mapName σ (v i)) (mapName σ z) :=
    ((le_inf le_rfl ht).trans_eq hc).trans inf_le_right
  have hmem := BooleanArithmeticTermCandidate.candidate_value C e.term
    (fun i => mapName σ (v i)) (mapName σ z)
    (fun i => subst_congr_mem_right' h'.domain (hv' i))
    (subst_congr_mem_right' h'.domain hz')
  have hm := ((le_inf le_rfl htruth).trans_eq hmem.symm).trans inf_le_right
  simp only [Expanded.mapName_pair, mapName_check, mapName_tupleGraph]
  exact subst_congr_mem_left' (bv_symm (pair_congr
    (le_top.trans (fixed_of_check σ (termName e.term) e.term.code.out (termName_code e.term)))
    bv_refl)) hm

theorem formula_map_subset (σ : β ≃o β) (C : Code β) {Γ : β}
    (h : EqualFields Γ (mapCode σ C) C) :
    Γ ≤ mapName σ (BooleanArithmeticFormulaCandidate.certificate C) ⊆ᴮ
      BooleanArithmeticFormulaCandidate.certificate C := by
  change Γ ≤ ⨅ e : (Σ n : ℕ, Scotts.Arithmetic.SyntaxTrees.FormulaTree × (Fin n → C.domain.type)),
    imp (σ ((⨅ i : Fin e.1, C.domain.bval (e.2.2 i)) ⊓
      formulaTruth C e.2.1 (fun i => C.domain.func (e.2.2 i))))
      (mapName σ (pair (formulaName e.2.1) (pair (check (domainP e.1))
        (tupleGraph (fun i => C.domain.func (e.2.2 i))))) ∈ᴮ
          BooleanArithmeticFormulaCandidate.certificate C)
  apply le_iInf; intro e; rw [← _root_.deduction]
  let v := fun i : Fin e.1 => C.domain.func (e.2.2 i)
  let Δ := ⨅ i : Fin e.1, C.domain.bval (e.2.2 i)
  have hv (i) : Δ ≤ v i ∈ᴮ C.domain := (iInf_le _ i).trans (mem_mk' C.domain (e.2.2 i))
  let Θ := Γ ⊓ σ (Δ ⊓ formulaTruth C e.2.1 v)
  change Θ ≤ _
  have hd : Θ ≤ σ Δ := inf_le_right.trans (by rw [OrderIso.map_inf]; exact inf_le_left)
  have ht : Θ ≤ formulaTruth (mapCode σ C) e.2.1 (fun i => mapName σ (v i)) :=
    (inf_le_right.trans_eq (formula_covariance σ C e.2.1 v hv)).trans inf_le_right
  have hv' (i) : Θ ≤ mapName σ (v i) ∈ᴮ (mapCode σ C).domain := by
    change Θ ≤ mapName σ (v i) ∈ᴮ mapName σ C.domain
    rw [mapName_mem]
    exact hd.trans (σ.monotone (hv i))
  have h' : EqualFields Θ (mapCode σ C) C :=
    ⟨inf_le_left.trans h.domain, inf_le_left.trans h.zero, inf_le_left.trans h.one,
      inf_le_left.trans h.add, inf_le_left.trans h.mul⟩
  have hc := formula_equalFields (mapCode σ C) C e.2.1 (fun i => mapName σ (v i)) h' hv'
  have htruth : Θ ≤ formulaTruth C e.2.1 (fun i => mapName σ (v i)) :=
    ((le_inf le_rfl ht).trans_eq hc).trans inf_le_right
  have hmem := BooleanArithmeticFormulaCandidate.candidate_holds C e.2.1
    (fun i => mapName σ (v i)) (fun i => subst_congr_mem_right' h'.domain (hv' i))
  have hm := ((le_inf le_rfl htruth).trans_eq hmem.symm).trans inf_le_right
  simp only [Expanded.mapName_pair, mapName_check, mapName_tupleGraph]
  exact subst_congr_mem_left' (bv_symm (pair_congr
    (le_top.trans (fixed_of_check σ (formulaName e.2.1) e.2.1.code.out (formulaName_code e.2.1)))
    bv_refl)) hm

theorem term_fixed (σ : β ≃o β) (C : Code β) {Γ : β} (hΓ : σ Γ = Γ)
    (h : EqualFields Γ (mapCode σ C) C) :
    Γ ≤ mapName σ (BooleanArithmeticTermCandidate.certificate C) =ᴮ
      BooleanArithmeticTermCandidate.certificate C :=
  fixed_of_subsets σ hΓ _ (term_map_subset σ C h)
    (term_map_subset σ.symm C (inverse_fields σ hΓ C h))

theorem formula_fixed (σ : β ≃o β) (C : Code β) {Γ : β} (hΓ : σ Γ = Γ)
    (h : EqualFields Γ (mapCode σ C) C) :
    Γ ≤ mapName σ (BooleanArithmeticFormulaCandidate.certificate C) =ᴮ
      BooleanArithmeticFormulaCandidate.certificate C :=
  fixed_of_subsets σ hΓ _ (formula_map_subset σ C h)
    (formula_map_subset σ.symm C (inverse_fields σ hΓ C h))

end Scotts.Forcing.BooleanArithmeticCertificateAutomorphisms
end Mod_Scotts_Forcing_BooleanArithmeticCertificateAutomorphisms


