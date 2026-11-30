-- Prove2me | Definitions.hex_4f.hex_99.Def_definable_saturated_scotts_40
-- name    : definable_saturated_scotts_40
-- status  : Definition
-- author  : @kmehltretter82
-- created : 2026-11-30T04:30:55.645358+00:00
-- url     : https://prove2.me/theorems/4f99eefc-6136-5cc1-a912-de2b24d41820
-- title:
--   Definable saturated arithmetic: forcing and category library (part 40)
-- statement:
--   Part 40 of the Collapse-Cohen forcing, internal saturated ultrapower, and hereditary category-obstruction development proving the relative consistency of CH with a definable saturated arithmetic isomorphism type having no ordinal-definable copy.
--
--   Includes topologically ordered modules: Scotts.Cohen.ProductUniformizationTransport, Scotts.Cohen.ProductFactorKuratowskiUlam, Scotts.Forcing.BooleanBranchEvaluation, Scotts.Forcing.InternalSaturatedUltrapower, Scotts.Cohen.RelativeBooleanBranchSeparation, Scotts.Cohen.RelativeCosetRichFamilies, Scotts.Cohen.RelativeCountableSupportReduction, Scotts.Cohen.HereditaryCertificateAtomic, ... (17 modules).
--
--   **Formalization Note.** Ported under Apache-2.0 from Elliot Glazer's `definable-saturated` (commit `e683bba9e758323b43dd1d6206ed2f6fc9510f06`), reusing `Def_definable_saturated_arithmetic` and `Def_CH_Cohen_Library10`.
-- source:
--   https://github.com/elliotglazer/definable-saturated/tree/e683bba9e758323b43dd1d6206ed2f6fc9510f06/Scotts

import Definitions.hex_5a.hex_8d.Def_definable_saturated_arithmetic
import Definitions.hex_da.hex_77.Def_definable_saturated_erdos501
import Definitions.hex_33.hex_d6.Def_definable_saturated_scotts_39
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
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.PFun
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Countable
import Mathlib.Data.Set.Prod
import Mathlib.GroupTheory.Coset.Basic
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

section Mod_Scotts_Cohen_ProductUniformizationTransport
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Conditional transport of two actual product names

A reference lower bound for a binary extensional predicate transfers through
the actual joint homomorphism. The predicate is interpreted in the full ambient
Boolean universe throughout. Dense local relative automorphisms are constructed
by the proved product local-conjugacy theorem; no elementarity of an arbitrary
complete homomorphism is assumed. The fixed base includes the whole left factor,
and the retained condition may be any product Boolean value.
-/

namespace Scotts.Cohen.ProductUniformizationTransport

set_option backward.isDefEq.respectTransparency false

open Set bSet Fol Flypitch Flypitch.RegularOpens Scotts.Forcing
open ProductAlgebra ProductRelativeAutomorphisms ProductCoordinateFactors
open ProductAllGenericTruth ProductReferenceCoordinates GroundStructure OpenReading
open scoped Flypitch

variable {I X : Type} [Uncountable I] [TopologicalSpace X] [Nonempty X]

/-- A reference lower bound, rather than an exact reference truth value,
is sufficient. The same local automorphism transports both names. -/
theorem two_predicate_transfer_le_below {D : Set (RegularOpens X)} (hD : DenseOmegaClosed D)
    (S : Set I) (hS : S.Countable)
    (j : CompleteLatticeHom (ProductAlgebra.Algebra X (Set S))
      (ProductAlgebra.Algebra X (Set I)))
    (hj : ∀ a : RegularOpens X, j (leftHom a) = leftHom a)
    (Γ : ProductAlgebra.Algebra X (Set I))
    (E : bSet (ProductAlgebra.Algebra X (Set I)) →
      bSet (ProductAlgebra.Algebra X (Set I)) → ProductAlgebra.Algebra X (Set I))
    (hEx : ∀ z, B_ext (fun x => E x z)) (hEz : ∀ x, B_ext (E x))
    (hcov : ∀ σ : leftFixer X (Set I),
      (∀ c : Scotts.Cohen.Algebra S,
        j (rightHom c) = rightHom (coordinateHom S c) →
        σ.val (rightHom (coordinateHom S c)) = rightHom (coordinateHom S c)) →
      σ.val Γ = Γ ∧ ∀ x z,
        Γ ⊓ E (mapName σ.val x) (mapName σ.val z) = Γ ⊓ σ.val (E x z))
    (x z : bSet (ProductAlgebra.Algebra X (Set S)))
    (b : ProductAlgebra.Algebra X (Set S))
    (hb : Γ ⊓ embedding S b ≤ E (homName (embedding S) x) (homName (embedding S) z)) :
    Γ ⊓ j b ≤ E (homName j x) (homName j z) := by
  apply FiniteCheck.le_of_locally_le
  intro Λ hΛ hΛΓb
  obtain ⟨q, σ, hq, hqΛ, hlocal, hcommon⟩ :=
    ProductLocalConjugacy.exists_local_conjugacy hD S hS j hj Λ hΛ
  obtain ⟨hΓ, hc⟩ := hcov σ hcommon
  have hqΓ : q ≤ Γ := hqΛ.trans (hΛΓb.trans inf_le_left)
  have hqb : q ≤ j b := hqΛ.trans (hΛΓb.trans inf_le_right)
  have hqσb : q ≤ σ.val (embedding S b) := by
    have he := hlocal b
    rw [inf_eq_left.mpr hqb] at he
    exact he.symm.le.trans inf_le_right
  have hσbound : Γ ⊓ σ.val (embedding S b) ≤
      σ.val (E (homName (embedding S) x) (homName (embedding S) z)) := by
    simpa only [map_inf, hΓ] using σ.val.monotone hb
  have hv : q ≤ σ.val (E (homName (embedding S) x) (homName (embedding S) z)) :=
    (le_inf hqΓ hqσb).trans hσbound
  have hcovq := congrArg (fun a => q ⊓ a)
    (hc (homName (embedding S) x) (homName (embedding S) z))
  simp only [← inf_assoc, inf_eq_left.mpr hqΓ] at hcovq
  have hx := mapName_homName_eq_of_local_agreement σ.val (embedding S) j q hlocal x
  have hz := mapName_homName_eq_of_local_agreement σ.val (embedding S) j q hlocal z
  have hext : q ⊓ E (homName j x) (homName j z) =
      q ⊓ E (mapName σ.val (homName (embedding S) x))
        (mapName σ.val (homName (embedding S) z)) := by
    calc
      q ⊓ E (homName j x) (homName j z) =
          q ⊓ E (mapName σ.val (homName (embedding S) x)) (homName j z) :=
        (ext_inf_eq_of_eq (hEx _) _ _ q hx).symm
      _ = q ⊓ E (mapName σ.val (homName (embedding S) x))
          (mapName σ.val (homName (embedding S) z)) :=
        (ext_inf_eq_of_eq (hEz _) _ _ q hz).symm
  refine ⟨q, hq, hqΛ, ?_⟩
  exact ((le_inf le_rfl hv).trans_eq hcovq.symm).trans
    (hext.symm.le.trans inf_le_right)

/-- The strongest two-name endpoint requires only covariance under fixers
of the enlarged retained base. The joint map and all local conjugacies are
constructed from the actual generic input. -/
theorem joint_two_predicate_transfer_le_below {D : Set (RegularOpens X)}
    (hD : DenseOmegaClosed D) (S : Set I) (hS : S.Countable) (t : Set S)
    (ρ : Scotts.Cohen.Algebra ℕ ≃o Scotts.Cohen.Algebra {i : S // i ∉ t})
    (Γ : ProductAlgebra.Algebra X (Set I))
    (E : bSet (ProductAlgebra.Algebra X (Set I)) →
      bSet (ProductAlgebra.Algebra X (Set I)) → ProductAlgebra.Algebra X (Set I))
    (hEx : ∀ z, B_ext (fun x => E x z)) (hEz : ∀ x, B_ext (E x))
    (hcov : ∀ σ : leftFixer X (Set I),
      (∀ a : ProductAlgebra.Algebra X (Set t),
        σ.val (baseHom S t a) = baseHom S t a) →
      σ.val Γ = Γ ∧ ∀ x z,
        Γ ⊓ E (mapName σ.val x) (mapName σ.val z) = Γ ⊓ σ.val (E x z))
    (x z : bSet (ProductAlgebra.Algebra X (Set S)))
    (b : ProductAlgebra.Algebra X (Set S))
    (hb : Γ ⊓ embedding S b ≤ E (homName (embedding S) x) (homName (embedding S) z))
    (r : bSet (ProductAlgebra.Algebra X (Set I)))
    (hr : MeetsBaseDenseNames (baseHom S t) r) :
    Γ ⊓ jointHom S t ρ r hr b ≤
      E (homName (jointHom S t ρ r hr) x) (homName (jointHom S t ρ r hr) z) := by
  apply two_predicate_transfer_le_below hD S hS (jointHom S t ρ r hr)
    (jointHom_left S t ρ r hr) Γ E hEx hEz _ x z b hb
  intro σ hc
  exact hcov σ (fixes_base_of_common_right S t ρ r hr σ hc)

/-- With the first source name equal to the reference real, its transported
value is the actual generic input. The second source name remains an actual
name and is transported simultaneously, without any rank restriction. -/
theorem generic_input_two_predicate_le_below {D : Set (RegularOpens X)}
    (hD : DenseOmegaClosed D) (S : Set I) (hS : S.Countable) (t : Set S)
    (ρ : Scotts.Cohen.Algebra ℕ ≃o Scotts.Cohen.Algebra {i : S // i ∉ t})
    (Γ : ProductAlgebra.Algebra X (Set I))
    (E : bSet (ProductAlgebra.Algebra X (Set I)) →
      bSet (ProductAlgebra.Algebra X (Set I)) → ProductAlgebra.Algebra X (Set I))
    (hEx : ∀ z, B_ext (fun x => E x z)) (hEz : ∀ x, B_ext (E x))
    (hcov : ∀ σ : leftFixer X (Set I),
      (∀ a : ProductAlgebra.Algebra X (Set t),
        σ.val (baseHom S t a) = baseHom S t a) →
      σ.val Γ = Γ ∧ ∀ x z,
        Γ ⊓ E (mapName σ.val x) (mapName σ.val z) = Γ ⊓ σ.val (E x z))
    (z : bSet (ProductAlgebra.Algebra X (Set S)))
    (b : ProductAlgebra.Algebra X (Set S))
    (hb : Γ ⊓ embedding S b ≤
      E (homName (embedding S) (realName (fun n => realHom t ρ (coordinateBit n))))
        (homName (embedding S) z))
    (r : bSet (ProductAlgebra.Algebra X (Set I)))
    (hreal : (⊤ : ProductAlgebra.Algebra X (Set I)) ≤ r ⊆ᴮ omega)
    (hr : MeetsBaseDenseNames (baseHom S t) r) :
    Γ ⊓ jointHom S t ρ r hr b ≤ E r (homName (jointHom S t ρ r hr) z) := by
  have ht := joint_two_predicate_transfer_le_below hD S hS t ρ Γ E hEx hEz hcov
    (realName (fun n => realHom t ρ (coordinateBit n))) z b hb r hr
  exact (le_inf (le_top.trans (jointHom_real S t ρ r hr hreal)) ht).trans
    (hEx (homName (jointHom S t ρ r hr) z) _ r)

end Scotts.Cohen.ProductUniformizationTransport
end Mod_Scotts_Cohen_ProductUniformizationTransport

section Mod_Scotts_Cohen_ProductFactorKuratowskiUlam
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! The null-section theorem also consumes readings over any complete base
map factoring through an actual countable enlarged product factor. Nested
coordinate bases are therefore handled without a type-identification premise. -/

namespace Scotts.Cohen.ProductCategoryIdeal

set_option backward.isDefEq.respectTransparency false

open Set bSet Flypitch Flypitch.RegularOpens Scotts.Forcing
open ProductAlgebra ProductCoordinateFactors OpenReading
open scoped Flypitch

variable {I X α : Type} [TopologicalSpace X] [Nonempty X] [Uncountable I]
  [NontrivialCompleteBooleanAlgebra α]

theorem null_of_null_sections_of_factor_reading_below
    {D : Set (RegularOpens X)} (hD : DenseOmegaClosed D)
    (S : Set I) (hS : S.Countable)
    (k : CompleteLatticeHom α (ProductAlgebra.Algebra X (Set S)))
    (R : bSet (ProductAlgebra.Algebra X (Set I)) →
      bSet (ProductAlgebra.Algebra X (Set I)) → ProductAlgebra.Algebra X (Set I))
    (hl : ∀ y, B_ext (fun x => R x y)) (hr : ∀ x, B_ext (R x))
    (d : Condition ℕ → α) (Δ : ProductAlgebra.Algebra X (Set I))
    (hread : ∀ z : bSet (ProductAlgebra.Algebra X (Set I)),
      (⊤ : ProductAlgebra.Algebra X (Set I)) ≤ z ⊆ᴮ omega →
      MeetsBaseDenseNames ((embedding S).comp k) z →
      Δ ⊓ ProductRealPairGenerics.pairPredicate R z =
        Δ ⊓ ⨆ q, embedding S (k (d q)) ⊓ bitPattern (nameBits z) q)
    (hsections : ∀ x : bSet (ProductAlgebra.Algebra X (Set I)),
      (⊤ : ProductAlgebra.Algebra X (Set I)) ≤ x ⊆ᴮ omega → Δ ≤ nullValue (R x)) :
    Δ ≤ nullValue (ProductRealPairGenerics.pairPredicate R) := by
  apply null_of_null_sections_of_reading_below hD S hS R hl hr (fun q => k (d q)) Δ ?_ hsections
  intro z hz hg
  apply hread z hz
  apply (baseGenericValue_top_iff _ _).mp
  exact ((baseGenericValue_top_iff _ _).mpr hg).trans
    (baseGenericValue_comp_le k (embedding (X := X) S) z)

end Scotts.Cohen.ProductCategoryIdeal
end Mod_Scotts_Cohen_ProductFactorKuratowskiUlam

section Mod_Scotts_Forcing_BooleanBranchEvaluation
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Evaluation on countable Boolean branch prefixes

A Boolean bit is represented by an actual name in the checked Bool catalogue.
Countable prefixes can therefore be fed to a shared collapse-valued kernel.
Evaluation respects prefix agreement on the original Boolean condition; no
single native reading of an entire branch is chosen.
-/

open bSet Lattice collapse_algebra
open scoped Flypitch

namespace Scotts.Forcing.BooleanBranchEvaluation

open Scotts.Cohen.CollapsedRequirementSchedule BooleanBranchPrefixes

theorem boolBound : Cardinal.mk Bool ≤ Cardinal.continuum :=
  Cardinal.mk_le_aleph0.trans Cardinal.aleph0_le_continuum

section Bits

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

noncomputable def bitName (b : β) : bSet β :=
  two_term_mixture b bᶜ inf_compl_eq_bot
    (check (code boolBound true)) (check (code boolBound false))

theorem bitName_true_lower (b : β) : b ≤ bitName b =ᴮ check (code boolBound true) :=
  (mixing_lemma_two_term b bᶜ inf_compl_eq_bot _ _).1

theorem bitName_false_lower (b : β) : bᶜ ≤ bitName b =ᴮ check (code boolBound false) :=
  (mixing_lemma_two_term b bᶜ inf_compl_eq_bot _ _).2

theorem bitName_true (b : β) : (bitName b =ᴮ check (code boolBound true)) = b := by
  apply le_antisymm ?_ (bitName_true_lower b)
  have hd : (bitName b =ᴮ check (code boolBound true)) ⊓ bᶜ = ⊥ := by
    apply bot_unique
    have he := bv_trans (bv_symm (inf_le_left :
      (bitName b =ᴮ check (code boolBound true)) ⊓ bᶜ ≤ _))
      (inf_le_right.trans (bitName_false_lower b))
    exact he.trans (check_code_distinct boolBound (by decide : true ≠ false)).le
  simpa only [compl_compl] using (disjoint_iff.mpr hd).le_compl_right

theorem bitName_false (b : β) : (bitName b =ᴮ check (code boolBound false)) = bᶜ := by
  apply le_antisymm ?_ (bitName_false_lower b)
  have hd : (bitName b =ᴮ check (code boolBound false)) ⊓ b = ⊥ := by
    apply bot_unique
    have he := bv_trans (bv_symm (inf_le_left :
      (bitName b =ᴮ check (code boolBound false)) ⊓ b ≤ _))
      (inf_le_right.trans (bitName_true_lower b))
    exact he.trans (check_code_distinct boolBound Bool.false_ne_true).le
  exact (disjoint_iff.mpr hd).le_compl_right

theorem bitName_label (b : β) (ε : Bool) :
    (bitName b =ᴮ check (code boolBound ε)) = if ε then b else bᶜ := by
  cases ε
  · exact bitName_false b
  · exact bitName_true b

theorem bitName_mem (b : β) : (⊤ : β) ≤ bitName b ∈ᴮ check (catalogue boolBound) := by
  rw [← (sup_compl_eq_top : b ⊔ bᶜ = ⊤)]
  apply sup_le
  · exact subst_congr_mem_left' (bv_symm (bitName_true_lower b))
      (le_top.trans (check_code_mem boolBound true))
  · exact subst_congr_mem_left' (bv_symm (bitName_false_lower b))
      (le_top.trans (check_code_mem boolBound false))

theorem bitName_congr (b c : β) : biimp b c ≤ bitName b =ᴮ bitName c := by
  have ht : biimp b c ⊓ b ≤ c :=
    (inf_le_inf_right b biimp_mp).trans (imp_inf_le b c)
  have hf : biimp b c ⊓ bᶜ ≤ cᶜ := by
    apply (inf_le_inf_right bᶜ biimp_mpr).trans
    unfold imp
    rw [inf_sup_right]
    exact sup_le inf_le_left (by simp)
  calc
    biimp b c = (biimp b c ⊓ b) ⊔ (biimp b c ⊓ bᶜ) := by
      rw [← inf_sup_left, sup_compl_eq_top, inf_top_eq]
    _ ≤ bitName b =ᴮ bitName c := sup_le
      (bv_trans (inf_le_right.trans (bitName_true_lower b))
        (bv_symm (ht.trans (bitName_true_lower c))))
      (bv_trans (inf_le_right.trans (bitName_false_lower b))
        (bv_symm (hf.trans (bitName_false_lower c))))

end Bits

variable {κ : Type} [LinearOrder κ]

noncomputable def nativePrefixValue (η : κ → 𝔹_collapse.{0}) (i : κ)
    (s : Set.Iio i → Bool) : 𝔹_collapse.{0} :=
  ⨅ j : Set.Iio i, if s j then η j.val else (η j.val)ᶜ

noncomputable def eval (i : κ) [Countable (Set.Iio i)]
    (F : (Set.Iio i → Bool) → bSet 𝔹_collapse.{0})
    (η : κ → 𝔹_collapse.{0}) : bSet 𝔹_collapse.{0} :=
  CollapseCountableKernels.resultName boolBound F (fun j => bitName (η j.val))
    (fun j => bitName_mem (η j.val))

theorem eval_mem (i : κ) [Countable (Set.Iio i)] {δ : Type}
    (hδ : Cardinal.mk δ ≤ Cardinal.continuum)
    (F : (Set.Iio i → Bool) → bSet 𝔹_collapse.{0})
    (hF : ∀ s, (⊤ : 𝔹_collapse.{0}) ≤ F s ∈ᴮ check (catalogue hδ))
    (η : κ → 𝔹_collapse.{0}) :
    (⊤ : 𝔹_collapse.{0}) ≤ eval i F η ∈ᴮ check (catalogue hδ) :=
  CollapseCountableKernels.resultName_mem boolBound hδ F hF _ _

theorem eval_computes (i : κ) [Countable (Set.Iio i)]
    (F : (Set.Iio i → Bool) → bSet 𝔹_collapse.{0})
    (η : κ → 𝔹_collapse.{0}) (s : Set.Iio i → Bool) {Γ : 𝔹_collapse.{0}}
    (hs : ∀ j, Γ ≤ if s j then η j.val else (η j.val)ᶜ) :
    Γ ≤ eval i F η =ᴮ F s := by
  apply CollapseCountableKernels.resultName_computes boolBound F _ _ s
  intro j
  rw [bitName_label]
  exact hs j

theorem nativePrefixValue_le_eval (i : κ) [Countable (Set.Iio i)]
    (F : (Set.Iio i → Bool) → bSet 𝔹_collapse.{0})
    (η : κ → 𝔹_collapse.{0}) (s : Set.Iio i → Bool) :
    nativePrefixValue η i s ≤ eval i F η =ᴮ F s :=
  eval_computes i F η s (fun j => iInf_le _ j)

theorem eval_prefix_congr (i : κ) [Countable (Set.Iio i)]
    (F : (Set.Iio i → Bool) → bSet 𝔹_collapse.{0})
    (η ζ : κ → 𝔹_collapse.{0}) :
    prefixEq η ζ i ≤ eval i F η =ᴮ eval i F ζ := by
  apply CollapseCountableKernels.resultName_congr boolBound F F _ _ _ _
  · intro j
    exact (iInf_le _ j).trans (bitName_congr (η j.val) (ζ j.val))
  · intro s
    exact bv_refl

end Scotts.Forcing.BooleanBranchEvaluation
end Mod_Scotts_Forcing_BooleanBranchEvaluation

section Mod_Scotts_Forcing_InternalSaturatedUltrapower
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! The actual internal ultrapower satisfies the original internally quantified
countable-saturation formula. All type rows, syntax and finite parameter graphs
are names in the Boolean universe, not an externally fixed list of formulas. -/

open Fol bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.InternalSaturatedUltrapower

open ArithmeticRowValues MixedArithmeticRows BooleanDiagonalSaturation
open InternalUltrapowerRelations InternalUltrapowerCode BooleanArithmeticTruth
open InternalUltrapowerCoordinates InternalUltrapowerTruthSets ArithmeticOperations
open AssignmentLocalization
variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

theorem rowsHold_ext (C : Code β) (R I : bSet β) : B_ext (rowsHold C R I) :=
  B_ext_iInf (h := fun _ => B_ext_imp (h₁ := B_ext_const)
    (h₂ := B_ext_iInf (h := fun r => B_ext_imp (h₁ := B_ext_const) (h₂ := rowTruth_ext_value C r))))

theorem rowsHold_entry {C : Code β} {R I x i r : bSet β} {Γ : β}
    (hhold : Γ ≤ rowsHold C R I x) (hi : Γ ≤ i ∈ᴮ I) (hr : Γ ≤ pair i r ∈ᴮ R) :
    Γ ≤ ArithmeticRowValues.rowTruth C r x :=
  (le_inf (((le_inf (hhold.trans (iInf_le _ i)) hi).trans bv_imp_elim).trans (iInf_le _ r)) hr).trans bv_imp_elim

theorem rowsHold_of_numerals {C : Code β} {R P x : bSet β} {Γ : β}
    (hR : Γ ≤ is_function omega P R) (r : ℕ → bSet β)
    (he : ∀ n, Γ ≤ pair (numeral n) (r n) ∈ᴮ R)
    (hr : ∀ n, Γ ≤ ArithmeticRowValues.rowTruth C (r n) x) :
    Γ ≤ rowsHold C R omega x := by
  apply le_iInf; intro i; rw [← _root_.deduction]
  apply le_iInf; intro s; rw [← _root_.deduction]
  apply FiniteCheck.le_of_locally_le; intro Δ hΔ hle
  obtain ⟨n, Θ, hΘ, hΘΔ, hi⟩ := eq_check_of_mem_check hΔ (hle.trans (inf_le_left.trans inf_le_right))
  have hΘΓ := hΘΔ.trans (hle.trans (inf_le_left.trans inf_le_left))
  have hs : Θ ≤ pair (numeral n.down) s ∈ᴮ R :=
    subst_congr_mem_left' (pair_congr hi bv_refl) (hΘΔ.trans (hle.trans inf_le_right))
  have hsr : Θ ≤ s =ᴮ r n.down :=
    eq_of_is_function_of_eq (hΘΓ.trans hR) bv_refl hs (hΘΓ.trans (he n.down))
  exact ⟨Θ, hΘ, hΘΔ, bv_rw' hsr (h_congr := rowTruth_ext_row C x) (H_new := hΘΓ.trans (hr n.down))⟩

theorem realize_internal_sequence {U R P : bSet β} {Γ : β}
    (hU : Γ ≤ InternalUltrafilter.value U)
    (hR : Γ ≤ is_function omega P R)
    (hP : Γ ≤ ⨅ r : bSet β, imp (r ∈ᴮ P) (validRow (quotientDomain U) r))
    (hfin : Γ ≤ ⨅ k : bSet β, imp (k ∈ᴮ omega)
      (⨆ x : bSet β, (x ∈ᴮ quotientDomain U) ⊓ rowsHold (ultrapower U) R k x)) :
    Γ ≤ ⨆ x : bSet β, (x ∈ᴮ quotientDomain U) ⊓ rowsHold (ultrapower U) R omega x := by
  classical
  let r : ℕ → bSet β := fun n => function_eval hR (numeral n) (le_top.trans (numeral_mem_omega n))
  have he (n : ℕ) : Γ ≤ pair (numeral n) (r n) ∈ᴮ R := function_eval_pair_mem
  have hr (n : ℕ) : Γ ≤ validRow (quotientDomain U) (r n) :=
    (le_inf (hP.trans (iInf_le _ (r n))) function_eval_mem_codomain).trans bv_imp_elim
  let S : (n : ℕ) → Presentation U (r n) Γ := fun n => Classical.choice (exists_presentation (hr n))
  let Q : ℕ → ℕ → bSet β → β := fun n => coordinateValue (S n)
  have hQ : ∀ i m, B_ext (Q i m) := fun i => coordinateValue_ext (S i)
  have hfinit : ∀ k : ℕ, ∃ f : bSet β, Γ ≤ is_function omega omega f ∧
      ∀ i ≤ k, Γ ≤ truthName (fun m => Q i m (coordinate f m)) ∈ᴮ U := by
    intro k
    have hex : Γ ≤ ⨆ x : bSet β, (x ∈ᴮ quotientDomain U) ⊓
        rowsHold (ultrapower U) R (numeral (k + 1)) x :=
      (le_inf (hfin.trans (iInf_le _ (numeral (k + 1))))
        (le_top.trans (numeral_mem_omega (k + 1)))).trans bv_imp_elim
    obtain ⟨x, hx⟩ := exists_convert hex (B_ext_inf B_ext_mem_left (rowsHold_ext (ultrapower U) R _))
    obtain ⟨f, hf, hxf⟩ := quotient_representative (hx.trans inf_le_left)
    have hff := mem_functions_iff.mp hf
    refine ⟨f, hff, ?_⟩
    intro i hi
    have hri : Γ ≤ ArithmeticRowValues.rowTruth (ultrapower U) (r i) x :=
      rowsHold_entry (hx.trans inf_le_right)
        (le_top.trans (check_mem (PSet.ofNat_mem_of_lt (Nat.lt_succ_of_le hi)))) (he i)
    have hrf : Γ ≤ ArithmeticRowValues.rowTruth (ultrapower U) (r i) (className U f) :=
      bv_rw' (bv_symm hxf) (h_congr := rowTruth_ext_value (ultrapower U) (r i)) (H_new := hri)
    exact ((le_inf le_rfl hrf).trans_eq (MixedArithmeticRows.row_los (S i) hU hff)).trans inf_le_right
  obtain ⟨f, hf, hreal⟩ := realize_coordinates Q hQ hU hfinit
  apply le_iSup_of_le (className U f)
  apply le_inf (class_mem_quotient hf)
  apply rowsHold_of_numerals hR r he
  intro i
  exact ((le_inf le_rfl (hreal i)).trans_eq (MixedArithmeticRows.row_los (S i) hU hf).symm).trans inf_le_right

private theorem local_iSup {ι : Type*} (f : ι → β) {Γ : β} (hΓ : ⊥ < Γ)
    (h : Γ ≤ ⨆ i, f i) : ∃ i Δ, ⊥ < Δ ∧ Δ ≤ Γ ∧ Δ ≤ f i := by
  obtain ⟨i, hi⟩ := nonzero_inf_of_nonzero_le_supr hΓ h
  exact ⟨i, Γ ⊓ f i, hi, inf_le_left, inf_le_right⟩

/-- Countable saturation of the actual internal ultrapower, expressed by the
full Boolean interpretation of internally coded type sequences. -/
theorem saturated_value {U : bSet β} {Γ : β} (hU : Γ ≤ InternalUltrafilter.value U) :
    Γ ≤ ArithmeticRowValues.saturated (ultrapower U) := by
  apply le_iInf; intro R; rw [← _root_.deduction, ← _root_.deduction]
  apply FiniteCheck.le_of_locally_le; intro Δ hΔ hle
  obtain ⟨P, Θ, hΘ, hΘΔ, hP⟩ := local_iSup _ hΔ (hle.trans (inf_le_left.trans inf_le_right))
  have hΘΓ := hΘΔ.trans (hle.trans (inf_le_left.trans inf_le_left))
  exact ⟨Θ, hΘ, hΘΔ, realize_internal_sequence (hΘΓ.trans hU)
    ((hP.trans inf_le_right).trans (assignmentValue_le_is_function _ _ _))
    (hP.trans inf_le_left) (hΘΔ.trans (hle.trans inf_le_right))⟩

/-- The original literal first-order countable-saturation formula holds of the
actual internal ultrapower. No standard-model transfer is used. -/
theorem saturatedFormula_value {U : bSet β} {Γ : β} (hU : Γ ≤ InternalUltrafilter.value U) :
    Γ ≤ boolean_realize_bounded_formula (S := V β)
      (.cons (ultrapower U).mul (.cons (ultrapower U).add (.cons (ultrapower U).one
        (.cons (ultrapower U).zero (.cons (ultrapower U).domain .nil)))))
      (Erdos501.FOL.tr Scotts.Arithmetic.Saturation.saturatedFormula) .nil := by
  rw [ArithmeticRowValues.saturatedFormula_realize]
  exact saturated_value hU

end Scotts.Forcing.InternalSaturatedUltrapower
end Mod_Scotts_Forcing_InternalSaturatedUltrapower

section Mod_Scotts_Cohen_RelativeBooleanBranchSeparation
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Boolean separation of relative coset-tree branches

Shared-prefix node agreement and actual local edge conjugacy imply separation
of arbitrary collapse-valued branches. The proof uses well-founded induction
on one coordinate at a time. It neither reads an entire branch nor assumes
an uncountable distributivity law.
-/

open bSet collapse_algebra
open scoped Flypitch

namespace Scotts.Cohen.RelativeBooleanBranchSeparation

open Scotts.Forcing ProductRelativeOrbit RelativeCosetSeparation ProductRelativeWitness
open RelativeConjugacyKernels RelativeCosetTree CollapsedRequirementSchedule

variable {I T O : Type} [LinearOrder O] [WellFoundedLT O]

local instance relativeBooleanBranchSeparationTopology :
    TopologicalSpace (CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals) :=
  Flypitch.collapseSpace CollapseCohen.GroundOmegaOne CollapseCohen.GroundReals

/-- The Boolean condition choosing one of the two edges. -/
noncomputable def bitDecision (b : 𝔹_collapse.{0}) (ε : Bool) : 𝔹_collapse.{0} :=
  if ε then b else bᶜ

/-- Agreement of precisely the strict predecessor bits. -/
noncomputable def prefixEq (η ζ : O → 𝔹_collapse.{0}) (α : O) : 𝔹_collapse.{0} :=
  ⨅ j : Set.Iio α, biimp (η j.val) (ζ j.val)

/-- Actual local conjugacy of the opposite signed edges to the same target
forces orbit equality to imply equality of every Boolean branch bit.

Only one node label is decoded at a time. In particular no countability of
the predecessor type is needed in this final separation theorem. -/
theorem orbitEq_le_branchEq
    (hD : Cardinal.mk (NodeData I T) ≤ Cardinal.continuum)
    (F : T → RelativeGroup I) (name : bSet (CollapseCohen.Algebra I))
    (a : 𝔹_collapse.{0})
    (N : (O → 𝔹_collapse.{0}) → O → bSet 𝔹_collapse.{0})
    (Φ : (O → 𝔹_collapse.{0}) → RelativeGroup I)
    (hN : ∀ η α, (⊤ : 𝔹_collapse.{0}) ≤
      N η α ∈ᴮ check (catalogue hD))
    (hprefix : ∀ η ζ α, prefixEq η ζ α ≤ N η α =ᴮ N ζ α)
    (hsign : ∀ η α (n : NodeData I T),
      (a ⊓ (N η α =ᴮ check (code hD n)) ≤
        orbitEq (CollapseCohen.collapseEmbedding I) name (F (n.edge false)) 1) ∧
      ((a ⊓ (N η α =ᴮ check (code hD n))) ⊓
        orbitEq (CollapseCohen.collapseEmbedding I) name (F (n.edge true)) 1 = ⊥))
    (hconj : ∀ η α (n : NodeData I T) (ε : Bool) (z : CollapseCohen.Algebra I),
      CollapseCohen.collapseEmbedding I
          ((a ⊓ (N η α =ᴮ check (code hD n))) ⊓ bitDecision (η α) ε) ⊓
          (Φ η * F (n.edge ε) * (Φ η)⁻¹).val z =
        CollapseCohen.collapseEmbedding I
          ((a ⊓ (N η α =ᴮ check (code hD n))) ⊓ bitDecision (η α) ε) ⊓
          (F n.target).val z)
    (η ζ : O → 𝔹_collapse.{0}) :
    a ⊓ orbitEq (CollapseCohen.collapseEmbedding I) name (Φ η) (Φ ζ) ≤
      BooleanBranchDiagonal.branchEq η ζ := by
  have oriented (ξ χ : O → 𝔹_collapse.{0}) (α : O) (c : 𝔹_collapse.{0})
      (hca : c ≤ a)
      (hcE : c ≤ orbitEq (CollapseCohen.collapseEmbedding I) name (Φ ξ) (Φ χ))
      (hcN : c ≤ N ξ α =ᴮ N χ α) (hcfalse : c ≤ (ξ α)ᶜ) (hctrue : c ≤ χ α) :
      c = ⊥ := by
    apply bot_unique
    by_contra hn
    have hc : ⊥ < c := bot_lt_iff_ne_bot.mpr (fun hz => hn hz.le)
    obtain ⟨n, d, hd, hdc, hdn⟩ := exists_local_decode hD (N ξ α) hc
      (le_top.trans (hN ξ α))
    have hdn' : d ≤ N χ α =ᴮ check (code hD n) :=
      bv_trans (bv_symm (hdc.trans hcN)) hdn
    have hgξ : d ≤ (a ⊓ (N ξ α =ᴮ check (code hD n))) ⊓ bitDecision (ξ α) false :=
      le_inf (le_inf (hdc.trans hca) hdn) (hdc.trans hcfalse)
    have hgχ : d ≤ (a ⊓ (N χ α =ᴮ check (code hD n))) ⊓ bitDecision (χ α) true :=
      le_inf (le_inf (hdc.trans hca) hdn') (hdc.trans hctrue)
    have hin : d ≤ stabilizerValue (CollapseCohen.collapseEmbedding I) name (F (n.edge false)) := by
      rw [stabilizer_eq_orbitEq]
      exact (le_inf (hdc.trans hca) hdn).trans (hsign ξ α n).1
    have hout : d ⊓ stabilizerValue (CollapseCohen.collapseEmbedding I) name (F (n.edge true)) = ⊥ := by
      rw [stabilizer_eq_orbitEq]
      apply bot_unique
      exact (inf_le_inf_right _ (le_inf (hdc.trans hca) hdn)).trans_eq (hsign ξ α n).2
    have hz : d = ⊥ := eq_bot_of_local_conjugate_split
      (CollapseCohen.collapseEmbedding I) name d (Φ ξ) (Φ χ)
      (F (n.edge false)) (F (n.edge true)) (hdc.trans hcE) hin hout (by
        intro z
        exact (GenericRequirement.restrict_relative_cut hgξ (hconj ξ α n false z)).trans
          (GenericRequirement.restrict_relative_cut hgχ (hconj χ α n true z)).symm)
    exact (ne_of_gt hd) hz
  let B := a ⊓ orbitEq (CollapseCohen.collapseEmbedding I) name (Φ η) (Φ ζ)
  have hbits (α : O) : B ≤ biimp (η α) (ζ α) := by
    induction α using WellFoundedLT.induction with
    | ind α ih =>
      have hp : B ≤ prefixEq η ζ α := le_iInf (fun j => ih j.val j.property)
      have hn : B ≤ N η α =ᴮ N ζ α := hp.trans (hprefix η ζ α)
      have hforward : (B ⊓ η α) ⊓ (ζ α)ᶜ = ⊥ := by
        apply oriented ζ η α _
          (inf_le_left.trans (inf_le_left.trans inf_le_left))
          ((inf_le_left.trans (inf_le_left.trans inf_le_right)).trans_eq
            (orbitEq_symm (CollapseCohen.collapseEmbedding I) name (Φ η) (Φ ζ)))
          (bv_symm ((inf_le_left.trans inf_le_left).trans hn)) inf_le_right
          (inf_le_left.trans inf_le_right)
      have hback : (B ⊓ ζ α) ⊓ (η α)ᶜ = ⊥ := by
        apply oriented η ζ α _
          (inf_le_left.trans (inf_le_left.trans inf_le_left))
          (inf_le_left.trans (inf_le_left.trans inf_le_right))
          ((inf_le_left.trans inf_le_left).trans hn) inf_le_right
          (inf_le_left.trans inf_le_right)
      have hleforward : B ⊓ η α ≤ ζ α := by
        simpa only [compl_compl] using (disjoint_iff.mpr hforward).le_compl_right
      have hleback : B ⊓ ζ α ≤ η α := by
        simpa only [compl_compl] using (disjoint_iff.mpr hback).le_compl_right
      exact le_inf (deduction.mp hleforward) (deduction.mp hleback)
  exact le_iInf hbits

end Scotts.Cohen.RelativeBooleanBranchSeparation
end Mod_Scotts_Cohen_RelativeBooleanBranchSeparation

section Mod_Scotts_Cohen_RelativeCosetRichFamilies
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Relative generic families with inside and outside rows

Rows keep their native index set of size at most continuum. An actual
collapse-valued column selection supplies the membership requirements, so no
native quotient cardinal bound or native reindexing to omega one is used.
-/

open bSet collapse_algebra
open scoped Flypitch

namespace Scotts.Cohen.RelativeCosetRichFamilies

open Scotts.Forcing ProductRelativeAutomorphisms ProductRelativeOrbit
open CollapsedTemplateSelections

variable {I C : Type} [Uncountable I] [Nonempty C]

local instance : TopologicalSpace (CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals) :=
  Flypitch.collapseSpace CollapseCohen.GroundOmegaOne CollapseCohen.GroundReals

abbrev Rows (I : Type) := I ⊕ (LocalAuto I × I)

theorem rowsBound (hI : Cardinal.mk I ≤ Cardinal.continuum) :
    Cardinal.mk (Rows I) ≤ Cardinal.continuum := by
  have hp := prod_cardinal_le_continuum (localAuto_cardinal_le_continuum hI) hI
  change Cardinal.mk (I ⊕ (LocalAuto I × I)) ≤ _
  rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
  exact (add_le_add hI hp).trans_eq Cardinal.continuum_add_self

omit [Nonempty C] in
theorem columnsBound (hC : Cardinal.mk C ≤ Cardinal.continuum) :
    Cardinal.mk (C × Bool) ≤ Cardinal.continuum :=
  prod_cardinal_le_continuum hC
    (Cardinal.mk_le_aleph0.trans Cardinal.aleph0_le_continuum)

/-- A relative generic family has a full row of inside entries and, for
every native local automorphism, a full row of outside entries extending it.
Orbit coverage and failure of a countable-factor stabilizer are used only on
the retained collapse condition. -/
theorem exists_coset_rich_family
    (hI : Cardinal.mk I ≤ Cardinal.continuum) (hC : Cardinal.mk C ≤ Cardinal.continuum)
    (x : bSet (CollapseCohen.Algebra I)) (a : 𝔹_collapse.{0})
    (ρ : C → RelativeGroup I)
    (hcover : ∀ σ : RelativeGroup I,
      a ≤ ⨆ c, orbitEq (CollapseCohen.collapseEmbedding I) x σ (ρ c))
    (hno : ∀ s : Set I, s.Countable → ∃ v : RelativeGroup I,
      a ⊓ orbitEq (CollapseCohen.collapseEmbedding I) x v 1 = ⊥ ∧
      ∀ b : coordinateFactor s,
        v.val (CollapseCohen.cohenEmbedding I b.val) = CollapseCohen.cohenEmbedding I b.val) :
    ∃ F : Rows I → RelativeGroup I, IsLocallyGenericFamily F ∧
      (∀ i : I, a ≤ orbitEq (CollapseCohen.collapseEmbedding I) x (F (.inl i)) 1) ∧
      (∀ (p : LocalAuto I) (i : I),
        a ⊓ orbitEq (CollapseCohen.collapseEmbedding I) x (F (.inr (p, i))) 1 = ⊥) ∧
      ∀ (p : LocalAuto I) (i : I) (b : p.1.val),
        (F (.inr (p, i))).val (CollapseCohen.cohenEmbedding I b.val) =
          CollapseCohen.cohenEmbedding I (p.2 b).val := by
  classical
  choose S hS hcontains using fun p : LocalAuto I => p.1.exists_enclosing_coordinates
  choose q hq using fun p : LocalAuto I => p.1.exists_extension p.1 p.2
  let qR : LocalAuto I → RelativeGroup I := fun p =>
    ⟨CollapseCohen.cohenAuto (q p), CollapseCohen.cohenAuto_collapse (q p)⟩
  have hqR (p : LocalAuto I) (b : p.1.val) :
      (qR p).val (CollapseCohen.cohenEmbedding I b.val) =
        CollapseCohen.cohenEmbedding I (p.2 b).val := by
    change CollapseCohen.cohenAuto (q p) (CollapseCohen.cohenEmbedding I b.val) = _
    rw [CollapseCohen.cohenAuto_cohen, hq p b]
  choose v hv hfixv using fun p : LocalAuto I => hno (S p) (hS p)
  let p₀ : Rows I → CoordinatePartialAuto I := Sum.elim
    (fun _ => ⟨∅, Set.countable_empty, OrderIso.refl _⟩)
    (fun r => ⟨S r.1, hS r.1, OrderIso.refl _⟩)
  let Q : Rows I → C × Bool → RelativeGroup I := fun r c => match r with
    | .inl _ => ρ c.1
    | .inr p => if c.2 then qR p.1 * v p.1 else qR p.1
  obtain ⟨u, hfixu, hgeneric⟩ := RelativeTemplateFamilies.exists_locally_satisfying_extensions
    p₀ hI (rowsBound hI) (columnsBound hC) Q
  let inside : Rows I → Bool := Sum.elim (fun _ => true) (fun _ => false)
  have hrowcover (r : Rows I) : a ≤ ⨆ c : C × Bool,
      if inside r then orbitEq (CollapseCohen.collapseEmbedding I) x (u r * Q r c) 1 else
      (orbitEq (CollapseCohen.collapseEmbedding I) x (u r * Q r c) 1)ᶜ := by
    cases r with
    | inl i =>
      change a ≤ ⨆ c : C × Bool,
        orbitEq (CollapseCohen.collapseEmbedding I) x (u (.inl i) * ρ c.1) 1
      apply (hcover (u (.inl i))⁻¹).trans
      apply iSup_le
      intro c
      apply le_iSup_of_le (c, false)
      rw [RelativeCosetSeparation.orbit_inverse_eq_stabilizer_product,
        RelativeCosetSeparation.stabilizer_eq_orbitEq]
    | inr p =>
      change a ≤ ⨆ c : C × Bool,
        (orbitEq (CollapseCohen.collapseEmbedding I) x
          (u (.inr p) * if c.2 then qR p.1 * v p.1 else qR p.1) 1)ᶜ
      have hv' := hv p.1
      rw [RelativeCosetSeparation.orbitEq_one_eq_stabilizer] at hv'
      have htwo := RelativeCosetSeparation.one_of_two_outside
        (CollapseCohen.collapseEmbedding I) x a (u (.inr p)) (qR p.1) (v p.1) hv'
      rw [RelativeCosetSeparation.stabilizer_eq_orbitEq,
        RelativeCosetSeparation.stabilizer_eq_orbitEq] at htwo
      apply htwo.trans
      apply sup_le
      · exact le_iSup_of_le (Classical.choice inferInstance, false) le_rfl
      · apply le_iSup_of_le (Classical.choice inferInstance, true)
        rw [mul_assoc]
        exact le_rfl
  have hselect (r : Rows I) := RelativeOrbitSelections.exists_actual_signed_selection
    (columnsBound hC) (Q r) (u r) x a (inside r) (hrowcover r)
  choose e he hsigned using hselect
  let F : Rows I → RelativeGroup I :=
    fun r => u r * select (columnsBound hC) (Q r) (e r) (he r)
  have hFgeneric : IsLocallyGenericFamily F :=
    CollapsedTemplateSelections.generic_selection (columnsBound hC) Q u hgeneric e he
  refine ⟨F, hFgeneric, ?_, ?_, ?_⟩
  · intro i
    exact hsigned (.inl i)
  · intro p i
    have hneg : a ≤ (orbitEq (CollapseCohen.collapseEmbedding I) x (F (.inr (p, i))) 1)ᶜ :=
      hsigned (.inr (p, i))
    exact disjoint_iff.mp (disjoint_compl_left.mono_left hneg)
  · intro p i b
    have hQ (c : C × Bool) :
        (Q (.inr (p, i)) c).val (CollapseCohen.cohenEmbedding I b.val) =
          CollapseCohen.cohenEmbedding I (p.2 b).val := by
      dsimp only [Q]
      split
      · change (qR p).val ((v p).val (CollapseCohen.cohenEmbedding I b.val)) = _
        rw [hfixv p ⟨b.val, hcontains p b.property⟩, hqR p b]
      · exact hqR p b
    have hselected := RelativeOrbitSelections.select_apply_of_forall
      (columnsBound hC) (Q (.inr (p, i))) (e (.inr (p, i))) (he (.inr (p, i)))
      (CollapseCohen.cohenEmbedding I b.val) (CollapseCohen.cohenEmbedding I (p.2 b).val) hQ
    change (u (.inr (p, i))).val
      ((select (columnsBound hC) (Q (.inr (p, i))) (e (.inr (p, i)))
        (he (.inr (p, i)))).val (CollapseCohen.cohenEmbedding I b.val)) = _
    rw [hselected]
    exact hfixu (.inr (p, i)) ⟨(p.2 b).val, hcontains p (p.2 b).property⟩

end Scotts.Cohen.RelativeCosetRichFamilies
end Mod_Scotts_Cohen_RelativeCosetRichFamilies

section Mod_Scotts_Cohen_RelativeCountableSupportReduction
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# From failure of local countable support to relative zero movers

The pointwise fixer is the full relative automorphism group of the product,
restricted only by fixing the lifted coordinate factor. Dense failure of
invariance is glued into one automorphism whose stabilizer is zero on the
entire retained condition. No cardinal arithmetic or countability of the
product name is used.
-/

open bSet collapse_algebra
open scoped Flypitch

namespace Scotts.Cohen.RelativeCountableSupportReduction

open Scotts.Forcing ProductRelativeAutomorphisms ProductRelativeOrbit
open ProductRelativeWitness RelativeCosetSeparation

variable {I : Type}

local instance relativeCountableSupportReductionTopology :
    TopologicalSpace (CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals) :=
  Flypitch.collapseSpace CollapseCohen.GroundOmegaOne CollapseCohen.GroundReals

/-- Failure of support on every positive retained subcondition supplies
exactly the zero-mover hypothesis of the relative coset-rich construction. -/
theorem zero_movers_of_no_local_support
    (x : bSet (CollapseCohen.Algebra I)) (a : 𝔹_collapse.{0})
    (hno : ¬ ∃ d : 𝔹_collapse.{0}, ⊥ < d ∧ d ≤ a ∧
      ∃ S : Set I, S.Countable ∧
        ∀ v : fixer (CollapseCohen.collapseEmbedding I),
          (∀ b : coordinateFactor S,
            v.val (CollapseCohen.cohenEmbedding I b.val) =
              CollapseCohen.cohenEmbedding I b.val) →
          d ≤ orbitEq (CollapseCohen.collapseEmbedding I) x v 1) :
    ∀ S : Set I, S.Countable →
      ∃ v : fixer (CollapseCohen.collapseEmbedding I),
        a ⊓ orbitEq (CollapseCohen.collapseEmbedding I) x v 1 = ⊥ ∧
        ∀ b : coordinateFactor S,
          v.val (CollapseCohen.cohenEmbedding I b.val) =
            CollapseCohen.cohenEmbedding I b.val := by
  classical
  intro S hS
  let lifted : Set (CollapseCohen.Algebra I) :=
    Set.range (fun b : coordinateFactor S => CollapseCohen.cohenEmbedding I b.val)
  have hmove (d : 𝔹_collapse.{0}) (hd : ⊥ < d) (hda : d ≤ a) :
      ∃ v : Fixed (CollapseCohen.collapseEmbedding I) lifted,
        ¬ d ≤ stabilizerValue (CollapseCohen.collapseEmbedding I) x v.val := by
    by_contra h
    have hall : ∀ v : Fixed (CollapseCohen.collapseEmbedding I) lifted,
        d ≤ stabilizerValue (CollapseCohen.collapseEmbedding I) x v.val := by
      simpa only [not_exists, not_not] using h
    apply hno
    refine ⟨d, hd, hda, S, hS, ?_⟩
    intro v hv
    have hfixed : ∀ b ∈ lifted, v.val b = b := by
      rintro b ⟨c, rfl⟩
      exact hv c
    simpa only [stabilizer_eq_orbitEq] using hall ⟨v, hfixed⟩
  obtain ⟨v, hv⟩ := exists_zero_stabilizer_of_dense_movement
    (CollapseCohen.collapseEmbedding I) lifted x a hmove
  refine ⟨v.val, ?_, ?_⟩
  · simpa only [stabilizer_eq_orbitEq] using hv
  · intro b
    exact v.property _ ⟨b, rfl⟩

/-- Ruling out a zero mover for every countable factor forces support on a
positive subcondition. The conclusion keeps the retained condition explicit. -/
theorem exists_local_support_of_no_zero_movers
    (x : bSet (CollapseCohen.Algebra I)) (a : 𝔹_collapse.{0})
    (hcontra : ¬ (∀ S : Set I, S.Countable →
      ∃ v : fixer (CollapseCohen.collapseEmbedding I),
        a ⊓ orbitEq (CollapseCohen.collapseEmbedding I) x v 1 = ⊥ ∧
        ∀ b : coordinateFactor S,
          v.val (CollapseCohen.cohenEmbedding I b.val) =
            CollapseCohen.cohenEmbedding I b.val)) :
    ∃ d : 𝔹_collapse.{0}, ⊥ < d ∧ d ≤ a ∧
      ∃ S : Set I, S.Countable ∧
        ∀ v : fixer (CollapseCohen.collapseEmbedding I),
          (∀ b : coordinateFactor S,
            v.val (CollapseCohen.cohenEmbedding I b.val) =
              CollapseCohen.cohenEmbedding I b.val) →
          d ≤ orbitEq (CollapseCohen.collapseEmbedding I) x v 1 := by
  classical
  by_contra h
  exact hcontra (zero_movers_of_no_local_support x a h)

end Scotts.Cohen.RelativeCountableSupportReduction
end Mod_Scotts_Cohen_RelativeCountableSupportReduction

section Mod_Scotts_Cohen_HereditaryCertificateAtomic
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Absoluteness of the finite-assignment and graph-extension predicates used
by the literal arithmetic certificates. All quantifier comparisons are proved
inside the actual hereditary Boolean structure. -/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Cohen.HereditaryCertificateAtomic

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open Scotts.Forcing HereditaryBooleanModel HereditaryZFBase HereditaryFunctionGraphs
open HereditaryArithmeticGuards

variable {I : Type}

theorem functionValue_eq (D A f : Carrier (Algebra I)) :
    HereditaryCertificateValues.functionValue D A f =
      AssignmentLocalization.functionValue D.val A.val f.val := by
  have hz (x y : Carrier (Algebra I)) :
      (⨅ z : Carrier (Algebra I), imp (bSet.pair x.val z.val ∈ᴮ f.val) (z.val =ᴮ y.val)) =
        ⨅ z : bSet (Algebra I), imp (bSet.pair x.val z ∈ᴮ f.val) (z =ᴮ y.val) := by
    apply forall_guard_eq _ _ B_ext_pair_mem_right B_ext_bv_eq_left
    intro z
    exact (members_hereditary f _).trans ((pair_components x.val z).trans inf_le_right)
  let Q : bSet (Algebra I) → bSet (Algebra I) → Algebra I := fun x y =>
    (bSet.pair x y ∈ᴮ f.val) ⊓ ⨅ z : bSet (Algebra I),
      imp (bSet.pair x z ∈ᴮ f.val) (z =ᴮ y)
  have hQy (x) : B_ext (Q x) := B_ext_inf B_ext_pair_mem_right
    (B_ext_iInf (h := fun _ => B_ext_imp (h₁ := B_ext_const) (h₂ := B_ext_bv_eq_right)))
  have hQx (y) : B_ext (fun x => Q x y) := B_ext_inf B_ext_pair_mem_left
    (B_ext_iInf (h := fun _ => B_ext_imp (h₁ := B_ext_pair_mem_left) (h₂ := B_ext_const)))
  have hy (x : Carrier (Algebra I)) := exists_mem_eq A (Q x.val) (hQy x.val)
  change (⨅ x : Carrier (Algebra I), imp (x.val ∈ᴮ D.val)
    (⨆ y : Carrier (Algebra I), (y.val ∈ᴮ A.val) ⊓ ((bSet.pair x.val y.val ∈ᴮ f.val) ⊓
      ⨅ z : Carrier (Algebra I), imp (bSet.pair x.val z.val ∈ᴮ f.val) (z.val =ᴮ y.val)))) = _
  simp only [hz]
  change (⨅ x : Carrier (Algebra I), imp (x.val ∈ᴮ D.val)
    (⨆ y : Carrier (Algebra I), (y.val ∈ᴮ A.val) ⊓ Q x.val y.val)) = _
  simp only [hy]
  exact forall_mem_eq D (fun x : bSet (Algebra I) =>
    ⨆ y : bSet (Algebra I), (y ∈ᴮ A.val) ⊓ Q x y)
    (B_ext_iSup (h := fun y => B_ext_inf B_ext_const (hQx y)))

theorem shapeValue_eq (D A f : Carrier (Algebra I)) :
    HereditaryCertificateValues.shapeValue D A f =
      AssignmentLocalization.shapeValue D.val A.val f.val := by
  have hy (z x : bSet (Algebra I)) := exists_mem_eq A
    (fun y : bSet (Algebra I) => z =ᴮ bSet.pair x y) (B_ext_pair_right B_ext_bv_eq_right)
  have hx (z : bSet (Algebra I)) := exists_mem_eq D
    (fun x : bSet (Algebra I) => ⨆ y : bSet (Algebra I),
      (y ∈ᴮ A.val) ⊓ (z =ᴮ bSet.pair x y))
    (B_ext_iSup (h := fun _ => B_ext_inf B_ext_const (B_ext_pair_left B_ext_bv_eq_right)))
  change (⨅ z : Carrier (Algebra I), imp (z.val ∈ᴮ f.val)
    (⨆ x : Carrier (Algebra I), (x.val ∈ᴮ D.val) ⊓
      ⨆ y : Carrier (Algebra I), (y.val ∈ᴮ A.val) ⊓ (z.val =ᴮ bSet.pair x.val y.val))) = _
  simp only [hy, hx]
  exact forall_mem_eq f (fun z : bSet (Algebra I) =>
    ⨆ x : bSet (Algebra I), (x ∈ᴮ D.val) ⊓ ⨆ y : bSet (Algebra I),
      (y ∈ᴮ A.val) ⊓ (z =ᴮ bSet.pair x y))
    (B_ext_iSup (h := fun _ => B_ext_inf B_ext_const
      (B_ext_iSup (h := fun _ => B_ext_inf B_ext_const B_ext_bv_eq_left))))

theorem assignmentValue_eq (D A f : Carrier (Algebra I)) :
    HereditaryCertificateValues.assignmentValue D A f =
      AssignmentLocalization.assignmentValue D.val A.val f.val := by
  rw [HereditaryCertificateValues.assignmentValue, AssignmentLocalization.assignmentValue,
    functionValue_eq, shapeValue_eq]

theorem successorValue_eq (n m : Carrier (Algebra I)) :
    HereditaryCertificateValues.successorValue n m = SatisfactionClauses.successorValue n.val m.val := by
  rw [SatisfactionClauses.successorValue_eq]
  have h := equality_by_membership m (HereditaryZF.insert n n)
  simp only [HereditaryZF.mem_insert] at h
  change (⨅ z : Carrier (Algebra I), _root_.biimp (z.val ∈ᴮ m.val)
    ((z.val ∈ᴮ n.val) ⊔ (z.val =ᴮ n.val))) = _
  simpa only [HereditaryZF.insert, sup_comm] using h

theorem appendValue_eq (n g x w : Carrier (Algebra I)) :
    HereditaryCertificateValues.appendValue n g x w = SatisfactionClauses.appendValue n.val g.val x.val w.val := by
  rw [SatisfactionClauses.appendValue_eq]
  have h := equality_by_membership w (HereditaryZF.insert (orderedPair n x) g)
  simp only [HereditaryZF.mem_insert] at h
  change (⨅ z : Carrier (Algebra I), _root_.biimp (z.val ∈ᴮ w.val)
    ((z.val ∈ᴮ g.val) ⊔ (z.val =ᴮ bSet.pair n.val x.val))) = _
  simpa only [HereditaryZF.insert, orderedPair, sup_comm] using h

end Scotts.Cohen.HereditaryCertificateAtomic
end Mod_Scotts_Cohen_HereditaryCertificateAtomic

section Mod_Scotts_Cohen_BooleanFlipCover
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! The flip-cover comparison with the actual finite, infinite, and tail
real-name transformations. Tail preservation and nullity transport are proved
theorems here, not additional assumptions about a putative inner model. -/

namespace Scotts.Cohen

open Set bSet Lattice Scotts.Forcing OpenReading
open scoped Flypitch

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

theorem infiniteFlip_predicate_ext (b : bSet β → β) (hb : B_ext b) :
    B_ext (fun r => b (infiniteFlipName r)) := by
  intro r t
  exact (le_inf (inf_le_left.trans (infiniteFlipName_congr le_rfl)) inf_le_right).trans
    (hb (infiniteFlipName r) (infiniteFlipName t))

variable {I : Type} [Uncountable I]

theorem finiteFlip_agreement_null
    (Γ k : Algebra I) (b U : bSet (Algebra I) → Algebra I) (hb : B_ext b)
    (p : Condition ℕ) (n : ℕ)
    (htail : ∀ r : bSet (Algebra I),
      bitPattern (nameBits (tailFlipName n r)) p = bitPattern (nameBits r) p)
    (hWU : ∀ r, Γ ⊓ bitPattern (nameBits r) p ≤ U r)
    (hconstant : Γ ≤ categoryNullValue (fun r => bitPattern (nameBits r) p ⊓
      (_root_.biimp (b (infiniteFlipName r)) k)ᶜ))
    (hdisagree : Γ ≤ categoryNullValue (fun r => U r ⊓
      _root_.biimp (b (infiniteFlipName r)) (b r))) :
    Γ ≤ categoryNullValue (fun r => bitPattern (nameBits r) p ⊓
      _root_.biimp (b (finiteFlipName n r)) (b r)) := by
  have hbi := infiniteFlip_predicate_ext b hb
  have hE : B_ext (fun r => bitPattern (nameBits r) p ⊓
      (_root_.biimp (b (infiniteFlipName r)) k)ᶜ) :=
    B_ext_inf (bitPattern_ext_real p) (B_ext_neg (h := B_ext_inf
      (B_ext_imp (h₁ := hbi) (h₂ := B_ext_const))
      (B_ext_imp (h₁ := B_ext_const) (h₂ := hbi))))
  apply flip_agreement_null_of_local_constant Γ k U (fun r => bitPattern (nameBits r) p)
    b (fun r => b (infiniteFlipName r)) (fun r => b (finiteFlipName n r)) (tailFlipName n)
    (fun r => congrArg b (infiniteFlipName_tailFlipName n r)) hWU
    (fun r => inf_le_right.trans (htail r).symm.le) hconstant
    (categoryNullValue_tailFlipName n _ hE).symm.le hdisagree

theorem exists_finiteFlip_agreement_null
    (Γ k : Algebra I) (b U : bSet (Algebra I) → Algebra I) (hb : B_ext b)
    (p : Condition ℕ)
    (hWU : ∀ r, Γ ⊓ bitPattern (nameBits r) p ≤ U r)
    (hconstant : Γ ≤ categoryNullValue (fun r => bitPattern (nameBits r) p ⊓
      (_root_.biimp (b (infiniteFlipName r)) k)ᶜ))
    (hdisagree : Γ ≤ categoryNullValue (fun r => U r ⊓
      _root_.biimp (b (infiniteFlipName r)) (b r))) :
    ∃ n : ℕ, Γ ≤ categoryNullValue (fun r => bitPattern (nameBits r) p ⊓
      _root_.biimp (b (finiteFlipName n r)) (b r)) := by
  obtain ⟨n, hn⟩ := tailFlipName_preserves_pattern (β := Algebra I) p
  exact ⟨n, finiteFlip_agreement_null Γ k b U hb p n hn hWU hconstant hdisagree⟩

end Scotts.Cohen
end Mod_Scotts_Cohen_BooleanFlipCover

section Mod_Scotts_Cohen_BooleanPairTranspose
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! Transposition invariance for the actual Boolean pair-category ideal. -/

namespace Scotts.Cohen

open Set bSet Scotts.Forcing OpenReading
open scoped Flypitch

noncomputable def realPairSwapIndex : ℕ ≃ ℕ :=
  realPairIndex.symm.trans ((Equiv.prodCongr Equiv.boolNot (Equiv.refl ℕ)).trans realPairIndex)

theorem realPairSwapIndex_apply (b : Bool) (n : ℕ) :
    realPairSwapIndex (realPairIndex (b, n)) = realPairIndex (!b, n) := by
  simp only [realPairSwapIndex, Equiv.trans_apply, Equiv.symm_apply_apply,
    Equiv.prodCongr_apply, Prod.map_apply, Equiv.boolNot_apply, Equiv.refl_apply]

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

theorem realPairRow_swap (b : Bool) (r : bSet β) :
    realPairRow b (reindexReal realPairSwapIndex r) = realPairRow (!b) r := by
  unfold realPairRow reindexReal
  simp only [nameBits_realName, realPairSwapIndex_apply]

variable {I : Type} [Uncountable I]

theorem categoryNullValue_pair_transpose
    (R : bSet (Algebra I) → bSet (Algebra I) → Algebra I)
    (hl : ∀ y, B_ext (fun x => R x y)) (hr : ∀ x, B_ext (R x)) :
    categoryNullValue (pairPredicate (fun x y => R y x)) = categoryNullValue (pairPredicate R) := by
  have h := categoryNullValue_reindex realPairSwapIndex (pairPredicate R) (pairPredicate_ext R hl hr)
  change categoryNullValue (fun r => R (realPairRow true r) (realPairRow false r)) =
    categoryNullValue (pairPredicate R)
  simpa only [pairPredicate, realPairRow_swap, Bool.not_false, Bool.not_true] using h

end Scotts.Cohen
end Mod_Scotts_Cohen_BooleanPairTranspose

section Mod_Scotts_Cohen_RelativeConditionOrbitCover
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# A relative orbit cover for an arbitrary product condition

A Boolean condition is encoded by an actual name in the fixed two-element
catalogue. Its relative orbit therefore has an actual collapse-valued cover
indexed by ground omega one. Equality of these names gives equality of the
condition images on each retained cut. This avoids any native cardinal bound
on the product Boolean algebra.
-/

open bSet collapse_algebra
open scoped Flypitch

namespace Scotts.Cohen.RelativeConditionOrbitCover

open Scotts.Forcing ProductRelativeAutomorphisms ProductRelativeOrbit
open BooleanBranchEvaluation CollapsedRequirementSchedule

section Bits

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

theorem mapped_bit_true (σ : β ≃o β) (b : β) :
    (mapName σ (bitName b) =ᴮ check (code boolBound true)) = σ b := by
  rw [← mapName_check σ, mapName_bv_eq, bitName_true]

/-- Equality of the actual two-valued names recovers equality of their
truth values on the same arbitrary Boolean cut. -/
theorem mapped_bit_cut (σ τ : β ≃o β) (b d : β)
    (h : d ≤ mapName σ (bitName b) =ᴮ mapName τ (bitName b)) :
    d ⊓ σ b = d ⊓ τ b := by
  rw [← mapped_bit_true σ b, ← mapped_bit_true τ b]
  apply le_antisymm
  · exact le_inf inf_le_left
      (bv_trans (bv_symm (inf_le_left.trans h)) inf_le_right)
  · exact le_inf inf_le_left (bv_trans (inf_le_left.trans h) inf_le_right)

end Bits

variable {I : Type} [Infinite I]

local instance relativeConditionCoverCollapseTopology :
    TopologicalSpace (CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals) :=
  Flypitch.collapseSpace CollapseCohen.GroundOmegaOne CollapseCohen.GroundReals

/-- The images of any product condition can be matched locally to an
actual ground-omega-one-indexed family of full relative automorphisms. -/
theorem exists_condition_cover
    (hI : Cardinal.mk I ≤ Cardinal.continuum) (Γ : CollapseCohen.Algebra I) :
    ∃ (ρ : CollapseCohen.GroundOmegaOne → fixer (CollapseCohen.collapseEmbedding I))
      (w : fixer (CollapseCohen.collapseEmbedding I) →
        CollapseCohen.GroundOmegaOne → 𝔹_collapse.{0}),
      (∀ σ, (⨆ i, w σ i) = ⊤) ∧
      ∀ σ i, CollapseCohen.collapseEmbedding I (w σ i) ⊓ σ.val Γ =
        CollapseCohen.collapseEmbedding I (w σ i) ⊓ (ρ i).val Γ := by
  let e : Bool → bSet (CollapseCohen.Algebra I) := fun ε => check (code boolBound ε)
  obtain ⟨ρ, hρ⟩ := CollapseCohenOrbitCover.exists_omegaOne_cover hI boolBound
    e (check (catalogue boolBound)) (bitName Γ) bv_refl
    (fun σ => by rw [mapName_check]; exact bv_refl) (bitName_mem Γ)
  refine ⟨ρ, (fun σ i => orbitEq (CollapseCohen.collapseEmbedding I) (bitName Γ) σ (ρ i)),
    hρ, ?_⟩
  intro σ i
  exact mapped_bit_cut σ.val (ρ i).val Γ _
    ((le_orbitEq_iff _ _ _ _ _).mp le_rfl)

end Scotts.Cohen.RelativeConditionOrbitCover
end Mod_Scotts_Cohen_RelativeConditionOrbitCover

section Mod_Scotts_Cohen_RelativeCosetTreeConstruction
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# One shared tree of relative splitting names

The node at a stage depends on its strict prefix, before the next bit is
chosen. Countable-prefix evaluation then gives nodes on arbitrary Boolean
branches and preserves prefix agreement exactly. This file constructs the
names and their computation laws; the global algebraic and semantic recursion
invariants, and completion to branch automorphisms, are separate obligations.
-/

open bSet collapse_algebra
open scoped Flypitch

namespace Scotts.Cohen.RelativeCosetTreeConstruction

open Scotts.Forcing ProductRelativeOrbit RelativeConjugacyKernels
open RelativeCosetTree CollapsedRequirementSchedule CollapseCountableRecursion

variable {I T O : Type} [LinearOrder O]

abbrev Prefix (α : O) := Set.Iio α → Bool

def restrictPrefix {α β : O} (h : α < β) (s : Prefix β) : Prefix α :=
  fun γ => s ⟨γ.val, lt_trans γ.property h⟩

local instance treeConstructionCollapseTopology :
    TopologicalSpace (CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals) :=
  Flypitch.collapseSpace CollapseCohen.GroundOmegaOne CollapseCohen.GroundReals

variable [Uncountable I] [WellFoundedLT O] [∀ α : O, Countable (Set.Iio α)]
  (hI : Cardinal.mk I ≤ Cardinal.continuum) (hT : Cardinal.mk T ≤ Cardinal.continuum)
  (x₀ : I) (t₀ : T) (F : T → RelativeGroup I) (hF : IsLocallyGenericFamily F)
  (name : bSet (CollapseCohen.Algebra I)) (a : 𝔹_collapse.{0})
  (hinside : ∀ s : Set T, s.Countable → ∃ i, i ∉ s ∧
    a ≤ orbitEq (CollapseCohen.collapseEmbedding I) name (F i) 1)
  (houtside : ∀ C : SmallFactor I, ∀ r : C.val ≃o C.val,
    ∀ s : Set T, s.Countable → ∃ i, i ∉ s ∧
      a ⊓ orbitEq (CollapseCohen.collapseEmbedding I) name (F i) 1 = ⊥ ∧
      ∀ b : C.val, (F i).val (CollapseCohen.cohenEmbedding I b.val) =
        CollapseCohen.cohenEmbedding I (r b).val)
  (tasks : O → TotalName hI)

omit [WellFoundedLT O] in
noncomputable def nodeStep (α : O)
    (prev : ∀ β, β < α → Prefix β → TotalName (nodeBound hI hT))
    (s : Prefix α) : TotalName (nodeBound hI hT) :=
  RelativeCosetTreeMixedStep.mixedStep hI hT x₀ t₀ F hF name a hinside houtside s
    (tasks α).val (tasks α).property
    (fun β : Set.Iio α => (prev β.val β.property (restrictPrefix β.property s)).val)
    (fun β => (prev β.val β.property (restrictPrefix β.property s)).property)

noncomputable def nativeNode : ∀ α : O, Prefix α → TotalName (nodeBound hI hT) :=
  wellFounded_lt.fix (nodeStep hI hT x₀ t₀ F hF name a hinside houtside tasks)

theorem nativeNode_eq (α : O) :
    nativeNode hI hT x₀ t₀ F hF name a hinside houtside tasks α =
      nodeStep hI hT x₀ t₀ F hF name a hinside houtside tasks α
        (fun β _ => nativeNode hI hT x₀ t₀ F hF name a hinside houtside tasks β) :=
  WellFounded.fix_eq _ _ _

theorem nativeNode_mem (α : O) (s : Prefix α) : (⊤ : 𝔹_collapse.{0}) ≤
    (nativeNode hI hT x₀ t₀ F hF name a hinside houtside tasks α s).val ∈ᴮ
      check (catalogue (nodeBound hI hT)) :=
  (nativeNode hI hT x₀ t₀ F hF name a hinside houtside tasks α s).property

/-- A common local reading of the task and ancestors computes the actual
node by the already constructed native-history step, including bad histories. -/
theorem nativeNode_computes (α : O) (s : Prefix α) (x : I)
    (n : Set.Iio α → NodeData I T) {Γ : 𝔹_collapse.{0}}
    (hx : Γ ≤ (tasks α).val =ᴮ check (code hI x))
    (hn : ∀ β : Set.Iio α, Γ ≤
      (nativeNode hI hT x₀ t₀ F hF name a hinside houtside tasks β.val
        (restrictPrefix β.property s)).val =ᴮ check (code (nodeBound hI hT) (n β))) :
    Γ ≤ (nativeNode hI hT x₀ t₀ F hF name a hinside houtside tasks α s).val =ᴮ
      (nativeStep hI hT t₀ F hF name a hinside houtside s n x).val := by
  rw [nativeNode_eq]
  exact RelativeCosetTreeMixedStep.mixedStep_computes hI hT x₀ t₀ F hF name a hinside houtside s
    (tasks α).val (tasks α).property
    (fun β : Set.Iio α =>
      (nativeNode hI hT x₀ t₀ F hF name a hinside houtside tasks β.val
        (restrictPrefix β.property s)).val)
    (fun β => (nativeNode hI hT x₀ t₀ F hF name a hinside houtside tasks β.val
      (restrictPrefix β.property s)).property) x n hx hn

noncomputable def branchNode (η : O → 𝔹_collapse.{0}) (α : O) : bSet 𝔹_collapse.{0} :=
  BooleanBranchEvaluation.eval α
    (fun s => (nativeNode hI hT x₀ t₀ F hF name a hinside houtside tasks α s).val) η

theorem branchNode_mem (η : O → 𝔹_collapse.{0}) (α : O) : (⊤ : 𝔹_collapse.{0}) ≤
    branchNode hI hT x₀ t₀ F hF name a hinside houtside tasks η α ∈ᴮ
      check (catalogue (nodeBound hI hT)) :=
  BooleanBranchEvaluation.eval_mem α (nodeBound hI hT) _
    (nativeNode_mem hI hT x₀ t₀ F hF name a hinside houtside tasks α) η

theorem branchNode_prefix_congr (η ζ : O → 𝔹_collapse.{0}) (α : O) :
    BooleanBranchPrefixes.prefixEq η ζ α ≤
      branchNode hI hT x₀ t₀ F hF name a hinside houtside tasks η α =ᴮ
        branchNode hI hT x₀ t₀ F hF name a hinside houtside tasks ζ α :=
  BooleanBranchEvaluation.eval_prefix_congr α _ η ζ

theorem branchNode_computes (η : O → 𝔹_collapse.{0}) (α : O) (s : Prefix α)
    {Γ : 𝔹_collapse.{0}} (hs : ∀ β, Γ ≤ if s β then η β.val else (η β.val)ᶜ) :
    Γ ≤ branchNode hI hT x₀ t₀ F hF name a hinside houtside tasks η α =ᴮ
      (nativeNode hI hT x₀ t₀ F hF name a hinside houtside tasks α s).val :=
  BooleanBranchEvaluation.eval_computes α _ η s hs

noncomputable def branchMapName (η : O → 𝔹_collapse.{0}) (α : O) : bSet 𝔹_collapse.{0} :=
  CollapseCatalogueMaps.map (nodeBound hI hT) (coordinatePartialAuto_cardinal_le_continuum hI)
    NodeData.map (branchNode hI hT x₀ t₀ F hF name a hinside houtside tasks η α)
    (branchNode_mem hI hT x₀ t₀ F hF name a hinside houtside tasks η α)

theorem branchMapName_mem (η : O → 𝔹_collapse.{0}) (α : O) : (⊤ : 𝔹_collapse.{0}) ≤
    branchMapName hI hT x₀ t₀ F hF name a hinside houtside tasks η α ∈ᴮ
      check (catalogue (coordinatePartialAuto_cardinal_le_continuum hI)) :=
  CollapseCatalogueMaps.map_mem _ _ _ _ _

theorem branchMapName_prefix_congr (η ζ : O → 𝔹_collapse.{0}) (α : O) :
    BooleanBranchPrefixes.prefixEq η ζ α ≤
      branchMapName hI hT x₀ t₀ F hF name a hinside houtside tasks η α =ᴮ
        branchMapName hI hT x₀ t₀ F hF name a hinside houtside tasks ζ α :=
  CollapseCatalogueMaps.map_congr _ _ _ _ _ _ _
    (branchNode_prefix_congr hI hT x₀ t₀ F hF name a hinside houtside tasks η ζ α)

end Scotts.Cohen.RelativeCosetTreeConstruction
end Mod_Scotts_Cohen_RelativeCosetTreeConstruction

section Mod_Scotts_Forcing_InternalSaturatedExistence
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! The actual existence clause of the Scott sentence is forced under the
explicit ground CH and Boolean-algebra hypotheses. Uniqueness, non-OD, and
elimination of ambient CH remain separate obligations. -/

open Fol bSet Lattice Erdos501.FOL
open scoped Flypitch

namespace Scotts.Forcing.InternalSaturatedExistence

open BooleanArithmeticTruth Scotts.Arithmetic.Isomorphisms Scotts.Arithmetic.SaturatedExtensions

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

set_option backward.isDefEq.respectTransparency false

theorem ultrapower_saturatedAlephOneFormula (U : bSet β)
    (hU : (⊤ : β) ≤ InternalUltrafilter.value U)
    (hCH : Cardinal.continuum.{0} = Cardinal.aleph 1)
    (hβ : Cardinal.mk β ≤ Cardinal.continuum) (hccc : CCC β) :
    (⊤ : β) ≤ boolean_realize_bounded_formula (S := V β)
      (.cons (ultrapower U).mul (.cons (ultrapower U).add (.cons (ultrapower U).one
        (.cons (ultrapower U).zero (.cons (ultrapower U).domain .nil)))))
      (tr saturatedAlephOneFormula) .nil := by
  rw [saturatedAlephOneFormula, tr_inf, boolean_realize_bounded_formula_and]
  apply le_inf
  · rw [saturatedExtensionFormula, tr_inf, tr_inf,
      boolean_realize_bounded_formula_and, boolean_realize_bounded_formula_and]
    exact le_inf ((ultrapower_valid hU).trans_eq (validFormula_realize (ultrapower U)).symm)
      (le_inf (InternalUltrapowerExistence.ultrapower_naturalEmbeddingFormula hU)
        (InternalSaturatedUltrapower.saturatedFormula_value hU))
  · change (⊤ : β) ≤ boolean_realize_bounded_formula (S := V β)
      (dvecOfCtx ![(ultrapower U).domain, (ultrapower U).zero, (ultrapower U).one,
        (ultrapower U).add, (ultrapower U).mul])
      (tr (Scotts.FOL.Composition.predicateF Scotts.FOL.SetCardinality.sizeAlephOneFormula ![varT 0] 5)) .nil
    rw [BooleanComposition.predicateF_one_realize]
    exact InternalUltrapowerExistence.quotient_sizeAlephOneFormula U hU hCH hβ hccc

/-- This is the original first-order existence sentence, interpreted internally
in the actual Boolean universe, rather than its standard-universe counterpart. -/
theorem forces_existsSentence
    (hCH : Cardinal.continuum.{0} = Cardinal.aleph 1)
    (hβ : Cardinal.mk β ≤ Cardinal.continuum) (hccc : CCC β) :
    ⊤ ⊩[V β] tr Scotts.FOL.ScottStatement.existsSentence := by
  obtain ⟨U, hU⟩ := InternalUltrafilter.exists_internal (β := β)
  change (⊤ : β) ≤ boolean_realize_bounded_formula (S := V β) .nil
    (tr Scotts.FOL.ScottStatement.existsSentence) .nil
  simp only [Scotts.FOL.ScottStatement.existsSentence,
    FirstOrder.Language.BoundedFormula.exs, tr_ex, boolean_realize_bounded_formula_ex, V_exists]
  apply le_iSup_of_le (ultrapower U).domain
  apply le_iSup_of_le (ultrapower U).zero
  apply le_iSup_of_le (ultrapower U).one
  apply le_iSup_of_le (ultrapower U).add
  apply le_iSup_of_le (ultrapower U).mul
  exact ultrapower_saturatedAlephOneFormula U hU hCH hβ hccc

theorem cohen_forces_existsSentence {I : Type} [Infinite I]
    (hCH : Cardinal.continuum.{0} = Cardinal.aleph 1)
    (hI : Cardinal.mk I ≤ Cardinal.aleph 1) :
    ⊤ ⊩[V (Scotts.Cohen.Algebra I)] tr Scotts.FOL.ScottStatement.existsSentence :=
  forces_existsSentence hCH (Scotts.Cohen.algebra_cardinal_le_continuum (hCH ▸ hI)) (Scotts.Cohen.ccc I)

end Scotts.Forcing.InternalSaturatedExistence
end Mod_Scotts_Forcing_InternalSaturatedExistence

section Mod_Scotts_Forcing_SaturationExtraction
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Extracting realizations from the literal internally quantified saturation
predicate, starting with an actual sequence of valid row names. -/

open Fol bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.SaturationExtraction

open ArithmeticRowValues BooleanArithmeticTruth ArithmeticOperations
open InternalSaturatedUltrapower AssignmentLocalization TupleAssignments
open Scotts.Cohen
variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

theorem validRow_ext (D : bSet β) : B_ext (validRow D) :=
  B_ext_iSup (h := fun _ => B_ext_iSup (h := fun _ => B_ext_iSup (h := fun _ =>
    B_ext_inf B_ext_bv_eq_left B_ext_const)))

theorem rowsHold_ext_index (C : Code β) (R x : bSet β) : B_ext (fun I => rowsHold C R I x) :=
  B_ext_iInf (h := fun _ => B_ext_imp (h₁ := B_ext_mem_right) (h₂ := B_ext_const))

theorem sequence_rowSequence {C : Code β} (r : ℕ → bSet β) {Γ : β}
    (hr : ∀ n, Γ ≤ validRow C.domain (r n)) :
    Γ ≤ rowSequence C.domain (DependentSequences.graph r) := by
  apply le_iSup_of_le (familyName r)
  apply le_inf
  · apply le_iInf; intro s; rw [← _root_.deduction, mem_familyName, inf_iSup_eq]
    apply iSup_le; intro n
    exact bv_rw' inf_le_right (h_congr := validRow_ext C.domain) (H_new := inf_le_left.trans (hr n))
  · apply (DependentSequences.graph_is_function r (familyName r) ?_).trans
      (FunctionPredicates.is_function_le_assignmentValue _ _ _)
    intro n; rw [mem_familyName]; exact le_iSup_of_le n bv_refl

theorem prefix_rowsHold {C : Code β} (r : ℕ → bSet β) {x : bSet β} {Γ : β} (k : ℕ)
    (hr : ∀ i < k, Γ ≤ ArithmeticRowValues.rowTruth C (r i) x) :
    Γ ≤ rowsHold C (DependentSequences.graph r) (numeral k) x := by
  have hR : (⊤ : β) ≤ is_function omega (familyName r) (DependentSequences.graph r) :=
    DependentSequences.graph_is_function r (familyName r) (fun n => by
      rw [mem_familyName]; exact le_iSup_of_le n bv_refl)
  apply le_iInf; intro i; rw [← _root_.deduction]
  apply le_iInf; intro s; rw [← _root_.deduction]
  apply FiniteCheck.le_of_locally_le; intro Δ hΔ hle
  have hi : Δ ≤ i ∈ᴮ check (domainP k) :=
    subst_congr_mem_right' (le_top.trans (bv_symm (domainP_check_ofNat k)))
      (hle.trans (inf_le_left.trans inf_le_right))
  obtain ⟨j, Θ, hΘ, hΘΔ, hij⟩ := eq_check_of_mem_check hΔ hi
  have hΘΓ := hΘΔ.trans (hle.trans (inf_le_left.trans inf_le_left))
  have hs : Θ ≤ pair (numeral j.val) s ∈ᴮ DependentSequences.graph r :=
    subst_congr_mem_left' (pair_congr hij bv_refl) (hΘΔ.trans (hle.trans inf_le_right))
  have hsr : Θ ≤ s =ᴮ r j.val := eq_of_is_function_of_eq (le_top.trans hR) bv_refl hs
    (le_top.trans (DependentSequences.pair_mem_graph r j.val))
  exact ⟨Θ, hΘ, hΘΔ, bv_rw' hsr (h_congr := rowTruth_ext_row C x)
    (H_new := hΘΓ.trans (hr j.val j.isLt))⟩

/-- Realize an arbitrary countable sequence of internally valid row names.
The rows need not have globally constant syntax or arity. -/
theorem realize_row_names (C : Code β) (r : ℕ → bSet β) {Γ : β}
    (hsat : Γ ≤ ArithmeticRowValues.saturated C)
    (hr : ∀ n, Γ ≤ validRow C.domain (r n))
    (hfin : ∀ k : ℕ, ∃ x : bSet β, Γ ≤ x ∈ᴮ C.domain ∧
      ∀ i ≤ k, Γ ≤ ArithmeticRowValues.rowTruth C (r i) x) :
    ∃ x : bSet β, Γ ≤ x ∈ᴮ C.domain ∧ ∀ i, Γ ≤ ArithmeticRowValues.rowTruth C (r i) x := by
  have hf : Γ ≤ ⨅ k : bSet β, imp (k ∈ᴮ omega)
      (⨆ x : bSet β, (x ∈ᴮ C.domain) ⊓ rowsHold C (DependentSequences.graph r) k x) := by
    apply le_iInf; intro k; rw [← _root_.deduction]
    apply FiniteCheck.le_of_locally_le; intro Δ hΔ hle
    obtain ⟨j, Θ, hΘ, hΘΔ, hj⟩ := eq_check_of_mem_check hΔ (hle.trans inf_le_right)
    obtain ⟨x, hx, hp⟩ := hfin j.down
    have hhold := prefix_rowsHold r j.down (fun i hi => hp i (Nat.le_of_lt hi))
    have hΓ := hΘΔ.trans (hle.trans inf_le_left)
    exact ⟨Θ, hΘ, hΘΔ, le_iSup_of_le x (le_inf (hΓ.trans hx)
      (bv_rw' hj (h_congr := rowsHold_ext_index C (DependentSequences.graph r) x)
        (H_new := hΓ.trans hhold)))⟩
  have hex : Γ ≤ ⨆ x : bSet β, (x ∈ᴮ C.domain) ⊓ rowsHold C (DependentSequences.graph r) omega x :=
    (le_inf ((le_inf (hsat.trans (iInf_le _ (DependentSequences.graph r)))
      (sequence_rowSequence r hr)).trans bv_imp_elim) hf).trans bv_imp_elim
  obtain ⟨x, hx⟩ := exists_convert hex (B_ext_inf B_ext_mem_left (rowsHold_ext C _ _))
  refine ⟨x, hx.trans inf_le_left, ?_⟩
  intro i
  exact rowsHold_entry (hx.trans inf_le_right) (le_top.trans (numeral_mem_omega i))
    (le_top.trans (DependentSequences.pair_mem_graph r i))

end Scotts.Forcing.SaturationExtraction
end Mod_Scotts_Forcing_SaturationExtraction

section Mod_Scotts_Cohen_RelativeCosetRichFreshness
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Fresh rows in relative coset-rich families

The native row set is retained even when its cardinal exceeds ground omega
one. The injections from the uncountable coordinate type into the inside
block and each prescribed outside block avoid every native countable set
of previously used rows.
-/

open bSet collapse_algebra
open scoped Flypitch

namespace Scotts.Cohen.RelativeCosetRichFamilies

open Scotts.Forcing ProductRelativeAutomorphisms ProductRelativeOrbit
open CollapsedTemplateSelections

variable {I : Type} [Uncountable I]

local instance : TopologicalSpace (CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals) :=
  Flypitch.collapseSpace CollapseCohen.GroundOmegaOne CollapseCohen.GroundReals

/-- Freshness in the inside block uses the actual native injection; no
reindexing of the whole row set is required. -/
theorem fresh_inside (F : Rows I → RelativeGroup I)
    (x : bSet (CollapseCohen.Algebra I)) (a : 𝔹_collapse.{0})
    (hinside : ∀ i : I,
      a ≤ orbitEq (CollapseCohen.collapseEmbedding I) x (F (.inl i)) 1)
    (s : Set (Rows I)) (hs : s.Countable) :
    ∃ r : Rows I, r ∉ s ∧ a ≤ orbitEq (CollapseCohen.collapseEmbedding I) x (F r) 1 := by
  obtain ⟨i, hi⟩ := exists_image_outside_countable
    (Sum.inl : I → Rows I) Sum.inl_injective s hs
  exact ⟨Sum.inl i, hi, hinside i⟩

/-- Every prescribed native local automorphism has uncountably many row
indices available outside any countable forbidden set. -/
theorem fresh_outside (F : Rows I → RelativeGroup I)
    (x : bSet (CollapseCohen.Algebra I)) (a : 𝔹_collapse.{0})
    (houtside : ∀ (p : LocalAuto I) (i : I),
      a ⊓ orbitEq (CollapseCohen.collapseEmbedding I) x (F (.inr (p, i))) 1 = ⊥)
    (hextends : ∀ (p : LocalAuto I) (i : I) (b : p.1.val),
      (F (.inr (p, i))).val (CollapseCohen.cohenEmbedding I b.val) =
        CollapseCohen.cohenEmbedding I (p.2 b).val)
    (C : SmallFactor I) (p : C.val ≃o C.val) (s : Set (Rows I)) (hs : s.Countable) :
    ∃ r : Rows I, r ∉ s ∧
      a ⊓ orbitEq (CollapseCohen.collapseEmbedding I) x (F r) 1 = ⊥ ∧
      ∀ b : C.val, (F r).val (CollapseCohen.cohenEmbedding I b.val) =
        CollapseCohen.cohenEmbedding I (p b).val := by
  let q : LocalAuto I := ⟨C, p⟩
  let row : I → Rows I := fun i => Sum.inr (q, i)
  have hrow : Function.Injective row := by
    intro i j hij
    exact congrArg Prod.snd (Sum.inr_injective hij)
  obtain ⟨i, hi⟩ := exists_image_outside_countable row hrow s hs
  exact ⟨row i, hi, houtside q i, hextends q i⟩

/-- The conditional relative coset-rich family in the exact freshness form
used by a countable local tree split. Rows remain `Rows I`. -/
theorem exists_coset_rich_family_fresh {C : Type} [Nonempty C]
    (hI : Cardinal.mk I ≤ Cardinal.continuum) (hC : Cardinal.mk C ≤ Cardinal.continuum)
    (x : bSet (CollapseCohen.Algebra I)) (a : 𝔹_collapse.{0})
    (ρ : C → RelativeGroup I)
    (hcover : ∀ σ : RelativeGroup I,
      a ≤ ⨆ c, orbitEq (CollapseCohen.collapseEmbedding I) x σ (ρ c))
    (hno : ∀ s : Set I, s.Countable → ∃ v : RelativeGroup I,
      a ⊓ orbitEq (CollapseCohen.collapseEmbedding I) x v 1 = ⊥ ∧
      ∀ b : coordinateFactor s,
        v.val (CollapseCohen.cohenEmbedding I b.val) = CollapseCohen.cohenEmbedding I b.val) :
    ∃ F : Rows I → RelativeGroup I, IsLocallyGenericFamily F ∧
      (∀ s : Set (Rows I), s.Countable → ∃ r : Rows I, r ∉ s ∧
        a ≤ orbitEq (CollapseCohen.collapseEmbedding I) x (F r) 1) ∧
      ∀ (D : SmallFactor I) (p : D.val ≃o D.val) (s : Set (Rows I)), s.Countable →
        ∃ r : Rows I, r ∉ s ∧
          a ⊓ orbitEq (CollapseCohen.collapseEmbedding I) x (F r) 1 = ⊥ ∧
          ∀ b : D.val, (F r).val (CollapseCohen.cohenEmbedding I b.val) =
            CollapseCohen.cohenEmbedding I (p b).val := by
  obtain ⟨F, hF, hin, hout, hext⟩ := exists_coset_rich_family hI hC x a ρ hcover hno
  exact ⟨F, hF, fresh_inside F x a hin, fresh_outside F x a hout hext⟩

end Scotts.Cohen.RelativeCosetRichFamilies
end Mod_Scotts_Cohen_RelativeCosetRichFreshness

section Mod_Scotts_Cohen_UniformizationSelection
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Selection at one reference input and actual countable-factor reading data.
Only the describing reals and the Boolean selection conditions are placed in
the countable factor. The arbitrary-rank selected object is recovered by its
original ambient unique-definition formula; it is not placed in that factor.
The cover is allowed to use countably many genuine ground definition codes.
-/

open Fol bSet Lattice
open scoped Flypitch

namespace Scotts.Cohen.UniformizationSelection

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000

open Scotts.Forcing GroundRealHereditary GroundStructure HereditaryBooleanModel
variable {I : Type}

theorem uniqueDefinition_real_ext {n : ℕ} (φ : bounded_formula L_ZFC (n + 2))
    (p : DVec PSet n) (y : bSet (Algebra I)) :
    B_ext (fun r => pureUniqueDefinitionValue φ (.cons r (p.map check)) y) := by
  intro r s
  change (r =ᴮ s) ⊓ Expanded.uniqueDefinitionValue φ (.cons r (p.map check)) y ≤
    Expanded.uniqueDefinitionValue φ (.cons s (p.map check)) y
  rw [← Expanded.uniqueDefinitionFormula_realize, ← Expanded.uniqueDefinitionFormula_realize]
  apply le_trans (b := (⨅ i : Fin (n + 2), (V (Algebra I)).eq
    ((DVec.cons y (.cons r (p.map check))).nth i.val i.isLt)
    ((DVec.cons y (.cons s (p.map check))).nth i.val i.isLt)) ⊓
    boolean_realize_bounded_formula (S := V (Algebra I))
      (.cons y (.cons r (p.map check))) (Expanded.uniqueDefinitionFormula φ) .nil)
  · apply inf_le_inf_right
    apply le_iInf; intro i
    refine Fin.cases bv_refl (fun j => ?_) i
    exact Fin.cases le_rfl (fun _ => bv_refl) j
  · exact boolean_realize_bounded_formula_congr (S := V (Algebra I)) inferInstance
      _ _ _ .nil

/-- Every locally definable name has a countable cover by actual unique
definitions whose describing reals have genuine names in one countable
coordinate factor. The prescribed old base is retained. -/
theorem exists_reading_cover (y : bSet (Algebra I)) {Γ : Algebra I}
    (hy : Γ ≤ definable y) (s₀ : Set I) (hs₀ : s₀.Countable) :
    ∃ (D : Set (DefinitionWitness I)), D.Countable ∧
      ∃ (T : Set I), T.Countable ∧ s₀ ⊆ T ∧
        ∃ (a : D → Algebra T) (b : D → ℕ → Algebra T),
          (⨆ d : D, coordinateHom T (a d)) = Γ ∧
          ∀ d : D, coordinateHom T (a d) ≤ Γ ∧
            coordinateHom T (a d) ≤ pureUniqueDefinitionValue d.val.2.2.2
              (.cons (homName (coordinateHom T) (realName (b d)))
                (d.val.2.2.1.map check)) y := by
  classical
  let f : DefinitionWitness I → Algebra I := fun d => Γ ⊓ d.value y
  obtain ⟨D, hDc, hD⟩ := exists_countable_iSup_eq (ccc I) f
  choose s hs hsupport using fun d : DefinitionWitness I => exists_countable_support (f d)
  choose t ht hbits using fun d : DefinitionWitness I => exists_countable_nameBits_support d.1
  let T : Set I := s₀ ∪ ⋃ d ∈ D, s d ∪ t d
  have hTc : T.Countable := hs₀.union (hDc.biUnion fun d _ => (hs d).union (ht d))
  have hsub (d : D) : s d.val ∪ t d.val ⊆ T := fun _ hi => Or.inr
    (Set.mem_iUnion.mpr ⟨d.val, Set.mem_iUnion.mpr ⟨d.property, hi⟩⟩)
  have hfs (d : D) : Supports T (f d.val).val :=
    (hsupport d.val).mono (Set.Subset.trans Set.subset_union_left (hsub d))
  have hrs (d : D) (n : ℕ) : Supports T (nameBits d.val.1 n).val :=
    (hbits d.val n).mono (Set.Subset.trans Set.subset_union_right (hsub d))
  let a : D → Algebra T := fun d => (coordinateFactorIso T).symm ⟨f d.val, hfs d⟩
  let b : D → ℕ → Algebra T := fun d n =>
    (coordinateFactorIso T).symm ⟨nameBits d.val.1 n, hrs d n⟩
  have ha (d : D) : coordinateHom T (a d) = f d.val := coordinateEmbed_factorIso_symm T _
  have hb (d : D) (n : ℕ) : coordinateHom T (b d n) = nameBits d.val.1 n :=
    coordinateEmbed_factorIso_symm T _
  have hreal (d : D) : homName (coordinateHom T) (realName (b d)) = realName (nameBits d.val.1) := by
    rw [homName_realName]
    congr 1
    funext n
    exact hb d n
  refine ⟨D, hDc, T, hTc, Set.subset_union_left, a, b, ?_, ?_⟩
  · simp only [ha]
    have hΓ : (⨆ d : DefinitionWitness I, f d) = Γ := by
      change (⨆ d : DefinitionWitness I, Γ ⊓ d.value y) = Γ
      calc
        _ = Γ ⊓ (⨆ d : DefinitionWitness I, d.value y) := (inf_iSup_eq _ _).symm
        _ = Γ ⊓ definable y := congrArg (Γ ⊓ ·) (definable_eq_witness_join y).symm
        _ = Γ := inf_eq_left.mpr hy
    exact (show (⨆ d : D, f d.val) = ⨆ d ∈ D, f d from iSup_subtype).trans (hD.trans hΓ)
  · intro d
    rw [ha]
    refine ⟨inf_le_left, ?_⟩
    rw [hreal]
    have hr : f d.val ≤ d.val.1 =ᴮ realName (nameBits d.val.1) :=
      eq_realName_of_subset_omega (inf_le_right.trans inf_le_left)
    exact (le_inf hr (inf_le_right.trans inf_le_right)).trans
      (uniqueDefinition_real_ext d.val.2.2.2 d.val.2.2.1 y _ _)

/-- The maximum principle is used at a single reference real. Hereditary
membership of the selected value follows from membership in the given codomain. -/
theorem exists_reference_witness (Y R : Carrier (Algebra I)) (x : bSet (Algebra I))
    {Γ : Algebra I}
    (ht : Γ ≤ ⨆ y : bSet (Algebra I), (y ∈ᴮ Y.val) ⊓ (bSet.pair x y ∈ᴮ R.val)) :
    ∃ y : Carrier (Algebra I), Γ ≤ y.val ∈ᴮ Y.val ∧ Γ ≤ bSet.pair x y.val ∈ᴮ R.val := by
  let P : bSet (Algebra I) → Algebra I := fun y =>
    (y ∈ᴮ Y.val) ⊓ (bSet.pair x y ∈ᴮ R.val)
  obtain ⟨y, hy⟩ := HereditaryBooleanModel.exists_max P
    (B_ext_inf B_ext_mem_left B_ext_pair_mem_right)
  have hm := HereditaryZFBase.exists_mem_eq Y
    (fun y => bSet.pair x y ∈ᴮ R.val) B_ext_pair_mem_right
  have hh : Γ ≤ P y.val := ht.trans_eq (hm.symm.trans hy)
  exact ⟨y, hh.trans inf_le_left, hh.trans inf_le_right⟩

/-- Concrete selection data at any reference coordinate generic, with a
countable factor containing its entire reference coordinate range. -/
theorem exists_reference_reading_cover (Y R : Carrier (Algebra I)) (e : ℕ ↪ I)
    (s₀ : Set I) (hs₀ : s₀.Countable) {Γ : Algebra I}
    (ht : Γ ≤ ⨅ x : bSet (Algebra I), imp (x ⊆ᴮ omega)
      (⨆ y : bSet (Algebra I), (y ∈ᴮ Y.val) ⊓ (bSet.pair x y ∈ᴮ R.val))) :
    ∃ y : Carrier (Algebra I), (Γ ≤ y.val ∈ᴮ Y.val) ∧
      (Γ ≤ bSet.pair (coordinateReal e) y.val ∈ᴮ R.val) ∧
      ∃ D : Set (DefinitionWitness I), D.Countable ∧
        ∃ T : Set I, T.Countable ∧ (s₀ ∪ Set.range e) ⊆ T ∧
          ∃ (a : D → Algebra T) (b : D → ℕ → Algebra T),
            (⨆ d : D, coordinateHom T (a d)) = Γ ∧
            ∀ d : D, coordinateHom T (a d) ≤ Γ ∧
              coordinateHom T (a d) ≤ pureUniqueDefinitionValue d.val.2.2.2
                (.cons (homName (coordinateHom T) (realName (b d)))
                  (d.val.2.2.1.map check)) y.val := by
  have htotal := (le_inf (ht.trans (iInf_le _ (coordinateReal e)))
    (le_top.trans (coordinateReal_subset_omega e))).trans bv_imp_elim
  obtain ⟨y, hy, hR⟩ := exists_reference_witness Y R (coordinateReal e) htotal
  refine ⟨y, hy, hR, ?_⟩
  exact exists_reading_cover y.val (le_top.trans (y.property.ge.trans (hereditary_le_definable y.val)))
    (s₀ ∪ Set.range e) (hs₀.union (Set.countable_range e))

end Scotts.Cohen.UniformizationSelection
end Mod_Scotts_Cohen_UniformizationSelection

section Mod_Scotts_Cohen_CountableCategoryBase
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! Discharging the auxiliary product presentation in the category reading
theorems. Any countable ambient coordinate base can be enlarged by one fresh
countable block; the resulting complement is an actual one-Cohen algebra. -/

namespace Scotts.Cohen

open Set bSet Fol Lattice Scotts.Forcing Scotts.Forcing.GroundStructure OpenReading
open scoped Flypitch

variable {I : Type} [Uncountable I]

theorem exists_countable_category_presentation (S : Set I) (hS : S.Countable) :
    ∃ (T : Set I) (_hT : T.Countable) (s : Set T),
      Nonempty (Algebra ℕ ≃o Algebra {i : T // i ∉ s}) ∧ S ⊆ T ∧
      ∀ σ : Algebra I ≃o Algebra I,
        (∀ a : Algebra s, σ (coordinateHom T (coordinateHom s a)) =
          coordinateHom T (coordinateHom s a)) →
        ∀ c : coordinateFactor S, σ c.val = c.val := by
  classical
  obtain ⟨e, he, _, _⟩ := exists_fresh_coordinateReal S hS
  let T := S ∪ Set.range e
  have hT : T.Countable := hS.union (Set.countable_range e)
  let s : Set T := Subtype.val ⁻¹' S
  let f : ℕ ↪ {i : T // i ∉ s} :=
    ⟨fun n => ⟨⟨e n, Or.inr ⟨n, rfl⟩⟩, he n⟩,
      fun n m h => e.injective (congrArg (fun i : {i : T // i ∉ s} => i.val.val) h)⟩
  let : Countable T := hT.to_subtype
  let : Infinite {i : T // i ∉ s} := Infinite.of_injective f f.injective
  let ρ : ℕ ≃ {i : T // i ∉ s} := Classical.choice inferInstance
  refine ⟨T, hT, s, ⟨cohenReindex ρ⟩, Set.subset_union_left, ?_⟩
  intro σ hσ c
  apply fixed_of_coordinateBits σ _ c.property
  intro i hi
  have h := hσ (coordinateBit (⟨⟨i, Or.inl hi⟩, hi⟩ : s))
  simpa only [coordinateHom_coordinateBit] using h

/-- Local decision now has only the actual countable support and covariance
premises; no separate choice of a product presentation remains. -/
theorem category_local_decision_of_support (S : Set I) (hS : S.Countable)
    (E : bSet (Algebra I) → Algebra I) (hE : B_ext E)
    (hcov : ∀ σ : Algebra I ≃o Algebra I,
      (∀ c : coordinateFactor S, σ c.val = c.val) → ∀ r, E (mapName σ r) = σ (E r)) :
    (categoryNullValue E)ᶜ ≤ ⨆ q : Condition ℕ,
      categoryNullValue (fun r => bitPattern (nameBits r) q ⊓ (E r)ᶜ) := by
  obtain ⟨T, hT, s, ⟨ρ⟩, _, hfix⟩ := exists_countable_category_presentation S hS
  obtain ⟨d, hd⟩ := exists_equivariant_category_reading T hT s ρ E hE
    (fun σ hσ => hcov σ (hfix σ hσ))
  exact category_local_decision_of_reading ((coordinateHom T).comp (coordinateHom s))
    T hT (fun a => coordinateProjection_preimage_supported T _) E hE d hd

theorem category_null_of_null_sections_of_support (S : Set I) (hS : S.Countable)
    (R : bSet (Algebra I) → bSet (Algebra I) → Algebra I)
    (hl : ∀ y, B_ext (fun x => R x y)) (hr : ∀ x, B_ext (R x))
    (hcov : ∀ σ : Algebra I ≃o Algebra I,
      (∀ c : coordinateFactor S, σ c.val = c.val) →
      ∀ x y, R (mapName σ x) (mapName σ y) = σ (R x y))
    (Δ : Algebra I)
    (hsections : ∀ x : bSet (Algebra I), (⊤ : Algebra I) ≤ x ⊆ᴮ omega →
      Δ ≤ categoryNullValue (R x)) :
    Δ ≤ categoryNullValue (pairPredicate R) := by
  obtain ⟨T, hT, s, ⟨ρ⟩, _, hfix⟩ := exists_countable_category_presentation S hS
  have hc : ∀ σ : Algebra I ≃o Algebra I,
      (∀ a : Algebra s, σ (coordinateHom T (coordinateHom s a)) =
        coordinateHom T (coordinateHom s a)) →
      ∀ z, pairPredicate R (mapName σ z) = σ (pairPredicate R z) := by
    intro σ hσ z
    unfold pairPredicate
    rw [realPairRow_covariance, realPairRow_covariance]
    exact hcov σ (hfix σ hσ) _ _
  obtain ⟨d, hd⟩ := exists_equivariant_category_reading T hT s ρ (pairPredicate R)
    (pairPredicate_ext R hl hr) hc
  exact category_null_of_null_sections ((coordinateHom T).comp (coordinateHom s))
    T hT (fun a => coordinateProjection_preimage_supported T _) R hl hr d hd Δ hsections

theorem ground_formula_category_local_decision_of_support
    (S : Set I) (hS : S.Countable)
    {n : ℕ} (φ : bounded_formula language (n + 1)) (w : DVec (bSet (Algebra I)) n)
    (hw : ∀ σ : Algebra I ≃o Algebra I,
      (∀ c : coordinateFactor S, σ c.val = c.val) →
      ∀ i : Fin n, (⊤ : Algebra I) ≤ mapName σ (w.nth i.val i.isLt) =ᴮ w.nth i.val i.isLt) :
    (categoryNullValue (fun r => realize φ (.cons r w)))ᶜ ≤ ⨆ q : Condition ℕ,
      categoryNullValue (fun r => bitPattern (nameBits r) q ⊓ (realize φ (.cons r w))ᶜ) :=
  category_local_decision_of_support S hS _ (realize_first_ext φ w)
    (fun σ hσ => ground_formula_predicate_covariance φ w σ (hw σ hσ))

end Scotts.Cohen
end Mod_Scotts_Cohen_CountableCategoryBase


