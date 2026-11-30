-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.PlaceWeightSmooth.exists_smooth_sep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:15:16.341985+00:00
-- url     : https://prove2.me/submissions/6ac2d00a-d0c3-4458-a74d-ff1f2dd50df5

import Mathlib
import Definitions.hex_bf.hex_6c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsPowSubMemSpanOfIsUnitModOfIsAlgClosed
import Definitions.hex_6d.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_RationalSections_ThmISt
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_06.hex_15.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexPointConjugateStatement
import Definitions.hex_2b.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexPointExistsUniqueEmbeddingStatement
import Definitions.hex_b8.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsPlaceWeightConjInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Flat
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo Topology Filter Set
open scoped Manifold
namespace PlaceWeightSmooth
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {Ω : Type} [Field Ω] {F : Type} [Field F] [NumberField F]
private theorem exists_smooth_sep_lemma {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {s t : Set E} (hs : IsClosed s) (ht : IsClosed t) (hd : Disjoint s t) :
    ∃ f : E → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f ∧ (∀ᶠ x in 𝓝ˢ s, f x = 1) ∧
      ∀ᶠ x in 𝓝ˢ t, f x = 0 := by
  obtain ⟨U, hU, hsU, hUt⟩ := normal_exists_closure_subset hs ht.isOpen_compl hd.subset_compl_right
  obtain ⟨W, hW, htW, hWU⟩ := normal_exists_closure_subset ht (isClosed_closure (s := U)).isOpen_compl
    (fun x hx hxU => hUt hxU hx)
  obtain ⟨g1, hg1s, hg1, hg1r⟩ := (isClosed_closure (s := W)).isOpen_compl.exists_contDiff_support_eq (n := ⊤)
  obtain ⟨g2, hg2s, hg2, hg2r⟩ := (isClosed_closure (s := U)).isOpen_compl.exists_contDiff_support_eq (n := ⊤)
  have hnn1 : ∀ x, 0 ≤ g1 x := fun x => (hg1r ⟨x, rfl⟩).1
  have hnn2 : ∀ x, 0 ≤ g2 x := fun x => (hg2r ⟨x, rfl⟩).1
  have hpos : ∀ x, g1 x + g2 x ≠ 0 := by
    intro x
    by_cases hx : x ∈ closure U
    · have h1 : x ∈ Function.support g1 := by
        rw [hg1s]
        exact fun hxW => hWU hxW hx
      exact (add_pos_of_pos_of_nonneg (lt_of_le_of_ne (hnn1 x) (Ne.symm h1)) (hnn2 x)).ne'
    · have h2 : x ∈ Function.support g2 := by
        rw [hg2s]
        exact hx
      exact (add_pos_of_nonneg_of_pos (hnn1 x) (lt_of_le_of_ne (hnn2 x) (Ne.symm h2))).ne'
  refine ⟨fun x => g1 x / (g1 x + g2 x), hg1.div (hg1.add hg2) hpos, ?_, ?_⟩
  · filter_upwards [hU.mem_nhdsSet.mpr hsU] with x hx
    have h2 : g2 x = 0 := by
      by_contra h
      have h' : x ∈ Function.support g2 := h
      rw [hg2s] at h'
      exact h' (subset_closure hx)
    have h1 : x ∈ Function.support g1 := by
      rw [hg1s]
      exact fun hxW => hWU hxW (subset_closure hx)
    rw [h2, add_zero, div_self h1]
  · filter_upwards [hW.mem_nhdsSet.mpr htW] with x hx
    have h1 : g1 x = 0 := by
      by_contra h
      have h' : x ∈ Function.support g1 := h
      rw [hg1s] at h'
      exact h' (subset_closure hx)
    rw [h1, zero_div]
end PlaceWeightSmooth
end GlobalTheory.CompanionTheory.Ar.Flat
end
end

set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo Topology Filter Set
open scoped Manifold
open GlobalTheory.CompanionTheory.Ar.Flat.PlaceWeightSmooth
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {Ω : Type} [Field Ω] {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.CompanionTheory.Ar.Flat.PlaceWeightSmooth
theorem _root_.solution {A E : Type} [Finite A] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (S : A → Set E) (hS : ∀ a, IsClosed (S a))
    (hd : ∀ a b, a ≠ b → Disjoint (S a) (S b)) (t : A → ℝ) :
    ∃ v : E → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) v ∧ ∀ a, ∀ᶠ x in 𝓝ˢ (S a), v x = t a := by
  classical
  have := Fintype.ofFinite A
  let T : A → Set E := fun a => ⋃ b ∈ {b | b ≠ a}, S b
  have hT : ∀ a, IsClosed (T a) := fun a =>
    (Set.toFinite {b | b ≠ a}).isClosed_biUnion fun b _ => hS b
  have hdis : ∀ a, Disjoint (S a) (T a) := by
    intro a
    rw [Set.disjoint_left]
    intro x hxa hx
    obtain ⟨b, hb, hxb⟩ := Set.mem_iUnion₂.mp hx
    exact Set.disjoint_left.mp (hd b a hb) hxb hxa
  choose f hf hf1 hf0 using fun a => exists_smooth_sep_lemma (hS a) (hT a) (hdis a)
  refine ⟨fun x => ∑ b, t b * f b x, ?_, fun a => ?_⟩
  · exact ContDiff.sum fun b _ => contDiff_const.mul (hf b)
  · have h : ∀ᶠ x in 𝓝ˢ (S a), ∀ b, f b x = if b = a then 1 else 0 := by
      rw [Filter.eventually_all]
      intro b
      by_cases hb : b = a
      · subst hb
        simpa using hf1 b
      · have hsub : S a ⊆ T b := fun x hx => Set.mem_iUnion₂.mpr ⟨a, Ne.symm hb, hx⟩
        simpa [hb] using (hf0 b).filter_mono (nhdsSet_mono hsub)
    filter_upwards [h] with x hx
    simp [hx]
end GlobalTheory.CompanionTheory.Ar.Flat.PlaceWeightSmooth
