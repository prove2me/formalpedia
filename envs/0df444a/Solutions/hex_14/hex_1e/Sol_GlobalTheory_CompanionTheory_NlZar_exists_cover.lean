-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NlZar.exists_cover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T09:05:19.358769+00:00
-- url     : https://prove2.me/submissions/88f2b669-8f56-4157-96e7-8f1d1dd0b0ea

import Mathlib
import Definitions.hex_2c.hex_e9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_Coords
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_9e.hex_46.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_ZariskiCocycleRefinement
import Definitions.hex_ee.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CrystallineSiteZariskiCoveredByAtlas
import Definitions.hex_4e.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InOpenOfThickeningMorphism
import Definitions.hex_51.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechRefinementCohomologyBijective
import Theorems.hex_35.hex_3f.Thm_GlobalTheory_CompanionTheory_GrpMain_Res_congr
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NlZar
namespace GlobalTheory.CompanionTheory.NlZar
theorem _root_.solution {A : Type} [CommRing A] {X : Scheme.{0}} (y : Spec (CommRingCat.of A) ⟶ X) (𝒱 : Set X.Opens)
    (h : ∀ x, ∃ V ∈ 𝒱, y x ∈ V) :
    ∃ (m : ℕ) (s : Fin m → A), Ideal.span (Set.range s) = ⊤ ∧ ∀ k, ∃ V ∈ 𝒱, ∀ (A' : Type) [CommRing A'] (g : A →+* A'),
      IsUnit (g (s k)) → ⊤ ≤ (Spec.map (CommRingCat.ofHom g) ≫ y) ⁻¹ᵁ V := by
  have h1 : ∀ x : PrimeSpectrum A, ∃ (V : X.Opens) (c : A), V ∈ 𝒱 ∧ x ∈ PrimeSpectrum.basicOpen c ∧
      ∀ z : PrimeSpectrum A, z ∈ PrimeSpectrum.basicOpen c → y z ∈ V := by
    intro x
    obtain ⟨V, hV, hx⟩ := h x
    let U : Set (PrimeSpectrum A) := (y ⁻¹ᵁ V).1
    have hU : IsOpen U := (y ⁻¹ᵁ V).2
    have hxU : x ∈ U := hx
    obtain ⟨_, ⟨c, rfl⟩, hc, hsub⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hxU hU
    exact ⟨V, c, hV, hc, fun z hz => hsub hz⟩
  choose V c hV hx hsub using h1
  have hspan : Ideal.span (Set.range c) = ⊤ := by
    by_contra hne
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
    have := hx ⟨M, hM.isPrime⟩
    exact this (hle (Ideal.subset_span ⟨_, rfl⟩))
  obtain ⟨s', hs', hs⟩ := (Ideal.span_eq_top_iff_finite _).1 hspan
  refine ⟨s'.card, fun k => (s'.equivFin.symm k).1, ?_, fun k => ?_⟩
  · rw [← hs]
    congr 1
    ext a
    constructor
    · rintro ⟨k, rfl⟩
      exact (s'.equivFin.symm k).2
    · intro ha
      exact ⟨s'.equivFin ⟨a, ha⟩, by simp⟩
  · obtain ⟨x, hxk⟩ := hs' (s'.equivFin.symm k).2
    refine ⟨V x, hV x, fun A' _ g hu z _ => ?_⟩
    refine hsub x (PrimeSpectrum.comap g z) ?_
    rw [hxk]
    intro hmem
    exact z.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem hu)
end GlobalTheory.CompanionTheory.NlZar
