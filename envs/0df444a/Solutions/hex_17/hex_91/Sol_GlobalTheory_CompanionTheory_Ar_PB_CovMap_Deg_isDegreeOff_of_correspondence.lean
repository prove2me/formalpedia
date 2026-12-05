-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.CovMap.Deg.isDegreeOff_of_correspondence
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:03:01.794865+00:00
-- url     : https://prove2.me/submissions/988986f7-d0a5-4228-a4ba-5eedabe39c88

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_15.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsImg
import Definitions.hex_4a.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PtsOverPt
import Definitions.hex_f1.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HolomorphicDegreeOneBiholomorphism
import Definitions.hex_e5.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_AssemblyBase
import Definitions.hex_29.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogResolutionCompatiblePullback
import Theorems.hex_ce.hex_c8.Thm_GlobalTheory_CompanionTheory_Ar_PB_Cj_exists_holoMap_inverse_of_degree_one
import Theorems.hex_65.hex_ca.Thm_GlobalTheory_CompanionTheory_Ar_PB_Cj_sameOrbit_refl
import Theorems.hex_6b.hex_9b.Thm_GlobalTheory_CompanionTheory_Ar_PB_Cj_sameOrbit_symm
import Theorems.hex_bb.hex_74.Thm_GlobalTheory_CompanionTheory_Ar_PB_Cj_sameOrbit_trans
import Theorems.hex_0d.hex_bc.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovMap_Deg_det_ne_zero_of_local_inverse
import Theorems.hex_75.hex_95.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovMap_Deg_isAnalyticSubset_preimage
import Theorems.hex_ad.hex_b7.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResNullForm_interior_eq_empty_c580e5b84dfb
import Theorems.hex_37.hex_7c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResNullForm_isAnalyticSubset_e25a8fd657e2
import Theorems.hex_d3.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_NonvanishingDense_full_2bef73e25aa8

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.CovMap GlobalTheory.CompanionTheory.Ar.PB.CovMap.Deg
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {K' : Type} [Fintype K'] {ι' : K' → Type} [∀ k, Fintype (ι' k)]
theorem solution : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (K' : Type) [Fintype K'] (ι' : K' → Type) [∀ k, Fintype (ι' k)] (P J : Ideal (MRing ι)) (P' J' : Ideal (MRing ι')) (D : ℕ) (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] (A : FinHolAtlas D X) (R : AnLogRes P J D) (π : R.X → X) (R' : AnLogRes P' J' D) (h : R'.X → X) (Rel : ((Σ k, ι' k) → ℂ) → ((Σ k, ι k) → ℂ) → Prop) (G : MRing ι) (G₂ : MRing ι') (aG : K → ℕ) (aG₂ : K' → ℕ) (e : ℕ), J = ⊤ → IsArithVar P (D + 1) → IsArithVar P' (D + 1) → HoloMap R.A A π → IsDegreeOff A R.A π 1 ∅ → HoloMap R'.A A h → IsMultiHomog G aG → G ∉ P → IsMultiHomog G₂ aG₂ → G₂ ∉ P' → (∀ z z₁ w w₁, Rel z w → SameOrbit z₁ z → SameOrbit w₁ w → Rel z₁ w₁) → (∀ x x₀, π x₀ = h x → Rel (R'.lift x x) (R.lift x₀ x₀)) → (∀ x x₀, Rel (R'.lift x x) (R.lift x₀ x₀) → π x₀ = h x) → (∀ w ∈ mcPts P, eval w (map (Int.castRingHom ℂ) G) ≠ 0 → {O | ∃ z ∈ mcPts P', O = {z'' | SameOrbit z'' z} ∧ Rel z w}.ncard = e) → (∀ z ∈ mcPts P', z ∈ mcPts J' → ∀ w ∈ mcPts P, Rel z w → eval w (map (Int.castRingHom ℂ) G) = 0) → (∀ z ∈ mcPts P', ∀ w ∈ mcPts P, Rel z w → eval w (map (Int.castRingHom ℂ) G) = 0 → eval z (map (Int.castRingHom ℂ) G₂) = 0) → (∀ z ∈ mcPts P', ∀ w₀ ∈ mcPts P, Rel z w₀ → eval w₀ (map (Int.castRingHom ℂ) G) ≠ 0 → ∃ (V : Set ((Σ k, ι k) → ℂ)) (V' : Set ((Σ k, ι' k) → ℂ)) (f : ((Σ k, ι k) → ℂ) → (Σ k, ι' k) → ℂ), IsOpen V ∧ w₀ ∈ V ∧ IsOpen V' ∧ z ∈ V' ∧ AnalyticOnNhd ℂ f V ∧ ∀ z'' ∈ V' ∩ mcPts P', ∀ w ∈ V ∩ mcPts P, Rel z'' w → SameOrbit (f w) z'') → IsDegreeOff A R'.A h e (π '' {x | eval (R.lift x x) (map (Int.castRingHom ℂ) G) = 0}) := by
  intro K _ ι _ K' _ ι' _ P J P' J' D X _ _ _ A R π R' h Rel G G₂ aG aG₂ e _ hP hP' hπ hπ1 hh hG hGP hG₂
    hG₂P hRelO hgr hgr' hcount hJ' hG₂z hinv
  obtain ⟨ρ, hρπ, hπρ, hρ⟩ := Cj.exists_holoMap_inverse_of_degree_one A R.A π hπ hπ1
  obtain ⟨S, hS⟩ : ∃ S : Set R.X, S = {x | eval (R.lift x x) (map (Int.castRingHom ℂ) G) = 0} := ⟨_, rfl⟩
  rw [← hS]
  have hbr : π '' S = ρ ⁻¹' S := by
    ext s
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [Set.mem_preimage, hρπ]; exact hx
    · intro hs
      exact ⟨ρ s, hs, hπρ s⟩
  rw [hbr]
  have hSa : R.A.IsAnalyticSubset S := by
    rw [hS]; exact HilbertSamuel.AnResNullForm.isAnalyticSubset R.toAnRes hG
  have hSi : interior S = ∅ := by
    rw [hS]
    exact HilbertSamuel.AnResNullForm.interior_eq_empty HilbertSamuel.NonvanishingDense.full R.toAnRes hP hG hGP
  have hS₂i : interior {x | eval (R'.lift x x) (map (Int.castRingHom ℂ) G₂) = 0} = ∅ :=
    HilbertSamuel.AnResNullForm.interior_eq_empty HilbertSamuel.NonvanishingDense.full R'.toAnRes hP' hG₂ hG₂P
  have hbA : A.IsAnalyticSubset (ρ ⁻¹' S) := isAnalyticSubset_preimage hρ hSa
  refine ⟨hbA, ?_, isAnalyticSubset_preimage hh hbA, ?_, ?_, ?_⟩
  · let Eq : X ≃ₜ R.X :=
      { toFun := ρ, invFun := π, left_inv := hπρ, right_inv := hρπ,
        continuous_toFun := hρ.1, continuous_invFun := hπ.1 }
    have h1 : Eq ⁻¹' interior S = interior (Eq ⁻¹' S) := Eq.preimage_interior S
    have h2 : interior (ρ ⁻¹' S) = Eq ⁻¹' interior S := h1.symm
    rw [h2, hSi, Set.preimage_empty]
  · refine Set.eq_empty_of_subset_empty ?_
    rw [← hS₂i]
    refine interior_mono fun x hx => ?_
    have hxS : ρ (h x) ∈ S := hx
    rw [hS] at hxS
    exact hG₂z _ (R'.mem x x (R'.mem_U x)) _ (R.mem _ _ (R.mem_U _)) (hgr x _ (hπρ _)) hxS
  · intro s hs
    obtain ⟨x₀, hx₀⟩ : ∃ x₀, x₀ = ρ s := ⟨_, rfl⟩
    have hπs : π x₀ = s := by rw [hx₀]; exact hπρ s
    have hGw : eval (R.lift x₀ x₀) (map (Int.castRingHom ℂ) G) ≠ 0 := by
      intro h0
      apply hs
      show ρ s ∈ S
      rw [← hx₀, hS]
      exact h0
    have hwP : R.lift x₀ x₀ ∈ mcPts P := R.mem x₀ x₀ (R.mem_U x₀)
    have hc := hcount _ hwP hGw
    have himg : {O | ∃ z ∈ mcPts P', O = {z'' | SameOrbit z'' z} ∧ Rel z (R.lift x₀ x₀)} =
        (fun x => {z'' | SameOrbit z'' (R'.lift x x)}) '' (h ⁻¹' {s}) := by
      ext O
      constructor
      · rintro ⟨z, hz, rfl, hr⟩
        have hzJ : z ∉ mcPts J' := fun hzJ => hGw (hJ' z hz hzJ _ hwP hr)
        obtain ⟨x, hx⟩ := R'.surj z hz hzJ
        refine ⟨x, ?_, ?_⟩
        · have h1 := hgr' x x₀ (hRelO _ _ _ _ hr hx (Cj.sameOrbit_refl _))
          show h x = s
          rw [← h1, hπs]
        · ext z''
          exact ⟨fun h1 => Cj.sameOrbit_trans h1 hx, fun h1 => Cj.sameOrbit_trans h1 (Cj.sameOrbit_symm hx)⟩
      · rintro ⟨x, hx, rfl⟩
        have hxs : h x = s := hx
        exact ⟨R'.lift x x, R'.mem x x (R'.mem_U x), rfl, hgr x x₀ (by rw [hπs, hxs])⟩
    rw [himg] at hc
    rw [← hc]
    refine (Set.ncard_image_of_injOn ?_).symm
    intro x hx x' _ hxx
    have hxs : h x = s := hx
    have hxJ : R'.lift x x ∉ mcPts J' := fun hzJ =>
      hGw (hJ' _ (R'.mem x x (R'.mem_U x)) hzJ _ hwP (hgr x x₀ (by rw [hπs, hxs])))
    have hmem : R'.lift x x ∈ {z'' | SameOrbit z'' (R'.lift x' x')} := by
      have h1 : R'.lift x x ∈ {z'' | SameOrbit z'' (R'.lift x x)} := Cj.sameOrbit_refl _
      exact (Set.ext_iff.1 hxx _).1 h1
    exact R'.inj x x' hxJ hmem
  · intro j c y hy hyn hc
    have hyS : ρ (h ((R'.A.chart j).symm y)) ∉ S := hyn
    rw [hS] at hyS
    have hGw : eval (R.lift (ρ (h ((R'.A.chart j).symm y))) (ρ (h ((R'.A.chart j).symm y))))
        (map (Int.castRingHom ℂ) G) ≠ 0 := hyS
    have hzP := R'.mem _ _ (R'.mem_U ((R'.A.chart j).symm y))
    have hwP := R.mem _ _ (R.mem_U (ρ (h ((R'.A.chart j).symm y))))
    have hr := hgr ((R'.A.chart j).symm y) (ρ (h ((R'.A.chart j).symm y))) (hπρ _)
    have hzJ : R'.lift ((R'.A.chart j).symm y) ((R'.A.chart j).symm y) ∉ mcPts J' :=
      fun hzJ => hGw (hJ' _ hzP hzJ _ hwP hr)
    obtain ⟨V, V', f, hV, hwV, hV', hzV, hf, hrel⟩ := hinv _ hzP _ hwP hr hGw
    exact det_ne_zero_of_local_inverse R R' hρ hπρ hh hRelO hgr j c y hy hc hzJ hV hwV hV' hzV hf hrel
