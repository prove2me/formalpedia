-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.CovMap.Deg.det_ne_zero_of_local_inverse
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T09:35:30.111827+00:00
-- url     : https://prove2.me/submissions/de8e80e4-82d4-42ab-bba5-659d9293332c

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_15.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsImg
import Definitions.hex_4a.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PtsOverPt
import Definitions.hex_f1.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HolomorphicDegreeOneBiholomorphism
import Definitions.hex_e5.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_AssemblyBase
import Definitions.hex_29.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogResolutionCompatiblePullback
import Theorems.hex_af.hex_2e.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovMap_Deg_det_fderiv_ne_zero_of_factor
import Theorems.hex_c3.hex_d6.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovMap_Deg_affCoord_eq_of_orbit
import Theorems.hex_de.hex_9c.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovMap_Deg_analyticAt_affCoord
import Theorems.hex_24.hex_ef.Thm_GlobalTheory_CompanionTheory_Ar_PB_Cj_holoOn_comp
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_79.hex_78.Thm_GroundTheory_Automorphic_IsCongr_symm
import Theorems.hex_fd.hex_c2.Thm_GroundTheory_Automorphic_LocCongr_symm
import Theorems.hex_e4.hex_42.Thm_GroundTheory_Automorphic_SqNorm_symm
import Theorems.hex_cc.hex_b0.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_IsRep_lift_a77fb64b07a2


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
namespace GlobalTheory.CompanionTheory.Ar.PB.CovMap.Deg
theorem _root_.solution {P J : Ideal (MRing ι)} {P' J' : Ideal (MRing ι')} {D : ℕ}
    {X : Type} [TopologicalSpace X] {A : FinHolAtlas D X} (R : AnLogRes P J D) (R' : AnLogRes P' J' D)
    {π : R.X → X} {ρ : X → R.X} {h : R'.X → X}
    {Rel : ((Σ k, ι' k) → ℂ) → ((Σ k, ι k) → ℂ) → Prop}
    (hρ : HoloMap A R.A ρ) (hπρ : ∀ s, π (ρ s) = s) (hh : HoloMap R'.A A h)
    (hRelO : ∀ z z₁ w w₁, Rel z w → SameOrbit z₁ z → SameOrbit w₁ w → Rel z₁ w₁)
    (hgr : ∀ x x₀, π x₀ = h x → Rel (R'.lift x x) (R.lift x₀ x₀))
    (j : Fin R'.A.n) (c : Fin A.n) (t : Fin D → ℂ) (ht : t ∈ (R'.A.chart j).target)
    (hc : h ((R'.A.chart j).symm t) ∈ (A.chart c).source)
    (hzJ : R'.lift ((R'.A.chart j).symm t) ((R'.A.chart j).symm t) ∉ mcPts J')
    {V : Set ((Σ k, ι k) → ℂ)} {V' : Set ((Σ k, ι' k) → ℂ)} {f : ((Σ k, ι k) → ℂ) → (Σ k, ι' k) → ℂ}
    (hV : IsOpen V)
    (hwV : R.lift (ρ (h ((R'.A.chart j).symm t))) (ρ (h ((R'.A.chart j).symm t))) ∈ V)
    (hV' : IsOpen V') (hzV : R'.lift ((R'.A.chart j).symm t) ((R'.A.chart j).symm t) ∈ V')
    (hf : AnalyticOnNhd ℂ f V)
    (hrel : ∀ z'' ∈ V' ∩ mcPts P', ∀ w ∈ V ∩ mcPts P, Rel z'' w → SameOrbit (f w) z'') :
    LinearMap.det (fderiv ℂ (A.chart c ∘ h ∘ (R'.A.chart j).symm) t :
      (Fin D → ℂ) →ₗ[ℂ] (Fin D → ℂ)) ≠ 0 := by
  obtain ⟨x, hx⟩ : ∃ x, x = (R'.A.chart j).symm t := ⟨_, rfl⟩
  rw [← hx] at hc hzJ hwV hzV
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, x₀ = ρ (h x) := ⟨_, rfl⟩
  rw [← hx₀] at hwV
  have hxs : x ∈ (R'.A.chart j).source := hx ▸ (R'.A.chart j).map_target ht
  have hjt : R'.A.chart j x = t := by rw [hx]; exact (R'.A.chart j).right_inv ht
  obtain ⟨T, hT⟩ : ∃ T, T = A.chart c ∘ h ∘ (R'.A.chart j).symm := ⟨_, rfl⟩
  rw [← hT]
  have hTa : AnalyticAt ℂ T t := by
    rw [hT]; exact hh.2 j c t ⟨ht, by rw [Set.mem_preimage, Set.mem_preimage, ← hx]; exact hc⟩
  have hTval : T t = A.chart c (h x) := by rw [hT, hx]; rfl
  have hTs : (A.chart c).symm (T t) = h x := by rw [hTval]; exact (A.chart c).left_inv hc
  have hTtar : T t ∈ (A.chart c).target := by rw [hTval]; exact (A.chart c).map_source hc
  obtain ⟨E, hE⟩ : ∃ E : (Fin D → ℂ) → (Σ k, ι k) → ℂ,
      E = fun u => R.lift x₀ (ρ ((A.chart c).symm u)) := ⟨_, rfl⟩
  have hEa : AnalyticAt ℂ E (T t) := by
    refine analyticAt_pi_iff.2 fun q => ?_
    have h1 := Cj.holoOn_comp hρ (R.holo x₀ q)
    have h2 := h1 c (T t) ⟨hTtar, by
      rw [Set.mem_preimage, Set.mem_preimage, hTs, ← hx₀]; exact R.mem_U x₀⟩
    rw [hE]; exact h2
  have hEt : E (T t) = R.lift x₀ x₀ := by
    rw [hE]; show R.lift x₀ (ρ ((A.chart c).symm (T t))) = _
    rw [hTs, ← hx₀]
  have hzP : R'.lift x x ∈ mcPts P' := R'.mem x x (R'.mem_U x)
  have hwP : R.lift x₀ x₀ ∈ mcPts P := R.mem x₀ x₀ (R.mem_U x₀)
  have hπ₀ : π x₀ = h x := by rw [hx₀]; exact hπρ _
  have horb0 : SameOrbit (f (R.lift x₀ x₀)) (R'.lift x x) :=
    hrel _ ⟨hzV, hzP⟩ _ ⟨hwV, hwP⟩ (hgr x x₀ hπ₀)
  choose p hp using hzP.1
  have hfE : AnalyticAt ℂ (f ∘ E) (T t) := by
    have h1 : AnalyticAt ℂ f (E (T t)) := by rw [hEt]; exact hf _ hwV
    exact h1.comp hEa
  have hfp : ∀ k, (f ∘ E) (T t) ⟨k, p k⟩ ≠ 0 := fun k => by
    obtain ⟨a, ha, hfa⟩ := horb0
    show f (E (T t)) ⟨k, p k⟩ ≠ 0
    rw [hEt, hfa]
    exact mul_ne_zero (ha k) (hp k)
  have hQ := analyticAt_affCoord hfE p hfp
  obtain ⟨L, hLdef⟩ : ∃ L : (Fin D → ℂ) → (Σ k, ι' k) → ℂ,
      L = fun y => R'.lift x ((R'.A.chart j).symm y) := ⟨_, rfl⟩
  have hLa : AnalyticAt ℂ L t := by
    refine analyticAt_pi_iff.2 fun q => ?_
    have h2 := R'.holo x q j t ⟨ht, by
      rw [Set.mem_preimage, ← hx]; exact R'.mem_U x⟩
    rw [hLdef]; exact h2
  have hLt : L t = R'.lift x x := by rw [hLdef, hx]
  have hsc : ContinuousAt (R'.A.chart j).symm t := (R'.A.chart j).continuousAt_symm ht
  have hsx : (R'.A.chart j).symm t = x := hx.symm
  have hhc : ContinuousAt (fun y => h ((R'.A.chart j).symm y)) t :=
    hh.1.continuousAt.comp hsc
  have hρc : ContinuousAt (fun y => ρ (h ((R'.A.chart j).symm y))) t :=
    hρ.1.continuousAt.comp hhc
  have e1 : ∀ᶠ y in 𝓝 t, y ∈ (R'.A.chart j).target := (R'.A.chart j).open_target.mem_nhds ht
  have e2 : ∀ᶠ y in 𝓝 t, (R'.A.chart j).symm y ∈ R'.U x :=
    hsc.eventually_mem ((R'.isOpen_U x).mem_nhds (by rw [hsx]; exact R'.mem_U x))
  have e3 : ∀ᶠ y in 𝓝 t, L y ∈ V' :=
    hLa.continuousAt.eventually_mem (hV'.mem_nhds (by rw [hLt]; exact hzV))
  have e4 : ∀ᶠ y in 𝓝 t, h ((R'.A.chart j).symm y) ∈ (A.chart c).source :=
    hhc.eventually_mem ((A.chart c).open_source.mem_nhds (by rw [hsx]; exact hc))
  have e5 : ∀ᶠ y in 𝓝 t, ρ (h ((R'.A.chart j).symm y)) ∈ R.U x₀ :=
    hρc.eventually_mem ((R.isOpen_U x₀).mem_nhds (by rw [hsx, ← hx₀]; exact R.mem_U x₀))
  have e6 : ∀ᶠ y in 𝓝 t, E (T y) ∈ V := by
    have hcc : ContinuousAt (fun y => E (T y)) t :=
      ContinuousAt.comp (g := E) hEa.continuousAt hTa.continuousAt
    exact hcc.eventually_mem (hV.mem_nhds (by rw [hEt]; exact hwV))
  have hfac : (fun y => affCoord p (L y)) =ᶠ[𝓝 t]
      (fun u => affCoord p ((f ∘ E) u)) ∘ T := by
    filter_upwards [e2, e3, e4, e5, e6] with y h2 h3 h4 h5 h6
    obtain ⟨x', hx'⟩ : ∃ x', x' = (R'.A.chart j).symm y := ⟨_, rfl⟩
    rw [← hx'] at h2 h4 h5
    have hTy : (A.chart c).symm (T y) = h x' := by
      rw [hT]; show (A.chart c).symm (A.chart c (h ((R'.A.chart j).symm y))) = _
      rw [← hx']; exact (A.chart c).left_inv h4
    have hEy : E (T y) = R.lift x₀ (ρ (h x')) := by
      rw [hE]; show R.lift x₀ (ρ ((A.chart c).symm (T y))) = _
      rw [hTy]
    have hLy : L y = R'.lift x x' := by rw [hLdef, hx']
    rw [hLy] at h3
    have hg := hgr x' (ρ (h x')) (hπρ _)
    have o1 : SameOrbit (R'.lift x x') (R'.lift x' x') := R'.compat x x' x' ⟨h2, R'.mem_U x'⟩
    have o2 : SameOrbit (R.lift x₀ (ρ (h x'))) (R.lift (ρ (h x')) (ρ (h x'))) :=
      R.compat x₀ _ _ ⟨h5, R.mem_U _⟩
    have hr : Rel (R'.lift x x') (E (T y)) := by
      rw [hEy]; exact hRelO _ _ _ _ hg o1 o2
    have hso := hrel _ ⟨h3, R'.mem x x' h2⟩ _ ⟨h6, by rw [hEy]; exact R.mem x₀ _ h5⟩ hr
    show affCoord p (L y) = affCoord p (f (E (T y)))
    rw [hLy]
    exact (affCoord_eq_of_orbit hso p).symm
  have himm := R'.immersion x hzJ p hp j hxs
  rw [hjt] at himm
  have hker : (fderiv ℂ (fun y => affCoord p (L y)) t).ker = ⊥ := by
    rw [hLdef]; exact himm
  exact det_fderiv_ne_zero_of_factor hTa.differentiableAt hQ.differentiableAt hfac hker
end GlobalTheory.CompanionTheory.Ar.PB.CovMap.Deg
