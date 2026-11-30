-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.FD.SublatticeCoefficients.subCoeff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T23:39:10.439202+00:00
-- url     : https://prove2.me/submissions/6b8dd5f4-cb0f-44ce-9f6b-3fe716818d5f

import Definitions.hex_d8.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_M3bExpHolds
import Definitions.hex_ba.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_SublatticeCoefficients
import Theorems.hex_32.hex_a7.Thm_ReciprocityTheory_ChartRestriction_G_FD_SublatticeCoefficients_cube_orth
import Theorems.hex_40.hex_02.Thm_ReciprocityTheory_ChartRestriction_G_FD_SublatticeCoefficients_freq_of_basis
import Theorems.hex_49.hex_c5.Thm_P2M_ReciprocityTheory_ChartRestriction_G_FD_FrequencyIndexing__k_injective_ab739a144fb6
import Theorems.hex_b6.hex_f2.Thm_P2M_ReciprocityTheory_ChartRestriction_G_FD_FrequencyIndexing__k_spec_f7cb7fb69995
import Theorems.hex_b0.hex_08.Thm_P2M_ReciprocityTheory_ChartRestriction_G_FD_FrequencyIndexing_eq__k_307b28da5f4e
import Theorems.hex_f2.hex_d1.Thm_ReciprocityTheory_ChartRestriction_G_FD_FlowMeanContinuity_exists_basis
import Theorems.hex_19.hex_aa.Thm_ReciprocityTheory_ChartRestriction_G_FD_FlowMeanContinuity_fj_eq_fourCoeff
import Theorems.hex_1d.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_FD_TransvectionPeriodicity_flow_real_mem_dom
import Theorems.hex_53.hex_94.Thm_ReciprocityTheory_ChartRestriction_G_FD_TubeFourierExpansion_norm_exp_real_I
import Theorems.hex_12.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_TubeFourierExpansion_tube_expansion
import Theorems.hex_51.hex_34.Thm_ReciprocityTheory_ChartRestriction_G_FD_TubeSummability_Om_open_convex
import Theorems.hex_c5.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_FD_TubeSummability_hline_diff
import Theorems.hex_f2.hex_1c.Thm_ReciprocityTheory_ChartRestriction_G_FD_TubeSummability_hline_periodic
import Theorems.hex_1e.hex_56.Thm_ReciprocityTheory_ChartRestriction_G_FD_TubeSummability_zero_mem_Om
import Theorems.hex_fb.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_FD_m3bExp_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FD.SublatticeCoefficients
open NumberField Complex MeasureTheory ReciprocityTheory.L2DbarEstimates.Y ReciprocityTheory.ChartRestriction.G.FD
  ReciprocityTheory.ChartRestriction.G.FD.EmbeddingHermitianPairs ReciprocityTheory.ChartRestriction.G.FD.AdmissibleHermitianColumns ReciprocityTheory.ChartRestriction.G.FD.TransvectionPeriodicity
  ReciprocityTheory.ChartRestriction.G.FD.RealEmbeddingCharacters ReciprocityTheory.ChartRestriction.G.FD.FlowMeanContinuity ReciprocityTheory.ChartRestriction.G.FD.TubeSummability
  ReciprocityTheory.ChartRestriction.G.FD.TubeFourierExpansion ReciprocityTheory.ChartRestriction.G.FD.FrequencyIndexing
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace ReciprocityTheory.ChartRestriction.G.FD.SublatticeCoefficients
theorem _root_.solution {r : ℕ} (X : Data E r) (la : Wt X.Ψ r) (P : Frame X.Ψ r → ℂ)
    (hP : X.IsSec la P) (ξ : Fin r → E) (hξ : X.IsIso ξ) (x : Frame X.Ψ r) (hx : x ∈ X.dom)
    (ω : Fin (Fintype.card X.Ψ) → X.Ψ → ℝ) (hωp : ∀ j, ω j ∈ X.periods la)
    (hωi : LinearIndependent ℝ ω) (k : Fin (Fintype.card X.Ψ) → ℤ) (ν : X.Ψ → ℝ)
    (hk : ∀ j, (k j : ℝ) = 2 * ∑ τ, ν τ * ω j τ) :
    fourCoeff (fun t => P (X.flow ξ (fun τ => ∑ j, t j * (ω j τ : ℂ)) x)) 0 k = X.fj la ξ ν P x := by
  classical
  obtain ⟨hξΛ, hξh, hξ0⟩ := hξ
  obtain ⟨β, hβ⟩ := exists_basis X la
  have hβp : ∀ j, β j ∈ X.periods la := fun j => by
    have : β j ∈ Submodule.span ℤ (Set.range β) := Submodule.subset_span ⟨j, rfl⟩
    rw [hβ] at this; exact this
  set a : (Fin (Fintype.card X.Ψ) → ℤ) → ℂ := fun k' => X.fj la ξ (νk β k') P x with ha

  obtain ⟨hΩo, hΩc⟩ := Om_open_convex (ξ := ξ) (⇑β) hx
  have h0 : (0 : Fin (Fintype.card X.Ψ) → ℝ) ∈ Om X ξ x β := zero_mem_Om (⇑β) hξh hx
  have h0t : (0 : Fin (Fintype.card X.Ψ) → ℂ) ∈ tube (Fintype.card X.Ψ) (Om X ξ x β) := by
    show (fun j => ((0 : Fin (Fintype.card X.Ψ) → ℂ) j).im) ∈ Om X ξ x β
    convert h0 using 1
    funext j
    simp
  obtain ⟨hsumβ, -⟩ := tube_expansion _ _ hΩo hΩc h0 (hline_diff X la P ξ x β hP hξh hx)
    (hline_periodic X la P ξ x β hP hξΛ hξh hx hβp) 0 h0t
  have hak : ∀ k', a k' = fourCoeff (hline X P ξ x β) 0 k' := fun k' =>
    fj_eq_fourCoeff X la P hP ⟨hξΛ, hξh, hξ0⟩ hx β hβ (νk β k') k' (νk_spec β k')
  have hsa : Summable (fun k' => ‖a k'‖) := hsumβ.congr fun k' => by
    rw [hak k']; simp

  choose mZ hmZ using fun (k' : Fin (Fintype.card X.Ψ) → ℤ) j =>
    freq_of_basis X la β hβ (νk β k') k' (νk_spec β k') (ω j) (hωp j)

  set sR : (Fin (Fintype.card X.Ψ) → ℝ) → X.Ψ → ℝ := fun t τ => ∑ j, t j * ω j τ with hsR
  have hexp : ∀ t : Fin (Fintype.card X.Ψ) → ℝ, HasSum
      ((fun ν' : X.Ψ → ℝ => X.fj la ξ ν' P x *
        cexp (4 * Real.pi * I * ∑ τ, (ν' τ : ℂ) * ((sR t τ : ℝ) : ℂ))) ∘ νk β)
      (P (X.flow ξ (fun τ => ((sR t τ : ℝ) : ℂ)) x)) := by
    intro t
    have hdom := flow_real_mem_dom X hξh (sR t) x hx
    have hH := m3bExp_holds r X la P hP ξ ⟨hξΛ, hξh, hξ0⟩ x hx _ hdom
    refine (Function.Injective.hasSum_iff (νk_injective β) ?_).mpr hH
    intro ν' hν'
    have hnf : ¬ ∀ p ∈ X.periods la, ∃ z : ℤ, 2 * ∑ τ, ν' τ * p τ = z := by
      intro hfreq
      apply hν'
      choose k0 hk0 using fun j => hfreq (β j) (hβp j)
      exact ⟨k0, (eq_νk β ν' k0 hk0).symm⟩
    rw [Data.fj, if_neg hnf, zero_mul]

  set F : (Fin (Fintype.card X.Ψ) → ℤ) → (Fin (Fintype.card X.Ψ) → ℝ) → ℂ := fun k' t =>
    a k' * cexp (2 * Real.pi * I * ∑ j, ((mZ k' j - k j : ℤ) : ℂ) * (t j : ℂ)) with hF
  have hexpF : ∀ k' t, ((fun ν' : X.Ψ → ℝ => X.fj la ξ ν' P x *
      cexp (4 * Real.pi * I * ∑ τ, (ν' τ : ℂ) * ((sR t τ : ℝ) : ℂ))) ∘ νk β) k' *
      cexp (-2 * Real.pi * I * ∑ j, (k j : ℂ) * ((t j : ℂ) + ((0 : Fin (Fintype.card X.Ψ) → ℝ) j : ℂ) * I)) =
      F k' t := by
    intro k' t
    simp only [Function.comp_apply, hF, ha, Pi.zero_apply, Complex.ofReal_zero, zero_mul, add_zero]
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    have hpair : ∀ j, ∑ τ, ((νk β k' τ : ℝ) : ℂ) * (ω j τ : ℂ) = (mZ k' j : ℂ) / 2 := by
      intro j
      have h2 : ((2 * ∑ τ, νk β k' τ * ω j τ : ℝ) : ℂ) = (mZ k' j : ℂ) := by rw [hmZ k' j]; simp
      push_cast at h2
      linear_combination h2 / 2
    have hsum : ∑ τ, ((νk β k' τ : ℝ) : ℂ) * ((sR t τ : ℝ) : ℂ) =
        (∑ j, (mZ k' j : ℂ) * (t j : ℂ)) / 2 := by
      simp only [hsR]
      push_cast
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      calc ∑ τ, ((νk β k' τ : ℝ) : ℂ) * ((t j : ℂ) * (ω j τ : ℂ))
          = (t j : ℂ) * ∑ τ, ((νk β k' τ : ℝ) : ℂ) * (ω j τ : ℂ) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun τ _ => by ring
        _ = (mZ k' j : ℂ) * (t j : ℂ) / 2 := by rw [hpair j]; ring
    rw [hsum]
    push_cast
    simp only [sub_mul, Finset.sum_sub_distrib]
    ring
  have hint : ∀ t ∈ Set.univ.pi (fun _ : Fin (Fintype.card X.Ψ) => Set.Ioc (0 : ℝ) 1),
      (fun t => P (X.flow ξ (fun τ => ∑ j, t j * (ω j τ : ℂ)) x))
        (fun j => (t j : ℂ) + ((0 : Fin (Fintype.card X.Ψ) → ℝ) j : ℂ) * I) *
      cexp (-2 * Real.pi * I *
        ∑ j, (k j : ℂ) * ((t j : ℂ) + ((0 : Fin (Fintype.card X.Ψ) → ℝ) j : ℂ) * I)) =
      ∑' k', F k' t := by
    intro t _
    have harg : X.flow ξ (fun τ => ∑ j, ((t j : ℂ) + ((0 : Fin (Fintype.card X.Ψ) → ℝ) j : ℂ) * I) *
        (ω j τ : ℂ)) x = X.flow ξ (fun τ => ((sR t τ : ℝ) : ℂ)) x := by
      congr 1
      funext τ
      simp [hsR]
    dsimp only
    rw [harg, ← (hexp t).tsum_eq, ← tsum_mul_right]
    exact tsum_congr fun k' => hexpF k' t
  unfold fourCoeff
  rw [setIntegral_congr_fun (MeasurableSet.univ_pi fun _ => measurableSet_Ioc) hint]
  have hnormF : ∀ k' t, ‖F k' t‖ = ‖a k'‖ := by
    intro k' t
    simp only [hF, norm_mul]
    rw [show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring,
      norm_exp_real_I (2 * Real.pi) (fun j => mZ k' j - k j) t, mul_one]
  have hvol : volume (Set.univ.pi fun _ : Fin (Fintype.card X.Ψ) => Set.Ioc (0 : ℝ) 1) = 1 := by
    rw [Real.volume_pi_Ioc]; simp
  have hFint : ∀ k', IntegrableOn (F k') (Set.univ.pi fun _ => Set.Ioc (0 : ℝ) 1) := by
    intro k'
    refine Measure.integrableOn_of_bounded (M := ‖a k'‖) (by rw [hvol]; exact ENNReal.one_ne_top)
      ?_ (Filter.Eventually.of_forall fun t => (hnormF k' t).le)
    refine Continuous.aestronglyMeasurable ?_
    simp only [hF]
    fun_prop
  have hFsum : Summable fun k' => ∫ t in Set.univ.pi (fun _ => Set.Ioc (0 : ℝ) 1), ‖F k' t‖ := by
    refine hsa.congr fun k' => ?_
    simp_rw [hnormF]
    rw [setIntegral_const, measureReal_def, hvol]; simp
  rw [← integral_tsum_of_summable_integral_norm hFint hFsum]
  have hcoef : ∀ k', ∫ t in Set.univ.pi (fun _ => Set.Ioc (0 : ℝ) 1), F k' t =
      a k' * (if (fun j => mZ k' j - k j) = 0 then 1 else 0) := by
    intro k'
    simp only [hF]
    rw [integral_const_mul]
    rw [cube_orth (fun j => mZ k' j - k j)]
  simp_rw [hcoef]
  have hcard : Fintype.card (Fin (Fintype.card X.Ψ)) = Module.finrank ℝ (X.Ψ → ℝ) := by
    simp [Module.finrank_fintype_fun_eq_card]
  have hΨ : Nonempty X.Ψ := by
    obtain ⟨τ0⟩ : Nonempty (E →+* ℂ) := inferInstance
    by_cases h : τ0 ∈ X.Ψ
    · exact ⟨⟨τ0, h⟩⟩
    · exact ⟨⟨_, by_contra fun hc => h ((X.cmType τ0).mpr hc)⟩⟩
  have : Nonempty (Fin (Fintype.card X.Ψ)) := Fin.pos_iff_nonempty.mp Fintype.card_pos
  set ωB := basisOfLinearIndependentOfCardEqFinrank hωi hcard with hωBdef
  have hωB : ∀ j, ωB j = ω j := fun j => by simp [hωBdef]
  have hsame : ∀ k', (fun j => mZ k' j - k j) = 0 → νk β k' = ν := by
    intro k' h
    have hm : ∀ j, mZ k' j = k j := fun j => by
      have := congrFun h j; simp only [Pi.zero_apply] at this; omega
    have e1 : νk β k' = νk ωB k := eq_νk ωB (νk β k') k (fun j => by
      rw [hωB, hmZ k' j, hm j])
    have e2 : ν = νk ωB k := eq_νk ωB ν k (fun j => by rw [hωB]; exact (hk j).symm)
    rw [e1, ← e2]
  by_cases hfreq : ∀ p ∈ X.periods la, ∃ z : ℤ, 2 * ∑ τ, ν τ * p τ = z
  · choose k0 hk0 using fun j => hfreq (β j) (hβp j)
    have hν0 : ν = νk β k0 := eq_νk β ν k0 hk0
    have huniq : ∀ k', (fun j => mZ k' j - k j) = 0 → k' = k0 := fun k' h =>
      νk_injective β (by rw [hsame k' h, hν0])
    have hk0z : (fun j => mZ k0 j - k j) = 0 := by
      funext j
      have h1 : (mZ k0 j : ℝ) = k j := by rw [← hmZ k0 j, ← hν0, hk j]
      have h2 : mZ k0 j = k j := by exact_mod_cast h1
      simp only [Pi.zero_apply]
      omega
    rw [tsum_eq_single k0 (fun k' hk' => by rw [if_neg (fun h => hk' (huniq k' h)), mul_zero]),
      if_pos hk0z, mul_one, ha]
    show X.fj la ξ (νk β k0) P x = _
    rw [← hν0]
  · have hz : X.fj la ξ ν P x = 0 := by rw [Data.fj, if_neg hfreq]
    rw [hz]
    have hterm : ∀ k', a k' * (if (fun j => mZ k' j - k j) = 0 then (1 : ℂ) else 0) = 0 := by
      intro k'
      rw [if_neg, mul_zero]
      intro h
      apply hfreq
      rw [← hsame k' h]
      exact freq_of_basis X la β hβ (νk β k') k' (νk_spec β k')
    simp only [hterm, tsum_zero]
end ReciprocityTheory.ChartRestriction.G.FD.SublatticeCoefficients
