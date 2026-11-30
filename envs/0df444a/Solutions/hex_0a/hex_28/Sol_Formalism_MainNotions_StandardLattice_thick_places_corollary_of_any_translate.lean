-- Prove2me | solution 1 for Formalism.MainNotions.StandardLattice.thick_places_corollary_of_any_translate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T23:32:00.446868+00:00
-- url     : https://prove2.me/submissions/0f5a14eb-54b0-4fdd-b45e-648949510def

import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_e4.hex_03.Def_Formalism_GL3MeanSquares_GenusMassVolumeResults
import Definitions.hex_31.hex_8f.Def_Formalism_GL3MeanSquares_GlobalBoundRefinementResults
import Definitions.hex_87.hex_76.Def_Formalism_HermitianLattices_FinalMass
import Definitions.hex_62.hex_ea.Def_Formalism_GL3MeanSquares_FinalB
import Definitions.hex_1d.hex_42.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_InclusionInjective
import Definitions.hex_ce.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Spaces
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Theorems.hex_0b.hex_8d.Thm_Formalism_MainNotions_StandardLattice_three_le_level_of_section_B
import Theorems.hex_87.hex_12.Thm_Formalism_MainNotions_StandardLattice_dual_degree_pos
import Theorems.hex_22.hex_f1.Thm_Formalism_MainNotions_StandardLattice_dual_degree_word_pos
import Theorems.hex_0a.hex_59.Thm_Formalism_MainNotions_StandardLattice_one_le_scale_length
import Theorems.hex_d7.hex_b2.Thm_Formalism_MainNotions_StandardLattice_lower_bound_antitone_const
import Theorems.hex_f0.hex_05.Thm_Formalism_BasicNotions_Ranks_k_ge
import Theorems.hex_45.hex_e9.Thm_Formalism_HermitianLattices_GenusMassVolumes_mass_corollary
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.StandardLattice
open NumberField Formalism.BasicNotions Finset
namespace Formalism.MainNotions.StandardLattice
theorem _root_.solution (D : D7) (sc : Scale) (C0 C5 C : ℝ) (h5 : Conclusion5 D sc C0 C5) (hC : C5 + 1 ≤ C) (hC1 : 1 ≤ C)
    (hmk : 0 < massI D D.R.k) : TorusPairsWithVariant D sc C0 C := by
  intro Δ w hB Γ hΓ u hT1 hT2
  have hg := three_le_level_of_section_B D sc C0 Δ w hB
  have hD := dual_degree_pos D hg
  have hd := dual_degree_word_pos D hg hmk u
  have hk := D.R.k_ge
  have hf : 1 ≤ D.R.f := by
    have : 0 < D.R.f := by unfold Ranks.f Ranks.n; positivity
    omega
  have hfk : 2 * D.R.f ≤ 2 ^ D.R.k := by
    have h1 : D.R.f ≤ D.R.k := D.R.f_le_k
    have h2 : D.R.k - 1 < 2 ^ (D.R.k - 1) := Nat.lt_two_pow_self
    have h3 : 2 ^ D.R.k = 2 * 2 ^ (D.R.k - 1) := by
      rw [← pow_succ']; congr 1; omega
    omega
  have hfR : (0 : ℝ) < D.R.f := by exact_mod_cast hf
  have hkR : (0 : ℝ) < D.R.k := by exact_mod_cast (by omega : 0 < D.R.k)
  have hX : Real.exp (logXuD D u) ^ (D.R.f * D.R.k) = DstarD D / duStarU D u := by
    rw [← Real.exp_nat_mul]
    unfold logXuD logXu
    push_cast
    rw [show (D.R.f : ℝ) * D.R.k * (1 / ((D.R.f : ℝ) * D.R.k) * Real.log (DstarD D / duStarU D u)) =
      Real.log (DstarD D / duStarU D u) by field_simp]
    exact Real.exp_log (div_pos hD hd)
  obtain ⟨l1, l2⟩ := h5 Δ w hB u
  have hT : (2 : ℝ) ≤ ((D.mem u).A.T : ℝ) := by exact_mod_cast (D.mem u).A.T_prime.two_le
  obtain ⟨c1, c2, c3, c4⟩ := Formalism.HermitianLattices.GenusMassVolumes.mass_corollary D.R.f D.R.k ((D.mem u).A.T : ℝ) (Real.exp (logXuD D u)) Γ
    (DstarD D) (duStarU D u) _ (lowB D sc C5 w) (C5 * D.R.m * sc.L) hf (by omega) hfk hT (Real.exp_pos _) hΓ hD hd hX
    hT1 hT2 rfl (by rw [Real.log_exp]; exact l1) (by rw [Real.log_exp]; exact l2)
  have hL := one_le_scale_length sc
  have hm : (2 : ℝ) ≤ D.R.m := by exact_mod_cast D.R.two_le_m
  have hlog2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have hΓ0 : 0 < Γ := by linarith
  have eΓ : Γ ^ (-(2 : ℝ)) = (Γ⁻¹) ^ 2 := by
    rw [Real.rpow_neg hΓ0.le, Real.rpow_two, inv_pow]
  refine ⟨?_, ?_, ?_⟩
  · rw [eΓ]
    have hY : 0 < DstarD D * (Γ⁻¹) ^ 2 := by positivity
    have b1 : 1 / 2 ≤ duStarU D u * (((D.mem u).A.T : ℝ) ^ D.R.k - 1) ^ D.R.f / (DstarD D * (Γ⁻¹) ^ 2) := by
      rw [le_div_iff₀ hY]; linarith
    have b2 : duStarU D u * (((D.mem u).A.T : ℝ) ^ D.R.k - 1) ^ D.R.f / (DstarD D * (Γ⁻¹) ^ 2) ≤ Real.exp 1 := by
      rw [div_le_iff₀ hY]; exact c2
    rw [abs_le]
    constructor
    · have := Real.log_le_log (by norm_num) b1
      rw [one_div, Real.log_inv] at this
      linarith
    · have := Real.log_le_log (by linarith) b2
      rw [Real.log_exp] at this
      linarith
  · have : (1 : ℝ) ≤ (D.R.m : ℝ) * sc.L := by nlinarith
    have h2 : (C5 + 1) * ((D.R.m : ℝ) * sc.L) ≤ C * ((D.R.m : ℝ) * sc.L) :=
      mul_le_mul_of_nonneg_right hC (by linarith)
    nlinarith
  · have := lower_bound_antitone_const D sc C5 C w (by linarith)
    linarith
end Formalism.MainNotions.StandardLattice
