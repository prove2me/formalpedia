-- Prove2me | solution 1 for GlobalTheory.ArcFlow.re_nonneg_of_trace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T23:02:32.165787+00:00
-- url     : https://prove2.me/submissions/6e10adc9-e371-425f-a1b7-21d986e91a49

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_0e.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsIntegralDiscrMulOfTraceInt
import Definitions.hex_1a.hex_c5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_HermitianTraceFormVanishing
import Definitions.hex_61.hex_86.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_EqZeroOfTraceLattice
import Theorems.hex_21.hex_73.Thm_GlobalTheory_ArcFlow_map_cc
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero



set_option autoImplicit false
open NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing GlobalTheory.ArcQ
open GlobalTheory GlobalTheory.ArcFlow
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.ArcFlow
theorem _root_.solution (s : E)
    (h : ∀ a : 𝓞 E, 0 ≤ Algebra.trace ℚ E (s * (a : E) * cc (a : E))) (τ : E →+* ℂ) : 0 ≤ (τ s).re := by
  classical
  by_contra hneg
  push Not at hneg
  obtain ⟨u, hu⟩ := NumberField.Units.dirichletUnitTheorem.exists_unit E (InfinitePlace.mk τ)
  have hlt : ∀ w : InfinitePlace E, w ≠ InfinitePlace.mk τ → w ((u : 𝓞 E) : E) < 1 := fun w hw =>
    (Real.log_neg_iff (NumberField.Units.pos_at_place u w)).1 (hu w hw)
  have hge : 1 ≤ InfinitePlace.mk τ ((u : 𝓞 E) : E) :=
    InfinitePlace.one_le_of_lt_one (a := (u : 𝓞 E)) u.ne_zero (fun z hz => hlt z hz)
  have htr : ∀ n : ℕ, 0 ≤ ∑ φ : E →+* ℂ, (φ s).re * (InfinitePlace.mk φ ((u : 𝓞 E) : E) ^ 2) ^ n := by
    intro n
    have h1 := h ((u : 𝓞 E) ^ n)
    have h2 := trace_eq_sum_embeddings ℂ (K := ℚ) (L := E)
      (x := s * (((u : 𝓞 E) ^ n : 𝓞 E) : E) * cc (((u : 𝓞 E) ^ n : 𝓞 E) : E))
    rw [← Fintype.sum_equiv (RingHom.equivRatAlgHom E ℂ)
      (fun φ : E →+* ℂ => φ (s * (((u : 𝓞 E) ^ n : 𝓞 E) : E) * cc (((u : 𝓞 E) ^ n : 𝓞 E) : E))) _
      (fun _ => rfl)] at h2
    have h3 := congrArg Complex.re h2
    rw [Complex.re_sum] at h3
    have h4 : (0 : ℝ) ≤ (algebraMap ℚ ℂ (Algebra.trace ℚ E
      (s * (((u : 𝓞 E) ^ n : 𝓞 E) : E) * cc (((u : 𝓞 E) ^ n : 𝓞 E) : E)))).re := by
      rw [eq_ratCast, Complex.ratCast_re]; exact_mod_cast h1
    rw [h3] at h4
    refine h4.trans_eq (Finset.sum_congr rfl fun φ _ => ?_)
    rw [map_mul, map_mul, map_cc, mul_assoc, Complex.mul_conj, Complex.re_mul_ofReal, Complex.normSq_eq_norm_sq,
      InfinitePlace.apply]
    push_cast
    rw [map_pow, norm_pow, ← pow_mul, ← pow_mul, mul_comm n 2]
  let g : (E →+* ℂ) → ℕ → ℝ := fun φ n => if InfinitePlace.mk φ = InfinitePlace.mk τ then
    (if φ = τ then (τ s).re else |(φ s).re| * 0) else (φ s).re * (InfinitePlace.mk φ ((u : 𝓞 E) : E) ^ 2) ^ n
  have hle : ∀ n φ, (φ s).re * (InfinitePlace.mk φ ((u : 𝓞 E) : E) ^ 2) ^ n ≤ g φ n := by
    intro n φ
    simp only [g]
    split_ifs with h1 h2
    · subst h2
      have : 1 ≤ (InfinitePlace.mk φ ((u : 𝓞 E) : E) ^ 2) ^ n := one_le_pow₀ (one_le_pow₀ hge)
      nlinarith
    · have hre : (φ s).re = (τ s).re := by
        rcases InfinitePlace.mk_eq_iff.1 h1 with h | h
        · rw [h]
        · rw [← h]; simp
      rw [hre, mul_zero]
      exact mul_nonpos_of_nonpos_of_nonneg hneg.le (by positivity)
    · exact le_rfl
  have hlim : Filter.Tendsto (fun n => ∑ φ, g φ n) Filter.atTop
      (nhds (∑ φ : E →+* ℂ, if φ = τ then (τ s).re else 0)) := by
    refine tendsto_finset_sum _ fun φ _ => ?_
    simp only [g]
    by_cases h1 : InfinitePlace.mk φ = InfinitePlace.mk τ
    · simp only [if_pos h1, mul_zero]; exact tendsto_const_nhds
    · have h2 : φ ≠ τ := fun h => h1 (by rw [h])
      simp only [if_neg h1, if_neg h2]
      have h3 := hlt _ h1
      have h4 := apply_nonneg (InfinitePlace.mk φ) ((u : 𝓞 E) : E)
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := InfinitePlace.mk φ ((u : 𝓞 E) : E) ^ 2)
        (by positivity) (by nlinarith)).const_mul (φ s).re
      simpa using this
  have := ge_of_tendsto' hlim fun n => (htr n).trans (Finset.sum_le_sum fun φ _ => hle n φ)
  simp at this
  linarith
end GlobalTheory.ArcFlow
