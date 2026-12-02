-- Prove2me | solution 1 for GlobalTheory.CuspNet.exists_firstMinimum_lower_bound_near_max
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T10:53:51.098847+00:00
-- url     : https://prove2.me/submissions/b3bdebb8-642e-4ee4-86c2-f402322d88c9

import Mathlib
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_74.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MaxBoundPf
import Definitions.hex_e6.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_SiegelSpaceAlgebraHolds
import Definitions.hex_c5.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_NormProdSignMulDetSubmatrixSubOneLe
import Definitions.hex_21.hex_65.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_SupLeOfBoundAtThickPoints
import Definitions.hex_dc.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsContinuousGramSchmidt
import Definitions.hex_d6.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_NormBcharMulNfacRmul
import Definitions.hex_75.hex_70.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsFirstMinimumLowerBoundNearMax
import Theorems.hex_0e.hex_9b.Thm_GlobalTheory_CuspNet_exists_transvection_level
import Theorems.hex_0f.hex_00.Thm_GlobalTheory_maj_complex_smul_normSq
import Theorems.hex_f0.hex_3c.Thm_P2M_ReciprocityTheory_ChartRestriction_G_FD_flowTermNormDecay_spread_nonneg__137f2fac9dd5
import Theorems.hex_8d.hex_4c.Thm_ReciprocityTheory_ChartRestriction_G_FD_Data_maj_pos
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
import Theorems.hex_d4.hex_9a.Thm_ReciprocityTheory_ChartRestriction_G_FD_maxBound_holds
import Theorems.hex_fb.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_hom_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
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
attribute [local simp] ReciprocityTheory.L2DbarEstimates.Y.fn_hom_zero



set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD Topology
open GlobalTheory
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
open GlobalTheory.CuspNet
namespace GlobalTheory.CuspNet
theorem _root_.solution {r : ℕ} (hr : 0 < r) (X : DataX E r) (la : Wt X.Ψ r) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ P ∈ X.SS la, ∀ z ∈ X.dom,
      (∀ x ∈ X.dom, X.pnorm la P x ≤ 2 * X.pnorm la P z) → 0 < X.pnorm la P z → ε ≤ X.la1 z := by
  obtain ⟨M, hM, hT⟩ := exists_transvection_level X la
  have hsp : 0 ≤ ∑ τ, X.spread la τ :=
    Finset.sum_nonneg fun τ _ => flowTermNormDecay.spread_nonneg' X.toData la τ
  set w : ℝ := 1 + ∑ τ, X.spread la τ with hw
  have hw0 : 0 < w := by linarith
  have hk0 := X.minWeight_pos
  have hNA : (0 : ℝ) < X.NA := by exact_mod_cast X.NA_pos
  have hep : 0 < epStar M (fdeg E) w X.k0 := by
    have hL : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hpi := Real.pi_pos
    exact lt_min one_pos (by positivity)
  refine ⟨Real.sqrt (X.k0 * epStar M (fdeg E) w X.k0 / (X.NA : ℝ) ^ 2), by positivity,
    fun P hP z hz hhalf hpos => ?_⟩
  have hmax := maxBound_holds r X la P M w hP hM (by linarith) hw0 hT z hz hhalf hpos
  have hc : ∀ τ : X.Ψ, X.c τ = X.k0 := fun τ => by
    simp only [Data.c]
    rw [X.ξ0_abs τ]
    ring
  refine Real.sqrt_le_sqrt (le_csInf ?_ ?_)
  · by_contra hne
    have hbot : ∀ v ∈ X.Λ, v = 0 := fun v hv => by
      by_contra hv0
      exact hne ⟨_, v, hv, hv0, rfl⟩
    have h1 : Submodule.span E (X.Λ : Set (Fin r → E)) = ⊥ := Submodule.span_eq_bot.2 hbot
    have h2 : (1 : Fin r → E) ∈ Submodule.span E (X.Λ : Set (Fin r → E)) := by
      rw [X.Λ_span]; exact Submodule.mem_top
    rw [h1, Submodule.mem_bot] at h2
    exact one_ne_zero (congrFun h2 ⟨0, hr⟩)
  · rintro _ ⟨v, hv, hv0, rfl⟩
    have hpos : ∀ τ : X.Ψ, 0 < X.maj z τ (Data.emb τ.1 v) := fun τ => by
      refine X.maj_pos hz τ fun h => hv0 ?_
      funext a
      have := congr_fun h a
      simpa [Data.emb] using this
    obtain ⟨τ, hτ⟩ := hmax ((X.NA : E) • v) (X.NA_sub v hv)
      (smul_ne_zero (Nat.cast_ne_zero.2 X.NA_pos.ne') hv0)
    have he : Data.emb τ.1 ((X.NA : E) • v) = (X.NA : ℂ) • Data.emb τ.1 v := by
      funext a
      simp [Data.emb]
    rw [he, maj_complex_smul_normSq, Complex.norm_natCast] at hτ
    calc X.k0 * epStar M (fdeg E) w X.k0 / (X.NA : ℝ) ^ 2
        ≤ X.c τ * X.maj z τ (Data.emb τ.1 v) := by
          rw [div_le_iff₀ (by positivity), hc]
          nlinarith
      _ ≤ ∑ τ, X.c τ * X.maj z τ (Data.emb τ.1 v) :=
          Finset.single_le_sum (f := fun τ : X.Ψ => X.c τ * X.maj z τ (Data.emb τ.1 v))
            (fun σ _ => by rw [hc]; exact (mul_pos hk0 (hpos σ)).le) (Finset.mem_univ τ)
end GlobalTheory.CuspNet
