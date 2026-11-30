-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.cn_prob
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:38:48.497418+00:00
-- url     : https://prove2.me/submissions/3c31e753-e5c8-4495-ac0e-8a9f0d321ebf

import Definitions.hex_3b.hex_19.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CnOneLtRd
import Definitions.hex_f0.hex_b2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CndRefine
import Definitions.hex_c0.hex_f4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CnTwoPowMul
import Theorems.hex_ff.hex_cb.Thm_Formalism_MainNotions_LeviCoordinates_cn_two_pow_mul
import Theorems.hex_04.hex_e5.Thm_Formalism_MainNotions_LeviCoordinates_cn_two_qq
import Theorems.hex_bd.hex_6f.Thm_Formalism_HermitianLatticeCounting_Final_S7_probINonzero
import Theorems.hex_01.hex_7e.Thm_Formalism_MainNotions_BridgeLemma_CData_qq_spec
import Theorems.hex_a9.hex_fc.Thm_Formalism_MainNotions_BridgeLemma_CData_vol_eq
import Theorems.hex_97.hex_c0.Thm_Formalism_MainNotions_BridgeLemma_one_le_autInst_f
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc
import Theorems.hex_94.hex_84.Thm_Formalism_MainNotions_LeviCoordinates_CSize_compl_Mod_le
import Theorems.hex_09.hex_dd.Thm_Formalism_MainNotions_LeviCoordinates_CSize_measurableSet_Mod
import Theorems.hex_c8.hex_3d.Thm_Formalism_MainNotions_LeviCoordinates_cn_kappa_le
import Theorems.hex_ee.hex_31.Thm_Formalism_MainNotions_LeviCoordinates_cn_sum_types_le
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution : ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ Cv Cres : ℝ, 1 ≤ Cv → ∃ n₁ : ℕ, ∀ (X : CData) (S : CSize X) (n₀ : ℕ) (A C₁ : ℝ),
    n₁ ≤ X.I.n → X.HypB n₀ A → cn_tauS X C₁ ≤ 1 / 2 → X.FinVol → S.Strata → S.Density → S.KappaVol Cv →
    cn_ResBound X Cres → X.ProbMod c₂ (S.Mod C₁) := by
  obtain ⟨c₂, hc₂, n₂, hP⟩ := Formalism.HermitianLatticeCounting.Final.S7.probINonzero (1 / 8) (by norm_num)
  refine ⟨c₂, hc₂, fun Cv Cres hCv => ?_⟩
  obtain ⟨n₁, hκ⟩ := cn_kappa_le Cv Cres hCv
  refine ⟨max (max n₁ n₂) 5, fun X S n₀ A C₁ hn hX hts hV hS hD hK hR => ?_⟩
  have hn1 : n₁ ≤ X.I.n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn2 : n₂ ≤ X.I.n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn5 : 5 ≤ X.I.n := le_trans (le_max_right _ _) hn
  obtain ⟨-, hq2⟩ := X.qq_spec hX
  set E : ℝ := Real.exp (-(c₂ * (X.I.n : ℝ) * (X.I.f : ℝ) * Real.log (X.I.n : ℝ))) with hE
  set vol : ℝ := X.I.vol X.μf X.fund with hvol
  have hvol0 : 0 ≤ vol := ENNReal.toReal_nonneg
  have hle : X.μ (S.Mod C₁)ᶜ ≤ ENNReal.ofReal (vol * E) := by
    refine le_trans (S.compl_Mod_le hS hD hts (cn_two_qq X hX hn5)) ?_
    refine le_trans (cn_sum_types_le X.qq _ (ENNReal.ofReal (vol * E / 2 ^ X.qq)) fun J hJ c => ?_) (cn_two_pow_mul _).le
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hJ
    refine ENNReal.ofReal_le_ofReal ?_
    have a1 := hκ X S n₀ A hn1 hX hK hR J c h1 h2
    have a2 := hP X.I.n X.qq J X.I.f hn2 hq2 h1 (one_le_autInst_f X.I)
    have a3 : S.kap J c ≤ E / 2 ^ X.qq := by
      rw [le_div_iff₀ (by positivity)]
      calc S.kap J c * 2 ^ X.qq ≤ Real.exp (-(1 / 8 * (J : ℝ) * (X.I.n : ℝ) * (X.I.f : ℝ) * Real.log (X.I.n : ℝ))) * 2 ^ X.qq := by
            gcongr
        _ = 2 ^ X.qq * Real.exp (-(1 / 8 * (J : ℝ) * (X.I.n : ℝ) * (X.I.f : ℝ) * Real.log (X.I.n : ℝ))) := mul_comm _ _
        _ ≤ E := a2
    calc vol * S.kap J c ≤ vol * (E / 2 ^ X.qq) := mul_le_mul_of_nonneg_left a3 hvol0
      _ = vol * E / 2 ^ X.qq := by ring
  have : IsFiniteMeasure X.μ := ⟨by
    unfold CData.μ
    rw [Measure.restrict_apply_univ]
    exact lt_top_iff_ne_top.2 hV⟩
  have hadd := measureReal_add_measureReal_compl (μ := X.μ) (S.measurableSet_Mod hS C₁)
  have hc : X.μ.real (S.Mod C₁)ᶜ ≤ vol * E :=
    ENNReal.toReal_le_of_le_ofReal (mul_nonneg hvol0 (Real.exp_pos _).le) hle
  unfold CData.ProbMod
  rw [← hE, ← hvol]
  have hv : vol = X.μ.real Set.univ := X.vol_eq
  nlinarith
end Formalism.MainNotions.LeviCoordinates
