-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Xf.XiOneP.alg_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T22:31:29.557394+00:00
-- url     : https://prove2.me/submissions/a35b4e11-f772-4b7b-8c56-8549844443f2

import Definitions.hex_8a.hex_3c.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_NegOneZpowEqOfParity
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_08.hex_5b.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PIopNorm
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_02.hex_3f.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_CloseUnitNorms_TestVectorMemSchwartzBruhat
import Theorems.hex_fd.hex_f1.Thm_Formalism_L2_PairingIndexBounds_Xf_XiOneP_lamC_phi_zero_eq
import Theorems.hex_d5.hex_59.Thm_Formalism_L2_PairingIndexBounds_Xf_XiOneP_conj_conj
import Theorems.hex_28.hex_42.Thm_Formalism_L2_PairingIndexBounds_Xf_XiOneP_tr_int
import Theorems.hex_8f.hex_87.Thm_Formalism_L2_PairingIndexBounds_Xf_XiOneP_conj_O
import Theorems.hex_f3.hex_b1.Thm_Formalism_L2_PairingIndexBounds_Xf_XiOneP_norm_Lp_le_one
import Theorems.hex_34.hex_ca.Thm_Formalism_L2_PairingIndexBounds_Xf_XiOneP_lemT
import Theorems.hex_4f.hex_81.Thm_Formalism_L2_PairingIndexBounds_Xf_XiOneP_oE_mul
import Theorems.hex_50.hex_b4.Thm_Formalism_L2_PairingIndexBounds_Xf_XiOneP_oE_sub
import Theorems.hex_23.hex_e2.Thm_Formalism_L2_PairingIndexBounds_Xf_XiOneP_oE_one
import Theorems.hex_15.hex_77.Thm_Formalism_L2_PairingIndexBounds_Xf_XiOneP_norm_one_sub_le
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_f5.hex_7f.Thm_Formalism_HC_HostRaw_conj_conj
import Theorems.hex_e0.hex_50.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_CU_conj_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Xf Formalism.L2.PairingIndexBounds.Xf.XiOneP
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta
variable (D : D7)
variable {p : ℕ} [hp : Fact p.Prime]
variable (D : D7) {p : ℕ} [hp : Fact p.Prime] (lam : Qbar →+* ℂ_[p])
namespace Formalism.L2.PairingIndexBounds.Xf.XiOneP
theorem _root_.solution (ε : 𝓞 D.host.K) (n : ℕ) (hId : IsIdem D lam (2 * n + 2) ε) (μ : 𝓞 D.host.K) :
    ∃ (c0 : ℤ) (w : 𝓞 D.host.K),
      oE D ε * D.host.conj (oE D μ) = (c0 : D.host.E) * oE D ε + (p : D.host.E) ^ n * oE D w := by
  obtain ⟨h1, h2⟩ := hId
  rw [lamC_phi_zero_eq] at h1 h2
  change ‖Lp D lam (oE D ε) - 1‖ ≤ _ at h1
  change ‖Lp D lam (D.host.conj (oE D ε))‖ ≤ _ at h2
  have hε1 := norm_Lp_le_one D lam ε
  obtain ⟨ε', hε'⟩ := conj_O D ε
  have hε'1 : ‖Lp D lam (D.host.conj (oE D ε))‖ ≤ 1 := hε' ▸ norm_Lp_le_one D lam ε'
  have hkm : n ≤ 2 * n + 2 := by omega
  have hpos : (0 : ℝ) ≤ (p : ℝ) ^ (-((2 * n + 2 : ℕ) : ℤ)) := by positivity

  obtain ⟨u1, hu1⟩ := lemT D lam (ε * (1 - ε)) hkm (by
      rw [oE_mul, oE_sub, oE_one, map_mul, map_sub, map_one, norm_mul, norm_sub_rev]
      calc _ ≤ 1 * (p : ℝ) ^ (-((2 * n + 2 : ℕ) : ℤ)) := mul_le_mul hε1 h1 (norm_nonneg _) zero_le_one
        _ = _ := one_mul _)
    (by
      rw [oE_mul, oE_sub, oE_one, map_mul, map_sub, map_one, map_mul, map_sub, map_one, norm_mul]
      calc _ ≤ (p : ℝ) ^ (-((2 * n + 2 : ℕ) : ℤ)) * 1 :=
            mul_le_mul h2 (norm_one_sub_le hε'1) (norm_nonneg _) hpos
        _ = _ := mul_one _)

  obtain ⟨u2, hu2⟩ := lemT D lam (ε * ε') hkm (by
      rw [oE_mul, hε', map_mul, norm_mul]
      calc _ ≤ 1 * (p : ℝ) ^ (-((2 * n + 2 : ℕ) : ℤ)) := mul_le_mul hε1 h2 (norm_nonneg _) zero_le_one
        _ = _ := one_mul _)
    (by
      rw [oE_mul, hε', map_mul, conj_conj, map_mul, norm_mul]
      calc _ ≤ (p : ℝ) ^ (-((2 * n + 2 : ℕ) : ℤ)) * 1 := mul_le_mul h2 hε1 (norm_nonneg _) hpos
        _ = _ := mul_one _)
  obtain ⟨μ', hμ'⟩ := conj_O D μ
  obtain ⟨c0, hc0⟩ := tr_int D (ε * μ')
  rw [oE_mul, hμ', map_mul, conj_conj] at hc0
  rw [oE_mul, oE_sub, oE_one] at hu1
  rw [oE_mul, hε'] at hu2
  refine ⟨c0, u1 * μ' - u2 * μ, ?_⟩
  rw [oE_sub, oE_mul, oE_mul, hμ']
  linear_combination (oE D ε) * hc0 + (D.host.conj (oE D μ)) * hu1 - (oE D μ) * hu2
end Formalism.L2.PairingIndexBounds.Xf.XiOneP
