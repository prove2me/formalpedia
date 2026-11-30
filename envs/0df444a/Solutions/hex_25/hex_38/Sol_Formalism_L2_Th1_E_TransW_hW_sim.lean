-- Prove2me | solution 1 for Formalism.L2.Th1.E.TransW.hW_sim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T11:56:15.654543+00:00
-- url     : https://prove2.me/submissions/e18e92cb-ed90-455b-bdb3-b2e526e6930e

import Definitions.hex_8f.hex_b6.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementW
import Definitions.hex_a5.hex_99.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_VIntegral
import Definitions.hex_07.hex_16.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_AnaSysW
import Definitions.hex_a6.hex_dc.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_TransW
import Theorems.hex_3d.hex_e5.Thm_Formalism_L2_Th1_E_TransW_norm_root
import Theorems.hex_eb.hex_7e.Thm_Formalism_L2_Th1_E_TransW_inW_const_mul
import Theorems.hex_da.hex_91.Thm_Formalism_ELL_FormalGroupPointsTorsion_key
import Theorems.hex_ed.hex_1e.Thm_Formalism_FG_FormalGroupCoefficients_key
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_08.hex_cd.Thm_Formalism_L2_Th1_A_IsDer_map_add
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_88.hex_29.Thm_Formalism_L2_Th1_A_IsDer_map_natCast
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_94.hex_ac.Thm_Formalism_L2_Th1_B_Jets_key
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
import Theorems.hex_48.hex_e5.Thm_Formalism_L2_Th1_F_LegendreModelEllipticTorsion_key
import Theorems.hex_92.hex_63.Thm_Formalism_L2_Th1_F_altEInt
import Theorems.hex_86.hex_18.Thm_Formalism_LT_InvIntP_key
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
open PowerSeries
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.E
open Formalism.L2.Th1.F (opU sgStar th0 taylor0)
open Formalism.L2.Th1.B (fExp)
open Formalism.L2.Th1.E.TransW
variable (l : ℕ) [Fact l.Prime] (L : PeriodPair) (ι : ℂ ≃+* ℂ_[l]) (W : WeierstrassCurve ℂ_[l])
variable {l L ι W}
variable (l L ι W)
namespace Formalism.L2.Th1.E.TransW
theorem _root_.solution (t₀ t : ℂ) (M : ℕ) (hM : 0 < M) (ht : (M : ℂ) * t ∈ L.lattice)
    (h0 : (M : ℂ) * t₀ ∈ L.lattice) (h0' : t₀ ∉ L.lattice) :
    Sim (hW l L ι W t₀ t) (C (ι (opU L t₀ (sgStar L) 0))⁻¹ * eW l L ι W (t + t₀)) := by
  obtain ⟨k, hk⟩ := Formalism.L2.Th1.F.altEInt L ((M : ℂ) * t) ((M : ℂ) * t₀) ht h0
  have hh : Formalism.L2.Th1.F.herm L ((M : ℂ) * t) ((M : ℂ) * t₀)
      = (((M : ℝ) ^ 2 : ℝ) : ℂ) * Formalism.L2.Th1.F.herm L t t₀ := by
    unfold Formalism.L2.Th1.F.herm
    simp only [map_mul, map_natCast]
    push_cast
    ring
  have halt : (M : ℝ) ^ 2 * Formalism.L2.Th1.F.altE L t t₀ = k := by
    rw [← hk]
    unfold Formalism.L2.Th1.F.altE
    rw [hh, Complex.im_ofReal_mul]
  have halt' : (M : ℂ) ^ 2 * (Formalism.L2.Th1.F.altE L t t₀ : ℂ) = (k : ℂ) := by
    exact_mod_cast halt
  have he : Complex.exp (-(Real.pi : ℂ) * Complex.I * (Formalism.L2.Th1.F.altE L t t₀ : ℂ)) ^ (2 * M ^ 2)
      = 1 := by
    rw [← Complex.exp_nat_mul]
    have h2 : ((2 * M ^ 2 : ℕ) : ℂ) * (-(Real.pi : ℂ) * Complex.I * (Formalism.L2.Th1.F.altE L t t₀ : ℂ))
        = ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast
      linear_combination (-2 * (Real.pi : ℂ) * Complex.I) * halt'
    rw [h2, Complex.exp_int_mul_two_pi_mul_I]
  have hc : ((Formalism.L2.Th1.F.altE L t t₀ : ℝ) : ℂ) * Complex.I
      = (Formalism.L2.Th1.F.herm L t t₀ - (starRingEnd ℂ) (Formalism.L2.Th1.F.herm L t t₀)) / 2 := by
    rw [Complex.sub_conj]
    unfold Formalism.L2.Th1.F.altE
    push_cast
    ring
  have hcj : (starRingEnd ℂ) (Formalism.L2.Th1.F.herm L t t₀) = Formalism.L2.Th1.F.herm L t₀ t := by
    simp only [Formalism.L2.Th1.F.herm, map_div₀, map_mul, Complex.conj_conj, Complex.conj_ofReal]
    ring
  have hop : opU L t (th0 L t₀) = fun z => (opU L t₀ (sgStar L) 0)⁻¹ *
      Complex.exp (-(Real.pi : ℂ) * Complex.I * (Formalism.L2.Th1.F.altE L t t₀ : ℂ)) *
      opU L (t + t₀) (sgStar L) z := by
    funext z
    have key : Complex.exp (-(Real.pi : ℂ) * Formalism.L2.Th1.F.herm L (z + t) t₀
          - (Real.pi : ℂ) * Formalism.L2.Th1.F.herm L t₀ t₀ / 2)
        * Complex.exp (-(Real.pi : ℂ) * Formalism.L2.Th1.F.herm L z t
          - (Real.pi : ℂ) * Formalism.L2.Th1.F.herm L t t / 2)
        = Complex.exp (-(Real.pi : ℂ) * Complex.I * (Formalism.L2.Th1.F.altE L t t₀ : ℂ))
          * Complex.exp (-(Real.pi : ℂ) * Formalism.L2.Th1.F.herm L z (t + t₀)
            - (Real.pi : ℂ) * Formalism.L2.Th1.F.herm L (t + t₀) (t + t₀) / 2) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      rw [show -(Real.pi : ℂ) * Complex.I * ((Formalism.L2.Th1.F.altE L t t₀ : ℝ) : ℂ)
          = -(Real.pi : ℂ) * (((Formalism.L2.Th1.F.altE L t t₀ : ℝ) : ℂ) * Complex.I) by ring, hc, hcj]
      simp only [Formalism.L2.Th1.F.herm, map_add]
      ring
    have hth : th0 L t₀ (z + t) = opU L t₀ (sgStar L) (z + t) * (opU L t₀ (sgStar L) 0)⁻¹ := by
      unfold th0
      exact div_eq_mul_inv _ _
    have hL : opU L t (th0 L t₀) z = th0 L t₀ (z + t) * Complex.exp (-(Real.pi : ℂ) *
        Formalism.L2.Th1.F.herm L z t - (Real.pi : ℂ) * Formalism.L2.Th1.F.herm L t t / 2) := rfl
    rw [hL, hth]
    generalize (opU L t₀ (sgStar L) 0)⁻¹ = D
    simp only [opU]
    rw [show z + t + t₀ = z + (t + t₀) by ring]
    linear_combination (D * sgStar L (z + (t + t₀))) * key
  refine ⟨ι (Complex.exp (-(Real.pi : ℂ) * Complex.I * (Formalism.L2.Th1.F.altE L t t₀ : ℂ))),
    norm_root (l := l) (ι := ι) (by positivity) he, ?_⟩
  unfold hW eW
  rw [hop, inW_const_mul]
  simp only [map_mul, map_inv₀]
  ring
end Formalism.L2.Th1.E.TransW
