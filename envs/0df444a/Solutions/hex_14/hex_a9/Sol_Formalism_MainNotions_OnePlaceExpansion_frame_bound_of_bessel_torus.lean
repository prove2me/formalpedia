-- Prove2me | solution 1 for Formalism.MainNotions.OnePlaceExpansion.frame_bound_of_bessel_torus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T18:02:23.089618+00:00
-- url     : https://prove2.me/submissions/ae85a55e-481f-48ea-ad36-cdb0b8fb0dea

import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_84.hex_2c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BigCellDensity
import Definitions.hex_f0.hex_62.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrameBlockSums
import Definitions.hex_09.hex_08.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceExpansion
import Theorems.hex_37.hex_27.Thm_Formalism_MainNotions_BesselShellMomentBounds_hsNormSq_smul
import Theorems.hex_41.hex_df.Thm_Formalism_MainNotions_BigCellDensity_hsNormSq_smul
import Theorems.hex_61.hex_05.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_GPoint_ptTr
import Theorems.hex_7c.hex_de.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_J_trD
import Theorems.hex_d9.hex_08.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_Tz_smul
import Theorems.hex_1a.hex_90.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_alphaPt_pos
import Theorems.hex_20.hex_b7.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_bigCell_cj
import Theorems.hex_61.hex_89.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_card_rootPat_le
import Theorems.hex_47.hex_42.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_deltaN_pos
import Theorems.hex_67.hex_f5.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_frames_ineqs
import Theorems.hex_48.hex_74.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_hsNormSq_smul
import Theorems.hex_9b.hex_49.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_isSection_tr
import Theorems.hex_98.hex_e4.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_jNorm2_tr
import Theorems.hex_37.hex_23.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_jacBig_eq
import Theorems.hex_10.hex_de.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_jacBig_pos
import Theorems.hex_b6.hex_74.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_orbSq_trDat
import Theorems.hex_74.hex_0c.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_ptWeight_ptTr
import Theorems.hex_b4.hex_bf.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_ratio_inv_le_frameFactor
import Theorems.hex_8d.hex_d8.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_ratio_le_frameFactor
import Theorems.hex_50.hex_03.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_secTr_sBig
import Theorems.hex_54.hex_e8.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_wBig_eq_Wbig
import Theorems.hex_08.hex_69.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_wBig_pos
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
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
open Formalism Formalism.MainNotions Formalism.MainNotions.OnePlaceExpansion
open MeasureTheory Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.MainNotions.BesselShellMomentBounds
open Formalism.MainNotions.FrameBoundFromBesselTorus Formalism.MainNotions.OnePlaceEstimates
namespace Formalism.MainNotions.OnePlaceExpansion
theorem _root_.solution (D : D7) (Cgf Cf : ℝ) (hCf : 2 ≤ Cf) (hOB : OneBesselTor D Cgf) :
    Formalism.MainNotions.OnePlaceEstimates.FrameBesselBound D Cgf Cf := by
  intro L f κ₀ κ τ hκ₀ hκ hτ hc hκN hκNt hε hgap hf
  obtain ⟨f₁, C, hC, hf₁, hJ, hO⟩ := hOB L f κ₀ κ τ hκ₀ hκ hτ hc hκN hκNt hε hgap hf
  have hk2 : 2 ≤ D.R.k := by have := D.R.m_add_three_le_k; have := D.R.two_le_m; omega
  have hk1 : 1 ≤ D.R.k := by omega
  have hCpos : 0 < ‖C‖ := norm_pos_iff.mpr hC
  have e1 : Tz D.R.k D.R.rS (trDat L κ τ hκ hτ).z = τ ^ 2 * Tz D.R.k D.R.rS L.z := Tz_smul _ _
  have e2 : Tz D.R.k D.R.rS (trDat L κ τ hκ hτ).z' = τ ^ 2 * Tz D.R.k D.R.rS L.z' := Tz_smul _ _
  refine ⟨trDat L κ τ hκ hτ, f₁, rfl, rfl, rfl, rfl, ?_, ?_, ?_, e1, e2, hf₁, ?_⟩
  · show (κ : ℂ) * L.c = _
    rw [hc]; unfold cOfDpsi; push_cast; ring
  · show 0 < L.κN * ENNReal.ofReal (deltaN D.R.k D.R.rS κ τ)
    exact ENNReal.mul_pos hκN.ne' (ENNReal.ofReal_pos.mpr (deltaN_pos hκ hτ)).ne'
  · show L.κN * ENNReal.ofReal (deltaN D.R.k D.R.rS κ τ) ≠ ⊤
    exact ENNReal.mul_ne_top hκNt ENNReal.ofReal_ne_top
  intro μsec hsec
  refine ⟨secTr τ μsec, isSection_tr hτ hsec, jacBig D.R.rS κ τ * wBig D.R.k D.R.rS κ τ * ‖C‖ ^ 2,
    mul_pos (mul_pos (jacBig_pos hκ hτ) (wBig_pos hκ hτ)) (pow_pos hCpos 2), ?_, ?_⟩
  · refine jNorm2_tr hκ hτ L (trDat L κ τ hκ hτ) e1 e2 f f₁ μsec (secTr τ μsec) C hk2 fun p hp hζ => ?_
    rw [secTr_sBig hτ]
    have hb : bigCell D.R.k D.R.rS (sBig D.R.rS κ τ p).1 (μsec p.2) =
        cj D.R.k D.R.rS κ τ (bigCell D.R.k D.R.rS p.1 (μsec p.2)) := by
      rw [bigCell_cj hκ hτ]; rfl
    rw [hb]
    show @hsNormSq L.Wp L.Wq _ _ _ _ _
      ((trDat L κ τ hκ hτ).J f₁ (cj D.R.k D.R.rS κ τ (bigCell D.R.k D.R.rS p.1 (μsec p.2)))) = _
    rw [J_trD hκ hτ L, hJ p.1 (μsec p.2) hp (hsec.2 p.2 hζ).1, Formalism.MainNotions.FrameBoundFromBesselTorus.hsNormSq_smul]
  · intro γ hG
    refine ⟨ptTr κ τ hκ hτ γ, rfl, ?_, ?_⟩
    · rw [e1, e2, GPoint_ptTr]
    · rw [e1, e2, orbSq_trDat hκ hτ L f f₁ γ C fun g μR ν h1 h2 h3 h4 => hO γ g μR ν hG h1 h2 h3 h4]
      have hα := alphaPt_pos hκ hτ γ
      have hw := ptWeight_ptTr hk1 hκ hτ (Tz D.R.k D.R.rS L.z) (Tz D.R.k D.R.rS L.z') γ
      have hcard := card_rootPat_le γ
      refine frames_ineqs (orbSq L f γ) (by positivity)
        (mul_pos (mul_pos (jacBig_pos hκ hτ) (wBig_pos hκ hτ)) (pow_pos hCpos 2)).le (inv_pos.mpr (by positivity))
        (ratio_le_frameFactor hκ hτ hCf hcard) (by rw [inv_inv]; exact ratio_inv_le_frameFactor hκ hτ hCf hcard) ?_
      have hP : 0 < κ ^ (2 * (rootPat γ).card) := pow_pos hκ _
      have hpw : ptWeight D.R.k D.R.rS (τ ^ 2 * Tz D.R.k D.R.rS L.z) (τ ^ 2 * Tz D.R.k D.R.rS L.z')
          (ptTr κ τ hκ hτ γ) = Wbig D.R.k D.R.rS κ τ * alphaPt κ τ γ ^ 2 *
            ptWeight D.R.k D.R.rS (Tz D.R.k D.R.rS L.z) (Tz D.R.k D.R.rS L.z') γ / κ ^ (2 * (rootPat γ).card) := by
        rw [eq_div_iff hP.ne']; exact hw
      rw [hpw, wBig_eq_Wbig hk1, jacBig_eq, pow_add]
      field_simp
end Formalism.MainNotions.OnePlaceExpansion
