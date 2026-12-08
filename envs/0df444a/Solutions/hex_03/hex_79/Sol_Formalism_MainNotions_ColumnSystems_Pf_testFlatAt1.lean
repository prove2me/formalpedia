-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.testFlatAt1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T03:57:46.930487+00:00
-- url     : https://prove2.me/submissions/5c76bb2d-c388-4dc4-aea8-03382a994719

import Definitions.hex_5d.hex_19.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_Beyond44OfRestRawTail
import Definitions.hex_d0.hex_b9.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_TestFlat
import Definitions.hex_ad.hex_28.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_SegFormZeroRight
import Definitions.hex_e7.hex_13.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_PairedLiftAtOfIdentity
import Theorems.hex_d9.hex_db.Thm_Formalism_L2_G_Model_dual_edge
import Theorems.hex_77.hex_35.Thm_Formalism_L2_G_Model_dual_edgeBasis
import Theorems.hex_68.hex_22.Thm_Formalism_L2_G_Model_edgeBasis
import Theorems.hex_9b.hex_a4.Thm_Formalism_L2_G_Model_pQ_ne
import Theorems.hex_6c.hex_e3.Thm_Formalism_MainNotions_ColumnSystems_Pf_TF_Xi_CC
import Theorems.hex_b1.hex_7e.Thm_Formalism_MainNotions_ColumnSystems_Pf_TF_exists_thK
import Theorems.hex_36.hex_37.Thm_Formalism_MainNotions_ColumnSystems_Pf_TF_flatTheta
import Theorems.hex_27.hex_f3.Thm_Formalism_MainNotions_ColumnSystems_Pf_TF_isGLW_one
import Theorems.hex_19.hex_05.Thm_Formalism_MainNotions_ColumnSystems_Pf_TF_lift_Pol
import Theorems.hex_9b.hex_5c.Thm_Formalism_MainNotions_ColumnSystems_Pf_TF_mul_matQ_one
import Theorems.hex_30.hex_13.Thm_Formalism_MainNotions_ColumnSystems_Pf_TF_multDiv_kapFl
import Theorems.hex_cb.hex_cf.Thm_Formalism_MainNotions_ColumnSystems_Pf_TF_pairing
import Theorems.hex_f6.hex_0f.Thm_Formalism_MainNotions_ColumnSystems_Pf_settingCZ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial
open Formalism.GradedWeylDivisibility TF
open Formalism.L2.G.Model (dE dual_edgeBasis pQ_ne edgeBasis dual_edge Th0)
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution : TestFlatAt1 := by
  intro p n' _ W Qq O Kf _ _ _ _ _ _ _ _ _ _ ι σ jO w hS φ hφ m TT aT bT hm e he
  letI : Algebra (WF p n') O := algOfIdent jO φ
  obtain ⟨b, hb⟩ := edgeBasis hS m 1 e he
  have hb' := dual_edgeBasis p 1 (pQ_ne hS) e b hb
  obtain ⟨Θ, hΘ1, hΘ2⟩ := flatTheta hS φ hφ m TT aT bT hm b hb.1
  obtain ⟨Θ', hΘ1', hΘ2'⟩ := flatTheta hS φ hφ m TT aT bT hm _ hb'.1
  obtain ⟨thK, hthK⟩ := exists_thK Kf hm (vecH TT) (hhDegs TT aT bT)
  have hpO : (p : O) ∈ IsLocalRing.maximalIdeal O :=
    (IsLocalRing.mem_maximalIdeal _).2 (settingCZ p n' W Qq O Kf ι σ jO w hS).2
  have hMD : MultDiv O p (kapZ p m TT aT bT) (k := m + 1) (hhDegs TT aT bT) :=
    multDiv_kapFl O p hpO (k := m + 1) (hhDegs TT aT bT)
  refine ⟨b, _, Θ, Θ', XiH thK (zK Kf p (kapZ p m TT aT bT) TT aT bT),
    ⟨hΘ1, hb.2.1, by rw [mul_matQ_one]; exact hb⟩,
    ⟨(dual_edge hS m 1 e he).1, hΘ1', hb'.2.1, by rw [mul_matQ_one]; exact hb'⟩,
    fun t c v hv => Xi_CC thK hS hm hthK _ hMD e he t c v hv,
    fun F => lift_Pol hS φ hφ m TT aT bT 1 (isGLW_one _) F.1 F.2,
    fun F F' y hy => pairing thK hS φ hφ hthK b hb.1 hb'.1 Θ Θ' hΘ2 hΘ2' F F' y hy⟩
end Formalism.MainNotions.ColumnSystems.Pf
