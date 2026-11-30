-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.En.trace_smoothness
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T05:54:49.984816+00:00
-- url     : https://prove2.me/submissions/2f1cb71b-4e7f-493b-8b4f-e696450c8d86

import Definitions.hex_59.hex_be.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEnFibMem
import Definitions.hex_6b.hex_0b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellOpenDomain
import Definitions.hex_28.hex_39.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NFRadRedLocSec
import Definitions.hex_04.hex_51.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdjointLeibnizExpansion
import Definitions.hex_3d.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEnTrSmooth
import Theorems.hex_40.hex_98.Thm_Formalism_FourierDecayAlt_P_CutMP_En_hsVec_contDiff
import Theorems.hex_4d.hex_25.Thm_Formalism_FourierDecayAlt_P_CutMP_En_wq_contDiff
import Theorems.hex_79.hex_4c.Thm_Formalism_FourierDecayAlt_P_CutMP_En_wq_pos
import Theorems.hex_14.hex_fc.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_mono
import Theorems.hex_70.hex_ea.Thm_Formalism_FourierDecayAlt_P_BigCellHermitian_gqDom
import Theorems.hex_92.hex_1c.Thm_Formalism_FourierDecayAlt_P_BigCellOpenDomain_gq_contDiffOn
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_42.hex_7e.Thm_Formalism_FourierDecayAlt_P_Qx5_Rep_mul
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_e7.hex_66.Thm_Formalism_FourierDecayAlt_P_Ux5_EB_mono
import Theorems.hex_09.hex_8b.Thm_P2M_Formalism_FourierDecayAlt_P_CutMP_En_om_sub__2fc4dbc9d380


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt MeasureTheory
open Formalism.REAL Formalism.QuantumDeterminants
open NumberField
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.En
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P.CutMP.En
theorem _root_.solution : TrSmooth := by
  intro E _ _ _ Wp Wq _ _ _ _ _ _ S T v hIP e he J hJ ρ
  obtain ⟨-, -, -, hTz, hTz', -, -⟩ := hIP
  have hsub : ∀ q ∈ MA.Qset (D.parOf S v).r (D.parOf S v).TT,
      q ∈ JF.QDom S.G.k S.G.r (T v).base.z (T v).base.z' := by
    intro q hq
    refine ⟨hq.1, ?_⟩
    have h2 : (D.parOf S v).TT < Complex.normSq q.2 := hq.2
    have h3 : (D.parOf S v).TT = (D.parOf S v).T * (D.parOf S v).T' := rfl
    rw [h3, ← hTz, ← hTz'] at h2
    exact h2
  have hgq : ∀ q ∈ MA.Qset (D.parOf S v).r (D.parOf S v).TT,
      B.gq (T v).base q ∈ Q.Glev S.G.k S.G.r 0 ∩ OmP S T v := fun q hq =>
    om_sub' (Formalism.FourierDecayAlt.P.BigCellHermitian.gqDom (T v).base (hsub q hq))
  have hgqS : ContDiffOn ℝ ∞ (fun q => B.gq (T v).base q) (MA.Qset (D.parOf S v).r (D.parOf S v).TT) :=
    (contDiffOn_infty.mpr fun n => Formalism.FourierDecayAlt.P.BigCellOpenDomain.gq_contDiffOn (T v).base n).mono hsub
  have hJq : ContDiffOn ℝ ∞ (fun q => B.hsVec (J (B.gq (T v).base q)))
      (MA.Qset (D.parOf S v).r (D.parOf S v).TT) := by
    intro x hx
    obtain ⟨U, F, hU, hxU, hF, hJF⟩ := hJ.1 _ (hgq x hx)
    have hFat : ContDiffAt ℝ ∞ F (B.gq (T v).base x) := hF.contDiffAt (hU.mem_nhds hxU)
    have h1 : ContDiffWithinAt ℝ ∞ (fun q => F (B.gq (T v).base q))
        (MA.Qset (D.parOf S v).r (D.parOf S v).TT) x := hFat.comp_contDiffWithinAt x (hgqS x hx)
    have h2 : ContDiffWithinAt ℝ ∞ (fun q => B.hsVec (F (B.gq (T v).base q)))
        (MA.Qset (D.parOf S v).r (D.parOf S v).TT) x :=
      (hsVec_contDiff (V := Wp (S.pl v)) (W := Wq (S.pl v))).contDiffAt.comp_contDiffWithinAt x h1
    refine h2.congr_of_eventuallyEq ?_ ?_
    · have hpre := (hgqS x hx).continuousWithinAt.preimage_mem_nhdsWithin (hU.mem_nhds hxU)
      filter_upwards [hpre, self_mem_nhdsWithin] with y hyU hyQ
      rw [hJF _ hyU (hgq y hyQ).1]
    · rw [hJF _ hxU (hgq x hx).1]
  have he2 : ContDiffOn ℝ ∞ (fun q : MA.E (D.parOf S v).r => B.hsVec (e ρ q.2))
      (MA.Qset (D.parOf S v).r (D.parOf S v).TT) :=
    (hsVec_contDiff (V := Wp (S.pl v)) (W := Wq (S.pl v))).comp_contDiffOn
      ((he.1 ρ).comp contDiff_snd.contDiffOn (fun q hq => hq.2))
  have hw0 : ContDiffOn ℝ ∞ (fun q : MA.E (D.parOf S v).r => Real.sqrt (MA.wq S.G.k q (D.parOf S v).TT))
      (MA.Qset (D.parOf S v).r (D.parOf S v).TT) :=
    (wq_contDiff _ _ _).contDiffOn.sqrt fun q hq => (wq_pos hq).ne'
  have hw : ContDiffOn ℝ ∞ (fun q : MA.E (D.parOf S v).r =>
      ((Real.sqrt (MA.wq S.G.k q (D.parOf S v).TT) : ℝ) : ℂ))
      (MA.Qset (D.parOf S v).r (D.parOf S v).TT) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn hw0
  have hF := hw.mul (ContDiffOn.inner ℂ he2 hJq)
  show ContDiffOn ℝ MA.sm (MA.ext _) (MA.Qset (D.parOf S v).r (D.parOf S v).TT)
  refine hF.congr ?_
  intro x hx
  rw [MA.ext, dif_pos hx]
end Formalism.FourierDecayAlt.P.CutMP.En
