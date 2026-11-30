-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.toSm_mulZ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T07:37:19.34781+00:00
-- url     : https://prove2.me/submissions/4a87d6ad-3fb3-4c70-ba85-b607daab3945

import Definitions.hex_79.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_cut_GCore_GTConnCut
import Definitions.hex_9d.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTConnGaugeA
import Theorems.hex_33.hex_ab.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_fnZ_eq_mk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
noncomputable section
namespace Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
theorem _root_.solution (P : M.Par) {v w : ℂ → ℂ} (hv : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) v (Ann P))
    (hw : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) w (Ann P)) (hvw : ∀ ζ ∈ Ann P, w ζ * v ζ = 1)
    (g : MA.Qp P.r P.TT → ℂ) :
    MA.toSm P (fun q => v q.1.2 * g q) = fnZ P v * MA.toSm P g := by
  by_cases hg : g ∈ MA.smSub P.r P.TT
  · have hvg : (fun q : MA.Qp P.r P.TT => v q.1.2 * g q) ∈ MA.smSub P.r P.TT :=
      (MA.smSub P.r P.TT).mul_mem (comp_snd_mem_smSub P hv) hg
    rw [fnZ_eq_mk P hv]
    unfold MA.toSm
    rw [dif_pos hvg, dif_pos hg]
    rfl
  · have hvg : (fun q : MA.Qp P.r P.TT => v q.1.2 * g q) ∉ MA.smSub P.r P.TT := by
      intro h
      apply hg
      have h2 := (MA.smSub P.r P.TT).mul_mem (comp_snd_mem_smSub P hw) h
      convert h2 using 1
      funext q
      have h3 : w q.1.2 * v q.1.2 = 1 := hvw q.1.2 q.2.2
      simp only [Pi.mul_apply]
      rw [← mul_assoc, h3, one_mul]
    unfold MA.toSm
    rw [dif_neg hvg, dif_neg hg, mul_zero]
end Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
