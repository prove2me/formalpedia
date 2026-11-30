-- Prove2me | solution 1 for Formalism.MainNotions.S.Pv.AmpDDPf.measurable_pairMaj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-30T16:53:41.4931+00:00
-- url     : https://prove2.me/submissions/da0a9db4-4008-486f-803c-b0a86ccc9638

import Definitions.hex_dc.hex_1a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_SigmaFiniteAmplitudes_AeInPairPair
import Definitions.hex_13.hex_25.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_SigmaFiniteAmplitudes_ProductFirstZerothParts
import Theorems.hex_f3.hex_e6.Thm_Formalism_FourierDecayAlt_P_B7_meas_mulM
import Theorems.hex_10.hex_eb.Thm_Formalism_FourierDecayAlt_P_B7_measurable_invM
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_59.hex_e3.Thm_Formalism_MainNotions_S_Pv_AmpDDPf_meas_gN_rpow
import Theorems.hex_55.hex_7d.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdHom_comp_e56caf253ac3
import Theorems.hex_a8.hex_91.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdNice_comp_05c907947cd1
import Theorems.hex_f2.hex_83.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdPin_comp_f04e52f7cbd6


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal NNReal
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.AmpDDPf
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S
variable {k r : ℕ}
namespace Formalism.MainNotions.S.Pv.AmpDDPf
theorem _root_.solution (γ : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) (b : ℝ) :
    Measurable (Formalism.MainNotions.S.Pv.AmpDD.pairMaj (k := k) (r := r) γ b) := by
  let g0 : Mt k r := γ
  have hM : Measurable fun p : PairSp k r =>
      Formalism.FourierDecayAlt.P.B7.mulM (Formalism.FourierDecayAlt.P.B7.mulM (Formalism.FourierDecayAlt.P.B7.mulM (Formalism.FourierDecayAlt.P.B7.mulM
        (Formalism.FourierDecayAlt.P.B7.invM p.1.1) (Formalism.FourierDecayAlt.P.B7.invM p.1.2)) g0) p.2.2) p.2.1 :=
    Formalism.FourierDecayAlt.P.B7.meas_mulM (Formalism.FourierDecayAlt.P.B7.meas_mulM (Formalism.FourierDecayAlt.P.B7.meas_mulM (Formalism.FourierDecayAlt.P.B7.meas_mulM
      (Formalism.FourierDecayAlt.P.B7.measurable_invM.comp (measurable_fst.comp measurable_fst))
      (Formalism.FourierDecayAlt.P.B7.measurable_invM.comp (measurable_snd.comp measurable_fst))) measurable_const)
      (measurable_snd.comp measurable_snd)) (measurable_fst.comp measurable_snd)
  exact (meas_gN_rpow (-b)).comp hM
end Formalism.MainNotions.S.Pv.AmpDDPf
