-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Jac.lhs_c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:13:06.030525+00:00
-- url     : https://prove2.me/submissions/987eb9b5-c347-42dd-a27d-71a4ff924b1a

import Mathlib
import Definitions.hex_3c.hex_67.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConst
import Definitions.hex_8b.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLemma3
import Definitions.hex_78.hex_63.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSB
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_b9.hex_3b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstPf
import Theorems.hex_4e.hex_54.Thm_Formalism_L2_SG_Pf_Jac_meas_PQinv
import Theorems.hex_fc.hex_e3.Thm_Formalism_L2_SG_Pf_Jac_hh_psi
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_28.hex_7e.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_congr
import Theorems.hex_cb.hex_55.Thm_Formalism_MainNotions_LevelRaisingOperators_CommF_congr
import Theorems.hex_33.hex_83.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_congr
import Theorems.hex_76.hex_02.Thm_P2M_Formalism_MainNotions_BridgeLemma__frSR_congr_0d15b37ffd01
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
open MeasureTheory Filter Topology
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Jac
open Formalism.QuantumDeterminants
variable {k r : ℕ}
namespace Formalism.L2.SG.Pf.Jac
theorem _root_.solution {φ : Mt k r → ℝ≥0∞} (hφ : Measurable φ) (hW : WbHaar) {z z' : Fin (2 * r + k + 1) → ℂ} (hk : 1 ≤ k)
    (hz : inWb k r z) (hz' : inWb k r z') (hT : 0 < Tz k r z) (hT' : 0 < Tz k r z') {μb μW μW' : Measure (Mt k r)}
    (hμb : IsGaugeOn (Formalism.FourierDecayAlt.B2.UWb k r) μb) (hμW : Formalism.MainNotions.S.IsHaarOn (UWset k r z) μW)
    (hμW' : Formalism.MainNotions.S.IsHaarOn (UWset k r z') μW') {a a' : ℝ} (ha : 0 < a) (ha' : 0 < a')
    (hma : μW Set.univ = ENNReal.ofReal a) (hma' : μW' Set.univ = ENNReal.ofReal a')
    {μsec : ℂ → Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ} (hsec : IsSection k r z z' μsec) (c : Fin r → ℂ) :
    ∫⁻ n, ∫⁻ m, ∫⁻ n', φ (fun i j => (Matrix.of n * bigCell k r c 1 * Matrix.of m * (Matrix.of n')⁻¹) i j)
      ∂(N1 k r) ∂μb ∂(N1 k r) =
    ENNReal.ofReal (wbConst k (Tz k r z) (Tz k r z') a a') *
      ∫⁻ ζ : ℂ, ENNReal.ofReal (Formalism.FourierDecayAlt.B2.zWeight k (Tz k r z) (Tz k r z') ζ) *
        Jint φ μW μW' (bigCell k r c (μsec ζ)) := by
  have : SigmaFinite μb := hμb.1.1
  have h3 : Measurable fun p : (Mt k r × Mt k r) × Mt k r =>
      φ (fun i j => (Matrix.of p.1.1 * bigCell k r c 1 * Matrix.of p.1.2 * (Matrix.of p.2)⁻¹) i j) :=
    hφ.comp (meas_PQinv (fun p : (Mt k r × Mt k r) × Mt k r => Matrix.of p.1.1 * bigCell k r c 1 * Matrix.of p.1.2)
      (fun p => Matrix.of p.2) (by fun_prop) (by fun_prop))
  rw [lintegral_lintegral_swap (h3.lintegral_prod_right' (ν := N1 k r)).aemeasurable]
  have h3' : Measurable fun p : (Mt k r × Mt k r) × Mt k r =>
      φ (fun i j => (Matrix.of p.1.2 * bigCell k r c 1 * Matrix.of p.1.1 * (Matrix.of p.2)⁻¹) i j) :=
    hφ.comp (meas_PQinv (fun p : (Mt k r × Mt k r) × Mt k r => Matrix.of p.1.2 * bigCell k r c 1 * Matrix.of p.1.1)
      (fun p => Matrix.of p.2) (by fun_prop) (by fun_prop))
  have hψ : Measurable fun m : Mt k r => ∫⁻ n, ∫⁻ n', φ (fun i j => (Matrix.of n * bigCell k r c 1 * Matrix.of m *
      (Matrix.of n')⁻¹) i j) ∂(N1 k r) ∂(N1 k r) :=
    (h3'.lintegral_prod_right' (ν := N1 k r)).lintegral_prod_right' (ν := N1 k r)
  rw [hW k r z z' hk hz hz' hT hT' μb μW μW' hμb hμW hμW' a a' ha ha' hma hma' μsec hsec _ hψ]
  congr 1
  refine lintegral_congr fun ζ => ?_
  congr 1
  exact hh_psi hφ hz hT hz' hT' hμW hμW' c (μsec ζ)
end Formalism.L2.SG.Pf.Jac
