-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutSE.norm_fs_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:19:45.592624+00:00
-- url     : https://prove2.me/submissions/874b4404-6ba0-4ed9-b2e9-ac96a6e1d3ba

import Definitions.hex_df.hex_2a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEJSliceCut
import Definitions.hex_ec.hex_46.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEPairAtDeriv
import Definitions.hex_66.hex_e8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEJSliceAsm
import Theorems.hex_26.hex_35.Thm_Formalism_FourierDecayAlt_P_CutSE_pairAt_self_real
import Theorems.hex_5f.hex_c1.Thm_Formalism_FourierDecayAlt_P_CutSE_wtI_real
import Theorems.hex_63.hex_71.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_succ
import Theorems.hex_6b.hex_ce.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_succ
import Theorems.hex_00.hex_02.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_succ
import Theorems.hex_46.hex_3e.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_succ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerA Formalism.FourierDecayAlt.P5.HerB Formalism.FourierDecayAlt.P5.HerC
  Formalism.FourierDecayAlt.P5.HerD
variable {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {Wp Wq : Type} [NormedAddCommGroup Wp]
  [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp]
  [FiniteDimensional ℂ Wq] {π : Mx k r → (Wp →L[ℂ] Wp)} {π' : Mx k r → (Wq →L[ℂ] Wq)}
namespace Formalism.FourierDecayAlt.P.CutSE
theorem _root_.solution (μ : Measure (Mt k r)) (l : Fin r) (Ξ : RadSp k r z z' π π') (c : Fin r → ℂ) (t : ℂ) :
    ‖fs μ l Ξ Ξ c t‖ = ∫ c' : Cf r l.succ, ‖wtI l.succ c' * pairAt μ Ξ Ξ (glue l.succ (Function.update c l t) c')‖ := by
  unfold fs
  have e : (fun c' : Cf r l.succ => wtI l.succ c' * pairAt μ Ξ Ξ (glue l.succ (Function.update c l t) c')) =
      fun c' => ((‖wtI l.succ c' * pairAt μ Ξ Ξ (glue l.succ (Function.update c l t) c')‖ : ℝ) : ℂ) := by
    funext c'
    rw [norm_mul, Complex.ofReal_mul, ← wtI_real, ← pairAt_self_real]
  rw [e, integral_complex_ofReal, Complex.norm_real, Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
end Formalism.FourierDecayAlt.P.CutSE
