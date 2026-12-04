-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom.S7.omW_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T23:58:21.773175+00:00
-- url     : https://prove2.me/submissions/f11e7dbd-fcab-4e25-b6a5-a15c865628b4

import Definitions.hex_5c.hex_4c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnGeomUBLTools
import Definitions.hex_82.hex_a7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnGeomUBL
import Theorems.hex_e9.hex_66.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_S7_prW_sq
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_b4.hex_39.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_herm_self_eq
import Theorems.hex_26.hex_70.Thm_PI_UnitaryGroupMassFormula_GsFr_adj_LL
import Theorems.hex_39.hex_d7.Thm_PI_UnitaryGroupMassFormula_GsFr_herm_Hpk_xcof_eq_det_Zhat
import Theorems.hex_c9.hex_b6.Thm_PI_UnitaryGroupMassFormula_GsFr_xcof_esI
import Theorems.hex_74.hex_b5.Thm_PI_UnitaryGroupMassFormula_GsFr_xcof_self


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SSn Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P.BetaSesquilinearity PI.UnitaryCorollaryDerivatives.CRH Formalism.FourierDecayAlt.P.AdmissibleLieWords Formalism.FourierDecayAlt.P.PartialDerivativeAlgebra
open scoped ContDiff Matrix ComplexConjugate
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom.S7
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom.S7
theorem _root_.solution {z z' : Fin (2 * r + k + 1) → ℂ} (hz : C2.StdZ k r z) (hz' : C2.StdZ k r z') {g : Mat k r}
    (hg : g ∈ GV k r) :
    herm (Hpk k r) (PI.UnitaryGroupMassFormula.GsFr.omW k r z z' g) (PI.UnitaryGroupMassFormula.GsFr.omW k r z z' g) =
      ((Gf k r z z' g / Tz k r z : ℝ) : ℂ) := by
  have h := prW_sq hz (PI.UnitaryGroupMassFormula.GsFr.xcof_esI z z' g)
  rw [PI.UnitaryGroupMassFormula.GsFr.xcof_self hz' hg, PI.UnitaryGroupMassFormula.GsFr.herm_Hpk_xcof_eq_det_Zhat, Formalism.FourierDecayAlt.P.TwoByOneBlock.herm_self_eq z,
    Formalism.FourierDecayAlt.P.TwoByOneBlock.herm_self_eq z', PI.UnitaryGroupMassFormula.GsFr.adj_LL] at h
  have hT : ((Tz k r z : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hz.2.ne'
  have hG : Gf k r z z' g = Complex.normSq (Zhat k r z z' g).det -
      Tz k r z * Tz k r z' * Complex.normSq ((Zhat k r z z' g).submatrix Fin.castSucc Fin.castSucc).det := rfl
  rw [hG, Complex.ofReal_div, eq_div_iff hT]
  push_cast
  rw [Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_conj_mul_self]
  simp only [Complex.star_def] at h
  unfold PI.UnitaryGroupMassFormula.GsFr.omW
  linear_combination -h
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom.S7
