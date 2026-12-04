-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcReal.JX.adj_lowId
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T01:34:56.481103+00:00
-- url     : https://prove2.me/submissions/0b84501a-ec18-4e8b-982e-08c14fa083de

import Mathlib
import Definitions.hex_cc.hex_6c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcRealXKS
import Definitions.hex_5f.hex_48.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcRealXKL
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix NumberField Formalism.BasicNotions
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcReal Formalism.L2.SG.Pf.NcReal.JX
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.L2.SG.Pf.WFL Formalism.L2.SG.Pf
  Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates Formalism.L2.SG.RealObj.InfCut
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {r k : ℕ}
namespace Formalism.L2.SG.Pf.NcReal.JX
theorem _root_.solution {A : Matrix (Fin r) (Fin r) ℂ} (hA : WlocSk.NB.LowId A) :
    (∀ a d : Fin r, d < a → A.adjugate a d = 0) ∧ ∀ a, A.adjugate a a = 1 := by
  have hT : A.BlockTriangular id := fun i j hji => by
    have hji' : j < i := hji
    rw [hA i j hji'.le, if_neg (ne_of_gt hji')]
  have hdet : A.det = 1 := by
    rw [Matrix.det_of_upperTriangular hT]
    exact Finset.prod_eq_one fun i _ => by rw [hA i i le_rfl, if_pos rfl]
  have hadj : A.adjugate = A⁻¹ := by
    rw [Matrix.inv_def, hdet, Ring.inverse_one, one_smul]
  have hU : IsUnit A.det := by rw [hdet]; exact isUnit_one
  haveI : Invertible A := Matrix.invertibleOfIsUnitDet A hU
  have hinvT : (A⁻¹).BlockTriangular id := Matrix.blockTriangular_inv_of_blockTriangular hT
  refine ⟨fun a d hda => ?_, fun a => ?_⟩
  · rw [hadj]
    exact hinvT hda
  · rw [hadj]
    have h1 : (A⁻¹ * A) a a = 1 := by rw [Matrix.nonsing_inv_mul _ hU, Matrix.one_apply_eq]
    rw [Matrix.mul_apply, Finset.sum_eq_single a] at h1
    · rw [hA a a le_rfl, if_pos rfl, mul_one] at h1
      exact h1
    · intro c _ hca
      rcases lt_or_gt_of_ne hca with hlt | hgt
      · rw [hinvT hlt, zero_mul]
      · rw [hA c a hgt.le, if_neg hca, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ a) h
end Formalism.L2.SG.Pf.NcReal.JX
