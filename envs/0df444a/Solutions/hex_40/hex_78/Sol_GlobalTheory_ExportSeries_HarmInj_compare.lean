-- Prove2me | solution 1 for GlobalTheory.ExportSeries.HarmInj.compare
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:08:30.876659+00:00
-- url     : https://prove2.me/submissions/e326e7e5-a3fa-4ea8-a86e-2cfb0725aafc

import Mathlib
import Definitions.hex_59.hex_41.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TranslateMemCoefLatFn
import Definitions.hex_6c.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FsubMinorMinus
import Definitions.hex_6e.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockPolynomialActionOneMulAdjoint
import Definitions.hex_f5.hex_e4.Def_Formalism_LocalToGlobal_Columns_FockNormSubstitutionBound
import Definitions.hex_6e.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarmonicPolynomialEqZeroOfFunction
import Theorems.hex_69.hex_98.Thm_GlobalTheory_ExportSeries_HarmInj_aeval_delta_unitri
import Theorems.hex_7d.hex_31.Thm_GlobalTheory_ExportSeries_HarmInj_eq_zero_of_triangular
import Theorems.hex_79.hex_9b.Thm_GlobalTheory_ExportSeries_HarmInj_fockL_fockSubst_adj
import Theorems.hex_59.hex_f4.Thm_GlobalTheory_ExportSeries_HarmInj_fockSubst_delta_eig
import Theorems.hex_c4.hex_73.Thm_GlobalTheory_ExportSeries_HarmInj_star_val
import Theorems.hex_c8.hex_66.Thm_GlobalTheory_ExportSeries_HarmInj_val_star
import Theorems.hex_93.hex_0e.Thm_GlobalTheory_ExportSeries_aeval_fockPt_fockSubst
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false


section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum
  IsDedekindDomain NumberField Matrix MvPolynomial
open Formalism.IndefR.Links (PolF)
open scoped TensorProduct
namespace GlobalTheory.ExportSeries
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {m n : ℕ}
private theorem portHelper7360419637df (p : D.what₂.Tau → ℕ) (u u' : GLR D n) :
    fockSubst (m := m) p (u * u') = (fockSubst p u).comp (fockSubst p u') := by
  refine MvPolynomial.algHom_ext fun v => ?_
  rw [AlgHom.comp_apply, fockSubst, fockSubst, fockSubst, aeval_X, aeval_X]
  split_ifs with h
  · simp only [map_sum, map_mul, aeval_C, aeval_X, if_pos h, Pi.mul_apply, _root_.mul_inv_rev, Units.val_mul,
      Matrix.mul_apply, algebraMap_eq, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  · simp only [map_sum, map_mul, aeval_C, aeval_X, if_neg h, Pi.mul_apply, Units.val_mul,
      Matrix.mul_apply, algebraMap_eq, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
end GlobalTheory.ExportSeries
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum IsDedekindDomain NumberField Matrix GlobalTheory.ExportSeries
open Formalism.IndefR.Links (PolF)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ExportSeries GlobalTheory.ExportSeries.HarmInj
open GlobalTheory.JointHarm GlobalTheory.JointHarm.DeltaEig

theorem solution (D : D7) (m n : ℕ) (w : Weight D n) (hG : w.Good) (hm : ∀ τ, w.p τ + w.q τ ≤ m) (g : GLR D n) :
    MvPolynomial.aeval (fockPt w.p (1 : GLR D n)) (w.delta m) * fockL (w.delta m) (fockSubst w.p g (w.delta m)) -
      fockL (w.delta m) (w.delta m) * MvPolynomial.aeval (fockPt w.p (1 : GLR D n)) (fockSubst w.p g (w.delta m)) = 0 := by
  refine eq_zero_of_triangular D m n w.p ((MvPolynomial.aeval (fockPt w.p (1 : GLR D n)) (w.delta m) : ℂ) • (fockL (w.delta m)) -
    (fockL (w.delta m) (w.delta m)) • (MvPolynomial.aeval (fockPt w.p (1 : GLR D n)) : PolF D m n →ₐ[ℂ] ℂ).toLinearMap) (w.delta m)
    (fun u l hu hu1 hl => ?_) g
  obtain ⟨c, hc, -⟩ := fockSubst_delta_eig D m n w l hG hm hl
  have e1 : fockSubst w.p (u * l) (w.delta m) = c • fockSubst w.p u (w.delta m) := by
    rw [GlobalTheory.ExportSeries.portHelper7360419637df, AlgHom.comp_apply, hc, map_smul]
  have hsl : ∀ τ (a b : Fin n), a < b → ((star u) τ).val a b = 0 := fun τ a b hab => by
    rw [star_val, Matrix.conjTranspose_apply, hu τ b a hab, star_zero]
  have hs1 : ∀ τ a, ((star u) τ).val a a = 1 := fun τ a => by
    rw [star_val, Matrix.conjTranspose_apply, hu1, star_one]
  obtain ⟨c', hc', hc1⟩ := fockSubst_delta_eig D m n w (star u) hG hm hsl
  have e2 : fockL (w.delta m) (fockSubst w.p u (w.delta m)) = fockL (w.delta m) (w.delta m) := by
    rw [← fockL_fockSubst_adj D m n w.p (star u) u (val_star u), hc', hc1 hs1, one_smul]
  have e3 : MvPolynomial.aeval (fockPt w.p (1 : GLR D n)) (fockSubst w.p u (w.delta m)) =
      MvPolynomial.aeval (fockPt w.p (1 : GLR D n)) (w.delta m) := by
    rw [aeval_fockPt_fockSubst, mul_one]
    exact (aeval_delta_unitri D m n w u hG hm hu hu1).1
  rw [e1, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply, AlgHom.toLinearMap_apply, e2, e3]
  simp only [smul_eq_mul]
  rw [mul_comm (MvPolynomial.aeval (fockPt w.p (1 : GLR D n)) (w.delta m) : ℂ), sub_self, mul_zero]
