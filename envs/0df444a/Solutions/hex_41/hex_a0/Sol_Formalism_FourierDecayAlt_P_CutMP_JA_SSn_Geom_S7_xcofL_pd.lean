-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom.S7.xcofL_pd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T23:38:09.9689+00:00
-- url     : https://prove2.me/submissions/5754a6a5-da81-4cb3-afff-085164ba9d3e

import Definitions.hex_5c.hex_4c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnGeomUBLTools
import Definitions.hex_82.hex_a7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnGeomUBL
import Theorems.hex_ba.hex_45.Thm_Formalism_FourierDecayAlt_P_PartialDerivativeAlgebra_pd_const
import Theorems.hex_88.hex_2e.Thm_Formalism_FourierDecayAlt_P_PartialDerivativeAlgebra_pd_det
import Theorems.hex_3f.hex_e9.Thm_Formalism_FourierDecayAlt_P_PartialDerivativeAlgebra_pd_mono
import Theorems.hex_83.hex_33.Thm_Formalism_FourierDecayAlt_P_PartialDerivativeAlgebra_pd_mul
import Theorems.hex_7f.hex_fd.Thm_Formalism_FourierDecayAlt_P_PartialDerivativeAlgebra_pd_sum
import Theorems.hex_40.hex_1d.Thm_Formalism_FourierDecayAlt_P_zhat_star_pd
import Theorems.hex_64.hex_f4.Thm_PI_UnitaryCorollaryDerivatives_PolynomialDegreeClosure_pd_const
import Theorems.hex_80.hex_37.Thm_PI_UnitaryCorollaryDerivatives_PolynomialDegreeClosure_pd_det
import Theorems.hex_f8.hex_c6.Thm_PI_UnitaryCorollaryDerivatives_PolynomialDegreeClosure_pd_mono
import Theorems.hex_ab.hex_fd.Thm_PI_UnitaryCorollaryDerivatives_PolynomialDegreeClosure_pd_mul
import Theorems.hex_f0.hex_cc.Thm_PI_UnitaryCorollaryDerivatives_PolynomialDegreeClosure_pd_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open Formalism.FourierDecayAlt
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P.BetaSesquilinearity PI.UnitaryCorollaryDerivatives.CRH Formalism.FourierDecayAlt.P.AdmissibleLieWords Formalism.FourierDecayAlt.P.PartialDerivativeAlgebra
open scoped ContDiff Matrix ComplexConjugate
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace S7
variable {k r : ℕ}
private theorem isPolyDeg_adjugate_of_entries_isPolyDeg_one {m : ℕ} (M : Mat k r → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)
    (hM : ∀ a b, U.IsPolyDeg 1 (fun g => M g a b)) (a b : Fin (m + 1)) :
    U.IsPolyDeg m (fun g => (M g).adjugate a b) := by
  have hfun : (fun g => (M g).adjugate a b) = fun g =>
      (-1) ^ ((b : ℕ) + a) * ((M g).submatrix b.succAbove a.succAbove).det := by
    funext g
    exact Matrix.adjugate_fin_succ_eq_det_submatrix _ _ _
  rw [hfun]
  exact pd_mono (by omega) (pd_mul (pd_const _ 0) (pd_det _ fun i j => hM _ _))
end S7
namespace S7
end S7
end
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom
end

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
theorem _root_.solution (z z' : Fin (2 * r + k + 1) → ℂ) (i : Fin (2 * r + k + 1)) :
    U.IsPolyDeg r (fun g : Mat k r => PI.UnitaryGroupMassFormula.GsFr.xcofL k r z z' g i) := by
  have hst : ∀ a, (fun g : Mat k r => star ((Zhat k r z z' g).adjugate (Fin.last r) a)) =
      fun g => ((Zhat k r z z' g)ᴴ).adjugate a (Fin.last r) := by
    intro a
    funext g
    rw [← Matrix.adjugate_conjTranspose]
    rfl
  have hfun : (fun g : Mat k r => PI.UnitaryGroupMassFormula.GsFr.xcofL k r z z' g i) = fun g =>
      ∑ a ∈ Finset.univ, ((Zhat k r z z' g)ᴴ).adjugate a (Fin.last r) * fvec k r z a i := by
    funext g
    unfold PI.UnitaryGroupMassFormula.GsFr.xcofL
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← congrFun (hst a) g]
    rfl
  rw [hfun]
  exact pd_sum _ fun a _ => pd_mono (by omega)
    (pd_mul (isPolyDeg_adjugate_of_entries_isPolyDeg_one (fun g => (Zhat k r z z' g)ᴴ) (fun b c => zhat_star_pd k r z z' c b) a (Fin.last r))
      (pd_const (fvec k r z a i) 0))
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom.S7
