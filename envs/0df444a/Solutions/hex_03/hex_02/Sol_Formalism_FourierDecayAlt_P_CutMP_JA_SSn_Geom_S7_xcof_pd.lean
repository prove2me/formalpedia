-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom.S7.xcof_pd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T00:15:51.04393+00:00
-- url     : https://prove2.me/submissions/f3f167fb-e2df-44a5-8c0c-51f81253bd1e

import Definitions.hex_5c.hex_4c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnGeomUBLTools
import Definitions.hex_82.hex_a7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnGeomUBL
import Theorems.hex_8c.hex_75.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_S7_adj_pd
import Theorems.hex_cd.hex_39.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_S7_gmv_pd
import Theorems.hex_83.hex_33.Thm_Formalism_FourierDecayAlt_P_PartialDerivativeAlgebra_pd_mul
import Theorems.hex_7f.hex_fd.Thm_Formalism_FourierDecayAlt_P_PartialDerivativeAlgebra_pd_sum
import Theorems.hex_ab.hex_fd.Thm_PI_UnitaryCorollaryDerivatives_PolynomialDegreeClosure_pd_mul
import Theorems.hex_f0.hex_cc.Thm_PI_UnitaryCorollaryDerivatives_PolynomialDegreeClosure_pd_sum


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
theorem _root_.solution (z z' : Fin (2 * r + k + 1) → ℂ) (i : Fin (2 * r + k + 1)) :
    U.IsPolyDeg (r + 1) (fun g : Mat k r => PI.UnitaryGroupMassFormula.GsFr.xcof k r z z' g i) := by
  have hfun : (fun g : Mat k r => PI.UnitaryGroupMassFormula.GsFr.xcof k r z z' g i) = fun g =>
      ∑ b ∈ Finset.univ, (Zhat k r z z' g).adjugate b (Fin.last r) * (g *ᵥ fvec k r z' b) i := by
    funext g
    unfold PI.UnitaryGroupMassFormula.GsFr.xcof
    exact Finset.sum_apply _ _ _
  rw [hfun]
  exact pd_sum _ fun b _ => pd_mul (adj_pd z z' b (Fin.last r)) (gmv_pd _ i)
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom.S7
