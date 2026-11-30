-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx3.smul_mkPair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T16:52:25.43108+00:00
-- url     : https://prove2.me/submissions/b6766018-f251-4e03-a376-b93f19e27f70

import Definitions.hex_d1.hex_a7.Def_Formalism_HermitianCurvature_StatementNF
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_f2.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelCoordinatesCommute
import Definitions.hex_d6.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterpolationInverseMatrixSumIdentity
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open Matrix Finset Polynomial
open Matrix Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx3
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.NF Formalism.FourierDecayAlt.P.NFx1
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P.NFx3
theorem _root_.solution {V : Type*} [AddCommGroup V] [Module ℂ V] (s : ℂ) (a b : Module.End ℂ V) :
    s • Q.mkP a b = Q.mkP (s • a) ((starRingEnd ℂ) s • b) := by
  rw [Algebra.smul_def, APL.algebraMap_Pr]
  simp only [Q.mkP, Algebra.algebraMap_eq_smul_one]
  refine Prod.ext ?_ ?_
  · show s • (1 : Module.End ℂ V) * a = s • a
    rw [smul_mul_assoc, one_mul]
  · show (starRingEnd ℂ) s • (1 : (Module.End ℂ V)ᵐᵒᵖ) * MulOpposite.op b = (starRingEnd ℂ) s • MulOpposite.op b
    apply MulOpposite.unop_injective
    simp [mul_smul_comm]
end Formalism.FourierDecayAlt.P.NFx3
