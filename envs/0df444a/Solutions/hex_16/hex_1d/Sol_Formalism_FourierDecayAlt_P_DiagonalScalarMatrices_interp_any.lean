-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.DiagonalScalarMatrices.interp_any
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T16:47:49.212081+00:00
-- url     : https://prove2.me/submissions/abfca10f-69c9-4a16-8cfa-0cbcd5c3e9e3

import Definitions.hex_63.hex_ed.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CastVMulVecLift
import Definitions.hex_2c.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DetCornerMatrixLevelZero
import Definitions.hex_1e.hex_2f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeadWeightAtOfExists

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Finset
open scoped ComplexConjugate ComplexOrder
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.DiagonalScalarMatrices
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.Dx2.DF
namespace Formalism.FourierDecayAlt.P.DiagonalScalarMatrices
theorem _root_.solution {ι : Type} [Fintype ι] (node : ι → ℂ) (hinj : Function.Injective node) (f : ι → ℂ) :
    ∃ q : Polynomial ℂ, ∀ i, q.eval (node i) = f i := by
  classical
  refine ⟨Lagrange.interpolate Finset.univ node f, fun i => ?_⟩
  exact Lagrange.eval_interpolate_at_node f hinj.injOn (Finset.mem_univ i)
end Formalism.FourierDecayAlt.P.DiagonalScalarMatrices
