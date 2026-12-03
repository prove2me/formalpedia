-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.NFx3.kapOf_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T05:04:31.268152+00:00
-- url     : https://prove2.me/submissions/5ad76263-b8d5-4025-9188-d8cee8e5618f

import Definitions.hex_d1.hex_a7.Def_Formalism_HermitianCurvature_StatementNF
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_f2.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelCoordinatesCommute
import Definitions.hex_d6.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterpolationInverseMatrixSumIdentity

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
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
namespace Formalism.FourierDecayAlt.P.NFx3
theorem _root_.solution (Pj : ι → Module.End ℂ V) (hs : ∑ i, Pj i = 1)
    (ho : ∀ i j, Pj i * Pj j = if i = j then Pj i else 0) (f : ι → ℂ) :
    kapOf Pj hs ho f = Q.mkP (∑ i, f i • Pj i) (∑ i, star (f i) • Pj i) := rfl
end Formalism.FourierDecayAlt.P.NFx3
