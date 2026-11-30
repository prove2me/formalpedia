-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx3.kapOf_apply
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T03:21:05.017943+00:00
-- url     : https://prove2.me/submissions/be6c26fa-f5e7-4abe-b2b6-47f95602ce2a

import Definitions.hex_d6.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterpolationInverseMatrixSumIdentity
import Definitions.hex_f2.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelCoordinatesCommute
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_d1.hex_a7.Def_Formalism_HermitianCurvature_StatementNF
import Mathlib.Tactic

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
theorem _root_.solution (Pj : ι → Module.End ℂ V) (hs : ∑ i, Pj i = 1)
    (ho : ∀ i j, Pj i * Pj j = if i = j then Pj i else 0) (f : ι → ℂ) :
    kapOf Pj hs ho f = Q.mkP (∑ i, f i • Pj i) (∑ i, star (f i) • Pj i)  := by
  intros
  rfl

