-- Prove2me | solution 2 for P2M_Formalism_FourierDecayAlt_P_PBO_continuous_fsv__06dfacb8067c
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:28:46.603656+00:00
-- url     : https://prove2.me/submissions/4e1a9f1a-f8ba-420b-8e77-29aaf4b3282e

import Mathlib
import Definitions.hex_18.hex_c8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_XiBound
import Definitions.hex_59.hex_42.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormLeIntegralFsv
import Definitions.hex_71.hex_3e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegralNormLeDecay
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBO
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.YangianSpanCharacter.T Formalism.FourierDecayAlt.P5
theorem solution : Continuous (fun q : ℂ × ℂ => fsv q.1 q.2) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold fsv; first | fun_prop | continuity | measurability | simp_all | aesop)
