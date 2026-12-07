-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.CutSH.opc_cc_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T11:32:55.566478+00:00
-- url     : https://prove2.me/submissions/984a32f1-ba4b-4469-a122-55a4f2e0d6c2

import Definitions.hex_66.hex_87.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSH2
import Definitions.hex_d3.hex_d5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSHFamAlg
import Definitions.hex_2c.hex_f6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSHFamDeriv
import Definitions.hex_9b.hex_e6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSHRepLin
import Definitions.hex_4f.hex_6b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSHCellTie
import Definitions.hex_ff.hex_95.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSHFamJFDeriv
import Definitions.hex_e5.hex_8f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSHOpClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ContDiff Topology
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSH
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P.PBH
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] {P : M.Par}
theorem solution (j : ℕ) (hj : j + 1 ≤ P.r) (t : ℂ) (c : Fin (P.r - (j + 1)) → ℂ) :
    cc (P := P) j hj t c ⟨0, by omega⟩ = t := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
