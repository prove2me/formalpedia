-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.CutMP.JA.BStar.evD_cjD
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T10:53:29.445947+00:00
-- url     : https://prove2.me/submissions/0ad35712-cf56-48d0-9ae1-053f44903a3c

import Definitions.hex_63.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJA
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Definitions.hex_a4.hex_eb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABStar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.BStar
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.P.MAx2.Adj Formalism.FourierDecayAlt.P.MAx1.An MeasureTheory
open scoped ComplexConjugate
noncomputable section
variable (P : M.Par)
theorem solution (β : (DQ P).R) (q : Qp P.r P.TT) : evD P q (cjD P β) = conj (evD P q β) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
