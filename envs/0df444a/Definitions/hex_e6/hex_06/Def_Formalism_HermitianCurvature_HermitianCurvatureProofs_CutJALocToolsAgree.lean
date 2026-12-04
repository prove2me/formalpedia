-- Prove2me | Definitions.hex_e6.hex_06.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJALocToolsAgree
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJALocToolsAgree
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T17:51:46.092391+00:00
-- url     : https://prove2.me/theorems/e606ab36-2a60-5cc4-8514-fadd0fbfecf2
-- title:
--   Cut JALoc Tools Agree
-- statement:
--   Definitions and structural lemmas for Cut JALoc Tools Agree, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJALocToolsAgree.lean

import Definitions.hex_67.hex_5b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_cut_JA_LocLemmas
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_44.hex_b3.Thm_Formalism_FourierDecayAlt_P_UnipotentUpperFacts_agree

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
noncomputable section
namespace Formalism.FourierDecayAlt.P.CutMP.JA.LT
open NumberField Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA
section agree
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
def agNN (p : B.SS k r) : B.SS k r :=
  ((Matrix.of.symm (1 : B.Mat k r), p.1.2), (Matrix.of.symm (1 : B.Mat k r), p.2.2))
def agN (p : B.SS k r) : B.SS k r :=
  ((Matrix.of.symm (1 : B.Mat k r), p.1.2), (Matrix.of.symm (1 : B.Mat k r), Matrix.of.symm (1 : B.Mat k r)))
variable [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
end agree
end Formalism.FourierDecayAlt.P.CutMP.JA.LT
end


