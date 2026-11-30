-- Prove2me | Definitions.hex_34.hex_72.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_SchurDecayBounds_NormIdSet
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_SchurDecayBounds_NormIdSet
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-30T16:01:10.984563+00:00
-- url     : https://prove2.me/theorems/34725f6c-36e9-5a2a-96ed-96cb7d43f9c6
-- title:
--   Norm Id Set
-- statement:
--   Definitions and structural lemmas for Norm Id Set, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BesselDecayBounds/SchurDecayBounds/NormIdSet.lean

import Definitions.hex_2a.hex_32.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_SchurDecayBounds_NormIdSm
import Definitions.hex_3a.hex_4f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DoubleBoundAndExtensionOfSmooth
import Definitions.hex_7c.hex_a0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_BesselLine_ConvMeas
import Definitions.hex_6d.hex_d0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_BesselLine_ConvPi
import Definitions.hex_b8.hex_a6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_BesselLine_ConvGrp
import Definitions.hex_23.hex_8d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_BesselLine_ConvSig
import Definitions.hex_91.hex_b9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_BesselLine_ConvPsi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal
noncomputable section
namespace PI.WBL.NIS
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions PI.BesselLine PI.WBL PI.WBL.FSW Formalism.MainNotions.InverseNormDecayBounds Formalism.MainNotions.BridgeLemma₄
variable {k r : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
end PI.WBL.NIS


