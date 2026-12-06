-- Prove2me | Definitions.hex_4b.hex_63.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CmArcDatumFamilyFunctionalBoundedLinearOnCuspFor
-- name    : Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CmArcDatumFamilyFunctionalBoundedLinearOnCuspFor
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-05T21:05:19.512192+00:00
-- url     : https://prove2.me/theorems/4b63863a-01ad-57b7-8f1a-d178e2a5e21e
-- title:
--   Cm Arc Datum Family Functional Bounded Linear On Cusp For
-- statement:
--   Definitions and structural lemmas for Cm Arc Datum Family Functional Bounded Linear On Cusp For, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/CmArcDatumFamilyFunctionalBoundedLinearOnCuspFor.lean

import Mathlib
import Definitions.hex_25.hex_64.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_CarchAt
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_GamAt
import Definitions.hex_b9.hex_6b.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_QatOfBridgeAlt
import Definitions.hex_f5.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_RecConj
import Definitions.hex_1c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_NumericalConsequencesOfPins
import Definitions.hex_aa.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_NormCmArcCoefficientFunctionalLeStatement
import Definitions.hex_19.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CmValueLineLengthConjEqStatement
import Definitions.hex_fd.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_NdegLineOptionLe
import Definitions.hex_58.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CmArcDatumFunctionalFiniteIntegralityBoundStatement
import Definitions.hex_b7.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ArcDatumCoefficientFunctionalLinearDegree
import Definitions.hex_89.hex_48.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LamDegreeParameters
import Definitions.hex_73.hex_43.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ModelsAtOfGoodLevel
import Definitions.hex_8c.hex_51.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TransvInOfHasPrinc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FreeQuotientRank
open Formalism.L2.Pj Formalism.L2.Pj.QAt Formalism.MainNotions Formalism.BasicNotions Formalism.L2.LamCM GlobalTheory.ArcCM
namespace GlobalTheory.ArcCM.RunNum
end GlobalTheory.ArcCM.RunNum
namespace GlobalTheory.ArcCM
open RunNum
end GlobalTheory.ArcCM


