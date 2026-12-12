-- Prove2me | Definitions.hex_89.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelSetWittFrameSchwartzBound
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelSetWittFrameSchwartzBound
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T07:28:58.078976+00:00
-- url     : https://prove2.me/theorems/89edf5e5-b176-5e04-be97-e2f40609d3d1
-- title:
--   Siegel Set Witt Frame Schwartz Bound
-- statement:
--   Definitions and structural lemmas for Siegel Set Witt Frame Schwartz Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelSetWittFrameSchwartzBound.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_d6.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvIInfScaleMul
import Definitions.hex_ea.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPointwiseArchimedeanDecayBoundStatement
import Definitions.hex_3e.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicThetaSumNormLePolynomialScale
import Definitions.hex_0c.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittFrameDarbouxCoordinatesStatement
import Definitions.hex_79.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxCoordsRationalPointsStatement
import Definitions.hex_c2.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusActionModelCoordinatesStatement
import Definitions.hex_04.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzThetaPolynomialGrowthStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped Classical
namespace GlobalTheory.TorusTheta
end GlobalTheory.TorusTheta
namespace GlobalTheory.TorusTheta
end GlobalTheory.TorusTheta


