-- Prove2me | Definitions.hex_d0.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevelVectorSquareNormEqProdLocalVolumes
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevelVectorSquareNormEqProdLocalVolumes
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T21:51:46.678897+00:00
-- url     : https://prove2.me/theorems/d09d01c0-cb68-5d55-9c69-b48290831095
-- title:
--   Level Vector Square Norm Eq Prod Local Volumes
-- statement:
--   Definitions and structural lemmas for Level Vector Square Norm Eq Prod Local Volumes, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LevelVectorSquareNormEqProdLocalVolumes.lean

import Mathlib
import Definitions.hex_b9.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SuppInd
import Definitions.hex_71.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormSqProductDatumThetaConjugateHalfStatement
import Definitions.hex_dc.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormFiniteThetaDatumEqIndicatorProductStatement
import Definitions.hex_2d.hex_72.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LowerZeroUpperBlockIndicatorSqSumEqCardStatement
import Definitions.hex_dc.hex_29.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TypePlacesDisjointTwistPlacesStatement
import Definitions.hex_5c.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_RealLowestKTypeCoeffSquareIntegrable
import Definitions.hex_e6.hex_b8.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_HalfLinearCocycle
import Definitions.hex_c1.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_LocalIntegralGL
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
open GlobalTheory.LiftRows
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues GlobalTheory.AdelicScalar
open Formalism.L2.DIV (kP Pl LevelP)
open Classical
namespace GlobalTheory.LevelVecNorm
end GlobalTheory.LevelVecNorm


