-- Prove2me | Definitions.hex_84.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaLiftAdjointKeepsSphericalPartsOffTupleStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaLiftAdjointKeepsSphericalPartsOffTupleStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T12:57:38.083294+00:00
-- url     : https://prove2.me/theorems/844fa30f-a8f7-5f56-856b-32b24b383176
-- title:
--   Theta Lift Adjoint Keeps Spherical Parts Off Tuple Statement
-- statement:
--   Definitions and structural lemmas for Theta Lift Adjoint Keeps Spherical Parts Off Tuple Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ThetaLiftAdjointKeepsSphericalPartsOffTupleStatement.lean

import Mathlib
import Definitions.hex_95.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaLiftAdjointKeepsSphericalPartsOffTuple
import Definitions.hex_5c.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_RealLowestKTypeCoeffSquareIntegrable
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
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


