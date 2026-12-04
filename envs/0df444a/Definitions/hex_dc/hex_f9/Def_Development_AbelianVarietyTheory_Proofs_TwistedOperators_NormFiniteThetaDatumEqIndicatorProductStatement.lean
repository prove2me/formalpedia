-- Prove2me | Definitions.hex_dc.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormFiniteThetaDatumEqIndicatorProductStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormFiniteThetaDatumEqIndicatorProductStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T01:33:24.156523+00:00
-- url     : https://prove2.me/theorems/dcf979a6-0e0a-51a0-b7f0-de9b67c89211
-- title:
--   Norm Finite Theta Datum Eq Indicator Product Statement
-- statement:
--   Definitions and structural lemmas for Norm Finite Theta Datum Eq Indicator Product Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/NormFiniteThetaDatumEqIndicatorProductStatement.lean

import Mathlib
import Definitions.hex_94.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormFiniteThetaDatumEqIndicatorProduct
import Mathlib
import Definitions.hex_b9.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SuppInd
import Definitions.hex_5c.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_RealLowestKTypeCoeffSquareIntegrable
import Definitions.hex_e6.hex_b8.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_HalfLinearCocycle
import Definitions.hex_c1.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_LocalIntegralGL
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


