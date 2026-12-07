-- Prove2me | Definitions.hex_2d.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsHeckeOperatorsRowsIntertwineThetaLiftsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsHeckeOperatorsRowsIntertwineThetaLiftsStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T14:02:16.754568+00:00
-- url     : https://prove2.me/theorems/2d7ecee9-89bf-5f18-947b-b1c6638d30df
-- title:
--   Exists Hecke Operators Rows Intertwine Theta Lifts Statement
-- statement:
--   Definitions and structural lemmas for Exists Hecke Operators Rows Intertwine Theta Lifts Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsHeckeOperatorsRowsIntertwineThetaLiftsStatement.lean

import Mathlib
import Definitions.hex_b6.hex_70.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsHeckeOperatorsRowsIntertwineThetaLifts
import Definitions.hex_1a.hex_84.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GoodGeneric
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_be.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HarishChandraFinite_65ac4ed5c44bce9e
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
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
open GlobalTheory.Hk3
attribute [local instance] Formalism.BasicNotions.Host.cmStar


