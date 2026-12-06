-- Prove2me | Definitions.hex_67.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RealLowestKTypeOfExtremalVectorCaseStatement
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RealLowestKTypeOfExtremalVectorCaseStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-05T20:09:37.255214+00:00
-- url     : https://prove2.me/theorems/6703e34a-0f77-54cb-8718-f99dcc93d13c
-- title:
--   Real Lowest KType Of Extremal Vector Case Statement
-- statement:
--   Definitions and structural lemmas for Real Lowest KType Of Extremal Vector Case Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RealLowestKTypeOfExtremalVectorCaseStatement.lean

import Mathlib
import Definitions.hex_06.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RealLowestKTypeOfExtremalVectorCase
import Definitions.hex_ef.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LengthPosOfPosDef
import Definitions.hex_b1.hex_75.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdjFormula
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_5e.hex_ae.Def_Formalism_LocalToGlobal_IndefiniteReal_ExistsChosenExtremalVector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.RawLift


