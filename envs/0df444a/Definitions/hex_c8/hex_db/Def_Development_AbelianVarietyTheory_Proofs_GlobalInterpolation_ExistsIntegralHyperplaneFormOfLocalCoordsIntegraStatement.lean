-- Prove2me | Definitions.hex_c8.hex_db.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsIntegralHyperplaneFormOfLocalCoordsIntegraStatement
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsIntegralHyperplaneFormOfLocalCoordsIntegraStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T14:02:54.766402+00:00
-- url     : https://prove2.me/theorems/c8db126a-f213-5d4b-8657-3c6d498ab085
-- title:
--   Exists Integral Hyperplane Form Of Local Coords Integra Statement
-- statement:
--   Definitions and structural lemmas for Exists Integral Hyperplane Form Of Local Coords Integra Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsIntegralHyperplaneFormOfLocalCoordsIntegraStatement.lean

import Mathlib
import Definitions.hex_6b.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsIntegralHyperplaneFormOfLocalCoordsIntegra
import Definitions.hex_3a.hex_56.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CoP
import Definitions.hex_01.hex_50.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LocalBasisRepLatticeIntegralCoordsSpecStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar


