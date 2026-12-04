-- Prove2me | Definitions.hex_0e.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GluedLatticeSelfDualPrimitiveMeetStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_GluedLatticeSelfDualPrimitiveMeetStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T18:49:09.005475+00:00
-- url     : https://prove2.me/theorems/0ea8a531-d9d4-57ef-911c-2261140fe089
-- title:
--   Glued Lattice Self Dual Primitive Meet Statement
-- statement:
--   Definitions and structural lemmas for Glued Lattice Self Dual Primitive Meet Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GluedLatticeSelfDualPrimitiveMeetStatement.lean

import Mathlib
import Definitions.hex_f9.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GluedLatticeSelfDualPrimitiveMeet
import Mathlib
import Definitions.hex_e8.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemHatGlueLatIffDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain Matrix
open Formalism.L2.DIV (Pl)
open Formalism.IndefR.Lev (EAf)
open Formalism.IndefR.Datum (IsSelfDualC)
open GlobalTheory.IndefiniteRowSideFullHecke.FlatSpaceComponents GlobalTheory.AdIsom
attribute [local instance] Formalism.BasicNotions.Host.cmStar


