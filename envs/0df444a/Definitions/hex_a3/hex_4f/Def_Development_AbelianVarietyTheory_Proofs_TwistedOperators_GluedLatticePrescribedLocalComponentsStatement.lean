-- Prove2me | Definitions.hex_a3.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GluedLatticePrescribedLocalComponentsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_GluedLatticePrescribedLocalComponentsStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T13:43:04.578627+00:00
-- url     : https://prove2.me/theorems/a34f29e1-de20-5022-8745-0f3f659699a1
-- title:
--   Glued Lattice Prescribed Local Components Statement
-- statement:
--   Definitions and structural lemmas for Glued Lattice Prescribed Local Components Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GluedLatticePrescribedLocalComponentsStatement.lean

import Mathlib
import Definitions.hex_49.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GluedLatticePrescribedLocalComponents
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


