-- Prove2me | Definitions.hex_18.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocalLatticeEqIffIdempotentComponentsOverStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocalLatticeEqIffIdempotentComponentsOverStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T10:54:48.209623+00:00
-- url     : https://prove2.me/theorems/18e8ad77-46f8-5e42-9a6b-f39dbe99926a
-- title:
--   Local Lattice Eq Iff Idempotent Components Over Statement
-- statement:
--   Definitions and structural lemmas for Local Lattice Eq Iff Idempotent Components Over Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LocalLatticeEqIffIdempotentComponentsOverStatement.lean

import Mathlib
import Definitions.hex_4a.hex_29.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocalLatticeEqIffIdempotentComponentsOver
import Mathlib
import Definitions.hex_c1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemHatIffOfSelfDual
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


