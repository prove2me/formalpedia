-- Prove2me | Definitions.hex_02.hex_83.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PrimitiveLatticeGluedFromIntersectionStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_PrimitiveLatticeGluedFromIntersectionStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T10:56:50.105468+00:00
-- url     : https://prove2.me/theorems/028359aa-ba4a-5711-a1b8-53d6534caf4e
-- title:
--   Primitive Lattice Glued From Intersection Statement
-- statement:
--   Definitions and structural lemmas for Primitive Lattice Glued From Intersection Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PrimitiveLatticeGluedFromIntersectionStatement.lean

import Mathlib
import Definitions.hex_b4.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PrimitiveLatticeGluedFromIntersection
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


