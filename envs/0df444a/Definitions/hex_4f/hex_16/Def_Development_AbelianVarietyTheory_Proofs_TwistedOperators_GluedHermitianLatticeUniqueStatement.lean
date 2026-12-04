-- Prove2me | Definitions.hex_4f.hex_16.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GluedHermitianLatticeUniqueStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_GluedHermitianLatticeUniqueStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T20:21:25.781624+00:00
-- url     : https://prove2.me/theorems/4f1630a4-8cce-57c1-9255-74b40271d75e
-- title:
--   Glued Hermitian Lattice Unique Statement
-- statement:
--   Definitions and structural lemmas for Glued Hermitian Lattice Unique Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GluedHermitianLatticeUniqueStatement.lean

import Mathlib
import Definitions.hex_8d.hex_52.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GluedHermitianLatticeUnique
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


