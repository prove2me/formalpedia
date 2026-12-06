-- Prove2me | Definitions.hex_12.hex_24.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RealSubfieldHeckeCharFinitePartEqOneStatement
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_RealSubfieldHeckeCharFinitePartEqOneStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-05T19:04:30.688995+00:00
-- url     : https://prove2.me/theorems/1224d12c-2c5a-5971-99b2-8a260ee23c40
-- title:
--   Real Subfield Hecke Char Finite Part Eq One Statement
-- statement:
--   Definitions and structural lemmas for Real Subfield Hecke Char Finite Part Eq One Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/RealSubfieldHeckeCharFinitePartEqOneStatement.lean

import Mathlib
import Definitions.hex_ec.hex_41.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RealSubfieldHeckeCharFinitePartEqOne
import Definitions.hex_42.hex_60.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EqOneOfMemLev
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host
open GlobalTheory.HeckeUnrExt
open GlobalTheory.IndefiniteRowSideFullHecke.UnitaryHeckeCharacterIdele (ideleMap ideleConj)


