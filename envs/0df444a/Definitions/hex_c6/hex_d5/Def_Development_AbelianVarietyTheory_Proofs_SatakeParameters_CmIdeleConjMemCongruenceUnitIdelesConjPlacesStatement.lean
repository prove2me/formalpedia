-- Prove2me | Definitions.hex_c6.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CmIdeleConjMemCongruenceUnitIdelesConjPlacesStatement
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_CmIdeleConjMemCongruenceUnitIdelesConjPlacesStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-05T19:09:05.249569+00:00
-- url     : https://prove2.me/theorems/c6d59353-b908-5dbd-b7ba-3918a2d991f3
-- title:
--   Cm Idele Conj Mem Congruence Unit Ideles Conj Places Statement
-- statement:
--   Definitions and structural lemmas for Cm Idele Conj Mem Congruence Unit Ideles Conj Places Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CmIdeleConjMemCongruenceUnitIdelesConjPlacesStatement.lean

import Mathlib
import Definitions.hex_70.hex_86.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CmIdeleConjMemCongruenceUnitIdelesConjPlaces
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


