-- Prove2me | Definitions.hex_70.hex_86.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CmIdeleConjMemCongruenceUnitIdelesConjPlaces
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_CmIdeleConjMemCongruenceUnitIdelesConjPlaces
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T11:02:23.930994+00:00
-- url     : https://prove2.me/theorems/70867c61-ee8b-5afb-ac74-5a95dd27e3b1
-- title:
--   Cm Idele Conj Mem Congruence Unit Ideles Conj Places
-- statement:
--   Definitions and structural lemmas for Cm Idele Conj Mem Congruence Unit Ideles Conj Places, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CmIdeleConjMemCongruenceUnitIdelesConjPlaces.lean

import Mathlib
import Definitions.hex_42.hex_60.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EqOneOfMemLev
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host
open GlobalTheory.HeckeUnrExt
open GlobalTheory.IndefiniteRowSideFullHecke.UnitaryHeckeCharacterIdele (ideleMap ideleConj finiteCompletionMap)
namespace GlobalTheory.HeckeConjLev
end GlobalTheory.HeckeConjLev


