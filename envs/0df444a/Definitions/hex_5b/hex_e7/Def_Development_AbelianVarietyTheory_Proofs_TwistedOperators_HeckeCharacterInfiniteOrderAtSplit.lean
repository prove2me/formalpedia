-- Prove2me | Definitions.hex_5b.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeCharacterInfiniteOrderAtSplit
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeCharacterInfiniteOrderAtSplit
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T11:38:25.62268+00:00
-- url     : https://prove2.me/theorems/5be7e44b-c914-52fa-96af-10cce2a646af
-- title:
--   Hecke Character Infinite Order At Split
-- statement:
--   Definitions and structural lemmas for Hecke Character Infinite Order At Split, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HeckeCharacterInfiniteOrderAtSplit.lean

import Mathlib
import Definitions.hex_b8.hex_54.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_IteratedLiftChains
import Definitions.hex_61.hex_19.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CharacterValueAtT
import Definitions.hex_cc.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterUnramifiedAeAndExistsLevel
import Definitions.hex_0b.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalIdeleSndSelf
import Definitions.hex_b8.hex_68.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NonemptyEquivOfMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Links
open GlobalTheory.IndefiniteRowSideFullHecke.IteratedLiftChains GlobalTheory.PRep GlobalTheory.LFun
open Formalism.UG (IsCommensurated Hecke)
open Formalism.MainNotions.SchurIrreducible (IsSplit)
namespace GlobalTheory.SplitValue
open WithZero GlobalTheory.CharVal GlobalTheory.Formalism.L2.Col.HostOk
end GlobalTheory.SplitValue


