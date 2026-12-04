-- Prove2me | Definitions.hex_60.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsSplitPrimeAvoiding
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsSplitPrimeAvoiding
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T11:38:51.216985+00:00
-- url     : https://prove2.me/theorems/60d10303-4a3f-581d-8f76-ff791ba72c3f
-- title:
--   Exists Split Prime Avoiding
-- statement:
--   Definitions and structural lemmas for Exists Split Prime Avoiding, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsSplitPrimeAvoiding.lean

import Mathlib
import Definitions.hex_b8.hex_54.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_IteratedLiftChains
import Definitions.hex_56.hex_64.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AbsNormEqOfNcardPlacesOver
import Definitions.hex_bc.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardEqNcardPrimesOver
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
namespace GlobalTheory.SplitChoice
end GlobalTheory.SplitChoice


