-- Prove2me | Definitions.hex_07.hex_be.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_VacuumIdentityConstantsCoverOfDominantPins
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_VacuumIdentityConstantsCoverOfDominantPins
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-10T12:26:50.965173+00:00
-- url     : https://prove2.me/theorems/07befb6f-d847-5cd0-af71-34138bbd9379
-- title:
--   Vacuum Identity Constants Cover Of Dominant Pins
-- statement:
--   Definitions and structural lemmas for Vacuum Identity Constants Cover Of Dominant Pins, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/VacuumIdentityConstantsCoverOfDominantPins.lean

import Mathlib
import Definitions.hex_2a.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ValRingLocRing
import Definitions.hex_ba.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsVacuumIdentityConstantsUniformisedCoverStatement
import Definitions.hex_5c.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UniformisedCoverInvPhaseConstantsNormalisedDominStatement
import Definitions.hex_4b.hex_64.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoverConstantsUniqueOnDictionaryComponentsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.AdTh GlobalTheory.ClsVal
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level Host
open GlobalTheory.SW hiding Level IsSB
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open GlobalTheory.SingleDatum GlobalTheory.CoverRead
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
open GlobalTheory.LevelSeries
namespace GlobalTheory.LevelSeries
end GlobalTheory.LevelSeries


