-- Prove2me | Definitions.hex_00.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselDoubleStepLinearInSecondDatum
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselDoubleStepLinearInSecondDatum
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T21:18:44.231975+00:00
-- url     : https://prove2.me/theorems/009653dd-85fc-50f5-bd5b-23bf1f53e1d2
-- title:
--   Bessel Double Step Linear In Second Datum
-- statement:
--   Definitions and structural lemmas for Bessel Double Step Linear In Second Datum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/BesselDoubleStepLinearInSecondDatum.lean

import Mathlib
import Definitions.hex_3e.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ValueDoubleExact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil ValuativeRel IsLocalRing
open GlobalTheory.IndefiniteRowSideFullHecke.UnramifiedCharacter (compFin ExtUnramAt CharUnramAt)
open scoped TensorProduct Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.AppendedVectorData (lastKer lastPair)
open GlobalTheory.FinPl
namespace GlobalTheory.DoubleStep
end GlobalTheory.DoubleStep


