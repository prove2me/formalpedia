-- Prove2me | Definitions.hex_f0.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExtensionByZeroMapsCompletedHomLattice
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExtensionByZeroMapsCompletedHomLattice
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-08T01:32:24.352834+00:00
-- url     : https://prove2.me/theorems/f06ea43d-d28f-5f44-868c-627bb6c3c23c
-- title:
--   Extension By Zero Maps Completed Hom Lattice
-- statement:
--   Definitions and structural lemmas for Extension By Zero Maps Completed Hom Lattice, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExtensionByZeroMapsCompletedHomLattice.lean

import Mathlib
import Definitions.hex_86.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LatIndLastKerRow
import Definitions.hex_ce.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExtendByZeroMemCompletedLatticeSource
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer GlobalTheory.MixModel GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil GlobalTheory.SeeSaw ValuativeRel IsLocalRing Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.AppendedVectorData (lastKer InDual)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.FinPl.ExtZeroLat
variable {D : D7}
end GlobalTheory.FinPl.ExtZeroLat
end


