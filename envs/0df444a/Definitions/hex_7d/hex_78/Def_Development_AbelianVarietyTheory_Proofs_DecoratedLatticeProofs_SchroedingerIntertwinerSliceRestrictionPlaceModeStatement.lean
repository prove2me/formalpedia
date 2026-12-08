-- Prove2me | Definitions.hex_7d.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SchroedingerIntertwinerSliceRestrictionPlaceModeStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SchroedingerIntertwinerSliceRestrictionPlaceModeStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-08T01:32:30.92029+00:00
-- url     : https://prove2.me/theorems/7d78cbee-2b15-5891-a62d-cccd7d3f1bfd
-- title:
--   Schroedinger Intertwiner Slice Restriction Place Mode Statement
-- statement:
--   Definitions and structural lemmas for Schroedinger Intertwiner Slice Restriction Place Mode Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SchroedingerIntertwinerSliceRestrictionPlaceModeStatement.lean

import Mathlib
import Definitions.hex_7d.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SchroedingerIntertwinerSliceRestrictionPlaceMode
import Mathlib
import Definitions.hex_86.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LatIndLastKerRow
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


