-- Prove2me | Definitions.hex_dc.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DiagonalAdelicEntriesCongrOneOfRatiosAtPlaceStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DiagonalAdelicEntriesCongrOneOfRatiosAtPlaceStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-07T21:19:23.603269+00:00
-- url     : https://prove2.me/theorems/dc4ea9e1-4da0-5b5a-9fe1-8c78522016d5
-- title:
--   Diagonal Adelic Entries Congr One Of Ratios At Place Statement
-- statement:
--   Definitions and structural lemmas for Diagonal Adelic Entries Congr One Of Ratios At Place Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/DiagonalAdelicEntriesCongrOneOfRatiosAtPlaceStatement.lean

import Mathlib
import Definitions.hex_a9.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DiagonalAdelicEntriesCongrOneOfRatiosAtPlace
import Mathlib
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil ValuativeRel IsLocalRing GlobalTheory.FinPl
open GlobalTheory.IndefiniteRowSideFullHecke.UnramifiedCharacter (compFin ExtUnramAt CharUnramAt)
open scoped TensorProduct Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar


