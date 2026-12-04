-- Prove2me | Definitions.hex_b3.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_WeilRepresentationContinuousStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_WeilRepresentationContinuousStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T08:28:12.377345+00:00
-- url     : https://prove2.me/theorems/b31edf9d-506c-55c5-a671-ac8a43e124e5
-- title:
--   Weil Representation Continuous Statement
-- statement:
--   Definitions and structural lemmas for Weil Representation Continuous Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/WeilRepresentationContinuousStatement.lean

import Mathlib
import Definitions.hex_78.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_WeilRepresentationContinuous
import Mathlib
import Definitions.hex_b3.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsBesPosOfBesselTied
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Per MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.IndefiniteRowSideFullHecke.BesselData (hA vecA actV)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar


