-- Prove2me | Definitions.hex_99.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LevelAveragesThetaPairZeroWithoutCharacterStatement
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LevelAveragesThetaPairZeroWithoutCharacterStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T17:46:20.799719+00:00
-- url     : https://prove2.me/theorems/998df4fa-d200-53c5-b666-fe76c5d5eee4
-- title:
--   Level Averages Theta Pair Zero Without Character Statement
-- statement:
--   Definitions and structural lemmas for Level Averages Theta Pair Zero Without Character Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LevelAveragesThetaPairZeroWithoutCharacterStatement.lean

import Mathlib
import Definitions.hex_1a.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LevelAveragesThetaPairZeroWithoutCharacter
import Definitions.hex_36.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HeisOAdd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.DownLift
open GlobalTheory.DownLift.GenFinite


