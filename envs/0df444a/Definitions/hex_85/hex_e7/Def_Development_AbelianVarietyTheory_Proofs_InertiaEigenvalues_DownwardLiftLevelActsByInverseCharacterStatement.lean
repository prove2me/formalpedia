-- Prove2me | Definitions.hex_85.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DownwardLiftLevelActsByInverseCharacterStatement
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DownwardLiftLevelActsByInverseCharacterStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T13:52:17.155595+00:00
-- url     : https://prove2.me/theorems/85e73d45-11ff-5c67-8b5a-9c083ee0ee33
-- title:
--   Downward Lift Level Acts By Inverse Character Statement
-- statement:
--   Definitions and structural lemmas for Downward Lift Level Acts By Inverse Character Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DownwardLiftLevelActsByInverseCharacterStatement.lean

import Mathlib
import Definitions.hex_19.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DownwardLiftLevelActsByInverseCharacter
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


