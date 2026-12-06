-- Prove2me | Definitions.hex_0c.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaFunctionMemSpanLevelTypeDifferencesStatement
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaFunctionMemSpanLevelTypeDifferencesStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-05T18:58:30.22332+00:00
-- url     : https://prove2.me/theorems/0cb77f4b-e3e4-5380-b06d-26ff1feb691f
-- title:
--   Theta Function Mem Span Level Type Differences Statement
-- statement:
--   Definitions and structural lemmas for Theta Function Mem Span Level Type Differences Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ThetaFunctionMemSpanLevelTypeDifferencesStatement.lean

import Mathlib
import Definitions.hex_92.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaFunctionMemSpanLevelTypeDifferences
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


