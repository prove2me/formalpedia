-- Prove2me | Definitions.hex_bd.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaCoefficientIsSchwartzBruhatUniformSplitStatement
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaCoefficientIsSchwartzBruhatUniformSplitStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T15:55:43.970153+00:00
-- url     : https://prove2.me/theorems/bdb4d069-4bf3-5830-bd3d-bbb96a8be515
-- title:
--   Theta Coefficient Is Schwartz Bruhat Uniform Split Statement
-- statement:
--   Definitions and structural lemmas for Theta Coefficient Is Schwartz Bruhat Uniform Split Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ThetaCoefficientIsSchwartzBruhatUniformSplitStatement.lean

import Mathlib
import Definitions.hex_22.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaCoefficientIsSchwartzBruhatUniformSplit
import Definitions.hex_41.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasShape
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
open GlobalTheory.DownLift.SplitCoef


