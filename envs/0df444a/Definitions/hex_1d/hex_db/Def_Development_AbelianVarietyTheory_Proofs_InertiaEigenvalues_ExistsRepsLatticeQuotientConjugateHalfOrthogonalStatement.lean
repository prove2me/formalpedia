-- Prove2me | Definitions.hex_1d.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsRepsLatticeQuotientConjugateHalfOrthogonalStatement
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsRepsLatticeQuotientConjugateHalfOrthogonalStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T15:58:11.361578+00:00
-- url     : https://prove2.me/theorems/1ddb0c2c-1876-5f92-aa6c-f2f766031713
-- title:
--   Exists Reps Lattice Quotient Conjugate Half Orthogonal Statement
-- statement:
--   Definitions and structural lemmas for Exists Reps Lattice Quotient Conjugate Half Orthogonal Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsRepsLatticeQuotientConjugateHalfOrthogonalStatement.lean

import Mathlib
import Definitions.hex_c4.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsRepsLatticeQuotientConjugateHalfOrthogonal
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


