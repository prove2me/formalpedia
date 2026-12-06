-- Prove2me | Definitions.hex_08.hex_57.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalLatticeIndexCartanDecompositionEqNormPowStatement
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalLatticeIndexCartanDecompositionEqNormPowStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T04:56:36.300542+00:00
-- url     : https://prove2.me/theorems/0857c6e2-5705-57d8-8e5a-38220e91ca79
-- title:
--   Local Lattice Index Cartan Decomposition Eq Norm Pow Statement
-- statement:
--   Definitions and structural lemmas for Local Lattice Index Cartan Decomposition Eq Norm Pow Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LocalLatticeIndexCartanDecompositionEqNormPowStatement.lean

import Mathlib
import Definitions.hex_b3.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalLatticeIndexCartanDecompositionEqNormPow
import Mathlib
import Definitions.hex_14.hex_50.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IdxAt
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
open GlobalTheory.RawLift
open Formalism.UG (IsUnifV qV IsUnramInv GU KU IsInertAt)
open Formalism.MainNotions.SchurIrreducible (IsSplit)
open GlobalTheory.LFun (IsSplitChart IsInertChart KGL)
open GlobalTheory.AdelicU


