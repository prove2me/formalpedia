-- Prove2me | Definitions.hex_77.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteFourierExpansionConjugateHalfSplitPlaceStatement
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteFourierExpansionConjugateHalfSplitPlaceStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T21:04:51.630772+00:00
-- url     : https://prove2.me/theorems/773a5312-a69b-562e-9852-7a69d23fc807
-- title:
--   Finite Fourier Expansion Conjugate Half Split Place Statement
-- statement:
--   Definitions and structural lemmas for Finite Fourier Expansion Conjugate Half Split Place Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FiniteFourierExpansionConjugateHalfSplitPlaceStatement.lean

import Mathlib
import Definitions.hex_17.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteFourierExpansionConjugateHalfSplitPlace
import Definitions.hex_2a.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RankWeightComponentEq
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
open GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting (FinPl idem SplitProj IsIdemOf IsProjAt adjCo grpCo frCo)
open GlobalTheory.DownLift.GenSplit


