-- Prove2me | Definitions.hex_1f.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KernelThetaSeriesSpanOverClassRepresentativesStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_KernelThetaSeriesSpanOverClassRepresentativesStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-10T11:28:47.268167+00:00
-- url     : https://prove2.me/theorems/1f8f77c8-98c1-5a56-bbd0-4a3f952cbbd4
-- title:
--   Kernel Theta Series Span Over Class Representatives Statement
-- statement:
--   Definitions and structural lemmas for Kernel Theta Series Span Over Class Representatives Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KernelThetaSeriesSpanOverClassRepresentativesStatement.lean

import Mathlib
import Definitions.hex_fe.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KernelThetaSeriesSpanOverClassRepresentatives
import Definitions.hex_b2.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KerDatTuple
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_36.hex_b1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsDeltaDelAtOwnAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree
open Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT Formalism.IndefR.Datum Formalism.IndefR.Lev
open GlobalTheory.FormTies GlobalTheory.OnTies GlobalTheory.TraceClassRank
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.OnCmp GlobalTheory.BigOn GlobalTheory.RealIndexBound


