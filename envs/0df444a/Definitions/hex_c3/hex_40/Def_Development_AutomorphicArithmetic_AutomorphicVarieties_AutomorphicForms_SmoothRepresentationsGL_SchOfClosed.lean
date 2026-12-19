-- Prove2me | Definitions.hex_c3.hex_40.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SmoothRepresentationsGL_SchOfClosed
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SmoothRepresentationsGL_SchOfClosed
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-19T00:33:52.473721+00:00
-- url     : https://prove2.me/theorems/c340998c-d0ad-5c2a-adf7-a284c4f7d7b8
-- title:
--   Sch Of Closed
-- statement:
--   Definitions and structural lemmas for Sch Of Closed, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/SmoothRepresentationsGL/SchOfClosed.lean

import Mathlib
import Definitions.hex_8d.hex_c6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SmoothRepresentationsGL_ExistsCombComb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.FourierWhittaker (whittaker)
open GlobalTheory.CuspRep (GA Af Ad ratGL finGL locGL pFin pLoc sFin sLoc)
open UpperTheory.V UpperTheory.V.Af.Smo
open UpperTheory.V.TR (Rinf Lie chart infGL pInf sInf toL lmul oneL invSet CuspSub)
open scoped SchwartzMap FourierTransform RealInnerProductSpace ContDiff Topology


