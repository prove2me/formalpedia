-- Prove2me | Definitions.hex_b4.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmTraceEqAddStarStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmTraceEqAddStarStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T21:33:58.841555+00:00
-- url     : https://prove2.me/theorems/b4168094-6aa8-5f39-8b59-14e2507f120c
-- title:
--   Cm Trace Eq Add Star Statement
-- statement:
--   Definitions and structural lemmas for Cm Trace Eq Add Star Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmTraceEqAddStarStatement.lean

import Mathlib
import Definitions.hex_21.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmTraceEqAddStar
import Mathlib
import Definitions.hex_7f.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusHermitianFormScaledCoordinateEq
import Definitions.hex_6c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatum
import Definitions.hex_bd.hex_43.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsSemicharacterCompletedSelfDualLattice
import Definitions.hex_76.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalPointFinitePartIsotropicPairing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MvPolynomial
open GlobalTheory.SignedHC GlobalTheory.ChiGrid Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.FunObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open scoped TensorProduct


