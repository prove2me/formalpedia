-- Prove2me | Definitions.hex_aa.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LiftInertEigenvaluesIffThetaImageEigensystemStatement
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_LiftInertEigenvaluesIffThetaImageEigensystemStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T07:05:01.62658+00:00
-- url     : https://prove2.me/theorems/aa1e5850-c5e0-5083-9d9b-e7ea312e1f76
-- title:
--   Lift Inert Eigenvalues Iff Theta Image Eigensystem Statement
-- statement:
--   Definitions and structural lemmas for Lift Inert Eigenvalues Iff Theta Image Eigensystem Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LiftInertEigenvaluesIffThetaImageEigensystemStatement.lean

import Mathlib
import Definitions.hex_83.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LiftInertEigenvaluesIffThetaImageEigensystem
import Definitions.hex_1a.hex_84.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GoodGeneric
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_be.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HarishChandraFinite_65ac4ed5c44bce9e
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
open GlobalTheory.Hk3
attribute [local instance] Formalism.BasicNotions.Host.cmStar


