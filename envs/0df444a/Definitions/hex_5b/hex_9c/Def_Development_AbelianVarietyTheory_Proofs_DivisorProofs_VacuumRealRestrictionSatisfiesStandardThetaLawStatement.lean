-- Prove2me | Definitions.hex_5b.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacuumRealRestrictionSatisfiesStandardThetaLawStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacuumRealRestrictionSatisfiesStandardThetaLawStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T01:57:16.315435+00:00
-- url     : https://prove2.me/theorems/5b9cec87-9087-577d-b359-d2c15922077d
-- title:
--   Vacuum Real Restriction Satisfies Standard Theta Law Statement
-- statement:
--   Definitions and structural lemmas for Vacuum Real Restriction Satisfies Standard Theta Law Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VacuumRealRestrictionSatisfiesStandardThetaLawStatement.lean

import Mathlib
import Definitions.hex_d8.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacuumRealRestrictionSatisfiesStandardThetaLaw
import Mathlib
import Definitions.hex_60.hex_61.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelNormConstantSpec
import Definitions.hex_0f.hex_1e.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLatticesGL3
import Definitions.hex_20.hex_9e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspidalL2Subspace
import Definitions.hex_e1.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsTopologicalRingAE
import Definitions.hex_56.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrPt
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


