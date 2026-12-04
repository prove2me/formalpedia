-- Prove2me | Definitions.hex_5d.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InjectiveComplexCoordsPrincipalLevelStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_InjectiveComplexCoordsPrincipalLevelStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T18:20:52.450377+00:00
-- url     : https://prove2.me/theorems/5d3a319b-095b-50c9-a68c-8c3d41f80fba
-- title:
--   Injective Complex Coords Principal Level Statement
-- statement:
--   Definitions and structural lemmas for Injective Complex Coords Principal Level Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InjectiveComplexCoordsPrincipalLevelStatement.lean

import Mathlib
import Definitions.hex_c8.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InjectiveComplexCoordsPrincipalLevel
import Definitions.hex_af.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_RegularisedSiegelWeilFirstTerm
import Definitions.hex_fc.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Hypotheses2
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.L2.Pj Formalism.IndefR.FWT
open scoped TensorProduct InnerProductSpace Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.PrimIn


