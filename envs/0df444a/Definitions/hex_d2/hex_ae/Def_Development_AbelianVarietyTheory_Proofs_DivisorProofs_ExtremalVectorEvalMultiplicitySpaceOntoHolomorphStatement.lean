-- Prove2me | Definitions.hex_d2.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtremalVectorEvalMultiplicitySpaceOntoHolomorphStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtremalVectorEvalMultiplicitySpaceOntoHolomorphStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T01:14:49.919091+00:00
-- url     : https://prove2.me/theorems/d2ae44b8-22f7-583c-97e8-f0ecba00725e
-- title:
--   Extremal Vector Eval Multiplicity Space Onto Holomorph Statement
-- statement:
--   Definitions and structural lemmas for Extremal Vector Eval Multiplicity Space Onto Holomorph Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExtremalVectorEvalMultiplicitySpaceOntoHolomorphStatement.lean

import Mathlib
import Definitions.hex_00.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtremalVectorEvalMultiplicitySpaceOntoHolomorph
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar


