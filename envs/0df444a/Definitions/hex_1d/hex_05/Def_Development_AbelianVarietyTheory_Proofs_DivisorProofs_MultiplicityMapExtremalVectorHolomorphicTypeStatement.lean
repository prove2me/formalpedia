-- Prove2me | Definitions.hex_1d.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiplicityMapExtremalVectorHolomorphicTypeStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiplicityMapExtremalVectorHolomorphicTypeStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T23:23:58.217707+00:00
-- url     : https://prove2.me/theorems/1d054297-eb18-5439-b510-6f1f6d0a843d
-- title:
--   Multiplicity Map Extremal Vector Holomorphic Type Statement
-- statement:
--   Definitions and structural lemmas for Multiplicity Map Extremal Vector Holomorphic Type Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MultiplicityMapExtremalVectorHolomorphicTypeStatement.lean

import Mathlib
import Definitions.hex_be.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiplicityMapExtremalVectorHolomorphicType
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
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


