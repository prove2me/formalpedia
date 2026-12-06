-- Prove2me | Definitions.hex_5a.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicCuspFormOfExtremalVectorMultiplicityStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicCuspFormOfExtremalVectorMultiplicityStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-05T20:00:34.210128+00:00
-- url     : https://prove2.me/theorems/5a9ec8cf-f17d-5e73-8588-0ff4295692e2
-- title:
--   Holomorphic Cusp Form Of Extremal Vector Multiplicity Statement
-- statement:
--   Definitions and structural lemmas for Holomorphic Cusp Form Of Extremal Vector Multiplicity Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicCuspFormOfExtremalVectorMultiplicityStatement.lean

import Mathlib
import Definitions.hex_e3.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicCuspFormOfExtremalVectorMultiplicity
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


