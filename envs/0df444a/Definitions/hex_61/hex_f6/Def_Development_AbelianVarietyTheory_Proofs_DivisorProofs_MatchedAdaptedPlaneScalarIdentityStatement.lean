-- Prove2me | Definitions.hex_61.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedAdaptedPlaneScalarIdentityStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedAdaptedPlaneScalarIdentityStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-18T14:22:16.373192+00:00
-- url     : https://prove2.me/theorems/61f61ab7-722f-53c6-83b3-48ca1f17cd40
-- title:
--   Matched Adapted Plane Scalar Identity Statement
-- statement:
--   Definitions and structural lemmas for Matched Adapted Plane Scalar Identity Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatchedAdaptedPlaneScalarIdentityStatement.lean

import Mathlib
import Definitions.hex_fb.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedAdaptedPlaneScalarIdentity
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK


