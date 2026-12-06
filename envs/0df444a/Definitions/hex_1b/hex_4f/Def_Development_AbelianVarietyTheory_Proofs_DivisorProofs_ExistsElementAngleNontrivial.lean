-- Prove2me | Definitions.hex_1b.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsElementAngleNontrivial
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsElementAngleNontrivial
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-05T21:13:01.084336+00:00
-- url     : https://prove2.me/theorems/1b4f4f30-6e90-549b-b52c-88854ddea932
-- title:
--   Exists Element Angle Nontrivial
-- statement:
--   Definitions and structural lemmas for Exists Element Angle Nontrivial, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsElementAngleNontrivial.lean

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
open GlobalTheory.Doubling (absE)
namespace GlobalTheory.CMArg
end GlobalTheory.CMArg


