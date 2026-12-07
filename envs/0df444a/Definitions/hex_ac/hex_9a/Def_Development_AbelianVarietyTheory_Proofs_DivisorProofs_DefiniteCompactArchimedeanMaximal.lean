-- Prove2me | Definitions.hex_ac.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefiniteCompactArchimedeanMaximal
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefiniteCompactArchimedeanMaximal
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T01:06:09.588747+00:00
-- url     : https://prove2.me/theorems/ac9a1009-2091-52f6-9297-d3e79a0ffc40
-- title:
--   Definite Compact Archimedean Maximal
-- statement:
--   Definitions and structural lemmas for Definite Compact Archimedean Maximal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DefiniteCompactArchimedeanMaximal.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_dc.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolMatchIff
import Definitions.hex_b2.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSpaceStatement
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
namespace GlobalTheory.DefiniteCartan
open Matrix
end GlobalTheory.DefiniteCartan
namespace GlobalTheory
end GlobalTheory


