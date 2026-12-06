-- Prove2me | Definitions.hex_3b.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledUnitaryRationalEmbedding
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledUnitaryRationalEmbedding
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-05T22:56:54.747205+00:00
-- url     : https://prove2.me/theorems/3b2b655e-85a0-5be4-99d5-2489853299d5
-- title:
--   Doubled Unitary Rational Embedding
-- statement:
--   Definitions and structural lemmas for Doubled Unitary Rational Embedding, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoubledUnitaryRationalEmbedding.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_44.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAut
import Definitions.hex_ba.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegFamOfContinuousAt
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
open GlobalTheory.Doubling GlobalTheory.ThK.DblKer
noncomputable section
namespace GlobalTheory.DoublingRat
end GlobalTheory.DoublingRat
end


