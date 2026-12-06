-- Prove2me | Definitions.hex_3f.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoACoCMul
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoACoCMul
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-05T22:56:15.69197+00:00
-- url     : https://prove2.me/theorems/3f48b21b-bec2-50e0-9c53-ebb0f7b414af
-- title:
--   Co ACo CMul
-- statement:
--   Definitions and structural lemmas for Co ACo CMul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoACoCMul.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_92.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemImLine
import Definitions.hex_a0.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingExistsDoublingConfiguration
import Definitions.hex_1c.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentCoordinateAdditive
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
namespace GlobalTheory.UnipConj.MulLaw
open Matrix GlobalTheory.ThK.UnipDom GlobalTheory.LeviElem
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end GlobalTheory.UnipConj.MulLaw
namespace GlobalTheory.UnipConj.MulLaw
open Matrix GlobalTheory.ThK.UnipDom GlobalTheory.LeviElem GlobalTheory.ThK.UnipDom.Additive
end GlobalTheory.UnipConj.MulLaw


