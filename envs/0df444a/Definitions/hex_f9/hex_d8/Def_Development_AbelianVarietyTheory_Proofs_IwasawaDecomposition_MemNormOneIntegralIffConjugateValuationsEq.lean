-- Prove2me | Definitions.hex_f9.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemNormOneIntegralIffConjugateValuationsEq
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemNormOneIntegralIffConjugateValuationsEq
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-10T09:55:47.247754+00:00
-- url     : https://prove2.me/theorems/f9d8a7a2-e8a0-5736-88ed-c8403e1565fa
-- title:
--   Mem Norm One Integral Iff Conjugate Valuations Eq
-- statement:
--   Definitions and structural lemmas for Mem Norm One Integral Iff Conjugate Valuations Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemNormOneIntegralIffConjugateValuationsEq.lean

import Definitions.hex_fd.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormOneFiniteAdeleDetClassOfIsDetLift
import Definitions.hex_2e.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevOkTwists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.FullDt ReciprocityTheory.Neutral.Bridge.HCFR Neutral.B1
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.Mem.Col2.FullDt
section Gen
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [StarRing E]
  (hc : Formalism.BasicNotions.CMData F E)
end Gen
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end GlobalTheory.Mem.Col2.FullDt
end


