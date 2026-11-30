-- Prove2me | Definitions.hex_5d.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAdeleNormProductInteger
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAdeleNormProductInteger
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T19:06:54.317918+00:00
-- url     : https://prove2.me/theorems/5d633095-4a49-5685-a26c-8312c2615933
-- title:
--   Finite Adele Norm Product Integer
-- statement:
--   Definitions and structural lemmas for Finite Adele Norm Product Integer, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteAdeleNormProductInteger.lean

import Mathlib
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.Doubling
namespace GlobalTheory.LocalNormProd
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
end GlobalTheory.LocalNormProd
namespace GlobalTheory
end GlobalTheory


