-- Prove2me | Definitions.hex_2a.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IwasawaDecompositionLocal
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IwasawaDecompositionLocal
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T19:07:22.497948+00:00
-- url     : https://prove2.me/theorems/2a8ff77b-63d7-569a-a299-021dacebb12d
-- title:
--   Iwasawa Decomposition Local
-- statement:
--   Definitions and structural lemmas for Iwasawa Decomposition Local, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IwasawaDecompositionLocal.lean

import Mathlib
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_d7.hex_02.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemStabLocStdLatticeIffHtFinEqOne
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
namespace GlobalTheory.Doubling.HgtDenom
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end GlobalTheory.Doubling.HgtDenom


