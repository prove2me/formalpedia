-- Prove2me | Definitions.hex_36.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittFrameExtendsToBlockBasis
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittFrameExtendsToBlockBasis
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-05T22:58:55.809488+00:00
-- url     : https://prove2.me/theorems/365740ec-f5fa-55a9-8753-954b7d554bd0
-- title:
--   Witt Frame Extends To Block Basis
-- statement:
--   Definitions and structural lemmas for Witt Frame Extends To Block Basis, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WittFrameExtendsToBlockBasis.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_d6.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvIInfScaleMul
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
open scoped Classical
namespace GlobalTheory.SiegelSet.PerpBasis
section
variable {F E : Type} [Field F] [Field E] [Algebra F E] (σ : E →ₐ[F] E)
end
end GlobalTheory.SiegelSet.PerpBasis


