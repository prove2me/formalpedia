-- Prove2me | Definitions.hex_d8.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviMapPreservesRationalPoints
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviMapPreservesRationalPoints
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T00:34:00.608482+00:00
-- url     : https://prove2.me/theorems/d8fc9089-5fce-525f-aa20-286ab4e4abb9
-- title:
--   Levi Map Preserves Rational Points
-- statement:
--   Definitions and structural lemmas for Levi Map Preserves Rational Points, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviMapPreservesRationalPoints.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_a0.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingExistsDoublingConfiguration
import Definitions.hex_13.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingInjective
import Definitions.hex_0d.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalUnitaryLeviLift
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
namespace GlobalTheory.LeviRatHerm
open Matrix GlobalTheory.LeviElem GlobalTheory.LeviRat
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
end GlobalTheory.LeviRatHerm
namespace GlobalTheory.LeviRatHerm
open Matrix GlobalTheory.LeviElem GlobalTheory.LeviRat
end GlobalTheory.LeviRatHerm
end


