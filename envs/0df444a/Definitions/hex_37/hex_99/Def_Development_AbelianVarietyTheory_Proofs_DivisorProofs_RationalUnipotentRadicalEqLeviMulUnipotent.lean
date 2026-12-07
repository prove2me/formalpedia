-- Prove2me | Definitions.hex_37.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalUnipotentRadicalEqLeviMulUnipotent
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalUnipotentRadicalEqLeviMulUnipotent
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T09:01:27.383066+00:00
-- url     : https://prove2.me/theorems/37998276-86b1-5c8b-826a-235ead3d4c3a
-- title:
--   Rational Unipotent Radical Eq Levi Mul Unipotent
-- statement:
--   Definitions and structural lemmas for Rational Unipotent Radical Eq Levi Mul Unipotent, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalUnipotentRadicalEqLeviMulUnipotent.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_af.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPurelyImaginaryElement
import Definitions.hex_b3.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHermNDSmulSkewForm
import Definitions.hex_f8.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StdParEqFlag
import Definitions.hex_0f.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviDecompositionGradedIsotropicFlagStatement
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability
namespace GlobalTheory.RatLevi
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {r : ℕ}
end GlobalTheory.RatLevi


