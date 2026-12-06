-- Prove2me | Definitions.hex_8e.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAThetaIntegralCompare
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAThetaIntegralCompare
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T06:59:23.750519+00:00
-- url     : https://prove2.me/theorems/8e215b45-588c-5f02-a9e9-f0b4b3af04f0
-- title:
--   Config ATheta Integral Compare
-- statement:
--   Definitions and structural lemmas for Config ATheta Integral Compare, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAThetaIntegralCompare.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_91.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinPartNeZero
import Definitions.hex_4d.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulRealAdEqZero
import Definitions.hex_0e.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzHadamardLemma
import Definitions.hex_eb.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzDenseHasCompactSupport
import Definitions.hex_8f.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TemperedFunctionalVanishMulStatement
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open Classical
noncomputable section
namespace GlobalTheory.ConeInfNe
open GlobalTheory.ArchUniq GlobalTheory.ArchUniqStd
open scoped SchwartzMap ContDiff
section Real
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
end Real
section Adelic
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {n d n₁ d₁ : ℕ} {X : Spc F E n} {W : Spc F E d} {X₁ : Spc F E n₁} {W₁ : Spc F E d₁}
end Adelic
end GlobalTheory.ConeInfNe
end


