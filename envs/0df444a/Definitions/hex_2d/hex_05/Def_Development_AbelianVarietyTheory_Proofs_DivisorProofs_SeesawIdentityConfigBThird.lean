-- Prove2me | Definitions.hex_2d.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawIdentityConfigBThird
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawIdentityConfigBThird
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T11:36:41.420866+00:00
-- url     : https://prove2.me/theorems/2d051986-68d9-5990-ad83-8caf1d0d7b3f
-- title:
--   Seesaw Identity Config BThird
-- statement:
--   Definitions and structural lemmas for Seesaw Identity Config BThird, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawIdentityConfigBThird.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_b3.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingConfigurationLeviIntegralImports
import Definitions.hex_35.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAStabilizerThetaReal
import Definitions.hex_09.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAStabilizerThetaFinite
import Definitions.hex_2c.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAStabilizerThetaGlobal
import Definitions.hex_96.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SobolevBoundFiniteFamily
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
open scoped Classical
noncomputable section
namespace GlobalTheory.XTermBoundQ
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
section Decay
open GlobalTheory.XTermDecay
end Decay
end GlobalTheory.XTermBoundQ
end


