-- Prove2me | Definitions.hex_fb.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BigConstantTermCone
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_BigConstantTermCone
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-18T23:16:24.609482+00:00
-- url     : https://prove2.me/theorems/fb116c28-ffd7-590d-992a-aa908edb8f3b
-- title:
--   Big Constant Term Cone
-- statement:
--   Definitions and structural lemmas for Big Constant Term Cone, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BigConstantTermCone.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_0a.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAEigenIntegralStabilizerStatement
import Definitions.hex_24.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAEigenIntegralHaarStatement
import Definitions.hex_9a.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnipotentFundamentalDomainStatement
import Definitions.hex_c9.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviCharacterModulusStatement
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
open GlobalTheory.Doubling (absE)
namespace GlobalTheory.ThK
end GlobalTheory.ThK


