-- Prove2me | Definitions.hex_d5.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigATripleEigenFactor
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigATripleEigenFactor
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-18T13:33:09.52549+00:00
-- url     : https://prove2.me/theorems/d575990c-24f4-5da1-9748-77d4e0bd2f44
-- title:
--   Config ATriple Eigen Factor
-- statement:
--   Definitions and structural lemmas for Config ATriple Eigen Factor, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigATripleEigenFactor.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_4f.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviElementSkewCmStatement
import Definitions.hex_01.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonzeroThetaPureTensorStatement
import Definitions.hex_3f.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerCompactStatement
import Definitions.hex_3f.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTripleSeesawConfigurationStatement
import Definitions.hex_b6.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleTransferAlongConfigAThirdStatement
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
namespace GlobalTheory.ConeA
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
end GlobalTheory.ConeA
end


