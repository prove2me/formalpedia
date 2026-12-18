-- Prove2me | Definitions.hex_fd.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBHaarStabilizerLeft
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBHaarStabilizerLeft
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-18T12:23:45.43189+00:00
-- url     : https://prove2.me/theorems/fda7a5bf-6c43-5f57-a561-04e551e20c51
-- title:
--   Config BHaar Stabilizer Left
-- statement:
--   Definitions and structural lemmas for Config BHaar Stabilizer Left, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBHaarStabilizerLeft.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_1c.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocUnifSum
import Definitions.hex_44.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RatStab
import Definitions.hex_e3.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RatFixLeRatStab
import Definitions.hex_ae.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawEvaluationHaarNormalizedStatement
import Definitions.hex_d2.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawEvaluationHaarGlobalFactor
import Definitions.hex_68.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawEvaluationHaarVolume
import Definitions.hex_76.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawEvaluationHaarConvergence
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
open GlobalTheory.ConeSmallUnf
noncomputable section
namespace GlobalTheory.ConeSmallClaim
end GlobalTheory.ConeSmallClaim
end


