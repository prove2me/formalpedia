-- Prove2me | Definitions.hex_d4.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAEigenIntegralStabilizer
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAEigenIntegralStabilizer
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-18T23:13:19.251141+00:00
-- url     : https://prove2.me/theorems/d42e0627-c3c7-5c47-bf54-414a2ccd5282
-- title:
--   Config AEigen Integral Stabilizer
-- statement:
--   Definitions and structural lemmas for Config AEigen Integral Stabilizer, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAEigenIntegralStabilizer.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_65.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsotropicVectorTranslationStatement
import Definitions.hex_67.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonzeroIsotropicIntegralStatement
import Definitions.hex_c7.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFundamentalDomainClosureStatement
import Definitions.hex_00.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAEigenThetaTriplesStatement
import Definitions.hex_ad.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAEigenIntegralUnimodularStatement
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


