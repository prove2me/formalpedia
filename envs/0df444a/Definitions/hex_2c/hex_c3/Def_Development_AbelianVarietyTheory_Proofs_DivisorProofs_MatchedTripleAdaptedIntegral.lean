-- Prove2me | Definitions.hex_2c.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedTripleAdaptedIntegral
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedTripleAdaptedIntegral
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-18T05:29:31.782484+00:00
-- url     : https://prove2.me/theorems/2cc366b3-a918-5d28-89ed-6705833ca32b
-- title:
--   Matched Triple Adapted Integral
-- statement:
--   Definitions and structural lemmas for Matched Triple Adapted Integral, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatchedTripleAdaptedIntegral.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_21.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
import Definitions.hex_7a.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedTripleAdaptedScalarStatement
import Definitions.hex_7b.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedTripleAdaptedFactorStatement
import Definitions.hex_39.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMultilinearFactorizationStatement
import Definitions.hex_c7.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultilinearQuotientFactorizationStatement
import Definitions.hex_78.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumMultilinearVacuumOutsideStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped TensorProduct
namespace GlobalTheory.ThetaFacIrr
end GlobalTheory.ThetaFacIrr


