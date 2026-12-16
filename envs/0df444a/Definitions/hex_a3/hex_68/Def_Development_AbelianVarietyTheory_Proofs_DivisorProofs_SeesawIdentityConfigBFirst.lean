-- Prove2me | Definitions.hex_a3.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawIdentityConfigBFirst
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawIdentityConfigBFirst
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T05:45:34.907918+00:00
-- url     : https://prove2.me/theorems/a36886a4-70b5-5848-a075-80a2713a1d4c
-- title:
--   Seesaw Identity Config BFirst
-- statement:
--   Definitions and structural lemmas for Seesaw Identity Config BFirst, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawIdentityConfigBFirst.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_b3.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingConfigurationLeviIntegralImports
import Definitions.hex_35.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleSmallerGeometryConstantTermStatement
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
namespace GlobalTheory.ThK.ConeCover
end GlobalTheory.ThK.ConeCover


