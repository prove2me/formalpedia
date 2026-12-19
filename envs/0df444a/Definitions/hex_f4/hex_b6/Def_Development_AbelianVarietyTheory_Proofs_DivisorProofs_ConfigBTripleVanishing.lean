-- Prove2me | Definitions.hex_f4.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBTripleVanishing
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBTripleVanishing
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-18T23:14:07.280517+00:00
-- url     : https://prove2.me/theorems/f4b64f77-561e-57f7-92ed-3aeb95630413
-- title:
--   Config BTriple Vanishing
-- statement:
--   Definitions and structural lemmas for Config BTriple Vanishing, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBTripleVanishing.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_a6.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondConfigurationAuxiliarySpaceStatement
import Definitions.hex_12.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondConfigurationLocalIntertwinerStatement
import Definitions.hex_98.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondConfigurationAuxiliaryModelStatement
import Definitions.hex_86.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondConfigurationGlobalIdentityStatement
import Definitions.hex_39.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondConfigurationNonvanishingStatement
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
namespace GlobalTheory.ConeVLaw
end GlobalTheory.ConeVLaw


