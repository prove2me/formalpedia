-- Prove2me | Definitions.hex_df.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondConfigurationNonvanishing
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondConfigurationNonvanishing
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-18T23:10:27.809035+00:00
-- url     : https://prove2.me/theorems/df8d499b-9b3e-5d3e-9ec5-0df91eee9701
-- title:
--   Second Configuration Nonvanishing
-- statement:
--   Definitions and structural lemmas for Second Configuration Nonvanishing, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SecondConfigurationNonvanishing.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_54.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondConfigurationLocalIntertwiner
import Definitions.hex_c4.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondConfigurationTripleCompatibleStatement
import Definitions.hex_96.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogAbsEEqZero
import Definitions.hex_35.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleSmallerGeometryConstantTermStatement
import Definitions.hex_08.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleRestrictionHermitianAdaptedPlaneStatement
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
noncomputable section
namespace GlobalTheory.ThK.ConeModulus
end GlobalTheory.ThK.ConeModulus
end


