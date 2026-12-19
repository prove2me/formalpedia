-- Prove2me | Definitions.hex_bf.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawTripleConfigRestriction
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawTripleConfigRestriction
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-18T14:31:55.278728+00:00
-- url     : https://prove2.me/theorems/bfa20288-d1b9-5fb4-a536-b4092e87b781
-- title:
--   Seesaw Triple Config Restriction
-- statement:
--   Definitions and structural lemmas for Seesaw Triple Config Restriction, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawTripleConfigRestriction.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_20.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBStabilizerThetaStatement
import Definitions.hex_22.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AugmentationSubmoduleSecondFactorStatement
import Definitions.hex_1a.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterAtUniformizerNotRootOfUnityStatement
import Definitions.hex_6e.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawTypeBTripleSixthFormStatement
import Definitions.hex_13.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawTypeBTripleSeventhFormStatement
import Definitions.hex_4c.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AugmentedSpanTranslateGeneratorsStatement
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
open scoped Classical
namespace GlobalTheory.ConeLv1
end GlobalTheory.ConeLv1


