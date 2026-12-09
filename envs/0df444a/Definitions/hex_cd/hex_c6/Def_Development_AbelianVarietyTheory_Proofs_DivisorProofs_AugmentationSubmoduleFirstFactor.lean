-- Prove2me | Definitions.hex_cd.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AugmentationSubmoduleFirstFactor
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AugmentationSubmoduleFirstFactor
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-09T00:18:51.860131+00:00
-- url     : https://prove2.me/theorems/cdc6cf6a-fd8f-5cd5-9330-49586ad7e485
-- title:
--   Augmentation Submodule First Factor
-- statement:
--   Definitions and structural lemmas for Augmentation Submodule First Factor, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AugmentationSubmoduleFirstFactor.lean

import Mathlib
import Definitions.hex_a2.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MatchingOfParts
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RankEqCardIffExistsFrameMatrixFirstColumnBlock
import Definitions.hex_0d.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatRankDeficientReductionStatement
import Definitions.hex_8b.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanCharacterTranslatesCoinvariantStatement
import Definitions.hex_b3.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalCharactersLinearBarStatement
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace GlobalTheory.IrrCoinvV
end GlobalTheory.IrrCoinvV


