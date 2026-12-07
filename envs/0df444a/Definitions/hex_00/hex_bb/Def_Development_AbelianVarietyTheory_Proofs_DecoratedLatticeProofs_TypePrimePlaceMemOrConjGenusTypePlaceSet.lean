-- Prove2me | Definitions.hex_00.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TypePrimePlaceMemOrConjGenusTypePlaceSet
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TypePrimePlaceMemOrConjGenusTypePlaceSet
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-07T21:19:13.847374+00:00
-- url     : https://prove2.me/theorems/00bbe8e6-b1ef-559c-b41a-44f449ab08e7
-- title:
--   Type Prime Place Mem Or Conj Genus Type Place Set
-- statement:
--   Definitions and structural lemmas for Type Prime Place Mem Or Conj Genus Type Place Set, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/TypePrimePlaceMemOrConjGenusTypePlaceSet.lean

import Definitions.hex_3b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagLevelCharacterEqPsiDivN
import Definitions.hex_68.hex_92.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaLiftLevelsGoodPrimesProperties
import Definitions.hex_ff.hex_51.Def_Formalism_LocalToGlobal_Divisibility_DefGroupLemmas
import Definitions.hex_2d.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsTransportAdelicCorrection
import Definitions.hex_68.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatSelfDualOfUnimod
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.DIV Formalism.L2.SG.InstExistsPf GlobalTheory.FlagBasis
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.CoverConj
end GlobalTheory.CoverConj


