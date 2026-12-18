-- Prove2me | Definitions.hex_e3.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedTripleAdaptedConstant
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedTripleAdaptedConstant
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-18T05:15:22.892486+00:00
-- url     : https://prove2.me/theorems/e361e440-4278-558f-bf60-98f92fe0f5b2
-- title:
--   Matched Triple Adapted Constant
-- statement:
--   Definitions and structural lemmas for Matched Triple Adapted Constant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatchedTripleAdaptedConstant.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_21.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
import Definitions.hex_8d.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMaxNotMem
import Definitions.hex_6d.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedTripleRealMapsForallPlacesStatement
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedTripleBaseCharacterConditionStatement
import Definitions.hex_bc.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedTripleBaseAdditiveCharacterStatement
import Definitions.hex_9d.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedTripleFiniteMapsForallPlacesStatement
import Definitions.hex_dd.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedTripleLocalComponentsAgreeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK


