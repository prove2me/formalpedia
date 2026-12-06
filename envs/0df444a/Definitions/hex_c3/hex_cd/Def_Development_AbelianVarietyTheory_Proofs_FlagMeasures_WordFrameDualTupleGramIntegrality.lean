-- Prove2me | Definitions.hex_c3.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_WordFrameDualTupleGramIntegrality
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_WordFrameDualTupleGramIntegrality
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T02:51:17.376763+00:00
-- url     : https://prove2.me/theorems/c3cd47f4-480a-5357-b147-43f3f63cb326
-- title:
--   Word Frame Dual Tuple Gram Integrality
-- statement:
--   Definitions and structural lemmas for Word Frame Dual Tuple Gram Integrality, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/WordFrameDualTupleGramIntegrality.lean

import Definitions.hex_2e.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_Direct
import Definitions.hex_4c.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_PoincareInHH
import Definitions.hex_da.hex_58.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LatticeUnimodular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal
open Matrix MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocWSOf Formalism.L2.SG.PoincareInHH.PoincareSetting GlobalTheory.CovDom
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.CovDom.FrameCrd
variable {D : D7} (X : HidaSetting D)
end GlobalTheory.CovDom.FrameCrd
namespace GlobalTheory.CovDom
end GlobalTheory.CovDom


