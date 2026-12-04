-- Prove2me | Definitions.hex_cf.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FundamentalDomainNormalisingConstants
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_FundamentalDomainNormalisingConstants
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T15:57:33.33118+00:00
-- url     : https://prove2.me/theorems/cf924658-c030-5c14-9b62-9f34190e487e
-- title:
--   Fundamental Domain Normalising Constants
-- statement:
--   Definitions and structural lemmas for Fundamental Domain Normalising Constants, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FundamentalDomainNormalisingConstants.lean

import Definitions.hex_2e.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_Direct
import Definitions.hex_4c.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_PoincareInHH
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
namespace GlobalTheory.CovDom.NormConst
end GlobalTheory.CovDom.NormConst
namespace GlobalTheory.CovDom
end GlobalTheory.CovDom


