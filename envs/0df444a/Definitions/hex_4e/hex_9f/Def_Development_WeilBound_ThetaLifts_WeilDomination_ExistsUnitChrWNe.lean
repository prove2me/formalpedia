-- Prove2me | Definitions.hex_4e.hex_9f.Def_Development_WeilBound_ThetaLifts_WeilDomination_ExistsUnitChrWNe
-- name    : Development_WeilBound_ThetaLifts_WeilDomination_ExistsUnitChrWNe
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T10:01:39.639886+00:00
-- url     : https://prove2.me/theorems/4e9f434e-7130-58db-a66c-7d4a4e6af73d
-- title:
--   Exists Unit Chr WNe
-- statement:
--   Definitions and structural lemmas for Exists Unit Chr WNe, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/WeilDomination/ExistsUnitChrWNe.lean

import Definitions.hex_70.hex_4c.Def_Development_WeilBound_ThetaLifts_WeilDomination_FacNeGauss
import Definitions.hex_84.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsSplitChartOne
import Definitions.hex_c1.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RamificationIdxEqOneOfIsSquare
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PositivityTheory.ThK.Close
open NumberField IsDedekindDomain GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {v : Pl F}
end PositivityTheory.ThK.Close


