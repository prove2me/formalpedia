-- Prove2me | Definitions.hex_b7.hex_f0.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_FubMain
-- name    : Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_FubMain
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T14:18:59.966972+00:00
-- url     : https://prove2.me/theorems/b7f0c7ea-f9a0-5501-8003-e72c476b8ac8
-- title:
--   Fub Main
-- statement:
--   Definitions and structural lemmas for Fub Main, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ConeShifts/FubMain.lean

import Definitions.hex_5a.hex_9f.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_FubLoc
import Theorems.hex_4b.hex_d6.Thm_GlobalTheory_Doubling_norm_npow
import Theorems.hex_d5.hex_2b.Thm_GlobalTheory_Doubling_npow_ne_zero
import Theorems.hex_36.hex_4b.Thm_GlobalTheory_LFun_norm_npow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PositivityTheory.ThKG.Loc.Cone
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open PositivityTheory.ThKG.Fub
open GlobalTheory.Doubling hiding npow norm_npow npow_ne_zero
attribute [local instance] ae_ring ae_smul ae_t2 ae_lc ae_sc id_lc id_sc id_borel
end PositivityTheory.ThKG.Loc.Cone
end


