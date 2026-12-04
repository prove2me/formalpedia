-- Prove2me | Definitions.hex_18.hex_a8.Def_Development_WeilBound_ThetaLifts_LatticeBasics_CoefLine
-- name    : Development_WeilBound_ThetaLifts_LatticeBasics_CoefLine
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T17:06:34.68462+00:00
-- url     : https://prove2.me/theorems/18a8e8fa-9700-562b-8127-fbc956aedcf7
-- title:
--   Coef Line
-- statement:
--   Definitions and structural lemmas for Coef Line, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/CoefLine.lean

import Definitions.hex_d4.hex_b7.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ContinuousFlat
import Definitions.hex_e7.hex_a4.Def_Development_WeilBound_ThetaLifts_LatticeBasics_NonZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ThK.Dbl
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.Doubling (absE)
end GlobalTheory.ThK.Dbl
end


