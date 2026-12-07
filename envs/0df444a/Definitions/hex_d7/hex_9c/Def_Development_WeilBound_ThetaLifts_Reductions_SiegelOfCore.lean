-- Prove2me | Definitions.hex_d7.hex_9c.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelOfCore
-- name    : Development_WeilBound_ThetaLifts_Reductions_SiegelOfCore
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T10:22:07.884484+00:00
-- url     : https://prove2.me/theorems/d79ce090-d40a-5047-b7ef-e56ff380a194
-- title:
--   Siegel Of Core
-- statement:
--   Definitions and structural lemmas for Siegel Of Core, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/SiegelOfCore.lean

import Definitions.hex_f8.hex_9b.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelPar
import Definitions.hex_60.hex_18.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelHaar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.SiegelSet GlobalTheory.Orb Matrix
open Formalism.UG (cT)
open PositivityTheory.ThKEst PositivityTheory.ThKEst.Sieg
namespace PositivityTheory.ThKR
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n r : ℕ} {J : Matrix (Fin n) (Fin n) E} {X Y : Matrix (Fin n) (Fin r) E}
end PositivityTheory.ThKR
end


