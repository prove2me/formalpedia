-- Prove2me | Definitions.hex_46.hex_0b.Def_Development_WeilBound_ThetaLifts_LatticeBasics_BotAsm
-- name    : Development_WeilBound_ThetaLifts_LatticeBasics_BotAsm
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-05T18:52:19.68243+00:00
-- url     : https://prove2.me/theorems/460bc49f-936d-5e2f-9d22-a4d5271bdf8e
-- title:
--   Bot Asm
-- statement:
--   Definitions and structural lemmas for Bot Asm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/BotAsm.lean

import Mathlib
import Definitions.hex_15.hex_74.Def_Development_WeilBound_ThetaLifts_LatticeBasics_HodgeTateFromSandwich
import Definitions.hex_f0.hex_8b.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ExistsIsHeckeLOfCompleted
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
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {m n : ℕ}
variable {Y : Spc F E n} {A : Spc F E m}
end GlobalTheory.ThK.Dbl
end


