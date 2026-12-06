-- Prove2me | Definitions.hex_24.hex_66.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_CAFInvol
-- name    : Development_WeilBound_ThetaLifts_Reductions_WeilPairs_CAFInvol
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T07:43:58.006831+00:00
-- url     : https://prove2.me/theorems/24666951-5be7-5586-b554-ec5c6d1a702a
-- title:
--   CAFInvol
-- statement:
--   Definitions and structural lemmas for CAFInvol, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/WeilPairs/CAFInvol.lean

import Mathlib
import Definitions.hex_a8.hex_85.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_SplitPlaceSiegelLawDiagonalLagrangianCharacterIm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF
noncomputable section
namespace GlobalTheory.SplitLagrF
section Alg
variable {R : Type} [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι]
end Alg
end GlobalTheory.SplitLagrF
end


