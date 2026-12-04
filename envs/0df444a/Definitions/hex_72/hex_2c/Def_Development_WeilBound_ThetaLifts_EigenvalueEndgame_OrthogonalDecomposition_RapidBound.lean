-- Prove2me | Definitions.hex_72.hex_2c.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_OrthogonalDecomposition_RapidBound
-- name    : Development_WeilBound_ThetaLifts_EigenvalueEndgame_OrthogonalDecomposition_RapidBound
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T21:37:59.825796+00:00
-- url     : https://prove2.me/theorems/722c2b36-c142-54ad-b9f5-f9118427930e
-- title:
--   Rapid Bound
-- statement:
--   Definitions and structural lemmas for Rapid Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/OrthogonalDecomposition/RapidBound.lean

import Definitions.hex_e2.hex_c9.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_OrthogonalDecomposition_HodgeTateFromSandwich
import Definitions.hex_f3.hex_6f.Def_Development_WeilBound_ThetaLifts_FrameEstimates_ThickFrames
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PositivityTheory.ThKEnd.Orth
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.Dbl
open PositivityTheory.ThKEst
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {B : Base F E} {n d : ℕ} {X : Spc F E n} {W : Spc F E d} {M : Model σ X W} {χX χW : Chr F E} {om : Rep σ X W}
  {r s r' s' : ℕ}
section Gen
variable {G H : Type} [TopologicalSpace G] [TopologicalSpace H] [SecondCountableTopology G] [MeasurableSpace H] [BorelSpace H]
  {ν : Measure H} [IsFiniteMeasure ν] {k : G × H → ℂ}
end Gen
end PositivityTheory.ThKEnd.Orth
end


