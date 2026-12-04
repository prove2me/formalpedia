-- Prove2me | Definitions.hex_87.hex_db.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_TowerCodimensionTwo
-- name    : Development_WeilBound_ThetaLifts_EigenvalueEndgame_TowerCodimensionTwo
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T21:09:45.090144+00:00
-- url     : https://prove2.me/theorems/87dbb735-a125-5883-9291-dc9008e2a4f0
-- title:
--   Tower Codimension Two
-- statement:
--   Definitions and structural lemmas for Tower Codimension Two, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/TowerCodimensionTwo.lean

import Definitions.hex_64.hex_4b.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_PlaneRemovalConfiguration
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
namespace PositivityTheory.ThKEnd
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
section Law
variable {d d₁ : ℕ} {W : Spc F E d} {W₁ : Spc F E d₁} {H' : Plane E d d₁}
end Law
variable {a a' : ℕ} {B : Base F E} {G : Geo σ a a'} {X : Chars F E} {om : Rep σ G.V G.W} {om' : Rep σ G.V' G.W}
structure Leaves : Prop where
  iwa : Iwa
  ctBasic : CTBasic
  lineMove : LineMove
  iAut : IAut
  matchStab : MatchStab
  sigRe : SigRe
  towerCodimensionTwo : TowerCodimensionTwo
  alphaZero : AlphaZero
  betaZero : BetaZero
  alphaLow : AlphaLow
  twoStep : TwoStep
  cuspOfLine : CuspOfLine
  orthIso : OrthIso
  orthAn : OrthAn
  perpZero : PerpZero
end PositivityTheory.ThKEnd
end


