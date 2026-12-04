-- Prove2me | Definitions.hex_89.hex_d1.Def_Development_WeilBound_ThetaLifts_ConeHypotheses_CtSmallCone
-- name    : Development_WeilBound_ThetaLifts_ConeHypotheses_CtSmallCone
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T23:21:27.775979+00:00
-- url     : https://prove2.me/theorems/89d130b2-e08d-5cf1-9855-fe4afdea8e22
-- title:
--   Ct Small Cone
-- statement:
--   Definitions and structural lemmas for Ct Small Cone, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/ConeHypotheses/CtSmallCone.lean

import Definitions.hex_3d.hex_27.Def_Development_WeilBound_ThetaLifts_ConeHypotheses_KeyAOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PositivityTheory.ThKG
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
structure Leaves : Prop where
  evZero : EvZero
  evCone : EvCone
  stabEx : StabEx
  towerA : TowerA
  towerB : TowerB
  facNe : FacNe
  matchEx : MatchEx
  leviEx : LeviEx
  polDense : PolDense
  weilConv : WeilConv
  soCont : SoCont
  splitEx : SplitEx
  ctBigZero : CTBigZero
  ctSmallZero : CTSmallZero
  ctBigCone : CTBigCone
  ctSmallCone : CTSmallCone
  anAll : AnAll
  polRe : PolRe
  nonZeroAn : NonZeroAn
  polZero : PolZero
  locA : LocA'
  locB : LocB'
  endA : EndA'
  endB : EndB'
  kReal : KReal
  kFin : KFin
namespace Leaves
variable (L : Leaves)
include L
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {a a' : ℕ}
  {B : Base F E} {G : Geo σ a a'} {X : Chars F E} {om : Rep σ G.V G.W} {om' : Rep σ G.V' G.W}
variable {R : RealMaps F a a'} {Rf : FinMaps F a a'}
end Leaves
end PositivityTheory.ThKG
end


