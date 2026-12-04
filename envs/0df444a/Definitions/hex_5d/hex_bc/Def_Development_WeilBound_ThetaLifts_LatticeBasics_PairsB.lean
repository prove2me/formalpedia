-- Prove2me | Definitions.hex_5d.hex_bc.Def_Development_WeilBound_ThetaLifts_LatticeBasics_PairsB
-- name    : Development_WeilBound_ThetaLifts_LatticeBasics_PairsB
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T02:45:34.841297+00:00
-- url     : https://prove2.me/theorems/5dbc4b8b-6b0a-50c1-bbc1-b64a29e3b8b5
-- title:
--   Pairs B
-- statement:
--   Definitions and structural lemmas for Pairs B, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/PairsB.lean

import Definitions.hex_d7.hex_2d.Def_Development_WeilBound_ThetaLifts_LatticeBasics_PairsL
import Definitions.hex_64.hex_4b.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_PlaneRemovalConfiguration
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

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
open scoped TensorProduct Classical
open NumberField IsDedekindDomain Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Matrix
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl.Dens
open PositivityTheory.ThKF (ArchOp PureAct)
open PositivityTheory.ThK (LocRepEx)
def PolFin : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (a a' : ℕ)
    (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W), IsTriple B G X om om' →
    ∀ f ∈ G.M.Pol B.ψ B.emb, ∃ U : Submodule ℂ (SInf F (Fin a × Fin (a + a'))), FiniteDimensional ℂ U ∧
      ∀ k ∈ KInf σ G.W B.emb, ∀ f₁ : SInf F _, Acts (evI F) (om (1, k)) f f₁ → f₁ ∈ U
namespace Prs
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {a a' : ℕ}
  {B : Base F E} {R : RealMaps F a a'} {Rf : FinMaps F a a'} {G : Geo σ a a'} {X : Chars F E} {om : Rep σ G.V G.W}
  {om' : Rep σ G.V' G.W}
end Prs
open Prs
end GlobalTheory.ThK.Dbl
end


