-- Prove2me | Definitions.hex_3f.hex_88.Def_Development_WeilBound_ThetaLifts_SphericalLattices_ProperKilled
-- name    : Development_WeilBound_ThetaLifts_SphericalLattices_ProperKilled
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T11:35:29.661611+00:00
-- url     : https://prove2.me/theorems/3f88db3c-c3ee-5068-9677-3e0676428a0a
-- title:
--   Proper Killed
-- statement:
--   Definitions and structural lemmas for Proper Killed, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/ProperKilled.lean

import Definitions.hex_d0.hex_0f.Def_Development_WeilBound_ThetaLifts_SphericalLattices_HoweInert
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PositivityTheory.Sph
open NumberField IsDedekindDomain Topology GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes PositivityTheory.ThK
def ProperKilled : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (a a' : ℕ)
    (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W) (R : RealMaps F a a') (Rf : FinMaps F a a'),
    IsMatched B G X om om' R Rf → ∀ v : Pl F,
      (∀ N, GlobalTheory.Published.ThetaSub om v N → N ≠ SB _ → N ≤ LinearMap.ker (Rf.p v)) ∧
      ∀ N, GlobalTheory.Published.ThetaSub om' v N → N ≠ SB _ → N ≤ LinearMap.ker (Rf.p' v)
end PositivityTheory.Sph
end


