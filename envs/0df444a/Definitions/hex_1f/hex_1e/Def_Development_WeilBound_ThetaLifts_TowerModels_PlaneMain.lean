-- Prove2me | Definitions.hex_1f.hex_1e.Def_Development_WeilBound_ThetaLifts_TowerModels_PlaneMain
-- name    : Development_WeilBound_ThetaLifts_TowerModels_PlaneMain
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T00:19:37.36799+00:00
-- url     : https://prove2.me/theorems/1f1e47bb-1dc5-5c60-abd7-2ba815b8db93
-- title:
--   Plane Main
-- statement:
--   Definitions and structural lemmas for Plane Main, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/TowerModels/PlaneMain.lean

import Definitions.hex_ed.hex_0f.Def_Development_WeilBound_ThetaLifts_TowerModels_PlanePair
import Definitions.hex_a1.hex_8d.Def_Development_WeilBound_ThetaLifts_TowerModels_PlaneIso
import Definitions.hex_cb.hex_8d.Def_Development_WeilBound_ThetaLifts_TowerModels_PlaneBas
import Definitions.hex_4f.hex_db.Def_Development_WeilBound_ThetaLifts_TowerModels_PlaneComp
import Definitions.hex_42.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIntegerAddConjEqOneOfFormallyUnramified
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_38.hex_0e.Thm_GlobalTheory_AdelicU_IsSplitBasis_dual
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PositivityTheory.ThKG.Tow.Pln
open scoped TensorProduct Matrix nonZeroDivisors
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
structure IsEps (σ : E →ₐ[F] E) (B : Base F E) (ε : E) (κ : ℂ) (D : Submodule (𝓞 E) E) {n : ℕ} (X : Spc F E n)
    (r s : ℕ) : Prop where
  herm : ∀ i j, σ (X.J j i) = ε * X.J i j
  sig : ∀ w, HasSig (κ • X.J.map (B.emb w).1) r s
  lat : X.L.IsLattice E
  dual : ∀ y, y ∈ X.L ↔ ∀ x ∈ X.L, form σ X.J y x ∈ D
  cartan : ∀ w, IsCartan (κ • X.J.map (B.emb w).1) (X.θ w)
  bas : ∀ v : B.P, IsSplitBasis (B.τ v) X.L (X.bas v)
end PositivityTheory.ThKG.Tow.Pln
end


