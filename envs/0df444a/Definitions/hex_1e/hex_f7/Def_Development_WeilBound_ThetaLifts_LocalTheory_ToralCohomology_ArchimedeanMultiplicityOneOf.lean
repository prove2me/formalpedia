-- Prove2me | Definitions.hex_1e.hex_f7.Def_Development_WeilBound_ThetaLifts_LocalTheory_ToralCohomology_ArchimedeanMultiplicityOneOf
-- name    : Development_WeilBound_ThetaLifts_LocalTheory_ToralCohomology_ArchimedeanMultiplicityOneOf
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T23:49:21.528297+00:00
-- url     : https://prove2.me/theorems/1ef7f70a-3c3e-5461-abcc-0a83f025398a
-- title:
--   Archimedean Multiplicity One Of
-- statement:
--   Definitions and structural lemmas for Archimedean Multiplicity One Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ToralCohomology/ArchimedeanMultiplicityOneOf.lean

import Definitions.hex_80.hex_2c.Def_Development_WeilBound_ThetaLifts_LocalTheory_ToralCohomology_EmbeddingTransposeVectorZero
import Definitions.hex_54.hex_31.Def_Development_WeilBound_ThetaLifts_LocalTheory_ToralCohomology_ExistsTorus
import Definitions.hex_57.hex_60.Def_Development_WeilBound_ThetaLifts_LocalTheory_UnramifiedDeterminedBySpherical
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_2a.hex_e6.Thm_GlobalTheory_LFun_UnrAt_inv
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_b2.hex_34.Thm_GlobalTheory_SmGL_IsSmoothChar_inv
import Theorems.hex_26.hex_9e.Thm_GlobalTheory_SplitFlip_IsCoeffRing_inv
import Theorems.hex_d1.hex_14.Thm_GlobalTheory_SplitFlip_IsRightTranslationIsometric_inv
import Theorems.hex_2e.hex_43.Thm_GlobalTheory_SplitHecke_GInt_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix Classical
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.RealLift PositivityTheory.ThKG.Loc
open FockH1Action (Mat Ix cPair)
open Formalism.BasicNotions.TH (upq Jm)
open GlobalTheory.Doubling (absE)
namespace PositivityTheory.ThKG.CayleyTransformDarboux
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {R S R₁ S₁ d d₁ : ℕ}
structure FD (B : Base F E) (H' : Plane E d d₁) (m : Emb R S R₁ S₁) (C : InfinitePlace F → Matrix (Fin d) (Ix R S) ℂ)
    (C₁ : InfinitePlace F → Matrix (Fin d₁) (Ix R₁ S₁) ℂ) (n n' : InfinitePlace F → ℂ) : Prop where
  cm : IsCMExt F E σ
  n0 : ∀ w, n w ≠ 0
  hx : ∀ w, (fun i => (B.emb w).1 (H'.x i)) = n w • C w *ᵥ m.x
  hy : ∀ w, (fun i => (B.emb w).1 (H'.y i)) = n' w • C w *ᵥ m.y
  hι : ∀ w, C w * m.P = H'.ι.map (B.emb w).1 * C₁ w
  inv : ∀ w, ∃ A : Matrix (Ix R₁ S₁) (Fin d₁) ℂ, C₁ w * A = 1
variable {B : Base F E} {W : Spc F E d} {W₁ : Spc F E d₁} {H' : Plane E d d₁} {m : Emb R S R₁ S₁}
  {C : InfinitePlace F → Matrix (Fin d) (Ix R S) ℂ} {C₁ : InfinitePlace F → Matrix (Fin d₁) (Ix R₁ S₁) ℂ}
  {n n' : InfinitePlace F → ℂ}
end PositivityTheory.ThKG.CayleyTransformDarboux
end


