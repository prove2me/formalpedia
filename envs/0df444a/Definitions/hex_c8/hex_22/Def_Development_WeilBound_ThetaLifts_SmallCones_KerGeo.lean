-- Prove2me | Definitions.hex_c8.hex_22.Def_Development_WeilBound_ThetaLifts_SmallCones_KerGeo
-- name    : Development_WeilBound_ThetaLifts_SmallCones_KerGeo
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T08:12:51.112218+00:00
-- url     : https://prove2.me/theorems/c822f87a-5d5b-5407-a3ef-5003b5654fee
-- title:
--   Ker Geo
-- statement:
--   Definitions and structural lemmas for Ker Geo, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SmallCones/KerGeo.lean

import Definitions.hex_58.hex_7f.Def_Development_WeilBound_ThetaLifts_SmallCones_ExpAlg
import Definitions.hex_bc.hex_5d.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_PlaneAd
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace PositivityTheory.ThKCT.Ker
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK PositivityTheory.ThKEst PositivityTheory.ThKG PositivityTheory.ThKG.Tow PositivityTheory.Mix
open GlobalTheory.Doubling (absE)
open Matrix (vecMulVec)
section Alg
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S] {c : S →ₐ[R] S} {n d n₁ d₁ : ℕ}
  {J : Matrix (Fin n) (Fin n) S} {J' : Matrix (Fin d) (Fin d) S}
end Alg
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {n d n₁ d₁ m : ℕ} {B : Base F E} {X : Spc F E n} {W : Spc F E d} {X₁ : Spc F E n₁} {W₁ : Spc F E d₁}
structure PG (σ : E →ₐ[F] E) (Y : Spc F E n) (Y₁ : Spc F E n₁) (H : Plane E n n₁) (ε : ℤ) : Prop where
  rat : PlaneOK σ.toRingHom Y.J (ε : E) H.x H.y H.ι
  ad : PlaneOK (cA σ).toRingHom (incM F Y.J) (ε : AE F E) (incV F H.x) (incV F H.y) (incM F H.ι)
  inj : ∀ u, H.ι *ᵥ u = 0 → u = 0
  gram : H.ιᵀ * Y.J * H.ι.map σ = Y₁.J
end PositivityTheory.ThKCT.Ker
end


