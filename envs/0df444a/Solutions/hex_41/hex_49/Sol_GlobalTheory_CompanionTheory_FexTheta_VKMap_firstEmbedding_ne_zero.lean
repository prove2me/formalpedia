-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FexTheta.VKMap.firstEmbedding_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:48:21.299811+00:00
-- url     : https://prove2.me/submissions/001586a6-efe7-4c1c-80d2-61ae5ffee8c8

import Mathlib
import Definitions.hex_65.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsReps
import Definitions.hex_2d.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitPlaceEmbeddingPropertiesStatement
import Definitions.hex_b2.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValuationVectorHomomorphism
import Theorems.hex_16.hex_00.Thm_GlobalTheory_CompanionTheory_FexTheta_VKMap_degreeOneEmbedding_algebraMap_split
import Theorems.hex_df.hex_70.Thm_GroundTheory_LocalField_IsIrrCharacter_one_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open Ad3.R (G2 Jd md KA LInv IsLoc2 pt pri dia2)
open scoped NumberField.AdeleRing ValuativeRel
open GroundTheory.Global.AdicLiesOver
open GlobalTheory.CompanionTheory.FexTheta
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FexTheta GlobalTheory.CompanionTheory.FexTheta.VKMap
variable {K : Type} [Field K] [NumberField K] {c : HeckeCharacter K} {v : Pl}
namespace GlobalTheory.CompanionTheory.FexTheta.VKMap
theorem _root_.solution (hK : Module.finrank ℚ K = 2) (L : LM c v) (hL : L.ok) {ξ : K} (hξ : ξ ≠ 0) :
    e1 L ξ ≠ 0 := by
  cases L with
  | @sp w₁ w₂ h₁ h₂ Φ =>
    intro h
    have h' : dg1 v w₁ ξ = 0 := h
    have := degreeOneEmbedding_algebraMap_split (v := v) hK w₁ w₂ hL.1 ξ
    rw [h', map_zero] at this
    exact hξ ((algebraMap K (Kv K w₁)).injective (by rw [← this, map_zero]))
  | ns w σ η Φ => exact one_ne_zero
end GlobalTheory.CompanionTheory.FexTheta.VKMap
