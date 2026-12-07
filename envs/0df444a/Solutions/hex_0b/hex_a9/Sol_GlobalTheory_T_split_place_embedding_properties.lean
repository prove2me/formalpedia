-- Prove2me | solution 1 for GlobalTheory.T.split_place_embedding_properties
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:41:21.237792+00:00
-- url     : https://prove2.me/submissions/98f0b0ea-5871-4aa9-98ed-d1242e7518da

import Mathlib
import Definitions.hex_05.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitPlaceEmbeddingProperties
import Mathlib
import Definitions.hex_65.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsReps
import Definitions.hex_2d.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitPlaceEmbeddingPropertiesStatement
import Theorems.hex_39.hex_0f.Thm_GlobalTheory_CompanionTheory_SpAlg_split_place_embeddings_norm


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 2 → ∀ (v : Pl) (w₁ w₂ : PlK K)
  [w₁.asIdeal.LiesOver v.asIdeal] [w₂.asIdeal.LiesOver v.asIdeal], w₁ ≠ w₂ →
    (∀ ξ : K, algebraMap (Qv v) (Kv K w₁) (dg1 v w₁ ξ) = algebraMap K (Kv K w₁) ξ) ∧
    (∀ ξ : K, algebraMap (Qv v) (Kv K w₂) (dg1 v w₂ ξ) = algebraMap K (Kv K w₂) ξ) ∧
    ∀ ξ : K, dg1 v w₁ ξ * dg1 v w₂ ξ = ((Algebra.norm ℚ ξ : ℚ) : Qv v) := by
  first | exact @GlobalTheory.CompanionTheory.SpAlg.split_place_embeddings_norm | exact GlobalTheory.CompanionTheory.SpAlg.split_place_embeddings_norm | (intros; apply GlobalTheory.CompanionTheory.SpAlg.split_place_embeddings_norm <;> assumption)
end _root_.GlobalTheory.T
