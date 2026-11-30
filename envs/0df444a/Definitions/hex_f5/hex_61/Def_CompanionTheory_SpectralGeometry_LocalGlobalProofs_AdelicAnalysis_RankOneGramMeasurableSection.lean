-- Prove2me | Definitions.hex_f5.hex_61.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_RankOneGramMeasurableSection
-- name    : CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_RankOneGramMeasurableSection
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T14:08:44.151056+00:00
-- url     : https://prove2.me/theorems/f561447b-a117-5f27-964e-87988bba8f6a
-- title:
--   Rank One Gram Measurable Section
-- statement:
--   Definitions and structural lemmas for Rank One Gram Measurable Section, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/RankOneGramMeasurableSection.lean

import Mathlib
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_b4.hex_44.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorInvolutionAlgebraPropertiesStatement
import Definitions.hex_fe.hex_a5.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_UnitsOpenEmbeddingLocalTensorStatement
import Definitions.hex_1f.hex_61.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicUnitaryGroupLocallyCompactStatement
import Definitions.hex_0f.hex_29.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRingStatement
import Definitions.hex_db.hex_3b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_WittExtensionArtinianRingStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
namespace GlobalTheory.CompanionTheory.SW.OrbitSection
section Alg
variable {A : Type} [CommRing A] {n : Type} [Fintype n] [DecidableEq n]
def rowOf (τ : A →+* A) (J : Matrix n n A) (d : n → A) : n → A :=
  Matrix.vecMul (fun k => τ (d k)) J
def reflM (τ : A →+* A) (J : Matrix n n A) (a : A) (d : n → A) : Matrix n n A :=
  1 - a • Matrix.vecMulVec d (rowOf τ J d)
end Alg
section Sel
def selP {W : Type*} (Z : Set W) (V : ℕ → Set W) : ℕ → W → Prop
  | 0, y => y ∉ Z
  | k + 1, y => y ∈ V k
open Classical in

def selT {W G : Type*} (g₁ : G) (Z : Set W) (V : ℕ → Set W) (f : ℕ → W → G) : ℕ → W → G
  | 0, _ => g₁
  | k + 1, y => (V k ∩ Z).piecewise (f k) (fun _ => g₁) y
end Sel
section Local
variable {K : Type} [CommRing K] {n : Type} [Fintype n] [DecidableEq n]
end Local
end GlobalTheory.CompanionTheory.SW.OrbitSection


