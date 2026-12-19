-- Prove2me | Definitions.hex_a0.hex_01.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ArchimedeanSchwartz_ArchimedeanDerivatives_IsOpenEmbeddingVal
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ArchimedeanSchwartz_ArchimedeanDerivatives_IsOpenEmbeddingVal
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-19T00:38:49.155484+00:00
-- url     : https://prove2.me/theorems/a0014d61-94c1-5948-a678-1f9866997d97
-- title:
--   Is Open Embedding Val
-- statement:
--   Definitions and structural lemmas for Is Open Embedding Val, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ArchimedeanSchwartz/ArchimedeanDerivatives/IsOpenEmbeddingVal.lean

import Definitions.hex_99.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ArchimedeanSchwartz_ShiftOf
import Definitions.hex_77.hex_83.Def_GroundTheory_AutomorphicForms_RealGroupsHaar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix GlobalTheory.CuspRep GroundTheory.Automorphic
namespace UpperTheory.V.Z.Inf
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
def lm (y : Lie K n) : Lie K n →ₗ[ℝ] Lie K n :=
  LinearMap.mulLeft ℝ (A := Matrix (Fin n) (Fin n) (InfinitePlace K → ℂ)) (Matrix.of y)
def placeOut (K : Type) [Field K] [NumberField K] (n : ℕ) :
    Lie K n ≃ₗ[ℝ] (InfinitePlace K → Matrix (Fin n) (Fin n) ℂ) where
  toFun x v := Matrix.of fun i j => x i j v
  invFun y i j v := y v i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
end UpperTheory.V.Z.Inf


