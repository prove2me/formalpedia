-- Prove2me | Definitions.hex_d3.hex_53.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixSchwartz
-- name    : GroundTheory_AutomorphicForms_GL2_GJMatrixSchwartz
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T08:10:49.522219+00:00
-- url     : https://prove2.me/theorems/d3534977-f0ce-4af9-8892-d6e891c0638b
-- title:
--   GJMatrix Schwartz
-- statement:
--   Definitions and structural lemmas for GJMatrix Schwartz, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJMatrixSchwartz.lean

import Mathlib
import Definitions.hex_f8.hex_71.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixAdelic
import Definitions.hex_bd.hex_4c.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixCoord
import Definitions.hex_17.hex_fd.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GroundTheory.Automorphic.GJMatrix
open GroundTheory.Global NumberField NumberField.mixedEmbedding MeasureTheory Matrix
open scoped NumberField.AdeleRing
noncomputable section
variable (K : Type*) [Field K] [NumberField K] (n : ℕ)
variable {K n} in

def matrixCoordEquiv {X : Type*} : Matrix (Fin n) (Fin n) X ≃ (Fin n × Fin n → X) where
  toFun := matrixCoord
  invFun z := Matrix.of fun i j ↦ z (i, j)
  left_inv _ := rfl
  right_inv _ := rfl
variable {K n} in

def matrixCoordTEquiv {X : Type*} : Matrix (Fin n) (Fin n) X ≃ (Fin n × Fin n → X) where
  toFun := matrixCoordT
  invFun z := Matrix.of fun i j ↦ z (j, i)
  left_inv _ := rfl
  right_inv _ := rfl
section Perm
variable {K} {ι : Type*} [Fintype ι]
end Perm
def adelicMatrixMeasure : Measure (Matrix (Fin n) (Fin n) 𝔸[K]) :=
  matrixMeasure (adeleMeasure K)
def matrixSchwartzBruhat : Submodule ℂ (Matrix (Fin n) (Fin n) 𝔸[K] → ℂ) :=
  (schwartzBruhatPi K (Fin n × Fin n)).comap
    (LinearMap.funLeft ℂ ℂ (matrixCoordEquiv (n := n) (X := 𝔸[K])).symm)
variable {K n}
variable (K) in

def adelicMatrixFourier (Φ : Matrix (Fin n) (Fin n) 𝔸[K] → ℂ) (y : Matrix (Fin n) (Fin n) 𝔸[K]) :
    ℂ :=
  ∫ x, Φ x * (adelicChar K (trace (x * y)) : ℂ) ∂adelicMatrixMeasure K n
def coordFun (Φ : Matrix (Fin n) (Fin n) 𝔸[K] → ℂ) : (Fin n × Fin n → 𝔸[K]) → ℂ :=
  fun z ↦ Φ (Matrix.of fun i j ↦ z (i, j))
end
end GroundTheory.Automorphic.GJMatrix


