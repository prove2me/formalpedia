-- Prove2me | Definitions.hex_80.hex_13.Def_Carlson_R_RayKernel
-- name    : Carlson_R_RayKernel
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T15:47:17.753398+00:00
-- url     : https://prove2.me/theorems/801327a8-8c2f-5559-b3f6-ec4278e51c20
-- title:
--   Ray Kernel
-- statement:
--   Definitions and structural lemmas for Ray Kernel, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/RayKernel.lean

module
public import Definitions.hex_0d.hex_03.Def_Carlson_R_Relations
public import Definitions.hex_64.hex_d6.Def_Carlson_R_SingleIntegral_PositiveRay
public import Mathlib.Analysis.MellinTransform
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory Filter Asymptotics
open scoped Classical Topology
@[expose] public section
noncomputable section
namespace DirichletTransform
variable {ι : Type*} [Fintype ι]
def carlsonRayProduct (c z : ι → ℂ) (x : ℝ) : ℂ :=
  ∏ i, (1 + (x : ℂ) * z i) ^ (c i)
def carlsonRayDerivative (a : ℂ) (c z : ι → ℂ) (x : ℝ) : ℂ :=
  a * ((x : ℂ) ^ (a - 1) * carlsonRayProduct c z x) +
    ∑ i, (c i * z i) * ((x : ℂ) ^ a * carlsonRayProduct (c - Pi.single i 1) z x)
end DirichletTransform
end


