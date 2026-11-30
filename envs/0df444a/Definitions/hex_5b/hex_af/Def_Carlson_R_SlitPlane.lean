-- Prove2me | Definitions.hex_5b.hex_af.Def_Carlson_R_SlitPlane
-- name    : Carlson_R_SlitPlane
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T10:47:31.486049+00:00
-- url     : https://prove2.me/theorems/5baf1d28-0fd6-4bdf-b219-68f355e0a099
-- title:
--   Slit Plane
-- statement:
--   Definitions and structural lemmas for Slit Plane, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/SlitPlane.lean

module
public import Definitions.hex_90.hex_43.Def_Carlson_R_Basic
public import Mathlib.Analysis.Complex.Convex
set_option autoImplicit true
@[expose] public section
open Complex
@[expose] public section
noncomputable section
namespace DirichletTransform
variable {ι : Type*} [Fintype ι]
def carlsonRSlitDomain : Set (ι → ℂ) := {z | ∀ i, z i ∈ slitPlane}
end DirichletTransform


