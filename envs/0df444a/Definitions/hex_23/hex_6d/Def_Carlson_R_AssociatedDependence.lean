-- Prove2me | Definitions.hex_23.hex_6d.Def_Carlson_R_AssociatedDependence
-- name    : Carlson_R_AssociatedDependence
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T04:40:28.360372+00:00
-- url     : https://prove2.me/theorems/236d12ec-20ae-5270-a788-e4cb65556146
-- title:
--   Associated Dependence
-- statement:
--   Definitions and structural lemmas for Associated Dependence, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/AssociatedDependence.lean

module
public import Definitions.hex_f9.hex_0f.Def_Carlson_R_Associated_ExponentReduction
public import Definitions.hex_0d.hex_03.Def_Carlson_R_Relations
public import Mathlib.LinearAlgebra.Dimension.Constructions
set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory
open scoped Classical
@[expose] public section
noncomputable section CarlsonR
namespace DirichletTransform
variable {ι : Type*} [Fintype ι]
abbrev CarlsonVariableFunctions (ι : Type*) [Fintype ι] :=
  {z : ι → ℂ // z ∈ carlsonRVariableDomain} → ℂ
local instance _p2m_local_instance_5297bd957d_37 : Module (MvPolynomial ι ℂ)
    ({z : ι → ℂ // z ∈ carlsonRVariableDomain} → ℂ) :=
  Module.compHom _ (RingHom.pi
    (fun z : {z : ι → ℂ // z ∈ carlsonRVariableDomain} => MvPolynomial.eval z.1))
end DirichletTransform
end CarlsonR


