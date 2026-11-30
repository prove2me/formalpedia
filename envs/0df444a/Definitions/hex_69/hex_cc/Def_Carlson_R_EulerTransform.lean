-- Prove2me | Definitions.hex_69.hex_cc.Def_Carlson_R_EulerTransform
-- name    : Carlson_R_EulerTransform
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T09:49:56.929778+00:00
-- url     : https://prove2.me/theorems/69cc5617-3355-5418-8c54-6a94c23856d6
-- title:
--   Euler Transform
-- statement:
--   Definitions and structural lemmas for Euler Transform, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/EulerTransform.lean

module
public import Definitions.hex_d6.hex_e9.Def_Carlson_R_SingleIntegral_Continuation
public import Definitions.hex_67.hex_14.Def_Carlson_R_JointParameter
public import Definitions.hex_f5.hex_d1.Def_Carlson_R_SlitJointAnalytic
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory
open scoped Classical Topology
@[expose] public section
noncomputable section
namespace DirichletTransform
variable {ι : Type*} [Fintype ι]
omit [Fintype ι] in
/-- Taking reciprocals preserves the right-half-plane node domain. -/
theorem carlsonRVariableDomain_inv {z : ι → ℂ} (hz : z ∈ carlsonRVariableDomain) :
    (fun i => (z i)⁻¹) ∈ carlsonRVariableDomain := by
  intro i
  change 0 < ((z i)⁻¹).re
  rw [inv_re]
  exact div_pos (hz i) (normSq_pos.mpr (ne_zero_of_re_pos (hz i)))
end DirichletTransform
end


