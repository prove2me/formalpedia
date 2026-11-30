-- Prove2me | Definitions.hex_d3.hex_b1.Def_GroundTheory_HeightsAndTheta_Theta_WeilNonarchProps
-- name    : GroundTheory_HeightsAndTheta_Theta_WeilNonarchProps
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T17:42:57.406324+00:00
-- url     : https://prove2.me/theorems/d3b186ff-7881-5e4e-a046-1ff8e6fdc67c
-- title:
--   Weil Nonarch Props
-- statement:
--   Definitions and structural lemmas for Weil Nonarch Props, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/WeilNonarchProps.lean

import Mathlib
import Definitions.hex_23.hex_a3.Def_GroundTheory_HeightsAndTheta_Theta_WeilNonarch
import Definitions.hex_1e.hex_f6.Def_GroundTheory_LocalFields_LocalZeta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GroundTheory.Heights₂.Theta
open GroundTheory.LocalField ValuativeRel MeasureTheory Measure Topology Filter Matrix
open scoped WithZero NNReal ENNReal Pointwise ComplexConjugate
set_option linter.unusedSectionVars false
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable [MeasurableSpace F] [BorelSpace F] {ψ : AddChar F Circle}
section ChangeOfVariables
def linearEquivHomeomorph (L : (ι → F) ≃ₗ[F] (ι → F)) : (ι → F) ≃ₜ (ι → F) where
  toEquiv := L.toEquiv
  continuous_toFun := L.toLinearMap.continuous_on_pi
  continuous_invFun := L.symm.toLinearMap.continuous_on_pi
end ChangeOfVariables
section Subgroups
def gaussSet (ψ : AddChar F Circle) (A : Matrix ι ι F) (Λ : Set (ι → F)) : ℂ :=
  ∫ x in Λ, (ψ (quadForm A x) : ℂ) ∂selfDualPi ι ψ
variable (hψ : Continuous ψ) (hψ1 : ψ ≠ 1)
include hψ
include hψ1
end Subgroups
section Isometry
variable (hψ : Continuous ψ) (hψ1 : ψ ≠ 1)
include hψ hψ1
end Isometry
section Neg
variable (hψ : Continuous ψ) (hψ1 : ψ ≠ 1)
include hψ hψ1
end Neg
section OrthogonalSum
variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable (hψ : Continuous ψ) (hψ1 : ψ ≠ 1)
include hψ hψ1
end OrthogonalSum
end GroundTheory.Heights₂.Theta


