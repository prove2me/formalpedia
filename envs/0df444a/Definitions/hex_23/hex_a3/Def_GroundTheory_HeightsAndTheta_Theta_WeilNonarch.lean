-- Prove2me | Definitions.hex_23.hex_a3.Def_GroundTheory_HeightsAndTheta_Theta_WeilNonarch
-- name    : GroundTheory_HeightsAndTheta_Theta_WeilNonarch
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T17:36:40.637165+00:00
-- url     : https://prove2.me/theorems/23a3d0ff-7a6b-50b2-93c6-a64245ac74f3
-- title:
--   Weil Nonarch
-- statement:
--   Definitions and structural lemmas for Weil Nonarch, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/WeilNonarch.lean

import Mathlib
import Definitions.hex_94.hex_f8.Def_GroundTheory_HeightsAndTheta_Theta_WeilBox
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
open scoped WithZero NNReal ENNReal Pointwise
set_option linter.unusedSectionVars false
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
def quadForm (A : Matrix ι ι F) (x : ι → F) : F := x ⬝ᵥ A *ᵥ x
variable [MeasurableSpace F] [BorelSpace F]
def gaussBox (ψ : AddChar F Circle) (A : Matrix ι ι F) (N : ℤ) : ℂ :=
  ∫ x in (valBox F ι (-N) : Set (ι → F)), (ψ (quadForm A x) : ℂ) ∂selfDualPi ι ψ
def IsWeilIndex (ψ : AddChar F Circle) (A : Matrix ι ι F) (γ : ℂ) : Prop :=
  ∀ f ∈ schwartzBruhatPi F ι,
    ∫ x, fourierPi ψ f x * (ψ (quadForm A x) : ℂ) ∂selfDualPi ι ψ =
      γ * (((NNReal.sqrt (modulus ((2 : F) • A).det))⁻¹ : ℝ≥0) : ℝ) *
        ∫ y, f y * (ψ (-(quadForm A⁻¹ y) / 4) : ℂ) ∂selfDualPi ι ψ
open Classical in

def weilIndex (ψ : AddChar F Circle) (A : Matrix ι ι F) : ℂ :=
  if h : ∃ γ, IsWeilIndex ψ A γ then h.choose else 0
variable {ψ : AddChar F Circle}
variable (hψ : Continuous ψ) (hψ1 : ψ ≠ 1)
include hψ
include hψ1
end GroundTheory.Heights₂.Theta


