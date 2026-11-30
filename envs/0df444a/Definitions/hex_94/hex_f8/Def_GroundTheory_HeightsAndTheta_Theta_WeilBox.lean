-- Prove2me | Definitions.hex_94.hex_f8.Def_GroundTheory_HeightsAndTheta_Theta_WeilBox
-- name    : GroundTheory_HeightsAndTheta_Theta_WeilBox
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T11:45:44.452784+00:00
-- url     : https://prove2.me/theorems/94f85aed-e18a-449c-8881-5a10468a97ee
-- title:
--   Weil Box
-- statement:
--   Definitions and structural lemmas for Weil Box, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/WeilBox.lean

import Mathlib
import Definitions.hex_04.hex_6c.Def_GroundTheory_LocalFields_LocalFourier
import Definitions.hex_d7.hex_d1.Def_GroundTheory_AutomorphicForms_MeasuresModulus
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
variable {ι : Type*} [Fintype ι]
section Boxes
variable (F ι) in

def valBox (n : ℤ) : AddSubgroup (ι → F) := AddSubgroup.pi Set.univ fun _ => valBall F n
variable [MeasurableSpace F] [BorelSpace F]
end Boxes
section SchwartzBruhat
variable (F ι) in

def schwartzBruhatPi : Submodule ℂ ((ι → F) → ℂ) where
  carrier := {f | IsLocallyConstant f ∧ HasCompactSupport f}
  add_mem' hf hg := ⟨hf.1.add hg.1, hf.2.add hg.2⟩
  zero_mem' := ⟨IsLocallyConstant.const 0, HasCompactSupport.zero⟩
  smul_mem' c _ hf := ⟨hf.1.comp (c • ·), hf.2.smul_left (f := fun _ => c)⟩
end SchwartzBruhat
section Fourier
variable [MeasurableSpace F] [BorelSpace F]
variable (ι) in

def selfDualPi (ψ : AddChar F Circle) : Measure (ι → F) :=
  Measure.pi fun _ : ι => selfDualMeasure ψ
instance (ψ : AddChar F Circle) : (selfDualPi ι ψ).IsAddHaarMeasure := by
  unfold selfDualPi
  infer_instance
def fourierPi (ψ : AddChar F Circle) (f : (ι → F) → ℂ) (y : ι → F) : ℂ :=
  ∫ x, f x * (ψ (x ⬝ᵥ y) : ℂ) ∂selfDualPi ι ψ
variable {ψ : AddChar F Circle}
variable (hψ : Continuous ψ) (hψ1 : ψ ≠ 1)
include hψ
include hψ1
end Fourier
end GroundTheory.Heights₂.Theta


