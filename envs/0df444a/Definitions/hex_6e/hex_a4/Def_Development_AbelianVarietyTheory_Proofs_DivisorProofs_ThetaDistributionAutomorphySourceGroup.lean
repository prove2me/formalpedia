-- Prove2me | Definitions.hex_6e.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaDistributionAutomorphySourceGroup
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaDistributionAutomorphySourceGroup
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T20:18:06.669741+00:00
-- url     : https://prove2.me/theorems/6ea4cfd0-7c99-59a9-b0a5-2947372f2f53
-- title:
--   Theta Distribution Automorphy Source Group
-- statement:
--   Definitions and structural lemmas for Theta Distribution Automorphy Source Group, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaDistributionAutomorphySourceGroup.lean

import Mathlib
import Definitions.hex_4b.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitaryOnTheta
import Definitions.hex_2a.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsInverseChart
import Definitions.hex_fa.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDualGOfGQ
import Definitions.hex_bf.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaDistributionInvariantRationalTargetStatement
import Theorems.hex_3f.hex_a8.Thm_GlobalTheory_UpqTopology_left_inv
import Theorems.hex_1f.hex_89.Thm_P2M_Formalism_L2_DIV_map_one__d0eedca16a10
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum GlobalTheory.WeilParts MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.DualSwap
variable {D : D7}
def trF {m n : ℕ} : (Mx D m n → ℂ) ≃ₗ[ℂ] (Mx D n m → ℂ) where
  toFun f x := f xᵀ
  invFun f x := f xᵀ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
variable (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) (ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E))
  (ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)) (hS : IsSelfDualC S ΛS) (hT : IsSelfDualC T ΛT)
def trA {m n : ℕ} : Mx D m n →+ Mx D n m where
  toFun x := xᵀ
  map_zero' := rfl
  map_add' _ _ := rfl
def swapOm (om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)) :
    GA D (dualSp T ΛT hT) × GA D (dualSp S ΛS hS) →* Module.End ℂ (WO (dualSp T ΛT hT) (dualSp S ΛS hS) → ℂ) where
  toFun p := (trF : (WO S T → ℂ) ≃ₗ[ℂ] _).toLinearMap ∘ₗ om (dualG S ΛS hS p.2, dualG T ΛT hT p.1) ∘ₗ
    (trF : _ ≃ₗ[ℂ] (WO S T → ℂ)).toLinearMap
  map_one' := by
    refine LinearMap.ext fun f => ?_
    have : ((dualG S ΛS hS 1, dualG T ΛT hT 1) : GA D S × GA D T) = 1 := by rw [map_one, map_one]; rfl
    change trF (om (dualG S ΛS hS 1, dualG T ΛT hT 1) (trF f)) = f
    rw [this, map_one]; rfl
  map_mul' p q := by
    refine LinearMap.ext fun f => ?_
    have : ((dualG S ΛS hS (p.2 * q.2), dualG T ΛT hT (p.1 * q.1)) : GA D S × GA D T) =
      (dualG S ΛS hS p.2, dualG T ΛT hT p.1) * (dualG S ΛS hS q.2, dualG T ΛT hT q.1) := by rw [map_mul, map_mul]; rfl
    change trF (om (dualG S ΛS hS (p.2 * q.2), dualG T ΛT hT (p.1 * q.1)) (trF f)) =
      trF (om (dualG S ΛS hS p.2, dualG T ΛT hT p.1) (om (dualG S ΛS hS q.2, dualG T ΛT hT q.1) (trF f)))
    rw [this, map_mul]; rfl
end GlobalTheory.DualSwap
end


