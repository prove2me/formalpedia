-- Prove2me | solution 1 for P2M_PI_Dv_GLP_majAt_selfadj__941a67e8f641
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T03:30:29.824168+00:00
-- url     : https://prove2.me/submissions/4868bf32-32db-4496-9994-9e13a7b3211b

import Mathlib
import Definitions.hex_8f.hex_89.Def_Formalism_PeriodIntegrals_DivisionRowsRationalLattice
import Definitions.hex_12.hex_d3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ProjectionLattices_MajAtZeroRight
import Theorems.hex_da.hex_8f.Thm_P2M_PI_Dv_GLP_majAt_smul_left__f0d32a8c4a2c
import Theorems.hex_e7.hex_bb.Thm_P2M_PI_Dv_GLP_majAt_smul_right__94911536fc59
import Theorems.hex_85.hex_48.Thm_P2M_PI_Dv_GLP_majAt_sum_left__58318ab8d2d1
import Theorems.hex_64.hex_aa.Thm_P2M_PI_Dv_GLP_majAt_sum_right__14e5aa179fb6
import Theorems.hex_2a.hex_31.Thm_P2M_PI_Dv_GLP_majAt_inv__221800ad7a3f
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
noncomputable section
open PI PI.Dv PI.Dv.GLP
open Formalism.HermitianLatticesTheory NumberField
variable {K V ι : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [Fintype ι] [DecidableEq ι] (b : Module.Basis ι K V) (X : InfinitePlace K → Matrix ι ι ℂ)
  (v : InfinitePlace K)
namespace PI.Dv.GLP
theorem _root_.solution [NumberField.IsTotallyComplex K] {G : Type} [Group G] [Fintype G]
    (ρ : Representation K G V) (hρ : ∀ g x, normAt b X v (ρ g x) = normAt b X v x)
    (a : G → K) (ha : ∀ g, star (v.embedding (a g)) = v.embedding (a g⁻¹)) (x y : V) :
    majAt b X v ((∑ g, a g • ρ g) x) y = majAt b X v x ((∑ g, a g • ρ g) y) := by
  have hρ' : ∀ g, majAt b X v (ρ g x) y = majAt b X v x (ρ g⁻¹ y) := fun g => by
    have e : ρ g (ρ g⁻¹ y) = y := by
      show (ρ g * ρ g⁻¹) y = y
      rw [← map_mul, mul_inv_cancel, map_one]
      rfl
    have h := majAt_inv' b X v (ρ g) (hρ g) x (ρ g⁻¹ y)
    rwa [e] at h
  simp only [LinearMap.sum_apply, LinearMap.smul_apply]
  rw [majAt_sum_left', majAt_sum_right']
  simp only [majAt_smul_left', majAt_smul_right', ha, hρ']
  exact Fintype.sum_equiv (Equiv.inv G) _ _ (fun _ => rfl)
end PI.Dv.GLP
