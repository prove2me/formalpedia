-- Prove2me | Definitions.hex_c0.hex_3d.Def_GroundTheory_PAdicHodge_ExtRobbaEigenStep
-- name    : GroundTheory_PAdicHodge_ExtRobbaEigenStep
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T19:22:40.246162+00:00
-- url     : https://prove2.me/theorems/c03dce5f-bb3e-5c88-b9af-b6bd02c6232b
-- title:
--   Ext Robba Eigen Step
-- statement:
--   Definitions and structural lemmas for Ext Robba Eigen Step, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaEigenStep.lean

import Mathlib
import Definitions.hex_ac.hex_9c.Def_GroundTheory_PAdicHodge_ExtRobbaEigenGlue
import Theorems.hex_62.hex_ab.Thm_GroundTheory_PAdicHodge_Robba_coeff_single
import Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
import Theorems.hex_83.hex_4f.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_coe_powRad
import Theorems.hex_f2.hex_17.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_coe_powRadRoot
import Theorems.hex_e9.hex_8a.Thm_GroundTheory_PAdicHodge_TeichLift_coeffB_invSelf
import Theorems.hex_f1.hex_68.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_ofCoeff
import Theorems.hex_cc.hex_81.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_zero_elem
import Theorems.hex_8a.hex_9e.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.Robba.coeff_single
attribute [local simp] GroundTheory.PAdicHodge.Robba.single_zero_one
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.TeichFrob.coe_powRad
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.TeichFrob.coe_powRadRoot
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_ofCoeff
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_zero_elem
attribute [local simp] P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0


set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.PAdicHodge
open Laurent Filter Topology UniformSpace
namespace TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
theorem convAll_π : T.ConvAll (algebraMap Γ T.B T.π) := by
  simpa using convAll_π_pow (T := T) 1
theorem convAll_invSelf : T.ConvAll (IsLocalization.Away.invSelf T.π) := fun ρ _ _ => by
  rw [coeffB_invSelf]; exact convergesAt_pi_single _ _ _
variable (T) in

def piE (σ : Set.Ioo (0 : ℝ) 1) : T.RobbaExt σ := T.ofAll _ convAll_π σ
variable (T) in

def piInvE (σ : Set.Ioo (0 : ℝ) 1) : T.RobbaExt σ := T.ofAll _ convAll_invSelf σ
namespace TeichFrob
variable (F : T.TeichFrob) {n : ℕ}
def twistFrob {ρ : Set.Ioo (0 : ℝ) 1} (A : Matrix (Fin n) (Fin n) (T.RobbaExt ρ)) (N : ℕ)
    (τ : Set.Ioo (0 : ℝ) 1) (hτ : ((F.powRadius τ : Set.Ioo (0 : ℝ) 1) : ℝ) ≤ ρ)
    (w : Fin n → T.RobbaExt τ) : Fin n → T.RobbaExt (F.powRadius τ) :=
  fun i => T.piInvE (F.powRadius τ) ^ N * ∑ j, T.res hτ (A i j) * F.extFrob τ (w j)
variable {F}
variable {ρ : Set.Ioo (0 : ℝ) 1} (A : Matrix (Fin n) (Fin n) (T.RobbaExt ρ)) (N : ℕ)
def untwist (A' : Matrix (Fin n) (Fin n) (T.RobbaExt ρ)) (N : ℕ) (w : Fin n → T.RobbaExt ρ) :
    Fin n → T.RobbaExt (F.rootRadius ρ) :=
  fun i => F.extFrobSymm ρ (T.piE ρ ^ N * (A'.mulVec w) i)
theorem le_rootRadius (τ : Set.Ioo (0 : ℝ) 1) : (τ : ℝ) ≤ F.rootRadius τ :=
  Real.self_le_rpow_of_le_one τ.2.1.le τ.2.2.le
    (inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.2 F.q_pos.ne'))
end TeichFrob
end TeichLift
end GroundTheory.PAdicHodge
namespace GroundTheory.PAdicHodge
open Laurent Filter Topology UniformSpace
namespace TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
namespace TeichFrob
variable (F : T.TeichFrob) {n : ℕ}
def radPow (ρ : Set.Ioo (0 : ℝ) 1) : Set.Ioc (0 : ℝ) ρ :=
  ⟨(F.powRadius ρ : ℝ), (F.powRadius ρ).2.1, F.powRadius_le_self ρ⟩
def radPow2 (ρ : Set.Ioo (0 : ℝ) 1) : Set.Ioc (0 : ℝ) ρ :=
  ⟨(F.powRadius (F.powRadius ρ) : ℝ), (F.powRadius (F.powRadius ρ)).2.1,
    (F.powRadius_le_self _).trans (F.powRadius_le_self ρ)⟩
variable {F}
end TeichFrob
end TeichLift
end GroundTheory.PAdicHodge
namespace GroundTheory.PAdicHodge
open Laurent Filter Topology UniformSpace
namespace TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
namespace TeichFrob
variable {F : T.TeichFrob} {n : ℕ}
end TeichFrob
end TeichLift
end GroundTheory.PAdicHodge


