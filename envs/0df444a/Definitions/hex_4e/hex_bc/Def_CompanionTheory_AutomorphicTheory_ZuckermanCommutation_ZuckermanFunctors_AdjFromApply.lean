-- Prove2me | Definitions.hex_4e.hex_bc.Def_CompanionTheory_AutomorphicTheory_ZuckermanCommutation_ZuckermanFunctors_AdjFromApply
-- name    : CompanionTheory_AutomorphicTheory_ZuckermanCommutation_ZuckermanFunctors_AdjFromApply
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T04:17:16.225188+00:00
-- url     : https://prove2.me/theorems/4ebc89a3-a2ce-4ec6-8267-fcdb177b221a
-- title:
--   Adj From Apply
-- statement:
--   Definitions and structural lemmas for Adj From Apply, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/ZuckermanCommutation/ZuckermanFunctors/AdjFromApply.lean

import Definitions.hex_6e.hex_9d.Def_CompanionTheory_AutomorphicTheory_ZuckermanCommutation_ZuckermanFunctors_MultOne
import Theorems.hex_ec.hex_b1.Thm_CompanionTheory_D_Upq_Sm_IsSm_apply
import Theorems.hex_5a.hex_74.Thm_CompanionTheory_Zuck_mAct_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped Kronecker
noncomputable section
namespace CompanionTheory.Zuck
open BranchingSupport Formalism.FourierDecayAlt.ThreeDimData
variable {k r : ℕ}
def uR (ι : Type) [DecidableEq ι] : Matrix (ι × Unit) ι ℂ := fun p d => if p.1 = d then 1 else 0
section
variable {n : ℕ} {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
def adjTo (p : (Fin n → V) →ₗ[ℂ] (Unit → V')) : (Unit → V) →ₗ[ℂ] (Fin n → V') :=
  mAct (uM (Fin n))ᵀ ∘ₗ (on1 p ∘ₗ mAct (cM n)ᵀ)
def adjFrom (i : (Unit → V) →ₗ[ℂ] (Fin n → V')) : (Fin n → V) →ₗ[ℂ] (Unit → V') :=
  mAct (cM n) ∘ₗ (on2 i ∘ₗ mAct (uR (Fin n)))
theorem adjTo_apply (p : (Fin n → V) →ₗ[ℂ] (Unit → V')) (x : Unit → V) (d : Fin n) :
    adjTo p x d = p (Pi.single d (x ())) () := by
  simp [adjTo, mAct_apply, uM, cM, on1, Fintype.sum_prod_type]
  have e : (LinearMap.funLeft ℂ V fun c => (c, d)) ((mAct (cM n)ᵀ) x) = Pi.single d (x ()) := by
    funext c
    simp [LinearMap.funLeft_apply, mAct_apply, cM, Matrix.transpose_apply, Pi.single_apply]
  rw [e]
theorem adjFrom_apply (i : (Unit → V) →ₗ[ℂ] (Fin n → V')) (y : Fin n → V) (u : Unit) :
    adjFrom i y u = ∑ c, i (fun _ => y c) c := by
  simp [adjFrom, mAct_apply, uR, cM, on2, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro c _
  have e : (LinearMap.funLeft ℂ V fun d => (c, d)) ((mAct (uR (Fin n))) y) = fun _ => y c := by
    funext u
    simp [LinearMap.funLeft_apply, mAct_apply, uR]
  rw [e]
def adjEquiv : ((Fin n → V) →ₗ[ℂ] (Unit → V')) ≃ₗ[ℂ] ((Unit → V) →ₗ[ℂ] (Fin n → V')) where
  toFun := adjTo
  invFun := adjFrom
  map_add' p q := LinearMap.ext fun x => funext fun d => by simp [adjTo_apply]
  map_smul' a p := LinearMap.ext fun x => funext fun d => by simp [adjTo_apply]
  left_inv p := LinearMap.ext fun y => funext fun u => by
    rw [adjFrom_apply]
    simp only [adjTo_apply]
    rw [← Finset.sum_apply, ← map_sum, Finset.univ_sum_single]
  right_inv i := LinearMap.ext fun x => funext fun d => by
    rw [adjTo_apply, adjFrom_apply, Finset.sum_eq_single d]
    · simp
    · intro c _ hc
      rw [Pi.single_eq_of_ne hc]
      exact congrFun (map_zero i) c
    · simp
end
end CompanionTheory.Zuck
end


