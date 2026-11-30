-- Prove2me | Definitions.hex_4d.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyTransition
-- name    : GroundTheory_HeightsAndTheta_Heights_FubiniStudyTransition
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T08:32:37.624919+00:00
-- url     : https://prove2.me/theorems/4dc36cfb-89a8-400f-95fb-2590885efc28
-- title:
--   Fubini Study Transition
-- statement:
--   Definitions and structural lemmas for Fubini Study Transition, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyTransition.lean

import Mathlib
import Definitions.hex_c4.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyChern
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero


set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights
open scoped ComplexConjugate Matrix
open Set
noncomputable section
variable {N : ℕ}
namespace CP
def hpair (V W : Fin (N + 1) → ℂ) : ℂ := ∑ m, V m * conj (W m)
def fsHerm (p V W : Fin (N + 1) → ℂ) : ℂ :=
  (hpair V W * hpair p p - hpair V p * hpair p W) / ((2 * Real.pi : ℂ) * hpair p p ^ 2)
def liftVec (i : Fin (N + 1)) (ξ : Fin N → ℂ) : Fin (N + 1) → ℂ := Fin.insertNth i 0 ξ
@[simp] lemma liftVec_self (i : Fin (N + 1)) (ξ : Fin N → ℂ) : liftVec i ξ i = 0 := by
  simp [liftVec]
@[simp] lemma liftVec_succAbove (i : Fin (N + 1)) (ξ : Fin N → ℂ) (k : Fin N) :
    liftVec i ξ (i.succAbove k) = ξ k := by
  simp [liftVec]
def transition (i j : Fin (N + 1)) (z : Fin N → ℂ) : Fin N → ℂ := chartCoord j (chartInv i z)
def liftCLM (i : Fin (N + 1)) : (Fin N → ℂ) →L[ℂ] (Fin (N + 1) → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := liftVec i
      map_add' := fun ξ η => by
        funext m
        obtain rfl | ⟨k, rfl⟩ := Fin.eq_self_or_eq_succAbove i m <;> simp
      map_smul' := fun c ξ => by
        funext m
        obtain rfl | ⟨k, rfl⟩ := Fin.eq_self_or_eq_succAbove i m <;> simp }
def transitionJac (i j : Fin (N + 1)) (z : Fin N → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  LinearMap.toMatrix' (fderiv ℂ (transition i j) z : (Fin N → ℂ) →ₗ[ℂ] (Fin N → ℂ))
end CP
end
end GroundTheory.Heights₂.Heights


