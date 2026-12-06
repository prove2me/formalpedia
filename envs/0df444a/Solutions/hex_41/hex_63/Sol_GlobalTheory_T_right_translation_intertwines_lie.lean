-- Prove2me | solution 1 for GlobalTheory.T.right_translation_intertwines_lie
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:19:50.961402+00:00
-- url     : https://prove2.me/submissions/9dccbb15-7c89-4358-bf65-88045fa07eab

import Mathlib
import Definitions.hex_4e.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RightTranslationIntertwinesLie
import Definitions.hex_96.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemNilRad
import Definitions.hex_94.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RightTranslationIntertwinesLieStatement
import Theorems.hex_19.hex_cc.Thm_GlobalTheory_TorFin_RightTr_exists_skew_add
import Theorems.hex_ea.hex_5d.Thm_GlobalTheory_TorFin_RightTr_isSkew_conj
import Theorems.hex_36.hex_13.Thm_GlobalTheory_TorFin_RightTr_isSkew_inv_conj
import Theorems.hex_0f.hex_7e.Thm_GlobalTheory_TorFin_RightTr_isUnit_det_of_isUni
import Theorems.hex_24.hex_24.Thm_GlobalTheory_TorFin_RightTr_lineOf_mul
import Theorems.hex_38.hex_b6.Thm_GlobalTheory_TorFin_RightTr_lineOf_zero
import Theorems.hex_00.hex_9c.Thm_GlobalTheory_TorFin_RightTr_prod_ofFn_mul
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open Matrix GlobalTheory.TorFin
open scoped ContDiff
namespace GlobalTheory.TorFin.RightTr
variable {n : ℕ} {G : Type} [Group G] {J : Matrix (Fin n) (Fin n) ℂ} {s : Matrix (Fin n) (Fin n) ℂ → G}
theorem exists_rightTranslation : ∀ (n : ℕ) (G : Type) [Group G] (J : Matrix (Fin n) (Fin n) ℂ) (s : Matrix (Fin n) (Fin n) ℂ → G), Jᴴ = J → IsUnit J.det → IsMulOn J s → ∀ ρ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Module.End ℂ (smLoc J s), IsRightDer J s ρ → ∀ (u : Matrix (Fin n) (Fin n) ℂ) (b : G), IsUni J u → (∀ v, IsUni J v → b * s v = s v * b) → ∃ r : Module.End ℂ (smLoc J s), (∀ (f : smLoc J s) (g : G), (r f).1 g = f.1 (g * (s u * b))) ∧ ∀ Y, r * ρ Y = ρ (u * Y * u⁻¹) * r := by
  intro n G _ J s hH hJ hs ρ hρ u b hu hb
  have hd := isUnit_det_of_isUni hJ hu
  let r : Module.End ℂ (smLoc J s) :=
    { toFun := fun f => ⟨fun g => f.1 (g * (s u * b)), fun k Z hZ g => by
        have h := f.2 k (fun i => u⁻¹ * Z i * u) (fun i => isSkew_inv_conj hJ hu (hZ i)) (g * (s u * b))
        convert h using 2 with t
        beta_reduce
        rw [mul_assoc g, mul_assoc g, prod_ofFn_mul _ _ _ _ fun i => lineOf_mul hJ hs hu hb (hZ i) (t i)]⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have key : ∀ Z, IsSkew J Z → r * ρ Z = ρ (u * Z * u⁻¹) * r := by
    intro Z hZ
    refine LinearMap.ext fun f => Subtype.ext (funext fun g => ?_)
    have h1 := hρ Z hZ f (g * (s u * b)) 0
    have h2 := hρ _ (isSkew_conj hJ hu hZ) (r f) g 0
    rw [lineOf_zero hs, mul_one] at h1 h2
    refine h1.unique ?_
    refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ => ?_)
    change f.1 (g * (s u * b) * lineOf s Z τ) = f.1 (g * lineOf s (u * Z * u⁻¹) τ * (s u * b))
    rw [mul_assoc g (lineOf _ _ _), lineOf_mul hJ hs hu hb (isSkew_conj hJ hu hZ), ← mul_assoc u⁻¹,
      nonsing_inv_mul_cancel_right _ _ hd, nonsing_inv_mul_cancel_left _ _ hd, mul_assoc g]
  refine ⟨r, fun _ _ => rfl, fun Y => ?_⟩
  obtain ⟨A, B, hA, hB, rfl⟩ := exists_skew_add hH hJ Y
  rw [mul_add u, add_mul, mul_smul_comm, smul_mul_assoc, map_add, map_add, map_smul, map_smul, mul_add, add_mul,
    mul_smul_comm, smul_mul_assoc, key A hA, key B hB]
end GlobalTheory.TorFin.RightTr
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.TorFin
open scoped ContDiff
set_option maxHeartbeats 1000000
theorem solution : ∀ (n : ℕ) (G : Type) [Group G] (J : Matrix (Fin n) (Fin n) ℂ) (s : Matrix (Fin n) (Fin n) ℂ → G), Jᴴ = J → IsUnit J.det → IsMulOn J s → ∀ ρ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Module.End ℂ (smLoc J s), IsRightDer J s ρ → ∀ (u : Matrix (Fin n) (Fin n) ℂ) (b : G), IsUni J u → (∀ v, IsUni J v → b * s v = s v * b) → ∃ r : Module.End ℂ (smLoc J s), (∀ (f : smLoc J s) (g : G), (r f).1 g = f.1 (g * (s u * b))) ∧ ∀ Y, r * ρ Y = ρ (u * Y * u⁻¹) * r := by
  first | exact @GlobalTheory.TorFin.RightTr.exists_rightTranslation | exact GlobalTheory.TorFin.RightTr.exists_rightTranslation | (intros; apply GlobalTheory.TorFin.RightTr.exists_rightTranslation <;> assumption)
