-- Prove2me | solution 1 for GlobalTheory.T.FormExists
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:26:27.83797+00:00
-- url     : https://prove2.me/submissions/0a91bcd1-27d2-4f42-b9d7-eaf11723b822

import Mathlib
import Definitions.hex_18.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormExists
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_bb.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormExistsStatement
import Theorems.hex_97.hex_09.Thm_GlobalTheory_CharPair_L_detS
import Theorems.hex_5c.hex_71.Thm_GlobalTheory_CharPair_L_grad
import Theorems.hex_69.hex_d2.Thm_GlobalTheory_CharPair_L_inj
import Theorems.hex_94.hex_d9.Thm_GlobalTheory_CharPair_L_proj
import Theorems.hex_ec.hex_62.Thm_GlobalTheory_CharPair_L_tensor
import Theorems.hex_db.hex_09.Thm_GlobalTheory_CharPair_actR_full
import Theorems.hex_55.hex_1a.Thm_GlobalTheory_CharPair_actS_full
import Theorems.hex_bd.hex_55.Thm_GlobalTheory_CharPair_act_sum
import Theorems.hex_e6.hex_b3.Thm_GlobalTheory_DefLift_BilFischer_pair_nondeg
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
open MvPolynomial Formalism.BasicNotions.TH GlobalTheory.CharPair
namespace GlobalTheory.CharPair
theorem formEx : GlobalTheory.RealLift.FormEx := by
  intro P Q R S x k k' hP hQ _ _ hk hk'
  have hkk : S + k' = R + k := by
    have h1 : ((S + k' : ℕ) : ℚ) = ((R + k : ℕ) : ℚ) := by
      push_cast; rw [← hk, ← hk']; unfold cPair; ring
    exact_mod_cast h1
  have hx : (x : ℂ) = k + (R : ℂ) / 2 - (S : ℂ) / 2 := by
    have : x = k + (R : ℚ) / 2 - (S : ℚ) / 2 := by rw [← hk]; unfold cPair; ring
    rw [this]; push_cast; ring
  set e := embR P Q R hP k
  have hinj := L_inj P Q R hP k
  obtain ⟨π, hπW, hπid, hπeq⟩ := L_proj P Q R 0 (LinearMap.range e)
    (by rintro Z _ ⟨G, rfl⟩; exact ⟨_, (actR_full P Q R hP k Z G).symm⟩)
    (by rintro _ ⟨G, rfl⟩ n; exact L_grad P Q R hP k G n)
  let eq := LinearEquiv.ofInjective e hinj
  let κ : Pol P Q R 0 →ₗ[ℂ] Mdl P Q := eq.symm.toLinearMap ∘ₗ LinearMap.codRestrict _ π hπW
  have hκ : ∀ f, e (κ f) = π f := by
    intro f
    have := eq.apply_symm_apply ⟨π f, hπW f⟩
    simpa [eq, κ] using congrArg Subtype.val this
  have hκeq : ∀ Z f, κ (fockAct1 P Q R 0 Z f) = actR P Q R k Z (κ f) := by
    intro Z f; apply hinj
    rw [hκ, hπeq, ← hκ, actR_full]
  have hκ1 : κ (e 1) = 1 := by
    apply hinj; rw [hκ, hπid _ ⟨1, rfl⟩]
  let b : Pol P Q R 0 →ₗ[ℂ] Pol P Q 0 S →ₗ[ℂ] ℂ :=
    GlobalTheory.DefLift.BilFischer.pair.flip ∘ₗ (embS P Q S hQ k') ∘ₗ κ
  have hb : ∀ f g, b f g = GlobalTheory.DefLift.BilFischer.pair g (embS P Q S hQ k' (κ f)) := fun _ _ => rfl
  apply L_tensor P Q R S x b
  · intro h0
    have hne : embS P Q S hQ k' 1 ≠ 0 := by
      simp only [embS, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_one, LinearMap.mulRight_apply, one_mul]
      exact pow_ne_zero _ (L_detS P Q S hQ)
    apply hne
    apply GlobalTheory.DefLift.BilFischer.pair_nondeg
    intro g
    have := congrArg (fun t => t (e 1) g) h0
    simpa [hb, hκ1] using this
  · intro Z f g
    rw [hb, hb, hb, hκeq, actS_full, ← map_add, ← map_add, act_sum P Q R S k k' x hkk hx, map_smul, map_smul,
      smul_eq_mul]
end GlobalTheory.CharPair
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
set_option maxHeartbeats 1000000
theorem solution : GlobalTheory.RealLift.FormEx := by
  first | exact @GlobalTheory.CharPair.formEx | exact GlobalTheory.CharPair.formEx | (intros; apply GlobalTheory.CharPair.formEx <;> assumption)
