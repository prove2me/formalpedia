-- Prove2me | Definitions.hex_7b.hex_81.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_ConjVal
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_ConjVal
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T13:48:13.206143+00:00
-- url     : https://prove2.me/theorems/7b815638-849d-5e34-b672-fa64c0a27ec1
-- title:
--   Conj Val
-- statement:
--   Definitions and structural lemmas for Conj Val, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/FrobeniusSmoothVectors/ConjVal.lean

import Definitions.hex_79.hex_d9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_PresDefs
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_a8.hex_55.Thm_UpperTheory_V_Fr_chRep_apply
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom
attribute [local simp] UpperTheory.V.Fr.chRep_apply
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_left
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_right


set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Alg UpperTheory.V.U3 UpperTheory.V.Fr
namespace UpperTheory.V.Fr
variable {l : ℕ} [Fact l.Prime] {k : Type} [Field k] {F : Frame l k}
noncomputable def ee (F : Frame l k) (u : ℤˣ) : F.Γ := if u = 1 then 1 else F.c
theorem ee_one : ee F 1 = 1 := if_pos rfl
theorem ee_neg : ee F (-1) = F.c := if_neg (by decide)
noncomputable def pr (hc : F.del F.c = -1) (s : F.Γ) : F.G0 :=
  ⟨s * ee F (F.del s), by
    rw [MonoidHom.mem_ker, map_mul]
    rcases Int.units_eq_one_or (F.del s) with h | h
    · rw [h, ee_one, map_one, mul_one]
    · rw [h, ee_neg, hc]; simp⟩
theorem pr_val (hc : F.del F.c = -1) (s : F.Γ) : (pr hc s : F.Γ) = s * ee F (F.del s) := rfl
theorem pr_coe (hc : F.del F.c = -1) (s : F.G0) : pr hc s = s := by
  apply Subtype.ext
  have h : F.del s = 1 := s.2
  rw [pr_val, h, ee_one, mul_one]
theorem conj_val (s : F.G0) : (F.conj s : F.Γ) = F.c * s * F.c⁻¹ := rfl
theorem theta_r {n : ℕ} {C : Type} [CommRing C] (ρ : NRep F n C) (g : F.G0) :
    theta (ρ.r.toHomUnits g) = ρ.r.toHomUnits (F.conj g) := by
  apply Units.ext
  rw [theta_val, ← map_inv, MonoidHom.coe_toHomUnits, MonoidHom.coe_toHomUnits, ← ρ.pol, Frame.star, inv_inv]
noncomputable def rp (hc : F.del F.c = -1) (hs : F.c * F.c = 1) {n : ℕ} {C : Type} [CommRing C]
    (ρ : NRep F n C) : F.Γ →* GG n C where
  toFun s := ⟨ρ.r.toHomUnits (pr hc s), F.del s⟩
  map_one' := by
    have h : pr hc (1 : F.Γ) = 1 := pr_coe hc 1
    ext1
    · simp [h]
    · simp
  map_mul' s t := by
    have hi : F.c⁻¹ = F.c := inv_eq_of_mul_eq_one_right hs
    have hs' : ∀ x, F.c * (F.c * x) = x := fun x => by rw [← mul_assoc, hs, one_mul]
    ext1
    · rw [SemidirectProduct.mul_left]
      dsimp only
      rcases Int.units_eq_one_or (F.del s) with h | h
      · rw [h, sgnAct_one, ← map_mul]
        congr 1
        apply Subtype.ext
        rw [Subgroup.coe_mul, pr_val, pr_val, pr_val, map_mul, h, ee_one, one_mul, mul_one, mul_assoc]
      · rw [h, sgnAct_neg_one, theta_r, ← map_mul]
        congr 1
        apply Subtype.ext
        rw [Subgroup.coe_mul, conj_val, pr_val, pr_val, pr_val, map_mul, h, ee_neg, hi]
        rcases Int.units_eq_one_or (F.del t) with h' | h'
        · rw [h', mul_one, ee_neg, ee_one]
          simp only [mul_assoc, mul_one, hs']
        · rw [h', neg_mul_neg, mul_one, ee_neg, ee_one]
          simp only [mul_assoc, mul_one, hs', hs]
    · simp
end UpperTheory.V.Fr


