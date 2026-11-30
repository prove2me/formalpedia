-- Prove2me | solution 1 for GlobalTheory.PairingLevels.commVal_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T03:35:17.029956+00:00
-- url     : https://prove2.me/submissions/204738d8-3d1b-415a-ae48-dd20e5898959

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_b4.hex_32.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueWeilIs
import Definitions.hex_33.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsValueEq
import Theorems.hex_4f.hex_09.Thm_GlobalTheory_PairingLevels_comm_eq
import Theorems.hex_90.hex_c2.Thm_GlobalTheory_PairingLevels_Rep_mul
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_11.hex_75.Thm_GlobalTheory_PairingLevels_Rep_pow
import Theorems.hex_4e.hex_99.Thm_GlobalTheory_PairingLevels_Rep_zpow
import Theorems.hex_7e.hex_56.Thm_GlobalTheory_PairingLevels_Rep_theta
import Theorems.hex_3e.hex_00.Thm_GlobalTheory_PairingLevels_Rep_cube
import Theorems.hex_ea.hex_f7.Thm_GlobalTheory_PairingLevels_Rep_cubeProd
import Theorems.hex_d7.hex_ce.Thm_GlobalTheory_PairingLevels_Rep_rigid
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CommutatorPairing
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PairingLevels
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] (L : LB A.left)
variable {L} {Y : Over S} {D D' : FreeAbelianGroup (Y.left ⟶ A.left)} {f f' : ValFam L Y}
namespace GlobalTheory.PairingLevels
theorem _root_.solution (hG : GlobalFnsSt) (hA : IsAbelianScheme A) (hL : L.IsLB) {t : LB.Gen (Theta A L)} (ht : t.IsGen)
    {k : ℤ} {l : ℕ} {T T' Z : Over S} (χ φ' : ThetaGrp A L (k * l) T) (ψ φ : ThetaGrp A L k T') (s : Z ⟶ T)
    (s' : Z ⟶ T') (hx : s' ≫ ψ.pt = (s ≫ χ.pt) ^ l) (hy : s' ≫ φ.pt = s ≫ φ'.pt) {z : Z.left} {J}
    (hJ : Good L z J) : commVal χ φ' s 1 z J = commVal ψ φ s' 1 z J := by
  have := hA.comm
  obtain ⟨x, hx'⟩ : ∃ x, x = s ≫ χ.pt := ⟨_, rfl⟩
  obtain ⟨y, hy'⟩ : ∃ y, y = s ≫ φ'.pt := ⟨_, rfl⟩
  rw [← hx'] at hx
  rw [← hy'] at hy
  have v₁ : ∀ a b : Z ⟶ A, cubeVal t z J a 1 b = cubeVal t z J a 1 1 := fun a b => by
    simpa using (Rep.cube ht (fst Z A ≫ a) 1 (snd Z A)).rigid hG hA hL (by
      simp only [_root_.mul_one, _root_.one_mul]; abel) b hJ
  have v₂ : ∀ a b : Z ⟶ A, cubeVal t z J a b 1 = cubeVal t z J a 1 1 := fun a b => by
    simpa using (Rep.cube ht (fst Z A ≫ a) (snd Z A) 1).rigid hG hA hL (by
      simp only [_root_.mul_one, _root_.one_mul]; abel) b hJ
  have v₃ : ∀ a b c : Z ⟶ A, cubeVal t z J a b c * (cubeVal t z J a c b)⁻¹ =
      cubeVal t z J a b 1 * (cubeVal t z J a 1 b)⁻¹ := fun a b c => by
    simpa using ((Rep.cube ht (fst Z A ≫ a) (fst Z A ≫ b) (snd Z A)).mul
      (Rep.cube ht (fst Z A ≫ a) (snd Z A) (fst Z A ≫ b)).inv).rigid hG hA hL (by
        rw [mul_right_comm (fst Z A ≫ a) (snd Z A), mul_comm (snd Z A)]; abel) c hJ
  rw [commVal, commVal, ← hx', ← hy', hx, hy, _root_.mul_one, _root_.mul_one, _root_.mul_one]
  refine comm_eq (cubeVal t z J) (fun a => thetaVal φ s' a z J) (fun a => thetaVal φ' s a z J)
    (fun a => thetaVal ψ s' a z J) (fun a => thetaVal χ s a z J) k l x y (fun a => ?_) (fun w => ?_) ?_ ?_
  · have e := v₃ a x y
    rw [v₁ a x, v₂ a x, mul_inv_cancel, mul_inv_eq_one] at e
    rw [e, v₂ a x, v₂ a y]
  · have e := (((((Rep.theta φ (fst Z A ≫ s') ((fst Z A ≫ w) * snd Z A)).mul
      (Rep.theta φ (fst Z A ≫ s') 1)).mul ((Rep.cube ht (fst Z A ≫ w) (fst Z A ≫ y) (snd Z A)).zpow k)).mul
      (Rep.theta φ (fst Z A ≫ s') (fst Z A ≫ w)).inv).mul (Rep.theta φ (fst Z A ≫ s') (snd Z A)).inv).rigid
      hG hA hL (by
        rw [Category.assoc, hy, mul_left_comm (fst Z A ≫ y), _root_.mul_assoc, mul_comm (fst Z A ≫ y) (fst Z A ≫ w),
          _root_.mul_one]
        module) x hJ
    simp only [MonObj.comp_mul, MonObj.comp_one, lift_fst_assoc, lift_snd, Category.id_comp, _root_.mul_one] at e
    have e' := congrArg Additive.ofMul e
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_zpow, ofMul_inv] at e' ⊢
    linear_combination (norm := module) e'
  · have e := (((((Rep.theta χ (fst Z A ≫ s) (snd Z A)).mul
      (Rep.theta ψ (fst Z A ≫ s') 1)).mul ((Rep.cubeProd ht (fst Z A ≫ x) (snd Z A) l).zpow k).inv).mul
      (Rep.theta χ (fst Z A ≫ s) 1).inv).mul (Rep.theta ψ (fst Z A ≫ s') (snd Z A)).inv).rigid
      hG hA hL (by
        rw [Category.assoc, Category.assoc, hx, ← hx', MonObj.comp_pow, _root_.mul_one, _root_.mul_one]
        module) y hJ
    simp only [MonObj.comp_mul, MonObj.comp_one, lift_fst_assoc, lift_snd, Category.id_comp, _root_.mul_one] at e
    have e' := congrArg Additive.ofMul e
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_zpow, ofMul_inv] at e' ⊢
    linear_combination (norm := module) e'
  · have e := ((((Rep.theta φ' (fst Z A ≫ s) (snd Z A)).mul
      ((Rep.theta φ (fst Z A ≫ s') 1).pow l)).mul
      (Rep.theta φ' (fst Z A ≫ s) 1).inv).mul ((Rep.theta φ (fst Z A ≫ s') (snd Z A)).pow l).inv).rigid
      hG hA hL (by
        rw [Category.assoc, Category.assoc, hy, ← hy']
        module) x hJ
    simp only [MonObj.comp_mul, MonObj.comp_one, lift_fst_assoc, lift_snd, Category.id_comp, _root_.mul_one] at e
    have e' := congrArg Additive.ofMul e
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_pow, ofMul_inv] at e' ⊢
    linear_combination (norm := module) e'
end GlobalTheory.PairingLevels
