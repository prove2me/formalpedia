-- Prove2me | Definitions.hex_5a.hex_4f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LatticeMembershipByPowerSeries
-- name    : Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LatticeMembershipByPowerSeries
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T10:40:06.382456+00:00
-- url     : https://prove2.me/theorems/5a4fee71-32dc-4028-a988-c66f75943319
-- title:
--   Lattice Membership By Power Series
-- statement:
--   Definitions and structural lemmas for Lattice Membership By Power Series, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/LatticeMembershipByPowerSeries.lean

import Mathlib
import Definitions.hex_5d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PowerSeriesOneAddConstMulXMulInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.PhiGam.Model
open scoped LaurentSeries PowerSeries
open GlobalTheory.PhiGam
section
variable (k : Type) [Field k]
theorem algebraMap_eq (c : k) : algebraMap k k⸨X⸩ c = HahnSeries.C c := by rw [HahnSeries.algebraMap_apply', ← HahnSeries.ofPowerSeries_C]; rfl
theorem smul_eq (c : k) (x : k⸨X⸩) : c • x = algebraMap k k⸨X⸩ c * x := by rw [algebraMap_eq, HahnSeries.C_mul_eq_smul]
instance towerA : IsScalarTower k k⸨X⸩ k⸨X⸩ := ⟨fun c x y => by
  rw [smul_eq, smul_eq k c, smul_eq_mul, smul_eq_mul, mul_assoc]⟩
instance towerB : IsScalarTower k k⟦X⟧ k⸨X⸩ := ⟨fun c a y => by
  rw [smul_eq k c, Algebra.smul_def (c • a), Algebra.smul_def a, Algebra.smul_def c, map_mul, mul_assoc]
  rfl⟩
theorem vv_eq : vv k = ((PowerSeries.X : k⟦X⟧) : k⸨X⸩) := by unfold vv; exact (HahnSeries.ofPowerSeries_X).symm
def inv1 (c : k) : k⟦X⟧ := PowerSeries.invOfUnit (1 + PowerSeries.C c * PowerSeries.X) 1
theorem powerSeries_oneAddConstMulX_mul_inv (c : k) : (1 + PowerSeries.C c * PowerSeries.X) * inv1 k c = 1 := by unfold inv1; exact PowerSeries.mul_invOfUnit _ _ (by simp)
theorem hs (c : k) : PowerSeries.HasSubst (PowerSeries.X * inv1 k c : k⟦X⟧) := PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
def sb (c : k) : k⟦X⟧ →ₐ[k] k⟦X⟧ := PowerSeries.substAlgHom (hs k c)
theorem sb_X (c : k) : sb k c PowerSeries.X = PowerSeries.X * inv1 k c := PowerSeries.substAlgHom_X _
theorem sb_C (c d : k) : sb k c (PowerSeries.C d) = PowerSeries.C d := by
  rw [← mul_one (PowerSeries.C d), ← PowerSeries.smul_eq_C_mul, map_smul, map_one]
theorem sb_key (c : k) : sb k c (PowerSeries.X * inv1 k (-c)) = PowerSeries.X := by
  have hv := powerSeries_oneAddConstMulX_mul_inv k c
  have hs0 := congrArg (sb k c) (powerSeries_oneAddConstMulX_mul_inv k (-c))
  simp only [map_mul, map_add, map_one, sb_C, sb_X, map_neg] at hs0
  rw [map_mul, sb_X]
  linear_combination (PowerSeries.X * inv1 k c * PowerSeries.C c * PowerSeries.X * sb k c (inv1 k (-c))
      + PowerSeries.X) * hv + PowerSeries.X * inv1 k c * (1 + PowerSeries.C c * PowerSeries.X) * hs0
theorem sb_sb (c : k) (f : k⟦X⟧) : sb k c (sb k (-c) f) = f := by
  have h := sb_key k c
  simp only [sb, PowerSeries.coe_substAlgHom] at h ⊢
  rw [PowerSeries.subst_comp_subst_apply (hs k (-c)) (hs k c), h, PowerSeries.X_subst]
def sbE : k⟦X⟧ ≃+* k⟦X⟧ :=
  RingEquiv.ofBijective (sb k 1).toRingHom
    ⟨Function.LeftInverse.injective (g := sb k (-1)) (fun f => by simpa using sb_sb k (-1) f),
     Function.RightInverse.surjective (g := sb k (-1)) (fun f => sb_sb k 1 f)⟩
def gE : k⸨X⸩ ≃+* k⸨X⸩ := IsFractionRing.ringEquivOfRingEquiv (A := k⟦X⟧) (B := k⟦X⟧) (sbE k)
theorem gE_coe (a : k⟦X⟧) : gE k (a : k⸨X⸩) = ((sb k 1 a : k⟦X⟧) : k⸨X⸩) := IsFractionRing.ringEquivOfRingEquiv_algebraMap (K := k⸨X⸩) (L := k⸨X⸩) (sbE k) a
def gA : k⸨X⸩ →ₐ[k] k⸨X⸩ :=
  { (gE k).toRingHom with
    commutes' := fun c => by
      change gE k ((algebraMap k k⟦X⟧ c : k⟦X⟧) : k⸨X⸩) = ((algebraMap k k⟦X⟧ c : k⟦X⟧) : k⸨X⸩)
      rw [gE_coe, AlgHom.commutes] }
end
def ringModel (p : ℕ) [Fact p.Prime] : RingPG (ZMod p) p where
  φ := FiniteField.frobeniusAlgHom (ZMod p) _
  γ := gA (ZMod p)
  φ_int a := ⟨a ^ p, by simp [ZMod.card]⟩
  γ_int a := ⟨_, gE_coe _ a⟩
  φ_v := ⟨1, by simp [ZMod.card]⟩
  γ_v := ⟨inv1 (ZMod p) 1, by simp [inv1], by
    change gE _ _ = _
    rw [vv_eq, gE_coe, sb_X, ← map_mul, ← map_one (HahnSeries.ofPowerSeries ℤ (ZMod p)), ← map_sub, ← map_mul]
    congr 1
    have := powerSeries_oneAddConstMulX_mul_inv (ZMod p) 1
    rw [map_one] at this
    linear_combination PowerSeries.X * this⟩
  comm x := by simp
section
variable {k : Type} [Field k]
def lin (σ : k⸨X⸩ →ₐ[k] k⸨X⸩) : k⸨X⸩ →ₗ[k] k⸨X⸩ where
  toFun := σ
  map_add' := map_add σ
  map_smul' c x := by simp only [smul_eq, map_mul, AlgHom.commutes, RingHom.id_apply]
def unitMod {l : ℕ} (R : RingPG k l) (hγ : Function.Bijective R.γ) (n : ℕ) : ModPG R n k⸨X⸩ where
  φ _ := lin R.φ
  γ _ := lin R.γ
  φ_semi _ a x := map_mul R.φ a x
  γ_semi _ a x := map_mul R.γ a x
  etale _ := by
    rw [eq_top_iff]
    intro x _
    have : x = x • (lin R.φ 1) := by change x = x * R.φ 1; simp
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)
  γ_bij _ := hγ
  comm _ x := R.comm x
def lat (k : Type) [Field k] (a : ℤ) : Submodule k⟦X⟧ k⸨X⸩ := Submodule.span k⟦X⟧ {vv k ^ a}
end
def modModel (p : ℕ) [Fact p.Prime] (n : ℕ) : ModPG (ringModel p) n (ZMod p)⸨X⸩ :=
  unitMod _ (gE (ZMod p)).bijective n
section
variable {k : Type} [Field k]
def twistMod {l : ℕ} (R : RingPG k l) (hγ : Function.Bijective R.γ) (n : ℕ) (c : ZMod n → kˣ) :
    ModPG R n k⸨X⸩ where
  φ i := (c i : k) • lin R.φ
  γ _ := lin R.γ
  φ_semi i a x := by
    change (c i : k) • R.φ (a * x) = R.φ a * ((c i : k) • R.φ x)
    rw [smul_eq, smul_eq, map_mul]; ring
  γ_semi _ a x := map_mul R.γ a x
  etale i := by
    rw [eq_top_iff]
    intro x _
    have h0 : algebraMap k k⸨X⸩ (c i) ≠ 0 := by simp
    have : x = (x * (algebraMap k k⸨X⸩ (c i))⁻¹) • (((c i : k) • lin R.φ) 1) := by
      change x = _ * ((c i : k) • R.φ 1)
      rw [smul_eq, map_one]; field_simp
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)
  γ_bij _ := hγ
  comm i x := by
    change (c i : k) • R.φ (R.γ x) = lin R.γ ((c i : k) • R.φ x)
    rw [map_smul, R.comm]; rfl
end
end GlobalTheory.PhiGam.Model


