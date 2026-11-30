-- Prove2me | Definitions.hex_1e.hex_c9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_GammaIndependence_PhiAbs
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_GammaIndependence_PhiAbs
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T12:08:59.345467+00:00
-- url     : https://prove2.me/theorems/1ec952d1-64b1-4b6a-85d2-602eb713a966
-- title:
--   Phi Abs
-- statement:
--   Definitions and structural lemmas for Phi Abs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/GammaIndependence/PhiAbs.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open TensorProduct
namespace CrystallineSemistableComparison.GamU
variable {A C : Type*} [CommRing A] [CommRing C] (i : A →+* C) (t : A)
  {H N Q : Type*} [AddCommGroup H] [Module A H] [AddCommGroup N] [Module A N] [AddCommGroup Q]
  (β : H →ₗ[A] N) (κ : H →+ (Q →+ C))
def F (n : ℕ) (x : N → H) (y : N) (φ : Q) : C := Ring.inverse (i t ^ n) * κ (x y) φ
variable {i t β κ}
theorem key (hlin : ∀ (c : A) (x : H) (φ : Q), κ (c • x) φ = i c * κ x φ) (ht : IsUnit (i t))
    (hinj : ∃ n₀ : ℕ, ∀ x, β x = 0 → t ^ n₀ • x = 0) {n : ℕ} {x : N → H} (hx : ∀ y, β (x y) = t ^ n • y)
    {c : A} {x' : H} {y : N} (h : β x' = c • y) (φ : Q) : κ x' φ = i c * F i t κ n x y φ := by
  obtain ⟨n₀, h₀⟩ := hinj
  have h1 : β (t ^ n • x' - c • x y) = 0 := by
    rw [map_sub, map_smul, map_smul, h, hx, smul_smul, smul_smul, mul_comm, sub_self]
  have h2 : κ (t ^ n₀ • (t ^ n • x' - c • x y)) φ = 0 := by rw [h₀ _ h1]; simp
  simp only [smul_sub, map_sub, AddMonoidHom.sub_apply, hlin, map_pow] at h2
  have h3 : i t ^ n * κ x' φ = i c * κ (x y) φ := by
    apply (ht.pow n₀).mul_left_cancel; linear_combination h2
  calc κ x' φ = Ring.inverse (i t ^ n) * (i t ^ n * κ x' φ) := by
        rw [← mul_assoc, Ring.inverse_mul_cancel _ (ht.pow n), one_mul]
    _ = i c * F i t κ n x y φ := by rw [h3, F]; ring
def hom (hlin : ∀ (c : A) (x : H) (φ : Q), κ (c • x) φ = i c * κ x φ) (ht : IsUnit (i t))
    (hinj : ∃ n₀ : ℕ, ∀ x, β x = 0 → t ^ n₀ • x = 0) (n : ℕ) (x : N → H) (hx : ∀ y, β (x y) = t ^ n • y) :
    N →+ (Q →+ C) :=
  AddMonoidHom.mk' (fun y => AddMonoidHom.mk' (fun φ => F i t κ n x y φ) (by intro a b; simp [F, mul_add]))
    (by
      intro y y'
      ext φ
      have e := key hlin ht hinj hx (x' := x y + x y') (c := t ^ n) (y := y + y') (by simp [hx, smul_add]) φ
      simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply]
      calc F i t κ n x (y + y') φ = Ring.inverse (i t ^ n) * (i (t ^ n) * F i t κ n x (y + y') φ) := by
            rw [← mul_assoc, map_pow, Ring.inverse_mul_cancel _ (ht.pow n), one_mul]
        _ = F i t κ n x y φ + F i t κ n x y' φ := by
            rw [← e, map_add, AddMonoidHom.add_apply, F, F, mul_add])
end CrystallineSemistableComparison.GamU
namespace CrystallineSemistableComparison.ExtV
variable {p : ℕ} [Fact p.Prime] {T Q C : Type*} [AddCommGroup T] [Module ℤ_[p] T] [AddCommGroup Q] [CommRing C]
  (ρ : ℚ_[p] →+* C) (g : T →+ (Q →+ C))
def ext (hg : ∀ (r : ℤ_[p]) (v : T) (f : Q), g (r • v) f = ρ (algebraMap ℤ_[p] ℚ_[p] r) * g v f) :
    ℚ_[p] ⊗[ℤ_[p]] T →+ (Q →+ C) :=
  TensorProduct.liftAddHom
    (AddMonoidHom.mk' (fun z => AddMonoidHom.mk' (fun v => AddMonoidHom.mk' (fun f => ρ z * g v f)
        (by intro a b; simp [mul_add])) (by intro a b; ext f; simp [mul_add]))
      (by intro a b; ext v f; simp [add_mul]))
    (by
      intro r z v
      ext f
      simp only [AddMonoidHom.mk'_apply, hg, Algebra.smul_def, map_mul]
      ring)
variable {ρ g}
end CrystallineSemistableComparison.ExtV


