-- Prove2me | solution 1 for GlobalTheory.LogKSDiv.D_notMem_smul_top
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-14T09:26:44.110701+00:00
-- url     : https://prove2.me/submissions/38a7330b-633e-4a41-b2cd-5fae0742919a

import Mathlib
set_option maxHeartbeats 400000

open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField
noncomputable section
open IsLocalRing

theorem solution {k A : Type} [CommRing k] [CommRing A] [IsLocalRing A] [Algebra k A]
    [Algebra.FormallySmooth k (ResidueField A)] {t : A} (ht : t ∈ maximalIdeal A) (ht2 : t ∉ maximalIdeal A ^ 2) :
    KaehlerDifferential.D k A t ∉ (maximalIdeal A) • (⊤ : Submodule A Ω[A⁄k]) := by
  classical
  set m := maximalIdeal A with hm
  let Q := A ⧸ m ^ 2
  let κ := ResidueField A
  let g : Q →ₐ[k] κ := Ideal.Quotient.liftₐ (m ^ 2) (IsScalarTower.toAlgHom k A κ) (by
    intro a ha
    have : a ∈ m := Ideal.pow_le_self (by norm_num) ha
    exact (IsLocalRing.residue_eq_zero_iff a).2 this)
  have hg : Function.Surjective g := by
    intro x
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective x
    exact ⟨Ideal.Quotient.mk _ a, rfl⟩
  have hker : ∀ x y : Q, g x = 0 → g y = 0 → x * y = 0 := by
    intro x y hx hy
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    have ha : a ∈ m := (IsLocalRing.residue_eq_zero_iff a).1 hx
    have hb : b ∈ m := (IsLocalRing.residue_eq_zero_iff b).1 hy
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, pow_two]
    exact Ideal.mul_mem_mul ha hb
  have hnil : IsNilpotent (RingHom.ker (g : Q →+* κ)) := by
    refine ⟨2, ?_⟩
    have hsq : RingHom.ker (g : Q →+* κ) ^ 2 = RingHom.ker (g : Q →+* κ) * RingHom.ker (g : Q →+* κ) := sq _
    rw [hsq, Ideal.zero_eq_bot, eq_bot_iff, Ideal.mul_le]
    intro x hx y hy
    simpa using hker x y (by simpa using hx) (by simpa using hy)
  let s : κ →ₐ[k] Q := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id k κ) g hg hnil
  have hs : ∀ x, g (s x) = x := fun x => Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id k κ) g hg hnil x
  let r : A →ₐ[k] κ := IsScalarTower.toAlgHom k A κ
  let mkk : A →ₐ[k] Q := Ideal.Quotient.mkₐ k (m ^ 2)
  let J : Submodule A Q := (RingHom.ker (g : Q →+* κ)).restrictScalars A
  have hw : ∀ a : A, mkk a - s (r a) ∈ J := by
    intro a
    show g (mkk a - s (r a)) = 0
    rw [map_sub, hs]
    have : g (mkk a) = r a := by
      rfl
    rw [this, sub_self]
  let D : A →ₗ[k] J :=
    { toFun := fun a => ⟨mkk a - s (r a), hw a⟩
      map_add' := by intro a b; apply Subtype.ext; simp; abel
      map_smul' := by intro c a; apply Subtype.ext; simp [smul_sub] }
  have hD : ∀ a b : A, D (a * b) = a • D b + b • D a := by
    intro a b
    apply Subtype.ext
    have hxy := hker (mkk a - s (r a)) (mkk b - s (r b)) (show g _ = 0 from hw a) (show g _ = 0 from hw b)
    have e1 : algebraMap A Q a = mkk a := rfl
    have e2 : algebraMap A Q b = mkk b := rfl
    simp only [D, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_add, Submodule.coe_smul, map_mul,
      Algebra.smul_def, e1, e2]
    linear_combination (-1 : Q) * hxy
  let d : Derivation k A J := Derivation.mk' D hD
  let ℓ : Ω[A⁄k] →ₗ[A] J := (KaehlerDifferential.linearMapEquivDerivation k A (M := J)).symm d
  have hℓ : ∀ a : A, ℓ (KaehlerDifferential.D k A a) = d a := by
    intro a
    have := (KaehlerDifferential.linearMapEquivDerivation k A (M := J)).apply_symm_apply d
    exact (congrArg (fun D' : Derivation k A J => D' a) this)
  intro h
  have hker0 : (maximalIdeal A) • (⊤ : Submodule A Ω[A⁄k]) ≤ LinearMap.ker ℓ := by
    rw [Submodule.smul_le]
    intro a ha ω _
    rw [LinearMap.mem_ker, map_smul]
    apply Subtype.ext
    have hga : g (mkk a) = 0 := by
      have : g (mkk a) = r a := rfl
      rw [this]
      exact (IsLocalRing.residue_eq_zero_iff a).2 ha
    have hx : g (ℓ ω : Q) = 0 := (ℓ ω).2
    have e1 : algebraMap A Q a = mkk a := rfl
    simp only [Submodule.coe_smul, Algebra.smul_def, e1]
    simpa using hker (mkk a) _ hga hx
  have h0 : ℓ (KaehlerDifferential.D k A t) = 0 := hker0 h
  rw [hℓ] at h0
  have h1 := congrArg Subtype.val h0
  have hrt : r t = 0 := (IsLocalRing.residue_eq_zero_iff t).2 ht
  have h2 : mkk t - s (r t) = 0 := h1
  rw [hrt, map_zero, sub_zero] at h2
  apply ht2
  exact Ideal.Quotient.eq_zero_iff_mem.1 h2
