-- Prove2me | solution 1 for GlobalTheory.TameDifferent.trace_quotient_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:51:25.843389+00:00
-- url     : https://prove2.me/submissions/0dec2361-45df-46a4-88db-b246d16c3098

import Mathlib
import Definitions.hex_81.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DlogRatioVolumeFormNeZero
import Definitions.hex_91.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowDvdDifferentIdealIffPowSuccDvdMap
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective
import Theorems.hex_4c.hex_b0.Thm_GlobalTheory_CechDR_SemiHom_coe_mOm
import Theorems.hex_07.hex_d0.Thm_GlobalTheory_CechDR_SemiHom_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CechDR.SemiHom.coe_mOm


section
open GlobalTheory.PD GlobalTheory.CechDR KaehlerDifferential
namespace GlobalTheory.TameDifferent
private theorem trace_add_of_short_exact {k A M C : Type*} [Field k]
    [AddCommGroup A] [Module k A] [AddCommGroup M] [Module k M] [AddCommGroup C] [Module k C]
    [Module.Finite k M] (f : A →ₗ[k] M) (g : M →ₗ[k] C) (hf : Function.Injective f)
    (hg : Function.Surjective g) (hfg : ∀ a, g (f a) = 0) (hex : ∀ m, g m = 0 → ∃ a, f a = m)
    (α : A →ₗ[k] A) (φ : M →ₗ[k] M) (γ : C →ₗ[k] C)
    (h1 : ∀ a, φ (f a) = f (α a)) (h2 : ∀ m, g (φ m) = γ (g m)) :
    LinearMap.trace k M φ = LinearMap.trace k A α + LinearMap.trace k C γ := by
  have : Module.Finite k A := Module.Finite.of_injective f hf
  have : Module.Finite k C := Module.Finite.of_surjective g hg
  obtain ⟨s, hs⟩ := g.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hg)
  obtain ⟨l, hl⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hf)
  have hs' : ∀ c, g (s c) = c := fun c => LinearMap.congr_fun hs c
  have hl' : ∀ a, l (f a) = a := fun a => LinearMap.congr_fun hl a
  let r : M →ₗ[k] A := l ∘ₗ (LinearMap.id - s ∘ₗ g)
  have hr : ∀ m, f (r m) = m - s (g m) := by
    intro m
    obtain ⟨a, ha⟩ := hex (m - s (g m)) (by simp [hs'])
    have : r m = a := by
      simp only [r, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply]
      rw [← ha, hl']
    rw [this, ha]
  have hrf : ∀ a, r (f a) = a := by
    intro a
    apply hf
    rw [hr, hfg, map_zero, sub_zero]
  have hφ : φ = (φ ∘ₗ f) ∘ₗ r + (φ ∘ₗ s) ∘ₗ g := by
    ext m
    simp [hr]
  have e1 : r ∘ₗ (φ ∘ₗ f) = α := by
    ext a
    simp only [LinearMap.comp_apply, h1, hrf]
  have e2 : g ∘ₗ (φ ∘ₗ s) = γ := by
    ext c
    simp only [LinearMap.comp_apply, h2, hs']
  calc LinearMap.trace k M φ
      = LinearMap.trace k M ((φ ∘ₗ f) ∘ₗ r) + LinearMap.trace k M ((φ ∘ₗ s) ∘ₗ g) := by
        rw [← map_add, ← hφ]
    _ = _ := by
        rw [LinearMap.trace_comp_comm' r (φ ∘ₗ f), LinearMap.trace_comp_comm' g (φ ∘ₗ s), e1, e2]
end GlobalTheory.TameDifferent
namespace GlobalTheory.TameDifferent
open nonZeroDivisors Module
attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
  [IsDedekindDomain A] [IsDedekindDomain B] [Module.IsTorsionFree A B] [Module.Finite A B]
end GlobalTheory.TameDifferent
namespace GlobalTheory.TameDifferent
open nonZeroDivisors
attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra
end GlobalTheory.TameDifferent
end

set_option autoImplicit false
open GlobalTheory.PD GlobalTheory.CechDR KaehlerDifferential
open GlobalTheory GlobalTheory.TameDifferent
namespace GlobalTheory.TameDifferent
theorem _root_.solution {k B : Type*} [Field k] [CommRing B] [IsDedekindDomain B]
    (P : Ideal B) [P.IsMaximal] (hP : P ≠ ⊥) (e : ℕ)
    [Algebra k (B ⧸ P ^ (e + 1))] [Algebra k (B ⧸ P)] [Module.Finite k (B ⧸ P ^ (e + 1))]
    (h : ∀ c : k, Ideal.Quotient.factor (Ideal.pow_le_self (Nat.succ_ne_zero e))
      (algebraMap k (B ⧸ P ^ (e + 1)) c) = algebraMap k (B ⧸ P) c) (x : B) :
    Algebra.trace k (B ⧸ P ^ (e + 1)) (Ideal.Quotient.mk _ x) =
      (e + 1 : k) * Algebra.trace k (B ⧸ P) (Ideal.Quotient.mk _ x) := by
  rename_i hmax instA instP instF
  revert h instF instA
  induction e with
  | zero =>
    intro instA instF h
    have hbij : Function.Bijective
        (Ideal.Quotient.factor (Ideal.pow_le_self (I := P) (Nat.succ_ne_zero 0))) := by
      refine ⟨?_, Ideal.Quotient.factor_surjective _⟩
      rw [injective_iff_map_eq_zero]
      intro y hy
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem] at hy
      rw [Ideal.Quotient.eq_zero_iff_mem]
      simpa using hy
    let g : (B ⧸ P ^ (0 + 1)) →ₐ[k] B ⧸ P :=
      { toRingHom := Ideal.Quotient.factor (Ideal.pow_le_self (Nat.succ_ne_zero 0))
        commutes' := h }
    have := Algebra.trace_eq_of_algEquiv (AlgEquiv.ofBijective g hbij) (Ideal.Quotient.mk _ x)
    rw [← this]
    simp [g]
  | succ e ih =>
    intro instA instF h
    have hle : P ^ (e + 1 + 1) ≤ P ^ (e + 1) := Ideal.pow_le_pow_right (Nat.le_succ _)
    let instB : Algebra k (B ⧸ P ^ (e + 1)) :=
      ((Ideal.Quotient.factor hle).comp (algebraMap k (B ⧸ P ^ (e + 1 + 1)))).toAlgebra
    let g : (B ⧸ P ^ (e + 1 + 1)) →ₐ[k] B ⧸ P ^ (e + 1) :=
      { toRingHom := Ideal.Quotient.factor hle
        commutes' := fun _ => rfl }
    have hgmk : ∀ y : B, g (Ideal.Quotient.mk _ y) = Ideal.Quotient.mk _ y := fun _ => rfl
    have hg : Function.Surjective g := Ideal.Quotient.factor_surjective hle
    have instG : Module.Finite k (B ⧸ P ^ (e + 1)) := Module.Finite.of_surjective g.toLinearMap hg
    have ih' := @ih instB instG (by
      intro c
      rw [← h c]
      change Ideal.Quotient.factor _ (Ideal.Quotient.factor hle (algebraMap k _ c)) = _
      obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (algebraMap k (B ⧸ P ^ (e + 1 + 1)) c)
      rw [← hz]
      rfl)
    obtain ⟨a, ha, ha'⟩ := Ideal.exists_mem_pow_notMem_pow_succ P hP hmax.ne_top (e + 1)
    let f0 : (B ⧸ P) →ₗ[B] B ⧸ P ^ (e + 1 + 1) :=
      Submodule.mapQ P (P ^ (e + 1 + 1) : Ideal B) (LinearMap.mul B B a) (by
        intro y hy
        change a * y ∈ P ^ (e + 1 + 1)
        rw [pow_succ P (e + 1)]
        exact Ideal.mul_mem_mul ha hy)
    have hf0 : ∀ y : B, f0 (Ideal.Quotient.mk _ y) = Ideal.Quotient.mk _ (a * y) := fun _ => rfl
    let f : (B ⧸ P) →ₗ[k] B ⧸ P ^ (e + 1 + 1) :=
      { toFun := f0
        map_add' := f0.map_add
        map_smul' := by
          intro c y
          obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
          obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (algebraMap k (B ⧸ P ^ (e + 1 + 1)) c)
          rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def, ← h c, ← hz,
            Ideal.Quotient.factor_mk, ← map_mul, hf0, hf0, ← map_mul]
          congr 1
          ring }
    have hf : ∀ y : B, f (Ideal.Quotient.mk _ y) = Ideal.Quotient.mk _ (a * y) := fun _ => rfl
    have key := trace_add_of_short_exact f g.toLinearMap ?_ hg ?_ ?_
      (Algebra.lmul k _ (Ideal.Quotient.mk _ x)) (Algebra.lmul k _ (Ideal.Quotient.mk _ x))
      (Algebra.lmul k _ (Ideal.Quotient.mk _ x)) ?_ ?_
    · rw [← Algebra.trace_apply, ← Algebra.trace_apply, ← Algebra.trace_apply] at key
      rw [key, ih']
      push_cast
      ring
    · rw [injective_iff_map_eq_zero]
      intro y hy
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [hf, Ideal.Quotient.eq_zero_iff_mem] at hy
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact (Ideal.IsMaximal.mem_pow_mul P hy).resolve_left ha'
    · intro y
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [hf, AlgHom.toLinearMap_apply, hgmk, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mul_mem_right _ _ ha
    · intro m hm
      obtain ⟨m, rfl⟩ := Ideal.Quotient.mk_surjective m
      rw [AlgHom.toLinearMap_apply, hgmk, Ideal.Quotient.eq_zero_iff_mem] at hm
      have hsup : P ^ (e + 1 + 1) ⊔ Ideal.span {a} = P ^ (e + 1) := by
        refine Ideal.eq_prime_pow_of_succ_lt_of_le hP ?_ ?_
        · refine lt_of_le_of_ne le_sup_left fun hh => ha' ?_
          rw [hh]
          exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self a)
        · exact sup_le hle ((Ideal.span_singleton_le_iff_mem _).2 ha)
      rw [← hsup] at hm
      obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.1 hm
      obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.1 hw
      refine ⟨Ideal.Quotient.mk _ y, ?_⟩
      rw [hf, map_add, Ideal.Quotient.eq_zero_iff_mem.2 hu, zero_add, mul_comm]
    · intro y
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
      change Ideal.Quotient.mk _ x * f (Ideal.Quotient.mk _ y) =
        f (Ideal.Quotient.mk _ x * Ideal.Quotient.mk _ y)
      rw [← map_mul, hf, hf, ← map_mul]
      congr 1
      ring
    · intro m
      change g (Ideal.Quotient.mk _ x * m) = Ideal.Quotient.mk _ x * g m
      rw [map_mul, hgmk]
end GlobalTheory.TameDifferent
