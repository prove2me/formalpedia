-- Prove2me | Definitions.hex_fc.hex_25.Def_WeilConjectures_HigherDirectImage_CurveLccDevissage
-- name    : WeilConjectures_HigherDirectImage_CurveLccDevissage
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T18:54:36.21367+00:00
-- url     : https://prove2.me/theorems/fc251b39-922c-5c76-b213-b8f900b9211b
-- title:
--   Dévissage from $\mathbb Z/n$ to $\mathbb Z/\ell$
-- statement:
--   The file proves that `RqLcc f` (all $R^qf_*$ finite locally constant) is stable under extensions, introduces `zmodInclHom`: $\mathbb Z/a\to\mathbb Z/ab$, `zmodProjHom`: $\mathbb Z/ab\to\mathbb Z/b$ and the short exact sequence `zmodShortComplex`, and deduces `RqLcc` for $\mathbb Z/ab$ from $\mathbb Z/a$ and $\mathbb Z/b$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 64.6 (tag 03RX), p. 101. Stacks Project, chapter Derived Categories (chapter PDF compiled 2026-07-14), Lemma 16.6 (tag 05TE), p. 58. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_b5.hex_ba.Def_WeilConjectures_HigherDirectImage_CurveLcc

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Dévissage from $\mathbb Z/n$ to $\mathbb Z/\ell$ -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale
open scoped ZeroObject

namespace WeilConjectures.HigherDirectImage.Curve

open WeilConjectures.Etale WeilConjectures.P1Proper.JShriek WeilConjectures.Etale.TorsionColim

set_option backward.isDefEq.respectTransparency.types false

section Extension

variable {Xb V : Scheme.{0}} (f : Xb ⟶ V) {S : ShortComplex (SmallEtaleAbelianSheaf Xb)}
  (hS : S.ShortExact)

include hS in

theorem rqLcc_of_shortExact (h₁ : RqLcc f S.X₁) (h₃ : RqLcc f S.X₃) : RqLcc f S.X₂
  | 0 => by
    have : Mono S.f := hS.mono_f
    have hm := mono_higherDirectImage_zero_map f S.f
    have h₂ : (ShortComplex.mk (0 : (0 : SmallEtaleAbelianSheaf V) ⟶ _)
        ((higherDirectImage f 0).map S.f) (by simp)).Exact :=
      (ShortComplex.exact_iff_mono _ rfl).2 hm
    exact isFiniteLocallyConstant_of_exact₅ (0 : (0 : SmallEtaleAbelianSheaf V) ⟶ _) _ _ _
      (by simp) (S.map (higherDirectImage f 0)).zero (sc₃ f hS 0).zero h₂ (exact₂ f hS 0)
      (exact₃ f hS 0) (isFiniteLocallyConstant_zero V) (h₁ 0) (h₃ 0) (h₁ 1)
  | q + 1 =>
    isFiniteLocallyConstant_of_exact₅ _ _ _ _ (sc₁ f hS q).zero
      (S.map (higherDirectImage f (q + 1))).zero (sc₃ f hS (q + 1)).zero (exact₁ f hS q)
      (exact₂ f hS (q + 1)) (exact₃ f hS (q + 1)) (h₃ q) (h₁ (q + 1)) (h₃ (q + 1)) (h₁ (q + 2))

end Extension

section ZMod

variable (a b : ℕ)

/-- The inclusion `ℤ/a → ℤ/ab`, `1 ↦ b`. -/
def zmodInclHom : ZMod a →+ ZMod (a * b) :=
  ZMod.lift a ⟨(b : ℤ) • Int.castAddHom (ZMod (a * b)), by
    simp only [AddMonoidHom.smul_apply, Int.coe_castAddHom, Int.cast_natCast, zsmul_eq_mul,
      Int.cast_natCast]
    rw [mul_comm, ← Nat.cast_mul, ZMod.natCast_self]⟩

lemma zmodInclHom_apply (x : ℤ) : zmodInclHom a b (x : ZMod a) = (b * x : ℤ) := by
  simp [zmodInclHom, ZMod.lift_coe]

/-- The projection `ℤ/ab → ℤ/b`. -/
def zmodProjHom : ZMod (a * b) →+ ZMod b :=
  (ZMod.castHom (dvd_mul_left b a) (ZMod b)).toAddMonoidHom

lemma zmodProjHom_apply (x : ℤ) : zmodProjHom a b (x : ZMod (a * b)) = (x : ZMod b) := by
  simp [zmodProjHom]

/-- The short exact sequence `0 → ℤ/a → ℤ/ab → ℤ/b → 0`. -/
def zmodShortComplex : ShortComplex Ab.{1} :=
  ShortComplex.mk (X₁ := zmodAb.{0} a) (X₂ := zmodAb.{0} (a * b)) (X₃ := zmodAb.{0} b)
    (AddCommGrpCat.ofHom (AddEquiv.ulift.symm.toAddMonoidHom.comp
      ((zmodInclHom a b).comp AddEquiv.ulift.toAddMonoidHom)))
    (AddCommGrpCat.ofHom (AddEquiv.ulift.symm.toAddMonoidHom.comp
      ((zmodProjHom a b).comp AddEquiv.ulift.toAddMonoidHom))) (by
      ext ⟨x⟩
      change zmodProjHom a b (zmodInclHom a b x) = 0
      obtain ⟨y, rfl⟩ := ZMod.intCast_surjective x
      rw [zmodInclHom_apply, zmodProjHom_apply, Int.cast_mul, Int.cast_natCast,
        ZMod.natCast_self, zero_mul])

variable [NeZero b]

theorem zmodShortComplex_shortExact : (zmodShortComplex a b).ShortExact := by
  have hinj : Function.Injective (zmodInclHom a b) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨y, rfl⟩ := ZMod.intCast_surjective x
    rw [zmodInclHom_apply, ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_mul] at hx
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hb : (b : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne b
    obtain ⟨k, hk⟩ := hx
    exact ⟨k, mul_left_cancel₀ hb (by rw [hk]; ring)⟩
  have hsurj : Function.Surjective (zmodProjHom a b) := fun y ↦ by
    obtain ⟨z, rfl⟩ := ZMod.intCast_surjective y
    exact ⟨z, zmodProjHom_apply a b z⟩
  have hex : ∀ y, zmodProjHom a b y = 0 → ∃ x, zmodInclHom a b x = y := by
    intro y hy
    obtain ⟨z, rfl⟩ := ZMod.intCast_surjective y
    rw [zmodProjHom_apply, ZMod.intCast_zmod_eq_zero_iff_dvd] at hy
    obtain ⟨k, rfl⟩ := hy
    exact ⟨(k : ZMod a), by rw [zmodInclHom_apply]⟩
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · rw [ShortComplex.ab_exact_iff]
    rintro ⟨y⟩ hy
    obtain ⟨x, hx⟩ := hex y (congrArg ULift.down hy)
    exact ⟨⟨x⟩, ULift.ext _ _ hx⟩
  · rw [AddCommGrpCat.mono_iff_injective]
    rintro ⟨x⟩ ⟨x'⟩ h
    exact ULift.ext _ _ (hinj (congrArg ULift.down h))
  · rw [AddCommGrpCat.epi_iff_surjective]
    rintro ⟨y⟩
    obtain ⟨x, hx⟩ := hsurj y
    exact ⟨⟨x⟩, ULift.ext _ _ hx⟩

end ZMod

section Prime

variable {Xb V : Scheme.{0}} (f : Xb ⟶ V)

lemma rqLcc_const_mul (a b : ℕ) [NeZero a] [NeZero b] (ha : RqLcc f (const Xb (zmodAb.{0} a)))
    (hb : RqLcc f (const Xb (zmodAb.{0} b))) : RqLcc f (const Xb (zmodAb.{0} (a * b))) :=
  rqLcc_of_shortExact f ((zmodShortComplex_shortExact a b).map_of_exact
    (constantSheaf (smallEtaleSiteTopology Xb) Ab.{1})) ha hb

lemma rqLcc_const_one : RqLcc f (const Xb (zmodAb.{0} 1)) := by
  have : IsZero (const Xb (zmodAb.{0} 1)) := by
    have hz : IsZero (zmodAb.{0} 1) := by
      rw [AddCommGrpCat.isZero_iff_subsingleton]
      infer_instance
    exact (constantSheaf (smallEtaleSiteTopology Xb) Ab.{1}).map_isZero hz
  intro q
  exact isFiniteLocallyConstant_of_isZero ((higherDirectImage f q).map_isZero this)

end Prime

end WeilConjectures.HigherDirectImage.Curve


