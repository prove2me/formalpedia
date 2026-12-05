-- Prove2me | Definitions.hex_3e.hex_5a.Def_WeilConjectures_CurveTrace_PerfectZModInjective
-- name    : WeilConjectures_CurveTrace_PerfectZModInjective
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T14:39:10.190814+00:00
-- url     : https://prove2.me/theorems/3e5af814-dc7c-532b-9083-3079ea3fdce5
-- title:
--   Z/n is an injective module over itself
-- statement:
--   Let $n>0$. `character`: the injective homomorphism $\mathbb Z/n\to\mathbb Q/\mathbb Z$, $a\mapsto a/n$, whose image is the $n$-torsion; `liftCharacter`: a character $M\to\mathbb Q/\mathbb Z$ killed by $n$ factors through $\mathbb Z/n$. Using the divisibility of $\mathbb Q/\mathbb Z$ (extension of characters), $\mathbb Z/n$ satisfies Baer's criterion over itself, hence is a self-injective ring (instance `zmod_injective`).
-- source:
--   Standard (Baer's criterion; $\mathbb Q/\mathbb Z$ is an injective abelian group). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Algebra.Module.ZMod

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Z/n is an injective module over itself -/

noncomputable section
open CategoryTheory

namespace WeilConjectures.CurveTrace.FiniteCoefficients

set_option backward.isDefEq.respectTransparency false

variable (n : ℕ) [NeZero n]

/-- The character `ℤ/n → ℚ/ℤ`, `a ↦ a/n`. -/
def character : ZMod n →+ AddCircle (1 : ℚ) :=
  ZMod.lift n ⟨CharacterModule.int.divByNat n, CharacterModule.int.divByNat_self n⟩

omit [NeZero n] in
theorem character_intCast (a : ℤ) :
    character n (a : ZMod n) = ((a : ℚ) / n : ℚ) := by
  simp [character, CharacterModule.int.divByNat, div_eq_mul_inv]

theorem character_injective : Function.Injective (character n) := by
  rw [character, ZMod.lift_injective]
  intro a ha
  have ha' : character n (a : ZMod n) = 0 := by simpa [character] using ha
  rw [character_intCast, AddCircle.coe_eq_zero_iff] at ha'
  obtain ⟨b, hb⟩ := ha'
  have hn : (n : ℚ) ≠ 0 := by exact_mod_cast (NeZero.ne n)
  have hab : (a : ℚ) = (n : ℚ) * b := by
    have hb' : (b : ℚ) = (a : ℚ) / n := by simpa using hb
    rw [hb', mul_div_cancel₀ _ hn]
  have hab' : a = (n : ℤ) * b := by exact_mod_cast hab
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd a n).2 ⟨b, hab'⟩

theorem exists_character_eq {x : AddCircle (1 : ℚ)} (hx : n • x = 0) :
    ∃ a : ZMod n, character n a = x := by
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective x
  have hx' : ((n • r : ℚ) : AddCircle (1 : ℚ)) = 0 := by
    simpa only [AddCircle.coe_nsmul] using hx
  obtain ⟨a, ha⟩ := (AddCircle.coe_eq_zero_iff (1 : ℚ)).1 hx'
  refine ⟨(a : ZMod n), ?_⟩
  rw [character_intCast]
  congr 1
  have hn : (n : ℚ) ≠ 0 := by exact_mod_cast (NeZero.ne n)
  have ha' : (a : ℚ) = (n : ℚ) * r := by simpa [nsmul_eq_mul] using ha
  rw [ha', mul_div_cancel_left₀ _ hn]

/-- A character killed by `n`, as a homomorphism to `ℤ/n`. -/
def liftCharacter {M : Type*} [AddCommGroup M] (c : M →+ AddCircle (1 : ℚ))
    (hc : ∀ x, n • c x = 0) : M →+ ZMod n where
  toFun x := (exists_character_eq n (hc x)).choose
  map_zero' := character_injective n (by
    exact ((exists_character_eq n (hc 0)).choose_spec.trans c.map_zero).trans
      (character n).map_zero.symm)
  map_add' x y := character_injective n (by
    calc
      _ = c (x + y) := (exists_character_eq n (hc (x + y))).choose_spec
      _ = c x + c y := c.map_add x y
      _ = character n (exists_character_eq n (hc x)).choose +
          character n (exists_character_eq n (hc y)).choose :=
        congrArg₂ (· + ·) (exists_character_eq n (hc x)).choose_spec.symm
          (exists_character_eq n (hc y)).choose_spec.symm
      _ = _ := ((character n).map_add _ _).symm)

@[simp] theorem character_liftCharacter {M : Type*} [AddCommGroup M]
    (c : M →+ AddCircle (1 : ℚ)) (hc : ∀ x, n • c x = 0) (x : M) :
    character n (liftCharacter n c hc x) = c x := (exists_character_eq n (hc x)).choose_spec

theorem extension {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module (ZMod n) M] [Module (ZMod n) N]
    (f : M →ₗ[ZMod n] N) (hf : Function.Injective f) (g : M →ₗ[ZMod n] ZMod n) :
    ∃ h : N →ₗ[ZMod n] ZMod n, ∀ x, h (f x) = g x := by
  obtain ⟨c, hc⟩ := (Module.Baer.of_divisible (AddCircle (1 : ℚ))).extension_property_addMonoidHom
    f.toAddMonoidHom hf ((character n).comp g.toAddMonoidHom)
  have htor (x : N) : n • c x = 0 := by
    rw [← map_nsmul]
    have hx : n • x = 0 := by
      rw [← Nat.cast_smul_eq_nsmul (ZMod n), ZMod.natCast_self, zero_smul]
    rw [hx, map_zero]
  refine ⟨(liftCharacter n c htor).toZModLinearMap n, fun x => ?_⟩
  apply character_injective n
  rw [AddMonoidHom.coe_toZModLinearMap, character_liftCharacter]
  exact DFunLike.congr_fun hc x

theorem zmod_baer : Module.Baer (ZMod n) (ZMod n) := by
  intro I g
  obtain ⟨h, hh⟩ := extension n I.subtype Subtype.val_injective g
  exact ⟨h, fun x hx => hh ⟨x, hx⟩⟩

/-- `ℤ/n` is an injective module over itself. -/
instance zmod_injective : Module.Injective (ZMod n) (ZMod n) := (zmod_baer n).injective

end WeilConjectures.CurveTrace.FiniteCoefficients


