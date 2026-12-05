-- Prove2me | Definitions.hex_19.hex_63.Def_WeilConjectures_PoincareDuality_CurveDualityKummerH1
-- name    : WeilConjectures_PoincareDuality_CurveDualityKummerH1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:18:00.724708+00:00
-- url     : https://prove2.me/theorems/19639286-9716-5600-9c34-2d5ada3e7edd
-- title:
--   Groups modulo n
-- statement:
--   `Mod A n` $=A/nA$, with the reduction map, functoriality (`mapMod`) and isomorphisms (`modEquiv`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_3b.hex_7f.Def_WeilConjectures_CurveTrace_HcBasic
import Definitions.hex_4f.hex_c6.Def_WeilConjectures_PoincareDuality_CurveDualityKummerRows

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Groups modulo n -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open WeilConjectures.Etale WeilConjectures.CurveTrace

namespace WeilConjectures.PoincareDuality.KummerRows

/-- The quotient `A ⧸ nA`. -/
abbrev Mod (A : Type*) [AddCommGroup A] (n : ℕ) :=
  A ⧸ (nsmulAddMonoidHom (α := A) n).range

/-- The reduction `A ⟶ A ⧸ nA`. -/
abbrev reduce (A : Type*) [AddCommGroup A] (n : ℕ) : A →+ Mod A n :=
  QuotientAddGroup.mk' _

/-- The map `A ⧸ nA ⟶ B ⧸ nB` induced by `f`. -/
def mapMod {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (n : ℕ) (f : A →+ B) : Mod A n →+ Mod B n :=
  QuotientAddGroup.map _ _ f fun _ hx => by
    obtain ⟨x, rfl⟩ := hx
    exact ⟨f x, (map_nsmul f n x).symm⟩

@[simp] theorem mapMod_reduce {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (n : ℕ) (f : A →+ B) (x : A) :
    mapMod n f (reduce A n x) = reduce B n (f x) := rfl

/-- The isomorphism `A ⧸ nA ≃ B ⧸ nB` induced by `e`. -/
def modEquiv {A B : Type*} [AddCommGroup A] [AddCommGroup B] (n : ℕ) (e : A ≃+ B) :
    Mod A n ≃+ Mod B n :=
  QuotientAddGroup.congr _ _ e (by
    ext x
    constructor
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
      exact ⟨e a, (map_nsmul e n a).symm⟩
    · rintro ⟨a, rfl⟩
      refine ⟨n • e.symm a, ⟨e.symm a, rfl⟩, ?_⟩
      change e (n • e.symm a) = n • a
      rw [map_nsmul, e.apply_symm_apply])

section Sheaf

universe u
variable {C : Type (u + 1)} [Category.{u} C] {J : GrothendieckTopology C}
  [HasSheafify J Ab.{u + 1}] [HasExt.{u + 1} (Sheaf J Ab.{u + 1})]

variable (S : ShortComplex (Sheaf J Ab.{u + 1})) (n : ℕ) [Mono (scalar n S.X₃)]
  (hS : S.ShortExact)
  {M : Sheaf J Ab.{u + 1}} (a : M ⟶ S.X₁) (ha : a ≫ scalar n S.X₁ = 0)
  (hM : (ShortComplex.mk a (scalar n S.X₁) ha).ShortExact)

end Sheaf

end WeilConjectures.PoincareDuality.KummerRows


