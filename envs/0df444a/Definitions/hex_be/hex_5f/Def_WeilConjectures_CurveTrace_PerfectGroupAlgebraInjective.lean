-- Prove2me | Definitions.hex_be.hex_5f.Def_WeilConjectures_CurveTrace_PerfectGroupAlgebraInjective
-- name    : WeilConjectures_CurveTrace_PerfectGroupAlgebraInjective
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T18:03:30.855921+00:00
-- url     : https://prove2.me/theorems/be5f4843-2d7f-50ba-a9de-7644d19fab6b
-- title:
--   Group algebras of finite groups are self-injective
-- statement:
--   Let $k$ be a commutative ring and $G$ a finite group. The pairing $(a,b)\mapsto$ coefficient of $1$ in $ba$ identifies the regular module $k[G]$ with the coinduced module $\operatorname{Hom}_k(k[G],k)$ (`frobeniusIso`). Hence if $k$ is self-injective so is $k[G]$ (`regular_injective`); in particular $\mathbb Z/n[G]$ is self-injective (`zmod_groupAlgebra_injective`).
-- source:
--   Standard: group algebras are Frobenius algebras (e.g. Lam, Lectures on Modules and Rings, §3.15); not checked in the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.LinearAlgebra.Finsupp.Defs
import Definitions.hex_3e.hex_5a.Def_WeilConjectures_CurveTrace_PerfectZModInjective

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Group algebras of finite groups are self-injective -/

noncomputable section
open CategoryTheory CategoryTheory.Limits

namespace WeilConjectures.CurveTrace.GroupAlgebra

set_option backward.isDefEq.respectTransparency false

variable (k : Type) [CommRing k] (G : Type) [Group G] [Finite G]

abbrev algebra := MonoidAlgebra k G

instance finiteAlgebra [Finite k] : Finite (algebra k G) :=
  Finite.of_injective (fun a : algebra k G => fun g => a.coeff g)
    (by intro a b h; apply MonoidAlgebra.coeff_injective; exact Finsupp.ext (congrFun h))

abbrev coinduced : ModuleCat (algebra k G) :=
  (ModuleCat.coextendScalars (algebraMap k (algebra k G))).obj (ModuleCat.of k k)

def frobeniusHom : ModuleCat.of (algebra k G) (algebra k G) ⟶ coinduced k G :=
  ModuleCat.ofHom
    { toFun a := (ModuleCat.CoextendScalars.equiv _ _).symm
        { toFun b := ((show algebra k G from b) * a).coeff 1
          map_add' b c := by
            change (((show algebra k G from b) + (show algebra k G from c)) * a).coeff 1 = _
            simp [add_mul]
          map_smul' r b := by
            simp [ModuleCat.restrictScalars.smul_def, mul_assoc] }
      map_add' a b := by
        apply (ModuleCat.CoextendScalars.equiv _ _).injective
        ext c
        simp [mul_add]
      map_smul' a b := by
        apply (ModuleCat.CoextendScalars.equiv _ _).injective
        ext c
        change ((show algebra k G from c) * (a * b)).coeff 1 =
          (((show algebra k G from c) * a) * b).coeff 1
        rw [mul_assoc] }

omit [Finite G] in
@[simp] theorem frobeniusHom_apply (a b : algebra k G) :
    (ModuleCat.CoextendScalars.equiv _ _ (frobeniusHom k G a)) b = (b * a).coeff 1 := rfl

def frobeniusInverse (f : coinduced k G) : algebra k G :=
  MonoidAlgebra.ofCoeff ((Finsupp.linearEquivFunOnFinite k k G).symm
    (fun g => (ModuleCat.CoextendScalars.equiv _ _ f) (MonoidAlgebra.single g⁻¹ 1)))

theorem frobenius_leftInverse : Function.LeftInverse (frobeniusInverse k G) (frobeniusHom k G) := by
  intro a
  ext g
  change (MonoidAlgebra.single g⁻¹ 1 * a).coeff 1 = a.coeff g
  simp

theorem frobenius_rightInverse : Function.RightInverse (frobeniusInverse k G) (frobeniusHom k G) := by
  intro f
  apply (ModuleCat.CoextendScalars.equiv _ _).injective
  ext a
  induction a using MonoidAlgebra.induction_on with
  | of g =>
      change (MonoidAlgebra.single g 1 * frobeniusInverse k G f).coeff 1 = _
      simp [frobeniusInverse]
  | add a b ha hb => simpa only [map_add] using congrArg₂ (· + ·) ha hb
  | smul r a ha =>
      have hl := (ModuleCat.CoextendScalars.equiv _ _
        (frobeniusHom k G (frobeniusInverse k G f))).map_smul r a
      have hr := (ModuleCat.CoextendScalars.equiv _ _ f).map_smul r a
      have hs : (r • a : algebra k G) =
          (algebraMap k (algebra k G) r) * a := Algebra.smul_def r a
      change ((ModuleCat.CoextendScalars.equiv _ _
        (frobeniusHom k G (frobeniusInverse k G f))))
          ((algebraMap k (algebra k G) r) * a) =
        r • ((ModuleCat.CoextendScalars.equiv _ _
          (frobeniusHom k G (frobeniusInverse k G f)))) a at hl
      change ((ModuleCat.CoextendScalars.equiv _ _ f))
          ((algebraMap k (algebra k G) r) * a) =
        r • ((ModuleCat.CoextendScalars.equiv _ _ f)) a at hr
      change _ = _ at ha
      rw [hs]
      exact hl.trans ((congrArg (r • ·) ha).trans hr.symm)

def frobeniusIso : ModuleCat.of (algebra k G) (algebra k G) ≅ coinduced k G := by
  have : IsIso (frobeniusHom k G) :=
    (ConcreteCategory.isIso_iff_bijective _).2
      ⟨frobenius_leftInverse k G |>.injective, frobenius_rightInverse k G |>.surjective⟩
  exact asIso (frobeniusHom k G)

theorem regular_injective [Injective (ModuleCat.of k k)] :
    Injective (ModuleCat.of (algebra k G) (algebra k G)) := by
  have h : Injective (coinduced k G) :=
    Injective.injective_of_adjoint
      (ModuleCat.restrictCoextendScalarsAdj (algebraMap k (algebra k G))) (ModuleCat.of k k)
  exact Injective.of_iso (frobeniusIso k G).symm h

theorem zmod_groupAlgebra_injective (n : ℕ) [NeZero n] :
    Injective (ModuleCat.of (MonoidAlgebra (ZMod n) G) (MonoidAlgebra (ZMod n) G)) := by
  have : Injective (ModuleCat.of (ZMod n) (ZMod n)) :=
    Module.injective_object_of_injective_module _ _
  exact regular_injective (ZMod n) G

end WeilConjectures.CurveTrace.GroupAlgebra


