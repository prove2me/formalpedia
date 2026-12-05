-- Prove2me | Definitions.hex_66.hex_aa.Def_WeilConjectures_CurveTrace_PerfectFiniteGroupModules
-- name    : WeilConjectures_CurveTrace_PerfectFiniteGroupModules
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T15:13:36.804203+00:00
-- url     : https://prove2.me/theorems/66aa7dd1-0a68-56ad-81ce-7e0d5a410499
-- title:
--   Finite modules over $\mathbb Z/n[G]$: projective iff injective
-- statement:
--   For $G$ finite and $M$ a $\mathbb Z/n[G]$-module: nonzero elements are detected by $\mathbb Z/n$-linear forms; `coefficientDual`: $\mathbb Z/n$-linear forms on $M$, finite when $M$ is (instance); `regularDualMap`: the induced map $M\to\mathbb Z/n[G]$; `regularEvaluation`: the resulting injective map $M\to\prod\mathbb Z/n[G]$. A finite $\mathbb Z/n[G]$-module is projective iff it is injective.
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Algebra.Module.Shrink
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.RingTheory.Finiteness.Projective
import Definitions.hex_be.hex_5f.Def_WeilConjectures_CurveTrace_PerfectGroupAlgebraInjective

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Finite modules over $\mathbb Z/n[G]$: projective iff injective -/

noncomputable section
open CategoryTheory

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency false

namespace FiniteCoefficients

variable (n : ℕ) [NeZero n]

theorem exists_linear_ne_zero {M : Type*} [AddCommGroup M] [Module (ZMod n) M]
    {x : M} (hx : x ≠ 0) : ∃ c : M →ₗ[ZMod n] ZMod n, c x ≠ 0 := by
  obtain ⟨c, hc⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero hx
  have htor (y : M) : n • c y = 0 := by
    rw [← map_nsmul]
    have hy : n • y = 0 := by
      rw [← Nat.cast_smul_eq_nsmul (ZMod n), ZMod.natCast_self, zero_smul]
    rw [hy, map_zero]
  refine ⟨(liftCharacter n c htor).toZModLinearMap n, ?_⟩
  intro h
  apply hc
  have h' := congrArg (character n) h
  simpa only [AddMonoidHom.coe_toZModLinearMap, character_liftCharacter, map_zero] using h'

end FiniteCoefficients

namespace GroupAlgebra

variable (n : ℕ) [NeZero n] (G : Type) [Group G] [Finite G]
variable (M : ModuleCat.{0} (MonoidAlgebra (ZMod n) G))

/-- `ZMod n`-linear forms on a group-ring module. -/
abbrev coefficientDual :=
  (ModuleCat.restrictScalars (algebraMap (ZMod n) (MonoidAlgebra (ZMod n) G))).obj M ⟶
    ModuleCat.of (ZMod n) (ZMod n)

/-- The group-ring map to the regular module attached to a linear form. -/
def regularDualMap (c : coefficientDual n G M) : M ⟶
    ModuleCat.of (MonoidAlgebra (ZMod n) G) (MonoidAlgebra (ZMod n) G) :=
  ModuleCat.RestrictionCoextensionAdj.HomEquiv.fromRestriction
    (algebraMap (ZMod n) (MonoidAlgebra (ZMod n) G)) c ≫
      (frobeniusIso (ZMod n) G).inv

theorem exists_regularDualMap_ne_zero {x : M} (hx : x ≠ 0) :
    ∃ c : coefficientDual n G M, regularDualMap n G M c x ≠ 0 := by
  let : Module (ZMod n) M := inferInstanceAs (Module (ZMod n)
    ((ModuleCat.restrictScalars (algebraMap (ZMod n) (MonoidAlgebra (ZMod n) G))).obj M))
  obtain ⟨c, hc⟩ := FiniteCoefficients.exists_linear_ne_zero n
    (M := (ModuleCat.restrictScalars
      (algebraMap (ZMod n) (MonoidAlgebra (ZMod n) G))).obj M) hx
  refine ⟨ModuleCat.ofHom c, ?_⟩
  intro h
  have h' := congrArg ((frobeniusIso (ZMod n) G).hom.hom) h
  have h'' := congrArg (fun f : coinduced (ZMod n) G =>
    (ModuleCat.CoextendScalars.equiv _ _ f) (1 : MonoidAlgebra (ZMod n) G)) h'
  have hh : (ModuleCat.CoextendScalars.equiv _ _
      (ModuleCat.RestrictionCoextensionAdj.HomEquiv.fromRestriction
        (algebraMap (ZMod n) (MonoidAlgebra (ZMod n) G)) (ModuleCat.ofHom c) x))
        (1 : MonoidAlgebra (ZMod n) G) = 0 := by
    simpa [regularDualMap, ← ModuleCat.comp_apply] using h''
  change c ((1 : MonoidAlgebra (ZMod n) G) • x) = 0 at hh
  exact hc (by simpa using hh)

/-- The embedding of a module into a product of copies of the regular module. -/
def regularEvaluation : M →ₗ[MonoidAlgebra (ZMod n) G]
    (coefficientDual n G M → MonoidAlgebra (ZMod n) G) :=
  LinearMap.pi fun c => (regularDualMap n G M c).hom

theorem regularEvaluation_injective : Function.Injective (regularEvaluation n G M) := by
  apply (injective_iff_map_eq_zero _).2
  intro x hx
  by_contra hne
  obtain ⟨c, hc⟩ := exists_regularDualMap_ne_zero n G M hne
  exact hc (congrFun hx c)

/-- Linear forms on a finite module form a finite set. Registered as an instance. -/
instance coefficientDual_finite [Finite M] : Finite (coefficientDual n G M) := by
  let : Finite ((ModuleCat.restrictScalars
    (algebraMap (ZMod n) (MonoidAlgebra (ZMod n) G))).obj M) := inferInstanceAs (Finite M)
  exact Finite.of_injective (fun c : coefficientDual n G M => fun x => c x)
    (by intro c d h; ext x; exact congrFun h x)

theorem finite_projective_of_injective [Finite M]
    [Module.Injective (MonoidAlgebra (ZMod n) G) M] :
    Module.Projective (MonoidAlgebra (ZMod n) G) M := by
  let : Fintype (coefficientDual n G M) := Fintype.ofFinite _
  obtain ⟨r, hr⟩ := Module.Injective.extension_property
    (MonoidAlgebra (ZMod n) G) M M
    (coefficientDual n G M → MonoidAlgebra (ZMod n) G)
    (regularEvaluation n G M) (regularEvaluation_injective n G M) LinearMap.id
  exact Module.Projective.of_split (regularEvaluation n G M) r hr

theorem finite_injective_of_projective
    [Module.Finite (MonoidAlgebra (ZMod n) G) M]
    [Module.Projective (MonoidAlgebra (ZMod n) G) M] :
    Module.Injective (MonoidAlgebra (ZMod n) G) M := by
  let A := MonoidAlgebra (ZMod n) G
  let : CategoryTheory.Injective (ModuleCat.of A A) := zmod_groupAlgebra_injective G n
  let : Module.Injective A A := Module.injective_module_of_injective_object A A
  obtain ⟨r, f, g, _, _, hfg⟩ := Module.Finite.exists_comp_eq_id_of_projective A M
  let : Module.Injective A (Fin r → A) := inferInstance
  constructor
  intro X Y _ _ _ _ i hi h
  obtain ⟨l, hl⟩ := Module.Injective.extension_property A (Fin r → A) X Y i hi (g.comp h)
  refine ⟨f.comp l, fun x => ?_⟩
  change f (l (i x)) = h x
  rw [show l (i x) = g (h x) from DFunLike.congr_fun hl x]
  exact DFunLike.congr_fun hfg (h x)

theorem finite_projective_of_injective_large
    (N : ModuleCat.{1} (MonoidAlgebra (ZMod n) G)) [Finite N]
    [Module.Injective (MonoidAlgebra (ZMod n) G) N] :
    Module.Projective (MonoidAlgebra (ZMod n) G) N := by
  let A := MonoidAlgebra (ZMod n) G
  let : Small.{0} N := inferInstance
  let : Finite (Shrink.{0} N) := Finite.of_equiv N (equivShrink N)
  let : Module.Injective A (Shrink.{0} N) :=
    Module.Injective.of_ringEquiv (RingEquiv.refl A) (Shrink.linearEquiv A N).symm
  let : Module.Projective A (Shrink.{0} N) :=
    finite_projective_of_injective n G (ModuleCat.of A (Shrink.{0} N))
  exact Module.Projective.of_equiv (Shrink.linearEquiv A N)

theorem finite_injective_of_projective_large
    (N : ModuleCat.{1} (MonoidAlgebra (ZMod n) G)) [Finite N]
    [Module.Projective (MonoidAlgebra (ZMod n) G) N] :
    Module.Injective (MonoidAlgebra (ZMod n) G) N := by
  let A := MonoidAlgebra (ZMod n) G
  let : Small.{0} N := inferInstance
  let : Finite (Shrink.{0} N) := Finite.of_equiv N (equivShrink N)
  let : Module.Projective A (Shrink.{0} N) :=
    Module.Projective.of_equiv (Shrink.linearEquiv A N).symm
  let : Module.Injective A (Shrink.{0} N) :=
    finite_injective_of_projective n G (ModuleCat.of A (Shrink.{0} N))
  exact Module.Injective.of_ringEquiv (RingEquiv.refl A) (Shrink.linearEquiv A N)

end GroupAlgebra
end WeilConjectures.CurveTrace


