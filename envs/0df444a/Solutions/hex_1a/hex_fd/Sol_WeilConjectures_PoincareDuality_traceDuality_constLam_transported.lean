-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.traceDuality_constLam_transported
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T00:29:18.260527+00:00
-- url     : https://prove2.me/submissions/8c8e132c-f411-47c2-b203-078944182546

import Mathlib
import Definitions.hex_d8.hex_dc.Def_WeilConjectures_Etale_FiniteEtaleSplittingHeavy2
import Definitions.hex_35.hex_1f.Def_WeilConjectures_Etale_IntegralLimitPushHeavy
import Definitions.hex_d4.hex_f7.Def_WeilConjectures_TraceFormula_FinitenessTraceHeavy3
import Theorems.hex_a9.hex_fe.Thm_WeilConjectures_PoincareDuality_ConstKill_exists_restr_kill_lam
import Theorems.hex_fa.hex_cf.Thm_WeilConjectures_PoincareDuality_FinPush_mapExactFunctor_natTrans
import Theorems.hex_e5.hex_95.Thm_WeilConjectures_PoincareDuality_constLam_transported_inputs
import Theorems.hex_aa.hex_20.Thm_WeilConjectures_PoincareDuality_dualMap_eq_zero_of_kill

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.traceDuality_constLam_transported`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime]

lemma nsmul_id_kernel_eq_zero {X : Scheme.{0}} {M F : SmallEtaleAbelianSheaf X} (p : M ⟶ F)
    (n : ℕ) (hM : n • 𝟙 M = 0) : n • 𝟙 (kernel p) = 0 := by
  have e : n • kernel.ι p = kernel.ι p ≫ (n • 𝟙 M) := by
    rw [Preadditive.comp_nsmul, Category.comp_id]
  rw [← cancel_mono (kernel.ι p), Preadditive.nsmul_comp, Category.id_comp, zero_comp, e, hM,
    comp_zero]

section Dual

variable {Xb Zc : Scheme.{0}} (i : Zc ⟶ Xb) [IsClosedImmersion i] (d : ℕ)
  (Tr : SmallEtaleCohomology Xb ((shriek (jCompl i)).obj (qSh ℓ (openCompl i).toScheme)) (2 * d)
    →+ QlZl ℓ)

lemma traceDuality_iff (F : SmallEtaleAbelianSheaf (openCompl i).toScheme) :
    TraceDuality ℓ i d Tr F ↔
      ∀ r s (h : r + s = 2 * d), Function.Bijective (dualMap ℓ i d Tr F r s h) := Iff.rfl

end Dual

end WeilConjectures.PoincareDuality
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality.FinPush

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

section Gen

universe w w' u u' v v'

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{w'} D]
  (F F' : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [F'.Additive] [PreservesFiniteLimits F'] [PreservesFiniteColimits F']

theorem mapExactFunctor_id [EnoughInjectives C] {X Y : C} {n : ℕ} (x : Ext X Y n) :
    x.mapExactFunctor (𝟭 C) = x := by
  induction n generalizing Y with
  | zero =>
    obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective X Y).2 x
    rw [Ext.mapExactFunctor_mk₀]
    rfl
  | succ n ih =>
    obtain ⟨x', rfl⟩ := ExtMap.exists_comp_extClass x
    rw [Ext.mapExactFunctor_comp, ih x', Ext.mapExactFunctor_extClass]
    rfl

end Gen

end WeilConjectures.PoincareDuality.FinPush
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime]

section Engine

variable {Xb Zc : Scheme.{0}} (i : Zc ⟶ Xb) [IsClosedImmersion i] (d : ℕ)
  (Tr : SmallEtaleCohomology Xb ((shriek (jCompl i)).obj (qSh ℓ (openCompl i).toScheme)) (2 * d)
    →+ QlZl ℓ)

theorem injective_dualMap_one_of_kill (P : SmallEtaleAbelianSheaf (openCompl i).toScheme → Prop)
    (h0 : ∀ G, P G → ∀ r (h : r + 0 = 2 * d), Function.Bijective (dualMap ℓ i d Tr G r 0 h))
    (F : SmallEtaleAbelianSheaf (openCompl i).toScheme)
    (hkill : ∀ y : Ext F (qSh ℓ (openCompl i).toScheme) 1,
      ∃ (M : SmallEtaleAbelianSheaf (openCompl i).toScheme) (p : M ⟶ F), Epi p ∧ P M ∧
        P (kernel p) ∧ (Ext.mk₀ p).comp y (zero_add 1) = 0)
    (r : ℕ) (h : r + 1 = 2 * d) : Function.Injective (dualMap ℓ i d Tr F r 1 h) := by
  have h₁ : (r + 1) + 0 = 2 * d := by omega
  rw [injective_iff_map_eq_zero]
  intro y hy
  obtain ⟨M, p, hp, hM, hK, hpy⟩ := hkill y
  exact dualMap_eq_zero_of_kill ℓ i d Tr p hp r 0 h h₁ y hy hpy (h0 M hM (r + 1) h₁).2
    (h0 _ hK (r + 1) h₁).1

end Engine

end WeilConjectures.PoincareDuality
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.PoincareDuality.ConstKill

open WeilConjectures.P1Proper.Torsor0A5G WeilConjectures.P1Proper.TorsorClass WeilConjectures.Etale WeilConjectures.PoincareDuality
open CategoryTheory.Abelian FiniteFields.Etale

set_option backward.isDefEq.respectTransparency.types false

universe u

theorem mk₀_trace_comp_eq_zero {U U' : Scheme.{0}} (π : U' ⟶ U) [AlgebraicGeometry.Etale π]
    [IsFinite π] {G B : SmallEtaleAbelianSheaf U} {n : ℕ} (y : Ext G B n)
    (hy : y.mapExactFunctor (restr π) = 0) :
    (Ext.mk₀ (TraceFormula.Finiteness.trace π G)).comp y (zero_add n) = 0 := by
  have h := FinPush.mapExactFunctor_natTrans (restr π ⋙ smallEtalePushforward π) (𝟭 _)
    (ShriekFin.traceNat π) y
  rw [FinPush.mapExactFunctor_id, ExtMap.mapExactFunctor_comp_functor, hy,
    Ext.mapExactFunctor_zero, Ext.zero_comp] at h
  exact h.symm

section Step5

variable (ℓ : ℕ) [Fact ℓ.Prime] {Xb Zc : Scheme.{0}} (i : Zc ⟶ Xb) [IsClosedImmersion i] (d : ℕ)
  (Tr : SmallEtaleCohomology Xb ((shriek (jCompl i)).obj (qSh ℓ (openCompl i).toScheme)) (2 * d)
    →+ QlZl ℓ)

theorem injective_dualMap_one_of_restr_kill
    (P : SmallEtaleAbelianSheaf (openCompl i).toScheme → Prop)
    (h0 : ∀ G, P G → ∀ r (h : r + 0 = 2 * d), Function.Bijective (dualMap ℓ i d Tr G r 0 h))
    (F : SmallEtaleAbelianSheaf (openCompl i).toScheme)
    (hP : ∀ (U' : Scheme.{0}) (π : U' ⟶ (openCompl i).toScheme) [AlgebraicGeometry.Etale π]
      [IsFinite π], Surjective π →
        P ((smallEtalePushforward π).obj ((restr π).obj F)) ∧
          P (kernel (TraceFormula.Finiteness.trace π F)))
    (hkill : ∀ y : Ext F (qSh ℓ (openCompl i).toScheme) 1,
      ∃ (U' : Scheme.{0}) (π : U' ⟶ (openCompl i).toScheme)
        (_ : AlgebraicGeometry.Etale π), IsFinite π ∧ Surjective π ∧ y.mapExactFunctor (restr π) = 0)
    (r : ℕ) (h : r + 1 = 2 * d) : Function.Injective (dualMap ℓ i d Tr F r 1 h) := by
  refine injective_dualMap_one_of_kill ℓ i d Tr P h0 F (fun y => ?_) r h
  obtain ⟨U', π, hét, hfin, hsurj, hy⟩ := hkill y
  have := hfin
  obtain ⟨hM, hK⟩ := hP U' π hsurj
  exact ⟨_, TraceFormula.Finiteness.trace π F, TraceFormula.Finiteness.epi_trace π hsurj F, hM, hK,
    mk₀_trace_comp_eq_zero π y hy⟩

end Step5

end WeilConjectures.PoincareDuality.ConstKill
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality.ConstKill

open WeilConjectures.Etale WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.ExtQ WeilConjectures.P1Proper.Torsor0A5G

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime]

lemma lam_nsmul_eq_zero (ν : ℕ) : (ℓ ^ (ν + 1)) • 𝟙 (Lam.{0} ℓ ν) = 0 := by
  ext ⟨a⟩
  simp only [AddCommGrpCat.hom_nsmul, AddCommGrpCat.hom_id, AddMonoidHom.nsmul_apply,
    AddMonoidHom.id_apply, AddCommGrpCat.hom_zero, AddMonoidHom.zero_apply]
  apply ULift.ext
  change (ℓ ^ (ν + 1)) • (a : ZMod (ℓ ^ (ν + 1))) = 0
  rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

end WeilConjectures.PoincareDuality.ConstKill
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime]

section Curve

variable {K : Type} [Field K] [IsAlgClosed K]
  {Cb : Scheme.{0}} [IsIntegral Cb] (c : Cb ⟶ Spec (.of K)) [IsProper c]
  [SmoothOfRelativeDimension 1 c] {D : Scheme.{0}} (i : D ⟶ Cb) [IsClosedImmersion i]
  [IsFinite (i ≫ c)]

include c in

/-- Duality for the constant sheaf $\Lambda_\nu$ on a finite étale cover of a curve -/
theorem _root_.solution (hℓ : (ℓ : K) ≠ 0)
    (Tr : SmallEtaleCohomology Cb ((shriek (jCompl i)).obj (qSh ℓ (openCompl i).toScheme)) 2
      ≃+ QlZl ℓ)
    {X'' : Scheme.{0}} [IsIntegral X''] (c'' : X'' ⟶ Spec (.of K)) [IsProper c'']
    [SmoothOfRelativeDimension 1 c''] (f : X'' ⟶ Cb) [IsFinite f] (hfc : f ≫ c = c'')
    [AlgebraicGeometry.Etale (pullback.fst (jCompl i) f)] [IsFinite (pullback.fst (jCompl i) f)]
    (ν : ℕ) :
    TraceDuality ℓ (pullback.fst f i) 1
      (FinPush.trStep1 ℓ i f (ShriekFin.shriekIsoPushforward _) (2 * 1) Tr.toAddMonoidHom)
      (const (openCompl (pullback.fst f i)).toScheme (Lam.{0} ℓ ν)) := by
  obtain ⟨h0, ⟨hfin, hcard⟩, h2⟩ := constLam_transported_inputs ℓ c i hℓ Tr c'' f hfc ν
  haveI : NeZero (ℓ ^ (ν + 1)) := ⟨pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero⟩
  haveI : Finite (ToType (Lam.{0} ℓ ν)) := by
    change Finite (ULift (ZMod (ℓ ^ (ν + 1)))); infer_instance
  have hΛ : IsFiniteLocallyConstant (const (openCompl (pullback.fst f i)).toScheme
      (Lam.{0} ℓ ν)) := isFiniteLocallyConstant_constant _ _
  have hΛN : (ℓ ^ (ν + 1)) • 𝟙 (const (openCompl (pullback.fst f i)).toScheme (Lam.{0} ℓ ν)) =
      0 := by
    rw [← ExtQ.F_map_nsmul, ConstKill.lam_nsmul_eq_zero, CategoryTheory.Functor.map_zero]
  rw [traceDuality_iff]
  intro r s h
  rcases s with _ | _ | _ | s
  · exact h0 _ hΛ ⟨_, hΛN⟩ r h
  · obtain rfl : r = 1 := by omega
    haveI := hfin
    have hinj := ConstKill.injective_dualMap_one_of_restr_kill ℓ (pullback.fst f i) 1
      (FinPush.trStep1 ℓ i f (ShriekFin.shriekIsoPushforward _) (2 * 1) Tr.toAddMonoidHom)
      (fun G => IsFiniteLocallyConstant G ∧ ∃ N : ℕ, (ℓ ^ N) • 𝟙 G = 0)
      (fun G hG => h0 G hG.1 hG.2) _
      (fun U' π _ _ _ => by
        have : (restr π).Additive := Functor.additive_of_preserves_binary_products _
        have hM : (ℓ ^ (ν + 1)) • 𝟙 ((smallEtalePushforward π).obj ((restr π).obj
            (const (openCompl (pullback.fst f i)).toScheme (Lam.{0} ℓ ν)))) = 0 := by
          rw [← CategoryTheory.Functor.map_id, ← CategoryTheory.Functor.map_id,
            ← Functor.map_nsmul, ← Functor.map_nsmul, hΛN, CategoryTheory.Functor.map_zero,
            CategoryTheory.Functor.map_zero]
        have hP := isFiniteLocallyConstant_pushforward_finiteEtale π
          (isFiniteLocallyConstant_restr π hΛ)
        exact ⟨⟨hP, _, hM⟩, isFiniteLocallyConstant_kernel _ hP hΛ, _,
          nsmul_id_kernel_eq_zero _ _ hM⟩)
      (fun y => ConstKill.exists_restr_kill_lam ℓ ν y) 1 h
    exact hinj.bijective_of_nat_card_le hcard
  · exact h2 r h
  · omega

end Curve

end WeilConjectures.PoincareDuality
end

end
