-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.bijective_dualMap_two_of_isIso_jCompl
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T17:59:26.519373+00:00
-- url     : https://prove2.me/submissions/90e0743a-aad3-424e-8ae6-70db38bf028d

import Mathlib
import Definitions.hex_96.hex_15.Def_WeilConjectures_PoincareDuality_CurveDualityDegreeTwoProper
import Definitions.hex_3d.hex_08.Def_WeilConjectures_PoincareDuality_CurveTraceAuxHeavy2
import Theorems.hex_0d.hex_91.Thm_WeilConjectures_Etale_exists_compatible_roots
import Theorems.hex_f7.hex_1f.Thm_WeilConjectures_PoincareDuality_CurveDu_H_map_iotaQ_injective
import Theorems.hex_61.hex_08.Thm_WeilConjectures_PoincareDuality_CurveDu_card_hom

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.bijective_dualMap_two_of_isIso_jCompl`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality.ExtQ

open WeilConjectures.Etale WeilConjectures.Etale.ExtTors
open WeilConjectures.TraceFormula.Assembly (iotaLam)

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime]

variable (X : Scheme.{0})

lemma jIso_hom_ι (ν : ℕ) :
    (jIso ℓ X ν).hom ≫ kernel.ι ((ℓ ^ (ν + 1)) • 𝟙 (qSh ℓ X)) = (F X).map (iotaQ ℓ ν) := by
  have := SQ_mono ℓ ν
  rw [jIso, Iso.trans_hom, Category.assoc, kernelIsoOfEq_hom_comp_ι]
  exact IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingParallelPair.zero

end WeilConjectures.PoincareDuality.ExtQ
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality

open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Assembly (iotaLam)

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime]

section ExtQEquiv

open WeilConjectures.Etale.ExtTors WeilConjectures.PoincareDuality.ExtQ

variable (X : Scheme.{0})

lemma extQEquiv_apply (ν s : ℕ) (y : Ext (const X (Lam.{0} ℓ ν)) (qSh ℓ X) s) :
    extQEquiv ℓ X ν s y =
      ((stg ℓ X ν s).e (qSh ℓ X) (epi_q ℓ X ν) y).comp (Ext.mk₀ (jIso ℓ X ν).inv) (add_zero s) :=
  rfl

end ExtQEquiv

end WeilConjectures.PoincareDuality
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime]

section Dual

variable {Xb Zc : Scheme.{0}} (i : Zc ⟶ Xb) [IsClosedImmersion i] (d : ℕ)
  (Tr : SmallEtaleCohomology Xb ((shriek (jCompl i)).obj (qSh ℓ (openCompl i).toScheme)) (2 * d)
    →+ QlZl ℓ)

lemma dualMap_apply_apply (F : SmallEtaleAbelianSheaf (openCompl i).toScheme) (r s : ℕ)
    (h : r + s = 2 * d) (y : Ext F (qSh ℓ (openCompl i).toScheme) s)
    (x : SmallEtaleCohomology Xb ((shriek (jCompl i)).obj F) r) :
    dualMap ℓ i d Tr F r s h y x = Tr (x.comp (y.mapExactFunctor (shriek (jCompl i))) h) := rfl

end Dual

end WeilConjectures.PoincareDuality
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.PoincareDuality
open WeilConjectures.Etale.ExtTors WeilConjectures.PoincareDuality.ExtQ
open Ext

universe w v u

private theorem stage_comp_inclusion {C : Type u} [Category.{v} C] [Abelian C]
    [HasExt.{w} C] [EnoughInjectives C] {n : ℕ} {A B : C} (π : B ⟶ A)
    (hπ : (n • 𝟙 B) ≫ π = 0) (hA : (ShortComplex.mk _ _ hπ).ShortExact)
    (hInj : ∀ I : C, Injective I → Epi (n • 𝟙 I)) (s : ℕ) :
    ∀ (G : C) (hG : Epi (n • 𝟙 G)) (y : Ext.{w} A G s),
      ((stage π hπ hA hInj s).e G hG y).comp (Ext.mk₀ (kernel.ι (n • 𝟙 G))) (add_zero s) =
        (Ext.mk₀ π).comp y (zero_add s) := by
  induction s with
  | zero =>
    intro G hG y
    obtain ⟨a, rfl⟩ := (Ext.mk₀_bijective A G).surjective y
    rw [stage_zero_e_mk₀, Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀, phi0_ι]
  | succ s ih =>
    intro G hG y
    obtain ⟨x, rfl⟩ := deltaT_surjective (A := A) (s := s) G y
    have hnat := (torsSC_shortExact n (hull_shortExact G) hG).extClass_naturality
      (hull_shortExact G)
      { τ₁ := kernel.ι (n • 𝟙 G)
        τ₂ := kernel.ι (n • 𝟙 (Injective.under G))
        τ₃ := kernel.ι (n • 𝟙 (cokernel (Injective.ι G)))
        comm₁₂ := (torsMap_ι n (Injective.ι G)).symm
        comm₂₃ := (torsMap_ι n (cokernel.π (Injective.ι G))).symm }
    dsimp only at hnat
    rw [stage_succ_e]
    simp only [postcomp_apply']
    rw [comp_assoc_mk₀, hnat, ← comp_mk₀_assoc, ih]
    exact Ext.comp_assoc _ _ _ (zero_add s) rfl (by omega)

set_option backward.isDefEq.respectTransparency.types false in
theorem extQEquiv_comp_iota (ℓ : ℕ) [Fact ℓ.Prime] (X : Scheme.{0}) (ν s : ℕ)
    (y : Ext (const X (Lam.{0} ℓ ν)) (qSh ℓ X) s) :
    Sheaf.H.map (CurveDu.ιX ℓ X ν) s (extQEquiv ℓ X ν s y) =
      (Ext.mk₀ (piSh ℓ X ν)).comp y (zero_add s) := by
  rw [Sheaf.H.map_apply, extQEquiv_apply, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀]
  change ((stg ℓ X ν s).e (qSh ℓ X) (epi_q ℓ X ν) y).comp
    (Ext.mk₀ ((jIso ℓ X ν).inv ≫ (F X).map (iotaQ ℓ ν))) (add_zero s) = _
  rw [← jIso_hom_ι, Iso.inv_hom_id_assoc]
  exact stage_comp_inclusion _ _ _ _ s _ _ y

end WeilConjectures.PoincareDuality
end

end

section

open private WeilConjectures.PoincareDuality.shriekConstIso from Definitions.hex_96.hex_15.Def_WeilConjectures_PoincareDuality_CurveDualityDegreeTwoProper

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.PoincareDuality
open private shriekConstIso from Definitions.hex_96.hex_15.Def_WeilConjectures_PoincareDuality_CurveDualityDegreeTwoProper
open ExtQ

set_option backward.isDefEq.respectTransparency.types false

variable {X Z : Scheme.{0}} (i : Z ⟶ X) [IsClosedImmersion i] [IsIso (jCompl i)]

private theorem map_shriek_injective
    {A B : SmallEtaleAbelianSheaf (openCompl i).toScheme} (s : ℕ) :
    Function.Injective (fun y : Ext A B s => y.mapExactFunctor (shriek (jCompl i))) := by
  let e := asIso (jCompl i)
  haveI : (smallEtalePullback e.inv).IsEquivalence :=
    (TraceFormula.Additivity.pullbackEquivOfIso e).isEquivalence_functor
  haveI : (shriek (jCompl i)).IsEquivalence :=
    Functor.isEquivalence_of_iso (TraceFormula.Additivity.shriekIsoOfIso e).symm
  exact ((shriek (jCompl i)).mapExt_bijective_of_preservesInjectiveObjects A B s).injective

variable {K : Type} [Field K] [IsAlgClosed K] [IsIntegral X]
  (c : X ⟶ Spec (.of K)) [IsProper c] [SmoothOfRelativeDimension 1 c]
  (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : K) ≠ 0)

include c hℓ in
private theorem degreeTwo_injective
    (Tr : SmallEtaleCohomology X ((shriek (jCompl i)).obj (qSh ℓ (openCompl i).toScheme)) 2
      ≃+ QlZl ℓ) (ν : ℕ) :
    Function.Injective (dualMap ℓ i 1 Tr.toAddMonoidHom
      (const (openCompl i).toScheme (Lam.{0} ℓ ν)) 0 2 rfl) := by
  let U := (openCompl i).toScheme
  let J := shriek (jCompl i)
  let d : U ⟶ Spec (.of K) := jCompl i ≫ c
  haveI : Nonempty U := ⟨inv (jCompl i) (Classical.arbitrary X)⟩
  haveI : IsIntegral U := isIntegral_of_isOpenImmersion (jCompl i)
  haveI : IsProper d := inferInstanceAs (IsProper (jCompl i ≫ c))
  have hsm : SmoothOfRelativeDimension (0 + 1) (jCompl i ≫ c) := inferInstance
  haveI : SmoothOfRelativeDimension 1 d := by simpa only [Nat.zero_add] using hsm
  rw [injective_iff_map_eq_zero]
  intro y hy
  let e := shriekConstIso i ZAb
  let π := piSh ℓ U ν
  let x₀ : SmallEtaleCohomology X (J.obj (const U (Lam.{0} ℓ ν))) 0 :=
    Ext.mk₀ (e.hom ≫ J.map π)
  have heval := DFunLike.congr_fun hy x₀
  rw [dualMap_apply_apply, AddMonoidHom.zero_apply] at heval
  have hz : (Ext.mk₀ (e.hom ≫ J.map π)).comp (y.mapExactFunctor J) (zero_add 2) = 0 :=
    Tr.injective (heval.trans (map_zero Tr).symm)
  rw [← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero,
    ← Ext.mapExactFunctor_mk₀, ← Ext.mapExactFunctor_comp] at hz
  have hpre := congrArg (fun z => (Ext.mk₀ e.inv).comp z (zero_add 2)) hz
  rw [← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, e.inv_hom_id,
    Ext.mk₀_id_comp, Ext.comp_zero] at hpre
  have hπ : (Ext.mk₀ π).comp y (zero_add 2) = 0 := by
    apply map_shriek_injective i 2
    simpa only [Ext.mapExactFunctor_zero] using hpre
  have hι := CurveDu.H_map_iotaQ_injective ℓ d hℓ ν
  exact (extQEquiv ℓ U ν 2).injective (hι (by
    rw [extQEquiv_comp_iota, hπ, map_zero]
    exact ((Sheaf.H.map (CurveDu.ιX ℓ U ν) 2).map_zero).symm))

include c hℓ in

/-- Duality in degree two for a proper curve -/
theorem _root_.solution
    (Tr : SmallEtaleCohomology X ((shriek (jCompl i)).obj (qSh ℓ (openCompl i).toScheme)) 2
      ≃+ QlZl ℓ) (ν : ℕ) :
    Function.Bijective (dualMap ℓ i 1 Tr.toAddMonoidHom
      (const (openCompl i).toScheme (Lam.{0} ℓ ν)) 0 2 rfl) := by
  let U := (openCompl i).toScheme
  let d : U ⟶ Spec (.of K) := jCompl i ≫ c
  haveI : Nonempty U := ⟨inv (jCompl i) (Classical.arbitrary X)⟩
  haveI : IsIntegral U := isIntegral_of_isOpenImmersion (jCompl i)
  haveI : IsProper d := inferInstanceAs (IsProper (jCompl i ≫ c))
  have hsm : SmoothOfRelativeDimension (0 + 1) (jCompl i ≫ c) := inferInstance
  haveI : SmoothOfRelativeDimension 1 d := by simpa only [Nat.zero_add] using hsm
  obtain ⟨ζ, hζ, _⟩ := exists_compatible_roots K hℓ
  haveI : NeZero (ℓ ^ (ν + 1)) := ⟨pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero⟩
  let E := (extQEquiv ℓ U ν 2).trans (CurveTr.eH d hℓ hζ ν)
  let e := (hIso (shriekConstIso i (Lam.{0} ℓ ν)).symm 0).trans
    ((H0Equiv' c ℓ ν).trans (AddEquiv.funUnique _ _))
  haveI := E.toEquiv.finite_iff.mpr (inferInstance : Finite (ZMod (ℓ ^ (ν + 1))))
  have hc := CurveDu.card_hom ℓ ν e
  haveI := Nat.finite_of_card_ne_zero
    (hc.trans_ne (pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero))
  exact (degreeTwo_injective i c ℓ hℓ Tr ν).bijective_of_nat_card_le (by
    rw [Nat.card_congr E.toEquiv, Nat.card_zmod, hc])

end WeilConjectures.PoincareDuality
end

end
