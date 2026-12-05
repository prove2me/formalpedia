-- Prove2me | solution 1 for AlgebraicGeometry.finite_etale_generic_restriction_bijective
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T03:32:48.26807+00:00
-- url     : https://prove2.me/submissions/a090b4a8-ce30-4531-9dbd-f3758e05df85

import Mathlib
import Theorems.hex_51.hex_8a.Thm_AlgebraicGeometry_Smooth_isDomain_and_isIntegrallyClosed_stalk

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `AlgebraicGeometry.finite_etale_generic_restriction_bijective`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section
universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped TensorProduct nonZeroDivisors

namespace AlgebraicGeometry

private theorem normal_stalks_sections_closed
    {Y : Scheme.{u}} [hY : IsIntegral Y]
    (h : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y))
    (U : Y.Opens) [hU : Nonempty U] : IsIntegrallyClosed Γ(Y, U) := by
  letI hFaithful : FaithfulSMul Γ(Y, U) Y.functionField :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (Y.germToFunctionField_injective U)
  letI hClosedIn : IsIntegrallyClosedIn Γ(Y, U) Y.functionField := by
    rw [isIntegrallyClosedIn_iff]
    refine ⟨Y.germToFunctionField_injective U, fun {z} hz ↦ ?_⟩
    have hloc : ∀ p : U, ∃ V : Y.Opens, ∃ _ : p.1 ∈ V, ∃ _ : V ≤ U,
        ∃ t : Γ(Y, V), ∀ _ : Nonempty V, Y.germToFunctionField V t = z := by
      intro p
      have hzp : _root_.IsIntegral (Y.presheaf.stalk p.1) (RingHom.id Y.functionField z) :=
        IsIntegral.map_of_comp_eq (Y.presheaf.germ U p.1 p.2).hom (RingHom.id _)
          (RingHom.ext fun a ↦ Scheme.algebraMap_germ_eq_germToFunctionField Y p.2 a) hz
      letI hpNormal : IsIntegrallyClosed (Y.presheaf.stalk p.1) := h p.1
      obtain ⟨s, hs⟩ := IsIntegrallyClosed.isIntegral_iff.mp hzp
      obtain ⟨V, hpV, t, ht⟩ := Y.presheaf.exists_germ_eq s
      refine ⟨V ⊓ U, ⟨hpV, p.2⟩, inf_le_right,
        Y.presheaf.map (homOfLE inf_le_left).op t, fun _ ↦ ?_⟩
      rw [← Scheme.algebraMap_germ_eq_germToFunctionField Y (U := V ⊓ U)
        (x := p.1) ⟨hpV, p.2⟩ (Y.presheaf.map (homOfLE inf_le_left).op t),
        ]
      erw [Y.presheaf.germ_res_apply]
      rw [ht, hs]
      rfl
    choose V hpV hVU t ht using hloc
    have hne : ∀ p, Nonempty (V p) := fun p ↦ ⟨⟨p.1, hpV p⟩⟩
    have hcomp : TopCat.Presheaf.IsCompatible Y.sheaf.1 V t := by
      intro p q
      letI hnepq : Nonempty (V p ⊓ V q : Y.Opens) := by
        obtain ⟨z, hz1, hz2⟩ := nonempty_preirreducible_inter (V p).isOpen (V q).isOpen
          ⟨p.1, hpV p⟩ ⟨q.1, hpV q⟩
        exact ⟨⟨z, hz1, hz2⟩⟩
      apply Y.germToFunctionField_injective (V p ⊓ V q)
      letI hnep : Nonempty (V p) := hne p
      letI hneq : Nonempty (V q) := hne q
      change Y.presheaf.germ _ _ _ (Y.presheaf.map _ (t p)) =
        Y.presheaf.germ _ _ _ (Y.presheaf.map _ (t q))
      rw [Y.presheaf.germ_res_apply, Y.presheaf.germ_res_apply]
      exact (ht p (hne p)).trans (ht q (hne q)).symm
    obtain ⟨s, hs, -⟩ := Y.sheaf.existsUnique_gluing' V U
      (fun p ↦ homOfLE (hVU p))
      (fun x hx ↦ Opens.mem_iSup.mpr ⟨⟨x, hx⟩, hpV ⟨x, hx⟩⟩) t hcomp
    refine ⟨s, ?_⟩
    obtain ⟨p⟩ := hU
    letI hnep : Nonempty (V p) := hne p
    have hp := ht p (hne p)
    rw [← hs p] at hp
    change Y.presheaf.germ _ _ _ (Y.presheaf.map _ s) = z at hp
    erw [Y.presheaf.germ_res_apply] at hp
    exact hp
  exact IsIntegrallyClosed.of_isIntegrallyClosedIn Γ(Y, U) Y.functionField

private theorem generic_base_schematic_dominance
    (X : Scheme.{u}) [hX : IsIntegral X] :
    IsSchemeTheoreticallyDominant (X.fromSpecStalk (genericPoint X)) := by
  let j := X.fromSpecStalk (genericPoint X)
  letI hDominant : IsDominant j := by
    rw [isDominant_iff, denseRange_iff_closure_range]
    apply Set.eq_univ_of_univ_subset
    rw [← (genericPoint_spec X).def]
    apply closure_mono
    exact Set.singleton_subset_iff.mpr
      ⟨IsLocalRing.closedPoint X.functionField, Scheme.fromSpecStalk_closedPoint⟩
  exact IsSchemeTheoreticallyDominant.of_isDominant j

private theorem generic_base_quasiCompact
    (X : Scheme.{u}) [hX : IsIntegral X] :
    QuasiCompact (X.fromSpecStalk (genericPoint X)) := by
  letI hSingle : Subsingleton (Spec X.functionField) := by
    change Subsingleton (PrimeSpectrum X.functionField)
    infer_instance
  refine ⟨fun U hOpen hCompact ↦ ?_⟩
  exact Set.Subsingleton.isCompact (Set.subsingleton_of_subsingleton)

private theorem generic_restriction_injective
    (X : Scheme.{u}) [hX : IsIntegral X]
    (A B : Over X) [hAflat : Flat A.hom] [hBsep : IsSeparated B.hom] :
    Function.Injective
      (fun h : A ⟶ B =>
        (Over.pullback (X.fromSpecStalk (genericPoint X))).map h) := by
  intro f g h
  let j := X.fromSpecStalk (genericPoint X)
  let q : pullback A.hom j ⟶ A.left := pullback.fst A.hom j
  letI hGenericDominant : IsSchemeTheoreticallyDominant j :=
    generic_base_schematic_dominance X
  letI hGenericQc : QuasiCompact j := generic_base_quasiCompact X
  letI hQDominant : IsSchemeTheoreticallyDominant q := inferInstance
  have hq : q ≫ f.left = q ≫ g.left := by
    have hleft := congrArg
      (fun v => v.left ≫ pullback.fst B.hom j) h
    change
      pullback.lift (pullback.fst A.hom j ≫ f.left) (pullback.snd A.hom j) _ ≫
          pullback.fst B.hom j =
        pullback.lift (pullback.fst A.hom j ≫ g.left) (pullback.snd A.hom j) _ ≫
          pullback.fst B.hom j at hleft
    simpa only [pullback.lift_fst] using hleft
  let W : Over X := Over.mk (q ≫ A.hom)
  let qOver : W ⟶ A := Over.homMk q
  have hOver : qOver ≫ f = qOver ≫ g := by
    ext1
    exact hq
  let l : W ⟶ equalizer f g := equalizer.lift qOver hOver
  have hfac : l.left ≫ (equalizer.ι f g).left = q := by
    change (equalizer.lift qOver hOver ≫ equalizer.ι f g).left = q
    rw [equalizer.lift_ι]
    rfl
  have hker : (equalizer.ι f g).left.ker = ⊥ := by
    apply le_bot_iff.mp
    have hk := l.left.le_ker_comp (equalizer.ι f g).left
    rw [hfac, q.ker_eq_bot] at hk
    exact hk
  letI hEqualizerIso : IsIso (equalizer.ι f g).left :=
    IsClosedImmersion.isIso_iff_ker_eq_bot.mpr hker
  ext1
  rw [← cancel_epi (equalizer.ι f g).left]
  exact congr($(equalizer.condition f g).left)

private def generic_graph_lift
    {X : Scheme.{u}} [hX : IsIntegral X] (A B : Over X)
    (h : (Over.pullback (X.fromSpecStalk (genericPoint X))).obj A ⟶
      (Over.pullback (X.fromSpecStalk (genericPoint X))).obj B) :
    pullback A.hom (X.fromSpecStalk (genericPoint X)) ⟶ pullback B.hom A.hom :=
  pullback.lift
    (h.left ≫ pullback.fst B.hom (X.fromSpecStalk (genericPoint X)))
    (pullback.fst A.hom (X.fromSpecStalk (genericPoint X))) (by
      rw [Category.assoc, pullback.condition, ← Category.assoc]
      erw [Over.w h]
      exact pullback.condition.symm)

private theorem generic_graph_lift_projections
    {X : Scheme.{u}} [hX : IsIntegral X] (A B : Over X)
    (h : (Over.pullback (X.fromSpecStalk (genericPoint X))).obj A ⟶
      (Over.pullback (X.fromSpecStalk (genericPoint X))).obj B) :
    generic_graph_lift A B h ≫ pullback.fst B.hom A.hom =
        h.left ≫ pullback.fst B.hom (X.fromSpecStalk (genericPoint X)) ∧
      generic_graph_lift A B h ≫ pullback.snd B.hom A.hom =
        pullback.fst A.hom (X.fromSpecStalk (genericPoint X)) := by
  exact ⟨pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩

section GenericAlgebraPort

variable {R : Type u} [ringR : CommRing R] [domainR : IsDomain R]
  {K : Type u} [fieldK : Field K] [sourceFieldAlgebra : Algebra R K]
  [fractionK : IsFractionRing R K]
  {C : Type u} [ringC : CommRing C] [sourceAlgebra : Algebra R C]

private theorem generic_includeLeft_injective [flatC : Module.Flat R C] :
    Function.Injective
      (Algebra.TensorProduct.includeLeft : C →ₐ[R] C ⊗[R] K) :=
  Algebra.TensorProduct.includeLeft_injective (IsFractionRing.injective R K)

private theorem generic_denominator (x : C ⊗[R] K) :
    ∃ r ∈ R⁰, ∃ c : C,
      algebraMap R (C ⊗[R] K) r * x = c ⊗ₜ[R] (1 : K) := by
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨1, one_mem _, 0, by simp⟩
  | tmul c k =>
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) k
    refine ⟨b, hb, a • c, ?_⟩
    have hbK : algebraMap R K b ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
    rw [Algebra.TensorProduct.algebraMap_apply',
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_div_cancel₀ _ hbK,
      Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  | add x y hx hy =>
    obtain ⟨r, hr, c, hc⟩ := hx
    obtain ⟨s, hs, d, hd⟩ := hy
    refine ⟨r * s, mul_mem hr hs, s • c + r • d, ?_⟩
    rw [TensorProduct.add_tmul, ← TensorProduct.smul_tmul',
      ← TensorProduct.smul_tmul', Algebra.smul_def, Algebra.smul_def,
      ← hc, ← hd, map_mul]
    ring

private theorem local_integral_divisibility [flatC : Module.Flat R C]
    (hlocal : ∀ (m : Ideal C) [maximal_m : m.IsMaximal],
      IsDomain (Localization.AtPrime m) ∧
        IsIntegrallyClosed (Localization.AtPrime m))
    (m : Ideal C) [maximal_m : m.IsMaximal] {r : R} {c : C}
    {x : C ⊗[R] K} (hx : _root_.IsIntegral C x)
    (hcx : algebraMap R (C ⊗[R] K) r * x = c ⊗ₜ[R] (1 : K)) :
    ∃ y : Localization.AtPrime m,
      algebraMap C (Localization.AtPrime m) c =
        algebraMap R (Localization.AtPrime m) r * y := by
  let Cm := Localization.AtPrime m
  letI domainCm : IsDomain Cm := (hlocal m).1
  letI closedCm : IsIntegrallyClosed Cm := (hlocal m).2
  letI flatOverC : Module.Flat C Cm := IsLocalization.flat Cm m.primeCompl
  letI towerRCCm : IsScalarTower R C Cm := inferInstance
  letI flatCm : Module.Flat R Cm := Module.Flat.trans R C Cm
  let L := FractionRing Cm
  letI towerCCmL : IsScalarTower C Cm L := inferInstance
  letI towerRCmL : IsScalarTower R Cm L := inferInstance
  letI towerRCL : IsScalarTower R C L := inferInstance
  have hRCm : Function.Injective (algebraMap R Cm) := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    by_contra hne
    have hregular := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := Cm)
      (mem_nonZeroDivisors_of_ne_zero hne)
    have hzero : a • (1 : Cm) = a • (0 : Cm) := by
      rw [Algebra.smul_def, ha, zero_mul, smul_zero]
    exact one_ne_zero (hregular hzero)
  have hRL : Function.Injective (algebraMap R L) := by
    rw [IsScalarTower.algebraMap_eq R Cm L]
    exact (IsFractionRing.injective Cm L).comp hRCm
  let kappa : K →ₐ[R] L :=
    IsFractionRing.liftAlgHom (g := Algebra.ofId R L) hRL
  let Phi : C ⊗[R] K →ₐ[C] L :=
    Algebra.TensorProduct.lift (Algebra.ofId C L) kappa
      (fun _ _ => Commute.all _ _)
  have hPhi : _root_.IsIntegral Cm (Phi x) := (hx.map Phi).tower_top
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hPhi
  have hPhi_c : Phi (c ⊗ₜ[R] (1 : K)) = algebraMap C L c := by
    simp [Phi, Algebra.TensorProduct.lift_tmul]
  have hmap := congrArg Phi hcx
  rw [map_mul, IsScalarTower.algebraMap_apply R C (C ⊗[R] K),
    AlgHom.commutes] at hmap
  rw [← IsScalarTower.algebraMap_apply R C L, hPhi_c] at hmap
  refine ⟨y, IsFractionRing.injective Cm L ?_⟩
  calc
    algebraMap Cm L (algebraMap C Cm c) = algebraMap C L c :=
      (IsScalarTower.algebraMap_apply C Cm L c).symm
    _ = algebraMap R L r * Phi x := hmap.symm
    _ = algebraMap Cm L (algebraMap R Cm r * y) := by
      rw [map_mul, hy, ← IsScalarTower.algebraMap_apply R Cm L]

private theorem fixed_denominator_extension [flatC : Module.Flat R C]
    (hlocal : ∀ (m : Ideal C) [maximal_m : m.IsMaximal],
      IsDomain (Localization.AtPrime m) ∧
        IsIntegrallyClosed (Localization.AtPrime m))
    {x : C ⊗[R] K} (hx : _root_.IsIntegral C x)
    {r : R} (hr : r ∈ R⁰) {c : C}
    (hcx : algebraMap R (C ⊗[R] K) r * x = c ⊗ₜ[R] (1 : K)) :
    ∃ d : C, algebraMap R C r * d = c ∧
      (Algebra.TensorProduct.includeLeft : C →ₐ[R] C ⊗[R] K) d = x := by
  let a := algebraMap R C r
  let J : Ideal C :=
    Submodule.comap (LinearMap.mulLeft C c) (Ideal.span {a})
  have hJ : J = ⊤ := by
    by_contra hne
    obtain ⟨m, hm, hJm⟩ := Ideal.exists_le_maximal J hne
    letI maximal_m : m.IsMaximal := hm
    obtain ⟨y, hy⟩ :=
      local_integral_divisibility (K := K) hlocal m hx hcx
    obtain ⟨⟨c', s⟩, rfl⟩ := IsLocalization.mk'_surjective m.primeCompl y
    rw [IsScalarTower.algebraMap_apply R C,
      IsLocalization.mul_mk'_eq_mk'_of_mul,
      IsLocalization.eq_mk'_iff_mul_eq, ← map_mul] at hy
    obtain ⟨t, ht⟩ := IsLocalization.exists_of_eq (M := m.primeCompl) hy
    have hmem : ((t : C) * (s : C)) ∈ J := by
      change c * ((t : C) * (s : C)) ∈ Ideal.span {a}
      rw [Ideal.mem_span_singleton']
      refine ⟨(t : C) * c', ?_⟩
      change (t : C) * c' * algebraMap R C r =
        c * ((t : C) * (s : C))
      linear_combination -ht
    exact (m.primeCompl.mul_mem t.2 s.2) (hJm hmem)
  have hone : (1 : C) ∈ J := hJ ▸ Submodule.mem_top
  change c * 1 ∈ Ideal.span {a} at hone
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp hone
  have hcd : algebraMap R C r * d = c := by
    simpa only [a, mul_one, mul_comm] using hd
  refine ⟨d, hcd, ?_⟩
  have hu : IsUnit (algebraMap R (C ⊗[R] K) r) := by
    rw [Algebra.TensorProduct.algebraMap_apply']
    exact (IsUnit.mk0 _ (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hr)).map
      (Algebra.TensorProduct.includeRight : K →ₐ[R] C ⊗[R] K)
  apply hu.mul_left_cancel
  calc
    algebraMap R (C ⊗[R] K) r *
        (Algebra.TensorProduct.includeLeft : C →ₐ[R] C ⊗[R] K) d =
        (algebraMap R C r * d) ⊗ₜ[R] (1 : K) := by
      rw [Algebra.TensorProduct.includeLeft_apply,
        Algebra.TensorProduct.algebraMap_apply,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    _ = c ⊗ₜ[R] (1 : K) := by rw [hcd]
    _ = algebraMap R (C ⊗[R] K) r * x := hcx.symm

private theorem integral_generic_extension [normalR : IsIntegrallyClosed R]
    [flatC : Module.Flat R C]
    (hlocal : ∀ (m : Ideal C) [maximal_m : m.IsMaximal],
      IsDomain (Localization.AtPrime m) ∧
        IsIntegrallyClosed (Localization.AtPrime m))
    {x : C ⊗[R] K} (hx : _root_.IsIntegral C x) :
    ∃ r ∈ R⁰, ∃ c d : C,
      algebraMap R (C ⊗[R] K) r * x = c ⊗ₜ[R] (1 : K) ∧
      algebraMap R C r * d = c ∧
      (Algebra.TensorProduct.includeLeft : C →ₐ[R] C ⊗[R] K) d = x := by
  obtain ⟨r, hr, c, hcx⟩ := generic_denominator x
  obtain ⟨d, hcd, hd⟩ := fixed_denominator_extension hlocal hx hr hcx
  exact ⟨r, hr, c, d, hcx, hcd, hd⟩

private theorem integral_generic_mem_range [normalR : IsIntegrallyClosed R]
    [flatC : Module.Flat R C]
    (hlocal : ∀ (m : Ideal C) [maximal_m : m.IsMaximal],
      IsDomain (Localization.AtPrime m) ∧
        IsIntegrallyClosed (Localization.AtPrime m))
    {x : C ⊗[R] K} (hx : _root_.IsIntegral C x) :
    ∃ d : C,
      (Algebra.TensorProduct.includeLeft : C →ₐ[R] C ⊗[R] K) d = x := by
  obtain ⟨r, hr, c, d, hcx, hcd, hd⟩ := integral_generic_extension hlocal hx
  exact ⟨d, hd⟩

end GenericAlgebraPort

section AffineExtension

variable {R : Type u} [ringR : CommRing R] [domainR : IsDomain R]
  [normalR : IsIntegrallyClosed R]
  {K : Type u} [fieldK : Field K] [sourceFieldAlgebra : Algebra R K]
  [fractionK : IsFractionRing R K]

private theorem smooth_maximal_local_normality
    (C : CommRingCat.{u}) [sourceAlgebra : Algebra R C]
    [smoothC : Algebra.Smooth R C]
    (m : Ideal C) [maximal_m : m.IsMaximal] :
    IsDomain (Localization.AtPrime m) ∧
      IsIntegrallyClosed (Localization.AtPrime m) := by
  let f : Spec C ⟶ Spec (CommRingCat.of R) :=
    Spec.map (CommRingCat.ofHom (algebraMap R C))
  letI smoothSpec : Smooth f := by
    apply HasRingHomProperty.Spec_iff.mpr
    exact (RingHom.smooth_algebraMap).mpr smoothC
  let eR : Γ(Spec (CommRingCat.of R), ⊤) ≃+* R :=
    (Scheme.ΓSpecIso (CommRingCat.of R)).commRingCatIsoToRingEquiv
  letI domainBaseSections : IsDomain Γ(Spec (CommRingCat.of R), ⊤) :=
    MulEquiv.isDomain R eR.toMulEquiv
  letI normalBaseSections : IsIntegrallyClosed Γ(Spec (CommRingCat.of R), ⊤) :=
    IsIntegrallyClosed.of_equiv eR.symm
  let q : PrimeSpectrum C := ⟨m, inferInstance⟩
  obtain ⟨hd, hc⟩ :=
    AlgebraicGeometry.Smooth.isDomain_and_isIntegrallyClosed_stalk f q
  letI domainStalk : IsDomain ((Spec C).presheaf.stalk q) := hd
  letI normalStalk : IsIntegrallyClosed ((Spec C).presheaf.stalk q) := hc
  let e : (Spec C).presheaf.stalk q ≃+* Localization.AtPrime m :=
    (Spec.stalkIso C q).commRingCatIsoToRingEquiv
  exact ⟨MulEquiv.isDomain _ e.symm.toMulEquiv,
    IsIntegrallyClosed.of_equiv e⟩

private theorem affine_integral_section
    (C : CommRingCat.{u}) [sourceAlgebra : Algebra R C]
    [smoothC : Algebra.Smooth R C]
    {V : Scheme.{u}} [affineV : IsAffine V]
    (q : V ⟶ Spec C) [integralQ : IsIntegralHom q]
    (tau : Spec (CommRingCat.of (C ⊗[R] K)) ⟶ V)
    (hTau : tau ≫ q = Spec.map
      (CommRingCat.ofHom
        (Algebra.TensorProduct.includeLeftRingHom : C →+* C ⊗[R] K))) :
    ∃ rho : Spec C ⟶ V, rho ≫ q = 𝟙 _ ∧
      Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeLeftRingHom : C →+* C ⊗[R] K)) ≫ rho = tau := by
  let iota : C ⟶ CommRingCat.of (C ⊗[R] K) :=
    CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom
  let psi : C ⟶ Γ(V, ⊤) := Spec.preimage (V.isoSpec.inv ≫ q)
  have hpsi : Spec.map psi = V.isoSpec.inv ≫ q := Spec.map_preimage _
  let theta : Γ(V, ⊤) ⟶ CommRingCat.of (C ⊗[R] K) :=
    Spec.preimage (tau ≫ V.isoSpec.hom)
  have htheta : Spec.map theta = tau ≫ V.isoSpec.hom := Spec.map_preimage _
  have hpsiTheta : psi ≫ theta = iota := by
    apply Spec.map_injective
    rw [Spec.map_comp, htheta, hpsi, Category.assoc,
      Iso.hom_inv_id_assoc, hTau]
  have hintegral : psi.hom.IsIntegral := by
    rw [← IsIntegralHom.SpecMap_iff, hpsi]
    infer_instance
  have hlocal : ∀ (m : Ideal C) [maximal_m : m.IsMaximal],
      IsDomain (Localization.AtPrime m) ∧
        IsIntegrallyClosed (Localization.AtPrime m) :=
    smooth_maximal_local_normality (R := R) C
  have hmem : ∀ d, ∃ c : C, c ⊗ₜ[R] (1 : K) = theta d := by
    intro d
    have hint : _root_.IsIntegral C (theta d) := by
      obtain ⟨P, hP, he⟩ := hintegral d
      refine ⟨P, hP, ?_⟩
      have hpoly := congrArg theta.hom he
      rw [map_zero, Polynomial.hom_eval₂] at hpoly
      rw [← hpoly, ← CommRingCat.hom_comp, hpsiTheta]
      rfl
    obtain ⟨c, hc⟩ := integral_generic_mem_range hlocal hint
    exact ⟨c, hc⟩
  let incl : C →+* C ⊗[R] K := Algebra.TensorProduct.includeLeftRingHom
  have hincl : Function.Injective incl := generic_includeLeft_injective
  let e : C ≃+* incl.range := RingEquiv.ofBijective incl.rangeRestrict
    ⟨fun a b h => hincl (congrArg Subtype.val h), incl.rangeRestrict_surjective⟩
  let thetaRange : Γ(V, ⊤) →+* incl.range :=
    theta.hom.codRestrict incl.range (fun d => by
      obtain ⟨c, hc⟩ := hmem d
      exact ⟨c, hc⟩)
  let chi : Γ(V, ⊤) →+* C := e.symm.toRingHom.comp thetaRange
  have hchi : ∀ d, incl (chi d) = theta d :=
    fun d => congrArg Subtype.val (e.apply_symm_apply (thetaRange d))
  have hchiPsi : psi ≫ CommRingCat.ofHom chi = 𝟙 C := by
    ext c
    apply hincl
    change incl (chi (psi c)) = incl c
    rw [hchi]
    exact congrArg (fun g => g.hom c) hpsiTheta
  have hchiTheta : CommRingCat.ofHom chi ≫ iota = theta := by
    ext d
    exact hchi d
  letI graphAlgebra : Algebra C Γ(V, ⊤) := psi.hom.toAlgebra
  let chiAlg : Γ(V, ⊤) →ₐ[C] C :=
    { chi with
      commutes' := fun c => by
        change chi (psi c) = c
        exact congrArg (fun g => g.hom c) hchiPsi }
  have hchiPsiAlg : psi ≫ CommRingCat.ofHom chiAlg.toRingHom = 𝟙 C := hchiPsi
  have hchiThetaAlg : CommRingCat.ofHom chiAlg.toRingHom ≫ iota = theta := hchiTheta
  refine ⟨Spec.map (CommRingCat.ofHom chiAlg.toRingHom) ≫ V.isoSpec.inv, ?_, ?_⟩
  · rw [Category.assoc, ← hpsi, ← Spec.map_comp, hchiPsiAlg, Spec.map_id]
  · change Spec.map iota ≫ _ = tau
    rw [← Category.assoc, ← Spec.map_comp, hchiThetaAlg, htheta,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]

private theorem affine_chart_extension
    {V E Y : Scheme.{u}} (f : V ⟶ Spec (CommRingCat.of R))
    (p : E ⟶ V) [integralP : IsIntegralHom p]
    (gY : Y ⟶ V) (cY : Y ⟶ Spec (CommRingCat.of K))
    (hY : IsPullback gY cY f (Spec.map (CommRingCat.ofHom (algebraMap R K))))
    (sigma : Y ⟶ E) (hSigma : sigma ≫ p = gY)
    (C : CommRingCat.{u}) [sourceAlgebra : Algebra R C]
    [smoothC : Algebra.Smooth R C]
    (u : Spec C ⟶ V)
    (hu : u ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R C))) :
    ∃ t : Spec C ⟶ E, t ≫ p = u ∧
      ∀ {T : Scheme.{u}} (alpha : T ⟶ Y) (beta : T ⟶ Spec C),
        alpha ≫ gY = beta ≫ u → beta ≫ t = alpha ≫ sigma := by
  let b := Spec.map (CommRingCat.ofHom
    (Algebra.TensorProduct.includeLeftRingHom : C →+* C ⊗[R] K))
  let c := Spec.map (CommRingCat.ofHom
    ((Algebra.TensorProduct.includeRight (R := R) (A := C) (B := K)).toRingHom))
  have hTensor := isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_tensorProduct R C K)
  have hSq : IsPullback c b
      (Spec.map (CommRingCat.ofHom (algebraMap R K))) (u ≫ f) := by
    rw [hu]
    exact hTensor.flip
  obtain ⟨a, hP⟩ : ∃ a, IsPullback a b gY u :=
    ⟨_, IsPullback.of_right' hSq hY.flip⟩
  letI affinePullback : IsAffine (pullback p u) :=
    isAffine_of_isAffineHom (pullback.snd p u)
  obtain ⟨rho, hRhoSection, hRhoGeneric⟩ := affine_integral_section (K := K) C
    (pullback.snd p u)
    (pullback.lift (a ≫ sigma) b (by rw [Category.assoc, hSigma, hP.w]))
    (pullback.lift_snd _ _ _)
  refine ⟨rho ≫ pullback.fst p u, ?_, ?_⟩
  · rw [Category.assoc, pullback.condition, ← Category.assoc,
      hRhoSection, Category.id_comp]
  · intro T alpha beta hAlphaBeta
    calc
      beta ≫ rho ≫ pullback.fst p u =
          hP.lift alpha beta hAlphaBeta ≫ (b ≫ rho) ≫ pullback.fst p u := by
        simp only [← Category.assoc, hP.lift_snd]
      _ = alpha ≫ sigma := by
        rw [hRhoGeneric, pullback.lift_fst, ← Category.assoc, hP.lift_fst]

private theorem affine_generic_section
    {V E Y : Scheme.{u}} [affineV : IsAffine V]
    (f : V ⟶ Spec (CommRingCat.of R)) [smoothF : Smooth f]
    (p : E ⟶ V) [integralP : IsIntegralHom p]
    (gY : Y ⟶ V) (cY : Y ⟶ Spec (CommRingCat.of K))
    (hY : IsPullback gY cY f (Spec.map (CommRingCat.ofHom (algebraMap R K))))
    (sigma : Y ⟶ E) (hSigma : sigma ≫ p = gY) :
    ∃ s : V ⟶ E, s ≫ p = 𝟙 V ∧ gY ≫ s = sigma := by
  let C := Γ(V, ⊤)
  letI sourceAlgebra : Algebra R C :=
    (Spec.preimage (V.isoSpec.inv ≫ f)).hom.toAlgebra
  have hphi : CommRingCat.ofHom (algebraMap R C) =
      Spec.preimage (V.isoSpec.inv ≫ f) := rfl
  letI smoothC : Algebra.Smooth R C := by
    rw [← RingHom.smooth_algebraMap]
    have hSpec : Smooth (Spec.map (CommRingCat.ofHom (algebraMap R C))) := by
      rw [hphi, Spec.map_preimage]
      infer_instance
    exact HasRingHomProperty.Spec_iff.mp hSpec
  obtain ⟨t, ht, hExt⟩ := affine_chart_extension f p gY cY hY sigma hSigma
    C V.isoSpec.inv (by rw [hphi, Spec.map_preimage])
  refine ⟨V.isoSpec.hom ≫ t, ?_, ?_⟩
  · rw [Category.assoc, ht, Iso.hom_inv_id]
  · simpa only [Category.assoc, Category.id_comp] using
      hExt (𝟙 Y) (gY ≫ V.isoSpec.hom) (by simp)

end AffineExtension

private theorem graph_extension_on_affine_open
    (X : Scheme.{u}) [integralX : IsIntegral X]
    (hnormal : ∀ x : X, IsDomain (X.presheaf.stalk x) ∧
      IsIntegrallyClosed (X.presheaf.stalk x))
    (A : Over X) [finiteA : IsFinite A.hom] [etaleA : Etale A.hom]
    {E : Scheme.{u}} (p : E ⟶ A.left) [finiteP : IsFinite p]
    (tau : pullback A.hom (X.fromSpecStalk (genericPoint X)) ⟶ E)
    (hTau : tau ≫ p = pullback.fst A.hom (X.fromSpecStalk (genericPoint X)))
    (U : X.Opens) (hU : IsAffineOpen U) [nonemptyU : Nonempty U] :
    ∃ t : pullback A.hom U.ι ⟶ E,
      t ≫ p = pullback.fst A.hom U.ι ∧
      ∀ {T : Scheme.{u}}
        (alpha : T ⟶ pullback A.hom (X.fromSpecStalk (genericPoint X)))
        (beta : T ⟶ pullback A.hom U.ι),
        alpha ≫ pullback.fst A.hom (X.fromSpecStalk (genericPoint X)) =
          beta ≫ pullback.fst A.hom U.ι →
        beta ≫ t = alpha ≫ tau := by
  let R := Γ(X, U)
  let K := X.functionField
  letI normalR : IsIntegrallyClosed R :=
    normal_stalks_sections_closed (fun x => (hnormal x).2) U
  letI fractionK : IsFractionRing R K :=
    functionField_isFractionRing_of_isAffineOpen X U hU
  let j := X.fromSpecStalk (genericPoint X)
  let jR : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R) :=
    Spec.map (CommRingCat.ofHom (algebraMap R K))
  let u : Spec (CommRingCat.of R) ⟶ X := hU.fromSpec
  letI openU : IsOpenImmersion u := by dsimp [u]; infer_instance
  have hEta : genericPoint X ∈ U :=
    ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr (by simpa using nonemptyU)
  let jU := U.fromSpecStalkOfMem (genericPoint X) hEta
  have hGenericChart : jU ≫ U.toSpecΓ = jR := by
    change jU ≫ U.toSpecΓ = Spec.map (X.germToFunctionField U)
    exact Scheme.Opens.fromSpecStalkOfMem_toSpecΓ U (genericPoint X) hEta
  have hBase : jR ≫ u = j := by
    rw [← hGenericChart, Category.assoc, IsAffineOpen.toSpecΓ_fromSpec,
      Scheme.Opens.fromSpecStalkOfMem_ι]
  let V := pullback A.hom U.ι
  let v : V ⟶ A.left := pullback.fst A.hom U.ι
  let f : V ⟶ Spec (CommRingCat.of R) :=
    pullback.snd A.hom U.ι ≫ hU.isoSpec.hom
  letI affineU : IsAffine U.toScheme := hU
  letI affineV : IsAffine V := isAffine_of_isAffineHom (pullback.snd A.hom U.ι)
  letI smoothF : Smooth f := by dsimp [f]; infer_instance
  have hVBase : v ≫ A.hom = f ≫ u := by
    change pullback.fst A.hom U.ι ≫ A.hom =
      (pullback.snd A.hom U.ι ≫ hU.isoSpec.hom) ≫
        (hU.isoSpec.inv ≫ U.ι)
    simpa only [Category.assoc, Iso.hom_inv_id_assoc] using
      (pullback.condition (f := A.hom) (g := U.ι))
  let YU := pullback f jR
  let qY : YU ⟶ V := pullback.fst f jR
  let cY : YU ⟶ Spec (CommRingCat.of K) := pullback.snd f jR
  let alphaU : YU ⟶ pullback A.hom j :=
    pullback.lift (qY ≫ v) cY (by
      calc
        (qY ≫ v) ≫ A.hom = qY ≫ (f ≫ u) := by
          rw [Category.assoc, hVBase]
        _ = (cY ≫ jR) ≫ u := by
          rw [← Category.assoc, pullback.condition]
        _ = cY ≫ j := by rw [Category.assoc, hBase])
  let EU := pullback p v
  let sigmaU : YU ⟶ EU :=
    pullback.lift (alphaU ≫ tau) qY (by
      rw [Category.assoc, hTau]
      exact pullback.lift_fst _ _ _)
  obtain ⟨s, hSection, hGeneric⟩ := affine_generic_section (R := R) (K := K)
    f (pullback.snd p v) qY cY (IsPullback.of_hasPullback f jR)
    sigmaU (pullback.lift_snd _ _ _)
  refine ⟨s ≫ pullback.fst p v, ?_, ?_⟩
  · rw [Category.assoc, pullback.condition, ← Category.assoc,
      hSection, Category.id_comp]
  · intro T alpha beta hAlphaBeta
    have hBaseT : beta ≫ f = (alpha ≫ pullback.snd A.hom j) ≫ jR := by
      apply (cancel_mono u).mp
      calc
        (beta ≫ f) ≫ u = (beta ≫ v) ≫ A.hom := by
          simp only [Category.assoc, hVBase]
        _ = (alpha ≫ pullback.fst A.hom j) ≫ A.hom :=
          congrArg (fun z => z ≫ A.hom) hAlphaBeta.symm
        _ = (alpha ≫ pullback.snd A.hom j) ≫ j := by
          simp only [Category.assoc, pullback.condition]
        _ = ((alpha ≫ pullback.snd A.hom j) ≫ jR) ≫ u := by
          simp only [Category.assoc, hBase]
    let delta : T ⟶ YU :=
      pullback.lift beta (alpha ≫ pullback.snd A.hom j) hBaseT
    have hDelta : delta ≫ alphaU = alpha := by
      apply pullback.hom_ext
      · calc
          (delta ≫ alphaU) ≫ pullback.fst A.hom j =
              delta ≫ (qY ≫ v) := by
            rw [Category.assoc, pullback.lift_fst]
          _ = beta ≫ v := by
            rw [← Category.assoc, pullback.lift_fst]
          _ = alpha ≫ pullback.fst A.hom j := hAlphaBeta.symm
      · calc
          (delta ≫ alphaU) ≫ pullback.snd A.hom j = delta ≫ cY := by
            rw [Category.assoc, pullback.lift_snd]
          _ = alpha ≫ pullback.snd A.hom j := pullback.lift_snd _ _ _
    calc
      beta ≫ s ≫ pullback.fst p v =
          delta ≫ (qY ≫ s) ≫ pullback.fst p v := by
        simp only [delta, qY, ← Category.assoc, pullback.lift_fst]
      _ = delta ≫ sigmaU ≫ pullback.fst p v := by rw [hGeneric]
      _ = delta ≫ alphaU ≫ tau := by
        simp only [Category.assoc, sigmaU, pullback.lift_fst]
      _ = alpha ≫ tau := by rw [← Category.assoc, hDelta]

private theorem graph_extension_unique
    (X : Scheme.{u}) [integralX : IsIntegral X]
    (A : Over X) {E W : Scheme.{u}} (p : E ⟶ A.left)
    [separatedE : IsSeparated (p ≫ A.hom)]
    (w : W ⟶ A.left) [flatW : Flat (w ≫ A.hom)]
    (tau : pullback A.hom (X.fromSpecStalk (genericPoint X)) ⟶ E)
    {t t' : W ⟶ E} (ht : t ≫ p = w) (ht' : t' ≫ p = w)
    (hExt : ∀ {T : Scheme.{u}}
      (alpha : T ⟶ pullback A.hom (X.fromSpecStalk (genericPoint X)))
      (beta : T ⟶ W),
      alpha ≫ pullback.fst A.hom (X.fromSpecStalk (genericPoint X)) = beta ≫ w →
      beta ≫ t = alpha ≫ tau)
    (hExt' : ∀ {T : Scheme.{u}}
      (alpha : T ⟶ pullback A.hom (X.fromSpecStalk (genericPoint X)))
      (beta : T ⟶ W),
      alpha ≫ pullback.fst A.hom (X.fromSpecStalk (genericPoint X)) = beta ≫ w →
      beta ≫ t' = alpha ≫ tau) : t = t' := by
  let j := X.fromSpecStalk (genericPoint X)
  let q := pullback.fst (w ≫ A.hom) j
  let alpha : pullback (w ≫ A.hom) j ⟶ pullback A.hom j :=
    pullback.lift (q ≫ w) (pullback.snd (w ≫ A.hom) j)
      (by rw [Category.assoc, pullback.condition])
  have hAlpha : alpha ≫ pullback.fst A.hom j = q ≫ w :=
    pullback.lift_fst _ _ _
  have hq : q ≫ t = q ≫ t' :=
    (hExt alpha q hAlpha).trans (hExt' alpha q hAlpha).symm
  let D : Over X := Over.mk (w ≫ A.hom)
  let F : Over X := Over.mk (p ≫ A.hom)
  let a : D ⟶ F := Over.homMk t (by
    change t ≫ p ≫ A.hom = w ≫ A.hom
    rw [← Category.assoc, ht])
  let b : D ⟶ F := Over.homMk t' (by
    change t' ≫ p ≫ A.hom = w ≫ A.hom
    rw [← Category.assoc, ht'])
  haveI flatD : Flat D.hom := inferInstanceAs (Flat (w ≫ A.hom))
  haveI separatedF : IsSeparated F.hom := inferInstanceAs (IsSeparated (p ≫ A.hom))
  have hab : a = b := generic_restriction_injective X D F (by
    ext1
    change pullback.lift (q ≫ t) (pullback.snd (w ≫ A.hom) j) _ =
      pullback.lift (q ≫ t') (pullback.snd (w ≫ A.hom) j) _
    apply pullback.hom_ext
    · erw [pullback.lift_fst, pullback.lift_fst]
      exact hq
    · erw [pullback.lift_snd, pullback.lift_snd])
  exact congrArg (fun z : D ⟶ F => z.left) hab

private theorem global_generic_graph_extension
    (X : Scheme.{u}) [integralX : IsIntegral X]
    (hnormal : ∀ x : X, IsDomain (X.presheaf.stalk x) ∧
      IsIntegrallyClosed (X.presheaf.stalk x))
    (A : Over X) [finiteA : IsFinite A.hom] [etaleA : Etale A.hom]
    {E : Scheme.{u}} (p : E ⟶ A.left) [finiteP : IsFinite p]
    (tau : pullback A.hom (X.fromSpecStalk (genericPoint X)) ⟶ E)
    (hTau : tau ≫ p = pullback.fst A.hom (X.fromSpecStalk (genericPoint X))) :
    ∃ s : A.left ⟶ E, s ≫ p = 𝟙 A.left ∧
      pullback.fst A.hom (X.fromSpecStalk (genericPoint X)) ≫ s = tau := by
  let I := {U : X.Opens // IsAffineOpen U ∧ Nonempty U}
  let opens : I → X.Opens := fun i => i.1
  have hCover : IsOpenCover opens := by
    change (⨆ i, opens i) = ⊤
    apply top_unique
    intro x hx
    obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
    exact Opens.mem_iSup.mpr ⟨⟨U, hU, ⟨⟨x, hxU⟩⟩⟩, hxU⟩
  let baseCover := X.openCoverOfIsOpenCover opens hCover
  let cover := baseCover.pullback₁ A.hom
  let qA := pullback.fst A.hom (X.fromSpecStalk (genericPoint X))
  letI separatedE : IsSeparated (p ≫ A.hom) := inferInstance
  have key : ∀ i : I, ∃ t : cover.X i ⟶ E, t ≫ p = cover.f i ∧
      ∀ {T : Scheme.{u}}
        (alpha : T ⟶ pullback A.hom (X.fromSpecStalk (genericPoint X)))
        (beta : T ⟶ cover.X i),
        alpha ≫ qA = beta ≫ cover.f i → beta ≫ t = alpha ≫ tau := by
    intro i
    letI nonemptyU : Nonempty i.1 := i.2.2
    exact graph_extension_on_affine_open X hnormal A p tau hTau i.1 i.2.1
  choose t ht hExt using key
  have hGlue : ∀ i k, pullback.fst (cover.f i) (cover.f k) ≫ t i =
      pullback.snd (cover.f i) (cover.f k) ≫ t k := by
    intro i k
    let w := pullback.fst (cover.f i) (cover.f k) ≫ cover.f i
    letI flatW : Flat (w ≫ A.hom) := by dsimp [w]; infer_instance
    refine graph_extension_unique X A p w tau
      (by rw [Category.assoc, ht i]) ?_ ?_ ?_
    · rw [Category.assoc, ht k, ← pullback.condition]
    · intro T alpha beta hAlphaBeta
      rw [← Category.assoc]
      exact hExt i alpha (beta ≫ pullback.fst (cover.f i) (cover.f k))
        (by rw [Category.assoc]; exact hAlphaBeta)
    · intro T alpha beta hAlphaBeta
      rw [← Category.assoc]
      exact hExt k alpha (beta ≫ pullback.snd (cover.f i) (cover.f k))
        (by rw [Category.assoc, ← pullback.condition]; exact hAlphaBeta)
  refine ⟨Scheme.Cover.glueMorphisms cover t hGlue, ?_, ?_⟩
  · apply cover.hom_ext
    intro i
    calc cover.f i ≫ Scheme.Cover.glueMorphisms cover t hGlue ≫ p
        = (cover.f i ≫ Scheme.Cover.glueMorphisms cover t hGlue) ≫ p := (Category.assoc _ _ _).symm
      _ = t i ≫ p := congrArg (· ≫ p) (Scheme.Cover.ι_glueMorphisms cover t hGlue i)
      _ = cover.f i ≫ 𝟙 A.left := by rw [ht i, Category.comp_id]
  · apply Scheme.Cover.hom_ext (cover.pullback₁ qA)
    intro i
    change pullback.fst qA (cover.f i) ≫ qA ≫ _ =
      pullback.fst qA (cover.f i) ≫ tau
    rw [pullback.condition_assoc, Scheme.Cover.ι_glueMorphisms cover t hGlue i]
    exact hExt i _ _ pullback.condition

private theorem generic_restriction_surjective
    (X : Scheme.{u}) [hX : IsIntegral X]
    (hnormal : ∀ x : X, IsDomain (X.presheaf.stalk x) ∧
      IsIntegrallyClosed (X.presheaf.stalk x))
    (A B : Over X) [hAfin : IsFinite A.hom] [hAet : Etale A.hom]
    [hBfin : IsFinite B.hom] [hBet : Etale B.hom] :
    Function.Surjective
      (fun h : A ⟶ B =>
        (Over.pullback (X.fromSpecStalk (genericPoint X))).map h) := by
  intro h
  let j := X.fromSpecStalk (genericPoint X)
  let E := pullback B.hom A.hom
  let p : E ⟶ A.left := pullback.snd B.hom A.hom
  let tau : pullback A.hom j ⟶ E := generic_graph_lift A B h
  have hTau : tau ≫ p = pullback.fst A.hom j :=
    (generic_graph_lift_projections A B h).2
  letI finiteGraph : IsFinite p := inferInstance
  obtain ⟨s, hSection, hGeneric⟩ :=
    global_generic_graph_extension X hnormal A p tau hTau
  let g : A.left ⟶ B.left := s ≫ pullback.fst B.hom A.hom
  have hg : g ≫ B.hom = A.hom := by
    rw [Category.assoc, pullback.condition, ← Category.assoc,
      hSection, Category.id_comp]
  let result : A ⟶ B := Over.homMk g hg
  refine ⟨result, ?_⟩
  ext1
  change pullback.lift (pullback.fst A.hom j ≫ g) (pullback.snd A.hom j) _ = h.left
  apply pullback.hom_ext
  · erw [pullback.lift_fst]
    change pullback.fst A.hom j ≫ (s ≫ pullback.fst B.hom A.hom) =
      h.left ≫ pullback.fst B.hom j
    rw [← Category.assoc, hGeneric]
    exact (generic_graph_lift_projections A B h).1
  · erw [pullback.lift_snd]
    exact (Over.w h).symm

/-- Finite étale covers of a normal integral scheme are determined at the generic point -/
theorem _root_.solution
    (X : Scheme.{u}) [hX : IsIntegral X]
    (hnormal : ∀ x : X, IsDomain (X.presheaf.stalk x) ∧
      IsIntegrallyClosed (X.presheaf.stalk x))
    (A B : Over X) [hAfin : IsFinite A.hom] [hAet : Etale A.hom]
    [hBfin : IsFinite B.hom] [hBet : Etale B.hom] :
    Function.Bijective
      (fun h : A ⟶ B =>
        (Over.pullback (X.fromSpecStalk (genericPoint X))).map h) := by
  exact ⟨generic_restriction_injective X A B,
    generic_restriction_surjective X hnormal A B⟩

end AlgebraicGeometry
end

end
