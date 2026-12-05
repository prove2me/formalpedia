-- Prove2me | solution 1 for WeilConjectures.Etale.relStep_stalk_eq_zero_strictHenselization
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T02:33:15.612911+00:00
-- url     : https://prove2.me/submissions/7e61809c-9a4c-4177-b8b7-1042398805f5

import Mathlib
import Definitions.hex_d6.hex_14.Def_WeilConjectures_PoincareDuality_AcycLocalMain
import Theorems.hex_af.hex_9f.Thm_WeilConjectures_Etale_HenselNoeth_isNoetherianRing_OSh
import Theorems.hex_49.hex_4e.Thm_WeilConjectures_Etale_algPt_comp_spec_preimage_algebraic
import Theorems.hex_95.hex_02.Thm_WeilConjectures_Etale_bc_stage_squares
import Theorems.hex_bf.hex_9b.Thm_WeilConjectures_Etale_exists_etNbhd_kills_fibre_cohomology
import Theorems.hex_00.hex_13.Thm_WeilConjectures_Etale_exists_etale_affineLine_bcW0
import Theorems.hex_46.hex_4e.Thm_WeilConjectures_Etale_exists_point_closed_affineLine
import Theorems.hex_74.hex_d6.Thm_WeilConjectures_Etale_exists_stage_etale_nbhd
import Theorems.hex_07.hex_23.Thm_WeilConjectures_Etale_hs_of_comp_stage
import Theorems.hex_3c.hex_52.Thm_WeilConjectures_Etale_isAlgOver_baseK_algPt
import Theorems.hex_b8.hex_f0.Thm_WeilConjectures_Etale_isPullback_iterated
import Theorems.hex_e0.hex_68.Thm_WeilConjectures_Etale_oSh_residueField_algebraic
import Theorems.hex_3b.hex_58.Thm_WeilConjectures_Etale_relStep_stage_stalk_eq_zero
import Theorems.hex_c5.hex_2d.Thm_WeilConjectures_Etale_relStep_stalk_strictHenselization_of_stage
import Theorems.hex_8e.hex_e7.Thm_WeilConjectures_Etale_rsl_stage_facts

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.relStep_stalk_eq_zero_strictHenselization`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality.AcycLocal

open WeilConjectures.Etale

attribute [local instance] WeilConjectures.PoincareDuality.AcycLocal.finite_Lam

section KeyLemma

variable (ℓ : ℕ) [Fact ℓ.Prime] (ν : ℕ) {A : Type} [CommRing A]
  [HenselianLocalRing A] [IsSepClosed (IsLocalRing.ResidueField A)] [IsNoetherianRing A]
  (hA : HasFiniteTypeModel A) (hℓ : IsUnit (ℓ : A))
  {K : Type} [Field K] [IsSepClosed K] (t : Spec (.of K) ⟶ Spec (.of A))
  {Ω : Type} [Field Ω] [IsSepClosed Ω] (a : Spec (.of Ω) ⟶ Spec (.of (Polynomial A)))
  (ha₁ : IsClosed ({a default} : Set (Spec (.of (Polynomial A)))))
  (ha₂ : (a ≫ piA1 A) default = IsLocalRing.closedPoint A)
  (hK : IsAlgOver (baseK t).hom)

include hA hℓ ha₁ ha₂ hK

end KeyLemma

section Assembly

variable {A : Type} [CommRing A] {K : Type} [Field K] (t : Spec (.of K) ⟶ Spec (.of A))
  {X : Scheme.{0}} (c : X ⟶ Spec (.of (Polynomial A))) [AlgebraicGeometry.Etale c]
  {Ω : Type} [Field Ω] (a : Spec (.of Ω) ⟶ X) (Λ : Ab.{1})

variable (f : X ⟶ Spec (.of A))

lemma fibMapComp_fac {U U'' : Scheme.{0}} (h' : U'' ⟶ U) (u : U ⟶ X) :
    fibMapComp t f h' u ≫ fibMap t f u = fibMap t f (h' ≫ u) := by
  apply pullback.hom_ext
  · simp only [fibMapComp, fibMap, pullback.map, Category.assoc]
    erw [pullback.lift_fst, pullback.lift_fst_assoc, pullback.lift_fst]
    simp
  · simp only [fibMapComp, fibMap, pullback.map, Category.assoc]
    erw [pullback.lift_snd, pullback.lift_snd, pullback.lift_snd]

end Assembly

section E2

variable (ℓ : ℕ) [Fact ℓ.Prime] (ν : ℕ) {A : Type} [CommRing A]
  [HenselianLocalRing A] [IsSepClosed (IsLocalRing.ResidueField A)] [IsNoetherianRing A]
  (hA : HasFiniteTypeModel A) (hℓ : IsUnit (ℓ : A))
  {K : Type} [Field K] [IsSepClosed K] (t : Spec (.of K) ⟶ Spec (.of A))
  {X : Scheme.{0}} (c : X ⟶ Spec (.of (Polynomial A))) [AlgebraicGeometry.Etale c]
  [QuasiCompact c] [QuasiSeparated c]
  {Ω : Type} [Field Ω] [IsSepClosed Ω] (a : Spec (.of Ω) ⟶ X)
  (ha₁ : IsClosed ({(a ≫ c) default} : Set (Spec (.of (Polynomial A)))))
  (ha₂ : (a ≫ c ≫ piA1 A) default = IsLocalRing.closedPoint A)
  (hK : IsAlgOver (baseK t).hom)

include hA hℓ ha₁ ha₂ hK

end E2

end WeilConjectures.PoincareDuality.AcycLocal
end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.FundSucc
open WeilConjectures.P1Proper.ElemFib
open WeilConjectures.PoincareDuality.AcycLocal (piA1)

namespace WeilConjectures.Etale.RSSLt

theorem lift_comp_iso {PO Pl W₀ T SO Sl : Scheme.{0}} {f : W₀ ⟶ T} {gO : SO ⟶ T}
    {gl : Sl ⟶ T} {v : SO ⟶ Sl} {fstO : PO ⟶ W₀} {πO : PO ⟶ SO}
    {fstl : Pl ⟶ W₀} {πl : Pl ⟶ Sl} (HO : IsPullback fstO πO f gO) (Hl : IsPullback fstl πl f gl)
    (w : PO ⟶ Pl) (h1 : w ≫ fstl = fstO) (h2 : w ≫ πl = πO ≫ v)
    (k : pullback f gO ⟶ pullback f gl) (hk1 : k ≫ pullback.fst f gl = pullback.fst f gO)
    (hk2 : k ≫ pullback.snd f gl = pullback.snd f gO ≫ v) :
    k ≫ Hl.isoPullback.inv = HO.isoPullback.inv ≫ w := by
  rw [← cancel_mono Hl.isoPullback.hom, Category.assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]
  apply pullback.hom_ext
  · rw [hk1, Category.assoc, Category.assoc, Hl.isoPullback_hom_fst, h1, HO.isoPullback_inv_fst]
  · rw [hk2, Category.assoc, Category.assoc, Hl.isoPullback_hom_snd, h2,
      HO.isoPullback_inv_snd_assoc]

theorem refine_fib {A K : Type} [CommRing A] [Field K] (t : Spec (.of K) ⟶ Spec (.of A))
    {X U U'' : Scheme.{0}} (f : X ⟶ Spec (.of A)) (h' : U'' ⟶ U) (u : U ⟶ X) (M : Ab.{1}) (v : ℕ)
    (H : ∀ y, pullbackH (WeilConjectures.PoincareDuality.AcycLocal.fibMap t f u) M v y = 0) :
    ∀ y, pullbackH (WeilConjectures.PoincareDuality.AcycLocal.fibMap t f (h' ≫ u)) M v y = 0 := by
  intro y
  rw [← WeilConjectures.PoincareDuality.AcycLocal.fibMapComp_fac t f h' u, pullbackH_comp, H, map_zero]

theorem comp_point {X Y Z U : Scheme.{0}} (h : U ⟶ X) (n : X ⟶ Y) (p : Y ⟶ Z) (z' : U) (x₀ : X)
    (y : Y) (hz : h z' = x₀) (hn : n x₀ = y) : ((h ≫ n) ≫ p) z' = p y := by
  simp only [Scheme.Hom.comp_apply, hz, hn]

open WeilConjectures.Etale.ShStalk in

theorem phi_etale' {B : Type} [CommRing B] {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (s : Spec (.of Ω) ⟶ Spec (.of B)) (i : I₀ s) : (RSL.phi s i).Etale := by
  have hV : AlgebraicGeometry.Etale ((J₀ s).obj i).1.hom := ((J₀ s).obj i).1.prop
  have hA : IsAffine ((𝟭 Scheme).obj ((J₀ s).obj i).1.left) := ((WeilConjectures.Etale.ShStalk.incl s).obj i).2
  have hB : IsAffine ((Functor.fromPUnit (Spec (CommRingCat.of B))).obj ((J₀ s).obj i).1.right) :=
    inferInstanceAs (IsAffine (Spec (CommRingCat.of B)))
  have h := HasRingHomProperty.appTop (P := @AlgebraicGeometry.Etale) ((J₀ s).obj i).1.hom hV
  rw [RSL.phi, CommRingCat.hom_comp]
  exact RingHom.Etale.stableUnderComposition _ _
    (RingHom.Etale.of_bijective
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of B)).inv)) h

end WeilConjectures.Etale.RSSLt

open WeilConjectures.Etale.RSSLt WeilConjectures.PoincareDuality.AcycLocal in

open WeilConjectures WeilConjectures.Etale in

/-- Vanishing at every geometric point of the strict henselization, after shrinking -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime]
    (K : Type) [Field K] [PerfectField K] {B : Type} [CommRing B] [Algebra K B]
    [Algebra.FiniteType K B] (hℓ : IsUnit (ℓ : B)) (D : ElemFibData B) {W : Scheme.{0}}
    (e : W ⟶ D.X) [IsOpenImmersion e] [IsAffine W] (u : W ⟶ Spec (.of (Polynomial B)))
    [AlgebraicGeometry.Etale u] (hu : e ≫ D.f = u ≫ piA1 B) {W₀ : Scheme.{0}} (j₀ : W₀ ⟶ W)
    [AlgebraicGeometry.Etale j₀] [IsAffine W₀] (w₀ : W₀) (hw₀ : IsClosed ({w₀} : Set W₀))
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Spec (.of B))
    (hws : (j₀ ≫ e ≫ D.f) w₀ = s default) (ν : ℕ) (x : Spec (OSh s)) :
    ∃ (U₂ : Scheme.{0}) (j₂ : U₂ ⟶ bcW₀ D e j₀ (algebraMap B (OSh s))) (_ : AlgebraicGeometry.Etale j₂)
      (u₂ : U₂), IsAffine U₂ ∧ pullback.fst j₀ _ (j₂ u₂) = w₀ ∧
      ∀ q, q ≠ 2 → (Scheme.pointSmallEtale (geomPt _ x)).sheafFiber.map
        ((bcHigher D e (algebraMap B (OSh s)) q).map
          (shriekGenMap ℓ (bcJ₀ D e j₀ (algebraMap B (OSh s))) j₂ ν)) = 0 := by
  classical

  let O := OSh s
  let φO : B →+* O := algebraMap B O
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing K B
  have : IsNoetherianRing O := HenselNoeth.isNoetherianRing_OSh s
  have hφS : Spec.map (CommRingCat.ofHom φO) = ShStalk.tc s := by
    change Spec.map (CommRingCat.ofHom (Spec.preimage (ShStalk.tc s)).hom) = _
    rw [CommRingCat.ofHom_hom, Spec.map_preimage]

  obtain ⟨cA, hcet, hcA⟩ := WeilConjectures.Etale.exists_etale_affineLine_bcW0 D e u hu j₀ φO
  have HO := WeilConjectures.Etale.isPullback_iterated j₀ e D.f (Spec.map (CommRingCat.ofHom φO))
  have hm : (j₀ ≫ e ≫ D.f) w₀ = Spec.map (CommRingCat.ofHom φO) (IsLocalRing.closedPoint O) := by
    rw [hφS, ← WeilConjectures.HigherDirectImage.Sp.cPt_default, ← Scheme.Hom.comp_apply,
      WeilConjectures.HigherDirectImage.Sp.cPt_tc]
    exact hws
  have hPf : IsProper D.f := by rw [← D.fac]; infer_instance
  obtain ⟨z, hz1, hz2, hz3⟩ := WeilConjectures.Etale.exists_point_closed_affineLine φO
    (j₀ ≫ e ≫ D.f) _ (bcPi D e j₀ φO) HO cA hcA w₀ hw₀ hm
  let a := geomPt (bcW₀ D e j₀ φO) z
  have ha : a default = z := geomPt_default _ z

  let t := algPt (Spec (.of O)) x
  have hA : HasFiniteTypeModel O := by
    have : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K B))) := by
      rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
      exact RingHom.finiteType_algebraMap.mpr inferInstance
    exact ⟨Spec (.of B), K, inferInstance, inferInstance, Spec.map (CommRingCat.ofHom (algebraMap K B)),
      inferInstance, Ω, inferInstance, inferInstance, s, ⟨RingEquiv.refl _⟩⟩
  have hℓO : IsUnit (ℓ : O) := by
    have := hℓ.map φO
    rwa [map_natCast] at this
  have ha₁ : IsClosed ({(a ≫ cA) default} : Set (Spec (.of (Polynomial O)))) := by
    rw [Scheme.Hom.comp_apply, ha]; exact hz3
  have ha₂ : (a ≫ cA ≫ piA1 O) default = IsLocalRing.closedPoint O := by
    rw [hcA, Scheme.Hom.comp_apply, ha]; exact hz2
  have : IsAffineHom (pullback.fst D.f (Spec.map (CommRingCat.ofHom φO))) :=
    MorphismProperty.pullback_fst _ _ inferInstance
  have : IsAffineHom (pullback.fst e (pullback.fst D.f (Spec.map (CommRingCat.ofHom φO)))) :=
    MorphismProperty.pullback_fst _ _ inferInstance
  have : IsAffineHom (pullback.fst j₀ (pullback.fst e (pullback.fst D.f
      (Spec.map (CommRingCat.ofHom φO))))) := MorphismProperty.pullback_fst _ _ inferInstance
  have : IsAffine (bcW₀ D e j₀ φO) := isAffine_of_isAffineHom
    (pullback.fst j₀ (pullback.fst e (pullback.fst D.f (Spec.map (CommRingCat.ofHom φO)))))
  obtain ⟨N, hN, -⟩ := WeilConjectures.Etale.exists_etNbhd_kills_fibre_cohomology ℓ ν hA hℓO t cA a ha₁
    ha₂ (WeilConjectures.Etale.isAlgOver_baseK_algPt x) {1, 2} (by decide)
  rw [hcA] at hN

  let R := RSL.Rf s
  let φ := RSL.phi s
  let c := RSL.coc s
  have hc := RSL.isColimitCoc s
  have hφ : ∀ {i j : ShStalk.I₀ s} (a : i ⟶ j), ((RSL.Rf s).map a.op).hom.comp (φ j) = φ i :=
    fun a ↦ (rsl_stage_facts s).1 a
  have hφO := (rsl_stage_facts s).2.1
  have hL : IsLimit (Scheme.Spec.mapCone (coneRightOpOfCocone c)) :=
    isLimitOfPreserves Scheme.Spec (isLimitConeRightOpOfCocone _ hc)
  have ht : ∀ {i j : ShStalk.I₀ s} (a : i ⟶ j), (R.rightOp ⋙ Scheme.Spec).map a ≫
      Spec.map (CommRingCat.ofHom (φ j)) = Spec.map (CommRingCat.ofHom (φ i)) := by
    intro i j a
    change Spec.map (R.map a.op) ≫ Spec.map (CommRingCat.ofHom (φ j)) = _
    rw [← Spec.map_comp]
    congr 1
    ext y
    exact RingHom.congr_fun (hφ a) y
  have htc : ∀ i, (Scheme.Spec.mapCone (coneRightOpOfCocone c)).π.app i ≫
      Spec.map (CommRingCat.ofHom (φ i)) = Spec.map (CommRingCat.ofHom φO) := by
    intro i
    change Spec.map (c.ι.app (Opposite.op i)) ≫ Spec.map (CommRingCat.ofHom (φ i)) = _
    rw [← Spec.map_comp]
    congr 1
    ext y
    exact RingHom.congr_fun (hφO i) y
  have : AlgebraicGeometry.Etale N.u := N.etale
  have hAff : ∀ i, IsAffine ((R.rightOp ⋙ Scheme.Spec).obj i) := fun i ↦
    inferInstanceAs (IsAffine (Spec _))
  obtain ⟨l, V, hV, g, hg, h, hh, ⟨z', hz'⟩⟩ := exists_stage_etale_nbhd (R.rightOp ⋙ Scheme.Spec)
    (fun i ↦ Spec.map (CommRingCat.ofHom (φ i))) ht hL (Spec.map (CommRingCat.ofHom φO)) htc
    (j₀ ≫ e ≫ D.f) (N.u ≫ HO.isoPullback.hom) (N.l default)

  let v : Spec (.of O) ⟶ Spec (.of (R.obj (Opposite.op l))) :=
    Spec.map (CommRingCat.ofHom (RSL.psi s l).hom)
  have Hl := WeilConjectures.Etale.isPullback_iterated j₀ e D.f (Spec.map (CommRingCat.ofHom (φ l)))
  have hS : Spec.map (CommRingCat.ofHom φO) = v ≫ Spec.map (CommRingCat.ofHom (φ l)) := by
    change Spec.map (CommRingCat.ofHom (algebraMap B (OSh s))) = _
    rw [← hφO l, CommRingCat.ofHom_comp, Spec.map_comp]
  obtain ⟨iP, iW, iW₀, hP, hJ, hAq, hPf', hJf, hAf⟩ :=
    WeilConjectures.Etale.bc_stage_squares D e j₀ (φ l) φO v hS
  have hw : IsPullback iW₀ (bcPi D e j₀ φO)
      (bcJ₀ D e j₀ (φ l) ≫ bcE D e (φ l) ≫ pullback.snd D.f (Spec.map (CommRingCat.ofHom (φ l)))) v :=
    hAq.paste_vert (hJ.paste_vert hP)
  let L := pullback.lift (pullback.fst (j₀ ≫ e ≫ D.f) (Spec.map (CommRingCat.ofHom φO)))
    (pullback.snd (j₀ ≫ e ≫ D.f) (Spec.map (CommRingCat.ofHom φO)) ≫
      (Scheme.Spec.mapCone (coneRightOpOfCocone c)).π.app l)
    (pullback.condition.trans ((congrArg (pullback.snd _ _ ≫ ·) (htc l)).symm.trans
      (Category.assoc _ _ _).symm))
  have Kc := lift_comp_iso HO Hl iW₀ hAf hw.w L (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
  have hH : IsPullback (pullback.fst g L) (pullback.snd g L ≫ HO.isoPullback.inv)
      (g ≫ Hl.isoPullback.inv) iW₀ :=
    (IsPullback.of_hasPullback g _).of_iso (Iso.refl _) (Iso.refl _) HO.isoPullback.symm
      Hl.isoPullback.symm (by simp) (by simp) (by simp) Kc
  have e2 : h ≫ N.u = pullback.snd g L ≫ HO.isoPullback.inv :=
    (by simp : h ≫ N.u = (h ≫ N.u ≫ HO.isoPullback.hom) ≫ HO.isoPullback.inv).trans
      (congrArg (· ≫ HO.isoPullback.inv) hh)
  rw [← e2] at hH
  have hEh : AlgebraicGeometry.Etale (h ≫ N.u) := by rw [e2]; infer_instance
  refine ⟨pullback g L, h ≫ N.u, hEh, z', inferInstance, ?_, fun q hq ↦ ?_⟩
  · have hNl : N.u (N.l default) = z := by rw [← Scheme.Hom.comp_apply, N.fac, ha]
    exact (comp_point h N.u (pullback.fst j₀ _) z' _ z hz' hNl).trans hz1

  have hres : ∀ v', 1 ≤ v' → v' ≤ 2 → ∀ y, pullbackH (fibMap t (bcPi D e j₀ φO) (h ≫ N.u))
      (Lam.{0} ℓ ν) v' y = 0 := by
    intro v' h1 h2
    have hv' : v' ∈ ({1, 2} : Finset ℕ) := by
      rcases Nat.lt_or_ge v' 2 with h3 | h3
      · simp [show v' = 1 by omega]
      · simp [show v' = 2 by omega]
    exact refine_fib t (bcPi D e j₀ φO) h N.u _ v' (hN v' hv')

  have : AlgebraicGeometry.Etale (g ≫ Hl.isoPullback.inv) := inferInstance
  have hsO := algPt_comp_spec_preimage_algebraic ((RSL.psi s l).hom.comp (φ l)) x (by
    intro y
    have := oSh_residueField_algebraic s x y
    rw [← hφO l] at this
    exact this)
  have hsl := WeilConjectures.Etale.hs_of_comp_stage (φ l) (RSL.psi s l).hom t hsO
  have Hcr := WeilConjectures.Etale.relStep_stage_stalk_eq_zero ℓ K hℓ D e u hu j₀ (φ l) (phi_etale' s l) φO v t
    hsl hw (g ≫ Hl.isoPullback.inv) (h ≫ N.u) hH ν hres q hq
  exact WeilConjectures.Etale.relStep_stalk_strictHenselization_of_stage ℓ D e j₀ s l q ν x hP hJ hAq
    (g ≫ Hl.isoPullback.inv) (h ≫ N.u) hH Hcr
end

end
