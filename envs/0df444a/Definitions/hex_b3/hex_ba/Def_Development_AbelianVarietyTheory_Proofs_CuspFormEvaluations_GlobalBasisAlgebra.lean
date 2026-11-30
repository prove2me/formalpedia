-- Prove2me | Definitions.hex_b3.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_GlobalBasisAlgebra
-- name    : Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_GlobalBasisAlgebra
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T08:18:15.01754+00:00
-- url     : https://prove2.me/theorems/b3ba7086-c1e5-5605-aee0-da0637729e41
-- title:
--   Global Basis Algebra
-- statement:
--   Definitions and structural lemmas for Global Basis Algebra, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/GlobalBasisAlgebra.lean

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_ba.hex_de.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThGerm
import Definitions.hex_46.hex_a3.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsChartIff
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_92.hex_8e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FrTanAlg
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_da.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_smul
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_86.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_smul
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.FrameTangent
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
section Alg
end Alg
theorem spMap_comp' {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (f : A →+* B) (g : B →+* C) :
    spMap g ≫ spMap f = spMap (g.comp f) := by
  exact (Spec.map_comp _ _).symm
theorem spec_ext_two {R A : Type} [CommRing R] [CommRing A] (p1 p2 : R →+* A)
    (hs : Function.Surjective p1) (hn : ∀ x, p1 x = 0 → x * x = 0)
    (hk : ∀ x, p1 x = 0 → p2 x = 0 → x = 0) {X : Scheme.{0}} (f g : Sp R ⟶ X)
    (h1 : spMap p1 ≫ f = spMap p1 ≫ g) (h2 : spMap p2 ≫ f = spMap p2 ≫ g) : f = g := by
  classical
  have hinj : Function.Injective (p1.prod p2) := by
    intro a b hab
    have e1 : p1 a = p1 b := congrArg Prod.fst hab
    have e2 : p2 a = p2 b := congrArg Prod.snd hab
    exact sub_eq_zero.mp (hk (a - b) (by rw [map_sub, e1, sub_self]) (by rw [map_sub, e2, sub_self]))
  have : IsSchemeTheoreticallyDominant (spMap (p1.prod p2)) := by
    refine ⟨le_bot_iff.mp (Scheme.IdealSheafData.le_of_isAffine ?_)⟩
    refine ((spMap (p1.prod p2)).ideal_ker_le _).trans fun z hz => ?_
    have hz' : (Spec.map (CommRingCat.ofHom (p1.prod p2))).appTop.hom z = 0 := RingHom.mem_ker.mp hz
    have e := congrArg (fun h => h.hom z) (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (p1.prod p2)))
    simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom, hz', map_zero] at e
    have h0 : (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom z = 0 :=
      hinj (e.symm.trans (map_zero (p1.prod p2)).symm)
    have hz0 : z = 0 := by
      have := congrArg (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom h0
      simpa using this
    rw [hz0]
    exact zero_mem _
  have hπ : spMap (p1.prod p2) ≫ f = spMap (p1.prod p2) ≫ g := by
    have e1 : Spec.map (CommRingCat.ofHom (RingHom.fst A A)) ≫ spMap (p1.prod p2) = spMap p1 :=
      (spMap_comp' (p1.prod p2) (RingHom.fst A A)).trans (congrArg spMap (RingHom.ext fun _ => rfl))
    have e2 : Spec.map (CommRingCat.ofHom (RingHom.snd A A)) ≫ spMap (p1.prod p2) = spMap p2 :=
      (spMap_comp' (p1.prod p2) (RingHom.snd A A)).trans (congrArg spMap (RingHom.ext fun _ => rfl))
    rw [← cancel_epi (coprodSpec A A)]
    apply coprod.hom_ext
    · rw [coprodSpec_inl_assoc, coprodSpec_inl_assoc, reassoc_of% e1, reassoc_of% e1, h1]
    · rw [coprodSpec_inr_assoc, coprodSpec_inr_assoc, reassoc_of% e2, reassoc_of% e2, h2]
  have hsurj : ∀ x : PrimeSpectrum R, ∃ y : PrimeSpectrum A, PrimeSpectrum.comap p1 y = x := by
    intro x
    have hker : RingHom.ker p1 ≤ x.asIdeal := fun m hm =>
      x.isPrime.mem_of_pow_mem 2 (by rw [pow_two, hn m (RingHom.mem_ker.mp hm)]; exact zero_mem _)
    have := x.isPrime
    refine ⟨⟨Ideal.map p1 x.asIdeal, Ideal.map_isPrime_of_surjective hs hker⟩, PrimeSpectrum.ext ?_⟩
    change Ideal.comap p1 (Ideal.map p1 x.asIdeal) = x.asIdeal
    rw [Ideal.comap_map_of_surjective p1 hs, ← RingHom.ker_eq_comap_bot, sup_eq_left.mpr hker]
  have hbase : f.base = g.base := by
    ext x
    obtain ⟨y, rfl⟩ := hsurj x
    exact congrArg (fun h : Sp A ⟶ X => h.base y) h1
  refine Scheme.Hom.ext hbase fun U => ?_
  have : Mono ((spMap (p1.prod p2)).app (g ⁻¹ᵁ U)) :=
    ConcreteCategory.mono_of_injective _ ((spMap (p1.prod p2)).app_injective _)
  rw [← cancel_mono ((spMap (p1.prod p2)).app (g ⁻¹ᵁ U)), Category.assoc, Scheme.Hom.naturality,
    ← Category.assoc, ← Scheme.Hom.comp_app, ← Scheme.Hom.comp_app, Scheme.Hom.congr_app hπ U]
  have hid : ∀ {V : (TopologicalSpace.Opens ↥(Sp (A × A)))ᵒᵖ} (k : V ⟶ V), (Sp (A × A)).presheaf.map k = 𝟙 _ :=
    fun k => by rw [show k = 𝟙 _ from Quiver.Hom.unop_inj (Subsingleton.elim _ _), CategoryTheory.Functor.map_id]
  simp [← Functor.map_comp]
  erw [hid, Category.comp_id]
section Scal
variable {X0 : Scheme.{0}} {S : Type} [CommRing S] (x0 : Sp S ⟶ X0)
theorem homAt_comp {A B C : Type} [CommRing A] [Algebra S A] [CommRing B] [Algebra S B] [CommRing C] [Algebra S C]
    (f : A →ₐ[S] B) (g : B →ₐ[S] C) : homAt x0 g ≫ homAt x0 f = homAt x0 (g.comp f) := by
  ext1
  simp only [Formalism.L2.Pj.homAt, Over.comp_left, Over.homMk_left]
  rw [spMap_comp']
  rfl
theorem homAt_id {A : Type} [CommRing A] [Algebra S A] : homAt x0 (AlgHom.id S A) = 𝟙 _ := by
  ext1
  simp only [Formalism.L2.Pj.homAt, Over.homMk_left, Over.id_left]
  exact Spec.map_id _
abbrev tm {M N : Type} [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N]
    [Module Sᵐᵒᵖ M] [IsCentralScalar S M] [Module Sᵐᵒᵖ N] [IsCentralScalar S N] (L : M →ₗ[S] N) :
    TrivSqZeroExt S M →ₐ[S] TrivSqZeroExt S N := TrivSqZeroExt.map L
variable {G : Over X0} [GrpObj G]
def smT (a : S) (v : overAt x0 (DualNumber S) ⟶ G) : overAt x0 (DualNumber S) ⟶ G :=
  homAt x0 (tm (a • (LinearMap.id : S →ₗ[S] S))) ≫ v
theorem smT_mul (a : S) (u w : overAt x0 (DualNumber S) ⟶ G) : smT x0 a (u * w) = smT x0 a u * smT x0 a w := by
  simp only [smT, MonObj.comp_mul]
theorem smT_one' (a : S) : smT x0 a (1 : overAt x0 (DualNumber S) ⟶ G) = 1 := by
  simp only [smT, MonObj.comp_one]
theorem smT_smT (a b : S) (v : overAt x0 (DualNumber S) ⟶ G) : smT x0 a (smT x0 b v) = smT x0 (a * b) v := by
  unfold smT
  rw [← Category.assoc, homAt_comp]
  congr 2
  refine AlgHom.ext fun z => TrivSqZeroExt.ext ?_ ?_ <;> (simp [tm] <;> ring)
theorem smT_unit (v : overAt x0 (DualNumber S) ⟶ G) : smT x0 1 v = v := by
  unfold smT
  have e : tm ((1 : S) • (LinearMap.id : S →ₗ[S] S)) = AlgHom.id S (DualNumber S) :=
    AlgHom.ext fun z => TrivSqZeroExt.ext (by simp [tm]) (by simp [tm])
  rw [e, homAt_id, Category.id_comp]
theorem smT_add (v : overAt x0 (DualNumber S) ⟶ G) (h0 : smT x0 0 v = 1) (a b : S) :
    smT x0 (a + b) v = smT x0 a v * smT x0 b v := by
  let m : DualNumber S →ₐ[S] TrivSqZeroExt S (S × S) := TrivSqZeroExt.map (LinearMap.prod LinearMap.id LinearMap.id)
  let i1 : DualNumber S →ₐ[S] TrivSqZeroExt S (S × S) := TrivSqZeroExt.map (LinearMap.inl S S S)
  let i2 : DualNumber S →ₐ[S] TrivSqZeroExt S (S × S) := TrivSqZeroExt.map (LinearMap.inr S S S)
  let q1 : TrivSqZeroExt S (S × S) →ₐ[S] DualNumber S := TrivSqZeroExt.map (LinearMap.fst S S S)
  let q2 : TrivSqZeroExt S (S × S) →ₐ[S] DualNumber S := TrivSqZeroExt.map (LinearMap.snd S S S)
  let qa : TrivSqZeroExt S (S × S) →ₐ[S] DualNumber S :=
    TrivSqZeroExt.map (LinearMap.coprod (a • LinearMap.id) (b • LinearMap.id))
  have h0' : homAt x0 (tm ((0 : S) • (LinearMap.id : S →ₗ[S] S))) ≫ v = 1 := h0
  have key : homAt x0 m ≫ v = homAt x0 i1 ≫ v * homAt x0 i2 ≫ v := by
    have e1 : homAt x0 q1 ≫ (homAt x0 m ≫ v) = homAt x0 q1 ≫ (homAt x0 i1 ≫ v * homAt x0 i2 ≫ v) := by
      have c1 : q1.comp m = AlgHom.id S _ :=
        AlgHom.ext fun z => TrivSqZeroExt.ext (by simp [q1, m]) (by simp [q1, m])
      have c2 : q1.comp i1 = AlgHom.id S _ :=
        AlgHom.ext fun z => TrivSqZeroExt.ext (by simp [q1, i1]) (by simp [q1, i1])
      have c3 : q1.comp i2 = tm ((0 : S) • (LinearMap.id : S →ₗ[S] S)) :=
        AlgHom.ext fun z => TrivSqZeroExt.ext (by simp [q1, i2, tm]) (by simp [q1, i2, tm])
      simp only [MonObj.comp_mul, ← Category.assoc, homAt_comp, c1, c2, c3, homAt_id, Category.id_comp, h0',
        _root_.mul_one]
    have e2 : homAt x0 q2 ≫ (homAt x0 m ≫ v) = homAt x0 q2 ≫ (homAt x0 i1 ≫ v * homAt x0 i2 ≫ v) := by
      have c1 : q2.comp m = AlgHom.id S _ :=
        AlgHom.ext fun z => TrivSqZeroExt.ext (by simp [q2, m]) (by simp [q2, m])
      have c2 : q2.comp i1 = tm ((0 : S) • (LinearMap.id : S →ₗ[S] S)) :=
        AlgHom.ext fun z => TrivSqZeroExt.ext (by simp [q2, i1, tm]) (by simp [q2, i1, tm])
      have c3 : q2.comp i2 = AlgHom.id S _ :=
        AlgHom.ext fun z => TrivSqZeroExt.ext (by simp [q2, i2]) (by simp [q2, i2])
      simp only [MonObj.comp_mul, ← Category.assoc, homAt_comp, c1, c2, c3, homAt_id, Category.id_comp, h0',
        _root_.one_mul]
    apply Over.OverMorphism.ext
    refine spec_ext_two (q1 : TrivSqZeroExt S (S × S) →+* DualNumber S) (q2 : TrivSqZeroExt S (S × S) →+* DualNumber S)
      ?_ ?_ ?_ _ _ (congrArg Over.Hom.left e1) (congrArg Over.Hom.left e2)
    · intro z
      exact ⟨TrivSqZeroExt.inl z.fst + TrivSqZeroExt.inr (z.snd, 0),
        TrivSqZeroExt.ext (by simp [q1]) (by simp [q1])⟩
    · intro z hz
      have h1 : z.fst = 0 := by simpa [q1] using congrArg TrivSqZeroExt.fst hz
      exact TrivSqZeroExt.ext (by simp [h1]) (by simp [h1])
    · intro z hz1 hz2
      have h1 : z.fst = 0 := by simpa [q1] using congrArg TrivSqZeroExt.fst hz1
      have h2 : z.snd.1 = 0 := by simpa [q1] using congrArg TrivSqZeroExt.snd hz1
      have h3 : z.snd.2 = 0 := by simpa [q2] using congrArg TrivSqZeroExt.snd hz2
      exact TrivSqZeroExt.ext h1 (Prod.ext h2 h3)
  have ca : qa.comp m = tm ((a + b) • (LinearMap.id : S →ₗ[S] S)) :=
    AlgHom.ext fun z => TrivSqZeroExt.ext (by simp [qa, m, tm]) (by simp [qa, m, tm, add_smul])
  have cb1 : qa.comp i1 = tm (a • (LinearMap.id : S →ₗ[S] S)) :=
    AlgHom.ext fun z => TrivSqZeroExt.ext (by simp [qa, i1, tm]) (by simp [qa, i1, tm])
  have cb2 : qa.comp i2 = tm (b • (LinearMap.id : S →ₗ[S] S)) :=
    AlgHom.ext fun z => TrivSqZeroExt.ext (by simp [qa, i2, tm]) (by simp [qa, i2, tm])
  have e := congrArg (homAt x0 qa ≫ ·) key
  simp only [MonObj.comp_mul, ← Category.assoc, homAt_comp, ca, cb1, cb2] at e
  exact e
section Comb
variable [IsCommMonObj G]
def combT {m : ℕ} (v : Fin m → (overAt x0 (DualNumber S) ⟶ G)) (a : Fin m → S) : overAt x0 (DualNumber S) ⟶ G :=
  ∏ j, smT x0 (a j) (v j)
def smHom (a : S) : (overAt x0 (DualNumber S) ⟶ G) →* (overAt x0 (DualNumber S) ⟶ G) where
  toFun := smT x0 a
  map_one' := smT_one' x0 a
  map_mul' := smT_mul x0 a
theorem smT_post (a : S) (v : overAt x0 (DualNumber S) ⟶ G) (φ : G ⟶ G) :
    smT x0 a (v ≫ φ) = smT x0 a v ≫ φ := by
  simp only [smT, Category.assoc]
end Comb
end Scal
section TanSAB
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {X0 : Scheme.{0}} (t : SAB H X0)
variable {S : Type} [CommRing S] (x0 : Sp S ⟶ X0)
variable {t x0}
def ovT {v : Sp (DualNumber S) ⟶ t.G.left} (hv : IsTanAtG t x0 v) : tEpsG x0 ⟶ t.G := Over.homMk v hv.1
variable {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {c : Coeff l}
end TanSAB
section Tan
variable {X0 : Scheme.{0}} {S : Type} [CommRing S] (x0 : Sp S ⟶ X0) (G : Over X0) [GrpObj G] [IsCommMonObj G]
def tanSub : Subgroup (overAt x0 (DualNumber S) ⟶ G) where
  carrier := {W | smT x0 0 W = 1}
  mul_mem' {u w} hu hw := by
    have hu : smT x0 0 u = 1 := hu
    have hw : smT x0 0 w = 1 := hw
    show smT x0 0 (u * w) = 1
    rw [smT_mul, hu, hw, _root_.mul_one]
  one_mem' := smT_one' x0 0
  inv_mem' {W} hW := by
    have hW : smT x0 0 W = 1 := hW
    show smT x0 0 W⁻¹ = 1
    have h := map_inv (smHom x0 (G := G) 0) W
    change smT x0 0 W⁻¹ = (smT x0 0 W)⁻¹ at h
    rw [h, hW, inv_one]
abbrev TanM := Additive (tanSub x0 G)
variable {x0 G}
def tv (m : TanM x0 G) : overAt x0 (DualNumber S) ⟶ G := (Additive.toMul m : tanSub x0 G)
theorem tv_zero' (m : TanM x0 G) : smT x0 0 (tv m) = 1 := by
  exact (Additive.toMul m).prop
def mkT (W : overAt x0 (DualNumber S) ⟶ G) (h : smT x0 0 W = 1) : TanM x0 G := Additive.ofMul ⟨W, h⟩
theorem tv_injective : Function.Injective (tv (x0 := x0) (G := G)) := by
  intro m m' h
  exact Additive.toMul.injective (Subtype.ext h)
theorem tv_add (m m' : TanM x0 G) : tv (m + m') = tv m * tv m' := rfl
instance : Module S (TanM x0 G) where
  smul a m := mkT (smT x0 a (tv m)) (by rw [smT_smT, zero_mul]; exact tv_zero' m)
  one_smul m := tv_injective (smT_unit x0 (tv m))
  mul_smul a b m := tv_injective (smT_smT x0 a b (tv m)).symm
  smul_zero a := tv_injective (smT_one' x0 a)
  smul_add a m m' := tv_injective (smT_mul x0 a (tv m) (tv m'))
  add_smul a b m := tv_injective (smT_add x0 (tv m) (tv_zero' m) a b)
  zero_smul m := tv_injective (tv_zero' m)
def postL (φ : G ⟶ G) [IsMonHom φ] : Module.End S (TanM x0 G) where
  toFun m := mkT (tv m ≫ φ) (by rw [smT_post, tv_zero' m, MonObj.one_comp])
  map_add' m m' := tv_injective (MonObj.mul_comp (tv m) (tv m') φ)
  map_smul' a m := tv_injective (smT_post x0 a (tv m) φ).symm
theorem tv_postL (φ : G ⟶ G) [IsMonHom φ] (m : TanM x0 G) : tv (postL φ m) = tv m ≫ φ := rfl
def actL {O : Type} [CommRing O] (ρ : OAct O G) : O →+* Module.End S (TanM x0 G) where
  toFun a := letI := ρ.hom a; postL (ρ.act a)
  map_one' := LinearMap.ext fun m => tv_injective (by
    rw [tv_postL, ρ.one, Category.comp_id]; rfl)
  map_mul' a b := LinearMap.ext fun m => tv_injective (by
    rw [Module.End.mul_apply, tv_postL, tv_postL, tv_postL, mul_comm a b, ρ.mul, Category.assoc])
  map_zero' := LinearMap.ext fun m => tv_injective (by
    have h0 : ρ.act 0 = 1 := by
      have h := ρ.add 0 0
      rw [add_zero] at h
      have h' : ρ.act 0 * ρ.act 0 = ρ.act 0 * 1 := by rw [_root_.mul_one]; exact h.symm
      exact mul_left_cancel h'
    rw [tv_postL, h0, MonObj.comp_one]; rfl)
  map_add' a b := LinearMap.ext fun m => tv_injective (by
    rw [LinearMap.add_apply, tv_add, tv_postL, tv_postL, tv_postL, ρ.add, MonObj.comp_mul])
end Tan
end GlobalTheory.FrameTangent


