-- Prove2me | solution 1 for GlobalTheory.EtC.DescZero.desc_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T15:39:43.254567+00:00
-- url     : https://prove2.me/submissions/502da71b-6d4d-47d7-b812-2e18122a5583

import Mathlib
import Definitions.hex_e3.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullSpMapComp
import Definitions.hex_f7.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralSurjectionCechDescentTateTwistStatement
import Definitions.hex_c4.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimplicialCochainClassesBasicProperties
import Definitions.hex_27.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChosenInjectiveResolutionEtaleSheafBasicProperti
import Definitions.hex_5f.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecWidePushoutIsoWidePullbackYoneda
import Definitions.hex_fd.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyPullbackEqZeroOfCechOneCocycle
import Definitions.hex_c7.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleDescentDegreeZero
import Theorems.hex_57.hex_c3.Thm_GlobalTheory_CechOne_cechDiag_aug
import Theorems.hex_2a.hex_51.Thm_GlobalTheory_EtC_BcCoprod_main
import Theorems.hex_a8.hex_8d.Thm_GlobalTheory_EtC_CupSpec_ev_def
import Theorems.hex_ef.hex_d1.Thm_GlobalTheory_EtC_Descent_main
import Theorems.hex_da.hex_a6.Thm_GlobalTheory_EtC_FreeCofan_main
import Theorems.hex_26.hex_45.Thm_GlobalTheory_EtC_FreeHom_ext
import Theorems.hex_4d.hex_df.Thm_GlobalTheory_EtC_FreeHom_main
import Theorems.hex_ab.hex_0c.Thm_GlobalTheory_EtC_HCElements_main
import Theorems.hex_28.hex_48.Thm_GlobalTheory_EtC_HCEqv_main
import Theorems.hex_00.hex_ab.Thm_GlobalTheory_EtC_HCZero_main
import Theorems.hex_c0.hex_b9.Thm_GlobalTheory_EtC_HCofan_main
import Theorems.hex_df.hex_38.Thm_GlobalTheory_EtC_LocGlobSp_main
import Theorems.hex_13.hex_7b.Thm_GlobalTheory_EtC_RingContH_main
import Theorems.hex_31.hex_9e.Thm_GlobalTheory_EtC_RingCont_main
import Theorems.hex_90.hex_a8.Thm_GlobalTheory_EtC_ZcFun_main
import Theorems.hex_79.hex_8d.Thm_GlobalTheory_EtC_b4
import Theorems.hex_b9.hex_7f.Thm_GlobalTheory_EtC_isCls_basic
import Theorems.hex_59.hex_cd.Thm_GlobalTheory_EtC_secClass_props
import Theorems.hex_62.hex_d2.Thm_GlobalTheory_LevelCx_main
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6


section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex CochainComplex.HomComplex Simplicial
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.EtC.DescZero
variable {R : Type} [CommRing R]
end GlobalTheory.EtC.DescZero
namespace GlobalTheory.EtC.DescZero
end GlobalTheory.EtC.DescZero
namespace GlobalTheory.EtC.DescZero
end GlobalTheory.EtC.DescZero
namespace GlobalTheory.EtC.DescZero
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex Simplicial in
open scoped TensorProduct in
private lemma spec_map_surjective_of_integral_ker_le_nilradical (A A' : Type) [CommRing A] [CommRing A'] [Algebra A A']
    [Algebra.IsIntegral A A'] (hker : RingHom.ker (algebraMap A A') ≤ nilradical A) :
    Surjective (Spec.map (CommRingCat.ofHom (algebraMap A A'))) := by
  constructor
  intro x
  let p : PrimeSpectrum A := x
  obtain ⟨Q, -, hQ, hQx⟩ := Ideal.exists_ideal_over_prime_of_isIntegral p.asIdeal (⊥ : Ideal A')
    (by rw [← RingHom.ker_eq_comap_bot]; exact hker.trans (nilradical_le_prime _))
  exact ⟨(⟨Q, hQ⟩ : PrimeSpectrum A'), PrimeSpectrum.ext hQx⟩
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex Simplicial in
open scoped TensorProduct in
private lemma sec_res_comp_divisor {R : Type} [CommRing R] {F : _root_.GlobalTheory.EtC.Shv R} {W V U : Scheme}
    (h : W ⟶ V) (g : V ⟶ U) (s : _root_.GlobalTheory.EtC.Sec F U) :
    _root_.GlobalTheory.EtC.Sec.res (h ≫ g) s =
      _root_.GlobalTheory.EtC.Sec.res h (_root_.GlobalTheory.EtC.Sec.res g s) := by
  simp [_root_.GlobalTheory.EtC.Sec.res]
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex Simplicial in
open scoped TensorProduct in
private lemma disc_face_eq_id (P : _root_.GlobalTheory.EtC.PSh) (n : ℕ) (i : Fin (n + 2)) :
    SimplicialObject.δ (_root_.GlobalTheory.EtC.disc.obj P) i = 𝟙 _ := by
  first | rfl | simp [SimplicialObject.δ, _root_.GlobalTheory.EtC.disc]
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex Simplicial in
open scoped TensorProduct in
private lemma cobd_eq_zero_of_scheme {R : Type} [CommRing R] {F : _root_.GlobalTheory.EtC.Shv R} (X : Scheme)
    (t : (_root_.GlobalTheory.EtC.free R).obj ((_root_.GlobalTheory.EtC.sch.obj X) _⦋0⦌) ⟶ F) :
    _root_.GlobalTheory.EtC.cobd t = 0 := by
  have h : ∀ i : Fin 2, SimplicialObject.δ (_root_.GlobalTheory.EtC.sch.obj X) i = 𝟙 _ :=
    fun i => disc_face_eq_id (yoneda.obj X) 0 i
  unfold _root_.GlobalTheory.EtC.cobd
  simp [Fin.sum_univ_two, h]
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex Simplicial in
open scoped TensorProduct in
private lemma isCls_secClass_of_val_eq_res {R : Type} [CommRing R] (F : _root_.GlobalTheory.EtC.Shv R)
    (X : Scheme) (s : _root_.GlobalTheory.EtC.Sec F X)
    (t : (_root_.GlobalTheory.EtC.free R).obj ((_root_.GlobalTheory.EtC.sch.obj X) _⦋0⦌) ⟶ F)
    (ht : ∀ (U : Scheme) (x : U ⟶ X), _root_.GlobalTheory.EtC.val t U x = _root_.GlobalTheory.EtC.Sec.res x s) :
    _root_.GlobalTheory.EtC.IsCls t (_root_.GlobalTheory.EtC.secClass F s) := by
  obtain ⟨hex, -, -, -, -⟩ :=
    _root_.GlobalTheory.EtC.isCls_basic R F (_root_.GlobalTheory.EtC.sch.obj X) 0
  obtain ⟨x, hx⟩ := hex t (cobd_eq_zero_of_scheme X t)
  suffices hxs : x = _root_.GlobalTheory.EtC.secClass F s by rw [← hxs]; exact hx
  obtain ⟨z, hz, hzv⟩ := hx
  rw [← hz]
  refine ((_root_.GlobalTheory.EtC.secClass_props R F X).1 s z).1 ?_
  have key : ∀ h, (z : Cochain _ _ ((0 : ℕ) : ℤ)).v (-((0 : ℕ) : ℤ)) 0 h =
      (_root_.GlobalTheory.EtC.chainsXIso R (_root_.GlobalTheory.EtC.sch.obj X) 0).hom ≫ t ≫
        _root_.GlobalTheory.EtC.resι R F := by
    intro h
    rw [hzv]
    exact Cochain.single_v _ _ _
  erw [_root_.GlobalTheory.EtC.CupSpec.ev_def, key, Iso.inv_hom_id_assoc]
  have hval := ht X (𝟙 X)
  calc _ = _root_.GlobalTheory.EtC.Sec.map (_root_.GlobalTheory.EtC.resι R F)
        (_root_.GlobalTheory.EtC.val t X (𝟙 X)) := rfl
    _ = _ := by rw [hval]; simp [_root_.GlobalTheory.EtC.Sec.res]
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex Simplicial in
open scoped TensorProduct in
private lemma cobd_eq_zero_of_face_comp_eq {R : Type} [CommRing R] {F : _root_.GlobalTheory.EtC.Shv R}
    {E : _root_.GlobalTheory.EtC.Spc} (T : (_root_.GlobalTheory.EtC.free R).obj (E _⦋0⦌) ⟶ F)
    (h : (_root_.GlobalTheory.EtC.free R).map (SimplicialObject.δ E 0) ≫ T =
      (_root_.GlobalTheory.EtC.free R).map (SimplicialObject.δ E 1) ≫ T) :
    _root_.GlobalTheory.EtC.cobd T = 0 := by
  unfold _root_.GlobalTheory.EtC.cobd
  simp [Fin.sum_univ_two, h]
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex Simplicial in
open scoped TensorProduct in
private lemma cech_face_comp_cπ_eq_cπ_rev {Y X : Scheme.{0}} (f : Y ⟶ X) (i : Fin 2) :
    SimplicialObject.δ (_root_.GlobalTheory.EtC.cech f) i ≫ _root_.GlobalTheory.EtC.DescZero.cπ f 0 0 =
      _root_.GlobalTheory.EtC.DescZero.cπ f 1 i.rev := by
  fin_cases i <;>
  · simp only [_root_.GlobalTheory.EtC.DescZero.cπ, _root_.GlobalTheory.EtC.cech, SimplicialObject.δ, Arrow.cechNerve]
    erw [WidePullback.lift_π]
    rfl
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex Simplicial in
open scoped TensorProduct in
private lemma res_eq_of_tensorSquare_res_eq_lemma_6 {R : Type} [CommRing R] {F : _root_.GlobalTheory.EtC.Shv R}
    (A A' : Type) [CommRing A] [CommRing A'] [Algebra A A']
    (s : _root_.GlobalTheory.EtC.Sec F (Spec (CommRingCat.of A')))
    (hs : _root_.GlobalTheory.EtC.Sec.res
        (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeft : A' →ₐ[A] A' ⊗[A] A').toRingHom)) s =
      _root_.GlobalTheory.EtC.Sec.res
        (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight : A' →ₐ[A] A' ⊗[A] A').toRingHom)) s)
    {U : Scheme} (y₀ y₁ : U ⟶ Spec (CommRingCat.of A'))
    (hy : y₀ ≫ Spec.map (CommRingCat.ofHom (algebraMap A A')) =
      y₁ ≫ Spec.map (CommRingCat.ofHom (algebraMap A A'))) :
    _root_.GlobalTheory.EtC.Sec.res y₀ s = _root_.GlobalTheory.EtC.Sec.res y₁ s := by
  let u := pullback.lift y₀ y₁ hy ≫ (pullbackSpecIso A A' A').hom
  have hu₀ : u ≫ Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeLeft : A' →ₐ[A] A' ⊗[A] A').toRingHom) = y₀ := by
    simp only [u, Category.assoc]
    erw [pullbackSpecIso_hom_fst]
    exact pullback.lift_fst _ _ _
  have hu₁ : u ≫ Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight : A' →ₐ[A] A' ⊗[A] A').toRingHom) = y₁ := by
    simp only [u, Category.assoc]
    erw [pullbackSpecIso_hom_snd]
    exact pullback.lift_snd _ _ _
  clear_value u
  rw [← hu₀, ← hu₁, sec_res_comp_divisor, sec_res_comp_divisor, hs]
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex Simplicial in
open scoped TensorProduct in
private lemma cπ_comp_eq_cπ_comp {Y X : Scheme.{0}} (f : Y ⟶ X) (n : ℕ) (k l : Fin (n + 1))
    (U : Scheme.{0}) (e : ((_root_.GlobalTheory.EtC.cech f).obj (op ⦋n⦌)).obj (op U)) :
    (show U ⟶ Y from (_root_.GlobalTheory.EtC.DescZero.cπ f n k).app (op U) e) ≫ f =
      (show U ⟶ Y from (_root_.GlobalTheory.EtC.DescZero.cπ f n l).app (op U) e) ≫ f := by
  have h := (WidePullback.π_arrow (fun _ : Fin (n + 1) => yoneda.map f) k).trans
    (WidePullback.π_arrow (fun _ : Fin (n + 1) => yoneda.map f) l).symm
  exact congr_arg (fun φ => φ.app (op U) e) h
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex Simplicial in
open scoped TensorProduct in
private lemma cechDiag_comp_cπ_eq_id {Y X : Scheme.{0}} (f : Y ⟶ X) :
    (_root_.GlobalTheory.CechOne.cechDiag f).app (op ⦋0⦌) ≫ _root_.GlobalTheory.EtC.DescZero.cπ f 0 0 = 𝟙 _ := by
  simp only [_root_.GlobalTheory.CechOne.cechDiag, _root_.GlobalTheory.EtC.DescZero.cπ]
  erw [WidePullback.lift_π]
  rfl
end GlobalTheory.EtC.DescZero
end
end

set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex CochainComplex.HomComplex Simplicial
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.DescZero
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex Simplicial
open scoped TensorProduct
namespace GlobalTheory.EtC.DescZero
namespace _root_.GlobalTheory.EtC.DescZero
theorem _root_.solution : ∀ (q : ℕ) [NeZero q] (A A' : Type) [CommRing A] [CommRing A'] [Algebra A A'],
    Algebra.IsIntegral A A' → RingHom.ker (algebraMap A A') ≤ nilradical A → IsUnit (q : A) →
    ∀ (j : ℤ) (b : _root_.GlobalTheory.EtC.Ht q (_root_.GlobalTheory.EtC.sp A') 0 j),
      _root_.GlobalTheory.EtC.pull _ (_root_.GlobalTheory.EtC.spMap (Algebra.TensorProduct.includeLeft : A' →ₐ[A] A' ⊗[A] A').toRingHom) _ 0 b =
        _root_.GlobalTheory.EtC.pull _ (_root_.GlobalTheory.EtC.spMap (Algebra.TensorProduct.includeRight : A' →ₐ[A] A' ⊗[A] A').toRingHom) _ 0 b →
      ∃ a : _root_.GlobalTheory.EtC.Ht q (_root_.GlobalTheory.EtC.sp A) 0 j, _root_.GlobalTheory.EtC.pull _ (_root_.GlobalTheory.EtC.spMap (algebraMap A A')) _ 0 a = b := by
  intro q _ A A' _ _ _ hint hker hq j b hb
  let f : Spec (CommRingCat.of A') ⟶ Spec (CommRingCat.of A) :=
    Spec.map (CommRingCat.ofHom (algebraMap A A'))
  haveI : IsIntegralHom f := by rw [IsIntegralHom.SpecMap_iff]; exact hint.isIntegral
  haveI : Surjective f := spec_map_surjective_of_integral_ker_le_nilradical A A' hker
  have hbij : Function.Bijective
      (_root_.GlobalTheory.EtC.pull (ZMod q) (_root_.GlobalTheory.EtC.cechAug f) (_root_.GlobalTheory.EtC.tw q j) 0) :=
    _root_.GlobalTheory.EtC.b4 q f
      (by simpa using hq.map (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom) j 0
  set F := _root_.GlobalTheory.EtC.tw q j with hF
  obtain ⟨-, hbijc, -, hres, -⟩ := _root_.GlobalTheory.EtC.secClass_props (ZMod q) F (Spec (CommRingCat.of A'))
  obtain ⟨s, rfl⟩ := hbijc.2 b
  have hs : _root_.GlobalTheory.EtC.Sec.res
        (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeft : A' →ₐ[A] A' ⊗[A] A').toRingHom)) s =
      _root_.GlobalTheory.EtC.Sec.res
        (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight : A' →ₐ[A] A' ⊗[A] A').toRingHom)) s := by
    apply (_root_.GlobalTheory.EtC.secClass_props (ZMod q) F _).2.1.1
    rw [← hres, ← hres]
    exact hb
  have hfreeY := _root_.GlobalTheory.EtC.FreeHom.main (ZMod q)
    ((_root_.GlobalTheory.EtC.sch.obj (Spec (CommRingCat.of A'))) _⦋0⦌) F
  obtain ⟨t, ht⟩ := hfreeY.2.1
    (fun U x => _root_.GlobalTheory.EtC.Sec.res (show U ⟶ Spec (CommRingCat.of A') from x) s)
    (fun V U g x => sec_res_comp_divisor g (show U ⟶ Spec (CommRingCat.of A') from x) s)
  have hrep := isCls_secClass_of_val_eq_res F _ s t ht
  obtain ⟨hex, -, -, -, hpull⟩ :=
    _root_.GlobalTheory.EtC.isCls_basic (ZMod q) F (_root_.GlobalTheory.EtC.cech f) 0
  obtain ⟨T, hTdef⟩ : ∃ T, T =
      (_root_.GlobalTheory.EtC.free (ZMod q)).map (_root_.GlobalTheory.EtC.DescZero.cπ f 0 0) ≫ t :=
    ⟨_, rfl⟩
  have hT : _root_.GlobalTheory.EtC.cobd T = 0 := by
    refine cobd_eq_zero_of_face_comp_eq T ?_
    have hfree := _root_.GlobalTheory.EtC.FreeHom.main (ZMod q)
      ((_root_.GlobalTheory.EtC.cech f) _⦋1⦌) F
    apply hfree.1
    intro U e
    simp only [hTdef, ← Functor.map_comp_assoc, cech_face_comp_cπ_eq_cπ_rev]
    rw [hfreeY.2.2.2.1, hfreeY.2.2.2.1, ht, ht]
    exact res_eq_of_tensorSquare_res_eq_lemma_6 A A' s hs _ _
      (cπ_comp_eq_cπ_comp f 1 (Fin.rev 0) (Fin.rev 1) U e)
  obtain ⟨x, hx⟩ := hex T hT
  have hcx : _root_.GlobalTheory.EtC.pull (ZMod q) (_root_.GlobalTheory.CechOne.cechDiag f) F 0 x =
      _root_.GlobalTheory.EtC.secClass F s := by
    refine (_root_.GlobalTheory.EtC.isCls_basic (ZMod q) F
      (_root_.GlobalTheory.EtC.sch.obj (Spec (CommRingCat.of A'))) 0).2.2.1 t _ _ ?_ hrep
    have h := hpull _ (_root_.GlobalTheory.CechOne.cechDiag f) T x hx
    have hcomp : (_root_.GlobalTheory.EtC.free (ZMod q)).map
        ((_root_.GlobalTheory.CechOne.cechDiag f).app (op ⦋0⦌)) ≫ T = t := by
      rw [hTdef, ← Functor.map_comp_assoc]
      erw [cechDiag_comp_cπ_eq_id]
      rw [CategoryTheory.Functor.map_id, Category.id_comp]
    rw [hcomp] at h
    exact h
  obtain ⟨a, ha⟩ := hbij.2 x
  refine ⟨a, ?_⟩
  change _root_.GlobalTheory.EtC.pull (ZMod q) (_root_.GlobalTheory.EtC.sch.map f) F 0 a = _
  rw [← _root_.GlobalTheory.CechOne.cechDiag_aug, _root_.GlobalTheory.EtC.pull_comp, ha, hcx]
end _root_.GlobalTheory.EtC.DescZero
end GlobalTheory.EtC.DescZero
