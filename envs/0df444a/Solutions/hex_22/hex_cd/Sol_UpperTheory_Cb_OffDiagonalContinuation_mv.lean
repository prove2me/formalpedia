-- Prove2me | solution 1 for UpperTheory.Cb.OffDiagonalContinuation.mv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T10:43:30.245571+00:00
-- url     : https://prove2.me/submissions/db527e65-7d2f-4f3a-8e7f-efff68fda431

import Mathlib
import Definitions.hex_cf.hex_5e.Def_Development_EtaleCohomology_CohomologicalPurity_LeafOffContPf
import Definitions.hex_b5.hex_c0.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHsContPfFive
import Definitions.hex_e0.hex_a7.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHtpyMVPf
import Definitions.hex_ee.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMayerVietorisConnectingExact
import Definitions.hex_11.hex_1e.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtalePurityFreeCover
import Definitions.hex_e9.hex_59.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_OffDiagonalContinuationInductive
import Theorems.hex_f5.hex_3b.Thm_UpperTheory_Cb_OffDiagonalContinuation_Sq_cover
import Theorems.hex_04.hex_97.Thm_GlobalTheory_EtC_mayerVietoris
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_b4.hex_fc.Thm_LateralTheory_CohomologicalPurity_Thom_hom_ext
import Theorems.hex_e9.hex_fb.Thm_LateralTheory_CohomologicalPurity_Thom_map_comp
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
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.CohomologicalPurity
namespace UpperTheory.Cb.OffDiagonalContinuation
universe u
attribute [instance] Sys.g Sys.l
variable {J : Type} [SmallCategory J]
section Sq
variable {X : Scheme.{0}} {U V W P : X.Opens}
end Sq
private theorem pull_hom_inv (R : Type) [CommRing R] (F : Shv R) {A B : Spc} (e : A ≅ B) (n : ℤ) (x : H R B F n) :
    pull R e.inv F n (pull R e.hom F n x) = x := by
  rw [← pull_comp, e.inv_hom_id, pull_id]
private theorem pull_inv_hom (R : Type) [CommRing R] (F : Shv R) {A B : Spc} (e : A ≅ B) (n : ℤ) (x : H R A F n) :
    pull R e.hom F n (pull R e.inv F n x) = x := by
  rw [← pull_comp, e.hom_inv_id, pull_id]
private theorem res_fst (q : ℕ) (i n : ℤ) {X : Scheme.{0}} {U V W P : X.Opens} (c : Sq U V W P) (a : Ht q (sch.obj U) n i) :
    pull _ c.pb.isoPullback.inv (tw q i) n (res q i n c.pu a) = pull _ (pullback.fst _ _) (tw q i) n a := by
  have h : sch.map (X.homOfLE c.pu) = c.pb.isoPullback.hom ≫ pullback.fst _ _ := c.pb.isoPullback_hom_fst.symm
  have h2 : pull _ (sch.map (X.homOfLE c.pu)) (tw q i) n a =
      pull _ c.pb.isoPullback.hom (tw q i) n (pull _ (pullback.fst _ _) (tw q i) n a) := by
    rw [← pull_comp]; exact congrArg (fun m => pull _ m (tw q i) n a) h
  change pull _ c.pb.isoPullback.inv (tw q i) n (pull _ (sch.map (X.homOfLE c.pu)) (tw q i) n a) = _
  rw [h2, pull_hom_inv]
private theorem res_snd (q : ℕ) (i n : ℤ) {X : Scheme.{0}} {U V W P : X.Opens} (c : Sq U V W P) (a : Ht q (sch.obj V) n i) :
    pull _ c.pb.isoPullback.inv (tw q i) n (res q i n c.pv a) = pull _ (pullback.snd _ _) (tw q i) n a := by
  have h : sch.map (X.homOfLE c.pv) = c.pb.isoPullback.hom ≫ pullback.snd _ _ := c.pb.isoPullback_hom_snd.symm
  have h2 : pull _ (sch.map (X.homOfLE c.pv)) (tw q i) n a =
      pull _ c.pb.isoPullback.hom (tw q i) n (pull _ (pullback.snd _ _) (tw q i) n a) := by
    rw [← pull_comp]; exact congrArg (fun m => pull _ m (tw q i) n a) h
  change pull _ c.pb.isoPullback.inv (tw q i) n (pull _ (sch.map (X.homOfLE c.pv)) (tw q i) n a) = _
  rw [h2, pull_hom_inv]
private theorem pull_inv_inj (q : ℕ) (i n : ℤ) {A B : Spc} (e : A ≅ B) :
    Function.Injective (pull _ e.inv (tw q i) n) := fun x y h => by
  rw [← pull_inv_hom _ _ e n x, h, pull_inv_hom]
section ex
variable {q : ℕ} {i n : ℤ} {X : Scheme.{0}} {U V W P : X.Opens} (c : Sq U V W P)
private theorem ex1 {G : Type 1} [AddCommGroup G]
    (Dd : H (ZMod q) (pullback (sch.map (X.homOfLE c.uw)) (sch.map (X.homOfLE c.vw))) (tw q i) n →+ G)
    (E2 : ∀ z, Dd z = 0 ↔ ∃ a b, z = pull _ (pullback.fst _ _) (tw q i) n a - pull _ (pullback.snd _ _) (tw q i) n b) :
    Function.Exact (rDiff q i n c) (Dd.comp (pull _ c.pb.isoPullback.inv (tw q i) n)) := by
  intro y
  refine (E2 (pull _ c.pb.isoPullback.inv (tw q i) n y)).trans ⟨?_, ?_⟩
  · rintro ⟨a, b, h⟩
    refine ⟨(a, b), pull_inv_inj q i n c.pb.isoPullback ?_⟩
    have : rDiff q i n c (a, b) = res q i n c.pu a - res q i n c.pv b := rfl
    rw [this, map_sub, res_fst q i n c, res_snd q i n c, h]
  · rintro ⟨⟨a, b⟩, rfl⟩
    refine ⟨a, b, ?_⟩
    have : rDiff q i n c (a, b) = res q i n c.pu a - res q i n c.pv b := rfl
    rw [this, map_sub, res_fst q i n c, res_snd q i n c]
private theorem ex2
    (Dd : H (ZMod q) (pullback (sch.map (X.homOfLE c.uw)) (sch.map (X.homOfLE c.vw))) (tw q i) n →+
      Ht q (sch.obj W) (n + 1) i)
    (E3 : ∀ x, (pull _ (sch.map (X.homOfLE c.uw)) (tw q i) (n + 1) x = 0 ∧
      pull _ (sch.map (X.homOfLE c.vw)) (tw q i) (n + 1) x = 0) ↔ ∃ z, Dd z = x) :
    Function.Exact (Dd.comp (pull _ c.pb.isoPullback.inv (tw q i) n)) (rPair q i (n + 1) c) := by
  intro x
  refine Iff.trans Prod.mk_eq_zero ((E3 x).trans ⟨?_, ?_⟩)
  · rintro ⟨y, rfl⟩
    refine ⟨pull _ c.pb.isoPullback.hom (tw q i) n y, ?_⟩
    exact congrArg Dd (pull_hom_inv _ _ c.pb.isoPullback n y)
  · rintro ⟨y, rfl⟩
    exact ⟨_, rfl⟩
private theorem ex3
    (E1 : ∀ a b, pull _ (pullback.fst (sch.map (X.homOfLE c.uw)) (sch.map (X.homOfLE c.vw))) (tw q i) n a =
        pull _ (pullback.snd (sch.map (X.homOfLE c.uw)) (sch.map (X.homOfLE c.vw))) (tw q i) n b ↔
      ∃ x, pull _ (sch.map (X.homOfLE c.uw)) (tw q i) n x = a ∧ pull _ (sch.map (X.homOfLE c.vw)) (tw q i) n x = b) :
    Function.Exact (rPair q i n c) (rDiff q i n c) := by
  rintro ⟨a, b⟩
  have h0 : rDiff q i n c (a, b) = 0 ↔
      pull _ (pullback.fst (sch.map (X.homOfLE c.uw)) (sch.map (X.homOfLE c.vw))) (tw q i) n a =
        pull _ (pullback.snd (sch.map (X.homOfLE c.uw)) (sch.map (X.homOfLE c.vw))) (tw q i) n b := by
    rw [← res_fst q i n c, ← res_snd q i n c]
    have : rDiff q i n c (a, b) = res q i n c.pu a - res q i n c.pv b := rfl
    rw [this, sub_eq_zero]
    exact ⟨fun h => congrArg _ h, fun h => pull_inv_inj q i n c.pb.isoPullback h⟩
  refine h0.trans ((E1 a b).trans ⟨?_, ?_⟩)
  · rintro ⟨x, h1, h2⟩
    exact ⟨x, Prod.ext h1 h2⟩
  · rintro ⟨x, h⟩
    exact ⟨x, congrArg Prod.fst h, congrArg Prod.snd h⟩
end ex
private theorem pb_sq {X' X : Scheme.{0}} (f : X' ⟶ X) {U' V' W' P' : X'.Opens} {U V W P : X.Opens}
    (c' : Sq U' V' W' P') (c : Sq U V W P) (hU : U' ≤ f ⁻¹ᵁ U) (hV : V' ≤ f ⁻¹ᵁ V) (hW : W' ≤ f ⁻¹ᵁ W)
    (hP : P' ≤ f ⁻¹ᵁ P)
    (eu : sch.map (X'.homOfLE c'.uw) ≫ sch.map (f.resLE W W' hW) = sch.map (f.resLE U U' hU) ≫ sch.map (X.homOfLE c.uw))
    (ev : sch.map (X'.homOfLE c'.vw) ≫ sch.map (f.resLE W W' hW) = sch.map (f.resLE V V' hV) ≫ sch.map (X.homOfLE c.vw)) :
    c'.pb.isoPullback.hom ≫ pullback.map _ _ _ _ _ _ _ eu ev = sch.map (f.resLE P P' hP) ≫ c.pb.isoPullback.hom := by
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, IsPullback.isoPullback_hom_fst_assoc, Category.assoc,
      IsPullback.isoPullback_hom_fst, ← sch.map_comp, ← sch.map_comp]
    congr 1
    simp
  · rw [Category.assoc, pullback.lift_snd, IsPullback.isoPullback_hom_snd_assoc, Category.assoc,
      IsPullback.isoPullback_hom_snd, ← sch.map_comp, ← sch.map_comp]
    congr 1
    simp
private theorem nat_pull (q : ℕ) (i n : ℤ) {A A' B B' : Spc} (e : A ≅ B) (e' : A' ≅ B') (m : B' ⟶ B) (r : A' ⟶ A)
    (hs : e'.hom ≫ m = r ≫ e.hom) (x : Ht q A n i) :
    pull _ m (tw q i) n (pull _ e.inv (tw q i) n x) = pull _ e'.inv (tw q i) n (pull _ r (tw q i) n x) := by
  apply pull_inv_inj q i n e'.symm
  change pull _ e'.hom _ _ _ = pull _ e'.hom _ _ (pull _ e'.inv _ _ _)
  rw [pull_inv_hom, ← pull_comp, hs, pull_comp, pull_inv_hom]
section sys
variable {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) {J : Type} [SmallCategory J]
  (D : J ⥤ CommRingCat.{0}) (s : (Functor.const J).obj (CommRingCat.of A) ⟶ D)
  (t : D ⟶ (Functor.const J).obj (CommRingCat.of B))
end sys
section final
variable {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) {J : Type} [SmallCategory J]
  (D : J ⥤ CommRingCat.{0}) (s : (Functor.const J).obj (CommRingCat.of A) ⟶ D)
  (t : D ⟶ (Functor.const J).obj (CommRingCat.of B))
end final
end UpperTheory.Cb.OffDiagonalContinuation
end
end

set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.CohomologicalPurity
open UpperTheory UpperTheory.Cb UpperTheory.Cb.OffDiagonalContinuation
universe u
attribute [instance] Sys.g Sys.l
variable {J : Type} [SmallCategory J]
namespace UpperTheory.Cb.OffDiagonalContinuation
theorem _root_.solution (q : ℕ) (i : ℤ) : ∃ d : ∀ {X : Scheme.{0}} {U V W P : X.Opens}, Sq U V W P → ∀ n : ℤ,
    Ht q (sch.obj P) n i →+ Ht q (sch.obj W) (n + 1) i,
    (∀ {X : Scheme.{0}} {U V W P : X.Opens} (c : Sq U V W P) (n : ℤ),
      Function.Exact (rDiff q i n c) (d c n) ∧ Function.Exact (d c n) (rPair q i (n + 1) c) ∧
      Function.Exact (rPair q i n c) (rDiff q i n c)) ∧
    ∀ {X' X : Scheme.{0}} (f : X' ⟶ X) {U' V' W' P' : X'.Opens} {U V W P : X.Opens} (c' : Sq U' V' W' P')
      (c : Sq U V W P) (hU : U' ≤ f ⁻¹ᵁ U) (hV : V' ≤ f ⁻¹ᵁ V) (hW : W' ≤ f ⁻¹ᵁ W) (hP : P' ≤ f ⁻¹ᵁ P) (n : ℤ)
      (x : Ht q (sch.obj P) n i),
      pull _ (sch.map (f.resLE W W' hW)) (tw q i) (n + 1) (d c n x) =
        d c' n (pull _ (sch.map (f.resLE P P' hP)) (tw q i) n x) := by
  obtain ⟨D, hex, hnat⟩ := GlobalTheory.EtC.mayerVietoris (ZMod q) (tw q i)
  refine ⟨fun {X U V W P} c n => (D (sch.map (X.homOfLE c.uw)) (sch.map (X.homOfLE c.vw)) (c.cover _) n).comp
    (pull _ c.pb.isoPullback.inv (tw q i) n), ?_, ?_⟩
  · intro X U V W P c n
    obtain ⟨E1, E2, E3⟩ := hex (sch.map (X.homOfLE c.uw)) (sch.map (X.homOfLE c.vw)) (c.cover _) n
    exact ⟨ex1 c _ E2, ex2 c _ E3, ex3 c E1⟩
  · intro X' X f U' V' W' P' U V W P c' c hU hV hW hP n x
    have eu : sch.map (X'.homOfLE c'.uw) ≫ sch.map (f.resLE W W' hW) =
        sch.map (f.resLE U U' hU) ≫ sch.map (X.homOfLE c.uw) := by
      rw [← sch.map_comp, ← sch.map_comp]; congr 1; simp
    have ev : sch.map (X'.homOfLE c'.vw) ≫ sch.map (f.resLE W W' hW) =
        sch.map (f.resLE V V' hV) ≫ sch.map (X.homOfLE c.vw) := by
      rw [← sch.map_comp, ← sch.map_comp]; congr 1; simp
    refine (hnat _ _ _ _ _ _ _ eu ev (c'.cover _) (c.cover _) n _).trans ?_
    exact congrArg (D _ _ _ n) (nat_pull q i n _ _ _ _ (pb_sq f c' c hU hV hW hP eu ev) x)
end UpperTheory.Cb.OffDiagonalContinuation
