-- Prove2me | Definitions.hex_30.hex_de.Def_Development_EtaleCohomology_CohomologicalPurity_LeafDictPf
-- name    : Development_EtaleCohomology_CohomologicalPurity_LeafDictPf
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T19:38:28.746241+00:00
-- url     : https://prove2.me/theorems/30de2f10-9c17-4833-bc66-82314cbc13b1
-- title:
--   Leaf Dict Pf
-- statement:
--   Definitions and structural lemmas for Leaf Dict Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafDictPf.lean

import Definitions.hex_a6.hex_fe.Def_Development_EtaleCohomology_CohomologicalPurity_LeafClCut
import Definitions.hex_ac.hex_10.Def_Development_EtaleCohomology_KummerTheory_FlasquePf
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_44.hex_73.Thm_LateralTheory_CohomologicalPurity_Cl_mem_Zc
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


set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
namespace LateralTheory.CohomologicalPurity.DictPf
abbrev Qp {X : Scheme.{0}} (U : X.Opens) : PSh := pushout (yoneda.map U.ι) (yoneda.map U.ι)
abbrev Qmap {X' X : Scheme.{0}} (f : X' ⟶ X) (U' : X'.Opens) (U : X.Opens) (h : U' ≤ f ⁻¹ᵁ U) : Qp U' ⟶ Qp U :=
  pushout.map _ _ _ _ (yoneda.map f) (yoneda.map f) (yoneda.map (f.resLE U U' h))
    (by rw [← Functor.map_comp, ← Functor.map_comp, Scheme.Hom.resLE_comp_ι])
    (by rw [← Functor.map_comp, ← Functor.map_comp, Scheme.Hom.resLE_comp_ι])
def ev {R : Type} [CommRing R] {G : Shv R} {X : Scheme.{0}} (m : (free R).obj (yoneda.obj X) ⟶ G) : Sec G X :=
  (m.hom.app (op X)).hom (freeGen R (yoneda.obj X) X (𝟙 X))
def LeafEv : Prop := ∀ (R : Type) [CommRing R] (G : Shv R) (X : Scheme.{0}),
  Function.Injective (ev (R := R) (G := G) (X := X)) ∧
  (∀ m m' : (free R).obj (yoneda.obj X) ⟶ G, ev (m + m') = ev m + ev m') ∧
  ∀ (Y : Scheme.{0}) (f : Y ⟶ X) (m : (free R).obj (yoneda.obj X) ⟶ G),
    ev ((free R).map (yoneda.map f) ≫ m) = Sec.res f (ev m)
def LeafPair : Prop := ∀ (R : Type) [CommRing R] (G : Shv R) (X : Scheme.{0}) (U : X.Opens),
  (∀ s s' : Sec G X, Sec.res U.ι s = Sec.res U.ι s' → ∃ m : (free R).obj (Qp U) ⟶ G,
    ev ((free R).map (pushout.inl _ _) ≫ m) = s ∧ ev ((free R).map (pushout.inr _ _) ≫ m) = s') ∧
  ∀ m m' : (free R).obj (Qp U) ⟶ G, (free R).map (pushout.inl _ _) ≫ m = (free R).map (pushout.inl _ _) ≫ m' →
    (free R).map (pushout.inr _ _) ≫ m = (free R).map (pushout.inr _ _) ≫ m' → m = m'
def LeafDbl : Prop := ∃ e : ∀ {X : Scheme.{0}} (U : X.Opens), disc.obj (Qp U) ≅ dbl (opn U),
  (∀ {X : Scheme.{0}} (U : X.Opens), disc.map (pushout.inl _ _) ≫ (e U).hom = dbl.inl (opn U)) ∧
  (∀ {X : Scheme.{0}} (U : X.Opens), disc.map (pushout.inr _ _) ≫ (e U).hom = dbl.inr (opn U)) ∧
  ∀ {X' X : Scheme.{0}} (f : X' ⟶ X) (U' : X'.Opens) (U : X.Opens) (h : U' ≤ f ⁻¹ᵁ U),
    disc.map (Qmap f U' U h) ≫ (e U).hom = (e U').hom ≫ dbl.map (opnMap f U' U h)
theorem ev_comp {R : Type} [CommRing R] {G G' : Shv R} {X : Scheme.{0}} (m : (free R).obj (yoneda.obj X) ⟶ G)
    (g : G ⟶ G') : ev (m ≫ g) = Sec.map g (ev m) := rfl
section
variable {R : Type} [CommRing R] (hE : LeafEv) (hP : LeafPair)
include hE
theorem ev_zero {G : Shv R} {X : Scheme.{0}} : ev (0 : (free R).obj (yoneda.obj X) ⟶ G) = 0 := by
  have h := (hE R G X).2.1 0 0
  rw [add_zero] at h
  simpa using h
theorem eq_zero_of_ev {G : Shv R} {X : Scheme.{0}} (m : (free R).obj (yoneda.obj X) ⟶ G) (h : ev m = 0) : m = 0 :=
  (hE R G X).1 (h.trans (ev_zero hE).symm)
include hP
theorem ext_ev {G : Shv R} {X : Scheme.{0}} {U : X.Opens} (m m' : (free R).obj (Qp U) ⟶ G)
    (h1 : ev ((free R).map (pushout.inl _ _) ≫ m) = ev ((free R).map (pushout.inl _ _) ≫ m'))
    (h2 : ev ((free R).map (pushout.inr _ _) ≫ m) = ev ((free R).map (pushout.inr _ _) ≫ m')) : m = m' :=
  (hP R G X U).2 m m' ((hE R G X).1 h1) ((hE R G X).1 h2)
end
theorem sres_zero {R : Type} [CommRing R] {G : Shv R} {X Y : Scheme.{0}} (f : Y ⟶ X) : Sec.res f (0 : Sec G X) = 0 :=
  map_zero (G.obj.map f.op).hom
theorem smap_zero {R : Type} [CommRing R] {G G' : Shv R} (g : G ⟶ G') {X : Scheme.{0}} :
    Sec.map g (0 : Sec G X) = 0 := map_zero (g.hom.app (op X)).hom
def mk (hP : LeafPair) {R : Type} [CommRing R] {G : Shv R} {X : Scheme.{0}} (U : X.Opens) (s s' : Sec G X)
    (h : Sec.res U.ι s = Sec.res U.ι s') : (free R).obj (Qp U) ⟶ G := ((hP R G X U).1 s s' h).choose
theorem mk_l (hP : LeafPair) {R : Type} [CommRing R] {G : Shv R} {X : Scheme.{0}} (U : X.Opens) (s s' : Sec G X)
    (h : Sec.res U.ι s = Sec.res U.ι s') : ev ((free R).map (pushout.inl _ _) ≫ mk hP U s s' h) = s :=
  ((hP R G X U).1 s s' h).choose_spec.1
theorem mk_r (hP : LeafPair) {R : Type} [CommRing R] {G : Shv R} {X : Scheme.{0}} (U : X.Opens) (s s' : Sec G X)
    (h : Sec.res U.ι s = Sec.res U.ι s') : ev ((free R).map (pushout.inr _ _) ≫ mk hP U s s' h) = s' :=
  ((hP R G X U).1 s s' h).choose_spec.2
abbrev KK (q : ℕ) (i : ℤ) : Cx (ZMod q) := res (ZMod q) (tw q i)
section
variable (hD : Cl.LeafDisc) (hE : LeafEv) (hP : LeafPair) (hB : LeafDbl) (q : ℕ) (n i : ℤ)
def clD := (hD (ZMod q) (KK q i) n).choose
theorem clD_add (P : PSh) (a b : (free (ZMod q)).obj P ⟶ (KK q i).X n) (ha : a ≫ (KK q i).d n (n + 1) = 0)
    (hb : b ≫ (KK q i).d n (n + 1) = 0) : clD hD q n i P (a + b) = clD hD q n i P a + clD hD q n i P b :=
  (hD (ZMod q) (KK q i) n).choose_spec.1 P a b ha hb
def eD : ∀ {X : Scheme.{0}} (U : X.Opens), disc.obj (Qp U) ≅ dbl (opn U) := hB.choose
theorem eD_r {X : Scheme.{0}} (U : X.Opens) : disc.map (pushout.inr _ _) ≫ (eD hB U).hom = dbl.inr (opn U) :=
  hB.choose_spec.2.1 U
theorem zc_res {X : Scheme.{0}} {U : X.Opens} (a : Cl.Zc (KK q i) U n) : Sec.res U.ι a.1 = Sec.res U.ι 0 := by
  rw [((Cl.mem_Zc _).1 a.2).1, sres_zero]
def Mz {X : Scheme.{0}} (U : X.Opens) (a : Cl.Zc (KK q i) U n) : (free (ZMod q)).obj (Qp U) ⟶ (KK q i).X n :=
  mk hP U a.1 0 (zc_res q n i a)
theorem cl_zero (P : PSh) : clD hD q n i P 0 = 0 := by
  have h := clD_add hD q n i P 0 0 zero_comp zero_comp
  rw [add_zero] at h
  simpa using h
include hE hP in
theorem coc {X : Scheme.{0}} {U : X.Opens} {k : ℤ} (m : (free (ZMod q)).obj (Qp U) ⟶ (KK q i).X k)
    (h1 : Sec.map ((KK q i).d k (k + 1)) (ev ((free _).map (pushout.inl _ _) ≫ m)) = 0)
    (h2 : Sec.map ((KK q i).d k (k + 1)) (ev ((free _).map (pushout.inr _ _) ≫ m)) = 0) :
    m ≫ (KK q i).d k (k + 1) = 0 := by
  apply ext_ev hE hP
  · rw [comp_zero, ev_zero hE, ← Category.assoc, ev_comp, h1]
  · rw [comp_zero, ev_zero hE, ← Category.assoc, ev_comp, h2]
include hE in
theorem Mz_coc {X : Scheme.{0}} {U : X.Opens} (a : Cl.Zc (KK q i) U n) : Mz hP q n i U a ≫ (KK q i).d n (n + 1) = 0 :=
  coc hE hP q i _ (by unfold Mz; rw [mk_l]; exact ((Cl.mem_Zc _).1 a.2).2) (by unfold Mz; rw [mk_r, smap_zero])
theorem pull_cl (P' P : PSh) (f : P' ⟶ P) (m : (free (ZMod q)).obj P ⟶ (KK q i).X n) (hm : m ≫ (KK q i).d n (n + 1) = 0) :
    pull _ (disc.map f) (tw q i) n (clD hD q n i P m) = clD hD q n i P' ((free _).map f ≫ m) :=
  (hD (ZMod q) (KK q i) n).choose_spec.2.2.2 P' P f m hm
def clsV {X : Scheme.{0}} (U : X.Opens) (a : Cl.Zc (KK q i) U n) : Ht q (dbl (opn U)) n i :=
  pull _ (eD hB U).inv (tw q i) n (clD hD q n i (Qp U) (Mz hP q n i U a))
theorem inr_inv {X : Scheme.{0}} (U : X.Opens) : dbl.inr (opn U) ≫ (eD hB U).inv = disc.map (pushout.inr _ _) := by
  exact (Iso.comp_inv_eq _).2 (eD_r hB U).symm
include hE in
theorem clsV_mem {X : Scheme.{0}} (U : X.Opens) (a : Cl.Zc (KK q i) U n) : clsV hD hP hB q n i U a ∈ Hs q (opn U) n i := by
  change pull _ (dbl.inr (opn U)) (tw q i) n (pull _ (eD hB U).inv (tw q i) n _) = 0
  rw [← pull_comp, inr_inv]
  erw [pull_cl hD q n i (yoneda.obj X) (Qp U) (pushout.inr _ _) _ (Mz_coc hE hP q n i a)]
  have : (free (ZMod q)).map (pushout.inr _ _) ≫ Mz hP q n i U a = 0 := by
    apply eq_zero_of_ev hE
    unfold Mz; rw [mk_r]
  rw [this, cl_zero]
  rfl
include hE in
theorem Mz_add {X : Scheme.{0}} {U : X.Opens} (a b : Cl.Zc (KK q i) U n) :
    Mz hP q n i U (a + b) = Mz hP q n i U a + Mz hP q n i U b := by
  apply ext_ev hE hP
  · rw [Preadditive.comp_add, (hE _ _ _).2.1]; unfold Mz; rw [mk_l, mk_l, mk_l]; try rfl
  · rw [Preadditive.comp_add, (hE _ _ _).2.1]; unfold Mz; rw [mk_r, mk_r, mk_r, add_zero]
include hD hE hP hB
def cls {X : Scheme.{0}} (U : X.Opens) : Cl.Zc (KK q i) U n →+ Hs q (opn U) n i :=
  AddMonoidHom.mk' (fun a => ⟨clsV hD hP hB q n i U a, clsV_mem hD hE hP hB q n i U a⟩) (fun a b => by
    apply Subtype.ext
    show clsV hD hP hB q n i U (a + b) = clsV hD hP hB q n i U a + clsV hD hP hB q n i U b
    unfold clsV
    rw [Mz_add hE hP q n i a b, clD_add hD q n i _ _ _ (Mz_coc hE hP q n i a) (Mz_coc hE hP q n i b), map_add])
end
end LateralTheory.CohomologicalPurity.DictPf


