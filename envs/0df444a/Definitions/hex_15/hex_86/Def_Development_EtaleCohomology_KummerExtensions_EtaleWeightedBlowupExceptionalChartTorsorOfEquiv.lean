-- Prove2me | Definitions.hex_15.hex_86.Def_Development_EtaleCohomology_KummerExtensions_EtaleWeightedBlowupExceptionalChartTorsorOfEquiv
-- name    : Development_EtaleCohomology_KummerExtensions_EtaleWeightedBlowupExceptionalChartTorsorOfEquiv
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T20:05:50.639349+00:00
-- url     : https://prove2.me/theorems/1586dcb0-7f3e-5e50-992f-67f301c19523
-- title:
--   Etale Weighted Blowup Exceptional Chart Torsor Of Equiv
-- statement:
--   Definitions and structural lemmas for Etale Weighted Blowup Exceptional Chart Torsor Of Equiv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerExtensions/EtaleWeightedBlowupExceptionalChartTorsorOfEquiv.lean

import Mathlib
import Definitions.hex_2a.hex_fb.Def_Development_EtaleCohomology_CohomologicalPurity_LeafWEqvLPf
import Definitions.hex_56.hex_53.Def_Development_EtaleCohomology_CohomologicalPurity_LeafWCechRec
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


set_option autoImplicit false
section
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom LateralTheory.CohomologicalPurity.Thom.ExcP.Chart
namespace WeightedBlowupChartPointUnits.Cb.etale_weighted_blowup_exceptional_chart_torsor_of_equivalence
def ringOf {A : Type} [CommRing A] {U : Scheme.{0}} (h : U ⟶ Spec (CommRingCat.of A)) : A →+* Γ(U, ⊤) :=
  ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ h.appTop).hom
def ptOf {A : Type} [CommRing A] {U : Scheme.{0}} (E : A →+* Γ(U, ⊤)) : U ⟶ Spec (CommRingCat.of A) :=
  U.toSpecΓ ≫ Spec.map (CommRingCat.ofHom E)
theorem ringOf_comp {A : Type} [CommRing A] {U V : Scheme.{0}} (f : V ⟶ U) (h : U ⟶ Spec (CommRingCat.of A)) :
    ringOf (f ≫ h) = f.appTop.hom.comp (ringOf h) := by
  rw [ringOf, ringOf, Scheme.Hom.comp_appTop]; rfl
theorem ringOf_ptOf {A : Type} [CommRing A] {U : Scheme.{0}} (E : A →+* Γ(U, ⊤)) : ringOf (ptOf E) = E := by
  have : (Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ (ptOf E).appTop = CommRingCat.ofHom E := by
    rw [ptOf, Scheme.Hom.comp_appTop, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality, Category.assoc,
      Scheme.toSpecΓ_appTop, Iso.inv_hom_id, Category.comp_id]
  rw [ringOf, this]; rfl
theorem point_ext {A : Type} [CommRing A] {U : Scheme.{0}} {h h' : U ⟶ Spec (CommRingCat.of A)}
    (e : ringOf h = ringOf h') : h = h' := by
  apply ext_to_Spec
  exact CommRingCat.hom_ext e
variable {d : ℕ} {R : Type} [CommRing R]
def unit0 {U : Scheme.{0}} (v : WVec d U) : (Γ(U, ⊤))ˣ := v.2.unit
def ratio {U : Scheme.{0}} (v : WVec d U) (k : Fin d) : Γ(U, ⊤) := v.1.1 k.succ * ((unit0 v)⁻¹ : (Γ(U, ⊤))ˣ)
theorem ratio_hom {U : Scheme.{0}} {v w : WVec d U} (a : v ⟶ w) : ratio v = ratio w := by
  funext k
  have h0 : v.1.1 0 = (a.1 : Γ(U, ⊤)) * w.1.1 0 := a.2 0
  have hu : unit0 v = a.1 * unit0 w := Units.ext h0
  have hk : v.1.1 k.succ = (a.1 : Γ(U, ⊤)) * w.1.1 k.succ := a.2 k.succ
  rw [ratio, ratio, hk, hu, mul_inv_rev, Units.val_mul]
  have : (a.1 : Γ(U, ⊤)) * ((a.1⁻¹ : (Γ(U, ⊤))ˣ) : Γ(U, ⊤)) = 1 := Units.mul_inv _
  calc _ = ((a.1 : Γ(U, ⊤)) * ((a.1⁻¹ : (Γ(U, ⊤))ˣ) : Γ(U, ⊤))) * (w.1.1 k.succ * (((unit0 w)⁻¹ : (Γ(U, ⊤))ˣ) : Γ(U, ⊤))) := by ring
    _ = _ := by rw [this, one_mul]
theorem wvec_hom_sub {U : Scheme.{0}} {v w : WVec d U} (a b : v ⟶ w) : a = b := by
  apply Subtype.ext
  apply Units.ext
  have ha : v.1.1 0 = (a.1 : Γ(U, ⊤)) * w.1.1 0 := a.2 0
  have hb : v.1.1 0 = (b.1 : Γ(U, ⊤)) * w.1.1 0 := b.2 0
  exact (unit0 w).isUnit.mul_right_cancel (ha.symm.trans hb)
theorem ratio_map {U V : Scheme.{0}} (f : V ⟶ U) (v : WVec d U) (k : Fin d) :
    ratio ((WVec.map d f).obj v) k = f.appTop.hom (ratio v k) := by
  have h : unit0 ((WVec.map d f).obj v) = Units.map (f.appTop.hom : Γ(U, ⊤) →* Γ(V, ⊤)) (unit0 v) := Units.ext rfl
  rw [ratio, ratio, h, ← map_inv, map_mul]
  rfl
def ringA {U : Scheme.{0}} (s : U ⟶ Spec (CommRingCat.of R)) (v : WVec d U) : MvPolynomial (Fin d) R →+* Γ(U, ⊤) :=
  MvPolynomial.eval₂Hom (ringOf s) (ratio v)
def ringG {U : Scheme.{0}} (u : (Γ(U, ⊤))ˣ) : LaurentPolynomial ℤ →+* Γ(U, ⊤) :=
  LaurentPolynomial.eval₂ (Int.castRingHom _) u
theorem ringA_map {U V : Scheme.{0}} (f : V ⟶ U) (s : U ⟶ Spec (CommRingCat.of R)) (v : WVec d U) :
    ringA (f ≫ s) ((WVec.map d f).obj v) = f.appTop.hom.comp (ringA s v) := by
  apply MvPolynomial.ringHom_ext
  · intro r; simp [ringA, ringOf_comp]
  · intro k; simp [ringA, ratio_map]
theorem comp_ptOf {A : Type} [CommRing A] {U V : Scheme.{0}} (f : V ⟶ U) (E : A →+* Γ(U, ⊤)) :
    f ≫ ptOf E = ptOf (f.appTop.hom.comp E) := by
  apply point_ext
  rw [ringOf_comp, ringOf_ptOf, ringOf_ptOf]
theorem ringG_map {U V : Scheme.{0}} (f : V ⟶ U) (u : (Γ(U, ⊤))ˣ) :
    ringG (Units.map (f.appTop.hom : Γ(U, ⊤) →* Γ(V, ⊤)) u) = f.appTop.hom.comp (ringG u) := by
  ext x <;> simp [ringG]
theorem simplicial_presheaf_hom_scheme_naturality_apply {E E' : Spc} (f : E ⟶ E') (n : SimplexCategoryᵒᵖ) {T T' : Scheme.{0}ᵒᵖ} (t : T ⟶ T')
    (a : (E.obj n).obj T) : (f.app n).app T' ((E.obj n).map t a) = (E'.obj n).map t ((f.app n).app T a) :=
  ConcreteCategory.congr_hom ((f.app n).naturality t) a
theorem nat_N {E E' : Spc} (f : E ⟶ E') {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) (T : Scheme.{0}ᵒᵖ)
    (a : (E.obj n).obj T) : (f.app m).app T ((E.map θ).app T a) = (E'.map θ).app T ((f.app n).app T a) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (f.naturality θ) T) a
def chn {n : SimplexCategoryᵒᵖ} {T : Scheme.{0}ᵒᵖ} (a : ((W d R).obj n).obj T) :
    ComposableArrows (WVec d T.unop) n.unop.len :=
  ((prod.fst : W d R ⟶ Wsp d).app n).app T a
def bas {n : SimplexCategoryᵒᵖ} {T : Scheme.{0}ᵒᵖ} (a : ((W d R).obj n).obj T) :
    T.unop ⟶ Spec (CommRingCat.of R) :=
  ((prod.snd : W d R ⟶ sp R).app n).app T a
theorem chn_mapT {n : SimplexCategoryᵒᵖ} {T T' : Scheme.{0}ᵒᵖ} (t : T ⟶ T') (a : ((W d R).obj n).obj T) :
    chn (((W d R).obj n).map t a) = (chn a ⋙ WVec.map d t.unop : ComposableArrows (WVec d T'.unop) n.unop.len) :=
  simplicial_presheaf_hom_scheme_naturality_apply (prod.fst : W d R ⟶ Wsp d) n t a
theorem bas_mapT {n : SimplexCategoryᵒᵖ} {T T' : Scheme.{0}ᵒᵖ} (t : T ⟶ T') (a : ((W d R).obj n).obj T) :
    bas (((W d R).obj n).map t a) = t.unop ≫ bas a :=
  simplicial_presheaf_hom_scheme_naturality_apply (prod.snd : W d R ⟶ sp R) n t a
theorem chn_mapN {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) {T : Scheme.{0}ᵒᵖ} (a : ((W d R).obj n).obj T) (i) :
    (chn (((W d R).map θ).app T a)).obj i = (chn a).obj ((SimplexCategory.toCat.map θ.unop).toFunctor.obj i) := by
  rw [chn, nat_N]; rfl
theorem bas_mapN {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) {T : Scheme.{0}ᵒᵖ} (a : ((W d R).obj n).obj T) :
    bas (((W d R).map θ).app T a) = bas a :=
  nat_N (prod.snd : W d R ⟶ sp R) θ T a
theorem ratio_chain {U : Scheme.{0}} {m : ℕ} (c : ComposableArrows (WVec d U) m) (i j : Fin (m + 1)) :
    ratio (c.obj i) = ratio (c.obj j) := by
  rcases le_total i j with h | h
  · exact ratio_hom (c.map (homOfLE h))
  · exact (ratio_hom (c.map (homOfLE h))).symm
theorem ringA_congr {U : Scheme.{0}} (s : U ⟶ Spec (CommRingCat.of R)) {v w : WVec d U} (h : ratio v = ratio w) :
    ringA s v = ringA s w := by
  rw [ringA, ringA, h]
def ptW {n : SimplexCategoryᵒᵖ} {T : Scheme.{0}ᵒᵖ} (a : ((W d R).obj n).obj T) :
    T.unop ⟶ Spec (CommRingCat.of (MvPolynomial (Fin d) R)) :=
  ptOf (ringA (bas a) ((chn a).obj 0))
theorem ptW_mapT {n : SimplexCategoryᵒᵖ} {T T' : Scheme.{0}ᵒᵖ} (t : T ⟶ T') (a : ((W d R).obj n).obj T) :
    ptW (((W d R).obj n).map t a) = t.unop ≫ ptW a := by
  rw [ptW, ptW, comp_ptOf, bas_mapT, chn_mapT, ← ringA_map]
  rfl
theorem ptW_mapN {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) {T : Scheme.{0}ᵒᵖ} (a : ((W d R).obj n).obj T) :
    ptW (((W d R).map θ).app T a) = ptW a := by
  rw [ptW, ptW, bas_mapN, chn_mapN]
  exact congrArg ptOf (ringA_congr _ (ratio_chain _ _ _))
def rW (d : ℕ) (R : Type) [CommRing R] :
    W d R ⟶ disc.obj (yoneda.obj (Spec (CommRingCat.of (MvPolynomial (Fin d) R)))) where
  app n :=
    { app := fun T => TypeCat.ofHom fun a => ptW a
      naturality := fun T T' t => by
        ext a
        exact ptW_mapT t a }
  naturality n m θ := by
    ext T a
    exact ptW_mapN θ a
def lif {S T : Scheme.{0}} (V : S.Opens) (g : T ⟶ S) (h : ∀ p, g p ∈ V) : T ⟶ V.toScheme :=
  IsOpenImmersion.lift V.ι g (by rintro _ ⟨p, rfl⟩; rw [Scheme.Opens.range_ι]; exact h p)
theorem lif_ι {S T : Scheme.{0}} (V : S.Opens) (g : T ⟶ S) (h : ∀ p, g p ∈ V) : lif V g h ≫ V.ι = g :=
  IsOpenImmersion.lift_fac _ _ _
def evS {E : Spc} {S : Scheme.{0}} (f : E ⟶ sch.obj S) (n : SimplexCategoryᵒᵖ) (T : Scheme.{0}ᵒᵖ)
    (x : (E.obj n).obj T) : T.unop ⟶ S := (f.app n).app T x
def liftOpen {E : Spc} {S : Scheme.{0}} (V : S.Opens) (f : E ⟶ sch.obj S)
    (h : ∀ (n : SimplexCategoryᵒᵖ) (T : Scheme.{0}ᵒᵖ) (x : (E.obj n).obj T) (p : T.unop), evS f n T x p ∈ V) :
    E ⟶ sch.obj V.toScheme where
  app n :=
    { app := fun T => TypeCat.ofHom fun x => lif V (evS f n T x) (h n T x)
      naturality := fun T T' t => by
        ext x
        refine (cancel_mono V.ι).1 ?_
        change lif V (evS f n T' ((E.obj n).map t x)) (h n T' _) ≫ V.ι =
          (t.unop ≫ lif V (evS f n T x) (h n T x)) ≫ V.ι
        rw [lif_ι, Category.assoc, lif_ι]
        exact simplicial_presheaf_hom_scheme_naturality_apply f n t x }
  naturality n m θ := by
    ext T x
    refine (cancel_mono V.ι).1 ?_
    change lif V (evS f m T ((E.map θ).app T x)) (h m T _) ≫ V.ι = lif V (evS f n T x) (h n T x) ≫ V.ι
    rw [lif_ι, lif_ι]
    exact nat_N f θ T x
theorem mem_basicOpen_ringOf {A : Type} [CommRing A] {U : Scheme.{0}} (h : U ⟶ Spec (CommRingCat.of A)) (p : U) (r : A) :
    p ∈ U.basicOpen (ringOf h r) ↔ r ∉ (h p).asIdeal := by
  have e : U.basicOpen (ringOf h r) = h ⁻¹ᵁ (Spec (CommRingCat.of A)).basicOpen ((Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom r) := by
    rw [Scheme.preimage_basicOpen_top]; rfl
  have hb : (Spec (CommRingCat.of A)).basicOpen ((Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom r) =
      PrimeSpectrum.basicOpen r := basicOpen_eq_of_affine (R := CommRingCat.of A) r
  rw [e, hb]
  exact Iff.rfl
theorem mem_off {A : Type} [CommRing A] {U : Scheme.{0}} (h : U ⟶ Spec (CommRingCat.of A)) (p : U) {m : ℕ}
    (x : Fin m → A) (I : Ideal A) (hI : Ideal.span (Set.range x) = I) :
    h p ∈ off A I ↔ ∃ k, p ∈ U.basicOpen (ringOf h (x k)) := by
  simp only [mem_basicOpen_ringOf]
  have key : ∀ P : PrimeSpectrum A, P ∉ PrimeSpectrum.zeroLocus (I : Set A) ↔ ∃ k, x k ∉ P.asIdeal := by
    intro P
    rw [PrimeSpectrum.mem_zeroLocus, ← hI, SetLike.coe_subset_coe, Ideal.span_le]
    simp [Set.range_subset_iff]
  exact key (h p)
abbrev Xs (d : ℕ) (R : Type) [CommRing R] : Spc := pullback (wb d R) (pr d R).hom
def xa {n : SimplexCategoryᵒᵖ} {T : Scheme.{0}ᵒᵖ} (x : ((Xs d R).obj n).obj T) : ((W d R).obj n).obj T :=
  ((pullback.fst (wb d R) (pr d R).hom).app n).app T x
theorem xa_mapT {n : SimplexCategoryᵒᵖ} {T T' : Scheme.{0}ᵒᵖ} (t : T ⟶ T') (x : ((Xs d R).obj n).obj T) :
    xa (((Xs d R).obj n).map t x) = ((W d R).obj n).map t (xa x) :=
  simplicial_presheaf_hom_scheme_naturality_apply (pullback.fst (wb d R) (pr d R).hom) n t x
theorem tail_of_X {n : SimplexCategoryᵒᵖ} {T : Scheme.{0}ᵒᵖ} (x : ((Xs d R).obj n).obj T) (i) (p : T.unop) :
    ∃ j : Fin (d + 1), 1 ≤ j.val ∧ p ∈ T.unop.basicOpen (((chn (xa x)).obj i).1.1 j) := by
  let b : ((PR (d + 1) 1 R).obj n).obj T := ((pullback.snd (wb d R) (pr d R).hom).app n).app T x
  let c1 : ComposableArrows (Vec (d + 1) 1 T.unop) n.unop.len := ((prod.fst : PR (d + 1) 1 R ⟶ Pj (d + 1) 1).app n).app T b
  have hc : ((wb d R).app n).app T (xa x) = ((pr d R).hom.app n).app T b :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
      (pullback.condition (f := wb d R) (g := (pr d R).hom)) n) T) x
  have e1 : wb d R ≫ prod.fst = prod.fst ≫ Wincl d := prod.map_fst _ _
  have e2 : (pr d R).hom ≫ (prod.fst : PR (d + 1) 0 R ⟶ _) = prod.fst ≫ Pj.incl (d + 1) := prod.map_fst _ _
  have key : ((Wincl d).app n).app T (chn (xa x)) = ((Pj.incl (d + 1)).app n).app T c1 := by
    calc ((Wincl d).app n).app T (chn (xa x))
        = ((prod.fst ≫ Wincl d).app n).app T (xa x) := rfl
      _ = ((wb d R ≫ prod.fst).app n).app T (xa x) := by rw [e1]
      _ = ((prod.fst : PR (d + 1) 0 R ⟶ _).app n).app T (((wb d R).app n).app T (xa x)) := rfl
      _ = ((prod.fst : PR (d + 1) 0 R ⟶ _).app n).app T (((pr d R).hom.app n).app T b) := by rw [hc]
      _ = (((pr d R).hom ≫ (prod.fst : PR (d + 1) 0 R ⟶ _)).app n).app T b := rfl
      _ = ((prod.fst ≫ Pj.incl (d + 1)).app n).app T b := by rw [e2]; rfl
  have h2 : ((chn (xa x)).obj i).1 = (Vec.incl (d + 1) T.unop).obj (c1.obj i) :=
    congrArg (fun K : ComposableArrows (Vec (d + 1) 0 T.unop) n.unop.len => K.obj i) key
  have hv : ((chn (xa x)).obj i).1.1 = (c1.obj i).1 := congrArg Subtype.val h2
  obtain ⟨j, hj, hp⟩ := (c1.obj i).2 p
  exact ⟨j, hj, by rw [hv]; exact hp⟩
theorem ptW_mem (I : Ideal (MvPolynomial (Fin d) R)) (hI : Ideal.span (Set.range MvPolynomial.X) = I)
    {n : SimplexCategoryᵒᵖ} {T : Scheme.{0}ᵒᵖ} (x : ((Xs d R).obj n).obj T) (p : T.unop) :
    ptW (xa x) p ∈ off (MvPolynomial (Fin d) R) I := by
  rw [mem_off _ p MvPolynomial.X I hI]
  obtain ⟨j, hj, hp⟩ := tail_of_X x 0 p
  obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 (show j ≠ 0 by rintro rfl; simp at hj)
  refine ⟨k, ?_⟩
  have hu : p ∈ T.unop.basicOpen ((((unit0 ((chn (xa x)).obj 0))⁻¹ : (Γ(T.unop, ⊤))ˣ) : Γ(T.unop, ⊤))) := by
    rw [Scheme.basicOpen_of_isUnit _ (Units.isUnit _)]; trivial
  rw [ptW, ringOf_ptOf, ringA, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X, ratio, Scheme.basicOpen_mul]
  exact ⟨hp, hu⟩
def rX (I : Ideal (MvPolynomial (Fin d) R)) (hI : Ideal.span (Set.range MvPolynomial.X) = I) :
    Xs d R ⟶ sch.obj (Uo d R I) :=
  liftOpen (off (MvPolynomial (Fin d) R) I) (pullback.fst (wb d R) (pr d R).hom ≫ rW d R)
    fun _ _ x p => ptW_mem I hI x p
def tPt {n : SimplexCategoryᵒᵖ} {T : Scheme.{0}ᵒᵖ} (a : ((W d R).obj n).obj T) : T.unop ⟶ Gm :=
  ptOf (ringG (unit0 ((chn a).obj 0)))
theorem tPt_mapT {n : SimplexCategoryᵒᵖ} {T T' : Scheme.{0}ᵒᵖ} (t : T ⟶ T') (a : ((W d R).obj n).obj T) :
    tPt (((W d R).obj n).map t a) = t.unop ≫ tPt a := by
  rw [tPt, tPt, comp_ptOf, chn_mapT, ← ringG_map]
  rfl
def gX (I : Ideal (MvPolynomial (Fin d) R)) (hI : Ideal.span (Set.range MvPolynomial.X) = I) :
    (Xs d R).obj (op (SimplexCategory.mk 0)) ⟶ yoneda.obj (Uo d R I ⨯ Gm) where
  app T := TypeCat.ofHom fun x => prod.lift (evS (rX I hI) _ T x) (tPt (xa x))
  naturality T T' t := by
    ext x
    change prod.lift (evS (rX I hI) _ T' (((Xs d R).obj _).map t x)) (tPt (xa (((Xs d R).obj _).map t x))) =
      t.unop ≫ prod.lift (evS (rX I hI) _ T x) (tPt (xa x))
    rw [prod.comp_lift, xa_mapT, tPt_mapT]
    congr 1
    exact simplicial_presheaf_hom_scheme_naturality_apply (rX I hI) _ t x
abbrev evF (n : SimplexCategoryᵒᵖ) (T : Scheme.{0}ᵒᵖ) : Spc ⥤ Type :=
  (evaluation _ _).obj n ⋙ (evaluation _ _).obj T
def wv {U : Scheme.{0}} (τ : (Γ(U, ⊤))ˣ) (x : Fin d → Γ(U, ⊤)) : WVec d U :=
  ⟨⟨Fin.cons (τ : Γ(U, ⊤)) (fun k => (τ : Γ(U, ⊤)) * x k), fun p => ⟨0, Nat.zero_le _, by
    rw [Fin.cons_zero, Scheme.basicOpen_of_isUnit _ τ.isUnit]; trivial⟩⟩, by
    change IsUnit ((Fin.cons (τ : Γ(U, ⊤)) (fun k => (τ : Γ(U, ⊤)) * x k) : Fin (d + 1) → Γ(U, ⊤)) 0)
    rw [Fin.cons_zero]; exact τ.isUnit⟩
def chainW {U : Scheme.{0}} {m : ℕ} (τ : Fin (m + 1) → (Γ(U, ⊤))ˣ) (x : Fin d → Γ(U, ⊤)) :
    ComposableArrows (WVec d U) m where
  obj i := wv (τ i) x
  map {i j} _ := ⟨τ i * (τ j)⁻¹, fun l => by
    refine Fin.cases ?_ (fun k => ?_) l
    · change (Fin.cons (τ i : Γ(U, ⊤)) (fun k => (τ i : Γ(U, ⊤)) * x k) : Fin (d + 1) → Γ(U, ⊤)) 0 =
        ((τ i * (τ j)⁻¹ : (Γ(U, ⊤))ˣ) : Γ(U, ⊤)) *
          (Fin.cons (τ j : Γ(U, ⊤)) (fun k => (τ j : Γ(U, ⊤)) * x k) : Fin (d + 1) → Γ(U, ⊤)) 0
      rw [Fin.cons_zero, Fin.cons_zero, Units.val_mul, mul_assoc, Units.inv_mul, mul_one]
    · change (Fin.cons (τ i : Γ(U, ⊤)) (fun k => (τ i : Γ(U, ⊤)) * x k) : Fin (d + 1) → Γ(U, ⊤)) k.succ =
        ((τ i * (τ j)⁻¹ : (Γ(U, ⊤))ˣ) : Γ(U, ⊤)) *
          (Fin.cons (τ j : Γ(U, ⊤)) (fun k => (τ j : Γ(U, ⊤)) * x k) : Fin (d + 1) → Γ(U, ⊤)) k.succ
      rw [Fin.cons_succ, Fin.cons_succ, Units.val_mul, mul_assoc, ← mul_assoc _ (τ j : Γ(U, ⊤)), Units.inv_mul, one_mul]⟩
  map_id _ := wvec_hom_sub _ _
  map_comp _ _ := wvec_hom_sub _ _
def chainL {U : Scheme.{0}} {m : ℕ} (c : ComposableArrows (WVec d U) m)
    (h : ∀ i (p : U), ∃ j : Fin (d + 1), 1 ≤ j.val ∧ p ∈ U.basicOpen ((c.obj i).1.1 j)) :
    ComposableArrows (Vec (d + 1) 1 U) m where
  obj i := ⟨(c.obj i).1.1, h i⟩
  map f := c.map f
  map_id i := c.map_id i
  map_comp f g := c.map_comp f g
def unitOf {U : Scheme.{0}} (q : U ⟶ Gm) : (Γ(U, ⊤))ˣ :=
  Units.map (ringOf q : LaurentPolynomial ℤ →* Γ(U, ⊤)) (LaurentPolynomial.isUnit_T 1).unit
end WeightedBlowupChartPointUnits.Cb.etale_weighted_blowup_exceptional_chart_torsor_of_equivalence
end
end


