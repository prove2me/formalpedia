-- Prove2me | Definitions.hex_c3.hex_bf.Def_Development_EtaleCohomology_CohomologicalPurity_WeightedVectorLaurentEvalHomTOne
-- name    : Development_EtaleCohomology_CohomologicalPurity_WeightedVectorLaurentEvalHomTOne
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T20:05:43.984731+00:00
-- url     : https://prove2.me/theorems/c3bf7157-da1f-5e4e-bd0c-0463dfc40bbf
-- title:
--   Weighted Vector Laurent Eval Hom TOne
-- statement:
--   Definitions and structural lemmas for Weighted Vector Laurent Eval Hom TOne, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/WeightedVectorLaurentEvalHomTOne.lean

import Definitions.hex_56.hex_53.Def_Development_EtaleCohomology_CohomologicalPurity_LeafWCechRec
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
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
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
namespace LateralTheory.CohomologicalPurity.Thom.ExcP.Chart.ExcisionChartRatio
def toS {U : Scheme.{0}} {A : Type} [CommRing A] (φ : A →+* Γ(U, ⊤)) : U ⟶ Spec (CommRingCat.of A) :=
  U.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ)
def ofS {U : Scheme.{0}} {A : Type} [CommRing A] (f : U ⟶ Spec (CommRingCat.of A)) : A →+* Γ(U, ⊤) :=
  ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ f.appTop).hom
theorem ofS_toS {U : Scheme.{0}} {A : Type} [CommRing A] (φ : A →+* Γ(U, ⊤)) : ofS (toS φ) = φ := by
  have h := Scheme.ΓSpecIso_naturality (R := CommRingCat.of A) (S := Γ(U, ⊤)) (CommRingCat.ofHom φ)
  have e : (Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ (toS φ).appTop = CommRingCat.ofHom φ := by
    rw [toS, Scheme.Hom.comp_appTop, Scheme.toSpecΓ_appTop, h, ← Category.assoc,
      Iso.inv_hom_id, Category.id_comp]
  unfold ofS; rw [e]; rfl
theorem toS_ofS {U : Scheme.{0}} {A : Type} [CommRing A] (f : U ⟶ Spec (CommRingCat.of A)) : toS (ofS f) = f := by
  unfold toS ofS
  rw [CommRingCat.ofHom_hom, Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc, toSpecΓ_SpecMap_ΓSpecIso_inv,
    Category.comp_id]
theorem ofS_comp {V U : Scheme.{0}} {A : Type} [CommRing A] (h : V ⟶ U) (f : U ⟶ Spec (CommRingCat.of A)) :
    ofS (h ≫ f) = h.appTop.hom.comp (ofS f) := by
  unfold ofS; rw [Scheme.Hom.comp_appTop]; rfl
theorem comp_toS {V U : Scheme.{0}} {A : Type} [CommRing A] (h : V ⟶ U) (φ : A →+* Γ(U, ⊤)) :
    h ≫ toS φ = toS (h.appTop.hom.comp φ) := by
  rw [← toS_ofS (h ≫ toS φ), ofS_comp, ofS_toS]
theorem laurent_ext {A S : Type} [CommRing A] [CommRing S] {f g : LaurentPolynomial A →+* S}
    (hC : f.comp LaurentPolynomial.C = g.comp LaurentPolynomial.C) (hT : f (LaurentPolynomial.T 1) = g (LaurentPolynomial.T 1)) :
    f = g := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X : Polynomial A))
  apply Polynomial.ringHom_ext
  · intro a
    have := RingHom.congr_fun hC a
    simpa [LaurentPolynomial.algebraMap_eq_toLaurent] using this
  · simpa [LaurentPolynomial.algebraMap_eq_toLaurent] using hT
abbrev ev (n : SimplexCategoryᵒᵖ) (U : Scheme.{0}ᵒᵖ) : Spc ⥤ Type := (evaluation _ _).obj n ⋙ (evaluation _ _).obj U
variable {d : ℕ}
def ratio {U : Scheme.{0}} (v : WVec d U) (k : Fin d) : Γ(U, ⊤) := v.1.1 k.succ * ↑(v.2.unit⁻¹)
theorem ratio_spec {U : Scheme.{0}} (v : WVec d U) (k : Fin d) : ratio v k * v.1.1 0 = v.1.1 k.succ := by
  rw [ratio, mul_assoc, IsUnit.val_inv_mul, mul_one]
theorem ratio_unique {U : Scheme.{0}} (v : WVec d U) (k : Fin d) (r : Γ(U, ⊤)) (h : r * v.1.1 0 = v.1.1 k.succ) :
    ratio v k = r := by
  rw [← v.2.mul_left_inj, ratio_spec, h]
theorem ratio_hom {U : Scheme.{0}} {v w : WVec d U} (u : v ⟶ w) : ratio v = ratio w := by
  funext k
  apply ratio_unique
  have h0 := u.2 0
  have hk := u.2 k.succ
  change v.1.1 0 = _ at h0
  change v.1.1 k.succ = _ at hk
  rw [h0, hk, ← ratio_spec w k]; ring
instance {U : Scheme.{0}} (v w : WVec d U) : Subsingleton (v ⟶ w) where
  allEq u u' := by
    apply Subtype.ext; apply Units.ext
    have h := (u.2 0).symm.trans (u'.2 0)
    exact w.2.mul_left_inj.1 h
theorem ratio_map {V U : Scheme.{0}} (f : V ⟶ U) (v : WVec d U) (k : Fin d) :
    ratio ((WVec.map d f).obj v) k = f.appTop.hom (ratio v k) := by
  apply ratio_unique
  change f.appTop.hom (ratio v k) * f.appTop.hom (v.1.1 0) = f.appTop.hom (v.1.1 k.succ)
  rw [← map_mul, ratio_spec]
theorem chain_ratio {U : Scheme.{0}} {n : ℕ} (c : ComposableArrows (WVec d U) n) (j : Fin (n + 1)) :
    ratio (c.obj j) = ratio (c.obj 0) :=
  (ratio_hom (c.map (homOfLE (Fin.zero_le j)))).symm
variable {R : Type} [CommRing R]
def rhom {U : Scheme.{0}} (v : WVec d U) (s : R →+* Γ(U, ⊤)) : MvPolynomial (Fin d) R →+* Γ(U, ⊤) :=
  MvPolynomial.eval₂Hom s (ratio v)
def ghom {U : Scheme.{0}} (v : WVec d U) (s : R →+* Γ(U, ⊤)) :
    LaurentPolynomial (MvPolynomial (Fin d) R) →+* Γ(U, ⊤) :=
  LaurentPolynomial.eval₂ (rhom v s) v.2.unit
theorem rhom_congr {U : Scheme.{0}} {v v' : WVec d U} (h : ratio v = ratio v') (s : R →+* Γ(U, ⊤)) :
    rhom v s = rhom v' s := by simp only [rhom, h]
theorem rhom_map {V U : Scheme.{0}} (f : V ⟶ U) (v : WVec d U) (s : R →+* Γ(U, ⊤)) :
    rhom ((WVec.map d f).obj v) (f.appTop.hom.comp s) = f.appTop.hom.comp (rhom v s) := by
  apply MvPolynomial.ringHom_ext
  · intro r; simp [rhom]
  · intro k; simp [rhom, ratio_map]
theorem ghom_C {U : Scheme.{0}} (v : WVec d U) (s : R →+* Γ(U, ⊤)) :
    (ghom v s).comp LaurentPolynomial.C = rhom v s := by
  exact RingHom.ext fun a => LaurentPolynomial.eval₂_C _ _ a
theorem weighted_vector_laurent_eval_hom_T_one {U : Scheme.{0}} (v : WVec d U) (s : R →+* Γ(U, ⊤)) :
    ghom v s (LaurentPolynomial.T 1) = v.1.1 0 := by
  rw [ghom, LaurentPolynomial.eval₂_T, zpow_one, IsUnit.unit_spec]
theorem ghom_map {V U : Scheme.{0}} (f : V ⟶ U) (v : WVec d U) (s : R →+* Γ(U, ⊤)) :
    ghom ((WVec.map d f).obj v) (f.appTop.hom.comp s) = f.appTop.hom.comp (ghom v s) := by
  apply laurent_ext
  · rw [ghom_C, RingHom.comp_assoc, ghom_C, rhom_map]
  · rw [weighted_vector_laurent_eval_hom_T_one, RingHom.comp_apply, weighted_vector_laurent_eval_hom_T_one]; rfl
variable (d R) in
abbrev AP : Type := MvPolynomial (Fin d) R
section elems
variable {n : SimplexCategoryᵒᵖ} {U : Scheme.{0}ᵒᵖ}
abbrev cW (w : ((W d R).obj n).obj U) : ComposableArrows (WVec d U.unop) n.unop.len :=
  ((prod.fst : W d R ⟶ Wsp d).app n).app U w
abbrev sW (w : ((W d R).obj n).obj U) : U.unop ⟶ Spec (CommRingCat.of R) :=
  ((prod.snd : W d R ⟶ sp R).app n).app U w
theorem cW_natU {V : Scheme.{0}ᵒᵖ} (f : U ⟶ V) (w : ((W d R).obj n).obj U) :
    cW (((W d R).obj n).map f w) = (((Wsp d).obj n).map f (cW w) : ComposableArrows (WVec d V.unop) _) :=
  ConcreteCategory.congr_hom (((prod.fst : W d R ⟶ Wsp d).app n).naturality f) w
theorem sW_natU {V : Scheme.{0}ᵒᵖ} (f : U ⟶ V) (w : ((W d R).obj n).obj U) :
    sW (((W d R).obj n).map f w) = f.unop ≫ sW w :=
  ConcreteCategory.congr_hom (((prod.snd : W d R ⟶ sp R).app n).naturality f) w
theorem cW_natn {m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) (w : ((W d R).obj n).obj U) :
    cW (((W d R).map θ).app U w) = (((Wsp d).map θ).app U (cW w) : ComposableArrows (WVec d U.unop) _) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app ((prod.fst : W d R ⟶ Wsp d).naturality θ) U) w
theorem sW_natn {m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) (w : ((W d R).obj n).obj U) :
    sW (((W d R).map θ).app U w) = sW w :=
  ConcreteCategory.congr_hom (NatTrans.congr_app ((prod.snd : W d R ⟶ sp R).naturality θ) U) w
end elems
variable (d R) in

def rW : W d R ⟶ disc.obj (yoneda.obj (Spec (CommRingCat.of (AP d R)))) where
  app n :=
    { app := fun U => TypeCat.ofHom fun w => toS (rhom ((cW w).obj 0) (ofS (sW w)))
      naturality := fun U V f => by
        ext w
        change toS (rhom ((cW (((W d R).obj n).map f w)).obj 0) (ofS (sW (((W d R).obj n).map f w)))) =
          f.unop ≫ toS (rhom ((cW w).obj 0) (ofS (sW w)))
        rw [cW_natU, sW_natU, ofS_comp, comp_toS, ← rhom_map]
        rfl }
  naturality n m θ := by
    ext U w
    change toS (rhom ((cW (((W d R).map θ).app U w)).obj 0) (ofS (sW (((W d R).map θ).app U w)))) =
      toS (rhom ((cW w).obj 0) (ofS (sW w)))
    rw [cW_natn, sW_natn]
    exact congrArg toS (rhom_congr (chain_ratio (cW w) _) _)
variable (d R) in

def gW : (W d R).obj (op (SimplexCategory.mk 0)) ⟶
    yoneda.obj (Spec (CommRingCat.of (LaurentPolynomial (AP d R)))) where
  app U := TypeCat.ofHom fun w => toS (ghom ((cW w).obj 0) (ofS (sW w)))
  naturality U V f := by
    ext w
    change toS (ghom ((cW (((W d R).obj _).map f w)).obj 0) (ofS (sW (((W d R).obj _).map f w)))) =
      f.unop ≫ toS (ghom ((cW w).obj 0) (ofS (sW w)))
    rw [cW_natU, sW_natU, ofS_comp, comp_toS, ← ghom_map]
    rfl
end LateralTheory.CohomologicalPurity.Thom.ExcP.Chart.ExcisionChartRatio
namespace LateralTheory.CohomologicalPurity.Thom.ExcP.Chart
end LateralTheory.CohomologicalPurity.Thom.ExcP.Chart


