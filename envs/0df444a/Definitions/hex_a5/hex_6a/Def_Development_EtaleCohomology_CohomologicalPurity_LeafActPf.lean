-- Prove2me | Definitions.hex_a5.hex_6a.Def_Development_EtaleCohomology_CohomologicalPurity_LeafActPf
-- name    : Development_EtaleCohomology_CohomologicalPurity_LeafActPf
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T19:50:34.27356+00:00
-- url     : https://prove2.me/theorems/a56a1b5d-421b-4608-a312-76d9a0c6f1ec
-- title:
--   Leaf Act Pf
-- statement:
--   Definitions and structural lemmas for Leaf Act Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafActPf.lean

import Definitions.hex_a2.hex_d6.Def_Development_EtaleCohomology_CohomologicalPurity_LeafThomCut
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
namespace LateralTheory.CohomologicalPurity.Thom
namespace ActPf
variable {d : ℕ} {A : Type} [CommRing A]
def φ {U : Scheme.{0}} (s : U ⟶ Spec (CommRingCat.of A)) : A →+* Γ(U, ⊤) :=
  ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ s.appTop).hom
theorem φ_comp {V U : Scheme.{0}} (f : V ⟶ U) (s : U ⟶ Spec (CommRingCat.of A)) :
    φ (f ≫ s) = f.appTop.hom.comp (φ s) := rfl
def actV (M : Matrix (Fin d) (Fin d) A) {U : Scheme.{0}} (s : U ⟶ Spec (CommRingCat.of A))
    (v : Fin (d + 1) → Γ(U, ⊤)) : Fin (d + 1) → Γ(U, ⊤) :=
  Fin.cons (v 0) ((M.map (φ s)).mulVec (Fin.tail v))
theorem actV_mem (M : Matrix (Fin d) (Fin d) A) (hM : IsUnit M.det) {k : ℕ} (hk : k ≤ 1) {U : Scheme.{0}}
    (s : U ⟶ Spec (CommRingCat.of A)) (v : Fin (d + 1) → Γ(U, ⊤)) (p : U)
    (h : ∃ i : Fin (d + 1), k ≤ i.val ∧ p ∈ U.basicOpen (v i)) :
    ∃ i : Fin (d + 1), k ≤ i.val ∧ p ∈ U.basicOpen (actV M s v i) := by
  obtain ⟨i, hi, hp⟩ := h
  by_contra hc
  push Not at hc
  have hM' : IsUnit (M.map (φ s)).det := by
    have h := hM.map (φ s); rw [RingHom.map_det] at h; exact h
  have hz : ∀ j : Fin d, (U.Γevaluation p).hom ((M.map (φ s)).mulVec (Fin.tail v) j) = 0 := by
    intro j
    have := hc j.succ (by simp; omega)
    simp only [actV, Fin.cons_succ] at this
    exact (Scheme.evaluation_eq_zero_iff_notMem_basicOpen _ _ _ _).2 this
  have ht : ∀ j : Fin d, (U.Γevaluation p).hom (Fin.tail v j) = 0 := by
    intro j
    have hinv : (M.map (φ s))⁻¹.mulVec ((M.map (φ s)).mulVec (Fin.tail v)) = Fin.tail v := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hM', Matrix.one_mulVec]
    rw [← hinv, RingHom.map_mulVec]
    have : ((U.Γevaluation p).hom ∘ (M.map (φ s)).mulVec (Fin.tail v)) = 0 := funext hz
    rw [this, Matrix.mulVec_zero]; rfl
  cases i using Fin.cases with
  | zero =>
    have := hc 0 (by simp at hi; omega)
    simp only [actV, Fin.cons_zero] at this
    exact this hp
  | succ j =>
    exact ((Scheme.evaluation_eq_zero_iff_notMem_basicOpen _ _ _ _).1 (ht j)) hp
def actF (M : Matrix (Fin d) (Fin d) A) (hM : IsUnit M.det) {k : ℕ} (hk : k ≤ 1) {U : Scheme.{0}}
    (s : U ⟶ Spec (CommRingCat.of A)) : Vec (d + 1) k U ⥤ Vec (d + 1) k U where
  obj v := ⟨actV M s v.1, fun p => actV_mem M hM hk s v.1 p (v.2 p)⟩
  map {v w} u := ⟨u.1, fun i => by
    cases i using Fin.cases with
    | zero => simp only [actV, Fin.cons_zero]; exact u.2 0
    | succ j =>
      simp only [actV, Fin.cons_succ]
      have : Fin.tail v.1 = (u.1 : Γ(U, ⊤)) • Fin.tail w.1 := funext fun l => by
        simp only [Fin.tail, Pi.smul_apply, smul_eq_mul]; exact u.2 l.succ
      rw [this, Matrix.mulVec_smul]; rfl⟩
  map_id _ := rfl
  map_comp _ _ := rfl
theorem comp_val {N k : ℕ} {U : Scheme.{0}} {X Y Z : Vec N k U} (a : X ⟶ Y) (b : Y ⟶ Z) :
    (a ≫ b).1 = b.1 * a.1 := rfl
theorem eqToHom_val {N k : ℕ} {U : Scheme.{0}} {X Y : Vec N k U} (h : X = Y) : (eqToHom h).1 = 1 := by
  subst h; rfl
theorem actV_map (M : Matrix (Fin d) (Fin d) A) {V U : Scheme.{0}} (f : V ⟶ U) (s : U ⟶ Spec (CommRingCat.of A))
    (v : Fin (d + 1) → Γ(U, ⊤)) :
    (fun i => f.appTop.hom (actV M s v i)) = actV M (f ≫ s) (fun i => f.appTop.hom (v i)) := by
  funext i
  cases i using Fin.cases with
  | zero => simp [actV]
  | succ j =>
    simp only [actV, Fin.cons_succ]
    rw [RingHom.map_mulVec, φ_comp, Matrix.map_map]
    rfl
theorem actF_map (M : Matrix (Fin d) (Fin d) A) (hM : IsUnit M.det) {k : ℕ} (hk : k ≤ 1) {V U : Scheme.{0}}
    (f : V ⟶ U) (s : U ⟶ Spec (CommRingCat.of A)) :
    actF M hM hk s ⋙ Vec.map (d + 1) k f = Vec.map (d + 1) k f ⋙ actF M hM hk (f ≫ s) := by
  refine CategoryTheory.Functor.ext (fun v => Subtype.ext (actV_map M f s v.1)) (fun v w u => ?_)
  apply Subtype.ext
  simp only [comp_val, eqToHom_val, one_mul]
  erw [eqToHom_val, mul_one]
  rfl
def actSp (M : Matrix (Fin d) (Fin d) A) (hM : IsUnit M.det) {k : ℕ} (hk : k ≤ 1) {E : Spc}
    (a : E ⟶ Pj (d + 1) k) (b : E ⟶ sp A) : E ⟶ Pj (d + 1) k where
  app n :=
    { app := fun U => TypeCat.ofHom fun x =>
        ((show Fin (n.unop.len + 1) ⥤ Vec (d + 1) k U.unop from (a.app n).app U x) ⋙
          actF M hM hk (show U.unop ⟶ Spec (CommRingCat.of A) from (b.app n).app U x) :
          Fin (n.unop.len + 1) ⥤ Vec (d + 1) k U.unop)
      naturality := fun U U' f => by
        ext x
        have h1 := ConcreteCategory.congr_hom ((a.app n).naturality f) x
        have h2 := ConcreteCategory.congr_hom ((b.app n).naturality f) x
        refine (congrArg₂ (fun (F : Fin (n.unop.len + 1) ⥤ Vec (d + 1) k U'.unop)
          (s : U'.unop ⟶ Spec (CommRingCat.of A)) => (F ⋙ actF M hM hk s : Fin (n.unop.len + 1) ⥤ _)) h1 h2).trans ?_
        exact congrArg (fun G => (show Fin (n.unop.len + 1) ⥤ Vec (d + 1) k U.unop from (a.app n).app U x) ⋙ G)
          (actF_map M hM hk f.unop (show U.unop ⟶ Spec (CommRingCat.of A) from (b.app n).app U x)).symm }
  naturality n m f := by
    ext U x
    have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app (a.naturality f) U) x
    have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app (b.naturality f) U) x
    exact (congrArg₂ (fun (F : Fin (m.unop.len + 1) ⥤ Vec (d + 1) k U.unop)
          (s : U.unop ⟶ Spec (CommRingCat.of A)) => (F ⋙ actF M hM hk s : Fin (m.unop.len + 1) ⥤ _)) h1 h2).trans rfl
end ActPf
end LateralTheory.CohomologicalPurity.Thom


