-- Prove2me | Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
-- name    : Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T09:13:55.057298+00:00
-- url     : https://prove2.me/theorems/d479ab80-25ca-4e09-9369-c5585b9dd1fb
-- title:
--   Cls Lin Comb Single
-- statement:
--   Definitions and structural lemmas for Cls Lin Comb Single, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ClsLinCombSingle.lean

import Mathlib
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Theorems.hex_8d.hex_80.Thm_GlobalTheory_PolBaseChange_lbIso_refl
import Theorems.hex_ca.hex_11.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_chartPull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_d9.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gen_chartPull
import Theorems.hex_9c.hex_de.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_cocycle
import Theorems.hex_1c.hex_d0.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_div
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
import Theorems.hex_c1.hex_4c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_unit_ext
import Theorems.hex_51.hex_e3.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_div
import Theorems.hex_7b.hex_1d.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_triv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
namespace GlobalTheory.CechPic
variable {X Y Z : Scheme.{0}}
def tens (A B : LB X) : LB X where
  ι := A.ι × B.ι
  U := fun p => A.U p.1 ⊓ B.U p.2
  g := fun p q =>
    res (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left) :
      A.U p.1 ⊓ B.U p.2 ⊓ (A.U q.1 ⊓ B.U q.2) ≤ A.U p.1 ⊓ A.U q.1) (A.g p.1 q.1) *
    res (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right) :
      A.U p.1 ⊓ B.U p.2 ⊓ (A.U q.1 ⊓ B.U q.2) ≤ B.U p.2 ⊓ B.U q.2) (B.g p.2 q.2)
def dual (A : LB X) : LB X where
  ι := A.ι
  U := A.U
  g := fun i j => (A.g i j)⁻¹
theorem gm_tens (A B : LB X) (r : Z ⟶ X) (z : Z) (p q : A.ι × B.ι)
    (hp : r z ∈ A.U p.1 ⊓ B.U p.2) (hq : r z ∈ A.U q.1 ⊓ B.U q.2) :
    gm r z ((tens A B).U p ⊓ (tens A B).U q) ((tens A B).g p q) =
      gm r z _ (A.g p.1 q.1) * gm r z _ (B.g p.2 q.2) :=
  have hm : r z ∈ A.U p.1 ⊓ B.U p.2 ⊓ (A.U q.1 ⊓ B.U q.2) := ⟨hp, hq⟩
  (map_mul _ _ _).trans (congrArg₂ (· * ·) (gm_res r z _ hm _) (gm_res r z _ hm _))
theorem gm_div' (A B : LB X) (r : Z ⟶ X) (z : Z) (p q : A.ι × B.ι)
    (hp : r z ∈ A.U p.1 ⊓ B.U p.2) (hq : r z ∈ A.U q.1 ⊓ B.U q.2) :
    gm r z ((LB.div A B).U p ⊓ (LB.div A B).U q) ((LB.div A B).g p q) =
      gm r z _ (A.g p.1 q.1) * (gm r z _ (B.g p.2 q.2))⁻¹ :=
  gm_div B A r z p q ⟨hp, hq⟩
theorem isLB_dual {A : LB X} (hA : A.IsLB) : (dual A).IsLB where
  cover := hA.cover
  g_self i := by
    have h := congrArg (·⁻¹) (hA.g_self i)
    simp only [inv_one, ← map_inv] at h
    exact h
  cocycle i j k := by
    have h := congrArg (·⁻¹) (hA.cocycle i j k)
    simp only [mul_inv, ← map_inv] at h
    exact h
theorem tens_eq_div (A B : LB X) : tens A B = LB.div A (dual B) := by
  unfold tens LB.div dual
  simp only [map_inv, inv_inv]
theorem isLB_tens {A B : LB X} (hA : A.IsLB) (hB : B.IsLB) : (tens A B).IsLB := by
  rw [tens_eq_div]; exact LB.isLB_div hA (isLB_dual hB)
theorem isGen_iff_germ {A : LB X} (t : LB.Gen A) : t.IsGen ↔ ∀ (y : X) i j, y ∈ A.U i → y ∈ A.U j →
    gm (𝟙 X) y (A.U i) (t.s i) = gm (𝟙 X) y (A.U i ⊓ A.U j) (A.g i j) * gm (𝟙 X) y (A.U j) (t.s j) := by
  constructor
  · intro h y i j hi hj
    have hm : (𝟙 X : X ⟶ X) y ∈ A.U i ⊓ A.U j := ⟨hi, hj⟩
    have := congrArg (gm (𝟙 X) y _) (h i j)
    rwa [map_mul, gm_res _ y _ hm, gm_res _ y _ hm] at this
  · intro h i j
    refine unit_ext fun y hy => ?_
    rw [map_mul, gm_res _ y _ hy, gm_res _ y _ hy]
    exact h y i j hy.1 hy.2
theorem iso_of_chart {A B : LB X} (hB : B.IsLB) (a : ChartPull A B (𝟙 X)) : LBIso A B :=
  LBIso.chartPull a (chartPullId B) (PolBaseChange.lbIso_refl hB)
theorem tens_comm_iso {A B : LB X} (hA : A.IsLB) (hB : B.IsLB) : LBIso (tens A B) (tens B A) :=
  iso_of_chart (isLB_tens hB hA)
    { idx := fun p => (p.2, p.1)
      le := fun _ _ h => ⟨h.2, h.1⟩
      g := fun y p q hp hq => (gm_tens A B (𝟙 X) y p q hp hq).trans ((mul_comm _ _).trans
        (gm_tens B A (𝟙 X) y (p.2, p.1) (q.2, q.1) ⟨hp.2, hp.1⟩ ⟨hq.2, hq.1⟩).symm) }
theorem tens_congr_left {A A' B : LB X} (hB : B.IsLB) (h : LBIso A A') : LBIso (tens A B) (tens A' B) := by
  obtain ⟨w, hw⟩ := h
  have l₁ : ∀ p : (A'.ι × B.ι) × (A.ι × B.ι), A'.U p.1.1 ⊓ B.U p.1.2 ⊓ (A.U p.2.1 ⊓ B.U p.2.2) ≤
      A'.U p.1.1 ⊓ A.U p.2.1 := fun p y h => ⟨h.1.1, h.2.1⟩
  have l₂ : ∀ p : (A'.ι × B.ι) × (A.ι × B.ι), A'.U p.1.1 ⊓ B.U p.1.2 ⊓ (A.U p.2.1 ⊓ B.U p.2.2) ≤
      B.U p.1.2 ⊓ B.U p.2.2 := fun p y h => ⟨h.1.2, h.2.2⟩
  refine ⟨⟨fun p => res (l₁ p) (w.s (p.1.1, p.2.1)) * res (l₂ p) (B.g p.1.2 p.2.2)⟩,
    (isGen_iff_germ _).2 fun y p q hp hq => ?_⟩
  have v : ∀ p : (A'.ι × B.ι) × (A.ι × B.ι), y ∈ A'.U p.1.1 ⊓ B.U p.1.2 ⊓ (A.U p.2.1 ⊓ B.U p.2.2) →
      gm (𝟙 X) y _ (res (l₁ p) (w.s (p.1.1, p.2.1)) * res (l₂ p) (B.g p.1.2 p.2.2)) =
        gm (𝟙 X) y (A'.U p.1.1 ⊓ A.U p.2.1) (w.s (p.1.1, p.2.1)) * gm (𝟙 X) y _ (B.g p.1.2 p.2.2) := fun p hp =>
    (map_mul _ _ _).trans (congrArg₂ (· * ·) (gm_res _ y _ hp _) (gm_res _ y _ hp _))
  have e := ((isGen_iff_germ w).1 hw y (p.1.1, p.2.1) (q.1.1, q.2.1) (l₁ p hp) (l₁ q hq)).trans
    (congrArg (· * _) (gm_div' A' A (𝟙 X) y (p.1.1, p.2.1) (q.1.1, q.2.1) (l₁ p hp) (l₁ q hq)))
  refine (v p hp).trans (Eq.trans ?_ (congrArg₂ (· * ·) ((gm_div' (tens A' B) (tens A B) (𝟙 X) y p q hp hq).trans
    (congrArg₂ (fun a b => a * b⁻¹) (gm_tens A' B (𝟙 X) y p.1 q.1 hp.1 hq.1) (gm_tens A B (𝟙 X) y p.2 q.2 hp.2 hq.2)))
    (v q hq)).symm)
  have a := gm_cocycle hB (𝟙 X) y hp.1.2 hq.1.2 hq.2.2
  have b := gm_cocycle hB (𝟙 X) y hp.1.2 hp.2.2 hq.2.2
  have c : gm (𝟙 X) y _ (B.g p.1.2 p.2.2) =
      gm (𝟙 X) y _ (B.g p.1.2 q.1.2) * gm (𝟙 X) y _ (B.g q.1.2 q.2.2) * (gm (𝟙 X) y _ (B.g p.2.2 q.2.2))⁻¹ := by
    rw [a, ← b, mul_inv_cancel_right]
  refine (congrArg₂ (· * ·) e c).trans ?_
  have key : ∀ {G : Type} [CommGroup G] (a b c d e f : G), a * b⁻¹ * c * (d * e * f⁻¹) = a * d * (b * f)⁻¹ * (c * e) := by
    intro G _ a b c d e f
    simp only [mul_inv]
    ac_rfl
  exact key _ _ _ _ _ _
theorem iso_triv_iff (N : LB X) : LBIso (LB.triv X) N ↔ ∃ t : LB.Gen N, t.IsGen := by
  constructor
  · rintro ⟨t, ht⟩
    refine gen_chartPull (A' := N) (A := LB.div N (LB.triv X)) (h := 𝟙 X) ⟨fun i => (i, PUnit.unit), fun _ _ h => ⟨h, trivial⟩, ?_⟩ t ht
    intro y i j hi hj
    refine Eq.symm ((gm_div' N (LB.triv X) (𝟙 X) y (i, PUnit.unit) (j, PUnit.unit) ⟨hi, trivial⟩ ⟨hj, trivial⟩).trans ?_)
    simp
  · rintro ⟨t, ht⟩
    refine gen_chartPull (A' := LB.div N (LB.triv X)) (h := 𝟙 X) ⟨fun i => i.1, fun _ _ h => h.1, ?_⟩ t ht
    intro y i j hi hj
    refine (gm_div' N (LB.triv X) (𝟙 X) y i j hi hj).trans ?_
    simp
instance setoid (X : Scheme.{0}) : Setoid {L : LB X // L.IsLB} where
  r A B := LBIso A.1 B.1
  iseqv := ⟨fun A => PolBaseChange.lbIso_refl A.2, LBIso.symm, fun {A B C} => LBIso.trans A.2 B.2 C.2⟩
def Pic (X : Scheme.{0}) : Type 1 := Quotient (setoid X)
def cls (L : LB X) (hL : L.IsLB) : Pic X := Quotient.mk _ ⟨L, hL⟩
theorem cls_eq_iff {A B : LB X} (hA : A.IsLB) (hB : B.IsLB) : cls A hA = cls B hB ↔ LBIso A B :=
  Quotient.eq (r := setoid X)
theorem cls_surj (c : Pic X) : ∃ L hL, cls L hL = c := by
  obtain ⟨⟨L, hL⟩, rfl⟩ := Quotient.exists_rep c
  exact ⟨L, hL, rfl⟩
instance : Add (Pic X) := ⟨Quotient.map₂ (fun A B => ⟨tens A.1 B.1, isLB_tens A.2 B.2⟩)
  fun A A' hA B B' hB => LBIso.trans (isLB_tens A.2 B.2) (isLB_tens A'.2 B.2) (isLB_tens A'.2 B'.2)
    (tens_congr_left B.2 hA) (LBIso.trans (isLB_tens A'.2 B.2) (isLB_tens B.2 A'.2) (isLB_tens A'.2 B'.2)
      (tens_comm_iso A'.2 B.2) (LBIso.trans (isLB_tens B.2 A'.2) (isLB_tens B'.2 A'.2) (isLB_tens A'.2 B'.2)
        (tens_congr_left A'.2 hB) (tens_comm_iso B'.2 A'.2)))⟩
instance : Zero (Pic X) := ⟨cls _ (LB.isLB_triv X)⟩
instance : Neg (Pic X) := ⟨fun c => cls _ (isLB_dual (Quotient.out c).2)⟩
theorem cls_eq_zero_iff {N : LB X} (hN : N.IsLB) : cls N hN = 0 ↔ ∃ t : LB.Gen N, t.IsGen :=
  (eq_comm.trans (cls_eq_iff (LB.isLB_triv X) hN)).trans (iso_triv_iff N)
theorem cls_dual_add {A : LB X} (hA : A.IsLB) : cls _ (isLB_dual hA) + cls A hA = 0 := by
  refine (cls_eq_zero_iff (isLB_tens (isLB_dual hA) hA)).2 ⟨⟨fun p => (A.g p.1 p.2)⁻¹⟩,
    (isGen_iff_germ _).2 fun y p q hp hq => ?_⟩
  have a := gm_cocycle hA (𝟙 X) y hp.1 hq.1 hq.2
  have b := gm_cocycle hA (𝟙 X) y hp.1 hp.2 hq.2
  refine (map_inv _ _).trans (Eq.trans ?_ (congrArg₂ (· * ·) ((gm_tens (dual A) A (𝟙 X) y p q hp hq).trans
    (congrArg (· * _) (map_inv _ _))) (map_inv _ _)).symm)
  have c : gm (𝟙 X) y _ (A.g p.1 p.2) =
      gm (𝟙 X) y _ (A.g p.1 q.1) * gm (𝟙 X) y _ (A.g q.1 q.2) * (gm (𝟙 X) y _ (A.g p.2 q.2))⁻¹ := by
    rw [a, ← b, mul_inv_cancel_right]
  refine (congrArg (·⁻¹) c).trans ?_
  simp only [mul_inv, inv_inv]
  exact mul_right_comm _ _ _
instance : AddGroup (Pic X) := AddGroup.ofLeftAxioms
  (fun a b c => by
    obtain ⟨A, hA, rfl⟩ := cls_surj a
    obtain ⟨B, hB, rfl⟩ := cls_surj b
    obtain ⟨C, hC, rfl⟩ := cls_surj c
    refine (cls_eq_iff (isLB_tens (isLB_tens hA hB) hC) (isLB_tens hA (isLB_tens hB hC))).2
      (iso_of_chart (isLB_tens hA (isLB_tens hB hC)) ⟨fun p => (p.1.1, p.1.2, p.2), fun _ _ h => ⟨h.1.1, h.1.2, h.2⟩, ?_⟩)
    intro y p q hp hq
    exact ((gm_tens (tens A B) C (𝟙 X) y p q hp hq).trans (congrArg (· * _) (gm_tens A B (𝟙 X) y p.1 q.1 hp.1 hq.1))).trans
      ((mul_assoc _ _ _).trans ((gm_tens A (tens B C) (𝟙 X) y (p.1.1, p.1.2, p.2) (q.1.1, q.1.2, q.2)
        ⟨hp.1.1, hp.1.2, hp.2⟩ ⟨hq.1.1, hq.1.2, hq.2⟩).trans
        (congrArg (_ * ·) (gm_tens B C (𝟙 X) y (p.1.2, p.2) (q.1.2, q.2) ⟨hp.1.2, hp.2⟩ ⟨hq.1.2, hq.2⟩))).symm))
  (fun a => by
    obtain ⟨A, hA, rfl⟩ := cls_surj a
    refine (cls_eq_iff (isLB_tens (LB.isLB_triv X) hA) hA).2
      (iso_of_chart hA ⟨fun p => p.2, fun _ _ h => h.2, ?_⟩)
    intro y p q hp hq
    refine (gm_tens (LB.triv X) A (𝟙 X) y p q hp hq).trans ?_
    simp)
  (fun a => by
    have h := cls_dual_add (Quotient.out a).2
    have e : cls _ (Quotient.out a).2 = a := Quotient.out_eq a
    rw [e] at h
    exact h)
instance : AddCommGroup (Pic X) where
  add_comm a b := by
    obtain ⟨A, hA, rfl⟩ := cls_surj a
    obtain ⟨B, hB, rfl⟩ := cls_surj b
    exact (cls_eq_iff (isLB_tens hA hB) (isLB_tens hB hA)).2 (tens_comm_iso hA hB)
def pull (f : Y ⟶ X) : Pic X →+ Pic Y := AddMonoidHom.mk'
  (Quotient.map (fun A => ⟨A.1.pull f, pull_isLB A.2 f⟩)
    fun A B h => LBIso.chartPull (chartPullPull A.1 f f rfl) (chartPullPull B.1 f f rfl) h)
  (fun a b => by
    obtain ⟨A, hA, rfl⟩ := cls_surj a
    obtain ⟨B, hB, rfl⟩ := cls_surj b
    have h := isLB_tens (pull_isLB hA f) (pull_isLB hB f)
    refine (cls_eq_iff (pull_isLB (isLB_tens hA hB) f) h).2 (iso_of_chart h
      ⟨fun J => (fun _ => (J PUnit.unit).1, fun _ => (J PUnit.unit).2),
        fun _ _ h => ⟨mem_pull.2 (mem_pull.1 h).1, mem_pull.2 (mem_pull.1 h).2⟩, ?_⟩)
    intro y p q hp hq
    have hp' := mem_pull.1 hp
    have hq' := mem_pull.1 hq
    refine ((gm_pull_g (tens A B) f (𝟙 Y) y p q hp hq).trans (gm_tens A B (𝟙 Y ≫ f) y _ _ hp' hq')).trans (Eq.symm ?_)
    exact (gm_tens (A.pull f) (B.pull f) (𝟙 Y) y (fun _ => (p PUnit.unit).1, fun _ => (p PUnit.unit).2)
      (fun _ => (q PUnit.unit).1, fun _ => (q PUnit.unit).2) ⟨mem_pull.2 hp'.1, mem_pull.2 hp'.2⟩
      ⟨mem_pull.2 hq'.1, mem_pull.2 hq'.2⟩).trans (congrArg₂ (· * ·)
        (gm_pull_g A f (𝟙 Y) y _ _ (mem_pull.2 hp'.1) (mem_pull.2 hq'.1))
        (gm_pull_g B f (𝟙 Y) y _ _ (mem_pull.2 hp'.2) (mem_pull.2 hq'.2))))
end GlobalTheory.CechPic


