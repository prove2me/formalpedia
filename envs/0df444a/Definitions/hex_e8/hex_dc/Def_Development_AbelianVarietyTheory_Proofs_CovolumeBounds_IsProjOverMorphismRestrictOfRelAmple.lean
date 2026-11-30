-- Prove2me | Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
-- name    : Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T10:23:04.158825+00:00
-- url     : https://prove2.me/theorems/e8dc8ef6-0761-4ed5-a399-718722de02e8
-- title:
--   Is Proj Over Morphism Restrict Of Rel Ample
-- statement:
--   Definitions and structural lemmas for Is Proj Over Morphism Restrict Of Rel Ample, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/IsProjOverMorphismRestrictOfRelAmple.lean

import Mathlib
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_39.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqOfLbIso
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_14.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsClosedImmersionIffPullRatio
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_1e.hex_97.Thm_GlobalTheory_Cartier_IsRegularFn_mul_right_cancel
import Theorems.hex_6e.hex_06.Thm_GlobalTheory_Cartier_ext_germ
import Theorems.hex_87.hex_3e.Thm_GlobalTheory_Cartier_mem_nonzeroLocus_iff
import Theorems.hex_da.hex_41.Thm_GlobalTheory_Cartier_nonzeroLocus_secPull
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_e0.hex_fa.Thm_GlobalTheory_ProjSpace_IsCoordFamily_pullRatio_toHom
import Theorems.hex_e1.hex_7b.Thm_GlobalTheory_ProjSpace_IsCoordFamily_toHom_preimage
import Theorems.hex_0e.hex_e9.Thm_GlobalTheory_ProjSpace_IsCoordFamily_toHom_str
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_77.hex_d2.Thm_GlobalTheory_ProjSpace_iSup_nonzeroLocus_coord
import Theorems.hex_8a.hex_0c.Thm_GlobalTheory_ProjSpace_isClosedImmersion_iff_pullRatio
import Theorems.hex_96.hex_ca.Thm_GlobalTheory_ProjSpace_resG_pullRatio
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_ad.hex_f8.Thm_GlobalTheory_exists_chart_of_mem_nonzeroLocus
import Theorems.hex_90.hex_c0.Thm_GlobalTheory_nonzeroLocus_inf_chart
import Theorems.hex_47.hex_76.Thm_GlobalTheory_nonzeroLocus_secScale
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply


set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi (LB res pullU)
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus PolAV RelAmple VeryAmpleAt powOver)
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap PSpace resG LBIso IsProjOver)
open ReciprocityTheory.ChartRestriction.G.DVR.SecOps (secScale)
open GlobalTheory.QCoh.Qcqs GlobalTheory.Cartier GlobalTheory.AbLaw
attribute [local instance] MvPolynomial.gradedAlgebra
namespace GlobalTheory.ProjSpace
variable {R : Type} [CommRing R] {M : ℕ} {Y Z : Scheme.{0}} {L L' : LB Y}
theorem isUnit_resG_sec (a : L.Sec) (k : L.ι) {W : Y.Opens} (ha : W ≤ nonzeroLocus a) (hk : W ≤ L.U k) :
    IsUnit (resG Y hk (a.f k)) := by
  have h : W ≤ Y.basicOpen (a.f k) := (le_inf ha hk).trans (nonzeroLocus_inf_chart a k).le
  have := (Y.toRingedSpace.isUnit_res_basicOpen (a.f k)).map (resG Y h)
  exact (congrArg IsUnit (resG_resG (Y.basicOpen_le (a.f k)) h (a.f k))).mp this
theorem ext_charts (a : L.Sec) {W : Y.Opens} (ha : W ≤ nonzeroLocus a) {r r' : Γ(Y, W)}
    (h : ∀ k, resG Y (inf_le_left : W ⊓ L.U k ≤ W) r = resG Y inf_le_left r') : r = r' :=
  ext_germ fun y hy => by
    obtain ⟨k, hk⟩ := exists_chart_of_mem_nonzeroLocus (ha hy)
    have hm : y ∈ W ⊓ L.U k := ⟨hy, hk⟩
    have := congrArg (Y.presheaf.germ (W ⊓ L.U k) y hm).hom (h k)
    rwa [germ_resG, germ_resG] at this
theorem exists_secRatio (a b : L.Sec) : ∃ r : Γ(Y, nonzeroLocus a), ∀ k,
    resG Y (inf_le_right : nonzeroLocus a ⊓ L.U k ≤ L.U k) (b.f k) =
      resG Y inf_le_left r * resG Y inf_le_right (a.f k) := by
  have loc : ∀ k, ∃ c : Γ(Y, nonzeroLocus a ⊓ L.U k),
      resG Y inf_le_right (b.f k) = c * resG Y inf_le_right (a.f k) := fun k =>
    ((isUnit_resG_sec a k inf_le_left inf_le_right).dvd).imp fun c hc => hc.trans (mul_comm _ _)
  choose c hc using loc
  obtain ⟨r, hr, -⟩ := Y.sheaf.existsUnique_gluing' (fun k => nonzeroLocus a ⊓ L.U k) (nonzeroLocus a)
    (fun _ => homOfLE inf_le_left)
    (fun y hy => (exists_chart_of_mem_nonzeroLocus hy).elim fun k hk => Opens.mem_iSup.2 ⟨k, hy, hk⟩) c
    (fun k l => by
      have hk : nonzeroLocus a ⊓ L.U k ⊓ (nonzeroLocus a ⊓ L.U l) ≤ L.U k := inf_le_left.trans inf_le_right
      have hl : nonzeroLocus a ⊓ L.U k ⊓ (nonzeroLocus a ⊓ L.U l) ≤ L.U l := inf_le_right.trans inf_le_right
      have e₁ := congrArg (resG Y (inf_le_left : _ ⊓ (nonzeroLocus a ⊓ L.U l) ≤ _)) (hc k)
      have e₂ := congrArg (resG Y (inf_le_right : (nonzeroLocus a ⊓ L.U k) ⊓ _ ≤ _)) (hc l)
      rw [map_mul, resG_resG, resG_resG] at e₁ e₂
      refine (isUnit_resG_sec a k (inf_le_left.trans inf_le_left) hk).mul_right_cancel (e₁.symm.trans ?_)
      rw [sec_compat b k l hk hl, sec_compat a k l hk hl, e₂]
      exact mul_left_comm _ _ _)
  exact ⟨r, fun k => (hc k).trans (congrArg (· * _) (hr k).symm)⟩
def secRatio (a b : L.Sec) : Γ(Y, nonzeroLocus a) := (exists_secRatio a b).choose
theorem secRatio_spec (a b : L.Sec) (k : L.ι) :
    resG Y (inf_le_right : nonzeroLocus a ⊓ L.U k ≤ L.U k) (b.f k) =
      resG Y inf_le_left (secRatio a b) * resG Y inf_le_right (a.f k) :=
  (exists_secRatio a b).choose_spec k
theorem secRatio_on (a b : L.Sec) (k : L.ι) {W : Y.Opens} (ha : W ≤ nonzeroLocus a) (hk : W ≤ L.U k) :
    resG Y hk (b.f k) = resG Y ha (secRatio a b) * resG Y hk (a.f k) := by
  have := congrArg (resG Y (le_inf ha hk)) (secRatio_spec a b k)
  rwa [map_mul, resG_resG, resG_resG, resG_resG] at this
theorem eq_resG_secRatio (a b : L.Sec) {W : Y.Opens} (ha : W ≤ nonzeroLocus a) {r : Γ(Y, W)}
    (h : ∀ k, resG Y (inf_le_right : W ⊓ L.U k ≤ L.U k) (b.f k) =
      resG Y inf_le_left r * resG Y inf_le_right (a.f k)) : r = resG Y ha (secRatio a b) :=
  ext_charts a ha fun k => by
    refine (isUnit_resG_sec a k (inf_le_left.trans ha) inf_le_right).mul_right_cancel ?_
    rw [← h k, resG_resG]
    exact secRatio_on a b k _ _
theorem eq_secRatio (a b : L.Sec) {r : Γ(Y, nonzeroLocus a)}
    (h : ∀ k, resG Y (inf_le_right : nonzeroLocus a ⊓ L.U k ≤ L.U k) (b.f k) =
      resG Y inf_le_left r * resG Y inf_le_right (a.f k)) : r = secRatio a b :=
  (eq_resG_secRatio a b le_rfl h).trans (resG_self _ _)
@[simp] theorem secRatio_self (a : L.Sec) : secRatio a a = 1 :=
  (eq_secRatio a a fun _ => by rw [map_one, one_mul]).symm
theorem secRatio_mul_secRatio (a b c : L.Sec) {W : Y.Opens} (ha : W ≤ nonzeroLocus a)
    (hb : W ≤ nonzeroLocus b) :
    resG Y ha (secRatio a b) * resG Y hb (secRatio b c) = resG Y ha (secRatio a c) :=
  eq_resG_secRatio a c ha fun k => by
    rw [map_mul, resG_resG, resG_resG, secRatio_on b c k (inf_le_left.trans hb),
      secRatio_on a b k (inf_le_left.trans ha)]
    ring
theorem basicOpen_secRatio (a b : L.Sec) :
    Y.basicOpen (secRatio a b) = nonzeroLocus a ⊓ nonzeroLocus b := by
  have key : ∀ y (hy : y ∈ nonzeroLocus a), y ∈ Y.basicOpen (secRatio a b) ↔ y ∈ nonzeroLocus b := by
    intro y hy
    obtain ⟨k, hk⟩ := exists_chart_of_mem_nonzeroLocus hy
    have hm : y ∈ nonzeroLocus a ⊓ L.U k := ⟨hy, hk⟩
    have e := congrArg (Y.presheaf.germ _ y hm).hom (secRatio_spec a b k)
    rw [map_mul, germ_resG, germ_resG, germ_resG] at e
    have hu := (Y.mem_basicOpen _ y hk).1 ((mem_nonzeroLocus_iff a k hk).1 hy)
    rw [mem_nonzeroLocus_iff b k hk, Y.mem_basicOpen _ y hk, Y.mem_basicOpen _ y hy]
    refine Iff.trans ?_ (iff_of_eq (congrArg IsUnit e)).symm
    rw [IsUnit.mul_iff]
    exact ⟨fun h => ⟨h, hu⟩, fun h => h.1⟩
  ext y
  exact ⟨fun h => ⟨Y.basicOpen_le _ h, (key y (Y.basicOpen_le _ h)).1 h⟩, fun h => (key y h.1).2 h.2⟩
theorem isCoordFamily_secRatio {s : Fin (M + 1) → L.Sec} (hs : ⨆ i, nonzeroLocus (s i) = ⊤) :
    IsCoordFamily (fun i => nonzeroLocus (s i)) (fun i j => secRatio (s i) (s j)) where
  cover := hs
  self _ := secRatio_self _
  mul _ _ _ := secRatio_mul_secRatio _ _ _ _ _
  basicOpen_le _ _ := (basicOpen_secRatio _ _).le.trans inf_le_right
def toProj (f : Y ⟶ Sp R) (s : Fin (M + 1) → L.Sec) (hs : ⨆ i, nonzeroLocus (s i) = ⊤) : Y ⟶ PSpace R M :=
  (isCoordFamily_secRatio hs).toHom f
section
variable (f : Y ⟶ Sp R) (s : Fin (M + 1) → L.Sec) (hs : ⨆ i, nonzeroLocus (s i) = ⊤)
@[reassoc] theorem toProj_str : toProj f s hs ≫ PSpace.str R M = f :=
  (isCoordFamily_secRatio hs).toHom_str f
theorem toProj_preimage_chart (i : Fin (M + 1)) : toProj f s hs ⁻¹ᵁ chart R M i = nonzeroLocus (s i) :=
  (isCoordFamily_secRatio hs).toHom_preimage f i
theorem pullRatio_toProj (i j : Fin (M + 1)) :
    pullRatio (toProj f s hs) (nonzeroLocus (s i)) i (toProj_preimage_chart f s hs i).ge j =
      secRatio (s i) (s j) :=
  (isCoordFamily_secRatio hs).pullRatio_toHom f i j
theorem pullRatio_toProj_on (i j : Fin (M + 1)) {W : Y.Opens} (h : W ≤ toProj f s hs ⁻¹ᵁ chart R M i) :
    pullRatio (toProj f s hs) W i h j =
      resG Y (h.trans (toProj_preimage_chart f s hs i).le) (secRatio (s i) (s j)) := by
  rw [← pullRatio_toProj f s hs, resG_pullRatio]
theorem sec_eq_pullRatio_toProj_mul (i j : Fin (M + 1)) (k : L.ι) {W : Y.Opens}
    (h : W ≤ toProj f s hs ⁻¹ᵁ chart R M i) (hk : W ≤ L.U k) :
    resG Y hk ((s j).f k) = pullRatio (toProj f s hs) W i h j * resG Y hk ((s i).f k) := by
  rw [pullRatio_toProj_on]
  exact secRatio_on _ _ k _ hk
variable {f s}
theorem eq_toProj_of_locally {φ : Y ⟶ PSpace R M} (hφ : φ ≫ PSpace.str R M = f)
    (H : ∀ y : Y, ∃ (W : Y.Opens) (_ : y ∈ W) (k : L.ι) (hk : W ≤ L.U k) (i : Fin (M + 1))
      (hi : W ≤ φ ⁻¹ᵁ chart R M i) (u : Γ(Y, W)), ∀ j, resG Y hk ((s j).f k) = u * pullRatio φ W i hi j) :
    φ = toProj f s hs := by
  refine hom_ext (hφ.trans (toProj_str f s hs).symm) fun y => ?_
  obtain ⟨W, hy, k, hk, i, hi, u, e⟩ := H y
  have hu : resG Y hk ((s i).f k) = u := by rw [e i, pullRatio_self, mul_one]
  have hyi : y ∈ nonzeroLocus (s i) := by
    obtain ⟨j, hj⟩ := Opens.mem_iSup.1 (hs.ge (Set.mem_univ y))
    have h1 := (Y.mem_basicOpen _ y (hk hy)).1 ((mem_nonzeroLocus_iff _ k (hk hy)).1 hj)
    have h2 := congrArg (Y.presheaf.germ W y hy).hom (e j)
    rw [← hu, map_mul, germ_resG, germ_resG] at h2
    exact (mem_nonzeroLocus_iff _ k (hk hy)).2 ((Y.mem_basicOpen _ y (hk hy)).2
      (isUnit_of_mul_isUnit_left ((congrArg IsUnit h2).mp h1)))
  have h₂ : W ⊓ nonzeroLocus (s i) ≤ toProj f s hs ⁻¹ᵁ chart R M i :=
    inf_le_right.trans (toProj_preimage_chart f s hs i).ge
  refine ⟨W ⊓ nonzeroLocus (s i), ⟨hy, hyi⟩, i, inf_le_left.trans hi, h₂, fun j => ?_⟩
  refine (isUnit_resG_sec (s i) k inf_le_right (inf_le_left.trans hk)).mul_right_cancel ?_
  have e' := congrArg (resG Y (inf_le_left : W ⊓ nonzeroLocus (s i) ≤ W)) (e j)
  rw [← hu, map_mul, resG_resG, resG_resG, resG_pullRatio] at e'
  rw [← sec_eq_pullRatio_toProj_mul f s hs i j k h₂, e', mul_comm]
end
theorem iSup_nonzeroLocus_secPull {s : Fin (M + 1) → L.Sec} (hs : ⨆ i, nonzeroLocus (s i) = ⊤) (g : Z ⟶ Y) :
    ⨆ i, nonzeroLocus (secPull (s i) g) = ⊤ := by
  simp only [nonzeroLocus_secPull]
  rw [← Scheme.Hom.preimage_iSup, hs]
  rfl
section
variable (f : Y ⟶ Sp R) (s : Fin (M + 1) → L.Sec) (hs : ⨆ i, nonzeroLocus (s i) = ⊤)
theorem pullback_O1_toProj_chart (i : PUnit → Fin (M + 1)) :
    ((O1 R M).pull (toProj f s hs)).U i = nonzeroLocus (s (i ⟨⟩)) :=
  (pull_U (O1 R M) _ i).trans (toProj_preimage_chart f s hs _)
def toProjIso : LB.Iso ((O1 R M).pull (toProj f s hs)) L where
  s p := (isUnit_resG_sec (s (p.2 ⟨⟩)) p.1
    (inf_le_right.trans (pullback_O1_toProj_chart f s hs p.2).le) inf_le_left).unit
variable {f s}
end
section
variable {f : Y ⟶ Sp R} {s : Fin (M + 1) → L.Sec} (hs : ⨆ i, nonzeroLocus (s i) = ⊤)
include hs in

theorem iSup_nonzeroLocus_secScale (u : Γ(Y, ⊤)ˣ) : ⨆ i, nonzeroLocus (secScale u.val (s i)) = ⊤ := by
  simp only [nonzeroLocus_secScale, Y.basicOpen_of_isUnit u.isUnit, top_inf_eq, hs]
end
variable (R M) in

theorem toProj_coord :
    toProj (PSpace.str R M) (coord R M) (iSup_nonzeroLocus_coord R M) = 𝟙 (PSpace R M) :=
  (eq_toProj_of_locally _ (Category.id_comp _) fun y => (exists_mem_chart R M y).elim fun i hi =>
    ⟨chart R M i, hi, i, le_rfl, i, le_rfl, 1, fun _ => (one_mul _).symm⟩).symm
theorem isClosedImmersion_toProj_iff (f : Y ⟶ Sp R) (s : Fin (M + 1) → L.Sec)
    (hs : ⨆ i, nonzeroLocus (s i) = ⊤) :
    IsClosedImmersion (toProj f s hs) ↔ ∀ i, IsAffineOpen (nonzeroLocus (s i)) ∧ Function.Surjective
      (eval₂Hom (baseRingHom f (nonzeroLocus (s i))).hom fun j => secRatio (s i) (s j)) := by
  rw [isClosedImmersion_iff_pullRatio _ (toProj_preimage_chart f s hs), toProj_str]
  refine forall_congr' fun i => ?_
  rw [funext (pullRatio_toProj f s hs i)]
theorem veryAmpleBy_iff (f : Y ⟶ Sp R) (s : Fin (M + 1) → L.Sec) :
    VeryAmpleBy f L s ↔ ∃ hs : ⨆ i, nonzeroLocus (s i) = ⊤, IsClosedImmersion (toProj f s hs) := by
  constructor
  · rintro ⟨hs, H⟩
    refine ⟨hs, (isClosedImmersion_toProj_iff f s hs).2 fun i => ⟨(H i).1, ?_⟩⟩
    obtain ⟨r, hr, hsurj⟩ := (H i).2
    obtain rfl : r = fun j => secRatio (s i) (s j) := funext fun j => eq_secRatio _ _ (hr j)
    exact hsurj
  · rintro ⟨hs, H⟩
    have H' := (isClosedImmersion_toProj_iff f s hs).1 H
    exact ⟨hs, fun i => ⟨(H' i).1, _, fun j => secRatio_spec (s i) (s j), (H' i).2⟩⟩
section Group
attribute [local instance] Over.cartesianMonoidalCategory
end Group
example : VeryAmpleBy (PSpace.str R M) (O1 R M) (coord R M) :=
  (veryAmpleBy_iff _ _).2 ⟨iSup_nonzeroLocus_coord R M, by rw [toProj_coord]; infer_instance⟩
end GlobalTheory.ProjSpace


