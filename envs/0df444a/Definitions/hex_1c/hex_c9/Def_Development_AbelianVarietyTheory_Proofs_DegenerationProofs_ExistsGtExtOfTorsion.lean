-- Prove2me | Definitions.hex_1c.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGtExtOfTorsion
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGtExtOfTorsion
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T11:33:48.244905+00:00
-- url     : https://prove2.me/theorems/1cc9c8c5-93f7-5209-a522-2d6f4ffaa887
-- title:
--   Exists Gt Ext Of Torsion
-- statement:
--   Definitions and structural lemmas for Exists Gt Ext Of Torsion, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsGtExtOfTorsion.lean

import Mathlib
import Definitions.hex_fb.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CharZeroOfIsPrimitiveRoot
import Definitions.hex_40.hex_73.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CardTorsionOverZero
import Definitions.hex_85.hex_63.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_DetCondIffOfFieldExtension
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_61.hex_66.Thm_GlobalTheory_GtCount_card_torsion_eq_mul
import Theorems.hex_ce.hex_d9.Thm_GlobalTheory_GtCount_card_torsion_over_zero
import Theorems.hex_07.hex_ad.Thm_GlobalTheory_HasQExpansion_add
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_75.hex_00.Thm_GlobalTheory_TorusExt_exists_good_chart
import Theorems.hex_4d.hex_85.Thm_GlobalTheory_TorusExt_exists_nsmul_eq_of_pow_eq
import Theorems.hex_97.hex_dc.Thm_GlobalTheory_TorusExt_exists_qkPt
import Theorems.hex_d5.hex_f2.Thm_GlobalTheory_TorusExt_extMap_jFK
import Theorems.hex_ba.hex_60.Thm_GlobalTheory_TorusExt_extMap_left
import Theorems.hex_05.hex_ef.Thm_GlobalTheory_TorusExt_gtExt_b
import Theorems.hex_2c.hex_68.Thm_GlobalTheory_TorusExt_gtExt_iota
import Theorems.hex_01.hex_54.Thm_GlobalTheory_TorusExt_gtExt_val
import Theorems.hex_51.hex_d5.Thm_GlobalTheory_TorusExt_gt_ext_val_at
import Theorems.hex_cc.hex_1e.Thm_GlobalTheory_TorusExt_isNsmul_iff_eq
import Theorems.hex_5e.hex_96.Thm_GlobalTheory_TorusExt_qkAct_of_qkExt
import Theorems.hex_83.hex_fd.Thm_GlobalTheory_TorusExt_qkAdd_of_qkExt
import Theorems.hex_8b.hex_74.Thm_GlobalTheory_TorusExt_qkExt_congr
import Theorems.hex_24.hex_94.Thm_GlobalTheory_TorusExt_qkExt_iff
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_4f.hex_9e.Thm_GlobalTheory_TorusExt_qk_ext
import Theorems.hex_05.hex_0a.Thm_GlobalTheory_TorusExt_zero_b
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_84.hex_5b.Thm_GlobalTheory_UU_IsWt_add
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_ab.hex_46.Thm_ReciprocityTheory_ChartRestriction_G_DVR_comp_cP
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_13.hex_5a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_good
import Theorems.hex_e8.hex_0e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pt_eq
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
import Theorems.hex_8d.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_Out_CubePf_CubeCoordinateSums_th_eq
import Theorems.hex_71.hex_b7.Thm_ReciprocityTheory_PGsh_Ainf_c_eq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val


set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
noncomputable section
namespace GlobalTheory.ArcExt
open GlobalTheory.TorusExt
section Val
variable {F F' : Type} [Field F] [Field F'] (f : F →+* F') {X Y : Scheme.{0}} {L : LB X} {K : Type} [Fintype K]
theorem epi_spMap : Epi (spMap f) := by
  have : Flat (spMap f) := inferInstance
  have : Surjective (spMap f) := ⟨fun y => ⟨default, Subsingleton.elim _ _⟩⟩
  exact Flat.epi_of_flat_of_surjective _
theorem valF_ext (t : Sp F ⟶ X) (U : X.Opens) (ht : ⊤ ≤ t ⁻¹ᵁ U) (a : Γ(X, U)) :
    valF (spMap f ≫ t) U a = f (valF t U a) := by
  have h' : ⊤ ≤ (spMap f ≫ t) ⁻¹ᵁ U := fun q _ => ht (Set.mem_univ (spMap f q))
  rw [valF, dif_pos h', valF, dif_pos ht]
  have e : (spMap f ≫ t).appLE U ⊤ h' ≫ (Scheme.ΓSpecIso (CommRingCat.of F')).hom =
      t.appLE U ⊤ ht ≫ (Scheme.ΓSpecIso (CommRingCat.of F)).hom ≫ CommRingCat.ofHom f := by
    rw [← Scheme.ΓSpecIso_naturality, ← Scheme.Hom.appLE_comp_appLE (spMap f) t U ⊤ ⊤ ht le_rfl,
      Category.assoc]
    rfl
  exact congrArg (fun g => g.hom a) e
theorem top_le_chart {J : (Sp F ⟶ X) → L.ι} (hJ : ∀ ψ : Sp F ⟶ X, ⊤ ≤ ψ ⁻¹ᵁ L.U (J ψ)) (φ : K → (Y ⟶ X))
    (r : Sp F ⟶ Y) : ⊤ ≤ r ⁻¹ᵁ LB.wchart L φ (fun k => J (r ≫ φ k)) := fun z _ =>
  Good.mem (L := L) (z := z) (J := J) (fun ψ => hJ ψ trivial) φ r
theorem vF_ne_zero {J : (Sp F ⟶ X) → L.ι} (hJ : ∀ ψ : Sp F ⟶ X, ⊤ ≤ ψ ⁻¹ᵁ L.U (J ψ)) {φ : K → (Y ⟶ X)} {ε : K → ℤ}
    (t : LB.Gen (LB.LinComb L φ ε)) (r : Sp F ⟶ Y) : vF t r J ≠ 0 := by
  refine fun h => ?_
  exact (((Units.isUnit _).map _).map _).ne_zero ((dif_pos (top_le_chart hJ φ r)).symm.trans h)
theorem val_eq_vF {J : (Sp F ⟶ X) → L.ι} (hJ : ∀ ψ : Sp F ⟶ X, ⊤ ≤ ψ ⁻¹ᵁ L.U (J ψ)) {φ : K → (Y ⟶ X)} {ε : K → ℤ}
    (t : LB.Gen (LB.LinComb L φ ε)) (r : Sp F ⟶ Y) (y : Sp F) : (val t r y J).val = stalkConst y (vF t r J) :=
  (gs_unit r y _ (top_le_chart hJ φ r trivial) _).symm.trans (gs_eq_stalkConst r y (top_le_chart hJ φ r) _)
theorem exists_gauge (hL : L.IsLB) {J : (Sp F ⟶ X) → L.ι} (hJ : ∀ ψ : Sp F ⟶ X, ⊤ ≤ ψ ⁻¹ᵁ L.U (J ψ)) :
    ∃ J' : (Sp F' ⟶ X) → L.ι, (∀ ψ : Sp F' ⟶ X, ⊤ ≤ ψ ⁻¹ᵁ L.U (J' ψ)) ∧ ∀ ψ, J' (spMap f ≫ ψ) = J ψ := by
  have := epi_spMap f
  let y : Sp F' := IsLocalRing.closedPoint F'
  obtain ⟨J', h, e⟩ := exists_good L hL y (fun ψ : Sp F ⟶ X => spMap f ≫ ψ) J
    (fun a b e => congrArg J ((cancel_epi _).1 e)) fun ψ => hJ ψ (Set.mem_univ (spMap f y))
  exact ⟨J', fun ψ z _ => (Subsingleton.elim (α := PrimeSpectrum F') y z) ▸ h ψ, e⟩
variable {J : (Sp F ⟶ X) → L.ι} (hJ : ∀ ψ : Sp F ⟶ X, ⊤ ≤ ψ ⁻¹ᵁ L.U (J ψ)) {J' : (Sp F' ⟶ X) → L.ι}
  (hJ' : ∀ ψ, J' (spMap f ≫ ψ) = J ψ) {φ : K → (Y ⟶ X)} {ε : K → ℤ}
include hJ hJ'
theorem vF_ext (t : LB.Gen (LB.LinComb L φ ε)) (r : Sp F ⟶ Y) : vF t (spMap f ≫ r) J' = f (vF t r J) := by
  have e : (fun k => J' ((spMap f ≫ r) ≫ φ k)) = fun k => J (r ≫ φ k) := funext fun k => by
    rw [Category.assoc, hJ']
  have k : ∀ j j' : K → L.ι, j = j' → valF (spMap f ≫ r) (LB.wchart L φ j) (t.s j).val =
      valF (spMap f ≫ r) (LB.wchart L φ j') (t.s j').val := by rintro _ _ rfl; rfl
  exact (k _ _ e).trans (valF_ext f r _ (top_le_chart hJ φ r) _)
theorem sF_ext (s : LB.Sec (LB.LinComb L φ ε)) (r : Sp F ⟶ Y) : sF s (spMap f ≫ r) J' = f (sF s r J) := by
  have e : (fun k => J' ((spMap f ≫ r) ≫ φ k)) = fun k => J (r ≫ φ k) := funext fun k => by
    rw [Category.assoc, hJ']
  have k : ∀ j j' : K → L.ι, j = j' → valF (spMap f ≫ r) (LB.wchart L φ j) (s.f j) =
      valF (spMap f ≫ r) (LB.wchart L φ j') (s.f j') := by rintro _ _ rfl; rfl
  exact (k _ _ e).trans (valF_ext f r _ (top_le_chart hJ φ r) _)
end Val
theorem card_torsion (hL : Laws) {S : Scheme.{0}} (P : PolAV S) {k : Type} [Field k] [IsAlgClosed k] (t : Sp k ⟶ S)
    {n : ℕ} (hn : (n : k) ≠ 0) : Nat.card {x : Over.mk t ⟶ P.A // x ^ n = 1} = n ^ (2 * P.g) := by
  have hn0 : n ≠ 0 := by rintro rfl; exact hn Nat.cast_zero
  obtain ⟨P', g, hg, hdim, hmul, -⟩ := hL.polBaseChange S _ t P
  rw [← hdim, ← (hL.mulN _ P' n (Nat.pos_of_ne_zero hn0)).2.2.2.2 k (𝟙 _) hn]
  let ρ : Over.mk t ⟶ Over.mk (𝟙 _ ≫ t) := Over.homMk (𝟙 _) ((Category.id_comp _).trans (Category.id_comp _))
  let Φ : (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ P'.A) →* (Over.mk t ⟶ P.A) :=
    MonoidHom.mk' (fun x => ρ ≫ toBase hg.w x) fun x y => by rw [hmul, MonObj.comp_mul]
  have hΦ : ∀ x, (Φ x).left = x.left ≫ g := fun x => Category.id_comp _
  have hb : Function.Bijective Φ := by
    refine ⟨fun x y e => Over.OverMorphism.ext (hg.hom_ext ?_ ((Over.w x).trans (Over.w y).symm)), fun a => ?_⟩
    · rw [← hΦ, ← hΦ, e]
    · exact ⟨Over.homMk (hg.lift a.left (𝟙 _) ((Over.w a).trans (Category.id_comp t).symm)) (hg.lift_snd _ _ _),
        Over.OverMorphism.ext ((hΦ _).trans (hg.lift_fst _ _ _))⟩
  let e := MulEquiv.ofBijective Φ hb
  exact (Nat.card_congr (e.toEquiv.subtypeEquiv fun x => by
    show _ ↔ e x ^ n = 1
    rw [← map_pow, EmbeddingLike.map_eq_one_iff])).symm
attribute [local instance] gtGroup
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {F F' : Type} [Field F] [Algebra (FractionRing R) F]
  [Field F'] [Algebra (FractionRing R) F'] (f : F →+* F')
  (hf : f.comp (algebraMap (FractionRing R) F) = algebraMap (FractionRing R) F')
theorem card_gt_torsion (hL : Laws) (D : DegPre R) (F : Type) [Field F] [IsAlgClosed F] [Algebra (FractionRing R) F]
    {n : ℕ} (hn : (n : F) ≠ 0) : Nat.card {g : GtPtF D F // n • g = 0} = n ^ (2 * D.P.g) * n ^ D.rank := by
  have hn0 : n ≠ 0 := by rintro rfl; exact hn Nat.cast_zero
  rw [← GtCount.card_torsion_over_zero D F n hn, ← card_torsion hL D.P (TF (R := R) F).hom hn]
  exact GtCount.card_torsion_eq_mul (gtProj D F) n fun b hb =>
    exists_nsmul_eq_of_pow_eq hn0 0 (b := b.toMul) (Eq.trans hb zero_b.symm)
theorem vF_gtExt {J : (Sp F ⟶ D.P.A.left) → D.P.L.ι} (hJ : ∀ ψ, ⊤ ≤ ψ ⁻¹ᵁ D.P.L.U (J ψ))
    {J' : (Sp F' ⟶ D.P.A.left) → D.P.L.ι} (hg : ∀ ψ, ⊤ ≤ ψ ⁻¹ᵁ D.P.L.U (J' ψ)) (hJ' : ∀ ψ, J' (spMap f ≫ ψ) = J ψ)
    (g : GtPtF D F) (χ : D.X) : vF ((gtExt D f hf g).s χ) (𝟙 (Sp F')) J' = f (vF (g.s χ) (𝟙 (Sp F)) J) := by
  let y : Sp F' := IsLocalRing.closedPoint F'
  rw [← vF_ext f hJ hJ', Category.comp_id]
  refine (stalkConst y).injective ((val_eq_vF hg _ _ y).symm.trans (Eq.trans ?_ (val_eq_vF hg _ _ y)))
  exact congrArg Units.val (gtExt_val f hf g χ (y := y) (J := J') fun ψ => hg ψ trivial)
theorem gtExt_injective : Function.Injective (gtExt D f hf) := fun g g' e => by
  have := epi_spMap f
  obtain ⟨y, J, hJ⟩ := exists_good_chart D F
  have hJ₁ : ∀ ψ : Sp F ⟶ D.P.A.left, ⊤ ≤ ψ ⁻¹ᵁ D.P.L.U (J ψ) := fun ψ z _ => pt_eq (R := R) y z ▸ hJ ψ
  obtain ⟨J', hg, hJ'⟩ := exists_gauge f D.P.isLB hJ₁
  have hb := congrArg (fun h : GtPtF D F' => h.b.left) e
  simp only [gtExt_b, Over.comp_left, extMap_left] at hb
  refine gt_ext_val_at (Over.OverMorphism.ext ((cancel_epi (spMap f)).1 hb)) hJ fun χ => Units.ext ?_
  refine (val_eq_vF hJ₁ _ _ y).trans (Eq.trans (congrArg _ (f.injective ?_)) (val_eq_vF hJ₁ _ _ y).symm)
  exact (vF_gtExt f hf hJ₁ hg hJ' g χ).symm.trans
    ((congrArg (fun h : GtPtF D F' => vF (h.s χ) (𝟙 (Sp F')) J') e).trans (vF_gtExt f hf hJ₁ hg hJ' g' χ))
theorem exists_gtExt_of_torsion (hL : Laws) [IsAlgClosed F] [IsAlgClosed F'] {n : ℕ} (hn : (n : F) ≠ 0)
    (g' : GtPtF D F') (h : n • g' = 0) : ∃ g, gtExt D f hf g = g' := by
  have hn0 : n ≠ 0 := by rintro rfl; exact hn Nat.cast_zero
  have hn' : (n : F') ≠ 0 := by rw [← map_natCast f]; exact (map_ne_zero f).2 hn
  let u : {g : GtPtF D F // n • g = 0} → {g : GtPtF D F' // n • g = 0} := fun g =>
    ⟨gtExt D f hf g.1, by rw [← map_nsmul, g.2, map_zero]⟩
  have hu : Function.Injective u := fun a b e => Subtype.ext (gtExt_injective f hf (congrArg Subtype.val e))
  have c := card_gt_torsion hL D F hn
  have c' := card_gt_torsion hL D F' hn'
  have : Finite {g : GtPtF D F' // n • g = 0} := Nat.finite_of_card_ne_zero (by rw [c']; positivity)
  obtain ⟨g, e⟩ := (hu.bijective_of_nat_card_le (c'.trans c.symm).le).2 ⟨g', h⟩
  exact ⟨g.1, congrArg Subtype.val e⟩
variable (hB : D.TauBimult) {k : ℕ}
theorem equiv_qkExt_iff (p q : QkPt D F k) :
    QkPt.Equiv D F' (qkExt hB f hf p) (qkExt hB f hf q) ↔ QkPt.Equiv D F p q := by
  refine ⟨fun h => ?_, qkExt_congr hB f hf⟩
  obtain ⟨z, hy, hg⟩ := (equiv_iff hB _ _).1 h
  refine (equiv_iff hB _ _).2 ⟨z, hy, gtExt_injective f hf ?_⟩
  rw [map_add, gtExt_iota]
  exact hg
theorem exists_qkExt (hL : Laws) [IsAlgClosed F] [IsAlgClosed F'] (hk : (k : F) ≠ 0) (p' : QkPt D F' k) :
    ∃ p, qkExt hB f hf p = p' := by
  have hk0 : k ≠ 0 := by rintro rfl; exact hk Nat.cast_zero
  obtain ⟨q, hq⟩ := exists_qkPt (F := F) hL.mulN (Or.inr hL.polBaseChange) hB hk0 p'.y
  obtain ⟨t, ht⟩ := exists_gtExt_of_torsion f hf hL hk (p'.g - gtExt D f hf q.g) (by
    rw [nsmul_sub, ← map_nsmul, qk_nsmul hB, qk_nsmul hB, gtExt_iota, hq, sub_self])
  have ht0 : k • t = 0 := gtExt_injective f hf (by
    rw [map_nsmul, ht, map_zero, nsmul_sub, ← map_nsmul, qk_nsmul hB, qk_nsmul hB, gtExt_iota, hq, sub_self])
  refine ⟨qkMk hB p'.y (q.g + t) (by rw [nsmul_add, ht0, add_zero, qk_nsmul hB, hq]), qk_ext rfl ?_⟩
  show gtExt D f hf (q.g + t) = _
  rw [map_add, ht, add_sub_cancel]
section Hom
variable {N : NumD F} {N' : NumD F'} (ν : NumOf D F N) (ν' : NumOf D F' N')
  (hJ : ∀ ψ, ν'.J (spMap f ≫ ψ) = ν.J ψ) (hth : ν'.th = ν.th)
def ptHom : N.A →* N'.A :=
  MonoidHom.mk' (fun x => ν'.eA.symm (extMap f hf ≫ ν.eA x)) fun x y => by rw [map_mul, MonObj.comp_mul, map_mul]
theorem eA_ptHom (x : N.A) : ν'.eA (ptHom f hf ν ν' x) = extMap f hf ≫ ν.eA x := ν'.eA.apply_symm_apply _
def rigVal (ν : NumOf D F N) : F :=
  vF (L := D.P.L) (φ := fun _ : PUnit => eSec D.P.A) (ε := fun _ => 1) D.rig (TF (R := R) F).hom ν.J
include hf hJ in
theorem rg_ext : rigVal ν' = f (rigVal ν) := by
  rw [rigVal, rigVal, ← vF_ext f ν.good hJ]
  exact congrArg (fun r => vF (L := D.P.L) (φ := fun _ : PUnit => eSec D.P.A) (ε := fun _ => 1) D.rig r ν'.J)
    (Over.w (extMap (R := R) f hf)).symm
def numHom : NumD.Hom f N N' where
  φ := ptHom f hf ν ν'
  h _ := 1
  h_one := rfl
  θ_eq x y u := by
    simp only [_root_.mul_one]
    refine Units.ext ?_
    show _ = f (N.θ x y u : F)
    rw [ν'.θ_eq, ν.θ_eq, eA_ptHom, eA_ptHom, eA_ptHom, ← comp_lift, ← comp_lift]
    exact vF_ext f ν.good hJ _ _
  σ_eq x := by
    simp only [_root_.mul_one]
    refine Units.ext ?_
    show _ = f (N.σ x : F)
    rw [ν'.σ_eq, ν.σ_eq, ← vF_ext f ν.good hJ, eA_ptHom]
    rfl
  lam := 1
  th_eq x := by
    rw [_root_.mul_one, Units.val_one, _root_.one_mul]
    have h0 : rigVal ν' ≠ 0 := vF_ne_zero ν'.good _ _
    refine mul_right_cancel₀ h0 ((ν'.th_eq _).trans ?_)
    rw [rg_ext f hf ν ν' hJ, ← map_mul, rigVal, ν.th_eq, ← sF_ext f ν.good hJ, eA_ptHom, hth]
    rfl
  e := ν.eX.trans ν'.eX.symm
  c_eq χ := ν'.eA.injective (by
    rw [ν'.c_eq, eA_ptHom, ν.c_eq, AddEquiv.trans_apply, AddEquiv.apply_symm_apply]
    exact (DVR.comp_cP D (extMap f hf) _).symm)
  ψ_eq χ := by
    simp only [_root_.mul_one]
    refine Units.ext ?_
    show _ = f (N.ψ χ : F)
    rw [ν'.ψ_eq, ν.ψ_eq, map_mul, AddEquiv.trans_apply, AddEquiv.apply_symm_apply]
    refine congrArg₂ (· * ·) ?_ (rg_ext f hf ν ν' hJ)
    rw [← vF_ext f ν.good hJ]
    exact congrArg (fun r => vF (D.psi (ν.eX χ)) r ν'.J) ((extMap_jFK f hf).trans (Category.id_comp _)).symm
end Hom
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
def tateExt (hL : Laws) [IsAlgClosed F] [CharZero F] [IsAlgClosed F'] {Dt : Datum H} [Module (𝓞 E) D.X]
    {oa : letI := H.starRing; D.OAct (𝓞 E)} (I : TateIsoQ Dt D oa F)
    (hw : ∀ k, 1 ≤ k → ∀ (p p' : QkPt D F k) (z : F), WeilQkIs D F k p p' z →
      WeilQkIs D F' k (qkExt hB f hf p) (qkExt hB f hf p') (f z)) : TateIsoQ Dt D oa F' where
  ζ n := Units.map f.toMonoidHom (I.ζ n)
  ζ_prim n hn := (I.ζ_prim n hn).map_of_injective (Units.map_injective f.injective)
  ζ_pow n m hn hm := by rw [← map_pow, I.ζ_pow n m hn hm]
  ev n a := qkExt hB f hf (I.ev n a)
  add n hn a b := qkAdd_of_qkExt hB f hf ((qkExt_iff hB f hf _ _).2 rfl) ((qkExt_iff hB f hf _ _).2 rfl)
    ((qkExt_iff hB f hf _ _).2 rfl) (I.add n hn a b)
  lin n hn x a := letI := H.starRing
    qkAct_of_qkExt hB f hf hL.globalFns oa ((qkExt_iff hB f hf _ _).2 rfl) ((qkExt_iff hB f hf _ _).2 rfl)
      (I.lin n hn x a)
  ker n hn a b := (equiv_qkExt_iff f hf hB _ _).trans (I.ker n hn a b)
  onto n hn p' := by
    obtain ⟨p, rfl⟩ := exists_qkExt f hf hB hL (Nat.cast_ne_zero.2 hn.ne') p'
    exact (I.onto n hn p).imp fun a h => qkExt_congr hB f hf h
  tower n m hn hm a := by
    obtain ⟨q, h₁, h₂, h₃⟩ := I.tower n m hn hm a
    refine ⟨qkExt hB f hf q, h₁, (isNsmul_iff_eq _ _ _).2 ?_, qkExt_congr hB f hf h₃⟩
    show gtExt D f hf q.g = m • gtExt D f hf _
    rw [(isNsmul_iff_eq _ _ _).1 h₂, map_nsmul]
  isom n hn a b := by
    have := hw n hn _ _ _ (I.isom n hn a b)
    rw [← map_zpow]
    exact this
end GlobalTheory.ArcExt
end


