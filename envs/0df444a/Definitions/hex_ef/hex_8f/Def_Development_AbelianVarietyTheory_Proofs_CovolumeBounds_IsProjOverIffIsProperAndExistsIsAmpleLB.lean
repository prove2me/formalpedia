-- Prove2me | Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
-- name    : Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T05:22:36.741047+00:00
-- url     : https://prove2.me/theorems/ef8feb9f-7875-5731-80fa-a003763f5248
-- title:
--   Is Proj Over Iff Is Proper And Exists Is Ample LB
-- statement:
--   Definitions and structural lemmas for Is Proj Over Iff Is Proper And Exists Is Ample LB, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/IsProjOverIffIsProperAndExistsIsAmpleLB.lean

import Mathlib
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Definitions.hex_91.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_RelAmpleExternalTensorPowerGroupPower
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Theorems.hex_39.hex_96.Thm_GlobalTheory_AbLaw_isLB_tw
import Theorems.hex_03.hex_36.Thm_GlobalTheory_AbLaw_tw_g
import Theorems.hex_93.hex_91.Thm_GlobalTheory_Cartier_IsRegularFn_pow
import Theorems.hex_18.hex_5c.Thm_GlobalTheory_Cartier_IsRegularSec_secPow
import Theorems.hex_6b.hex_da.Thm_GlobalTheory_IsAmpleLB_exists_cover
import Theorems.hex_15.hex_2f.Thm_GlobalTheory_IsAmpleLB_quasiSeparatedSpace
import Theorems.hex_32.hex_27.Thm_GlobalTheory_IsGenerated_pow
import Theorems.hex_d1.hex_13.Thm_GlobalTheory_LBGerm_mem_secOn_of_germ
import Theorems.hex_7f.hex_00.Thm_GlobalTheory_ProjSpace_IsCoordFamily_exists_mem
import Theorems.hex_0d.hex_67.Thm_GlobalTheory_ProjSpace_O1_isLB
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_08.hex_25.Thm_GlobalTheory_ProjSpace_isAffineOpen_chart
import Theorems.hex_39.hex_9b.Thm_GlobalTheory_ProjSpace_isProjOver_of_veryAmpleBy
import Theorems.hex_fb.hex_28.Thm_GlobalTheory_ProjSpace_surjective_appLE_chart_iff
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_c4.hex_08.Thm_GlobalTheory_Segre_Embeds_box
import Theorems.hex_49.hex_b9.Thm_GlobalTheory_Segre_IsWideProduct_affineOpen
import Theorems.hex_63.hex_0f.Thm_GlobalTheory_Segre_exists_boxSec
import Theorems.hex_0a.hex_51.Thm_GlobalTheory_Segre_gs_compat
import Theorems.hex_b1.hex_09.Thm_GlobalTheory_exists_sec_eq_pow_mul
import Theorems.hex_78.hex_b3.Thm_GlobalTheory_exists_sec_nonzeroLocus_eq_of_lbIso
import Theorems.hex_d1.hex_df.Thm_GlobalTheory_exists_sec_of_refinement
import Theorems.hex_e6.hex_6f.Thm_GlobalTheory_isAffineOpen_nonzeroLocus_inf
import Theorems.hex_9a.hex_60.Thm_GlobalTheory_isGenerated_O1
import Theorems.hex_fd.hex_e1.Thm_GlobalTheory_isLB_lbPow
import Theorems.hex_4b.hex_75.Thm_GlobalTheory_lbIso_lbPow
import Theorems.hex_63.hex_97.Thm_GlobalTheory_mem_nonzeroLocus_iff_isUnit
import Theorems.hex_3f.hex_26.Thm_GlobalTheory_mem_nonzeroLocus_iff_pull
import Theorems.hex_91.hex_a2.Thm_GlobalTheory_nonzeroLocus_chartSec_id
import Theorems.hex_db.hex_4e.Thm_GlobalTheory_nonzeroLocus_eq_of
import Theorems.hex_c8.hex_af.Thm_GlobalTheory_nonzeroLocus_secCast
import Theorems.hex_7a.hex_87.Thm_GlobalTheory_nonzeroLocus_secPow
import Theorems.hex_a5.hex_2f.Thm_GlobalTheory_nonzeroLocus_secPowPull
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_9c.hex_de.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_cocycle
import Theorems.hex_1c.hex_d0.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_div
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_39.hex_15.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_compat
import Theorems.hex_f3.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isProper_str
import Theorems.hex_c1.hex_4c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_unit_ext
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
import Theorems.hex_51.hex_e3.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_div
import Theorems.hex_7e.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_linComb
import Theorems.hex_a9.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_pull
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
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow


set_option autoImplicit false
noncomputable section
namespace GlobalTheory
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.QCoh.Qcqs GlobalTheory.Cartier GlobalTheory.AbLaw GlobalTheory.ProjSpace GlobalTheory.LBGerm
variable {X Y Z S : Scheme.{0}}
section Pull
variable {L : LB X}
end Pull
section Tensor
variable {A B L M N : LB X}
theorem exists_sec_div_mul (hA : A.IsLB) (hB : B.IsLB) (t : (LB.div B A).Sec) (s : A.Sec) :
    ∃ u : B.Sec, ∀ (y : X) k l, y ∈ B.U k → y ∈ A.U l →
      gs (𝟙 X) y _ (u.f k) = gs (𝟙 X) y (B.U k ⊓ A.U l) (t.f (k, l)) * gs (𝟙 X) y _ (s.f l) := by
  have v : ∀ (y : X) (p : B.ι × A.ι), y ∈ B.U p.1 ⊓ A.U p.2 →
      gs (𝟙 X) y (B.U p.1 ⊓ A.U p.2) (@id Γ(X, B.U p.1 ⊓ A.U p.2) (t.f p) * resG X inf_le_right (s.f p.2)) =
        gs (𝟙 X) y (B.U p.1 ⊓ A.U p.2) (t.f p) * gs (𝟙 X) y _ (s.f p.2) := fun y p hy => by
    rw [gs_mul _ y _ hy, gs_res _ y _ hy]
    rfl
  obtain ⟨u, hu⟩ := exists_sec_of_refinement hB (fun p : B.ι × A.ι => B.U p.1 ⊓ A.U p.2) Prod.fst
    (fun _ => inf_le_left)
    (fun y => (exists_chart hB y).elim fun k hk => (exists_chart hA y).elim fun l hl => ⟨(k, l), hk, hl⟩)
    (fun p => @id Γ(X, B.U p.1 ⊓ A.U p.2) (t.f p) * resG X inf_le_right (s.f p.2)) (fun y p q hp hq => by
      have e₁ : gs (𝟙 X) y (B.U p.1 ⊓ A.U p.2) (t.f p) = _ * gs (𝟙 X) y (B.U q.1 ⊓ A.U q.2) (t.f q) :=
        Segre.gs_compat t (𝟙 X) y (k := p) (k' := q) hp hq
      have e₂ := gm_div A B (𝟙 X) y p q ⟨hp, hq⟩
      rw [v y p hp, v y q hq, e₁, Segre.gs_compat s (𝟙 X) y hp.2 hq.2]
      erw [e₂]
      rw [Units.val_mul, mul_mul_mul_comm, mul_assoc (Units.val _), Units.inv_mul, mul_one])
  refine ⟨u, fun y k l hk hl => ?_⟩
  have e := hu y k (k, l) hk ⟨hk, hl⟩
  have c := gm_cocycle hB (𝟙 X) y hk hk hk
  rw [v y (k, l) ⟨hk, hl⟩, mul_eq_left.1 c, Units.val_one, one_mul] at e
  exact e
theorem exists_sec_nonzeroLocus_eq_inf_div (hA : A.IsLB) (hB : B.IsLB) (t : (LB.div B A).Sec) (s : A.Sec) :
    ∃ u : B.Sec, nonzeroLocus u = nonzeroLocus t ⊓ nonzeroLocus s := by
  obtain ⟨u, hu⟩ := exists_sec_div_mul hA hB t s
  refine ⟨u, nonzeroLocus_eq_of _ _ (fun y _ => exists_chart hB y) fun y k hk => ?_⟩
  obtain ⟨l, hl⟩ := exists_chart hA y
  rw [hu y k l hk hl, IsUnit.mul_iff]
  exact and_congr (mem_nonzeroLocus_iff_isUnit t (k := (k, l)) ⟨hk, hl⟩).symm
    (mem_nonzeroLocus_iff_isUnit s hl).symm
def chartPullDivPow (A B : LB X) (n : ℕ) :
    ChartPull (LB.div (lbPow B n) (lbPow A n)) (lbPow (LB.div B A) n) (𝟙 X) where
  idx p := fun _ => (p.1 PUnit.unit, p.2 PUnit.unit)
  le _ _ hy := mem_powChart.2 ⟨mem_powChart.1 hy.1, mem_powChart.1 hy.2⟩
  g y p q hp hq := by
    have hp' : y ∈ B.U (p.1 PUnit.unit) ⊓ A.U (p.2 PUnit.unit) := ⟨mem_powChart.1 hp.1, mem_powChart.1 hp.2⟩
    have hq' : y ∈ B.U (q.1 PUnit.unit) ⊓ A.U (q.2 PUnit.unit) := ⟨mem_powChart.1 hq.1, mem_powChart.1 hq.2⟩
    refine (gm_div (lbPow A n) (lbPow B n) (𝟙 X) y p q ⟨hp, hq⟩).trans (Eq.trans ?_
      (gm_lbPow_g (L := LB.div B A) n (𝟙 X) y (fun _ => (p.1 PUnit.unit, p.2 PUnit.unit))
        (fun _ => (q.1 PUnit.unit, q.2 PUnit.unit)) (mem_powChart.2 hp') (mem_powChart.2 hq')).symm)
    rw [gm_lbPow_g n (𝟙 X) y _ _ hp.1 hq.1, gm_lbPow_g n (𝟙 X) y _ _ hp.2 hq.2, ← inv_pow, ← mul_pow]
    exact congrArg (· ^ n) (gm_div A B (𝟙 X) y (p.1 PUnit.unit, p.2 PUnit.unit) (q.1 PUnit.unit, q.2 PUnit.unit)
      ⟨hp', hq'⟩).symm
theorem exists_sec_pow_nonzeroLocus_eq_inf (hL : L.IsLB) (hM : M.IsLB) (hN : N.IsLB) (H : LBIso M (LB.div N L))
    {n : ℕ} (s : (lbPow L n).Sec) (t : (lbPow M n).Sec) :
    ∃ u : (lbPow N n).Sec, nonzeroLocus u = nonzeroLocus t ⊓ nonzeroLocus s := by
  obtain ⟨t', ht'⟩ := exists_sec_nonzeroLocus_eq_of_lbIso (isLB_lbPow (LB.isLB_div hN hL) n) (isLB_lbPow hM n)
    (lbIso_lbPow H n).symm t
  obtain ⟨u, hu⟩ := exists_sec_nonzeroLocus_eq_inf_div (isLB_lbPow hL n) (isLB_lbPow hN n)
    (chartSec (chartPullDivPow L N n) t') s
  refine ⟨u, ?_⟩
  rw [hu, nonzeroLocus_chartSec_id _ _ fun y _ _ =>
    exists_chart (LB.isLB_div (isLB_lbPow hN n) (isLB_lbPow hL n)) y, ht']
theorem IsAmpleLB.tensor_isGenerated (hL : IsAmpleLB L) (hM : IsGenerated M) (hN : N.IsLB)
    (H : ∃ t : (LB.div (LB.div N L) M).Gen, t.IsGen) : IsAmpleLB N := by
  refine ⟨hN, hL.compactSpace, fun x => ?_⟩
  obtain ⟨n, hn, s, hs, ha⟩ := hL.exists_affine x
  obtain ⟨t, ht⟩ := (hM.pow n).exists_mem x
  obtain ⟨u, hu⟩ := exists_sec_pow_nonzeroLocus_eq_inf hL.isLB hM.isLB hN H s t
  exact ⟨n, hn, u, hu.ge ⟨ht, hs⟩, hu ▸ isAffineOpen_nonzeroLocus_inf (isLB_lbPow hM.isLB n) t ha⟩
end Tensor
section Product
theorem IsAmpleLB.box {L : LB X} {M : LB Y} {N : LB Z} (hL : IsAmpleLB L) (hM : IsAmpleLB M) (hN : N.IsLB)
    {p : Z ⟶ X} {q : Z ⟶ Y} {f : X ⟶ S} {g : Y ⟶ S} (P : IsPullback p q f g) [S.IsSeparated]
    (H : ∃ t : (LB.div (LB.div N (L.pull p)) (M.pull q)).Gen, t.IsGen) : IsAmpleLB N := by
  have hq : QuasiCompact q := by
    have := hL.compactSpace
    have : QuasiCompact (f ≫ terminal.from S) := by
      rw [terminal.comp_from]
      exact (compactSpace_iff_quasiCompact X).1 this
    have : QuasiCompact f := .of_comp f (terminal.from S)
    exact MorphismProperty.of_isPullback (P := @QuasiCompact) P this
  have := hM.compactSpace
  refine ⟨hN, QuasiCompact.compactSpace_of_compactSpace q, fun z => ?_⟩
  obtain ⟨n, hn, s, hs, ha⟩ := hL.exists_affine (p z)
  obtain ⟨m, hm, t, ht, hb⟩ := hM.exists_affine (q z)
  obtain ⟨u, hu⟩ := exists_sec_pow_nonzeroLocus_eq_inf (LB.isLB_pull hL.isLB p) (LB.isLB_pull hM.isLB q) hN H
    (secPowPull (secPow s m) p) (secPowPull (secCast (Nat.mul_comm m n) (secPow t n)) q)
  rw [nonzeroLocus_secPowPull, nonzeroLocus_secPowPull, nonzeroLocus_secCast, nonzeroLocus_secPow _ hn,
    nonzeroLocus_secPow _ hm] at hu
  refine ⟨n * m, Nat.mul_pos hn hm, u, hu.ge ⟨ht, hs⟩, ?_⟩
  have : IsAffine (nonzeroLocus s) := ha
  have : IsAffineHom (((nonzeroLocus s).ι ≫ f) ≫ terminal.from S) := inferInstance
  have h₁ : IsAffineHom ((nonzeroLocus s).ι ≫ f) := .of_comp _ (terminal.from S)
  have h₂ : IsAffineHom ((p ⁻¹ᵁ nonzeroLocus s).ι ≫ q) := MorphismProperty.of_isPullback (P := @IsAffineHom)
    ((isPullback_morphismRestrict p (nonzeroLocus s)).paste_vert P) h₁
  have h₃ := (hb.preimage ((p ⁻¹ᵁ nonzeroLocus s).ι ≫ q)).image_of_isOpenImmersion (p ⁻¹ᵁ nonzeroLocus s).ι
  rwa [Scheme.Hom.comp_preimage, Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
    inf_comm, ← hu] at h₃
theorem IsAmpleLB.linComb_of_isWideProduct [IsAffine S] {L : LB X} (hL : IsAmpleLB L) {j : ℕ} {π : X ⟶ S}
    {π' : Y ⟶ S} {ρ : Fin j → (Y ⟶ X)} (hw : Segre.IsWideProduct π' (fun _ => π) ρ) :
    IsAmpleLB (LB.LinComb L (K := Fin j) ρ (fun _ => 1)) := by
  obtain ⟨n, hn, N, s, hs, ha⟩ := hL.exists_cover
  have hB : (LB.LinComb L (K := Fin j) ρ (fun _ => 1)).IsLB := LB.isLB_linComb hL.isLB _ _
  have le : ∀ (k : (lbPow (LB.LinComb L (K := Fin j) ρ (fun _ => 1)) n).ι) (i : Fin j),
      (lbPow (LB.LinComb L (K := Fin j) ρ (fun _ => 1)) n).U k ≤
        ρ i ⁻¹ᵁ (lbPow L n).U (fun _ => k PUnit.unit i) := fun k i y hy =>
    mem_powChart.2 (Set.mem_iInter.1 (mem_powChart.1 hy) i)
  choose t ht using fun a : Fin j → Fin (N + 1) => Segre.exists_boxSec (P := lbPow L n)
    (P' := lbPow (LB.LinComb L (K := Fin j) ρ (fun _ => 1)) n)
    (idx := fun k i _ => k PUnit.unit i) le (fun y k k' hk hk' => by
      refine (gm_lbPow_g n (𝟙 Y) y k k' hk hk').trans ?_
      refine Eq.trans ?_ (Finset.prod_congr rfl fun i _ =>
        (gm_lbPow_g n (ρ i) y _ _ (le k i hk) (le k' i hk')).symm)
      rw [Finset.prod_pow]
      refine congrArg (· ^ n) ((gm_linComb L ρ (fun _ => 1) (𝟙 Y) y _ _ (mem_powChart.1 hk)
        (mem_powChart.1 hk')).trans ?_)
      simp only [zpow_one, Category.id_comp]) (fun i => s (a i))
  have loc : ∀ a (y : Y), y ∈ nonzeroLocus (t a) ↔ ∀ i, ρ i y ∈ nonzeroLocus (s (a i)) := fun a y => by
    obtain ⟨k, hk⟩ := exists_chart (isLB_lbPow hB n) y
    rw [mem_nonzeroLocus_iff_isUnit (t a) hk, ht a k y hk, IsUnit.prod_univ_iff]
    exact forall_congr' fun i => (mem_nonzeroLocus_iff_pull _ _ _ (le k i hk)).symm
  refine isAmpleLB_of_cover hB hn t (top_le_iff.1 fun y _ => ?_) fun a => ?_
  · choose a ha using fun i => Opens.mem_iSup.1 (hs.ge (Set.mem_univ (ρ i y)))
    exact Opens.mem_iSup.2 ⟨a, (loc a y).2 ha⟩
  · exact (hw.affineOpen ⊤ (fun i => nonzeroLocus (s (a i))) (nonzeroLocus (t a)) (fun _ => le_top) le_top
      (fun i y hy => (loc a y).1 hy i) (fun y _ hy => (loc a y).2 hy) (isAffineOpen_top _) (fun i => ha _)).1
theorem isWideProduct_of_isLimit {G' G : Over S} {j : ℕ} {pr : Fin j → (G' ⟶ G)} (lim : IsLimit (Fan.mk G' pr)) :
    Segre.IsWideProduct G'.hom (fun _ => G.hom) (fun i => (pr i).left) := by
  refine ⟨fun i => Over.w _, fun Z z f hf => ?_⟩
  let c : Fan (fun _ : Fin j => G) := Fan.mk (Over.mk z) (fun i => Over.homMk (f i) (hf i))
  refine ⟨(lim.lift c).left, ⟨Over.w (lim.lift c), fun i =>
    congrArg (fun q => q.left) (lim.fac c ⟨i⟩)⟩, fun g hg => ?_⟩
  exact congrArg (fun q => q.left) (lim.uniq c (Over.homMk g hg.1) (fun i => Over.OverMorphism.ext (hg.2 i.as)))
theorem IsAmpleLB.boxLB [IsAffine S] {G' G : Over S} {j : ℕ} {pr : Fin j → (G' ⟶ G)}
    (lim : IsLimit (Fan.mk G' pr)) {L : LB G.left} (hL : IsAmpleLB L) : IsAmpleLB (boxLB L pr) :=
  hL.linComb_of_isWideProduct (isWideProduct_of_isLimit lim)
end Product
section Projective
variable {R : Type} [CommRing R] {L : LB X}
theorem isClosedImmersion_morphismRestrict_of_surjective (φ : X ⟶ Y) {U : Y.Opens} {W : X.Opens}
    (hU : IsAffineOpen U) (hW : IsAffineOpen W) (e : φ ⁻¹ᵁ U = W) (h : Function.Surjective (φ.appLE U W e.ge).hom) :
    IsClosedImmersion (φ ∣_ U) := by
  subst e
  rw [← Scheme.Hom.app_eq_appLE] at h
  have : IsAffine U := hU
  have : IsAffine (φ ⁻¹ᵁ U) := hW
  rw [MorphismProperty.arrow_mk_iso_iff @IsClosedImmersion
    (Arrow.isoMk hW.isoSpec hU.isoSpec (Scheme.Opens.toSpecΓ_naturality φ _) :
      Arrow.mk (φ ∣_ U) ≅ Arrow.mk (Spec.map (φ.app U)))]
  exact IsClosedImmersion.spec_of_surjective _ h
theorem exists_generators (f : X ⟶ Sp R) [LocallyOfFiniteType f] {W : X.Opens} (hW : IsAffineOpen W) :
    ∃ (m : ℕ) (g : Fin m → Γ(X, W)), Function.Surjective (MvPolynomial.eval₂Hom (baseRingHom f W).hom g) := by
  have h : (baseRingHom f W).hom.FiniteType :=
    (f.finiteType_appLE (isAffineOpen_top _) hW le_top).comp (RingHom.FiniteType.of_surjective _
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of R)).inv).2)
  let _ : Algebra R Γ(X, W) := (baseRingHom f W).hom.toAlgebra
  obtain ⟨m, φ, hφ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 h
  refine ⟨m, fun i => φ (MvPolynomial.X i), fun a => ?_⟩
  obtain ⟨p, rfl⟩ := hφ a
  exact ⟨p, (MvPolynomial.aeval_unique φ ▸ rfl : MvPolynomial.aeval (fun i => φ (MvPolynomial.X i)) p = φ p)⟩
theorem exists_sec_eq_fn_mul_pow [CompactSpace X] [QuasiSeparatedSpace X] (hL : L.IsLB) {n : ℕ}
    (s : (lbPow L n).Sec) (g : Γ(X, nonzeroLocus s)) :
    ∃ N : ℕ, ∀ k, N ≤ k → ∃ u : (lbPow L (n * k)).Sec, ∀ J,
      resG X (inf_le_right : nonzeroLocus s ⊓ (lbPow L (n * k)).U J ≤ _) (u.f J) =
        resG X inf_le_left g * resG X inf_le_right ((secPow s k).f J) := by
  obtain ⟨N, hN⟩ := exists_sec_eq_pow_mul (m := 0) hL s (fun J => resG X inf_le_left g)
    (mem_secOn_of_germ (M := lbPow L 0) _ fun y J J' hs hJ hJ' => by
      rw [gm_lbPow_g 0 (𝟙 X) y J J' hJ hJ', pow_zero, Units.val_one, one_mul]
      exact (gs_res (𝟙 X) y inf_le_left ⟨hs, hJ⟩ g).trans (gs_res (𝟙 X) y inf_le_left ⟨hs, hJ'⟩ g).symm)
  refine ⟨N, fun k hk => ?_⟩
  obtain ⟨u, hu⟩ := hN k hk
  exact ⟨secCast (Nat.zero_add _) u, fun J => (hu J).trans ((mul_comm _ _).trans
    (congrArg (_ * ·) (map_pow _ _ _).symm))⟩
theorem isImmersion_toProj (f : X ⟶ Sp R) {M : ℕ} (t : Fin (M + 1) → L.Sec) (ht : ⨆ i, nonzeroLocus (t i) = ⊤)
    (H : ∀ x : X, ∃ (i : Fin (M + 1)) (W : X.Opens) (e : nonzeroLocus (t i) = W), x ∈ W ∧ IsAffineOpen W ∧
      ∃ (ι : Type) (a : ι → Fin (M + 1)), Function.Surjective (MvPolynomial.eval₂Hom (baseRingHom f W).hom
        fun j => resG X e.ge (secRatio (t i) (t (a j))))) :
    IsImmersion (toProj f t ht) := by
  choose i W e hx hW ι a hs using H
  have : MorphismProperty.RespectsRight @IsImmersion @IsOpenImmersion :=
    ⟨fun i hi g hg => by
      have : IsOpenImmersion i := hi
      have : IsImmersion g := hg
      infer_instance⟩
  have e' := fun x => (toProj_preimage_chart f t ht (i x)).trans (e x)
  refine IsZariskiLocalAtTarget.of_range_subset_iSup (fun x => chart R M (i x)) ?_ fun x => ?_
  · rintro _ ⟨x, rfl⟩
    exact Opens.mem_iSup.2 ⟨x, (e' x).ge (hx x)⟩
  · have := isClosedImmersion_morphismRestrict_of_surjective (toProj f t ht) (isAffineOpen_chart R M (i x))
      (hW x) (e' x) ?_
    · infer_instance
    rw [surjective_appLE_chart_iff, toProj_str, funext fun j => pullRatio_toProj_on f t ht (i x) j (e' x).ge]
    intro b
    obtain ⟨p, rfl⟩ := hs x b
    exact ⟨MvPolynomial.rename (a x) p, MvPolynomial.eval₂_rename _ _ _ _⟩
theorem IsAmpleLB.exists_isImmersion_mul (h : IsAmpleLB L) (f : X ⟶ Sp R) [LocallyOfFiniteType f] :
    ∃ n, 1 ≤ n ∧ ∃ N, ∀ k, N ≤ k → ∃ (M : ℕ) (t : Fin (M + 1) → (lbPow L (n * k)).Sec)
      (ht : ⨆ i, nonzeroLocus (t i) = ⊤), IsImmersion (toProj f t ht) := by
  have := h.compactSpace
  have := h.quasiSeparatedSpace
  obtain ⟨n, hn, c, s, hs, ha⟩ := h.exists_cover
  choose m g hg using fun i => exists_generators f (ha i)
  choose N hN using fun p : Σ i, Fin (m i) => exists_sec_eq_fn_mul_pow h.isLB (s p.1) (g p.1 p.2)
  refine ⟨n, hn, Finset.univ.sup N + 1, fun k hk => ?_⟩
  have hk₁ : 1 ≤ k := le_trans (Nat.le_add_left _ _) hk
  choose u hu using fun p => hN p k ((Finset.le_sup (f := N) (Finset.mem_univ p)).trans (Nat.le_of_succ_le hk))
  obtain ⟨M, hM⟩ := Nat.exists_eq_succ_of_ne_zero
    (Fintype.card_pos (α := Fin (c + 1) ⊕ Σ i, Fin (m i))).ne'
  obtain ⟨t, a, b, hta, htb⟩ : ∃ (t : Fin (M + 1) → (lbPow L (n * k)).Sec) (a : Fin (c + 1) → Fin (M + 1))
      (b : (Σ i, Fin (m i)) → Fin (M + 1)), (∀ i, t (a i) = secPow (s i) k) ∧ ∀ p, t (b p) = u p :=
    let e := Fintype.equivFinOfCardEq hM
    ⟨fun j => Sum.elim (fun i => secPow (s i) k) u (e.symm j), fun i => e (.inl i), fun p => e (.inr p),
      fun i => by simp only [e.symm_apply_apply, Sum.elim_inl], fun p => by
        simp only [e.symm_apply_apply, Sum.elim_inr]⟩
  have loc : ∀ i, nonzeroLocus (t (a i)) = nonzeroLocus (s i) := fun i => by
    rw [hta, nonzeroLocus_secPow _ hk₁]
  refine ⟨M, t, top_le_iff.1 (hs.ge.trans (iSup_le fun i => le_iSup_of_le (a i) (loc i).ge)),
    isImmersion_toProj f t _ fun x => ?_⟩
  obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hs.ge (Set.mem_univ x))
  refine ⟨a i, _, loc i, hi, ha i, Fin (m i), fun j => b ⟨i, j⟩, ?_⟩
  have e : g i = fun j => resG X (loc i).ge (secRatio (t (a i)) (t (b ⟨i, j⟩))) := funext fun j =>
    eq_resG_secRatio _ _ _ fun J => by rw [hta, htb]; exact hu ⟨i, j⟩ J
  exact e ▸ hg i
theorem isClosedImmersion_of_isProper {M : ℕ} (φ : X ⟶ PSpace R M) [IsImmersion φ]
    [IsProper (φ ≫ PSpace.str R M)] : IsClosedImmersion φ := by
  have := isProper_str R M
  have : IsProper φ := .of_comp φ (PSpace.str R M)
  exact .of_isPreimmersion φ φ.isClosedMap.isClosed_range
theorem IsAmpleLB.exists_veryAmpleBy_mul (h : IsAmpleLB L) (f : X ⟶ Sp R) [IsProper f] :
    ∃ n, 1 ≤ n ∧ ∃ N, ∀ k, N ≤ k → ∃ (M : ℕ) (t : Fin (M + 1) → (lbPow L (n * k)).Sec),
      VeryAmpleBy f (lbPow L (n * k)) t := by
  obtain ⟨n, hn, N, H⟩ := h.exists_isImmersion_mul f
  refine ⟨n, hn, N, fun k hk => ?_⟩
  obtain ⟨M, t, ht, H⟩ := H k hk
  have : IsProper (toProj f t ht ≫ PSpace.str R M) := by rwa [toProj_str]
  exact ⟨M, t, (veryAmpleBy_iff f t).2 ⟨ht, isClosedImmersion_of_isProper _⟩⟩
theorem IsAmpleLB.exists_veryAmpleBy (h : IsAmpleLB L) (f : X ⟶ Sp R) [IsProper f] :
    ∃ n, 1 ≤ n ∧ ∃ (M : ℕ) (t : Fin (M + 1) → (lbPow L n).Sec), VeryAmpleBy f (lbPow L n) t := by
  obtain ⟨n, hn, N, H⟩ := h.exists_veryAmpleBy_mul f
  exact ⟨n * (N + 1), Nat.mul_pos hn N.succ_pos, H _ N.le_succ⟩
theorem IsAmpleLB.isProjOver (h : IsAmpleLB L) (f : X ⟶ Sp R) [IsProper f] : IsProjOver f := by
  obtain ⟨_, -, _, _, H⟩ := h.exists_veryAmpleBy f
  exact isProjOver_of_veryAmpleBy H
end Projective
section Twist
variable {L M : LB X}
theorem exists_gen_div_div_tw (hL : L.IsLB) (hM : M.IsLB) :
    ∃ t : (LB.div (LB.div (tw L M 1) L) M).Gen, t.IsGen := by
  have l₁ : ∀ p : ((L.ι × M.ι) × L.ι) × M.ι,
      L.U p.1.1.1 ⊓ M.U p.1.1.2 ⊓ L.U p.1.2 ⊓ M.U p.2 ≤ L.U p.1.1.1 ⊓ L.U p.1.2 := fun p y hy => ⟨hy.1.1.1, hy.1.2⟩
  have l₂ : ∀ p : ((L.ι × M.ι) × L.ι) × M.ι,
      L.U p.1.1.1 ⊓ M.U p.1.1.2 ⊓ L.U p.1.2 ⊓ M.U p.2 ≤ M.U p.1.1.2 ⊓ M.U p.2 := fun p y hy => ⟨hy.1.1.2, hy.2⟩
  have v : ∀ (y : X) (p : ((L.ι × M.ι) × L.ι) × M.ι), y ∈ L.U p.1.1.1 ⊓ M.U p.1.1.2 ⊓ L.U p.1.2 ⊓ M.U p.2 →
      gm (𝟙 X) y _ (res (l₁ p) (L.g p.1.1.1 p.1.2) * res (l₂ p) (M.g p.1.1.2 p.2)) =
        gm (𝟙 X) y _ (L.g p.1.1.1 p.1.2) * gm (𝟙 X) y _ (M.g p.1.1.2 p.2) := fun y p hy => by
    rw [map_mul, gm_res (𝟙 X) y _ hy, gm_res (𝟙 X) y _ hy]
  refine ⟨⟨fun p => res (l₁ p) (L.g p.1.1.1 p.1.2) * res (l₂ p) (M.g p.1.1.2 p.2)⟩,
    fun p q => unit_ext fun y hy => ?_⟩
  have e₁ := gm_div M (LB.div (tw L M 1) L) (𝟙 X) y p q hy
  have e₂ := gm_div L (tw L M 1) (𝟙 X) y p.1 q.1 ⟨hy.1.1, hy.2.1⟩
  have hm : y ∈ L.U p.1.1.1 ⊓ M.U p.1.1.2 ⊓ (L.U q.1.1.1 ⊓ M.U q.1.1.2) := ⟨hy.1.1.1, hy.2.1.1⟩
  have e₃ : gm (𝟙 X) y _ ((tw L M 1).g p.1.1 q.1.1) =
      gm (𝟙 X) y _ (L.g p.1.1.1 q.1.1.1) * gm (𝟙 X) y _ (M.g p.1.1.2 q.1.1.2) :=
    (congrArg (gm (𝟙 X) y _) (tw_g L M 1 p.1.1 q.1.1)).trans (by
      rw [zpow_one]
      exact (map_mul _ _ _).trans (congrArg₂ (· * ·) (gm_res (𝟙 X) y _ hm _) (gm_res (𝟙 X) y _ hm _)))
  refine ((gm_res (𝟙 X) y _ hy _).trans (v y p hy.1)).trans (Eq.symm ((map_mul _ _ _).trans
    ((congrArg₂ (· * ·) (e₁.trans (congrArg (· * _) (e₂.trans (congrArg (· * _) e₃))))
      ((gm_res (𝟙 X) y _ hy _).trans (v y q hy.2))).trans ?_)))
  have a₁ := gm_cocycle hL (𝟙 X) y hy.1.1.1.1 hy.1.1.2 hy.2.1.2
  have a₂ := gm_cocycle hL (𝟙 X) y hy.1.1.1.1 hy.2.1.1.1 hy.2.1.2
  have b₁ := gm_cocycle hM (𝟙 X) y hy.1.1.1.2 hy.1.2 hy.2.2
  have b₂ := gm_cocycle hM (𝟙 X) y hy.1.1.1.2 hy.2.1.1.2 hy.2.2
  rw [eq_mul_inv_of_mul_eq (a₁.trans a₂.symm), eq_mul_inv_of_mul_eq (b₁.trans b₂.symm)]
  have key : ∀ {Γ : Type} [CommGroup Γ] (a b c d e f : Γ),
      a * b * c⁻¹ * d⁻¹ * (e * f) = a * e * c⁻¹ * (b * f * d⁻¹) := fun a b c d e f => by ac_rfl
  exact key _ _ _ _ _ _
theorem IsAmpleLB.tw_one (hL : IsAmpleLB L) (hM : IsGenerated M) : IsAmpleLB (tw L M 1) :=
  hL.tensor_isGenerated hM (isLB_tw hL.isLB hM.isLB 1) (exists_gen_div_div_tw hL.isLB hM.isLB)
end Twist
section Summary
attribute [local instance] Over.cartesianMonoidalCategory
example : IsAmpleLB (tw (O1 ℚ 2) (O1 ℚ 2) 1) := (isAmple_projective_O_one ℚ 2).tw_one (isGenerated_O1 ℚ 2)
example (R : Type) [CommRing R] (m n : ℕ) :
    IsProjOver (pullback.fst (PSpace.str R m) (PSpace.str R n) ≫ PSpace.str R m) := by
  have := isProper_str R m
  have := isProper_str R n
  have hL := LB.isLB_pull (O1_isLB R m) (pullback.fst (PSpace.str R m) (PSpace.str R n))
  have hM := LB.isLB_pull (O1_isLB R n) (pullback.snd (PSpace.str R m) (PSpace.str R n))
  exact ((isAmple_projective_O_one R m).box (isAmple_projective_O_one R n) (isLB_tw hL hM 1) (.of_hasPullback _ _)
    (exists_gen_div_div_tw hL hM)).isProjOver _
end Summary
end GlobalTheory


