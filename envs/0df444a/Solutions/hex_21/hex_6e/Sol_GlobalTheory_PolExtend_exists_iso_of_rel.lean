-- Prove2me | solution 1 for GlobalTheory.PolExtend.exists_iso_of_rel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T09:42:59.605281+00:00
-- url     : https://prove2.me/submissions/aaa622a1-939f-4448-b468-dc265756ee9c

import Mathlib
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_aa.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIsoOfSectionRingEquiv
import Definitions.hex_2c.hex_47.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIsoOfCompatibleAbelianThickenings
import Definitions.hex_d6.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsAffineOpenNonzeroLocusOfUniversallyClosed
import Definitions.hex_19.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLineBundleGeneratorExtendingDensePart
import Definitions.hex_dd.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FiniteResidueFieldIntegralClosurePadicInt
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
import Definitions.hex_c9.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PolAVIsoExtendsOfIsIntegrallyClosed
import Theorems.hex_d9.hex_d8.Thm_GlobalTheory_Algebraise_exists_cover
import Theorems.hex_ee.hex_76.Thm_GlobalTheory_Algebraise_exists_swap
import Theorems.hex_a2.hex_56.Thm_GlobalTheory_Algebraise_gs_scal
import Theorems.hex_97.hex_5a.Thm_GlobalTheory_Algebraise_vl_add_scale
import Theorems.hex_52.hex_af.Thm_GlobalTheory_Algebraise_vl_mul
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_83.hex_1b.Thm_GlobalTheory_AmpleSpan_IsRatio_unique
import Theorems.hex_c1.hex_4e.Thm_GlobalTheory_IndivisibleSection_gs_scal
import Theorems.hex_6b.hex_da.Thm_GlobalTheory_IsAmpleLB_exists_cover
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_13.hex_a5.Thm_GlobalTheory_SecRingIso_Corresp_unique
import Theorems.hex_7e.hex_62.Thm_GlobalTheory_SecRingIso_FnCorresp_exists
import Theorems.hex_74.hex_bd.Thm_GlobalTheory_SecRingIso_FnCorresp_unique
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_a9.hex_dd.Thm_GlobalTheory_SectionRingIso_exists_mul
import Theorems.hex_cb.hex_22.Thm_GlobalTheory_exists_iso_of_sectionRing
import Theorems.hex_c3.hex_24.Thm_GlobalTheory_exists_iso_of_sectionRing_equiv
import Theorems.hex_f5.hex_b6.Thm_GlobalTheory_hom_ext_of_sec_pull_eq
import Theorems.hex_cf.hex_d7.Thm_GlobalTheory_isAffineOpen_nonzeroLocus_of_relAmple
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_e5.hex_66.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_pgen_comp
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_d9.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_comp
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff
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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GlobalTheory GlobalTheory.PolExtend
open GlobalTheory.Algebraise GlobalTheory.SectionRingIso GlobalTheory.GenericExtend TopologicalSpace
namespace GlobalTheory.PolExtend
theorem _root_.solution (hA : AmpleSt) {R : Type} [CommRing R] [IsNoetherianRing R]
    (P P' : PolAV (Spec (CommRingCat.of R))) {T : Scheme.{0}} (g : T ⟶ P.A.left) (g' : T ⟶ P'.A.left)
    (v : LB.Iso (P'.L.pull g') (P.L.pull g)) (hv : v.IsGen) (hbase : g ≫ P.A.hom = g' ≫ P'.A.hom)
    (E₁ : ∀ (n : ℕ) (b : H0 P.L n), ∃! a : H0 P'.L n,
      Rel (T := fun _ => T) (fun _ => g) (fun _ => g') (fun _ => v) a b)
    (E₂ : ∀ (n : ℕ) (a : H0 P'.L n), ∃! b : H0 P.L n,
      Rel (T := fun _ => T) (fun _ => g) (fun _ => g') (fun _ => v) a b) :
    ∃ Ψ : P'.A ≅ P.A, g = g' ≫ Ψ.hom.left ∧ LBIso P'.L (P.L.pull Ψ.hom.left) := by
  have prop : ∀ Q : PolAV (Spec (CommRingCat.of R)), IsProper Q.A.hom := fun Q => Q.isAb.proper
  have cpt : ∀ Q : PolAV (Spec (CommRingCat.of R)), CompactSpace Q.A.left := fun Q =>
    have := prop Q; QuasiCompact.compactSpace_of_compactSpace Q.A.hom
  have qs : ∀ Q : PolAV (Spec (CommRingCat.of R)), QuasiSeparatedSpace Q.A.left := fun Q =>
    have := prop Q; quasiSeparatedSpace_of_quasiSeparated Q.A.hom
  have := prop P; have := prop P'; have := cpt P; have := cpt P'; have := qs P; have := qs P'
  let Rl : ∀ n : ℕ, H0 P'.L n → H0 P.L n → Prop := fun n a b =>
    Rel (T := fun _ => T) (fun _ => g) (fun _ => g') (fun _ => v) a b
  obtain ⟨θ, hθ⟩ : ∃ θ : ∀ n : ℕ, 1 ≤ n → (H0 P'.L n ≃ H0 P.L n), ∀ n hn a, Rl n a (θ n hn a) := by
    refine ⟨fun n hn => ⟨fun a => (E₂ n a).exists.choose, fun b => (E₁ n b).exists.choose, fun a => ?_,
      fun b => ?_⟩, fun n hn a => (E₂ n a).exists.choose_spec⟩
    · exact (E₁ n _).unique (E₁ n _).exists.choose_spec (E₂ n a).exists.choose_spec
    · exact (E₂ n _).unique (E₂ n _).exists.choose_spec (E₁ n b).exists.choose_spec
  have hlin : ∀ (n : ℕ) (hn : 1 ≤ n) (c : R) (a b d : H0 P'.L n),
      (∀ j, d.f j = a.f j + resTop _ (scal P'.A.hom c) * b.f j) →
      ∀ j, (θ n hn d).f j = (θ n hn a).f j + resTop _ (scal P.A.hom c) * (θ n hn b).f j := by
    intro n hn c a b d h
    have : Rl n d (DVR.SecOps.secAdd (θ n hn a) (DVR.SecOps.secScale (scal P.A.hom c) (θ n hn b))) := by
      intro e Z r z j j' hj hj'
      rw [vl_add_scale (a := θ n hn a) (b := θ n hn b) (c := scal P.A.hom c) (fun _ => rfl) _ z hj,
        vl_add_scale h _ z hj', hθ n hn a e Z r z j j' hj hj', hθ n hn b e Z r z j j' hj hj', gs_scal, gs_scal,
        Category.assoc r, Category.assoc r, hbase]
      ring
    rw [(E₂ n d).unique (hθ n hn d) this]
    exact fun _ => rfl
  have hmul : ∀ (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) (a : H0 P'.L n) (b : H0 P'.L m) (d : H0 P'.L (n + m)),
      (∀ j : Fin 1 → P'.L.ι, (show Γ(P'.A.left, ch P'.L j) from d.f j) =
        (show Γ(P'.A.left, ch P'.L j) from a.f j) * (show Γ(P'.A.left, ch P'.L j) from b.f j)) →
      ∀ j : Fin 1 → P.L.ι, (show Γ(P.A.left, ch P.L j) from (θ (n + m) (hn.trans (Nat.le_add_right n m)) d).f j) =
        (show Γ(P.A.left, ch P.L j) from (θ n hn a).f j) * (show Γ(P.A.left, ch P.L j) from (θ m hm b).f j) := by
    intro n m hn hm a b d h
    obtain ⟨d', hd'⟩ := exists_mul (θ n hn a) (θ m hm b)
    have : Rl (n + m) d d' := by
      intro e Z r z j j' hj hj'
      rw [vl_mul hd' _ z hj, vl_mul h _ z hj', hθ n hn a e Z r z j j' hj hj', hθ m hm b e Z r z j j' hj hj']
      ring
    rw [(E₂ _ d).unique (hθ _ _ d) this]
    exact hd'
  have h4 : 1 ≤ 4 := by norm_num
  obtain ⟨κ, t, ht, hta⟩ := exists_cover hA P 4 le_rfl
  obtain ⟨κ', s, hs, -⟩ := exists_cover hA P' 4 le_rfl
  obtain ⟨κ'', s₅, hs₅, -⟩ := exists_cover hA P' (4 + 1) (by norm_num)
  have ms : ∀ x, ∃ i, x ∈ nonzeroLocus (s i) := fun x => Opens.mem_iSup.1 (by rw [hs]; trivial)
  have ms₅ : ∀ x, ∃ i, x ∈ nonzeroLocus (s₅ i) := fun x => Opens.mem_iSup.1 (by rw [hs₅]; trivial)
  obtain ⟨Ψ, hΨ⟩ := exists_iso_of_sectionRing_equiv R P.A P'.A P.L P'.L P.isLB P'.isLB θ hlin hmul
    ⟨4, h4, H0 P'.L 4, id,
      top_le_iff.1 (hs.ge.trans (iSup_le fun i => le_iSup (fun a : H0 P'.L 4 => nonzeroLocus a) (s i))),
      top_le_iff.1 (ht.ge.trans (iSup_le fun i => le_iSup_of_le ((θ 4 h4).symm (t i))
        (congrArg nonzeroLocus ((θ 4 h4).apply_symm_apply (t i))).ge)),
      fun a => ⟨(isAffineOpen_nonzeroLocus_of_relAmple R P'.A P'.L P'.isLB P'.ample 4 h4).1 _,
        (isAffineOpen_nonzeroLocus_of_relAmple R P.A P.L P.isLB P.ample 4 h4).1 _⟩⟩
  obtain ⟨w, hw, H⟩ := GlobalTheory.exists_iso_of_sectionRing R P.A P'.A P.L P'.L P.isLB P'.isLB θ hlin hmul Ψ.hom.left hΨ
    fun x => by
      obtain ⟨i, hi⟩ := ms x
      obtain ⟨k, hk⟩ := ms₅ x
      exact ⟨4, h4, s i, s₅ k, hi, hk⟩
  have H' : ∀ (n : ℕ) (hn : 1 ≤ n) (a : H0 P'.L n) (Z : Scheme.{0}) (r : Z ⟶ P'.A.left) (z : Z) (j : P.L.ι)
      (j' : P'.L.ι), Ψ.hom.left (r z) ∈ P.L.U j → r z ∈ P'.L.U j' →
      vl (θ n hn a) (r ≫ Ψ.hom.left) z (fun _ => j) = (gw w r z j j').val ^ n * vl a r z (fun _ => j') := by
    intro n hn a Z r z j j' hj hj'
    refine (H n hn a Z r z (fun _ => j) (fun _ => j') (fun _ => hj) (fun _ => hj')).trans ?_
    rw [Fin.prod_univ_one, Category.comp_id, zpow_natCast, Units.val_pow_eq_pow_val]
  refine ⟨Ψ, ?_, w, hw⟩
  obtain ⟨y, hy, hy'⟩ := exists_swap _ _ v hv (𝟙 _) _ _ (Category.id_comp _) (Category.id_comp _)
  obtain ⟨y', Tr⟩ := Geo.Tor.exists_comp P'.isLB w y ((isGen_iff w).1 hw) ((isGen_iff y).1 hy) P.isLB
    (LB.isLB_pull P.isLB _)
  refine hom_ext_of_sec_pull_eq _ _ P.L P.isLB ⟨4, h4, κ, t, ht, hta⟩ _ _ y'
    ((isGen_iff y').2 (Tr.pgen_comp P'.isLB ((isGen_iff w).1 hw) ((isGen_iff y).1 hy))) fun n hn b z j j' hj hj' => ?_
  obtain ⟨a, rfl⟩ := (θ n hn).surjective b
  obtain ⟨k, hk⟩ := exists_chart P'.isLB (g' z)
  have h₁ := H' n hn a _ g' z j k hj hk
  have h₂ := hθ n hn a 0 _ (𝟙 T) z j' k hj' hk
  have h₃ := Tr _ (𝟙 _) z j k (fun _ => j') hj hk (mem_pull.2 hj')
  rw [hy' _ (𝟙 _) z j' k hj' hk] at h₃
  simp only [Category.id_comp] at h₂ h₃
  refine h₁.trans (Eq.trans ?_ (congrArg₂ (· * ·) (congrArg (fun t => (t ^ n).val) h₃) h₂).symm)
  rw [Units.val_pow_eq_pow_val, ← _root_.mul_assoc, ← mul_pow, ← Units.val_mul, inv_mul_cancel_right]
end GlobalTheory.PolExtend
