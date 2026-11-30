-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartNakayamaGen_chart_nakayama_1a07eb7b9a26
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:47:58.865586+00:00
-- url     : https://prove2.me/submissions/8edeff1c-1534-4462-8035-74a0c473351d

import Mathlib
import Definitions.hex_d6.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGenNear
import Definitions.hex_27.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChartNakayamaGenAgree
import Definitions.hex_1e.hex_3c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChartNakayamaGenLocal
import Theorems.hex_17.hex_06.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartNakayamaGen_isMultiHomog_comp_mul_a0ee79acb334
import Theorems.hex_1f.hex_1b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartNakayamaGen_isMultiHomog_comp_e5372fc1f716
import Theorems.hex_07.hex_71.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartNakayamaGen_exists_comp_notMem_8ad9027efc0a
import Theorems.hex_f7.hex_0c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartNakayamaGen_comp_relation_cd0d0c5b4062
import Theorems.hex_5b.hex_7e.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartNakayamaGen_smul_mk_cancel_7601871c6a93
import Theorems.hex_13.hex_55.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartNakayamaGen_sum_mk_one_909616af2f93
import Theorems.hex_ee.hex_4c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartNakayamaGen_exists_smul_mem_span_of_mem_span_5603832cb1fc
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_ad.hex_84.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartNakayamaGen_cellMon_notMem_e5e40e0ee9a9
import Theorems.hex_4a.hex_28.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartNakayamaGen_chartMon_mem_f47751303c83
import Theorems.hex_2b.hex_8e.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartNakayamaGen_isMultiHomog_chartMon_45daf455ba86
import Theorems.hex_af.hex_16.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartNakayamaGen_isMultiHomog_prod_e5b2ff989c93
import Theorems.hex_a8.hex_8a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenSESStep_cellMon_homog_9faa70fa300d
import Theorems.hex_1d.hex_47.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenSESStep_isMultiHomog_mul_0a86f7155eda
import Theorems.hex_e3.hex_f6.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenSESStep_locPart_normal_f08e45df3bf5
import Theorems.hex_a2.hex_20.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenSESStep_mk_mem_locPart_8ee0fd2ff896
import Theorems.hex_80.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenTwistGenerated_isMultiHomog_mul_cbf4b44d761d
import Theorems.hex_c3.hex_4b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenTwistGenerated_mk_mem_locPart_d3ad6ec39814
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.ChartNakayamaGen
set_option linter.unusedSectionVars false
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.ChartNakayamaGen
theorem _root_.solution {M : Type} [AddCommGroup M] [Module (MRingOver S ι) M] [Module S M]
    [IsScalarTower S (MRingOver S ι) M] {𝓜 : (K → ℤ) → Submodule S M} {P : Ideal (MRingOver S ι)} {d : K → ℤ}
    (hS : IsNoetherianRing S) (hM : Module.Finite (MRingOver S ι) M) (h𝓜 : KH.IsMGraded S ι 𝓜)
    (hP : P.IsPrime) (c : ∀ k, ι k) (hc : ∀ k, (X ⟨k, c k⟩ : MRingOver S ι) ∉ P)
    (hgen : ∀ x ∈ KH.locPart ι 𝓜 (KH.cellMon S (chart c).1) d, ∃ z ∈ KH.cechZc ι 𝓜 d 0,
      x - z (chart c) ∈ locIdealPart 𝓜 (KH.cellMon S (chart c).1) P d) :
    ∃ (f₀ : MRingOver S ι) (δ₀ : K → ℕ), IsMultiHomog f₀ δ₀ ∧ f₀ ∉ P ∧
      ∀ x ∈ KH.locPart ι 𝓜 (KH.cellMon S (chart c).1) d, ∃ (t : MRingOver S ι) (a : K → ℕ) (r : ℕ)
        (p : Fin r → MRingOver S ι) (z : Fin r → KH.CechC S ι M 0),
        t ∈ KH.cellMon S (chart c).1 ∧ IsMultiHomog t a ∧ (∀ j, IsMultiHomog (p j) (a + δ₀)) ∧
        (∀ j, z j ∈ KH.cechZc ι 𝓜 d 0) ∧ (f₀ * t) • x = ∑ j, p j • z j (chart c) := by
  have := hS
  have := hM
  set T := KH.cellMon S (chart c).1 with hT
  have : IsNoetherianRing (Localization T) := IsLocalization.isNoetherianRing T _ inferInstance
  set Z : Set (LocalizedModule T M) := {w | ∃ z ∈ KH.cechZc ι 𝓜 d 0, w = z (chart c)} with hZ
  set N : Submodule (Localization T) (LocalizedModule T M) := Submodule.span _ Z with hN
  set 𝔮 : Ideal (Localization T) := P.map (algebraMap (MRingOver S ι) (Localization T)) with h𝔮
  have hdisj : ∀ v ∈ T, v ∉ P := fun v hv => cellMon_notMem hP hc hv

  have hideal : ∀ w ∈ locIdealPart 𝓜 T P d,
      w ∈ 𝔮 • (⊤ : Submodule (Localization T) (LocalizedModule T M)) := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨p, a, y, hp, -, -, rfl⟩ := hw
      rw [← algebraMap_smul (Localization T) p y]
      exact Submodule.smul_mem_smul (Ideal.mem_map_of_mem _ hp) Submodule.mem_top
    | zero => exact zero_mem _
    | add x y _ _ hx hy => exact add_mem hx hy
    | smul s x _ hx =>
      have e : s • x = (algebraMap (MRingOver S ι) (Localization T) (C s : MRingOver S ι)) • x := by
        induction x using LocalizedModule.induction_on with
        | h m t =>
          rw [algebraMap_smul, LocalizedModule.smul'_mk, LocalizedModule.smul'_mk, ← MvPolynomial.algebraMap_eq,
            algebraMap_smul]
      rw [e]
      exact Submodule.smul_mem _ _ hx

  have hmk1 : ∀ m : M, LocalizedModule.mk m (1 : T) ∈ N ⊔ 𝔮 • ⊤ := by
    intro m
    have hm : m ∈ ⨆ e, 𝓜 e := by
      rw [h𝓜.1.submodule_iSup_eq_top]
      exact Submodule.mem_top
    refine Submodule.iSup_induction (motive := fun m => LocalizedModule.mk m (1 : T) ∈ N ⊔ 𝔮 • ⊤) 𝓜 hm
      ?_ ?_ ?_
    · intro e m hm
      obtain ⟨gp, gn, hg⟩ : ∃ gp gn : K → ℕ, e + (fun k => (gn k : ℤ)) = d + fun k => (gp k : ℤ) :=
        ⟨fun k => (e k - d k).toNat, fun k => (-(e k - d k)).toNat, funext fun k => by
          simp only [Pi.add_apply]
          linarith [Int.toNat_sub_toNat_neg (e k - d k)]⟩
      have hx : LocalizedModule.mk (chartMon (S := S) c gn • m) (⟨chartMon (S := S) c gp, chartMon_mem c gp⟩ : T) ∈
          KH.locPart ι 𝓜 T d := by
        refine GenSESStep.mk_mem_locPart _ _ gp (isMultiHomog_chartMon c gp) ?_
        rw [← hg]
        exact h𝓜.2 _ _ _ _ (isMultiHomog_chartMon c gn) hm
      obtain ⟨z, hz, hxz⟩ := hgen _ hx
      have hx' : LocalizedModule.mk (chartMon (S := S) c gn • m) (⟨chartMon (S := S) c gp, chartMon_mem c gp⟩ : T) ∈
          N ⊔ 𝔮 • ⊤ := by
        rw [← sub_add_cancel (LocalizedModule.mk _ _) (z (chart c))]
        exact add_mem (Submodule.mem_sup_right (hideal _ hxz))
          (Submodule.mem_sup_left (Submodule.subset_span ⟨z, hz, rfl⟩))
      have e : LocalizedModule.mk m (1 : T) =
          Localization.mk (chartMon (S := S) c gp) (⟨chartMon (S := S) c gn, chartMon_mem c gn⟩ : T) •
            LocalizedModule.mk (chartMon (S := S) c gn • m) (⟨chartMon (S := S) c gp, chartMon_mem c gp⟩ : T) := by
        rw [LocalizedModule.mk_smul_mk, LocalizedModule.mk_eq]
        refine ⟨1, ?_⟩
        simp only [one_smul, Submonoid.smul_def, Submonoid.coe_mul, ← mul_smul, mul_comm]
      rw [e]
      exact Submodule.smul_mem _ _ hx'
    · rw [LocalizedModule.zero_mk]
      exact zero_mem _
    · intro x y hx hy
      have e : LocalizedModule.mk (x + y) (1 : T) = LocalizedModule.mk x 1 + LocalizedModule.mk y 1 := by
        rw [LocalizedModule.mk_add_mk, one_smul, one_smul, mul_one]
      rw [e]
      exact add_mem hx hy
  have htop : (⊤ : Submodule (Localization T) (LocalizedModule T M)) ≤ N ⊔ 𝔮 • ⊤ := by
    intro w _
    induction w using LocalizedModule.induction_on with
    | h m s =>
      have e : LocalizedModule.mk m s =
          Localization.mk (1 : MRingOver S ι) s • LocalizedModule.mk m (1 : T) := by
        rw [LocalizedModule.mk_smul_mk, one_smul, mul_one]
      rw [e]
      exact Submodule.smul_mem _ _ (hmk1 m)

  obtain ⟨r, hr1, hrN⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup (I := 𝔮) (N := N)
    (N' := ⊤) (P := ⊤) Module.Finite.fg_top le_rfl htop
  obtain ⟨⟨q, s⟩, rfl⟩ := IsLocalization.mk'_surjective T r
  have hqs : q - (s : MRingOver S ι) ∈ P := by
    have h1 : algebraMap (MRingOver S ι) (Localization T) (q - s) ∈ 𝔮 := by
      have := 𝔮.mul_mem_left (algebraMap (MRingOver S ι) (Localization T) (s : MRingOver S ι)) hr1
      rwa [mul_sub, IsLocalization.mk'_spec', mul_one, ← map_sub] at this
    have hc' := IsLocalization.under_map_of_isPrime_disjoint T (Localization T) hP
      (Set.disjoint_left.mpr fun v hv hvP => hdisj v hv hvP)
    rw [← hc']
    exact h1
  have hq : q ∉ P := fun hq => hdisj s s.2 (by simpa using P.sub_mem hq hqs)
  obtain ⟨δ₀, hδ⟩ := exists_comp_notMem hq
  refine ⟨comp (fun k => (δ₀ k : ℤ)) q, δ₀, isMultiHomog_comp fun _ => rfl, hδ, fun x hx => ?_⟩

  have hrx : IsLocalization.mk' (Localization T) q s • x ∈ N :=
    hrN (Submodule.smul_mem_pointwise_smul x _ ⊤ Submodule.mem_top)
  obtain ⟨v, hv, hvx⟩ := exists_smul_mem_span_of_mem_span hrx
  have hqx : (v * q) • x ∈ Submodule.span (MRingOver S ι) Z := by
    have h := Submodule.smul_mem _ (s : MRingOver S ι) hvx
    have e : (s : MRingOver S ι) • v • IsLocalization.mk' (Localization T) q s • x = (v * q) • x := by
      rw [← algebraMap_smul (Localization T) (s : MRingOver S ι), ← algebraMap_smul (Localization T) v,
        ← algebraMap_smul (Localization T) (v * q), smul_smul, smul_smul, map_mul, mul_right_comm,
        IsLocalization.mk'_spec', mul_comm]
    rwa [e] at h
  obtain ⟨n, b, g, hsum⟩ := Submodule.mem_span_set'.mp hqx
  choose z hz hzg using fun i => (g i).2
  have hzI : ∀ i, z i (chart c) ∈ KH.locPart ι 𝓜 T d :=
    fun i => Submodule.mem_pi.mp (hz i).1 (chart c) (Set.mem_univ _)
  choose mi ti ai hti hmi hzeq using fun i => GenSESStep.locPart_normal h𝓜 (hzI i)
  obtain ⟨m, t, a, ht, hm, rfl⟩ := GenSESStep.locPart_normal h𝓜 hx
  obtain ⟨γ, hγ⟩ := GenSESStep.cellMon_homog hv

  set u : MRingOver S ι := ∏ j, (ti j : MRingOver S ι) with hu
  have huT : u ∈ T := Submonoid.prod_mem _ fun j _ => (ti j).2
  have hu_homog : IsMultiHomog u (∑ j, ai j) := isMultiHomog_prod _ _ _ fun j _ => hti j
  have hui_homog : ∀ i, IsMultiHomog (∏ j ∈ Finset.univ.erase i, (ti j : MRingOver S ι))
      (∑ j ∈ Finset.univ.erase i, ai j) := fun i => isMultiHomog_prod _ _ _ fun j _ => hti j
  have hper : ∀ i, u • LocalizedModule.mk (mi i) (ti i) =
      LocalizedModule.mk ((∏ j ∈ Finset.univ.erase i, (ti j : MRingOver S ι)) • mi i) 1 := by
    intro i
    rw [hu, ← Finset.prod_erase_mul Finset.univ (fun j => (ti j : MRingOver S ι)) (Finset.mem_univ i),
      smul_mk_cancel]
  have h3 : LocalizedModule.mk ((u * (v * q)) • m) t =
      LocalizedModule.mk (∑ i, b i • (∏ j ∈ Finset.univ.erase i, (ti j : MRingOver S ι)) • mi i) (1 : T) := by
    have h : u • (∑ i, b i • (g i : LocalizedModule T M)) = u • ((v * q) • LocalizedModule.mk m t) := by
      rw [hsum]
    rw [LocalizedModule.smul'_mk, LocalizedModule.smul'_mk, smul_smul, Finset.smul_sum] at h
    rw [← h, ← sum_mk_one]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hzg i, hzeq i, smul_comm, hper i, LocalizedModule.smul'_mk]
  obtain ⟨v', hv'⟩ := LocalizedModule.mk_eq.mp h3
  simp only [one_smul, Submonoid.smul_def] at hv'
  obtain ⟨γ', hγ'⟩ := GenSESStep.cellMon_homog v'.2

  have hrel : q • (((v' : MRingOver S ι) * u * v) • m) =
      ∑ i, b i • (((v' : MRingOver S ι) * t * ∏ j ∈ Finset.univ.erase i, (ti j : MRingOver S ι)) • mi i) := by
    have e₁ : q • (((v' : MRingOver S ι) * u * v) • m) = (v' : MRingOver S ι) • (u * (v * q)) • m := by
      simp only [smul_smul]
      congr 1
      ring
    rw [e₁, hv', Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [smul_smul]
    congr 1
    ring
  have hm₀ : ((v' : MRingOver S ι) * u * v) • m ∈
      𝓜 ((d + fun k => (a k : ℤ)) + fun k => ((γ' + ∑ j, ai j + γ) k : ℤ)) :=
    h𝓜.2 _ _ _ _ (GenSESStep.isMultiHomog_mul (GenSESStep.isMultiHomog_mul hγ' hu_homog) hγ) hm
  have hm₁ : ∀ i, ((v' : MRingOver S ι) * t * ∏ j ∈ Finset.univ.erase i, (ti j : MRingOver S ι)) • mi i ∈
      𝓜 (d + fun k => ((γ' + a + ∑ j, ai j) k : ℤ)) := by
    intro i
    have h := h𝓜.2 _ _ _ _ (GenSESStep.isMultiHomog_mul (GenSESStep.isMultiHomog_mul hγ' ht) (hui_homog i))
      (hmi i)
    have e : ((d + fun k => (ai i k : ℤ)) + fun k => ((γ' + a + ∑ j ∈ Finset.univ.erase i, ai j) k : ℤ)) =
        d + fun k => ((γ' + a + ∑ j, ai j) k : ℤ) := by
      funext k
      have := congrFun (Finset.sum_erase_add Finset.univ ai (Finset.mem_univ i)) k
      simp only [Pi.add_apply] at this ⊢
      push_cast
      omega
    rwa [e] at h
  have hcomp := comp_relation h𝓜
    (G := ((d + fun k => (a k : ℤ)) + fun k => ((γ' + ∑ j, ai j + γ) k : ℤ)) + fun k => (δ₀ k : ℤ))
    hm₀ hm₁ hrel
  rw [add_sub_cancel_left] at hcomp
  refine ⟨(v' : MRingOver S ι) * u * v * t, γ' + ∑ j, ai j + γ + a, n,
    fun i => comp ((((d + fun k => (a k : ℤ)) + fun k => ((γ' + ∑ j, ai j + γ) k : ℤ)) +
      fun k => (δ₀ k : ℤ)) - (d + fun k => ((γ' + a + ∑ j, ai j) k : ℤ))) (b i) *
        ((v' : MRingOver S ι) * t * (∏ j ∈ Finset.univ.erase i, (ti j : MRingOver S ι)) * ti i),
    z, T.mul_mem (T.mul_mem (T.mul_mem v'.2 huT) hv) t.2,
    GenSESStep.isMultiHomog_mul (GenSESStep.isMultiHomog_mul (GenSESStep.isMultiHomog_mul hγ' hu_homog) hγ) ht,
    fun i => ?_, fun i => hz i, ?_⟩
  · refine isMultiHomog_comp_mul (GenSESStep.isMultiHomog_mul (GenSESStep.isMultiHomog_mul
      (GenSESStep.isMultiHomog_mul hγ' ht) (hui_homog i)) (hti i)) fun k => ?_
    have := congrFun (Finset.sum_erase_add Finset.univ ai (Finset.mem_univ i)) k
    simp only [Pi.add_apply, Pi.sub_apply] at this ⊢
    push_cast
    omega
  · rw [← mul_assoc, smul_mk_cancel, mul_smul, hcomp, ← sum_mk_one]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only
    rw [hzeq i, ← mul_assoc, smul_mk_cancel]
    congr 1
    exact (mul_smul _ _ _).symm
end GroundTheory.Heights₂.Heights.HilbertSamuel.ChartNakayamaGen
