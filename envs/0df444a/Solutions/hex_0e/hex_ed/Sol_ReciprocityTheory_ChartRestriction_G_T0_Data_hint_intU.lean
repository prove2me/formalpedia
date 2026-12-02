-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.T0.Data.hint_intU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T10:35:55.94615+00:00
-- url     : https://prove2.me/submissions/0ebe8580-cdff-4eb0-8355-15fcba1862b0

import Definitions.hex_6f.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_HtDefs
import Definitions.hex_d7.hex_63.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_GoodPrimesProperties
import Definitions.hex_47.hex_dd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_NormFactorizationClause
import Definitions.hex_60.hex_f3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_ComponentFormProperties
import Definitions.hex_9a.hex_45.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_HNormPts
import Definitions.hex_ca.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_KTFiniteDimensional
import Definitions.hex_08.hex_3b.Def_ReciprocityTheory_SemistableReduction_AevalIsWeightedHomogeneous
import Definitions.hex_e7.hex_6a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_HintIntOfBounds
import Definitions.hex_4c.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_HintLogFinprod
import Theorems.hex_d9.hex_1f.Thm_ReciprocityTheory_ChartRestriction_G_T0_hintMH_map
import Theorems.hex_4d.hex_3d.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_hint_evT_eq
import Theorems.hex_02.hex_8d.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_hint_good_split
import Theorems.hex_ef.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_hint_good_of_ne
import Theorems.hex_47.hex_60.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_hint_log_finprod
import Theorems.hex_87.hex_13.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_hint_U_coord_ne
import Theorems.hex_c9.hex_7a.Thm_BlockPoly_translEquiv_apply
import Theorems.hex_f5.hex_09.Thm_GaussValuationUniqueness_sub_apply
import Theorems.hex_a2.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_componentForm_properties
import Theorems.hex_97.hex_9e.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_norm_at_sg
import Theorems.hex_45.hex_4b.Thm_ReciprocityTheory_ChartRestriction_G_T0_GaussGen_translSEquiv_apply
import Theorems.hex_c5.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_T0_NPB_gpt_succ
import Theorems.hex_0a.hex_59.Thm_ReciprocityTheory_ChartRestriction_G_T0_NPB_gpt_zero
import Theorems.hex_b2.hex_1f.Thm_ReciprocityTheory_ChartRestriction_G_T0_NPB_hImg_succ
import Theorems.hex_94.hex_25.Thm_ReciprocityTheory_ChartRestriction_G_T0_NPB_hImg_zero
import Theorems.hex_09.hex_d5.Thm_ReciprocityTheory_ChartRestriction_G_T0_hint_ae_tail
import Theorems.hex_c7.hex_4a.Thm_ReciprocityTheory_ChartRestriction_G_T0_hint_eval_indep
import Theorems.hex_45.hex_ce.Thm_ReciprocityTheory_ChartRestriction_G_T0_hint_fubini
import Theorems.hex_a9.hex_ca.Thm_ReciprocityTheory_ChartRestriction_G_T0_hint_lin_ae
import Theorems.hex_00.hex_90.Thm_ReciprocityTheory_ChartRestriction_G_T0_hint_logInt_tail
import Theorems.hex_a8.hex_b3.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_sphereLinLog
import Theorems.hex_3f.hex_a8.Thm_ReciprocityTheory_MultiplicativeHeights_blockSphereMeasure_isProbability
import Theorems.hex_8b.hex_6f.Thm_ReciprocityTheory_MultiplicativeHeights_isMultiHomogeneous_map_ring
import Theorems.hex_8d.hex_6d.Thm_ReciprocityTheory_MultiplicativeHeights_sphereMeasure_isProbability
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] BlockPoly.translEquiv_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.G.T0.GaussGen.translSEquiv_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.G.T0.NPB.gpt_succ
attribute [local simp] ReciprocityTheory.ChartRestriction.G.T0.NPB.gpt_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.T0.NPB.hImg_succ
attribute [local simp] ReciprocityTheory.ChartRestriction.G.T0.NPB.hImg_zero



set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.T0
open NumberField MeasureTheory ReciprocityTheory.MultiplicativeHeights
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι]
  {Ω : ι → Type} [∀ c, Field (Ω c)] [∀ c, Algebra K (Ω c)]
  {WT : Type} [AddCommGroup WT]
  {A : ι → Type} [∀ c, CommRing (A c)] [∀ c, Algebra (Ω c) (A c)] [∀ c, Algebra K (A c)]
  [∀ c, Algebra (𝓞 K) (A c)]
  {𝒜 : (c : ι) → WT → Submodule (Ω c) (A c)}
open ReciprocityTheory.ChartRestriction.G.T0.Data
variable (d : Data K ι Ω WT A)
namespace ReciprocityTheory.ChartRestriction.G.T0.Data
theorem _root_.solution (hd : d.AxH 𝒜) (h : d.S1) (c : ι) (sg : K →+* ℂ) :
    Integrable (fun z : ReciprocityTheory.MultiplicativeHeights.BlockSphere d.D (d.N + 1) =>
      ∑ᶠ (P : Ω c →+* ℂ) (_ : P ∈ d.ST c sg (d.tOf z)), Real.log ‖d.hintU c P‖)
      (ReciprocityTheory.MultiplicativeHeights.blockSphereProb d.D (d.N + 1)) := by
  letI : Algebra (KTf K d.D d.N) (OmS (Ω c) d.D d.N) := (d.KTtoS h c).toAlgebra
  obtain ⟨F, hF, hF0, hFmh, -, -⟩ := d.componentForm_properties hd h c
  obtain ⟨a, b, ha, hb, hsplit⟩ := d.hint_good_split hd h c
    (fun p => d.nPMM h c (d.w (d.jc c) c) p)
    (fun p _ hp => d.hint_good_of_ne c p
      (f := fun w => (d.fze h c w : ℤ) * d.ordMM c (d.Wres c w) (d.w (d.jc c) c)) hp)
  have hfZ : algebraMap (KTp K d.D d.N) (KTf K d.D d.N) F =
      Algebra.norm (KTf K d.D d.N) (d.rationalBaseRow c) *
      (algebraMap (KTp K d.D d.N) (KTf K d.D d.N) a /
        algebraMap (KTp K d.D d.N) (KTf K d.D d.N) b) := by
    rw [hF, ← hsplit]; rfl
  have hinj := IsFractionRing.injective (KTp K d.D d.N) (KTf K d.D d.N)
  have hb0 : b ≠ 0 := by
    rintro rfl
    rw [map_zero, div_zero, mul_zero, ← map_zero (algebraMap (KTp K d.D d.N) (KTf K d.D d.N))]
      at hfZ
    exact hF0 (hinj hfZ)
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_div, mul_zero, ← map_zero (algebraMap (KTp K d.D d.N) (KTf K d.D d.N))]
      at hfZ
    exact hF0 (hinj hfZ)
  have hkey : Algebra.norm (KTf K d.D d.N) (d.rationalBaseRow c) *
      algebraMap (KTp K d.D d.N) (KTf K d.D d.N) a =
      algebraMap (KTp K d.D d.N) (KTf K d.D d.N) (F * b) := by
    have hbne : algebraMap (KTp K d.D d.N) (KTf K d.D d.N) b ≠ 0 :=
      (map_ne_zero_iff _ hinj).2 hb0
    rw [map_mul, hfZ]
    field_simp
  have hmi := MvPolynomial.map_injective (σ := TVar d.D d.N) sg sg.injective
  have hFc0 : MvPolynomial.map sg F ≠ 0 := (map_ne_zero_iff _ hmi).2 hF0
  have hac0 : MvPolynomial.map sg a ≠ 0 := (map_ne_zero_iff _ hmi).2 ha0
  have hbc0 : MvPolynomial.map sg b ≠ 0 := (map_ne_zero_iff _ hmi).2 hb0
  have hFcmh := isMultiHomogeneous_map_ring _ F hFmh sg
  obtain ⟨αa, hαa0, hαa⟩ := hintMH_map ha sg
  obtain ⟨αb, hαb0, hαb⟩ := hintMH_map hb sg
  have hn : 0 < d.N + 1 := Nat.succ_pos _
  haveI := sphereMeasure_isProbability hn
  haveI := blockSphereMeasure_isProbability (B := d.D) hn
  have I1 := hint_fubini hn hFc0 hFcmh
  have I2 := hint_logInt_tail hn hac0 hαa hαa0 0
  have I3 := hint_logInt_tail hn hbc0 hαb hαb0 0
  refine (((I1.sub I2).add I3).add
    (integrable_const ((d.delc c : ℝ) * (harmonic d.N : ℝ) / 2))).congr ?_
  filter_upwards [d.norm_at_sg hd h c sg, hint_ae_tail hn hac0 hαa hαa0 0,
    hint_ae_tail hn hbc0 hαb hαb0 0] with z hz haz hbz
  obtain ⟨hfin, hcard, -, hcl2⟩ := hz
  set S := d.ST c sg (d.tOf z) with hS
  have hind : ∀ (q : MvPolynomial (Fin (d.D + 1) × Fin (d.N + 1)) ℂ) (α : Fin (d.D + 1) → ℕ),
      α 0 = 0 → IsMultiHomogeneous α q → ∀ t0 : Fin (d.N + 1) → ℂ,
      MvPolynomial.eval (hintPt t0 z) q = MvPolynomial.eval (hintPt 0 z) q := by
    intro q α h0 hq t0
    refine hint_eval_indep hq h0 _ _ ?_
    rintro ⟨i, j⟩ hi
    obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 hi
    rfl
  have hlin : ∀ᵐ s ∂(sphereProb (d.N + 1)), ∀ P ∈ S,
      ∑ j, (WithLp.ofLp (d.hintU c P)) j * spherePoint s j ≠ 0 :=
    (Filter.eventually_all_finite hfin).2 fun P _ => hint_lin_ae _ (d.hint_U_coord_ne hd c P)
  have hpt : ∀ᵐ s ∂(sphereProb (d.N + 1)),
      Real.log ‖MvPolynomial.eval (hintPt (spherePoint s) z) (MvPolynomial.map sg F)‖ =
        Real.log ‖MvPolynomial.eval (hintPt 0 z) (MvPolynomial.map sg a)‖ -
          Real.log ‖MvPolynomial.eval (hintPt 0 z) (MvPolynomial.map sg b)‖ +
          ∑ P ∈ hfin.toFinset,
            Real.log ‖∑ j, (WithLp.ofLp (d.hintU c P)) j * spherePoint s j‖ := by
    filter_upwards [hlin] with s hs
    have haz' : d.evT sg (spherePoint s) (d.tOf z) a ≠ 0 := by
      rw [hint_evT_eq, hind _ _ hαa0 hαa]; exact haz
    have hq := hcl2 (F * b) a (spherePoint s) ha0 hkey haz'
    rw [hint_evT_eq, hint_evT_eq, map_mul, map_mul, hind _ _ hαa0 hαa,
      hind (MvPolynomial.map sg b) _ hαb0 hαb] at hq
    have hL : ∀ P ∈ S, (∑ j, spherePoint s j * P (ratio (Ω := Ω c) (d.w j c) (d.w (d.jc c) c))) ≠ 0 := by
      intro P hP
      have := hs P hP
      simpa [hintU, mul_comm] using this
    have hprod0 : (∏ᶠ (P : Ω c →+* ℂ) (_ : P ∈ S),
        ∑ j, spherePoint s j * P (ratio (Ω := Ω c) (d.w j c) (d.w (d.jc c) c))) ≠ 0 := by
      rw [finprod_mem_eq_finite_toFinset_prod _ hfin]
      exact Finset.prod_ne_zero_iff.2 fun P hP => hL P (hfin.mem_toFinset.1 hP)
    have hFz : MvPolynomial.eval (hintPt (spherePoint s) z) (MvPolynomial.map sg F) ≠ 0 := by
      intro h0; rw [h0, zero_mul, zero_div] at hq; exact hprod0 hq.symm
    have heq : MvPolynomial.eval (hintPt (spherePoint s) z) (MvPolynomial.map sg F) =
        MvPolynomial.eval (hintPt 0 z) (MvPolynomial.map sg a) *
          (∏ᶠ (P : Ω c →+* ℂ) (_ : P ∈ S),
            ∑ j, spherePoint s j * P (ratio (Ω := Ω c) (d.w j c) (d.w (d.jc c) c))) /
          MvPolynomial.eval (hintPt 0 z) (MvPolynomial.map sg b) := by
      rw [← hq]; field_simp
    rw [heq, norm_div, norm_mul, Real.log_div (by simpa using mul_ne_zero haz hprod0)
      (norm_ne_zero_iff.2 hbz), Real.log_mul (norm_ne_zero_iff.2 haz)
      (norm_ne_zero_iff.2 hprod0), ← hint_log_finprod _ hfin _ hL,
      finsum_mem_eq_finite_toFinset_sum _ hfin]
    have : ∀ P ∈ hfin.toFinset, Real.log ‖∑ j, spherePoint s j *
        P (ratio (Ω := Ω c) (d.w j c) (d.w (d.jc c) c))‖ =
        Real.log ‖∑ j, (WithLp.ofLp (d.hintU c P)) j * spherePoint s j‖ := by
      intro P _; simp [hintU, mul_comm]
    rw [Finset.sum_congr rfl this]; ring
  have hInt : ∀ P ∈ hfin.toFinset, Integrable (fun s : UnitSphereC (d.N + 1) =>
      Real.log ‖∑ j, (WithLp.ofLp (d.hintU c P)) j * spherePoint s j‖) (sphereProb (d.N + 1)) :=
    fun P _ => (ReciprocityTheory.MultiplicativeHeights.Closed.sphereLinLog (d.N + 1) (d.hintU c P)
      (fun h0 => d.hint_U_coord_ne hd c P (by rw [h0]; rfl))).1
  simp only [Pi.add_apply, Pi.sub_apply]
  rw [integral_congr_ae hpt, integral_add (integrable_const _) (integrable_finset_sum _ hInt),
    integral_const, integral_finset_sum _ hInt, finsum_mem_eq_finite_toFinset_sum _ hfin]
  have hval : ∀ P ∈ hfin.toFinset, ∫ s, Real.log ‖∑ j, (WithLp.ofLp (d.hintU c P)) j *
      spherePoint s j‖ ∂(sphereProb (d.N + 1)) = Real.log ‖d.hintU c P‖ - (harmonic d.N : ℝ) / 2 := by
    intro P _
    have := (ReciprocityTheory.MultiplicativeHeights.Closed.sphereLinLog (d.N + 1) (d.hintU c P)
      (fun h0 => d.hint_U_coord_ne hd c P (by rw [h0]; rfl))).2
    simpa using this
  rw [Finset.sum_congr rfl hval, Finset.sum_sub_distrib, Finset.sum_const,
    ← Set.ncard_eq_toFinset_card _ hfin, hcard]
  simp only [probReal_univ, one_smul, nsmul_eq_mul]
  ring
end ReciprocityTheory.ChartRestriction.G.T0.Data
