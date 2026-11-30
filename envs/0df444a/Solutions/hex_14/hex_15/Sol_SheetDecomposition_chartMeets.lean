-- Prove2me | solution 1 for SheetDecomposition.chartMeets
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:52:55.922131+00:00
-- url     : https://prove2.me/submissions/fdc74470-a163-48db-b58e-26e439b63a3d

import Definitions.hex_56.hex_be.Def_Development_WeilBound_CoreStatements_VolumeEquality_RootBranches
import Definitions.hex_a8.hex_f5.Def_Development_WeilBound_CoreStatements_VolumeEquality_ChartMeetsAlg
import Definitions.hex_e7.hex_08.Def_Development_WeilBound_CoreStatements_VolumeEquality_ChartMeetsPoint
import Definitions.hex_2a.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PIntDomainDim
import Definitions.hex_0c.hex_de.Def_Development_WeilBound_CoreStatements_VolumeEquality_ChartMeets
import Theorems.hex_88.hex_13.Thm_SheetDecomposition_trdeg_of_arithVar
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_70.hex_57.Thm_GlobalTheory_CompanionTheory_Ar_CptOrigin_IsFibreWeight_congr
import Theorems.hex_e8.hex_08.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_isUnit
import Theorems.hex_fc.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_mul
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_ea.hex_23.Thm_GlobalTheory_IsBicharacter_mul
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_bd.hex_b1.Thm_GroundTheory_Arith_Toric_LowerBound_mono
import Theorems.hex_3a.hex_32.Thm_GroundTheory_Arith_Toric_LowerBound_mul
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_db.hex_6e.Thm_SheetDecomposition_ChartAlg_not_eventually_zero
import Theorems.hex_c1.hex_35.Thm_SheetDecomposition_ChartForm_exists_form
import Theorems.hex_53.hex_d6.Thm_SheetDecomposition_ChartForm_exists_point
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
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
noncomputable section
open SheetDecomposition
open AlgebraicGeometry CategoryTheory Filter Topology MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar
namespace SheetDecomposition
theorem _root_.solution : ChartMeets := by
  intro X Ω _ _ ξ K _ J _ y n Bd χ U htie hspec harith hU
  haveI : (mCoordIdeal y).IsPrime := harith.2.1.1
  have hhom : IsMultiHomogIdeal (mCoordIdeal y) := harith.2.1.2.1
  have hconv : ∀ (w : (k : K) × J k → ℂ) (f : MvPolynomial ((k : K) × J k) ℤ),
      aeval w f = MvPolynomial.eval w (MvPolynomial.map (Int.castRingHom ℂ) f) := by
    intro w f
    rw [MvPolynomial.eval_map, MvPolynomial.aeval_def, algebraMap_int_eq]
  have hscale : ∀ (c : K → ℂ) (w : (k : K) × J k → ℂ) (s : MvPolynomial ((k : K) × J k) ℤ)
      (a : K → ℕ), IsMultiHomog s a → aeval (torusSmul c w) s = (∏ k, c k ^ a k) * aeval w s := by
    intro c w s a hs
    rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq',
      MvPolynomial.eval₂_eq', Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hprod : ∏ i, (torusSmul c w i) ^ d i = (∏ k, c k ^ a k) * ∏ i, w i ^ d i := by
      simp only [torusSmul, mul_pow, Finset.prod_mul_distrib]
      congr 1
      rw [Fintype.prod_sigma]
      refine Finset.prod_congr rfl fun k _ => ?_
      show ∏ j : J k, c k ^ d ⟨k, j⟩ = c k ^ a k
      rw [Finset.prod_pow_eq_pow_sum, hs d hd k]
    rw [hprod]
    ring
  have htor : ∀ (c : K → ℂ) (w : (k : K) × J k → ℂ), w ∈ mcPts (mCoordIdeal y) →
      ∀ f ∈ mCoordIdeal y, aeval (torusSmul c w) f = 0 := by
    intro c w hw f hf
    obtain ⟨S, hS, hPS⟩ := hhom
    have hf' : f ∈ Ideal.span S := by
      rw [← hPS]
      exact hf
    clear hf
    induction hf' using Submodule.span_induction with
    | mem s hs =>
      obtain ⟨a, ha⟩ := hS s hs
      have hsP : s ∈ mCoordIdeal y := by
        rw [hPS]
        exact Ideal.subset_span hs
      rw [hscale c w s a ha, hconv, hw.2 s hsP, mul_zero]
    | zero => simp
    | add f₁ f₂ _ _ h₁ h₂ => rw [map_add, h₁, h₂, add_zero]
    | smul r f₁ _ h₁ => rw [smul_eq_mul, map_mul, h₁, mul_zero]
  obtain ⟨g, hg, hgU⟩ := SheetDecomposition.ChartForm.exists_form htie U hU
  have h0b : (0 : Fin n → ℂ) ∈ Metric.ball (0 : Fin n → ℂ) 1 := Metric.mem_ball_self one_pos
  let D := fderiv ℂ χ.γ 0
  let Γ : (Fin n → ℂ) × (K → ℂ) → (k : K) × J k → ℂ :=
    fun w => torusSmul (fun k => 1 + w.2 k) (χ.γ w.1)
  let L : ((Fin n → ℂ) × (K → ℂ)) →L[ℂ] ((k : K) × J k → ℂ) :=
    ContinuousLinearMap.pi fun p : (k : K) × J k =>
      (ContinuousLinearMap.proj p).comp (D.comp (ContinuousLinearMap.fst ℂ (Fin n → ℂ) (K → ℂ)))
      + χ.γ 0 p • (ContinuousLinearMap.proj p.1).comp (ContinuousLinearMap.snd ℂ (Fin n → ℂ) (K → ℂ))
  have hγ : HasStrictFDerivAt χ.γ D 0 := (χ.analytic 0 h0b).hasStrictFDerivAt
  have hstrict : HasStrictFDerivAt Γ L 0 := by
    rw [hasStrictFDerivAt_pi']
    intro p
    have h1 : HasStrictFDerivAt (fun w : (Fin n → ℂ) × (K → ℂ) => (1 : ℂ) + w.2 p.1)
        ((ContinuousLinearMap.proj p.1).comp (ContinuousLinearMap.snd ℂ (Fin n → ℂ) (K → ℂ))) 0 :=
      by
        have hs : HasStrictFDerivAt (fun w : (Fin n → ℂ) × (K → ℂ) => w.2 p.1)
            ((ContinuousLinearMap.proj p.1).comp
              (ContinuousLinearMap.snd ℂ (Fin n → ℂ) (K → ℂ))) 0 :=
          ((ContinuousLinearMap.proj p.1).comp
            (ContinuousLinearMap.snd ℂ (Fin n → ℂ) (K → ℂ))).hasStrictFDerivAt
        exact hs.const_add (1 : ℂ)
    have h2 : HasStrictFDerivAt (fun w : (Fin n → ℂ) × (K → ℂ) => χ.γ w.1 p)
        ((ContinuousLinearMap.proj p).comp (D.comp (ContinuousLinearMap.fst ℂ (Fin n → ℂ) (K → ℂ)))) 0 :=
      by
        have hγp : HasStrictFDerivAt (fun t : Fin n → ℂ => χ.γ t p)
            ((ContinuousLinearMap.proj p).comp D) (0 : Fin n → ℂ) := hasStrictFDerivAt_pi'.1 hγ p
        have hfst : HasStrictFDerivAt (fun w : (Fin n → ℂ) × (K → ℂ) => w.1)
            (ContinuousLinearMap.fst ℂ (Fin n → ℂ) (K → ℂ)) 0 := hasStrictFDerivAt_fst
        exact hγp.comp (0 : (Fin n → ℂ) × (K → ℂ)) hfst
    refine (h1.mul h2).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp [L] <;> ring
  have hinjL : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨v, d⟩ h0
    have hcomp : ∀ p : (k : K) × J k, D v p + χ.γ 0 p * d p.1 = 0 := by
      intro p
      have := congrFun h0 p
      simpa [L] using this
    have hv : v = 0 := by
      refine χ.immersion 0 h0b v ⟨fun k => -d k, ?_⟩
      funext p
      simp only [torusSmul]
      linear_combination hcomp p
    subst hv
    have hd : d = 0 := by
      funext k
      obtain ⟨i, hi⟩ := (χ.mem 0 h0b).1 k
      have := hcomp ⟨k, i⟩
      simp only [map_zero, Pi.zero_apply, zero_add] at this
      exact (mul_eq_zero.1 this).resolve_left hi
    rw [hd]
    rfl
  have hfin : Module.finrank ℂ ((Fin n → ℂ) × (K → ℂ)) = n + Fintype.card K := by simp
  have htr : Algebra.trdeg ℤ (MvPolynomial ((k : K) × J k) ℤ ⧸ mCoordIdeal y)
      ≤ ↑(Module.finrank ℂ ((Fin n → ℂ) × (K → ℂ))) :=
    (trdeg_of_arithVar harith).trans_le (le_of_eq (by rw [hfin]))
  have hN : ∀ᶠ w : (Fin n → ℂ) × (K → ℂ) in 𝓝 0,
      w.1 ∈ Metric.ball (0 : Fin n → ℂ) 1 ∧ ∀ k, 1 + w.2 k ≠ 0 := by
    refine Filter.Eventually.and ?_ (Filter.eventually_all.2 fun k => ?_)
    · exact (Metric.isOpen_ball.preimage continuous_fst).mem_nhds (by simpa using h0b)
    · exact (isOpen_ne_fun (continuous_const.add ((continuous_apply k).comp continuous_snd))
        continuous_const).mem_nhds (by simp)
  have hev : ∀ f ∈ mCoordIdeal y, ∀ᶠ w : (Fin n → ℂ) × (K → ℂ) in 𝓝 0, aeval (Γ w) f = 0 := by
    intro f hf
    filter_upwards [hN] with w hw
    exact htor _ _ (χ.mem _ hw.1) f hf
  have hne := SheetDecomposition.ChartAlg.not_eventually_zero (mCoordIdeal y) htr Γ 0 L hstrict hinjL hev g hg
  obtain ⟨w, hwN, hwg⟩ : ∃ w : (Fin n → ℂ) × (K → ℂ),
      (w.1 ∈ Metric.ball (0 : Fin n → ℂ) 1 ∧ ∀ k, 1 + w.2 k ≠ 0) ∧ aeval (Γ w) g ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact hne (hN.mono fun w hw => hcon w hw)
  have hmem := χ.mem _ hwN.1
  obtain ⟨z, hsp, hco⟩ := SheetDecomposition.ChartForm.exists_point htie (Γ w)
    (fun k => by
      obtain ⟨i, hi⟩ := hmem.1 k
      exact ⟨i, (mul_ne_zero (hwN.2 k) hi).isUnit⟩)
    (fun f hf => htor _ _ hmem f hf)
  have hcU := hgU z (Γ w) hsp hco hwg
  have hcoord : CoordsAt ξ y z (χ.γ w.1) := by
    obtain ⟨_, hrel⟩ := hco
    refine ⟨fun k => ?_, fun k c' hu => ?_⟩
    · obtain ⟨i, hi⟩ := hmem.1 k
      exact ⟨i, hi.isUnit⟩
    · have hu' : IsUnit (Γ w ⟨k, c'⟩) := (hwN.2 k).isUnit.mul hu
      obtain ⟨hy, hr⟩ := hrel k c' hu'
      refine ⟨hy, fun i => ?_⟩
      obtain ⟨r, hval, hreq⟩ := hr i
      refine ⟨r, hval, ?_⟩
      have hreq' : (1 + w.2 k) * χ.γ w.1 ⟨k, i⟩ = r * ((1 + w.2 k) * χ.γ w.1 ⟨k, c'⟩) := hreq
      apply mul_left_cancel₀ (hwN.2 k)
      linear_combination hreq'
  refine ⟨w.1, hwN.1, z, hcoord, ?_⟩
  intro x _
  have hx : x = IsLocalRing.closedPoint ℂ := Subsingleton.elim _ _
  rw [hx]
  exact hcU
end SheetDecomposition
