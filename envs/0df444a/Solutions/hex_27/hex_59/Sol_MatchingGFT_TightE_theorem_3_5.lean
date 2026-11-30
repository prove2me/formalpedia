-- Prove2me | solution 1 for MatchingGFT.TightE.theorem_3_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:23:54.536051+00:00
-- url     : https://prove2.me/submissions/4d2f485e-48d1-4099-a845-7989c31af9ad

import Mathlib
import Definitions.hex_69.hex_54.Def_MatchingGFT_TightE_Regions
import Theorems.hex_8e.hex_1f.Thm_MatchingGFT_TightE_lemma_3_9
open MeasureTheory Set
namespace MatchingGFT.TightE.Local
namespace AuxL
section Sec
variable {D : Set (ℝ × ℝ)}
def hsec (D : Set (ℝ × ℝ)) (σ : ℝ) : Set ℝ := {ρ | (ρ, σ) ∈ D}
def vsec (D : Set (ℝ × ℝ)) (ρ : ℝ) : Set ℝ := {σ | (ρ, σ) ∈ D}
lemma lB_nonneg (D : Set (ℝ × ℝ)) (σ : ℝ) : 0 ≤ sectionLengthBuyer D σ :=
  Real.sSup_nonneg (fun _ hx => hx.1.1.le)
lemma lS_nonneg (D : Set (ℝ × ℝ)) (ρ : ℝ) : 0 ≤ sectionLengthSeller D ρ :=
  Real.sSup_nonneg (fun _ hx => hx.1.1.le)
lemma lB_le_one (D : Set (ℝ × ℝ)) (σ : ℝ) : sectionLengthBuyer D σ ≤ 1 :=
  Real.sSup_le (fun _ hx => hx.1.2.le) zero_le_one
lemma lS_le_one (D : Set (ℝ × ℝ)) (ρ : ℝ) : sectionLengthSeller D ρ ≤ 1 :=
  Real.sSup_le (fun _ hx => hx.1.2.le) zero_le_one
lemma lB_out (hD : IsRankDownSet D) {σ : ℝ} (hσ : σ ∉ Ioo (0 : ℝ) 1) :
    sectionLengthBuyer D σ = 0 := by
  have : {ρ : ℝ | ρ ∈ Ioo (0 : ℝ) 1 ∧ (ρ, σ) ∈ D} = ∅ := by
    ext ρ; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_and]
    intro _ h; exact hσ (hD.subset h).2
  unfold sectionLengthBuyer; rw [this, Real.sSup_empty]
lemma lS_out (hD : IsRankDownSet D) {ρ : ℝ} (hρ : ρ ∉ Ioo (0 : ℝ) 1) :
    sectionLengthSeller D ρ = 0 := by
  have : {σ : ℝ | σ ∈ Ioo (0 : ℝ) 1 ∧ (ρ, σ) ∈ D} = ∅ := by
    ext σ; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_and]
    intro _ h; exact hρ (hD.subset h).1
  unfold sectionLengthSeller; rw [this, Real.sSup_empty]
lemma le_lB (hD : IsRankDownSet D) {ρ σ : ℝ} (h : (ρ, σ) ∈ D) : ρ ≤ sectionLengthBuyer D σ :=
  le_csSup ⟨1, fun _ hx => hx.1.2.le⟩ ⟨(hD.subset h).1, h⟩
lemma le_lS (hD : IsRankDownSet D) {ρ σ : ℝ} (h : (ρ, σ) ∈ D) : σ ≤ sectionLengthSeller D ρ :=
  le_csSup ⟨1, fun _ hx => hx.1.2.le⟩ ⟨(hD.subset h).2, h⟩
lemma mem_of_lt_lB (hD : IsRankDownSet D) {ρ σ : ℝ} (h0 : 0 < ρ) (h : ρ < sectionLengthBuyer D σ) :
    (ρ, σ) ∈ D := by
  have hne : ({ρ : ℝ | ρ ∈ Ioo (0 : ℝ) 1 ∧ (ρ, σ) ∈ D}).Nonempty := by
    by_contra hc
    rw [not_nonempty_iff_eq_empty] at hc
    unfold sectionLengthBuyer at h; rw [hc, Real.sSup_empty] at h; linarith
  obtain ⟨x, ⟨_, hx⟩, hρx⟩ := exists_lt_of_lt_csSup hne h
  have hs := (hD.subset hx)
  exact hD.down x σ ρ σ hx h0 hρx.le hs.2.1 le_rfl
lemma mem_of_lt_lS (hD : IsRankDownSet D) {ρ σ : ℝ} (h0 : 0 < σ) (h : σ < sectionLengthSeller D ρ) :
    (ρ, σ) ∈ D := by
  have hne : ({σ : ℝ | σ ∈ Ioo (0 : ℝ) 1 ∧ (ρ, σ) ∈ D}).Nonempty := by
    by_contra hc
    rw [not_nonempty_iff_eq_empty] at hc
    unfold sectionLengthSeller at h; rw [hc, Real.sSup_empty] at h; linarith
  obtain ⟨x, ⟨_, hx⟩, hσx⟩ := exists_lt_of_lt_csSup hne h
  have hs := (hD.subset hx)
  exact hD.down ρ x ρ σ hx hs.1.1 le_rfl h0 hσx.le
lemma hsec_sub (hD : IsRankDownSet D) (σ : ℝ) :
    Ioo 0 (sectionLengthBuyer D σ) ⊆ hsec D σ ∧ hsec D σ ⊆ Ioc 0 (sectionLengthBuyer D σ) :=
  ⟨fun _ h => mem_of_lt_lB hD h.1 h.2, fun _ h => ⟨(hD.subset h).1.1, le_lB hD h⟩⟩
lemma vsec_sub (hD : IsRankDownSet D) (ρ : ℝ) :
    Ioo 0 (sectionLengthSeller D ρ) ⊆ vsec D ρ ∧ vsec D ρ ⊆ Ioc 0 (sectionLengthSeller D ρ) :=
  ⟨fun _ h => mem_of_lt_lS hD h.1 h.2, fun _ h => ⟨(hD.subset h).2.1, le_lS hD h⟩⟩
lemma hsec_ae (hD : IsRankDownSet D) (σ : ℝ) :
    hsec D σ =ᵐ[volume] Ioo 0 (sectionLengthBuyer D σ) := by
  obtain ⟨h1, h2⟩ := hsec_sub hD σ
  refine (ae_eq_of_subset_of_measure_ge h1 ?_ measurableSet_Ioo.nullMeasurableSet ?_).symm
  · calc volume (hsec D σ) ≤ volume (Ioc 0 (sectionLengthBuyer D σ)) := measure_mono h2
      _ = volume (Ioo 0 (sectionLengthBuyer D σ)) := by rw [Real.volume_Ioc, Real.volume_Ioo]
  · exact ne_top_of_le_ne_top (b := volume (Ioc 0 (sectionLengthBuyer D σ)))
      (by simp) (measure_mono h2)
lemma vsec_ae (hD : IsRankDownSet D) (ρ : ℝ) :
    vsec D ρ =ᵐ[volume] Ioo 0 (sectionLengthSeller D ρ) := by
  obtain ⟨h1, h2⟩ := vsec_sub hD ρ
  refine (ae_eq_of_subset_of_measure_ge h1 ?_ measurableSet_Ioo.nullMeasurableSet ?_).symm
  · calc volume (vsec D ρ) ≤ volume (Ioc 0 (sectionLengthSeller D ρ)) := measure_mono h2
      _ = volume (Ioo 0 (sectionLengthSeller D ρ)) := by rw [Real.volume_Ioc, Real.volume_Ioo]
  · exact ne_top_of_le_ne_top (b := volume (Ioc 0 (sectionLengthSeller D ρ)))
      (by simp) (measure_mono h2)
lemma lB_eq_vol (hD : IsRankDownSet D) (σ : ℝ) :
    sectionLengthBuyer D σ = (volume (hsec D σ)).toReal := by
  rw [measure_congr (hsec_ae hD σ), Real.volume_Ioo, sub_zero,
    ENNReal.toReal_ofReal (lB_nonneg D σ)]
lemma lS_eq_vol (hD : IsRankDownSet D) (ρ : ℝ) :
    sectionLengthSeller D ρ = (volume (vsec D ρ)).toReal := by
  rw [measure_congr (vsec_ae hD ρ), Real.volume_Ioo, sub_zero,
    ENNReal.toReal_ofReal (lS_nonneg D ρ)]
lemma measurable_lB (hD : IsRankDownSet D) : Measurable (sectionLengthBuyer D) := by
  have : sectionLengthBuyer D = fun σ => (volume (hsec D σ)).toReal := funext (lB_eq_vol hD)
  rw [this]
  exact (measurable_measure_prodMk_right (μ := volume) hD.measurable).ennreal_toReal
lemma measurable_lS (hD : IsRankDownSet D) : Measurable (sectionLengthSeller D) := by
  have : sectionLengthSeller D = fun ρ => (volume (vsec D ρ)).toReal := funext (lS_eq_vol hD)
  rw [this]
  exact (measurable_measure_prodMk_left (ν := volume) hD.measurable).ennreal_toReal
lemma lB_anti (hD : IsRankDownSet D) {σ σ' : ℝ} (h0 : 0 < σ) (h : σ ≤ σ') :
    sectionLengthBuyer D σ' ≤ sectionLengthBuyer D σ := by
  refine Real.sSup_le (fun x hx => ?_) (lB_nonneg D σ)
  exact le_lB hD (hD.down x σ' x σ hx.2 hx.1.1 le_rfl h0 h)
lemma lS_anti (hD : IsRankDownSet D) {ρ ρ' : ℝ} (h0 : 0 < ρ) (h : ρ ≤ ρ') :
    sectionLengthSeller D ρ' ≤ sectionLengthSeller D ρ := by
  refine Real.sSup_le (fun x hx => ?_) (lS_nonneg D ρ)
  exact le_lS hD (hD.down ρ' x ρ x hx.2 h0 h hx.1.1 le_rfl)
end Sec
section Fub
variable {D : Set (ℝ × ℝ)}
lemma integral_D_vsec (hD : IsRankDownSet D) (F : ℝ × ℝ → ℝ) (hF : IntegrableOn F D) :
    ∫ p in D, F p = ∫ ρ, ∫ σ in vsec D ρ, F (ρ, σ) := by
  rw [← integral_indicator hD.measurable]
  have hI : Integrable (D.indicator F) ((volume : Measure ℝ).prod volume) := by
    rw [← Measure.volume_eq_prod]; exact hF.integrable_indicator hD.measurable
  rw [Measure.volume_eq_prod, integral_prod _ hI]
  congr 1; funext ρ
  have hm : MeasurableSet (vsec D ρ) := measurable_prodMk_left hD.measurable
  rw [← integral_indicator hm]
  congr 1
lemma integral_D_hsec (hD : IsRankDownSet D) (F : ℝ × ℝ → ℝ) (hF : IntegrableOn F D) :
    ∫ p in D, F p = ∫ σ, ∫ ρ in hsec D σ, F (ρ, σ) := by
  rw [← integral_indicator hD.measurable]
  have hI : Integrable (D.indicator F) ((volume : Measure ℝ).prod volume) := by
    rw [← Measure.volume_eq_prod]; exact hF.integrable_indicator hD.measurable
  rw [Measure.volume_eq_prod, integral_prod_symm _ hI]
  congr 1; funext σ
  have hm : MeasurableSet (hsec D σ) := measurable_prodMk_right hD.measurable
  rw [← integral_indicator hm]
  congr 1
lemma integrableOn_fst (hD : IsRankDownSet D) {f : ℝ → ℝ} (hf : IntegrableOn f (Ioo 0 1)) :
    IntegrableOn (fun p : ℝ × ℝ => f p.1) D := by
  refine IntegrableOn.mono_set ?_ hD.subset
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
  exact hf.comp_fst _
lemma integrableOn_snd (hD : IsRankDownSet D) {f : ℝ → ℝ} (hf : IntegrableOn f (Ioo 0 1)) :
    IntegrableOn (fun p : ℝ × ℝ => f p.2) D := by
  refine IntegrableOn.mono_set ?_ hD.subset
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
  exact hf.comp_snd _
lemma F1 (hD : IsRankDownSet D) {f : ℝ → ℝ} (hf : IntegrableOn f (Ioo 0 1)) :
    ∫ p in D, f p.1 = ∫ ρ, sectionLengthSeller D ρ * f ρ := by
  rw [integral_D_vsec hD _ (integrableOn_fst hD hf)]
  congr 1; funext ρ
  show ∫ _ in vsec D ρ, f ρ = _
  rw [setIntegral_const, smul_eq_mul, Measure.real, ← lS_eq_vol hD]
lemma F2 (hD : IsRankDownSet D) {f : ℝ → ℝ} (hf : IntegrableOn f (Ioo 0 1)) :
    ∫ p in D, f p.1 = ∫ σ, ∫ ρ in Ioo 0 (sectionLengthBuyer D σ), f ρ := by
  rw [integral_D_hsec hD _ (integrableOn_fst hD hf)]
  congr 1; funext σ
  exact setIntegral_congr_set (hsec_ae hD σ)
lemma F3 (hD : IsRankDownSet D) {g : ℝ → ℝ} (hg : IntegrableOn g (Ioo 0 1)) :
    ∫ p in D, g p.2 = ∫ σ, sectionLengthBuyer D σ * g σ := by
  rw [integral_D_hsec hD _ (integrableOn_snd hD hg)]
  congr 1; funext σ
  show ∫ _ in hsec D σ, g σ = _
  rw [setIntegral_const, smul_eq_mul, Measure.real, ← lB_eq_vol hD]
lemma F4 (hD : IsRankDownSet D) {g : ℝ → ℝ} (hg : IntegrableOn g (Ioo 0 1)) :
    ∫ p in D, g p.2 = ∫ ρ, ∫ σ in Ioo 0 (sectionLengthSeller D ρ), g σ := by
  rw [integral_D_vsec hD _ (integrableOn_snd hD hg)]
  congr 1; funext ρ
  exact setIntegral_congr_set (vsec_ae hD ρ)
end Fub
section Prof
variable {QB QS : ℝ → ℝ}
lemma btp_eq (QB : ℝ → ℝ) (a x : ℝ) : buyerThresholdProfit QB a x = x * (QB x - a) := by
  unfold buyerThresholdProfit; split_ifs with h <;> simp [h]
lemma stp_eq (QS : ℝ → ℝ) (b y : ℝ) : sellerThresholdProfit QS b y = y * (b - QS y) := by
  unfold sellerThresholdProfit; split_ifs with h <;> simp [h]
lemma IB_nonneg (hQB0 : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ QB u) : 0 ≤ ∫ u in Ioo (0 : ℝ) 1, QB u :=
  setIntegral_nonneg measurableSet_Ioo hQB0
lemma xQB_le (hQB0 : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ QB u) (hQBanti : AntitoneOn QB (Ioo 0 1))
    (hQBint : IntegrableOn QB (Ioo 0 1)) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    x * QB x ≤ ∫ u in Ioo (0 : ℝ) 1, QB u := by
  have hsub : Ioo 0 x ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo_right hx.2.le
  calc x * QB x = ∫ _ in Ioo 0 x, QB x := by
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le hx.1.le, sub_zero]
    _ ≤ ∫ u in Ioo 0 x, QB u := by
        refine setIntegral_mono_on (integrableOn_const (by simp)) (hQBint.mono_set hsub)
          measurableSet_Ioo (fun u hu => ?_)
        exact hQBanti (hsub hu) hx hu.2.le
    _ ≤ ∫ u in Ioo (0 : ℝ) 1, QB u :=
        setIntegral_mono_set hQBint (ae_restrict_of_forall_mem measurableSet_Ioo hQB0)
          (Filter.Eventually.of_forall hsub)
variable (hQB0 : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ QB u) (hQS0 : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ QS u)
  (hQBanti : AntitoneOn QB (Ioo 0 1)) (hQSmono : MonotoneOn QS (Ioo 0 1))
  (hQBint : IntegrableOn QB (Ioo 0 1)) (hQSint : IntegrableOn QS (Ioo 0 1))
include hQB0 hQBanti hQBint
lemma btp_le_IB {a t : ℝ} (ha : 0 ≤ a) (ht : t ≤ 1) {x : ℝ} (hx : x ∈ Ico 0 t) :
    buyerThresholdProfit QB a x ≤ ∫ u in Ioo (0 : ℝ) 1, QB u := by
  rw [btp_eq]
  rcases eq_or_lt_of_le hx.1 with h | h
  · rw [← h]; simp [IB_nonneg hQB0]
  · calc x * (QB x - a) ≤ x * QB x := by nlinarith
      _ ≤ _ := xQB_le hQB0 hQBanti hQBint ⟨h, lt_of_lt_of_le hx.2 ht⟩
lemma bsp_bdd {a t : ℝ} (ha : 0 ≤ a) (ht : t ≤ 1) :
    BddAbove (buyerThresholdProfit QB a '' Ico 0 t) := by
  refine ⟨∫ u in Ioo (0 : ℝ) 1, QB u, ?_⟩
  rintro _ ⟨x, hx, rfl⟩; exact btp_le_IB hQB0 hQBanti hQBint ha ht hx
lemma bsp_nonneg {a t : ℝ} (ha : 0 ≤ a) (ht : t ≤ 1) : 0 ≤ buyerSectionProfit QB a t := by
  unfold buyerSectionProfit
  rcases le_or_gt t 0 with h | h
  · rw [Ico_eq_empty (not_lt.2 h), image_empty, Real.sSup_empty]
  · refine le_csSup_of_le (bsp_bdd hQB0 hQBanti hQBint ha ht) ⟨0, ⟨le_rfl, h⟩, rfl⟩ ?_
    simp [btp_eq]
lemma bsp_le {a t : ℝ} (ha : 0 ≤ a) (ht : t ≤ 1) :
    buyerSectionProfit QB a t ≤ ∫ u in Ioo (0 : ℝ) 1, QB u := by
  refine Real.sSup_le ?_ (IB_nonneg hQB0)
  rintro _ ⟨x, hx, rfl⟩; exact btp_le_IB hQB0 hQBanti hQBint ha ht hx
lemma btp_le_bsp {a t : ℝ} (ha : 0 ≤ a) (ht : t ≤ 1) {x : ℝ} (hx : x ∈ Ico 0 t) :
    buyerThresholdProfit QB a x ≤ buyerSectionProfit QB a t :=
  le_csSup (bsp_bdd hQB0 hQBanti hQBint ha ht) (mem_image_of_mem _ hx)
lemma bsp_anti {a a' t t' : ℝ} (ha : 0 ≤ a) (haa : a ≤ a') (ht : t ≤ 1) (htt : t' ≤ t) :
    buyerSectionProfit QB a' t' ≤ buyerSectionProfit QB a t := by
  refine Real.sSup_le ?_ (bsp_nonneg hQB0 hQBanti hQBint ha ht)
  rintro _ ⟨x, hx, rfl⟩
  refine le_trans ?_ (btp_le_bsp hQB0 hQBanti hQBint ha ht ⟨hx.1, lt_of_lt_of_le hx.2 htt⟩)
  rw [btp_eq, btp_eq]; nlinarith [hx.1]
omit hQB0 hQBanti hQBint
include hQS0
lemma stp_le_b {b t : ℝ} (hb : 0 ≤ b) (ht : t ≤ 1) {y : ℝ} (hy : y ∈ Ico 0 t) :
    sellerThresholdProfit QS b y ≤ b := by
  rw [stp_eq]
  rcases eq_or_lt_of_le hy.1 with h | h
  · rw [← h]; simp [hb]
  · have := hQS0 y ⟨h, lt_of_lt_of_le hy.2 ht⟩
    have hy1 : y ≤ 1 := (lt_of_lt_of_le hy.2 ht).le
    nlinarith
lemma ssp_bdd {b t : ℝ} (hb : 0 ≤ b) (ht : t ≤ 1) :
    BddAbove (sellerThresholdProfit QS b '' Ico 0 t) := by
  refine ⟨b, ?_⟩
  rintro _ ⟨x, hx, rfl⟩; exact stp_le_b hQS0 hb ht hx
lemma ssp_nonneg {b t : ℝ} (hb : 0 ≤ b) (ht : t ≤ 1) : 0 ≤ sellerSectionProfit QS b t := by
  unfold sellerSectionProfit
  rcases le_or_gt t 0 with h | h
  · rw [Ico_eq_empty (not_lt.2 h), image_empty, Real.sSup_empty]
  · refine le_csSup_of_le (ssp_bdd hQS0 hb ht) ⟨0, ⟨le_rfl, h⟩, rfl⟩ ?_
    simp [stp_eq]
lemma ssp_le {b t : ℝ} (hb : 0 ≤ b) (ht : t ≤ 1) : sellerSectionProfit QS b t ≤ b := by
  refine Real.sSup_le ?_ hb
  rintro _ ⟨x, hx, rfl⟩; exact stp_le_b hQS0 hb ht hx
lemma stp_le_ssp {b t : ℝ} (hb : 0 ≤ b) (ht : t ≤ 1) {y : ℝ} (hy : y ∈ Ico 0 t) :
    sellerThresholdProfit QS b y ≤ sellerSectionProfit QS b t :=
  le_csSup (ssp_bdd hQS0 hb ht) (mem_image_of_mem _ hy)
lemma ssp_mono {b b' t t' : ℝ} (hb' : 0 ≤ b') (hbb : b' ≤ b) (ht : t ≤ 1) (htt : t' ≤ t) :
    sellerSectionProfit QS b' t' ≤ sellerSectionProfit QS b t := by
  have hb : 0 ≤ b := hb'.trans hbb
  refine Real.sSup_le ?_ (ssp_nonneg hQS0 hb ht)
  rintro _ ⟨y, hy, rfl⟩
  refine le_trans ?_ (stp_le_ssp hQS0 hb ht ⟨hy.1, lt_of_lt_of_le hy.2 htt⟩)
  rw [stp_eq, stp_eq]; nlinarith [hy.1]
end Prof
section Contr
noncomputable def xh (D : Set (ℝ × ℝ)) (h σ : ℝ) : ℝ :=
  Real.exp (-h) * sectionLengthBuyer D (σ / Real.exp (-(1 - h)))
noncomputable def yh (D : Set (ℝ × ℝ)) (h ρ : ℝ) : ℝ :=
  Real.exp (-(1 - h)) * sectionLengthSeller D (ρ / Real.exp (-h))
lemma theta_lt_one {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) : Real.exp (-h) < 1 :=
  Real.exp_lt_one_iff.2 (by linarith [hh.1])
lemma eta_lt_one {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) : Real.exp (-(1 - h)) < 1 :=
  Real.exp_lt_one_iff.2 (by linarith [hh.2])
variable {D : Set (ℝ × ℝ)}
lemma xh_nonneg (D : Set (ℝ × ℝ)) (h σ : ℝ) : 0 ≤ xh D h σ :=
  mul_nonneg (Real.exp_pos _).le (lB_nonneg _ _)
lemma yh_nonneg (D : Set (ℝ × ℝ)) (h ρ : ℝ) : 0 ≤ yh D h ρ :=
  mul_nonneg (Real.exp_pos _).le (lS_nonneg _ _)
lemma xh_lt_one {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) (σ : ℝ) : xh D h σ < 1 := by
  unfold xh
  calc _ ≤ Real.exp (-h) * 1 :=
        mul_le_mul_of_nonneg_left (lB_le_one _ _) (Real.exp_pos _).le
    _ < 1 := by rw [mul_one]; exact theta_lt_one hh
lemma yh_le_eta {h : ℝ} (ρ : ℝ) : yh D h ρ ≤ Real.exp (-(1 - h)) := by
  unfold yh
  calc _ ≤ Real.exp (-(1 - h)) * 1 :=
        mul_le_mul_of_nonneg_left (lS_le_one _ _) (Real.exp_pos _).le
    _ = _ := mul_one _
lemma xh_out (hD : IsRankDownSet D) {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) {σ : ℝ}
    (hσ : σ ∉ Ioo (0 : ℝ) 1) : xh D h σ = 0 := by
  unfold xh
  have hη := Real.exp_pos (-(1 - h))
  have hη1 := eta_lt_one hh
  rw [lB_out hD, mul_zero]
  intro hm
  apply hσ
  rcases le_or_gt σ 0 with h0 | h0
  · exact absurd hm.1 (not_lt.2 (div_nonpos_of_nonpos_of_nonneg h0 hη.le))
  · refine ⟨h0, ?_⟩
    have := hm.2
    rw [div_lt_one hη] at this; linarith
lemma yh_out (hD : IsRankDownSet D) {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) {ρ : ℝ}
    (hρ : ρ ∉ Ioo (0 : ℝ) 1) : yh D h ρ = 0 := by
  unfold yh
  have hθ := Real.exp_pos (-h)
  have hθ1 := theta_lt_one hh
  rw [lS_out hD, mul_zero]
  intro hm
  apply hρ
  rcases le_or_gt ρ 0 with h0 | h0
  · exact absurd hm.1 (not_lt.2 (div_nonpos_of_nonpos_of_nonneg h0 hθ.le))
  · refine ⟨h0, ?_⟩
    have := hm.2
    rw [div_lt_one hθ] at this; linarith
lemma measurable_xh (hD : IsRankDownSet D) (h : ℝ) : Measurable (xh D h) :=
  measurable_const.mul ((measurable_lB hD).comp (measurable_id.div_const _))
lemma measurable_yh (hD : IsRankDownSet D) (h : ℝ) : Measurable (yh D h) :=
  measurable_const.mul ((measurable_lS hD).comp (measurable_id.div_const _))
variable {QB QS : ℝ → ℝ}
  (hQB0 : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ QB u) (hQS0 : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ QS u)
  (hQBanti : AntitoneOn QB (Ioo 0 1)) (hQSmono : MonotoneOn QS (Ioo 0 1))
  (hQBint : IntegrableOn QB (Ioo 0 1)) (hQSint : IntegrableOn QS (Ioo 0 1))
include hQB0 hQS0 hQBanti hQBint in
lemma adm_S (hD : IsRankDownSet D) {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) {σ : ℝ}
    (hσ : σ ∈ Ioo (0 : ℝ) 1) :
    xh D h σ * (QB (xh D h σ) - QS σ) ≤
      buyerSectionProfit QB (QS σ) (sectionLengthBuyer D σ) := by
  have ha := hQS0 σ hσ
  have ht := lB_le_one D σ
  have hη := Real.exp_pos (-(1 - h))
  have hη1 := eta_lt_one hh
  have hθ := Real.exp_pos (-h)
  have hθ1 := theta_lt_one hh
  rcases eq_or_lt_of_le (lB_nonneg D (σ / Real.exp (-(1 - h)))) with h0 | h0
  · have : xh D h σ = 0 := by unfold xh; rw [← h0, mul_zero]
    rw [this, zero_mul]; exact bsp_nonneg hQB0 hQBanti hQBint ha ht
  · rw [← btp_eq]
    refine btp_le_bsp hQB0 hQBanti hQBint ha ht ⟨xh_nonneg D h σ, ?_⟩
    have hle : sectionLengthBuyer D (σ / Real.exp (-(1 - h))) ≤ sectionLengthBuyer D σ := by
      refine lB_anti hD hσ.1 ?_
      rw [le_div_iff₀ hη]; nlinarith [hσ.1]
    unfold xh
    calc _ < 1 * sectionLengthBuyer D (σ / Real.exp (-(1 - h))) :=
          mul_lt_mul_of_pos_right hθ1 h0
      _ ≤ _ := by rw [one_mul]; exact hle
include hQB0 hQS0 in
lemma adm_B (hD : IsRankDownSet D) {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) {ρ : ℝ}
    (hρ : ρ ∈ Ioo (0 : ℝ) 1) :
    yh D h ρ * (QB ρ - QS (yh D h ρ)) ≤
      sellerSectionProfit QS (QB ρ) (sectionLengthSeller D ρ) := by
  have hb := hQB0 ρ hρ
  have ht := lS_le_one D ρ
  have hη := Real.exp_pos (-(1 - h))
  have hη1 := eta_lt_one hh
  have hθ := Real.exp_pos (-h)
  have hθ1 := theta_lt_one hh
  rcases eq_or_lt_of_le (lS_nonneg D (ρ / Real.exp (-h))) with h0 | h0
  · have : yh D h ρ = 0 := by unfold yh; rw [← h0, mul_zero]
    rw [this, zero_mul]; exact ssp_nonneg hQS0 hb ht
  · rw [← stp_eq]
    refine stp_le_ssp hQS0 hb ht ⟨yh_nonneg D h ρ, ?_⟩
    have hle : sectionLengthSeller D (ρ / Real.exp (-h)) ≤ sectionLengthSeller D ρ := by
      refine lS_anti hD hρ.1 ?_
      rw [le_div_iff₀ hθ]; nlinarith [hρ.1]
    unfold yh
    calc _ < 1 * sectionLengthSeller D (ρ / Real.exp (-h)) :=
          mul_lt_mul_of_pos_right hη1 h0
      _ ≤ _ := by rw [one_mul]; exact hle
end Contr
section Main
lemma prim_eq (Q : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ u in (0:ℝ)..t, Q u = ∫ u in Ioo 0 t, Q u := by
  rw [intervalIntegral.integral_of_le ht, integral_Ioc_eq_integral_Ioo]
lemma prim_nonneg {Q : ℝ → ℝ} (hQ : ∀ u ∈ Ioo (0:ℝ) 1, 0 ≤ Q u) {t : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) : 0 ≤ ∫ u in (0:ℝ)..t, Q u := by
  rw [prim_eq Q ht.1]
  exact setIntegral_nonneg measurableSet_Ioo (fun u hu => hQ u ⟨hu.1, hu.2.trans_le ht.2⟩)
lemma prim_le {Q : ℝ → ℝ} (hQ : ∀ u ∈ Ioo (0:ℝ) 1, 0 ≤ Q u) (hint : IntegrableOn Q (Ioo 0 1))
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : ∫ u in (0:ℝ)..t, Q u ≤ ∫ u in Ioo (0:ℝ) 1, Q u := by
  rw [prim_eq Q ht.1]
  exact setIntegral_mono_set hint (ae_restrict_of_forall_mem measurableSet_Ioo hQ)
    (Filter.Eventually.of_forall (Ioo_subset_Ioo_right ht.2))
lemma prim_cont {Q : ℝ → ℝ} (hQi : Integrable Q) :
    Continuous (fun b => ∫ u in (0:ℝ)..b, Q u) :=
  intervalIntegral.continuous_primitive (fun _ _ => hQi.intervalIntegrable) 0
noncomputable def J (Q : ℝ → ℝ) (h t : ℝ) : ℝ :=
  Real.exp (-(1 - h)) * (h * (∫ u in (0 : ℝ)..(Real.exp (-h) * t), Q u) +
    (1 - h) * ((Real.exp (-h) * t) * Q (Real.exp (-h) * t)))
lemma J_zero (Q : ℝ → ℝ) (h : ℝ) : J Q h 0 = 0 := by simp [J]
lemma ex_mem {h t : ℝ} (hh : h ∈ Ioo (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    Real.exp (-h) * t ∈ Ico (0:ℝ) 1 := by
  have hθ := Real.exp_pos (-h)
  have hθ1 := theta_lt_one hh
  refine ⟨mul_nonneg hθ.le ht.1, ?_⟩
  calc Real.exp (-h) * t ≤ Real.exp (-h) * 1 := mul_le_mul_of_nonneg_left ht.2 hθ.le
    _ < 1 := by rw [mul_one]; exact hθ1
lemma xQ_nonneg {Q : ℝ → ℝ} (hQ : ∀ u ∈ Ioo (0:ℝ) 1, 0 ≤ Q u) {x : ℝ}
    (hx : x ∈ Ico (0:ℝ) 1) : 0 ≤ x * Q x := by
  rcases eq_or_lt_of_le hx.1 with h0 | h0
  · rw [← h0, zero_mul]
  · exact mul_nonneg hx.1 (hQ x ⟨h0, hx.2⟩)
lemma J_nonneg {Q : ℝ → ℝ} (hQ : ∀ u ∈ Ioo (0:ℝ) 1, 0 ≤ Q u) {h t : ℝ}
    (hh : h ∈ Ioo (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) : 0 ≤ J Q h t := by
  have hx := ex_mem hh ht
  unfold J
  refine mul_nonneg (Real.exp_pos _).le (add_nonneg (mul_nonneg hh.1.le ?_)
    (mul_nonneg (by linarith [hh.2]) (xQ_nonneg hQ hx)))
  exact prim_nonneg hQ ⟨hx.1, hx.2.le⟩
lemma J_le {Q : ℝ → ℝ} (hQ : ∀ u ∈ Ioo (0:ℝ) 1, 0 ≤ Q u) (hQanti : AntitoneOn Q (Ioo 0 1))
    (hint : IntegrableOn Q (Ioo 0 1)) {h t : ℝ} (hh : h ∈ Ioo (0:ℝ) 1)
    (ht : t ∈ Icc (0:ℝ) 1) : J Q h t ≤ ∫ u in Ioo (0:ℝ) 1, Q u := by
  have hx := ex_mem hh ht
  have hI : 0 ≤ ∫ u in Ioo (0:ℝ) 1, Q u := IB_nonneg hQ
  have h1 : ∫ u in (0:ℝ)..(Real.exp (-h) * t), Q u ≤ ∫ u in Ioo (0:ℝ) 1, Q u :=
    prim_le hQ hint ⟨hx.1, hx.2.le⟩
  have h2 : (Real.exp (-h) * t) * Q (Real.exp (-h) * t) ≤ ∫ u in Ioo (0:ℝ) 1, Q u := by
    rcases eq_or_lt_of_le hx.1 with h0 | h0
    · rw [← h0, zero_mul]; exact hI
    · exact xQB_le hQ hQanti hint ⟨h0, hx.2⟩
  have h3 : h * (∫ u in (0:ℝ)..(Real.exp (-h) * t), Q u) +
      (1 - h) * ((Real.exp (-h) * t) * Q (Real.exp (-h) * t)) ≤ ∫ u in Ioo (0:ℝ) 1, Q u := by
    have := mul_le_mul_of_nonneg_left h1 hh.1.le
    have := mul_le_mul_of_nonneg_left h2 (by linarith [hh.2] : (0:ℝ) ≤ 1 - h)
    nlinarith
  have h4 : 0 ≤ h * (∫ u in (0:ℝ)..(Real.exp (-h) * t), Q u) +
      (1 - h) * ((Real.exp (-h) * t) * Q (Real.exp (-h) * t)) :=
    add_nonneg (mul_nonneg hh.1.le (prim_nonneg hQ ⟨hx.1, hx.2.le⟩))
      (mul_nonneg (by linarith [hh.2]) (xQ_nonneg hQ hx))
  unfold J
  exact (mul_le_of_le_one_left h4 (eta_lt_one hh).le).trans h3
lemma measurable_J {Q : ℝ → ℝ} (hQm : Measurable Q) (hQi : Integrable Q) :
    Measurable (fun p : ℝ × ℝ => J Q p.1 p.2) := by
  have hP := (prim_cont hQi).measurable
  have h1 : Measurable (fun p : ℝ × ℝ => Real.exp (-p.1) * p.2) := by fun_prop
  have h0 : Measurable (fun p : ℝ × ℝ => Real.exp (-(1 - p.1))) := by fun_prop
  unfold J
  exact h0.mul ((measurable_fst.mul (hP.comp h1)).add
      ((measurable_const.sub measurable_fst).mul (h1.mul (hQm.comp h1))))
lemma intJ {Q : ℝ → ℝ} (hQ : ∀ u ∈ Ioo (0:ℝ) 1, 0 ≤ Q u) (hint : IntegrableOn Q (Ioo 0 1))
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ∫ h in Ioo (0:ℝ) 1, J Q h t = (1 / Real.exp 1) * ∫ u in (0:ℝ)..t, Q u := by
  have := lemma_3_9 Q hQ hint t ht
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at this
  exact this
lemma intK {Q : ℝ → ℝ} (hQ : ∀ u ∈ Ioo (0:ℝ) 1, 0 ≤ Q u) (hint : IntegrableOn Q (Ioo 0 1))
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ∫ h in Ioo (0:ℝ) 1, J Q (1 - h) t = (1 / Real.exp 1) * ∫ u in (0:ℝ)..t, Q u := by
  have := lemma_3_9 Q hQ hint t ht
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_sub_left (f := fun h => J Q h t) (d := 1)]
  simp only [sub_self, sub_zero]
  exact this
lemma intOn_K {Q : ℝ → ℝ} (hQm : Measurable Q) (hQi : Integrable Q) {t : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) : IntegrableOn (fun h => J Q (1 - h) t) (Ioo 0 1) := by
  have hfQ : IntegrableOn (fun h => (Real.exp (-(1 - h)) * t) * Q (Real.exp (-(1 - h)) * t))
      (Ioo 0 1) := by
    rcases eq_or_lt_of_le ht.1 with ht0 | ht0
    · rw [← ht0]; simp only [mul_zero, zero_mul]; exact integrableOn_zero
    have hd : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivWithinAt (fun h => Real.exp (-(1 - h)) * t)
        (Real.exp (-(1 - x)) * t) (Ioo 0 1) x := by
      intro x _
      have h1 : HasDerivAt (fun h : ℝ => -(1 - h)) 1 x := by
        have := ((hasDerivAt_id x).const_sub 1).neg
        simp only [neg_neg] at this
        exact this
      have h2 := h1.exp.mul_const t
      rw [mul_one] at h2
      exact h2.hasDerivWithinAt
    have hinj : InjOn (fun h => Real.exp (-(1 - h)) * t) (Ioo 0 1) := by
      intro a _ b _ hab
      simp only at hab
      have := Real.exp_injective (mul_right_cancel₀ ht0.ne' hab)
      linarith
    have himg : (fun h => Real.exp (-(1 - h)) * t) '' Ioo 0 1 ⊆ Ioo 0 1 := by
      rintro _ ⟨x, hx, rfl⟩
      have := ex_mem (h := 1 - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩ ht
      refine ⟨mul_pos (Real.exp_pos _) ht0, ?_⟩
      show Real.exp (-(1 - x)) * t < 1
      exact this.2
    have := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hd hinj Q).1
      (hQi.integrableOn.mono_set himg)
    refine this.congr_fun (fun x _ => ?_) measurableSet_Ioo
    simp only [smul_eq_mul]
    rw [abs_of_pos (mul_pos (Real.exp_pos _) ht0)]
  have hb : IntegrableOn (fun h => (1 - h) * ∫ u in (0:ℝ)..(Real.exp (-(1 - h)) * t), Q u)
      (Ioo 0 1) := by
    have hc : Continuous (fun h => (1 - h) * ∫ u in (0:ℝ)..(Real.exp (-(1 - h)) * t), Q u) :=
      (continuous_const.sub continuous_id).mul ((prim_cont hQi).comp (by fun_prop))
    exact (hc.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hc : IntegrableOn (fun h => (1 - (1 - h)) *
      ((Real.exp (-(1 - h)) * t) * Q (Real.exp (-(1 - h)) * t))) (Ioo 0 1) := by
    refine Integrable.bdd_mul (c := 1) hfQ
      (by fun_prop : Measurable (fun h : ℝ => 1 - (1 - h))).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioo (fun h hh => ?_))
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hh.1, hh.2]
  show IntegrableOn (fun h => Real.exp (-(1 - (1 - h))) *
    ((1 - h) * (∫ u in (0:ℝ)..(Real.exp (-(1 - h)) * t), Q u) +
      (1 - (1 - h)) * ((Real.exp (-(1 - h)) * t) * Q (Real.exp (-(1 - h)) * t)))) (Ioo 0 1)
  refine Integrable.bdd_mul (c := 1) (hb.add hc)
    (by fun_prop : Measurable (fun h : ℝ => Real.exp (-(1 - (1 - h))))).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioo (fun h hh => ?_))
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.2 (by linarith [hh.1])
lemma prodIoo_eq : (volume.restrict (Ioo (0:ℝ) 1)).prod (volume : Measure ℝ) =
    ((volume : Measure ℝ).prod volume).restrict (Ioo 0 1 ×ˢ univ) := by
  rw [← Measure.prod_restrict, Measure.restrict_univ]
lemma int_ind_const (c : ℝ) : Integrable ((Ioo (0:ℝ) 1).indicator (fun _ => c)) volume :=
  (integrableOn_const (by simp)).integrable_indicator measurableSet_Ioo
variable {D : Set (ℝ × ℝ)} {QB QS : ℝ → ℝ}
lemma intA (hD : IsRankDownSet D) (hQB0 : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ QB u)
    (hQBanti : AntitoneOn QB (Ioo 0 1)) (hQBm : Measurable QB) (hQBi : Integrable QB) :
    Integrable (fun p : ℝ × ℝ => J QB p.1 (sectionLengthBuyer D p.2))
      ((volume.restrict (Ioo (0:ℝ) 1)).prod volume) := by
  refine Integrable.mono' ((int_ind_const (∫ u in Ioo (0:ℝ) 1, QB u)).comp_snd _)
    (((measurable_J hQBm hQBi).comp
      (measurable_fst.prodMk ((measurable_lB hD).comp measurable_snd))).aestronglyMeasurable) ?_
  rw [prodIoo_eq]
  refine ae_restrict_of_forall_mem (measurableSet_Ioo.prod MeasurableSet.univ) (fun p hp => ?_)
  have hh : p.1 ∈ Ioo (0:ℝ) 1 := hp.1
  try dsimp only
  by_cases hσ : p.2 ∈ Ioo (0:ℝ) 1
  · rw [indicator_of_mem hσ, Real.norm_eq_abs,
      abs_of_nonneg (J_nonneg hQB0 hh ⟨lB_nonneg _ _, lB_le_one _ _⟩)]
    exact J_le hQB0 hQBanti hQBi.integrableOn hh ⟨lB_nonneg _ _, lB_le_one _ _⟩
  · rw [indicator_of_notMem hσ, lB_out hD hσ, J_zero, norm_zero]
lemma intC (hD : IsRankDownSet D) (hQS0 : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ QS u)
    (hQSm : Measurable QS) (hQSi : Integrable QS) :
    Integrable (fun p : ℝ × ℝ => J QS (1 - p.1) (sectionLengthSeller D p.2))
      ((volume.restrict (Ioo (0:ℝ) 1)).prod volume) := by
  have hmeas : Measurable (fun p : ℝ × ℝ => J QS (1 - p.1) (sectionLengthSeller D p.2)) :=
    (measurable_J hQSm hQSi).comp ((measurable_const.sub measurable_fst).prodMk
      ((measurable_lS hD).comp measurable_snd))
  have hin : ∀ ρ, Integrable (fun h => J QS (1 - h) (sectionLengthSeller D ρ))
      (volume.restrict (Ioo (0:ℝ) 1)) :=
    fun ρ => intOn_K (t := sectionLengthSeller D ρ) hQSm hQSi ⟨lS_nonneg D ρ, lS_le_one D ρ⟩
  rw [integrable_prod_iff' hmeas.aestronglyMeasurable]
  constructor
  · exact Filter.Eventually.of_forall hin
  · show Integrable (fun ρ => ∫ h, ‖J QS (1 - h) (sectionLengthSeller D ρ)‖
      ∂(volume.restrict (Ioo (0:ℝ) 1))) volume
    have heq : (fun ρ => ∫ h, ‖J QS (1 - h) (sectionLengthSeller D ρ)‖
        ∂(volume.restrict (Ioo (0:ℝ) 1))) =
        fun ρ => (1 / Real.exp 1) * ∫ u in (0:ℝ)..(sectionLengthSeller D ρ), QS u := by
      funext ρ
      have ht : sectionLengthSeller D ρ ∈ Icc (0:ℝ) 1 := ⟨lS_nonneg _ _, lS_le_one _ _⟩
      rw [← intK hQS0 hQSi.integrableOn ht]
      refine setIntegral_congr_fun measurableSet_Ioo (fun h hh => ?_)
      try dsimp only
      rw [Real.norm_eq_abs,
        abs_of_nonneg (J_nonneg hQS0 ⟨by linarith [hh.2], by linarith [hh.1]⟩ ht)]
    rw [heq]
    refine Integrable.mono' (int_ind_const (∫ u in Ioo (0:ℝ) 1, QS u))
      (measurable_const.mul ((prim_cont hQSi).measurable.comp
        (measurable_lS hD))).aestronglyMeasurable (Filter.Eventually.of_forall (fun ρ => ?_))
    try dsimp only
    by_cases hρ : ρ ∈ Ioo (0:ℝ) 1
    · have ht : sectionLengthSeller D ρ ∈ Icc (0:ℝ) 1 := ⟨lS_nonneg _ _, lS_le_one _ _⟩
      have h1 := prim_nonneg hQS0 ht
      have h2 := prim_le hQS0 hQSi.integrableOn ht
      have he : 0 < 1 / Real.exp 1 := by positivity
      have he1 : 1 / Real.exp 1 ≤ 1 := by
        rw [div_le_one (Real.exp_pos 1)]; exact Real.one_le_exp zero_le_one
      rw [indicator_of_mem hρ, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg he.le h1)]
      calc _ ≤ 1 * ∫ u in (0:ℝ)..(sectionLengthSeller D ρ), QS u :=
            mul_le_mul_of_nonneg_right he1 h1
        _ ≤ _ := by rw [one_mul]; exact h2
    · rw [indicator_of_notMem hρ, lS_out hD hρ, intervalIntegral.integral_same, mul_zero,
        norm_zero]
lemma int_prim_comp {Q : ℝ → ℝ} (hQ0 : ∀ u ∈ Ioo (0:ℝ) 1, 0 ≤ Q u) (hQi : Integrable Q)
    {L : ℝ → ℝ} (hLm : Measurable L) (hL : ∀ σ, L σ ∈ Icc (0:ℝ) 1)
    (hL0 : ∀ σ, σ ∉ Ioo (0:ℝ) 1 → L σ = 0) :
    Integrable (fun σ => ∫ u in (0:ℝ)..(L σ), Q u) := by
  refine Integrable.mono' (int_ind_const (∫ u in Ioo (0:ℝ) 1, Q u))
    ((prim_cont hQi).measurable.comp hLm).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun σ => ?_))
  try dsimp only
  by_cases hσ : σ ∈ Ioo (0:ℝ) 1
  · rw [indicator_of_mem hσ, Real.norm_eq_abs, abs_of_nonneg (prim_nonneg hQ0 (hL σ))]
    exact prim_le hQ0 hQi.integrableOn (hL σ)
  · rw [indicator_of_notMem hσ, hL0 σ hσ, intervalIntegral.integral_same, norm_zero]
lemma int_xQ_comp {Q : ℝ → ℝ} (hQ0 : ∀ u ∈ Ioo (0:ℝ) 1, 0 ≤ Q u)
    (hQanti : AntitoneOn Q (Ioo 0 1)) (hQm : Measurable Q) (hQi : Integrable Q)
    {L : ℝ → ℝ} (hLm : Measurable L) (hL : ∀ σ, L σ ∈ Ico (0:ℝ) 1)
    (hL0 : ∀ σ, σ ∉ Ioo (0:ℝ) 1 → L σ = 0) :
    Integrable (fun σ => L σ * Q (L σ)) := by
  refine Integrable.mono' (int_ind_const (∫ u in Ioo (0:ℝ) 1, Q u))
    (hLm.mul (hQm.comp hLm)).aestronglyMeasurable (Filter.Eventually.of_forall (fun σ => ?_))
  try dsimp only
  by_cases hσ : σ ∈ Ioo (0:ℝ) 1
  · rw [indicator_of_mem hσ, Real.norm_eq_abs, abs_of_nonneg (xQ_nonneg hQ0 (hL σ))]
    rcases eq_or_lt_of_le (hL σ).1 with h0 | h0
    · rw [← h0, zero_mul]; exact IB_nonneg hQ0
    · exact xQB_le hQ0 hQanti hQi.integrableOn ⟨h0, (hL σ).2⟩
  · rw [indicator_of_notMem hσ, hL0 σ hσ, zero_mul, norm_zero]
lemma int_xQ_comp_mono {Q : ℝ → ℝ} (hQ0 : ∀ u ∈ Ioo (0:ℝ) 1, 0 ≤ Q u)
    (hQmono : MonotoneOn Q (Ioo 0 1)) (hQm : Measurable Q)
    {L : ℝ → ℝ} (hLm : Measurable L) {e : ℝ} (he : e ∈ Ioo (0:ℝ) 1)
    (hL : ∀ σ, L σ ∈ Icc 0 e) (hL0 : ∀ σ, σ ∉ Ioo (0:ℝ) 1 → L σ = 0) :
    Integrable (fun σ => L σ * Q (L σ)) := by
  refine Integrable.mono' (int_ind_const (Q e)) (hLm.mul (hQm.comp hLm)).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun σ => ?_))
  try dsimp only
  by_cases hσ : σ ∈ Ioo (0:ℝ) 1
  · rw [indicator_of_mem hσ]
    rcases eq_or_lt_of_le (hL σ).1 with h0 | h0
    · rw [← h0, zero_mul, norm_zero]; exact hQ0 e he
    · have hm : L σ ∈ Ioo (0:ℝ) 1 := ⟨h0, (hL σ).2.trans_lt he.2⟩
      have hq := hQ0 _ hm
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h0.le hq)]
      calc L σ * Q (L σ) ≤ 1 * Q e := mul_le_mul hm.2.le (hQmono hm he (hL σ).2) hq zero_le_one
        _ = Q e := one_mul _
  · rw [indicator_of_notMem hσ, hL0 σ hσ, zero_mul, norm_zero]
lemma int_L_mul {Q : ℝ → ℝ} (hQm : Measurable Q) (hQi : Integrable Q) {L : ℝ → ℝ}
    (hLm : Measurable L) (hL : ∀ σ, L σ ∈ Icc (0:ℝ) 1) :
    Integrable (fun σ => L σ * Q σ) := by
  refine Integrable.mono' hQi.norm (hLm.mul hQm).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun σ => ?_))
  try dsimp only
  rw [norm_mul, Real.norm_eq_abs (L σ), abs_of_nonneg (hL σ).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (hL σ).2
lemma cv12 (hD : IsRankDownSet D) {Q : ℝ → ℝ} (hQi : Integrable Q) {c : ℝ} (hc : 0 < c) :
    ∫ s, sectionLengthSeller D s * Q (c * s) =
      c⁻¹ * ∫ σ, ∫ u in (0:ℝ)..(c * sectionLengthBuyer D σ), Q u := by
  have hf : IntegrableOn (fun x => Q (c * x)) (Ioo 0 1) :=
    (hQi.comp_mul_left' hc.ne').integrableOn
  rw [← F1 hD hf, F2 hD hf, ← integral_const_mul]
  congr 1; funext σ
  rw [← prim_eq (fun x => Q (c * x)) (lB_nonneg D σ),
    intervalIntegral.integral_comp_mul_left (f := Q) hc.ne']
  simp only [mul_zero, smul_eq_mul]
lemma cv34 (hD : IsRankDownSet D) {Q : ℝ → ℝ} (hQi : Integrable Q) {c : ℝ} (hc : 0 < c) :
    ∫ s, sectionLengthBuyer D s * Q (c * s) =
      c⁻¹ * ∫ ρ, ∫ u in (0:ℝ)..(c * sectionLengthSeller D ρ), Q u := by
  have hf : IntegrableOn (fun x => Q (c * x)) (Ioo 0 1) :=
    (hQi.comp_mul_left' hc.ne').integrableOn
  rw [← F3 hD hf, F4 hD hf, ← integral_const_mul]
  congr 1; funext ρ
  rw [← prim_eq (fun x => Q (c * x)) (lS_nonneg D ρ),
    intervalIntegral.integral_comp_mul_left (f := Q) hc.ne']
  simp only [mul_zero, smul_eq_mul]
lemma A_eq (hD : IsRankDownSet D) (hQB0 : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ QB u)
    (hQBanti : AntitoneOn QB (Ioo 0 1)) (hQBm : Measurable QB) (hQBi : Integrable QB)
    {h : ℝ} (hh : h ∈ Ioo (0:ℝ) 1) :
    ∫ σ, J QB h (sectionLengthBuyer D σ) =
      (1 - h) * (∫ σ, xh D h σ * QB (xh D h σ)) + h * (∫ ρ, yh D h ρ * QB ρ) := by
  have hθ := Real.exp_pos (-h)
  have hη := Real.exp_pos (-(1 - h))
  have hL1 : ∀ σ, Real.exp (-h) * sectionLengthBuyer D σ ∈ Ico (0:ℝ) 1 :=
    fun σ => ex_mem hh ⟨lB_nonneg _ _, lB_le_one _ _⟩
  have hL0 : ∀ σ, σ ∉ Ioo (0:ℝ) 1 → Real.exp (-h) * sectionLengthBuyer D σ = 0 :=
    fun σ hσ => by rw [lB_out hD hσ, mul_zero]
  have hLm : Measurable (fun σ => Real.exp (-h) * sectionLengthBuyer D σ) :=
    measurable_const.mul (measurable_lB hD)
  have hg1 := int_prim_comp hQB0 hQBi hLm (fun σ => ⟨(hL1 σ).1, (hL1 σ).2.le⟩) hL0
  have hg2 := int_xQ_comp hQB0 hQBanti hQBm hQBi hLm hL1 hL0
  have e1 : ∫ σ, J QB h (sectionLengthBuyer D σ) =
      Real.exp (-(1 - h)) * h *
        (∫ σ, ∫ u in (0:ℝ)..(Real.exp (-h) * sectionLengthBuyer D σ), QB u) +
      Real.exp (-(1 - h)) * (1 - h) *
        (∫ σ, (Real.exp (-h) * sectionLengthBuyer D σ) *
          QB (Real.exp (-h) * sectionLengthBuyer D σ)) := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hg1.const_mul _) (hg2.const_mul _)]
    congr 1; funext σ; unfold J; ring
  have e2 : ∫ σ, xh D h σ * QB (xh D h σ) =
      Real.exp (-(1 - h)) * ∫ σ, (Real.exp (-h) * sectionLengthBuyer D σ) *
        QB (Real.exp (-h) * sectionLengthBuyer D σ) := by
    have := Measure.integral_comp_div (fun s => (Real.exp (-h) * sectionLengthBuyer D s) *
      QB (Real.exp (-h) * sectionLengthBuyer D s)) (Real.exp (-(1 - h)))
    rw [abs_of_pos hη, smul_eq_mul] at this
    exact this
  have e3 : ∫ ρ, yh D h ρ * QB ρ =
      Real.exp (-(1 - h)) *
        ∫ σ, ∫ u in (0:ℝ)..(Real.exp (-h) * sectionLengthBuyer D σ), QB u := by
    have hc : (fun ρ => yh D h ρ * QB ρ) = fun ρ => Real.exp (-(1 - h)) *
        (sectionLengthSeller D (ρ / Real.exp (-h)) * QB (Real.exp (-h) * (ρ / Real.exp (-h)))) := by
      funext ρ
      have : Real.exp (-h) * (ρ / Real.exp (-h)) = ρ := by field_simp
      simp only [yh]; rw [this]; ring
    rw [hc, Measure.integral_comp_div (fun s => Real.exp (-(1 - h)) *
        (sectionLengthSeller D s * QB (Real.exp (-h) * s))) (Real.exp (-h)), abs_of_pos hθ,
      smul_eq_mul, integral_const_mul, cv12 hD hQBi hθ, mul_left_comm,
      mul_inv_cancel_left₀ hθ.ne']
  rw [e1, e2, e3]; ring
lemma C_eq (hD : IsRankDownSet D) (hQS0 : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ QS u)
    (hQSmono : MonotoneOn QS (Ioo 0 1)) (hQSm : Measurable QS) (hQSi : Integrable QS)
    {h : ℝ} (hh : h ∈ Ioo (0:ℝ) 1) :
    ∫ ρ, J QS (1 - h) (sectionLengthSeller D ρ) =
      (1 - h) * (∫ σ, xh D h σ * QS σ) + h * (∫ ρ, yh D h ρ * QS (yh D h ρ)) := by
  have hθ := Real.exp_pos (-h)
  have hη := Real.exp_pos (-(1 - h))
  have hη1 := eta_lt_one hh
  have hL1 : ∀ ρ, Real.exp (-(1 - h)) * sectionLengthSeller D ρ ∈ Icc (0:ℝ) (Real.exp (-(1 - h))) :=
    fun ρ => ⟨mul_nonneg hη.le (lS_nonneg _ _),
      by simpa using mul_le_mul_of_nonneg_left (lS_le_one D ρ) hη.le⟩
  have hL0 : ∀ ρ, ρ ∉ Ioo (0:ℝ) 1 → Real.exp (-(1 - h)) * sectionLengthSeller D ρ = 0 :=
    fun ρ hρ => by rw [lS_out hD hρ, mul_zero]
  have hLm : Measurable (fun ρ => Real.exp (-(1 - h)) * sectionLengthSeller D ρ) :=
    measurable_const.mul (measurable_lS hD)
  have hg1 := int_prim_comp hQS0 hQSi hLm
    (fun ρ => ⟨(hL1 ρ).1, (hL1 ρ).2.trans hη1.le⟩) hL0
  have hg2 := int_xQ_comp_mono hQS0 hQSmono hQSm hLm ⟨hη, hη1⟩ hL1 hL0
  have e1 : ∫ ρ, J QS (1 - h) (sectionLengthSeller D ρ) =
      Real.exp (-h) * (1 - h) *
        (∫ ρ, ∫ u in (0:ℝ)..(Real.exp (-(1 - h)) * sectionLengthSeller D ρ), QS u) +
      Real.exp (-h) * h *
        (∫ ρ, (Real.exp (-(1 - h)) * sectionLengthSeller D ρ) *
          QS (Real.exp (-(1 - h)) * sectionLengthSeller D ρ)) := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hg1.const_mul _) (hg2.const_mul _)]
    congr 1; funext ρ; unfold J; rw [sub_sub_cancel]; ring
  have e2 : ∫ σ, xh D h σ * QS σ =
      Real.exp (-h) *
        ∫ ρ, ∫ u in (0:ℝ)..(Real.exp (-(1 - h)) * sectionLengthSeller D ρ), QS u := by
    have hc : (fun σ => xh D h σ * QS σ) = fun σ => Real.exp (-h) *
        (sectionLengthBuyer D (σ / Real.exp (-(1 - h))) *
          QS (Real.exp (-(1 - h)) * (σ / Real.exp (-(1 - h))))) := by
      funext σ
      have : Real.exp (-(1 - h)) * (σ / Real.exp (-(1 - h))) = σ := by field_simp
      simp only [xh]; rw [this]; ring
    rw [hc, Measure.integral_comp_div (fun s => Real.exp (-h) *
        (sectionLengthBuyer D s * QS (Real.exp (-(1 - h)) * s))) (Real.exp (-(1 - h))),
      abs_of_pos hη, smul_eq_mul, integral_const_mul, cv34 hD hQSi hη, mul_left_comm,
      mul_inv_cancel_left₀ hη.ne']
  have e3 : ∫ ρ, yh D h ρ * QS (yh D h ρ) =
      Real.exp (-h) * ∫ ρ, (Real.exp (-(1 - h)) * sectionLengthSeller D ρ) *
        QS (Real.exp (-(1 - h)) * sectionLengthSeller D ρ) := by
    have := Measure.integral_comp_div (fun s => (Real.exp (-(1 - h)) * sectionLengthSeller D s) *
      QS (Real.exp (-(1 - h)) * sectionLengthSeller D s)) (Real.exp (-h))
    rw [abs_of_pos hθ, smul_eq_mul] at this
    exact this
  rw [e1, e2, e3]; ring
lemma intOn_SS (hD : IsRankDownSet D) (hQB0 : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ QB u)
    (hQS0 : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ QS u) (hQBanti : AntitoneOn QB (Ioo 0 1))
    (hQSmono : MonotoneOn QS (Ioo 0 1)) (hQBint : IntegrableOn QB (Ioo 0 1)) :
    IntegrableOn (fun σ => buyerSectionProfit QB (QS σ) (sectionLengthBuyer D σ)) (Ioo 0 1) := by
  have hanti : AntitoneOn (fun σ => buyerSectionProfit QB (QS σ) (sectionLengthBuyer D σ))
      (Ioo 0 1) := by
    intro σ hσ σ' hσ' hle
    exact bsp_anti hQB0 hQBanti hQBint (hQS0 σ hσ) (hQSmono hσ hσ' hle) (lB_le_one D σ)
      (lB_anti hD hσ.1 hle)
  refine Integrable.mono' (integrableOn_const (C := ∫ u in Ioo (0:ℝ) 1, QB u) (by simp))
    (aemeasurable_restrict_of_antitoneOn measurableSet_Ioo hanti).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioo (fun σ hσ => ?_))
  try dsimp only
  have ha := hQS0 σ hσ
  rw [Real.norm_eq_abs, abs_of_nonneg (bsp_nonneg hQB0 hQBanti hQBint ha (lB_le_one D σ))]
  exact bsp_le hQB0 hQBanti hQBint ha (lB_le_one D σ)
lemma intOn_SB (hD : IsRankDownSet D) (hQB0 : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ QB u)
    (hQS0 : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ QS u) (hQBanti : AntitoneOn QB (Ioo 0 1))
    (hQBint : IntegrableOn QB (Ioo 0 1)) :
    IntegrableOn (fun ρ => sellerSectionProfit QS (QB ρ) (sectionLengthSeller D ρ)) (Ioo 0 1) := by
  have hanti : AntitoneOn (fun ρ => sellerSectionProfit QS (QB ρ) (sectionLengthSeller D ρ))
      (Ioo 0 1) := by
    intro ρ hρ ρ' hρ' hle
    exact ssp_mono hQS0 (hQB0 ρ' hρ') (hQBanti hρ hρ' hle) (lS_le_one D ρ) (lS_anti hD hρ.1 hle)
  refine Integrable.mono' hQBint
    (aemeasurable_restrict_of_antitoneOn measurableSet_Ioo hanti).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioo (fun ρ hρ => ?_))
  try dsimp only
  have hb := hQB0 ρ hρ
  rw [Real.norm_eq_abs, abs_of_nonneg (ssp_nonneg hQS0 hb (lS_le_one D ρ))]
  exact ssp_le hQS0 hb (lS_le_one D ρ)
lemma piS_le (hD : IsRankDownSet D) (hQB0 : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ QB u)
    (hQS0 : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ QS u) (hQBanti : AntitoneOn QB (Ioo 0 1))
    (hQSmono : MonotoneOn QS (Ioo 0 1)) (hQBm : Measurable QB) (hQSm : Measurable QS)
    (hQBi : Integrable QB) (hQSi : Integrable QS) {h : ℝ} (hh : h ∈ Ioo (0:ℝ) 1) :
    (∫ σ, xh D h σ * QB (xh D h σ)) - (∫ σ, xh D h σ * QS σ) ≤ benchmarkS QB QS D := by
  have hL : ∀ σ, xh D h σ ∈ Ico (0:ℝ) 1 := fun σ => ⟨xh_nonneg D h σ, xh_lt_one hh σ⟩
  have hL0 : ∀ σ, σ ∉ Ioo (0:ℝ) 1 → xh D h σ = 0 := fun σ hσ => xh_out hD hh hσ
  have i1 := int_xQ_comp hQB0 hQBanti hQBm hQBi (measurable_xh hD h) hL hL0
  have i2 := int_L_mul hQSm hQSi (measurable_xh hD h) (fun σ => ⟨(hL σ).1, (hL σ).2.le⟩)
  rw [← integral_sub i1 i2, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo (0:ℝ) 1)
    (f := fun σ => xh D h σ * QB (xh D h σ) - xh D h σ * QS σ)
    (fun σ hσ => by simp only [hL0 σ hσ, zero_mul, sub_self])]
  unfold benchmarkS
  refine setIntegral_mono_on (i1.sub i2).integrableOn
    (intOn_SS hD hQB0 hQS0 hQBanti hQSmono hQBi.integrableOn) measurableSet_Ioo
    (fun σ hσ => ?_)
  show xh D h σ * QB (xh D h σ) - xh D h σ * QS σ ≤ _
  rw [← mul_sub]
  exact adm_S hQB0 hQS0 hQBanti hQBi.integrableOn hD hh hσ
lemma piB_le (hD : IsRankDownSet D) (hQB0 : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ QB u)
    (hQS0 : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ QS u) (hQBanti : AntitoneOn QB (Ioo 0 1))
    (hQSmono : MonotoneOn QS (Ioo 0 1)) (hQBm : Measurable QB) (hQSm : Measurable QS)
    (hQBi : Integrable QB) {h : ℝ} (hh : h ∈ Ioo (0:ℝ) 1) :
    (∫ ρ, yh D h ρ * QB ρ) - (∫ ρ, yh D h ρ * QS (yh D h ρ)) ≤ benchmarkB QB QS D := by
  have hη := Real.exp_pos (-(1 - h))
  have hη1 := eta_lt_one hh
  have hL0 : ∀ ρ, ρ ∉ Ioo (0:ℝ) 1 → yh D h ρ = 0 := fun ρ hρ => yh_out hD hh hρ
  have i1 := int_L_mul hQBm hQBi (measurable_yh hD h)
    (fun ρ => ⟨yh_nonneg D h ρ, (yh_le_eta ρ).trans hη1.le⟩)
  have i2 := int_xQ_comp_mono hQS0 hQSmono hQSm (measurable_yh hD h) ⟨hη, hη1⟩
    (fun ρ => ⟨yh_nonneg D h ρ, yh_le_eta ρ⟩) hL0
  rw [← integral_sub i1 i2, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo (0:ℝ) 1)
    (f := fun ρ => yh D h ρ * QB ρ - yh D h ρ * QS (yh D h ρ))
    (fun ρ hρ => by simp only [hL0 ρ hρ, zero_mul, sub_self])]
  unfold benchmarkB
  refine setIntegral_mono_on (i1.sub i2).integrableOn
    (intOn_SB hD hQB0 hQS0 hQBanti hQBi.integrableOn) measurableSet_Ioo (fun ρ hρ => ?_)
  show yh D h ρ * QB ρ - yh D h ρ * QS (yh D h ρ) ≤ _
  rw [← mul_sub]
  exact adm_B hQB0 hQS0 hD hh hρ
lemma main_meas (hD : IsRankDownSet D) (hQB0 : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ QB u)
    (hQS0 : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ QS u) (hQBanti : AntitoneOn QB (Ioo 0 1))
    (hQSmono : MonotoneOn QS (Ioo 0 1)) (hQBm : Measurable QB) (hQSm : Measurable QS)
    (hQBi : Integrable QB) (hQSi : Integrable QS) :
    ∫ p in D, (QB p.1 - QS p.2) ≤
      (Real.exp 1 / 2) * (benchmarkS QB QS D + benchmarkB QB QS D) := by
  have hA := intA hD hQB0 hQBanti hQBm hQBi
  have hC := intC hD hQS0 hQSm hQSi
  have hpt : ∀ h ∈ Ioo (0:ℝ) 1, (∫ σ, J QB h (sectionLengthBuyer D σ)) -
      (∫ ρ, J QS (1 - h) (sectionLengthSeller D ρ)) ≤
        (1 - h) * benchmarkS QB QS D + h * benchmarkB QB QS D := by
    intro h hh
    rw [A_eq hD hQB0 hQBanti hQBm hQBi hh, C_eq hD hQS0 hQSmono hQSm hQSi hh]
    have h1 := piS_le hD hQB0 hQS0 hQBanti hQSmono hQBm hQSm hQBi hQSi hh
    have h2 := piB_le hD hQB0 hQS0 hQBanti hQSmono hQBm hQSm hQBi hh
    have := mul_le_mul_of_nonneg_left h1 (by linarith [hh.2] : (0:ℝ) ≤ 1 - h)
    have := mul_le_mul_of_nonneg_left h2 hh.1.le
    nlinarith
  have hIA : Integrable (fun h => ∫ σ, J QB h (sectionLengthBuyer D σ))
      (volume.restrict (Ioo (0:ℝ) 1)) := hA.integral_prod_left
  have hIC : Integrable (fun h => ∫ ρ, J QS (1 - h) (sectionLengthSeller D ρ))
      (volume.restrict (Ioo (0:ℝ) 1)) := hC.integral_prod_left
  have hR : IntegrableOn (fun h : ℝ => (1 - h) * benchmarkS QB QS D + h * benchmarkB QB QS D)
      (Ioo 0 1) :=
    (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioo_subset_Icc_self
  have hint : ∫ h in Ioo (0:ℝ) 1, ((∫ σ, J QB h (sectionLengthBuyer D σ)) -
      (∫ ρ, J QS (1 - h) (sectionLengthSeller D ρ))) ≤
      ∫ h in Ioo (0:ℝ) 1, ((1 - h) * benchmarkS QB QS D + h * benchmarkB QB QS D) :=
    setIntegral_mono_on (hIA.sub hIC) hR measurableSet_Ioo hpt
  have eA : ∫ h in Ioo (0:ℝ) 1, ∫ σ, J QB h (sectionLengthBuyer D σ) =
      (1 / Real.exp 1) * ∫ p in D, QB p.1 := by
    rw [integral_integral_swap (f := fun h σ => J QB h (sectionLengthBuyer D σ)) hA,
      F2 hD hQBi.integrableOn, ← integral_const_mul]
    congr 1; funext σ
    rw [intJ hQB0 hQBi.integrableOn ⟨lB_nonneg _ _, lB_le_one _ _⟩,
      prim_eq QB (lB_nonneg D σ)]
  have eC : ∫ h in Ioo (0:ℝ) 1, ∫ ρ, J QS (1 - h) (sectionLengthSeller D ρ) =
      (1 / Real.exp 1) * ∫ p in D, QS p.2 := by
    rw [integral_integral_swap (f := fun h ρ => J QS (1 - h) (sectionLengthSeller D ρ)) hC,
      F4 hD hQSi.integrableOn, ← integral_const_mul]
    congr 1; funext ρ
    rw [intK hQS0 hQSi.integrableOn ⟨lS_nonneg _ _, lS_le_one _ _⟩,
      prim_eq QS (lS_nonneg D ρ)]
  have eR : ∫ h in Ioo (0:ℝ) 1, ((1 - h) * benchmarkS QB QS D + h * benchmarkB QB QS D) =
      (benchmarkS QB QS D + benchmarkB QB QS D) / 2 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    have e : (fun h : ℝ => (1 - h) * benchmarkS QB QS D + h * benchmarkB QB QS D) =
        fun h => benchmarkS QB QS D + h * (benchmarkB QB QS D - benchmarkS QB QS D) := by
      funext h; ring
    rw [e, intervalIntegral.integral_add intervalIntegrable_const
        ((by fun_prop : Continuous fun h : ℝ =>
          h * (benchmarkB QB QS D - benchmarkS QB QS D)).intervalIntegrable _ _),
      intervalIntegral.integral_const, intervalIntegral.integral_mul_const, integral_id]
    simp only [smul_eq_mul]; ring
  rw [integral_sub hIA hIC, eA, eC, eR] at hint
  rw [integral_sub (integrableOn_fst hD hQBi.integrableOn) (integrableOn_snd hD hQSi.integrableOn)]
  have he := Real.exp_pos 1
  calc (∫ p in D, QB p.1) - ∫ p in D, QS p.2
      = Real.exp 1 * ((1 / Real.exp 1) * (∫ p in D, QB p.1) -
          (1 / Real.exp 1) * ∫ p in D, QS p.2) := by
        rw [mul_sub, ← mul_assoc, ← mul_assoc, mul_one_div_cancel he.ne', one_mul, one_mul]
    _ ≤ Real.exp 1 * ((benchmarkS QB QS D + benchmarkB QB QS D) / 2) :=
        mul_le_mul_of_nonneg_left hint he.le
    _ = _ := by ring
end Main
section WLOG
lemma ind_meas_aux {Q : ℝ → ℝ} (x : ℝ) (hc : MeasurableSet (Ioo (0:ℝ) 1 ∩ Q ⁻¹' Ioi x)) :
    MeasurableSet ((Ioo (0:ℝ) 1).indicator Q ⁻¹' Ioi x) := by
  have : (Ioo (0:ℝ) 1).indicator Q ⁻¹' Ioi x =
      (Ioo 0 1 ∩ Q ⁻¹' Ioi x) ∪ ((Ioo 0 1)ᶜ ∩ {_y | x < 0}) := by
    ext y
    by_cases hy : y ∈ Ioo (0:ℝ) 1
    · simp only [mem_preimage, indicator_of_mem hy, mem_Ioi, mem_union, mem_inter_iff,
        mem_compl_iff, mem_setOf_eq]
      tauto
    · simp only [mem_preimage, indicator_of_notMem hy, mem_Ioi, mem_union, mem_inter_iff,
        mem_compl_iff, mem_setOf_eq]
      tauto
  rw [this]
  exact hc.union (measurableSet_Ioo.compl.inter (MeasurableSet.const _))
lemma ind_anti {Q : ℝ → ℝ} (hQ : AntitoneOn Q (Ioo 0 1)) :
    Measurable ((Ioo (0:ℝ) 1).indicator Q) := by
  refine measurable_of_Ioi (fun x => ind_meas_aux x ?_)
  refine Set.OrdConnected.measurableSet ⟨fun a ha b hb => ?_⟩
  intro c hc
  have hcI : c ∈ Ioo (0:ℝ) 1 := ⟨ha.1.1.trans_le hc.1, hc.2.trans_lt hb.1.2⟩
  exact ⟨hcI, lt_of_lt_of_le hb.2 (hQ hcI hb.1 hc.2)⟩
lemma ind_mono {Q : ℝ → ℝ} (hQ : MonotoneOn Q (Ioo 0 1)) :
    Measurable ((Ioo (0:ℝ) 1).indicator Q) := by
  refine measurable_of_Ioi (fun x => ind_meas_aux x ?_)
  refine Set.OrdConnected.measurableSet ⟨fun a ha b hb => ?_⟩
  intro c hc
  have hcI : c ∈ Ioo (0:ℝ) 1 := ⟨ha.1.1.trans_le hc.1, hc.2.trans_lt hb.1.2⟩
  exact ⟨hcI, lt_of_lt_of_le ha.2 (hQ ha.1 hcI hc.1)⟩
lemma bsp_congr {Q Q' : ℝ → ℝ} (hQ : EqOn Q Q' (Ioo 0 1)) (a : ℝ) {t : ℝ} (ht : t ≤ 1) :
    buyerSectionProfit Q a t = buyerSectionProfit Q' a t := by
  unfold buyerSectionProfit
  congr 1
  refine image_congr (fun x hx => ?_)
  unfold buyerThresholdProfit
  by_cases h0 : x = 0
  · simp [h0]
  · have hx' : x ∈ Ioo (0:ℝ) 1 := ⟨lt_of_le_of_ne hx.1 (Ne.symm h0), hx.2.trans_le ht⟩
    simp [h0, hQ hx']
lemma ssp_congr {Q Q' : ℝ → ℝ} (hQ : EqOn Q Q' (Ioo 0 1)) (b : ℝ) {t : ℝ} (ht : t ≤ 1) :
    sellerSectionProfit Q b t = sellerSectionProfit Q' b t := by
  unfold sellerSectionProfit
  congr 1
  refine image_congr (fun x hx => ?_)
  unfold sellerThresholdProfit
  by_cases h0 : x = 0
  · simp [h0]
  · have hx' : x ∈ Ioo (0:ℝ) 1 := ⟨lt_of_le_of_ne hx.1 (Ne.symm h0), hx.2.trans_le ht⟩
    simp [h0, hQ hx']
end WLOG
end AuxL
end MatchingGFT.TightE.Local
open MatchingGFT.TightE MatchingGFT.TightE.Local
theorem solution (QB QS : ℝ → ℝ)
    (hQB0 : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ QB u) (hQS0 : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ QS u)
    (hQBanti : AntitoneOn QB (Ioo 0 1)) (hQSmono : MonotoneOn QS (Ioo 0 1))
    (hQBint : IntegrableOn QB (Ioo 0 1)) (hQSint : IntegrableOn QS (Ioo 0 1))
    (D : Set (ℝ × ℝ)) (hD : IsRankDownSet D)
    (hgft : ∀ᵐ p ∂(volume.restrict D), QS p.2 ≤ QB p.1) :
    ∫ p in D, (QB p.1 - QS p.2) ≤
      (Real.exp 1 / 2) * (benchmarkS QB QS D + benchmarkB QB QS D) := by
  have eB : EqOn ((Ioo (0:ℝ) 1).indicator QB) QB (Ioo 0 1) := fun u hu => indicator_of_mem hu QB
  have eS : EqOn ((Ioo (0:ℝ) 1).indicator QS) QS (Ioo 0 1) := fun u hu => indicator_of_mem hu QS
  have h1 : ∫ p in D, (QB p.1 - QS p.2) =
      ∫ p in D, ((Ioo (0:ℝ) 1).indicator QB p.1 - (Ioo (0:ℝ) 1).indicator QS p.2) := by
    refine setIntegral_congr_fun hD.measurable (fun p hp => ?_)
    have hp' := hD.subset hp
    simp only [eB hp'.1, eS hp'.2]
  have h2 : benchmarkS QB QS D =
      benchmarkS ((Ioo (0:ℝ) 1).indicator QB) ((Ioo (0:ℝ) 1).indicator QS) D := by
    unfold benchmarkS
    refine setIntegral_congr_fun measurableSet_Ioo (fun σ hσ => ?_)
    simp only [eS hσ]
    exact AuxL.bsp_congr (fun u hu => (eB hu).symm) _ (AuxL.lB_le_one D σ)
  have h3 : benchmarkB QB QS D =
      benchmarkB ((Ioo (0:ℝ) 1).indicator QB) ((Ioo (0:ℝ) 1).indicator QS) D := by
    unfold benchmarkB
    refine setIntegral_congr_fun measurableSet_Ioo (fun ρ hρ => ?_)
    simp only [eB hρ]
    exact AuxL.ssp_congr (fun u hu => (eS hu).symm) _ (AuxL.lS_le_one D ρ)
  rw [h1, h2, h3]
  refine AuxL.main_meas hD (fun u hu => by rw [eB hu]; exact hQB0 u hu)
    (fun u hu => by rw [eS hu]; exact hQS0 u hu)
    (fun a ha b hb hab => by rw [eB ha, eB hb]; exact hQBanti ha hb hab)
    (fun a ha b hb hab => by rw [eS ha, eS hb]; exact hQSmono ha hb hab)
    (AuxL.ind_anti hQBanti) (AuxL.ind_mono hQSmono)
    (hQBint.integrable_indicator measurableSet_Ioo)
    (hQSint.integrable_indicator measurableSet_Ioo)
