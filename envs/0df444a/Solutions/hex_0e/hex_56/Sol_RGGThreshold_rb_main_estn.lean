-- Prove2me | solution 1 for RGGThreshold.rb_main_estn
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:00:34.830804+00:00
-- url     : https://prove2.me/submissions/224dfc24-c542-44c6-bbb9-17574866eafc

import Mathlib
import Definitions.hex_c1.hex_3a.Def_RGGThreshold_routeBn
import Definitions.hex_c1.hex_dc.Def_RGGDetect_erLaw
import Definitions.hex_97.hex_35.Def_IsingLTL_BeliefProp_TVDist
import Theorems.hex_b9.hex_57.Thm_RGGThreshold_rb_onestep

open MeasureTheory

namespace RGGThreshold.RBI
open RGGThreshold

instance instNSC : NullSingletonClass (ProbabilityTheory.gaussianReal 0 1) :=
  ProbabilityTheory.nullSingletonClass_gaussianReal one_ne_zero

lemma gaussCDF_neg (z : ℝ) : gaussCDF (-z) = 1 - gaussCDF z := by
  unfold gaussCDF
  set μ := ProbabilityTheory.gaussianReal 0 1 with hμ
  rw [ProbabilityTheory.cdf_eq_real, ProbabilityTheory.cdf_eq_real]
  have hmap : μ.map (fun x => -x) = μ := by
    rw [hμ, ProbabilityTheory.gaussianReal_map_neg, neg_zero]
  have h1 : μ.real (Set.Iic (-z)) = μ.real (Set.Ici z) := by
    conv_lhs => rw [← hmap]
    rw [map_measureReal_apply (by fun_prop) measurableSet_Iic]
    congr 1; ext x; simp
  have h2 : μ.real (Set.Ici z) = 1 - μ.real (Set.Iio z) := by
    rw [← Set.compl_Iio, probReal_compl_eq_one_sub measurableSet_Iio]
  have h3 : μ.real (Set.Iio z) = μ.real (Set.Iic z) := by
    simp only [measureReal_def]
    rw [hμ, measure_congr (Iio_ae_eq_Iic (μ := ProbabilityTheory.gaussianReal 0 1))]
  linarith

lemma gaussCDF_zp {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : gaussCDF (zp p) = 1 - p := by
  set S := {z : ℝ | 1 - p ≤ gaussCDF z} with hS
  have hmono : Monotone gaussCDF := ProbabilityTheory.monotone_cdf _
  have hne : S.Nonempty := by
    have := (ProbabilityTheory.tendsto_cdf_atTop (μ := ProbabilityTheory.gaussianReal 0 1))
    have h := this.eventually (lt_mem_nhds (show 1 - p < 1 by linarith))
    obtain ⟨z, hz⟩ := h.exists
    exact ⟨z, le_of_lt hz⟩
  obtain ⟨z0, hz0⟩ : ∃ z0 : ℝ, ∀ z ≤ z0, gaussCDF z < 1 - p := by
    have := (ProbabilityTheory.tendsto_cdf_atBot (μ := ProbabilityTheory.gaussianReal 0 1))
    have h := this.eventually (gt_mem_nhds (show (0:ℝ) < 1 - p by linarith))
    rw [Filter.eventually_atBot] at h
    exact h
  have hbdd : BddBelow S := ⟨z0, fun z hz => by
    by_contra h; push Not at h; exact absurd hz (not_le.mpr (hz0 z h.le))⟩
  have hzp : zp p = sInf S := rfl
  apply le_antisymm
  · by_contra hgt
    push Not at hgt
    set μ := ProbabilityTheory.gaussianReal 0 1 with hμ
    have hcdf : ∀ z, gaussCDF z = μ.real (Set.Iic z) := fun z => ProbabilityTheory.cdf_eq_real _ z
    have hIio : μ (Set.Iio (zp p)) = μ (Set.Iic (zp p)) := by
      rw [hμ]; exact measure_congr (Iio_ae_eq_Iic (μ := ProbabilityTheory.gaussianReal 0 1))
    have hU : Set.Iio (zp p) = ⋃ k : ℕ, Set.Iic (zp p - 1 / ((k : ℝ) + 1)) := by
      ext x; simp only [Set.mem_Iio, Set.mem_iUnion, Set.mem_Iic]
      constructor
      · intro hx
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hx)
        exact ⟨k, by linarith⟩
      · rintro ⟨k, hk⟩
        have : (0:ℝ) < 1 / ((k:ℝ) + 1) := by positivity
        linarith
    have hmonoU : Monotone (fun k : ℕ => Set.Iic (zp p - 1 / ((k : ℝ) + 1))) := by
      intro a b hab
      apply Set.Iic_subset_Iic.mpr
      have : 1 / ((b:ℝ) + 1) ≤ 1 / ((a:ℝ) + 1) := by
        apply one_div_le_one_div_of_le (by positivity)
        exact_mod_cast Nat.add_le_add_right hab 1
      linarith
    have ht := tendsto_measure_iUnion_atTop (μ := μ) hmonoU
    rw [← hU, hIio] at ht
    have hlt : ENNReal.ofReal (1 - p) < μ (Set.Iic (zp p)) := by
      rw [hcdf, measureReal_def] at hgt
      rw [ENNReal.ofReal_lt_iff_lt_toReal (by linarith) (measure_ne_top _ _)]
      exact hgt
    obtain ⟨k, hk⟩ := (ht.eventually (lt_mem_nhds hlt)).exists
    have hkS : zp p - 1 / ((k : ℝ) + 1) ∈ S := by
      show 1 - p ≤ gaussCDF _
      rw [hcdf, measureReal_def]
      exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp hk.le
    have := csInf_le hbdd hkS
    rw [← hzp] at this
    have : (0:ℝ) < 1 / ((k:ℝ) + 1) := by positivity
    linarith
  · -- right continuity
    have hrc := (ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)).right_continuous (zp p)
    have hrc' : Filter.Tendsto gaussCDF (nhdsWithin (zp p) (Set.Ioi (zp p))) (nhds (gaussCDF (zp p))) :=
      (hrc.mono Set.Ioi_subset_Ici_self).tendsto
    apply ge_of_tendsto hrc'
    filter_upwards [self_mem_nhdsWithin] with z hz
    obtain ⟨z', hz'S, hz'⟩ := exists_lt_of_csInf_lt hne (show sInf S < z from hz)
    exact le_trans hz'S (hmono hz'.le)

lemma gaussCDF_neg_zp {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : gaussCDF (-zp p) = p := by
  rw [gaussCDF_neg, gaussCDF_zp hp0 hp1]; ring

end RGGThreshold.RBI

open MeasureTheory

namespace RGGThreshold.RBI
open RGGThreshold

/-! ### Identification lemmas -/

lemma ipUpTo_zero {n : ℕ} (W : Fin n → Fin n → ℝ) (i j : Fin n) : ipUpTo 0 W i j = 0 := by
  simp [ipUpTo]

lemma Zs_zero {n : ℕ} (p : ℝ) (H : SimpleGraph (Fin n)) (W : Fin n → Fin n → ℝ) :
    Zs p H 0 W = 0 := by
  simp [Zs, ipUpTo_zero]

lemma tailSet_zero (n : ℕ) : tailSet n 0 = Finset.univ := by
  ext i; simp [tailSet]

lemma fHs_zero {n : ℕ} (d : ℕ) (p : ℝ) (H : SimpleGraph (Fin n)) : fHs d p H 0 = fH d p H := by
  simp [fHs, fH, tailSet_zero]

lemma prodPhi_zero {n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (d : ℕ) (H : SimpleGraph (Fin n))
    (W : Fin n → Fin n → ℝ) : prodPhi p d H 0 W = RGGDetect.erWeight p H := by
  classical
  have hPhi : ∀ i j : Fin n, PhiS p d H 0 W i j = if H.Adj i j then p else 1 - p := by
    intro i j
    simp only [PhiS, ipUpTo_zero, mul_zero, add_zero, sub_zero]
    split_ifs
    · exact gaussCDF_neg_zp hp0 hp1
    · exact gaussCDF_zp hp0 hp1
  unfold prodPhi RGGDetect.erWeight
  simp only [Nat.zero_le, true_and, hPhi]
  rw [← Finset.prod_product' (f := fun i j => if i < j then (if H.Adj i j then p else 1 - p) else 1)]
  rw [← Finset.prod_filter]
  refine Finset.prod_bij (fun x _ => s(x.1, x.2)) ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ hab
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hab
    simp [RGGDetect.edgeSlots, Sym2.mk_isDiag_iff, ne_of_lt hab]
  · rintro ⟨a, b⟩ hab ⟨a', b'⟩ hab' h
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hab hab'
    rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exfalso; subst h1; subst h2; exact absurd hab (not_lt.mpr hab'.le)
  · intro e he
    induction e using Sym2.ind with
    | h x y =>
      simp only [RGGDetect.edgeSlots, Finset.mem_filter, Finset.mem_univ, true_and,
        Sym2.mk_isDiag_iff] at he
      rcases lt_or_gt_of_ne he with h | h
      · exact ⟨(x, y), by simp [h], rfl⟩
      · exact ⟨(y, x), by simp [h], Sym2.eq_swap⟩
  · rintro ⟨a, b⟩ _
    simp [SimpleGraph.mem_edgeSet]

/-- Products/sums over `s ≤ i < j` are empty when `n ≤ s + 1`. -/
lemma prodPhi_top {n : ℕ} (p : ℝ) (d : ℕ) (H : SimpleGraph (Fin n)) (s : ℕ) (hs : n ≤ s + 1)
    (W : Fin n → Fin n → ℝ) : prodPhi p d H s W = 1 := by
  unfold prodPhi
  refine Finset.prod_eq_one fun i _ => Finset.prod_eq_one fun j _ => ?_
  rw [if_neg]; rintro ⟨h1, h2⟩
  have := j.isLt; have : i.val < j.val := h2; omega

lemma Zs_top {n : ℕ} (p : ℝ) (H : SimpleGraph (Fin n)) (s : ℕ) (hs : n ≤ s + 1)
    (W : Fin n → Fin n → ℝ) : Zs p H s W = 0 := by
  unfold Zs
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun r _ => ?_
  rw [if_neg]; rintro ⟨h1, h2, _⟩
  have := j.isLt; have : i.val < j.val := h2; omega

lemma fHs_top {n : ℕ} (d : ℕ) (p : ℝ) (H : SimpleGraph (Fin n)) (s : ℕ) (hs : n ≤ s + 1) :
    fHs d p H s = 0 := by
  have key : ∀ i j : Fin n, i ∈ tailSet n s → i < j → False := by
    intro i j hi hij
    simp only [tailSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have := j.isLt; have : i.val < j.val := hij; omega
  have h3 : signedTri p H (tailSet n s) = 0 := by
    unfold signedTri
    refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => ?_
    rw [if_neg]; rintro ⟨h1, _⟩; exact key i j hi h1
  have h4 : signedC4 p H (tailSet n s) = 0 := by
    unfold signedC4
    refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ =>
      Finset.sum_eq_zero fun l _ => ?_
    rw [if_neg]; rintro ⟨h1, _⟩; exact key i j hi h1
  have h5 : signedDia p H (tailSet n s) = 0 := by
    unfold signedDia
    refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ =>
      Finset.sum_eq_zero fun l _ => ?_
    rw [if_neg]; rintro ⟨h1, _⟩; exact key i j hi h1
  simp [fHs, h3, h4, h5]

/-! ### Bounds -/

lemma gaussCDF_mem (x : ℝ) : 0 ≤ gaussCDF x ∧ gaussCDF x ≤ 1 :=
  ⟨ProbabilityTheory.cdf_nonneg _ x, ProbabilityTheory.cdf_le_one _ x⟩

lemma prodPhi_mem {n : ℕ} (p : ℝ) (d : ℕ) (H : SimpleGraph (Fin n)) (s : ℕ)
    (W : Fin n → Fin n → ℝ) : 0 ≤ prodPhi p d H s W ∧ prodPhi p d H s W ≤ 1 := by
  have hf : ∀ i j : Fin n, 0 ≤ (if s ≤ i.val ∧ i < j then PhiS p d H s W i j else 1) ∧
      (if s ≤ i.val ∧ i < j then PhiS p d H s W i j else 1) ≤ 1 := by
    intro i j
    split_ifs
    · unfold PhiS; split_ifs <;> exact gaussCDF_mem _
    · exact ⟨zero_le_one, le_rfl⟩
  unfold prodPhi
  refine ⟨Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j _ => (hf i j).1,
    Finset.prod_le_one (fun i _ => Finset.prod_nonneg fun j _ => (hf i j).1)
      fun i _ => Finset.prod_le_one (fun j _ => (hf i j).1) fun j _ => (hf i j).2⟩

lemma abs_lam_le {n : ℕ} (p : ℝ) (H : SimpleGraph (Fin n)) (i j : Fin n) :
    |lam p H i j| ≤ |aCoef p / p| + |aCoef p / (1 - p)| := by
  unfold lam
  split_ifs
  · simp; positivity
  · have := abs_nonneg (aCoef p / (1 - p)); linarith
  · rw [abs_neg]; have := abs_nonneg (aCoef p / p); linarith

lemma abs_Zs_le {n : ℕ} (p : ℝ) (H : SimpleGraph (Fin n)) (d s : ℕ) (W : Fin n → Fin n → ℝ)
    (hW : projWn d s W) :
    |Zs p H s W| ≤ (n : ℝ) ^ 3 * ((|aCoef p / p| + |aCoef p / (1 - p)|) ^ 3 *
      (|zp p| + (|aCoef p / p| + |aCoef p / (1 - p)|)) * (10 * Real.sqrt (n * Real.log n) / d)) := by
  set L := |aCoef p / p| + |aCoef p / (1 - p)|
  set c0 := 10 * Real.sqrt (n * Real.log n) / d
  have hL : ∀ i j, |lam p H i j| ≤ L := fun i j => abs_lam_le p H i j
  have hL0 : 0 ≤ L := by positivity
  have hterm : ∀ i j r : Fin n, |(if s ≤ i.val ∧ i < j ∧ s ≤ r.val then
      lam p H i j * lam p H i r * lam p H j r * (zp p - lam p H i j) * ipUpTo s W i j else 0)|
      ≤ L ^ 3 * (|zp p| + L) * c0 := by
    intro i j r
    have hc0 : 0 ≤ c0 := by positivity
    split_ifs with h
    · rw [abs_mul, abs_mul, abs_mul, abs_mul]
      have h1 := hL i j; have h2 := hL i r; have h3 := hL j r
      have h4 : |zp p - lam p H i j| ≤ |zp p| + L := by
        calc _ ≤ |zp p| + |lam p H i j| := abs_sub _ _
          _ ≤ _ := by linarith
      have h5 : |ipUpTo s W i j| ≤ c0 := hW.2 i j (by omega) h.2.1
      have := mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) hL0) h3
        (abs_nonneg _) (by positivity)) h4 (abs_nonneg _) (by positivity)) h5 (abs_nonneg _)
        (by positivity)
      calc _ ≤ L * L * L * (|zp p| + L) * c0 := this
        _ = _ := by ring
    · simp; positivity
  unfold Zs
  calc _ ≤ ∑ i : Fin n, ∑ j : Fin n, ∑ r : Fin n, L ^ 3 * (|zp p| + L) * c0 := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ => hterm i j r)
    _ = _ := by simp [Finset.sum_const, Finset.card_univ]; ring

end RGGThreshold.RBI

open MeasureTheory

namespace RGGThreshold.RBI
open RGGThreshold

variable {α : Type*} [MeasurableSpace α] {n : ℕ}

/-- Entrywise measurability of a family of arrays. -/
def EntMeas (f : α → Fin n → Fin n → ℝ) : Prop := ∀ i k, Measurable fun a => f a i k

lemma measurable_gaussCDF : Measurable gaussCDF := (ProbabilityTheory.monotone_cdf _).measurable

lemma mprop_le {f g : α → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun a => f a ≤ g a :=
  measurableSet_setOfPred.mp (measurableSet_le hf hg)

lemma em_tW {f : α → Fin n → Fin n → ℝ} (hf : EntMeas f) : EntMeas (fun a => tW (f a)) := by
  intro i k
  have hprod : ∀ m : Fin n, Measurable fun a =>
      ∏ l : Fin n, (if l < m then Real.sqrt (1 - f a i l ^ 2) else 1) := by
    intro m
    refine Finset.measurable_prod _ fun l _ => ?_
    by_cases h : l < m
    · simp only [h, if_true]
      exact Real.continuous_sqrt.measurable.comp (((hf i l).pow_const 2).const_sub 1)
    · simp only [h, if_false]; exact measurable_const
  unfold tW
  by_cases h1 : k < i
  · simp only [h1, if_true]; exact (hf i k).mul (hprod k)
  · simp only [h1, if_false]
    by_cases h2 : k = i
    · subst h2; simp only [if_true]; exact hprod k
    · simp only [h2, if_false]; exact measurable_const

lemma m_ipUpTo {f : α → Fin n → Fin n → ℝ} (hf : EntMeas f) (s : ℕ) (i j : Fin n) :
    Measurable fun a => ipUpTo s (f a) i j := by
  unfold ipUpTo
  refine Finset.measurable_sum _ fun k _ => ?_
  by_cases h : k.val < s
  · simp only [h, if_true]; exact (hf i k).mul (hf j k)
  · simp only [h, if_false]; exact measurable_const

lemma m_PhiS {f : α → Fin n → Fin n → ℝ} (hf : EntMeas f) (p : ℝ) (d : ℕ) (H : SimpleGraph (Fin n))
    (s : ℕ) (i j : Fin n) : Measurable fun a => PhiS p d H s (f a) i j := by
  unfold PhiS
  by_cases h : H.Adj i j
  · simp only [h, if_true]
    exact measurable_gaussCDF.comp (measurable_const.add (measurable_const.mul (m_ipUpTo hf s i j)))
  · simp only [h, if_false]
    exact measurable_gaussCDF.comp (measurable_const.sub (measurable_const.mul (m_ipUpTo hf s i j)))

lemma m_prodPhi {f : α → Fin n → Fin n → ℝ} (hf : EntMeas f) (p : ℝ) (d : ℕ)
    (H : SimpleGraph (Fin n)) (s : ℕ) : Measurable fun a => prodPhi p d H s (f a) := by
  unfold prodPhi
  refine Finset.measurable_prod _ fun i _ => Finset.measurable_prod _ fun j _ => ?_
  by_cases h : s ≤ i.val ∧ i < j
  · simp only [h, and_self, if_true]; exact m_PhiS hf p d H s i j
  · simp only [h, if_false]; exact measurable_const

lemma m_Zs {f : α → Fin n → Fin n → ℝ} (hf : EntMeas f) (p : ℝ) (H : SimpleGraph (Fin n)) (s : ℕ) :
    Measurable fun a => Zs p H s (f a) := by
  unfold Zs
  refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
    Finset.measurable_sum _ fun r _ => ?_
  by_cases h : s ≤ i.val ∧ i < j ∧ s ≤ r.val
  · simp only [h, and_self, if_true]; exact measurable_const.mul (m_ipUpTo hf s i j)
  · simp only [h, if_false]; exact measurable_const

lemma m_truncW {f : α → Fin n → Fin n → ℝ} (hf : EntMeas f) (d s : ℕ) :
    Measurable fun a => truncW d s (f a) := by
  unfold truncW
  refine Measurable.forall fun i => Measurable.forall fun j => ?_
  exact measurable_const.imp (measurable_const.imp (mprop_le (hf i j).abs measurable_const))

lemma m_projWn {f : α → Fin n → Fin n → ℝ} (hf : EntMeas f) (d s : ℕ) :
    Measurable fun a => projWn d s (f a) := by
  unfold projWn
  refine Measurable.and (Measurable.forall fun i => ?_) (Measurable.forall fun i =>
    Measurable.forall fun j => ?_)
  · exact measurable_const.imp (mprop_le ((m_ipUpTo hf s i i).sub measurable_const).abs
      measurable_const)
  · exact measurable_const.imp (measurable_const.imp (mprop_le (m_ipUpTo hf s i j).abs
      measurable_const))

lemma m_adj {f : α → Fin n → Fin n → ℝ} (hf : EntMeas f) (τ : ℝ) (i j : Fin n) :
    Measurable fun a => (tGraph τ (f a)).Adj i j := by
  show Measurable fun a => i ≠ j ∧ τ ≤ ∑ k, tW (f a) i k * tW (f a) j k
  exact measurable_const.and (mprop_le measurable_const
    (Finset.measurable_sum _ fun k _ => (em_tW hf i k).mul (em_tW hf j k)))

/-! ### Locality -/

lemma tW_local {t t' : Fin n → Fin n → ℝ} {m : ℕ} (h : ∀ i k : Fin n, k.val ≤ m → t i k = t' i k)
    (i k : Fin n) (hk : k.val ≤ m) : tW t i k = tW t' i k := by
  have hprod : ∀ q : Fin n, q.val ≤ m →
      ∏ l : Fin n, (if l < q then Real.sqrt (1 - t i l ^ 2) else 1) =
      ∏ l : Fin n, (if l < q then Real.sqrt (1 - t' i l ^ 2) else 1) := by
    intro q hq
    refine Finset.prod_congr rfl fun l _ => ?_
    split_ifs with hl
    · have : l.val < q.val := hl
      rw [h i l (by omega)]
    · rfl
  unfold tW
  split_ifs with h1 h2
  · rw [h i k hk, hprod k hk]
  · subst h2; exact hprod k hk
  · rfl

lemma ipUpTo_local {W W' : Fin n → Fin n → ℝ} {s : ℕ}
    (h : ∀ i k : Fin n, k.val < s → W i k = W' i k) : ipUpTo s W = ipUpTo s W' := by
  funext i j
  unfold ipUpTo
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs with hk
  · rw [h i k hk, h j k hk]
  · rfl

/-! ### Transposition: `tLaw` is the column-product measure pushed by transposition -/

instance colLaw.instIsFiniteMeasure (d : ℕ) (k : Fin n) : IsFiniteMeasure (colLaw n d k) := by
  unfold colLaw; infer_instance

def tr (c : Fin n → Fin n → ℝ) : Fin n → Fin n → ℝ := fun i k => c k i

lemma measurable_tr : Measurable (tr (n := n)) := by
  refine measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun k => ?_
  exact (measurable_pi_apply i).comp (measurable_pi_apply k)

lemma tLaw_eq_map (d : ℕ) :
    tLaw n d = (Measure.pi fun k : Fin n => colLaw n d k).map tr := by
  unfold tLaw
  refine Measure.pi_eq_generateFrom
    (C := fun _ => Set.pi Set.univ '' Set.pi Set.univ fun _ => {s : Set ℝ | MeasurableSet s})
    (fun _ => generateFrom_pi) (fun _ => isPiSystem_pi) (fun i => ?_) ?_
  · exact { set := fun _ => Set.univ
            set_mem := fun _ => ⟨fun _ => Set.univ, by simp, Set.pi_univ _⟩
            finite := fun _ => measure_lt_top _ _
            spanning := Set.iUnion_const _ }
  · intro s hs
    choose g hg hgs using hs
    have hgm : ∀ i k, MeasurableSet (g i k) := fun i k => hg i k (Set.mem_univ _)
    have hpre : tr ⁻¹' Set.pi Set.univ s =
        Set.pi Set.univ (fun k : Fin n => Set.pi Set.univ fun i : Fin n => g i k) := by
      ext c
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, ← hgs, tr]
      exact forall_comm
    rw [Measure.map_apply measurable_tr (MeasurableSet.univ_pi fun i => (hgs i) ▸
      MeasurableSet.univ_pi fun k => hgm i k), hpre, Measure.pi_pi]
    simp only [colLaw, Measure.pi_pi, ← hgs]
    exact Finset.prod_comm

end RGGThreshold.RBI

open MeasureTheory
open scoped ENNReal

namespace RGGThreshold.RBI
open RGGThreshold
open Classical

variable {n : ℕ}

def Agree (τ : ℝ) (H : SimpleGraph (Fin n)) (s : ℕ) (t : Fin n → Fin n → ℝ) : Prop :=
  ∀ i j : Fin n, s ≤ i.val → s ≤ j.val → ((tGraph τ t).Adj i j ↔ H.Adj i j)

def Rest (d s : ℕ) (t : Fin n → Fin n → ℝ) : Prop :=
  ∀ s' : ℕ, s < s' → s' ≤ n → truncW d s' (tW t) ∧ projWn d s' (tW t)

def Gs (τ : ℝ) (H : SimpleGraph (Fin n)) (d : ℕ) (v : Fin n) (t : Fin n → Fin n → ℝ) : Prop :=
  (∀ i : Fin n, v < i → ((tGraph τ t).Adj v i ↔ H.Adj v i)) ∧
    truncW d (v.val + 1) (tW t) ∧ projWn d (v.val + 1) (tW t)

noncomputable def Fs (τ : ℝ) (H : SimpleGraph (Fin n)) (d s : ℕ) (t : Fin n → Fin n → ℝ) : ℝ≥0∞ :=
  if Agree τ H s t ∧ Rest d s t then 1 else 0

lemma split_iff (τ : ℝ) (H : SimpleGraph (Fin n)) (d : ℕ) (v : Fin n) (hv : v.val + 1 ≤ n)
    (t : Fin n → Fin n → ℝ) :
    (Agree τ H v.val t ∧ Rest d v.val t) ↔
      Gs τ H d v t ∧ (Agree τ H (v.val + 1) t ∧ Rest d (v.val + 1) t) := by
  constructor
  · rintro ⟨hA, hR⟩
    refine ⟨⟨fun i hi => hA v i le_rfl (Fin.lt_def.mp hi).le,
      (hR (v.val + 1) (by omega) hv).1, (hR (v.val + 1) (by omega) hv).2⟩,
      fun i j hi hj => hA i j (by omega) (by omega), fun s' h1 h2 => hR s' (by omega) h2⟩
  · rintro ⟨⟨hG, hT, hP⟩, hA, hR⟩
    refine ⟨fun i j hi hj => ?_, fun s' h1 h2 => ?_⟩
    · rcases Nat.eq_or_lt_of_le hi with h | h
      · have hiv : i = v := Fin.ext h.symm
        subst hiv
        rcases Nat.eq_or_lt_of_le hj with h' | h'
        · have : j = i := Fin.ext h'.symm
          subst this
          exact iff_of_false (SimpleGraph.irrefl _) (SimpleGraph.irrefl _)
        · exact hG j (Fin.lt_def.mpr h')
      · rcases Nat.eq_or_lt_of_le hj with h' | h'
        · have hjv : j = v := Fin.ext h'.symm
          subst hjv
          rw [SimpleGraph.adj_comm, SimpleGraph.adj_comm H]
          exact hG i (Fin.lt_def.mpr h)
        · exact hA i j h h'
    · rcases Nat.eq_or_lt_of_le (show v.val + 1 ≤ s' from h1) with h | h
      · subst h; exact ⟨hT, hP⟩
      · exact hR s' h h2

lemma Gs_local (τ : ℝ) (H : SimpleGraph (Fin n)) (d : ℕ) (v : Fin n) {t t' : Fin n → Fin n → ℝ}
    (h : ∀ i k : Fin n, k.val ≤ v.val → t i k = t' i k) : Gs τ H d v t ↔ Gs τ H d v t' := by
  have hW := tW_local h
  have hip : ipUpTo (v.val + 1) (tW t) = ipUpTo (v.val + 1) (tW t') :=
    ipUpTo_local fun i k hk => hW i k (by omega)
  have hadj : ∀ i : Fin n, (tGraph τ t).Adj v i ↔ (tGraph τ t').Adj v i := by
    intro i
    show (v ≠ i ∧ τ ≤ ∑ k, tW t v k * tW t i k) ↔ (v ≠ i ∧ τ ≤ ∑ k, tW t' v k * tW t' i k)
    have : ∑ k, tW t v k * tW t i k = ∑ k, tW t' v k * tW t' i k := by
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : k.val ≤ v.val
      · rw [hW v k hk, hW i k hk]
      · have h1 : ¬ k < v := fun h' => hk (Fin.lt_def.mp h').le
        have h2 : k ≠ v := fun h' => hk (h' ▸ le_rfl)
        simp [tW, h1, h2]
    rw [this]
  unfold Gs truncW projWn
  rw [hip]
  constructor
  · rintro ⟨hA, hT, hP⟩
    refine ⟨fun i hi => (hadj i).symm.trans (hA i hi), fun i j h1 h2 => ?_, hP⟩
    rw [← hW i j (by omega)]; exact hT i j h1 h2
  · rintro ⟨hA, hT, hP⟩
    refine ⟨fun i hi => (hadj i).trans (hA i hi), fun i j h1 h2 => ?_, hP⟩
    rw [hW i j (by omega)]; exact hT i j h1 h2

/-! ### Measurability -/

lemma em_tr : EntMeas (fun c : Fin n → Fin n → ℝ => tr c) :=
  fun i k => (measurable_pi_apply i).comp (measurable_pi_apply k)

lemma em_id : EntMeas (fun t : Fin n → Fin n → ℝ => t) :=
  fun i k => (measurable_pi_apply k).comp (measurable_pi_apply i)

lemma m_AR {α : Type*} [MeasurableSpace α] {f : α → Fin n → Fin n → ℝ} (hf : EntMeas f)
    (τ : ℝ) (H : SimpleGraph (Fin n)) (d s : ℕ) :
    Measurable fun a => Agree τ H s (f a) ∧ Rest d s (f a) := by
  refine Measurable.and (Measurable.forall fun i => Measurable.forall fun j => ?_)
    (Measurable.forall fun s' => ?_)
  · exact measurable_const.imp (measurable_const.imp ((m_adj hf τ i j).iff measurable_const))
  · exact measurable_const.imp (measurable_const.imp
      ((m_truncW (em_tW hf) d s').and (m_projWn (em_tW hf) d s')))

lemma m_Fs (τ : ℝ) (H : SimpleGraph (Fin n)) (d s : ℕ) :
    Measurable fun c : Fin n → Fin n → ℝ => Fs τ H d s (tr c) :=
  Measurable.ite (measurableSet_setOfPred.mpr (m_AR em_tr τ H d s)) measurable_const
    measurable_const

lemma em_colUpd (t : Fin n → Fin n → ℝ) (v : Fin n) :
    EntMeas (fun u : Fin n → ℝ => colUpd t v u) := by
  intro i k
  by_cases h : k = v
  · simp only [colUpd, h, if_true]; exact measurable_pi_apply i
  · simp only [colUpd, h, if_false]; exact measurable_const

lemma tr_update (c : Fin n → Fin n → ℝ) (v : Fin n) (u : Fin n → ℝ) :
    tr (Function.update c v u) = colUpd (tr c) v u := by
  funext i k
  by_cases h : k = v
  · subst h; simp [tr, colUpd]
  · simp [tr, colUpd, h]

/-! ### The induction -/

/-- The column sets `{k | s ≤ k}`. -/
def Scol (n s : ℕ) : Finset (Fin n) := Finset.univ.filter fun k => s ≤ k.val

noncomputable def Bnd (p : ℝ) (d : ℕ) (H : SimpleGraph (Fin n)) (E : ℝ) (s : ℕ)
    (t : Fin n → Fin n → ℝ) : ℝ :=
  prodPhi p d H s (tW t) * Real.exp (Zs p H s (tW t) + fHs d p H s + ((n : ℝ) - s) * E)

def IC (τ : ℝ) (H : SimpleGraph (Fin n)) (p : ℝ) (d : ℕ) (E : ℝ) (s : ℕ) : Prop :=
  ∀ c : Fin n → Fin n → ℝ, projWn d s (tW (tr c)) →
    (∫⋯∫⁻_(Scol n s), (fun c => Fs τ H d s (tr c)) ∂(fun k => colLaw n d k)) c ≤
      ENNReal.ofReal (Bnd p d H E s (tr c))

lemma IC_base (τ : ℝ) (H : SimpleGraph (Fin n)) (p : ℝ) (d : ℕ) (E : ℝ) (hE : 0 ≤ E)
    (hn : 1 ≤ n) : IC τ H p d E (n - 1) := by
  intro c _
  have hmass : ∀ k : Fin n, k ∈ Scol n (n - 1) → colLaw n d k Set.univ = 1 := by
    intro k hk
    simp only [Scol, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    unfold colLaw
    rw [Measure.pi_univ]
    refine Finset.prod_eq_one fun i _ => ?_
    have : ¬ k < i := by
      intro h; have := Fin.lt_def.mp h; have := i.isLt; omega
    simp [tComp, this]
  calc (∫⋯∫⁻_(Scol n (n - 1)), (fun c => Fs τ H d (n - 1) (tr c)) ∂(fun k => colLaw n d k)) c
      ≤ (∫⋯∫⁻_(Scol n (n - 1)), (fun _ => (1 : ℝ≥0∞)) ∂(fun k => colLaw n d k)) c :=
        lmarginal_mono (fun x => by unfold Fs; split_ifs <;> simp) c
    _ = 1 := by
        simp only [lmarginal, lintegral_const, one_mul, Measure.pi_univ]
        exact Finset.prod_eq_one fun k _ => hmass k.1 k.2
    _ ≤ _ := by
        rw [Bnd, prodPhi_top p d H (n - 1) (by omega), Zs_top p H (n - 1) (by omega),
          fHs_top d p H (n - 1) (by omega), one_mul, zero_add, zero_add]
        apply ENNReal.one_le_ofReal.mpr
        apply Real.one_le_exp
        apply mul_nonneg _ hE
        have : ((n - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
        linarith

end RGGThreshold.RBI

open MeasureTheory
open scoped ENNReal

namespace RGGThreshold.RBI
open RGGThreshold
open Classical

variable {n : ℕ}

lemma IC_step (τ : ℝ) (H : SimpleGraph (Fin n)) (p : ℝ) (d : ℕ) (E : ℝ)
    (hOS : ∀ v : Fin n, v.val + 1 < n → ∀ t : Fin n → Fin n → ℝ, projWn d v.val (tW t) →
      ∫ u, (if (∀ i : Fin n, v < i → ((tGraph τ (colUpd t v u)).Adj v i ↔ H.Adj v i)) ∧
          truncW d (v.val + 1) (tW (colUpd t v u)) ∧ projWn d (v.val + 1) (tW (colUpd t v u))
        then prodPhi p d H (v.val + 1) (tW (colUpd t v u)) *
          Real.exp (Zs p H (v.val + 1) (tW (colUpd t v u)))
        else 0) ∂(colLaw n d v) ≤
      prodPhi p d H v.val (tW t) * Real.exp (Zs p H v.val (tW t) +
        (fHs d p H v.val - fHs d p H (v.val + 1)) + E))
    (v : Fin n) (hv : v.val + 1 < n) (ih : IC τ H p d E (v.val + 1)) : IC τ H p d E v.val := by
  intro c hc
  set t := tr c with ht
  have hS : Scol n v.val = insert v (Scol n (v.val + 1)) := by
    ext k; simp only [Scol, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.ext_iff]; omega
  have hnot : v ∉ Scol n (v.val + 1) := by simp [Scol]
  rw [hS, lmarginal_insert _ (m_Fs τ H d v.val) hnot]
  set g : (Fin n → ℝ) → ℝ := fun u =>
    if (∀ i : Fin n, v < i → ((tGraph τ (colUpd t v u)).Adj v i ↔ H.Adj v i)) ∧
        truncW d (v.val + 1) (tW (colUpd t v u)) ∧ projWn d (v.val + 1) (tW (colUpd t v u))
      then prodPhi p d H (v.val + 1) (tW (colUpd t v u)) *
        Real.exp (Zs p H (v.val + 1) (tW (colUpd t v u)))
      else 0 with hg
  set Ex := Real.exp (fHs d p H (v.val + 1) + ((n : ℝ) - ((v.val + 1 : ℕ) : ℝ)) * E) with hEx
  have hg0 : ∀ u, 0 ≤ g u := by
    intro u; simp only [hg]; split_ifs
    · exact mul_nonneg (prodPhi_mem _ _ _ _ _).1 (Real.exp_pos _).le
    · exact le_rfl
  have hf := em_colUpd t v
  have hgm : Measurable g := by
    refine Measurable.ite (measurableSet_setOfPred.mpr ?_) ?_ measurable_const
    · exact (Measurable.forall fun i => measurable_const.imp ((m_adj hf τ v i).iff
        measurable_const)).and ((m_truncW (em_tW hf) _ _).and (m_projWn (em_tW hf) _ _))
    · exact (m_prodPhi (em_tW hf) p d H _).mul (m_Zs (em_tW hf) p H _).exp
  set L := |aCoef p / p| + |aCoef p / (1 - p)|
  set M0 := (n : ℝ) ^ 3 * (L ^ 3 * (|zp p| + L) * (10 * Real.sqrt (n * Real.log n) / d))
  have hgi : Integrable g (colLaw n d v) := by
    refine Integrable.mono' (integrable_const (Real.exp M0)) hgm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun u => ?_)
    simp only [hg]
    split_ifs with hcond
    · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (prodPhi_mem _ _ _ _ _).1
        (Real.exp_pos _).le)]
      have h1 := (prodPhi_mem p d H (v.val + 1) (tW (colUpd t v u))).2
      have h2 : Zs p H (v.val + 1) (tW (colUpd t v u)) ≤ M0 :=
        (le_abs_self _).trans (abs_Zs_le p H d _ _ hcond.2.2)
      calc _ ≤ 1 * Real.exp M0 := mul_le_mul h1 (Real.exp_le_exp.mpr h2) (Real.exp_pos _).le
            zero_le_one
        _ = _ := one_mul _
    · simp only [norm_zero]; exact (Real.exp_pos _).le
  have hpt : ∀ u, (∫⋯∫⁻_(Scol n (v.val + 1)), (fun c => Fs τ H d v.val (tr c))
      ∂(fun k => colLaw n d k)) (Function.update c v u) ≤
      ENNReal.ofReal (g u) * ENNReal.ofReal Ex := by
    intro u
    set c' := Function.update c v u with hc'
    have htc' : tr c' = colUpd t v u := tr_update c v u
    have hfac : (∫⋯∫⁻_(Scol n (v.val + 1)), (fun c => Fs τ H d v.val (tr c))
        ∂(fun k => colLaw n d k)) c' = (if Gs τ H d v (tr c') then 1 else 0) *
        (∫⋯∫⁻_(Scol n (v.val + 1)), (fun c => Fs τ H d (v.val + 1) (tr c))
          ∂(fun k => colLaw n d k)) c' := by
      unfold lmarginal
      rw [← lintegral_const_mul' _ _ (by split_ifs <;> simp)]
      refine lintegral_congr fun y => ?_
      set T := tr (Function.updateFinset c' (Scol n (v.val + 1)) y) with hT
      have hloc : Gs τ H d v T ↔ Gs τ H d v (tr c') := by
        apply Gs_local
        intro i k hk
        have : k ∉ Scol n (v.val + 1) := by simp [Scol]; omega
        simp [hT, tr, Function.updateFinset, this]
      have hiff := split_iff τ H d v (by omega) T
      simp only [Fs]
      by_cases hG : Gs τ H d v (tr c')
      · by_cases hB : Agree τ H (v.val + 1) T ∧ Rest d (v.val + 1) T
        · rw [if_pos (hiff.mpr ⟨hloc.mpr hG, hB⟩), if_pos hG, if_pos hB, one_mul]
        · rw [if_neg (fun h => hB (hiff.mp h).2), if_pos hG, if_neg hB, one_mul]
      · rw [if_neg (fun h => hG (hloc.mp (hiff.mp h).1)), if_neg hG, zero_mul]
    rw [hfac]
    by_cases hG : Gs τ H d v (tr c')
    · rw [if_pos hG, one_mul]
      refine (ih c' hG.2.2).trans (le_of_eq ?_)
      rw [← ENNReal.ofReal_mul (hg0 u)]
      congr 1
      have hG' : Gs τ H d v (colUpd t v u) := htc' ▸ hG
      simp only [Gs] at hG'
      simp only [hg]
      rw [if_pos hG', htc']
      unfold Bnd
      rw [hEx, mul_assoc, ← Real.exp_add]
      congr 2
      ring
    · rw [if_neg hG, zero_mul]; exact zero_le
  have hW0 : 0 ≤ prodPhi p d H v.val (tW t) * Real.exp (Zs p H v.val (tW t) +
      (fHs d p H v.val - fHs d p H (v.val + 1)) + E) :=
    mul_nonneg (prodPhi_mem _ _ _ _ _).1 (Real.exp_pos _).le
  calc _ ≤ ∫⁻ u, ENNReal.ofReal (g u) * ENNReal.ofReal Ex ∂(colLaw n d v) := lintegral_mono hpt
    _ = (∫⁻ u, ENNReal.ofReal (g u) ∂(colLaw n d v)) * ENNReal.ofReal Ex :=
        lintegral_mul_const _ hgm.ennreal_ofReal
    _ = ENNReal.ofReal (∫ u, g u ∂(colLaw n d v)) * ENNReal.ofReal Ex := by
        rw [ofReal_integral_eq_lintegral_ofReal hgi (Filter.Eventually.of_forall hg0)]
    _ ≤ ENNReal.ofReal (prodPhi p d H v.val (tW t) * Real.exp (Zs p H v.val (tW t) +
          (fHs d p H v.val - fHs d p H (v.val + 1)) + E)) * ENNReal.ofReal Ex := by
        gcongr
        exact hOS v hv t hc
    _ = ENNReal.ofReal (Bnd p d H E v.val t) := by
        rw [← ENNReal.ofReal_mul hW0]
        congr 1
        unfold Bnd
        rw [hEx, mul_assoc, ← Real.exp_add]
        congr 2
        push_cast
        ring

lemma IC_all (τ : ℝ) (H : SimpleGraph (Fin n)) (p : ℝ) (d : ℕ) (E : ℝ) (hE : 0 ≤ E)
    (hn : 1 ≤ n)
    (hOS : ∀ v : Fin n, v.val + 1 < n → ∀ t : Fin n → Fin n → ℝ, projWn d v.val (tW t) →
      ∫ u, (if (∀ i : Fin n, v < i → ((tGraph τ (colUpd t v u)).Adj v i ↔ H.Adj v i)) ∧
          truncW d (v.val + 1) (tW (colUpd t v u)) ∧ projWn d (v.val + 1) (tW (colUpd t v u))
        then prodPhi p d H (v.val + 1) (tW (colUpd t v u)) *
          Real.exp (Zs p H (v.val + 1) (tW (colUpd t v u)))
        else 0) ∂(colLaw n d v) ≤
      prodPhi p d H v.val (tW t) * Real.exp (Zs p H v.val (tW t) +
        (fHs d p H v.val - fHs d p H (v.val + 1)) + E)) :
    ∀ m, m ≤ n - 1 → IC τ H p d E (n - 1 - m) := by
  intro m
  induction m with
  | zero => intro _; simpa using IC_base τ H p d E hE hn
  | succ m ih =>
    intro hm
    have hv : n - 1 - (m + 1) < n := by omega
    have e : n - 1 - (m + 1) + 1 = n - 1 - m := by omega
    have ih' : IC τ H p d E (n - 1 - (m + 1) + 1) := by rw [e]; exact ih (by omega)
    exact IC_step τ H p d E hOS ⟨n - 1 - (m + 1), hv⟩ (by simp only; omega) ih'

lemma Rerr_nonneg (n d : ℕ) {p : ℝ} (hp : 0 ≤ p) : 0 ≤ Rerr n d p := by
  unfold Rerr
  have := Real.rpow_nonneg hp (1 / 2 : ℝ)
  positivity

theorem main_estn : ∀ K : ℝ, 0 < K → ∃ (C : ℝ) (B : ℕ) (N : ℕ), 0 < C ∧
    ∀ n : ℕ, N ≤ n → ∀ p : ℝ, (n : ℝ) ^ (-(1 / 5 : ℝ)) * Real.log n ^ B ≤ p → p ≤ 1 / 3 →
    ∀ d : ℕ, C * (n : ℝ) ^ 2 * p * Real.log n ^ B ≤ d → (n : ℝ) ^ (12 / 5 : ℝ) ≤ d →
    (n : ℝ) ^ 3 * p ^ 3 ≤ d →
    ∀ τ : ℝ, (sphMarg d).real (Set.Ici τ) = p →
    ∀ H : SimpleGraph (Fin n), InEw K n p H →
    (tLaw n d).real {t | tGraph τ t = H ∧ t ∈ eventFn n d} ≤
      RGGDetect.erWeight p H * Real.exp (fH d p H + C * Real.log n ^ B * n * Rerr n d p) := by
  intro K hK
  obtain ⟨C, B, N, hC, hOS⟩ := rb_onestep K hK
  refine ⟨C, B, max N 3, hC, ?_⟩
  intro n hn p hp hp3 d hd1 hd2 hd3 τ hτ H hH
  have hN : N ≤ n := le_trans (le_max_left _ _) hn
  have hn3 : 3 ≤ n := le_trans (le_max_right _ _) hn
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hp0 : 0 < p := lt_of_lt_of_le
    (mul_pos (Real.rpow_pos_of_pos (by positivity) _) (pow_pos hlog B)) hp
  have hp1 : p < 1 := by linarith
  set E := C * Real.log n ^ B * Rerr n d p with hEdef
  have hE : 0 ≤ E := mul_nonneg (mul_nonneg hC.le (pow_nonneg hlog.le _)) (Rerr_nonneg n d hp0.le)
  have hIC0 : IC τ H p d E 0 := by
    have := IC_all τ H p d E hE (by omega)
      (fun v hv t ht => hOS n hN p hp hp3 d hd1 hd2 hd3 τ hτ H hH v hv t ht) (n - 1) le_rfl
    simpa using this
  have hproj0 : projWn d 0 (tW (tr (0 : Fin n → Fin n → ℝ))) :=
    ⟨fun i _ => by simp [ipUpTo_zero]; positivity,
     fun i j _ _ => by simp [ipUpTo_zero]; positivity⟩
  have h0 := hIC0 0 hproj0
  have hS0 : Scol n 0 = Finset.univ := by ext k; simp [Scol]
  rw [hS0, lmarginal_univ] at h0
  have hFs0 : Measurable fun t : Fin n → Fin n → ℝ => Fs τ H d 0 t :=
    Measurable.ite (measurableSet_setOfPred.mpr (m_AR em_id τ H d 0)) measurable_const
      measurable_const
  have hmap : ∫⁻ x, Fs τ H d 0 (tr x) ∂(Measure.pi fun k => colLaw n d k) =
      ∫⁻ t, Fs τ H d 0 t ∂(tLaw n d) := by
    rw [tLaw_eq_map, lintegral_map hFs0 measurable_tr]
  rw [hmap] at h0
  set S := {t : Fin n → Fin n → ℝ | tGraph τ t = H ∧ t ∈ eventFn n d} with hSdef
  have hAR : ∀ t, (Agree τ H 0 t ∧ Rest d 0 t) ↔ t ∈ S := by
    intro t
    constructor
    · rintro ⟨hA, hR⟩
      refine ⟨?_, fun s h1 h2 => hR s h1 h2⟩
      ext i j; exact hA i j (Nat.zero_le _) (Nat.zero_le _)
    · rintro ⟨hA, hR⟩
      exact ⟨fun i j _ _ => by rw [hA], fun s h1 h2 => hR s h1 h2⟩
  have hSm : MeasurableSet S := by
    have : S = {t | Agree τ H 0 t ∧ Rest d 0 t} := by ext t; exact (hAR t).symm
    rw [this]; exact measurableSet_setOfPred.mpr (m_AR em_id τ H d 0)
  have hind : (fun t => Fs τ H d 0 t) = S.indicator 1 := by
    funext t
    by_cases h : t ∈ S
    · simp [Fs, Set.indicator_of_mem h, (hAR t).mpr h]
    · have h' : ¬ (Agree τ H 0 t ∧ Rest d 0 t) := fun h' => h ((hAR t).mp h')
      simp only [Fs, Set.indicator_of_notMem h, if_neg h']
  rw [hind, lintegral_indicator_one hSm] at h0
  rw [measureReal_def]
  refine (ENNReal.toReal_le_of_le_ofReal (mul_nonneg (prodPhi_mem _ _ _ _ _).1
    (Real.exp_pos _).le) h0).trans (le_of_eq ?_)
  rw [prodPhi_zero hp0 hp1, Zs_zero, fHs_zero]
  congr 2
  rw [hEdef]; push_cast; ring

end RGGThreshold.RBI

open MeasureTheory in
open RGGThreshold in
theorem solution : ∀ K : ℝ, 0 < K → ∃ (C : ℝ) (B : ℕ) (N : ℕ), 0 < C ∧
    ∀ n : ℕ, N ≤ n → ∀ p : ℝ, (n : ℝ) ^ (-(1 / 5 : ℝ)) * Real.log n ^ B ≤ p → p ≤ 1 / 3 →
    ∀ d : ℕ, C * (n : ℝ) ^ 2 * p * Real.log n ^ B ≤ d → (n : ℝ) ^ (12 / 5 : ℝ) ≤ d → (n : ℝ) ^ 3 * p ^ 3 ≤ d →
    ∀ τ : ℝ, (sphMarg d).real (Set.Ici τ) = p →
    ∀ H : SimpleGraph (Fin n), InEw K n p H →
    (tLaw n d).real {t | tGraph τ t = H ∧ t ∈ eventFn n d} ≤
      RGGDetect.erWeight p H * Real.exp (fH d p H + C * Real.log n ^ B * n * Rerr n d p) :=
  RGGThreshold.RBI.main_estn
