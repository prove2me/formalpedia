-- Prove2me | solution 1 for SecondBestMatch.lemma_C_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:47:04.795224+00:00
-- url     : https://prove2.me/submissions/21e0cd1f-5890-47a2-83d4-2708eb57559e

import Mathlib
import Definitions.hex_67.hex_7c.Def_MatchingGFT_TightE_Market
import Definitions.hex_1c.hex_7d.Def_SecondBestMatch_IsUnitMarket
import Definitions.hex_be.hex_09.Def_SecondBestMatch_IsSBFeasible
import Definitions.hex_f9.hex_d2.Def_SecondBestMatch_ordGFT
import Definitions.hex_9a.hex_84.Def_SecondBestMatch_roundedMarket
import Definitions.hex_37.hex_b1.Def_SecondBestMatch_IsExAnteWBB
import Theorems.hex_c7.hex_43.Thm_SecondBestMatch_lemma_2_3

open MeasureTheory Set Filter Topology

namespace SecondBestMatch.C2Aux

theorem ae_ne_pt (b : ℝ) : ∀ᵐ z ∂(volume : Measure ℝ), z ≠ b := by
  rw [ae_iff]
  have : {a : ℝ | ¬a ≠ b} = {b} := by ext; simp
  rw [this]; exact measure_singleton b

theorem integral_cell_Ico {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (h : ∀ z, a ≤ z → z < b → f z = c) : ∫ z in a..b, f z = (b - a) * c := by
  rw [intervalIntegral.integral_congr_ae (g := fun _ => c)]
  · simp
  · filter_upwards [ae_ne_pt b] with z hz hzI
    rw [uIoc_of_le hab] at hzI
    exact h z hzI.1.le (lt_of_le_of_ne hzI.2 hz)

theorem integral_cell_Ioc {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (h : ∀ z, a < z → z ≤ b → f z = c) : ∫ z in a..b, f z = (b - a) * c := by
  rw [intervalIntegral.integral_congr_ae (g := fun _ => c)]
  · simp
  · refine ae_of_all _ (fun z hzI => ?_)
    rw [uIoc_of_le hab] at hzI
    exact h z hzI.1 hzI.2

theorem buyer_grid (δ : ℝ) (N : ℕ) (x U xm : ℝ → ℝ)
    (hint : ∀ a b, IntervalIntegrable xm volume a b)
    (hδ : 0 < δ)
    (hxm : ∀ k : ℕ, k < N → ∀ z, (k : ℝ) * δ ≤ z → z < ((k : ℝ) + 1) * δ → xm z = x ((k : ℝ) * δ))
    (hU0 : 0 ≤ U 0)
    (hstep : ∀ k : ℕ, k < N → U ((k : ℝ) * δ) + δ * x ((k : ℝ) * δ) ≤ U (((k : ℝ) + 1) * δ)) :
    ∀ k : ℕ, k ≤ N → ∫ z in (0 : ℝ)..((k : ℝ) * δ), xm z ≤ U ((k : ℝ) * δ) := by
  intro k
  induction k with
  | zero => intro _; simpa using hU0
  | succ k ih =>
    intro hk
    have hk' : k < N := hk
    have h1 := ih hk'.le
    have hcell : ∫ z in ((k : ℝ) * δ)..(((k : ℝ) + 1) * δ), xm z = δ * x ((k : ℝ) * δ) := by
      rw [integral_cell_Ico (c := x ((k : ℝ) * δ)) (by nlinarith) (hxm k hk')]; ring
    push_cast
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 ((k : ℝ) * δ)) (hint _ _), hcell]
    have := hstep k hk'
    linarith

theorem seller_grid (δ : ℝ) (N : ℕ) (y U ym : ℝ → ℝ)
    (hint : ∀ a b, IntervalIntegrable ym volume a b)
    (hδ : 0 < δ) (hN : (N : ℝ) * δ = 1)
    (hym : ∀ k : ℕ, k < N → ∀ z, (k : ℝ) * δ < z → z ≤ ((k : ℝ) + 1) * δ → ym z = y (((k : ℝ) + 1) * δ))
    (hU1 : 0 ≤ U 1)
    (hstep : ∀ k : ℕ, k < N → U (((k : ℝ) + 1) * δ) + δ * y (((k : ℝ) + 1) * δ) ≤ U ((k : ℝ) * δ)) :
    ∀ k : ℕ, k ≤ N → ∫ z in ((k : ℝ) * δ)..1, ym z ≤ U ((k : ℝ) * δ) := by
  suffices H : ∀ j k : ℕ, k + j = N → ∫ z in ((k : ℝ) * δ)..1, ym z ≤ U ((k : ℝ) * δ) by
    intro k hk; exact H (N - k) k (by omega)
  intro j
  induction j with
  | zero =>
    intro k hk
    have : (k : ℝ) * δ = 1 := by rw [← hN]; congr 1; exact_mod_cast (by omega : k = N)
    rw [this]; simpa using hU1
  | succ j ih =>
    intro k hk
    have hk' : k < N := by omega
    have h1 := ih (k + 1) (by omega)
    push_cast at h1
    have hcell : ∫ z in ((k : ℝ) * δ)..(((k : ℝ) + 1) * δ), ym z = δ * y (((k : ℝ) + 1) * δ) := by
      rw [integral_cell_Ioc (c := y (((k : ℝ) + 1) * δ)) (by nlinarith) (hym k hk')]; ring
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint _ (((k : ℝ) + 1) * δ)) (hint _ _), hcell]
    have := hstep k hk'
    linarith

theorem mono_potential {xm : ℝ → ℝ} (hmono : Monotone xm) (v z : ℝ) :
    (∫ w in (0 : ℝ)..z, xm w) + (v - z) * xm z ≤ ∫ w in (0 : ℝ)..v, xm w := by
  have hI : ∀ a b, IntervalIntegrable xm volume a b := fun a b => hmono.intervalIntegrable
  have h := intervalIntegral.integral_interval_sub_left (hI 0 v) (hI 0 z)
  rcases le_or_gt z v with hzv | hvz
  · have : ∫ w in z..v, (fun _ => xm z) w ≤ ∫ w in z..v, xm w :=
      intervalIntegral.integral_mono_on hzv intervalIntegrable_const (hI z v)
        (fun w hw => hmono hw.1)
    simp at this
    linarith
  · have : ∫ w in v..z, xm w ≤ ∫ w in v..z, (fun _ => xm z) w :=
      intervalIntegral.integral_mono_on hvz.le (hI v z) intervalIntegrable_const
        (fun w hw => hmono hw.2)
    simp at this
    rw [intervalIntegral.integral_symm v z] at h
    linarith

theorem anti_potential {ym : ℝ → ℝ} (hanti : Antitone ym) (c w : ℝ) :
    (∫ u in w..(1 : ℝ), ym u) + (w - c) * ym w ≤ ∫ u in c..(1 : ℝ), ym u := by
  have hI : ∀ a b, IntervalIntegrable ym volume a b := fun a b => hanti.intervalIntegrable
  have h := intervalIntegral.integral_add_adjacent_intervals (hI c w) (hI w 1)
  rcases le_or_gt c w with hcw | hwc
  · have : ∫ u in c..w, (fun _ => ym w) u ≤ ∫ u in c..w, ym u :=
      intervalIntegral.integral_mono_on hcw intervalIntegrable_const (hI c w)
        (fun u hu => hanti hu.2)
    simp at this
    linarith
  · have : ∫ u in w..c, ym u ≤ ∫ u in w..c, (fun _ => ym w) u :=
      intervalIntegral.integral_mono_on hwc.le (hI w c) intervalIntegrable_const
        (fun u hu => hanti hu.1)
    simp at this
    rw [intervalIntegral.integral_symm w c] at h
    linarith

end SecondBestMatch.C2Aux

open MeasureTheory Set Filter Topology MatchingGFT.TightE

namespace SecondBestMatch.C2Aux

noncomputable def dl (n : ℕ) : ℝ := (2 : ℝ) ^ (-(n : ℤ))
noncomputable def rd (n : ℕ) (v : ℝ) : ℝ := (2 : ℝ) ^ (-(n : ℤ)) * (⌊v / (2 : ℝ) ^ (-(n : ℤ))⌋ : ℝ)
noncomputable def ru (n : ℕ) (c : ℝ) : ℝ :=
  min 1 ((2 : ℝ) ^ (-(n : ℤ)) * (⌈c / (2 : ℝ) ^ (-(n : ℤ))⌉ : ℝ))

theorem dl_pos (n : ℕ) : 0 < dl n := by unfold dl; positivity

theorem N_dl (n : ℕ) : ((2 ^ n : ℕ) : ℝ) * dl n = 1 := by
  unfold dl; rw [zpow_neg, zpow_natCast]; push_cast; field_simp

theorem div_dl_le (n : ℕ) {v : ℝ} (hv : v ≤ 1) : v / dl n ≤ ((2 ^ n : ℕ) : ℝ) := by
  rw [div_le_iff₀ (dl_pos n), N_dl]; exact hv

theorem rd_eq (n : ℕ) (v : ℝ) : rd n v = dl n * (⌊v / dl n⌋ : ℝ) := rfl
theorem ru_eq (n : ℕ) (c : ℝ) : ru n c = min 1 (dl n * (⌈c / dl n⌉ : ℝ)) := rfl

theorem rd_mono (n : ℕ) : Monotone (rd n) := by
  intro a b hab; rw [rd_eq, rd_eq]
  have := dl_pos n
  gcongr

theorem ru_mono (n : ℕ) : Monotone (ru n) := by
  intro a b hab; rw [ru_eq, ru_eq]
  have := dl_pos n
  gcongr

theorem rd_props (n : ℕ) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    rd n v ∈ Icc (0 : ℝ) 1 ∧ rd n v ≤ v ∧ v < rd n v + dl n ∧
      ∃ k : ℕ, k ≤ 2 ^ n ∧ rd n v = (k : ℝ) * dl n := by
  have hd := dl_pos n
  have h0 : 0 ≤ v / dl n := div_nonneg hv.1 hd.le
  have hfl0 : (0 : ℤ) ≤ ⌊v / dl n⌋ := Int.floor_nonneg.2 h0
  have hle : (⌊v / dl n⌋ : ℝ) ≤ v / dl n := Int.floor_le _
  have hlt : v / dl n < (⌊v / dl n⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have e1 : dl n * (v / dl n) = v := by field_simp
  have hrdle : rd n v ≤ v := by
    rw [rd_eq]; calc dl n * (⌊v / dl n⌋ : ℝ) ≤ dl n * (v / dl n) := by gcongr
      _ = v := e1
  refine ⟨⟨?_, hrdle.trans hv.2⟩, hrdle, ?_, ?_⟩
  · rw [rd_eq]; have : (0 : ℝ) ≤ (⌊v / dl n⌋ : ℝ) := by exact_mod_cast hfl0
    positivity
  · rw [rd_eq]; calc v = dl n * (v / dl n) := e1.symm
      _ < dl n * ((⌊v / dl n⌋ : ℝ) + 1) := by gcongr
      _ = _ := by ring
  · refine ⟨(⌊v / dl n⌋).toNat, ?_, ?_⟩
    · have h2 : (⌊v / dl n⌋ : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := hle.trans (div_dl_le n hv.2)
      have h3 : ⌊v / dl n⌋ ≤ ((2 ^ n : ℕ) : ℤ) := by exact_mod_cast h2
      omega
    · rw [rd_eq, mul_comm]; congr 1
      have : ((⌊v / dl n⌋).toNat : ℤ) = ⌊v / dl n⌋ := Int.toNat_of_nonneg hfl0
      exact_mod_cast this.symm

theorem rd_const (n : ℕ) {v w : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) (hw1 : rd n v ≤ w) (hw2 : w ≤ v) :
    rd n w = rd n v := by
  have hd := dl_pos n
  rw [rd_eq, rd_eq]; congr 2
  apply le_antisymm
  · exact Int.floor_mono (div_le_div_of_nonneg_right hw2 hd.le)
  · apply Int.le_floor.2
    rw [le_div_iff₀ hd, mul_comm]; rw [rd_eq] at hw1; exact hw1

theorem rd_cell (n : ℕ) (k : ℕ) {z : ℝ} (h1 : (k : ℝ) * dl n ≤ z) (h2 : z < ((k : ℝ) + 1) * dl n) :
    rd n z = (k : ℝ) * dl n := by
  have hd := dl_pos n
  rw [rd_eq, mul_comm]; congr 1
  have : ⌊z / dl n⌋ = (k : ℤ) := by
    rw [Int.floor_eq_iff]; push_cast
    constructor
    · rw [le_div_iff₀ hd]; exact h1
    · rw [div_lt_iff₀ hd]; exact h2
  rw [this]; norm_cast

theorem ru_props (n : ℕ) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    ru n c ∈ Icc (0 : ℝ) 1 ∧ c ≤ ru n c ∧ ru n c = dl n * (⌈c / dl n⌉ : ℝ) ∧
      ∃ k : ℕ, k ≤ 2 ^ n ∧ ru n c = (k : ℝ) * dl n := by
  have hd := dl_pos n
  have h0 : 0 ≤ c / dl n := div_nonneg hc.1 hd.le
  have hcl0 : (0 : ℤ) ≤ ⌈c / dl n⌉ := Int.ceil_nonneg h0
  have hge : c / dl n ≤ (⌈c / dl n⌉ : ℝ) := Int.le_ceil _
  have hceN : ⌈c / dl n⌉ ≤ ((2 ^ n : ℕ) : ℤ) := by
    apply Int.ceil_le.2; push_cast; exact_mod_cast div_dl_le n hc.2
  have hle1 : dl n * (⌈c / dl n⌉ : ℝ) ≤ 1 := by
    rw [← N_dl n, mul_comm (((2 ^ n : ℕ) : ℝ))]; gcongr; exact_mod_cast hceN
  have hval : ru n c = dl n * (⌈c / dl n⌉ : ℝ) := by rw [ru_eq]; exact min_eq_right hle1
  have e1 : dl n * (c / dl n) = c := by field_simp
  refine ⟨⟨?_, ?_⟩, ?_, hval, ?_⟩
  · rw [hval]; have : (0 : ℝ) ≤ (⌈c / dl n⌉ : ℝ) := by exact_mod_cast hcl0
    positivity
  · rw [hval]; exact hle1
  · rw [hval]; calc c = dl n * (c / dl n) := e1.symm
      _ ≤ _ := by gcongr
  · refine ⟨(⌈c / dl n⌉).toNat, by omega, ?_⟩
    rw [hval, mul_comm]; congr 1
    have : ((⌈c / dl n⌉).toNat : ℤ) = ⌈c / dl n⌉ := Int.toNat_of_nonneg hcl0
    exact_mod_cast this.symm

theorem ru_const (n : ℕ) {c w : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) (hw1 : c ≤ w) (hw2 : w ≤ ru n c) :
    ru n w = ru n c := by
  have hd := dl_pos n
  obtain ⟨-, -, hval, -⟩ := ru_props n hc
  have hceil : ⌈w / dl n⌉ = ⌈c / dl n⌉ := by
    apply le_antisymm
    · apply Int.ceil_le.2; rw [div_le_iff₀ hd, mul_comm]; rw [hval] at hw2; exact hw2
    · exact Int.ceil_mono (div_le_div_of_nonneg_right hw1 hd.le)
  rw [ru_eq, ru_eq, hceil]

theorem ru_cell (n : ℕ) (k : ℕ) {z : ℝ} (h1 : (k : ℝ) * dl n < z) (h2 : z ≤ ((k : ℝ) + 1) * dl n)
    (h3 : ((k : ℝ) + 1) * dl n ≤ 1) : ru n z = ((k : ℝ) + 1) * dl n := by
  have hd := dl_pos n
  have : ⌈z / dl n⌉ = ((k : ℤ) + 1) := by
    rw [Int.ceil_eq_iff]; push_cast
    constructor
    · rw [lt_div_iff₀ hd]; simpa using h1
    · rw [div_le_iff₀ hd]; exact h2
  rw [ru_eq, this]; push_cast; rw [mul_comm]; exact min_eq_right h3

theorem ru_one (n : ℕ) : ru n 1 = 1 := by
  obtain ⟨h1, h2, -⟩ := ru_props n (c := 1) ⟨zero_le_one, le_rfl⟩
  exact le_antisymm h1.2 h2

theorem rd_zero (n : ℕ) : rd n 0 = 0 := by simp [rd_eq]

theorem measurable_comp_rd (n : ℕ) (g : ℝ → ℝ) : Measurable fun v => g (rd n v) := by
  have : (fun v => g (rd n v)) = (fun k : ℤ => g (dl n * (k : ℝ))) ∘ (fun v => ⌊v / dl n⌋) := by
    funext v; rfl
  rw [this]
  exact (measurable_of_countable _).comp (Int.measurable_floor.comp (measurable_id.div_const _))

theorem measurable_comp_ru (n : ℕ) (g : ℝ → ℝ) : Measurable fun v => g (ru n v) := by
  have : (fun v => g (ru n v)) = (fun k : ℤ => g (min 1 (dl n * (k : ℝ)))) ∘ (fun v => ⌈v / dl n⌉) := by
    funext v; rfl
  rw [this]
  exact (measurable_of_countable _).comp (Int.measurable_ceil.comp (measurable_id.div_const _))

theorem measurable_rd (n : ℕ) : Measurable (rd n) := measurable_comp_rd n id
theorem measurable_ru (n : ℕ) : Measurable (ru n) := measurable_comp_ru n id

noncomputable def cl (v : ℝ) : ℝ := max 0 (min 1 v)

theorem cl_mem (v : ℝ) : cl v ∈ Icc (0 : ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
theorem cl_of_mem {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) : cl v = v := by
  unfold cl; rw [min_eq_right hv.2, max_eq_right hv.1]
theorem cl_mono : Monotone cl := fun a b h => max_le_max le_rfl (min_le_min le_rfl h)
theorem continuous_cl : Continuous cl := by unfold cl; fun_prop

end SecondBestMatch.C2Aux

open MeasureTheory Set Filter Topology MatchingGFT.TightE

namespace SecondBestMatch.C2Aux

variable {B S : Type*} [Fintype B] [Fintype S] [DecidableEq B] [DecidableEq S]

noncomputable def roundP (n : ℕ) (t : Profile B S) : Profile B S := (fun i => rd n (t.1 i), fun j => ru n (t.2 j))

theorem measurable_roundP (n : ℕ) : Measurable (roundP (B := B) (S := S) n) := by
  unfold roundP
  refine Measurable.prodMk ?_ ?_
  · exact measurable_pi_lambda _ fun i => (measurable_rd n).comp ((measurable_pi_apply i).comp measurable_fst)
  · exact measurable_pi_lambda _ fun j => (measurable_ru n).comp ((measurable_pi_apply j).comp measurable_snd)

theorem map_round (m : Market B S) (hm : IsUnitMarket m) (n : ℕ) :
    (typeMeasure m).map (roundP n) = typeMeasure (roundedMarket m n) := by
  have : ∀ i, IsProbabilityMeasure (m.buyerLaw i) := fun i => (hm.1.buyerLaw_valid i).1
  have : ∀ j, IsProbabilityMeasure (m.sellerLaw j) := fun j => (hm.1.sellerLaw_valid j).1
  have : ∀ i, IsProbabilityMeasure ((m.buyerLaw i).map (rd n)) :=
    fun i => Measure.isProbabilityMeasure_map (measurable_rd n).aemeasurable
  have : ∀ j, IsProbabilityMeasure ((m.sellerLaw j).map (ru n)) :=
    fun j => Measure.isProbabilityMeasure_map (measurable_ru n).aemeasurable
  have h1 : Measure.pi (fun i => (m.buyerLaw i).map (rd n)) =
      (Measure.pi m.buyerLaw).map (fun x i => rd n (x i)) :=
    (Measure.pi_map_pi (f := fun _ => rd n) (fun i => (measurable_rd n).aemeasurable)).symm
  have h2 : Measure.pi (fun j => (m.sellerLaw j).map (ru n)) =
      (Measure.pi m.sellerLaw).map (fun x j => ru n (x j)) :=
    (Measure.pi_map_pi (f := fun _ => ru n) (fun j => (measurable_ru n).aemeasurable)).symm
  show _ = (Measure.pi (fun i => (m.buyerLaw i).map (rd n))).prod
    (Measure.pi (fun j => (m.sellerLaw j).map (ru n)))
  have hf1 : Measurable fun (x : B → ℝ) (i : B) => rd n (x i) :=
    measurable_pi_lambda _ fun i => (measurable_rd n).comp (measurable_pi_apply i)
  have hf2 : Measurable fun (x : S → ℝ) (j : S) => ru n (x j) :=
    measurable_pi_lambda _ fun j => (measurable_ru n).comp (measurable_pi_apply j)
  rw [h1, h2, Measure.map_prod_map _ _ hf1 hf2]
  rfl

theorem ae_cube (m : Market B S) (hm : IsUnitMarket m) : ∀ᵐ t ∂typeMeasure m, InUnitCube t := by
  have : ∀ i, IsProbabilityMeasure (m.buyerLaw i) := fun i => (hm.1.buyerLaw_valid i).1
  have : ∀ j, IsProbabilityMeasure (m.sellerLaw j) := fun j => (hm.1.sellerLaw_valid j).1
  have hb : ∀ i, ∀ᵐ x ∂m.buyerLaw i, x ∈ Icc (0 : ℝ) 1 := fun i => by
    rw [ae_iff]; exact (prob_compl_eq_zero_iff measurableSet_Icc).2 (hm.2.1 i)
  have hs : ∀ j, ∀ᵐ x ∂m.sellerLaw j, x ∈ Icc (0 : ℝ) 1 := fun j => by
    rw [ae_iff]; exact (prob_compl_eq_zero_iff measurableSet_Icc).2 (hm.2.2 j)
  unfold InUnitCube
  refine (ae_all_iff.2 fun i => ?_).and (ae_all_iff.2 fun j => ?_)
  · exact ((Measure.quasiMeasurePreserving_eval m.buyerLaw i).comp
      (Measure.quasiMeasurePreserving_fst (μ := buyerMeasure m) (ν := sellerMeasure m))).ae (hb i)
  · exact ((Measure.quasiMeasurePreserving_eval m.sellerLaw j).comp
      (Measure.quasiMeasurePreserving_snd (μ := buyerMeasure m) (ν := sellerMeasure m))).ae (hs j)

theorem roundP_cube (n : ℕ) {t : Profile B S} (ht : InUnitCube t) : InUnitCube (roundP n t) :=
  ⟨fun i => (rd_props n (ht.1 i)).1, fun j => (ru_props n (ht.2 j)).1⟩

theorem roundP_updateBuyer (n : ℕ) (t : Profile B S) (i : B) (z : ℝ) :
    roundP n (updateBuyer t i z) = updateBuyer (roundP n t) i (rd n z) := by
  ext k
  · simp only [roundP, updateBuyer, Function.update_apply]; split_ifs <;> rfl
  · rfl

theorem roundP_updateSeller (n : ℕ) (t : Profile B S) (j : S) (z : ℝ) :
    roundP n (updateSeller t j z) = updateSeller (roundP n t) j (ru n z) := by
  ext k
  · rfl
  · simp only [roundP, updateSeller, Function.update_apply]; split_ifs <;> rfl

theorem integral_round (m : Market B S) (hm : IsUnitMarket m) (n : ℕ) (f : Profile B S → ℝ)
    (hf : AEStronglyMeasurable f (typeMeasure (roundedMarket m n))) :
    ∫ t, f t ∂typeMeasure (roundedMarket m n) = ∫ s, f (roundP n s) ∂typeMeasure m := by
  rw [← map_round m hm n] at hf ⊢
  exact integral_map (measurable_roundP n).aemeasurable hf

theorem integrable_round (m : Market B S) (hm : IsUnitMarket m) (n : ℕ) (f : Profile B S → ℝ)
    (hf : Integrable f (typeMeasure (roundedMarket m n))) :
    Integrable (fun s => f (roundP n s)) (typeMeasure m) := by
  rw [← map_round m hm n] at hf
  exact hf.comp_aemeasurable (measurable_roundP n).aemeasurable

theorem measurable_updateBuyer (i : B) (a : ℝ) :
    Measurable fun t : Profile B S => updateBuyer t i a := by unfold updateBuyer; fun_prop

theorem measurable_updateSeller (j : S) (a : ℝ) :
    Measurable fun t : Profile B S => updateSeller t j a := by unfold updateSeller; fun_prop

theorem measurable_buyerService (m : Market B S) (q : Profile B S → Finset (B × S) → ℝ)
    (hq : ∀ M, Measurable fun t => q t M) (i : B) : Measurable fun t => buyerService m q t i := by
  unfold buyerService edgeProb
  exact Finset.measurable_sum _ fun e _ => Finset.measurable_sum _ fun M _ => hq M

theorem measurable_sellerService (m : Market B S) (q : Profile B S → Finset (B × S) → ℝ)
    (hq : ∀ M, Measurable fun t => q t M) (j : S) : Measurable fun t => sellerService m q t j := by
  unfold sellerService edgeProb
  exact Finset.measurable_sum _ fun e _ => Finset.measurable_sum _ fun M _ => hq M

end SecondBestMatch.C2Aux

open MeasureTheory Set Filter Topology MatchingGFT.TightE

namespace SecondBestMatch.C2Aux

variable {B S : Type*} [Fintype B] [Fintype S] [DecidableEq B] [DecidableEq S]

noncomputable def xm (m : Market B S) (n : ℕ) (A : Mechanism B S) (i : B) (v : ℝ) : ℝ :=
  interimBuyerService (roundedMarket m n) A.alloc i (rd n (cl v))
noncomputable def ym (m : Market B S) (n : ℕ) (A : Mechanism B S) (j : S) (c : ℝ) : ℝ :=
  interimSellerService (roundedMarket m n) A.alloc j (ru n (cl c))
noncomputable def Pb (m : Market B S) (n : ℕ) (A : Mechanism B S) (i : B) (v : ℝ) : ℝ :=
  cl v * xm m n A i v - ∫ w in (0 : ℝ)..cl v, xm m n A i w
noncomputable def Rs (m : Market B S) (n : ℕ) (A : Mechanism B S) (j : S) (c : ℝ) : ℝ :=
  cl c * ym m n A j c + ∫ u in cl c..(1 : ℝ), ym m n A j u
noncomputable def Dc (m : Market B S) (n : ℕ) (A : Mechanism B S) (i : B) (v : ℝ) : ℝ :=
  Pb m n A i v - interimPay (roundedMarket m n) A i (rd n (cl v))
noncomputable def Ec (m : Market B S) (n : ℕ) (A : Mechanism B S) (j : S) (c : ℝ) : ℝ :=
  interimRecv (roundedMarket m n) A j (ru n (cl c)) - Rs m n A j c

noncomputable def newMech (m : Market B S) (n : ℕ) (A : Mechanism B S) : Mechanism B S where
  alloc t M := A.alloc (roundP n t) M
  pay t i := A.pay (roundP n t) i + Dc m n A i (t.1 i)
  recv t j := A.recv (roundP n t) j - Ec m n A j (t.2 j)

theorem typeMeasure_prob (m : Market B S) (hm : IsUnitMarket m) :
    IsProbabilityMeasure (typeMeasure m) := by
  have : ∀ i, IsProbabilityMeasure (m.buyerLaw i) := fun i => (hm.1.buyerLaw_valid i).1
  have : ∀ j, IsProbabilityMeasure (m.sellerLaw j) := fun j => (hm.1.sellerLaw_valid j).1
  unfold typeMeasure buyerMeasure sellerMeasure; infer_instance

section
variable (m : Market B S) (hm : IsUnitMarket m) (n : ℕ) (A : Mechanism B S)
  (hA : IsSBFeasible (roundedMarket m n) A)
include hA

theorem xs_mono (i : B) : MonotoneOn (interimBuyerService (roundedMarket m n) A.alloc i) (Icc 0 1) := by
  intro a ha b hb hab
  have h1 := hA.2.1.1 i b hb a ha
  have h2 := hA.2.1.1 i a ha b hb
  rcases eq_or_lt_of_le hab with h | h
  · rw [h]
  · by_contra hc; push Not at hc; nlinarith

theorem ys_anti (j : S) : AntitoneOn (interimSellerService (roundedMarket m n) A.alloc j) (Icc 0 1) := by
  intro a ha b hb hab
  have h1 := hA.2.1.2 j b hb a ha
  have h2 := hA.2.1.2 j a ha b hb
  rcases eq_or_lt_of_le hab with h | h
  · rw [h]
  · by_contra hc; push Not at hc; nlinarith

theorem xm_mono (i : B) : Monotone (xm m n A i) := by
  intro a b hab
  exact xs_mono m n A hA i (rd_props n (cl_mem a)).1 (rd_props n (cl_mem b)).1 (rd_mono n (cl_mono hab))

theorem ym_anti (j : S) : Antitone (ym m n A j) := by
  intro a b hab
  exact ys_anti m n A hA j (ru_props n (cl_mem a)).1 (ru_props n (cl_mem b)).1 (ru_mono n (cl_mono hab))

include hm

theorem xs_nonneg (i : B) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    0 ≤ interimBuyerService (roundedMarket m n) A.alloc i a := by
  unfold interimBuyerService
  rw [integral_round m hm n (fun t => buyerService (roundedMarket m n) A.alloc (updateBuyer t i a) i)
    ((measurable_buyerService _ _ hA.1.alloc_measurable i).comp
    (measurable_updateBuyer i a)).aestronglyMeasurable]
  refine integral_nonneg_of_ae ?_
  filter_upwards [ae_cube m hm] with s hs
  have hc : InUnitCube (updateBuyer (roundP n s) i a) := by
    refine ⟨fun k => ?_, fun k => (roundP_cube n hs).2 k⟩
    simp only [updateBuyer, Function.update_apply]; split_ifs
    · exact ha
    · exact (roundP_cube n hs).1 k
  unfold buyerService edgeProb
  exact Finset.sum_nonneg fun e _ => Finset.sum_nonneg fun M _ => hA.1.alloc_nonneg _ hc M

theorem ys_nonneg (j : S) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    0 ≤ interimSellerService (roundedMarket m n) A.alloc j a := by
  unfold interimSellerService
  rw [integral_round m hm n (fun t => sellerService (roundedMarket m n) A.alloc (updateSeller t j a) j)
    ((measurable_sellerService _ _ hA.1.alloc_measurable j).comp
    (measurable_updateSeller j a)).aestronglyMeasurable]
  refine integral_nonneg_of_ae ?_
  filter_upwards [ae_cube m hm] with s hs
  have hc : InUnitCube (updateSeller (roundP n s) j a) := by
    refine ⟨fun k => (roundP_cube n hs).1 k, fun k => ?_⟩
    simp only [updateSeller, Function.update_apply]; split_ifs
    · exact ha
    · exact (roundP_cube n hs).2 k
  unfold sellerService edgeProb
  exact Finset.sum_nonneg fun e _ => Finset.sum_nonneg fun M _ => hA.1.alloc_nonneg _ hc M

theorem new_xs (i : B) {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    interimBuyerService m (newMech m n A).alloc i z = xm m n A i z := by
  unfold interimBuyerService
  change ∫ s, buyerService (roundedMarket m n) A.alloc (roundP n (updateBuyer s i z)) i ∂typeMeasure m = _
  simp_rw [roundP_updateBuyer]
  rw [xm, cl_of_mem hz, interimBuyerService, integral_round m hm n
    (fun t => buyerService (roundedMarket m n) A.alloc (updateBuyer t i (rd n z)) i) ((measurable_buyerService _ _
    hA.1.alloc_measurable i).comp (measurable_updateBuyer i (rd n z))).aestronglyMeasurable]

theorem new_ys (j : S) {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    interimSellerService m (newMech m n A).alloc j z = ym m n A j z := by
  unfold interimSellerService
  change ∫ s, sellerService (roundedMarket m n) A.alloc (roundP n (updateSeller s j z)) j ∂typeMeasure m = _
  simp_rw [roundP_updateSeller]
  rw [ym, cl_of_mem hz, interimSellerService, integral_round m hm n
    (fun t => sellerService (roundedMarket m n) A.alloc (updateSeller t j (ru n z)) j) ((measurable_sellerService _ _
    hA.1.alloc_measurable j).comp (measurable_updateSeller j (ru n z))).aestronglyMeasurable]

theorem new_pay_int (i : B) {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    Integrable (fun s => A.pay (roundP n (updateBuyer s i z)) i) (typeMeasure m) := by
  simp_rw [roundP_updateBuyer]
  exact integrable_round m hm n (fun t => A.pay (updateBuyer t i (rd n z)) i)
    (hA.1.pay_interim_integrable i (rd n z) (rd_props n hz).1)

theorem new_recv_int (j : S) {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    Integrable (fun s => A.recv (roundP n (updateSeller s j z)) j) (typeMeasure m) := by
  simp_rw [roundP_updateSeller]
  exact integrable_round m hm n (fun t => A.recv (updateSeller t j (ru n z)) j)
    (hA.1.recv_interim_integrable j (ru n z) (ru_props n hz).1)

theorem new_pay (i : B) {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    interimPay m (newMech m n A) i z = Pb m n A i z := by
  have := typeMeasure_prob m hm
  unfold interimPay
  change ∫ s, (A.pay (roundP n (updateBuyer s i z)) i + Dc m n A i ((updateBuyer s i z).1 i))
    ∂typeMeasure m = _
  have e : ∀ s : Profile B S, (updateBuyer s i z).1 i = z := fun s => by simp [updateBuyer]
  simp_rw [e]
  rw [integral_add (new_pay_int m hm n A hA i hz) (integrable_const _), integral_const]
  simp only [probReal_univ, one_smul]
  simp_rw [roundP_updateBuyer]
  rw [← integral_round m hm n (fun t => A.pay (updateBuyer t i (rd n z)) i)
    (hA.1.pay_interim_integrable i (rd n z) (rd_props n hz).1).1]
  unfold Dc; rw [cl_of_mem hz]; unfold interimPay; ring

theorem new_recv (j : S) {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    interimRecv m (newMech m n A) j z = Rs m n A j z := by
  have := typeMeasure_prob m hm
  unfold interimRecv
  change ∫ s, (A.recv (roundP n (updateSeller s j z)) j - Ec m n A j ((updateSeller s j z).2 j))
    ∂typeMeasure m = _
  have e : ∀ s : Profile B S, (updateSeller s j z).2 j = z := fun s => by simp [updateSeller]
  simp_rw [e]
  rw [integral_sub (new_recv_int m hm n A hA j hz) (integrable_const _), integral_const]
  simp only [probReal_univ, one_smul]
  simp_rw [roundP_updateSeller]
  rw [← integral_round m hm n (fun t => A.recv (updateSeller t j (ru n z)) j)
    (hA.1.recv_interim_integrable j (ru n z) (ru_props n hz).1).1]
  unfold Ec; rw [cl_of_mem hz]; unfold interimRecv; ring

theorem new_BIC : IsBIC m (newMech m n A) := by
  constructor
  · intro i v hv z hz
    rw [new_xs m hm n A hA i hv, new_xs m hm n A hA i hz, new_pay m hm n A hA i hv,
      new_pay m hm n A hA i hz]
    unfold Pb; rw [cl_of_mem hv, cl_of_mem hz]
    have := mono_potential (xm_mono m n A hA i) v z
    linarith
  · intro j c hc w hw
    rw [new_ys m hm n A hA j hc, new_ys m hm n A hA j hw, new_recv m hm n A hA j hc,
      new_recv m hm n A hA j hw]
    unfold Rs; rw [cl_of_mem hc, cl_of_mem hw]
    have := anti_potential (ym_anti m n A hA j) c w
    linarith

theorem new_IR : IsInterimIR m (newMech m n A) := by
  constructor
  · intro i v hv
    rw [new_xs m hm n A hA i hv, new_pay m hm n A hA i hv]
    unfold Pb; rw [cl_of_mem hv]
    have : 0 ≤ ∫ w in (0 : ℝ)..v, xm m n A i w :=
      intervalIntegral.integral_nonneg hv.1 fun w _ =>
        xs_nonneg m hm n A hA i (rd_props n (cl_mem w)).1
    linarith
  · intro j c hc
    rw [new_ys m hm n A hA j hc, new_recv m hm n A hA j hc]
    unfold Rs; rw [cl_of_mem hc]
    have : 0 ≤ ∫ u in c..(1 : ℝ), ym m n A j u :=
      intervalIntegral.integral_nonneg hc.2 fun w _ =>
        ys_nonneg m hm n A hA j (ru_props n (cl_mem w)).1
    linarith

end

end SecondBestMatch.C2Aux

open MeasureTheory Set Filter Topology MatchingGFT.TightE

namespace SecondBestMatch.C2Aux

variable {B S : Type*} [Fintype B] [Fintype S] [DecidableEq B] [DecidableEq S]

theorem cell_le_one (n k : ℕ) (hk : k < 2 ^ n) : ((k : ℝ) + 1) * dl n ≤ 1 := by
  have : (k : ℝ) + 1 ≤ ((2 ^ n : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hk
  have := dl_pos n
  calc ((k : ℝ) + 1) * dl n ≤ ((2 ^ n : ℕ) : ℝ) * dl n := by gcongr
    _ = 1 := N_dl n

theorem cell_mem (n k : ℕ) (hk : k ≤ 2 ^ n) : (k : ℝ) * dl n ∈ Icc (0 : ℝ) 1 := by
  have := dl_pos n
  refine ⟨by positivity, ?_⟩
  have : (k : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by exact_mod_cast hk
  calc (k : ℝ) * dl n ≤ ((2 ^ n : ℕ) : ℝ) * dl n := by gcongr
    _ = 1 := N_dl n

section
variable (m : Market B S) (hm : IsUnitMarket m) (n : ℕ) (A : Mechanism B S)
  (hA : IsSBFeasible (roundedMarket m n) A)
include hA hm

theorem Dc_nonneg (i : B) (v : ℝ) : 0 ≤ Dc m n A i v := by
  set x' := interimBuyerService (roundedMarket m n) A.alloc i with hx'
  set P' := interimPay (roundedMarket m n) A i with hP'
  have hu := cl_mem v
  obtain ⟨ha01, hle, -, k, hk, hkeq⟩ := rd_props n hu
  have hint : ∀ a b, IntervalIntegrable (xm m n A i) volume a b :=
    fun a b => (xm_mono m n A hA i).intervalIntegrable
  have hconst : ∀ w, rd n (cl v) ≤ w → w < cl v → xm m n A i w = x' (rd n (cl v)) := by
    intro w h1 h2
    have hw : w ∈ Icc (0 : ℝ) 1 := ⟨ha01.1.trans h1, h2.le.trans hu.2⟩
    simp only [xm, cl_of_mem hw, rd_const n hu h1 h2.le, hx']
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (hint 0 (rd n (cl v))) (hint (rd n (cl v)) (cl v))
  rw [integral_cell_Ico hle hconst] at hsplit
  have hgrid := buyer_grid (dl n) (2 ^ n) x' (fun w => w * x' w - P' w) (xm m n A i) hint (dl_pos n)
    (fun k' hk' z h1 h2 => by
      have hz : z ∈ Icc (0 : ℝ) 1 := ⟨(cell_mem n k' hk'.le).1.trans h1,
        h2.le.trans (cell_le_one n k' hk')⟩
      simp only [xm, cl_of_mem hz, rd_cell n k' h1 h2]; rfl)
    (by have := hA.2.2.1.1 i 0 ⟨le_rfl, zero_le_one⟩; simpa using this)
    (fun k' hk' => by
      have h := hA.2.1.1 i (((k' : ℝ) + 1) * dl n) ⟨by have := dl_pos n; positivity,
        cell_le_one n k' hk'⟩ ((k' : ℝ) * dl n) (cell_mem n k' hk'.le)
      simp only [hx', hP'] at h ⊢
      linear_combination h) k hk
  rw [← hkeq] at hgrid
  unfold Dc Pb
  have hxv : xm m n A i v = x' (rd n (cl v)) := rfl
  rw [hxv, ← hP']
  nlinarith [hsplit, hgrid]

theorem Ec_nonneg (j : S) (c : ℝ) : 0 ≤ Ec m n A j c := by
  set y' := interimSellerService (roundedMarket m n) A.alloc j with hy'
  set R' := interimRecv (roundedMarket m n) A j with hR'
  have hu := cl_mem c
  obtain ⟨hb01, hle, -, k, hk, hkeq⟩ := ru_props n hu
  have hint : ∀ a b, IntervalIntegrable (ym m n A j) volume a b :=
    fun a b => (ym_anti m n A hA j).intervalIntegrable
  have hconst : ∀ w, cl c ≤ w → w < ru n (cl c) → ym m n A j w = y' (ru n (cl c)) := by
    intro w h1 h2
    have hw : w ∈ Icc (0 : ℝ) 1 := ⟨hu.1.trans h1, h2.le.trans hb01.2⟩
    simp only [ym, cl_of_mem hw, ru_const n hu h1 h2.le, hy']
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (hint (cl c) (ru n (cl c))) (hint (ru n (cl c)) 1)
  rw [integral_cell_Ico hle hconst] at hsplit
  have hgrid := seller_grid (dl n) (2 ^ n) y' (fun w => R' w - w * y' w) (ym m n A j) hint (dl_pos n)
    (N_dl n)
    (fun k' hk' z h1 h2 => by
      have hz : z ∈ Icc (0 : ℝ) 1 := ⟨(cell_mem n k' hk'.le).1.trans h1.le,
        h2.trans (cell_le_one n k' hk')⟩
      simp only [ym, cl_of_mem hz, ru_cell n k' h1 h2 (cell_le_one n k' hk')]; rfl)
    (by have := hA.2.2.1.2 j 1 ⟨zero_le_one, le_rfl⟩; simpa using this)
    (fun k' hk' => by
      have h := hA.2.1.2 j ((k' : ℝ) * dl n) (cell_mem n k' hk'.le)
        (((k' : ℝ) + 1) * dl n) ⟨by have := dl_pos n; positivity, cell_le_one n k' hk'⟩
      simp only [hy', hR'] at h ⊢
      linear_combination h) k hk
  rw [← hkeq] at hgrid
  unfold Ec Rs
  have hyc : ym m n A j c = y' (ru n (cl c)) := rfl
  rw [hyc, ← hR']
  nlinarith [hsplit, hgrid]

end

end SecondBestMatch.C2Aux

open MeasureTheory Set Filter Topology MatchingGFT.TightE

namespace SecondBestMatch.C2Aux

variable {B S : Type*} [Fintype B] [Fintype S] [DecidableEq B] [DecidableEq S]

theorem integrable_coord_bdd (m : Market B S) (hm : IsUnitMarket m) (g : ℝ → ℝ) (hg : Measurable g)
    (C : ℝ) (hgC : ∀ v, 0 ≤ g v ∧ g v ≤ C) (f : Profile B S → ℝ) (hf : Measurable f) :
    Integrable (fun t => g (f t)) (typeMeasure m) := by
  have := typeMeasure_prob m hm
  refine (integrable_const C).mono' (hg.comp hf).aestronglyMeasurable (ae_of_all _ fun t => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (hgC _).1]; exact (hgC _).2

section
variable (m : Market B S) (hm : IsUnitMarket m) (n : ℕ) (A : Mechanism B S)
  (hA : IsSBFeasible (roundedMarket m n) A)
include hA hm

theorem xm_le (i : B) (w : ℝ) : xm m n A i w ≤ interimBuyerService (roundedMarket m n) A.alloc i 1 :=
  xs_mono m n A hA i (rd_props n (cl_mem w)).1 ⟨zero_le_one, le_rfl⟩ (rd_props n (cl_mem w)).1.2

theorem measurable_xm (i : B) : Measurable (xm m n A i) :=
  (measurable_comp_rd n (interimBuyerService (roundedMarket m n) A.alloc i)).comp continuous_cl.measurable

theorem measurable_ym (j : S) : Measurable (ym m n A j) :=
  (measurable_comp_ru n (interimSellerService (roundedMarket m n) A.alloc j)).comp continuous_cl.measurable

theorem measurable_Dc (i : B) : Measurable (Dc m n A i) := by
  have hint : ∀ a b, IntervalIntegrable (xm m n A i) volume a b :=
    fun a b => (xm_mono m n A hA i).intervalIntegrable
  have h1 : Measurable fun v => ∫ w in (0 : ℝ)..cl v, xm m n A i w :=
    ((intervalIntegral.continuous_primitive hint 0).comp continuous_cl).measurable
  have h2 : Measurable fun v => interimPay (roundedMarket m n) A i (rd n (cl v)) :=
    (measurable_comp_rd n (interimPay (roundedMarket m n) A i)).comp continuous_cl.measurable
  exact ((continuous_cl.measurable.mul (measurable_xm m hm n A hA i)).sub h1).sub h2

theorem measurable_Ec (j : S) : Measurable (Ec m n A j) := by
  have hint : ∀ a b, IntervalIntegrable (ym m n A j) volume a b :=
    fun a b => (ym_anti m n A hA j).intervalIntegrable
  have h1 : Measurable fun c => ∫ u in cl c..(1 : ℝ), ym m n A j u := by
    have : Continuous fun c => ∫ u in c..(1 : ℝ), ym m n A j u := by
      have e : (fun c => ∫ u in c..(1 : ℝ), ym m n A j u) =
          fun c => (∫ u in (0 : ℝ)..1, ym m n A j u) - ∫ u in (0 : ℝ)..c, ym m n A j u := by
        funext c; rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 c) (hint c 1)]; ring
      rw [e]; exact continuous_const.sub (intervalIntegral.continuous_primitive hint 0)
    exact (this.comp continuous_cl).measurable
  have h2 : Measurable fun c => interimRecv (roundedMarket m n) A j (ru n (cl c)) :=
    (measurable_comp_ru n (interimRecv (roundedMarket m n) A j)).comp continuous_cl.measurable
  exact h2.sub ((continuous_cl.measurable.mul (measurable_ym m hm n A hA j)).add h1)

theorem grid_bound (g : ℝ → ℝ) (u : ℝ) (k : ℕ) (hk : k ≤ 2 ^ n) (hu : u = (k : ℝ) * dl n) :
    |g u| ≤ ∑ k' ∈ Finset.range (2 ^ n + 1), |g ((k' : ℝ) * dl n)| := by
  rw [hu]
  exact Finset.single_le_sum (f := fun k' : ℕ => |g ((k' : ℝ) * dl n)|) (fun _ _ => abs_nonneg _)
    (Finset.mem_range.2 (by omega))

theorem Dc_bound (i : B) (v : ℝ) : 0 ≤ Dc m n A i v ∧ Dc m n A i v ≤
    interimBuyerService (roundedMarket m n) A.alloc i 1 +
      ∑ k' ∈ Finset.range (2 ^ n + 1), |interimPay (roundedMarket m n) A i ((k' : ℝ) * dl n)| := by
  refine ⟨Dc_nonneg m hm n A hA i v, ?_⟩
  obtain ⟨-, -, -, k, hk, hkeq⟩ := rd_props n (cl_mem v)
  have hb := grid_bound m hm n A hA (interimPay (roundedMarket m n) A i) _ k hk hkeq
  have hI : 0 ≤ ∫ w in (0 : ℝ)..cl v, xm m n A i w :=
    intervalIntegral.integral_nonneg (cl_mem v).1 fun w _ =>
      xs_nonneg m hm n A hA i (rd_props n (cl_mem w)).1
  have hx0 : 0 ≤ xm m n A i v := xs_nonneg m hm n A hA i (rd_props n (cl_mem v)).1
  have hx1 := xm_le m hm n A hA i v
  have hc := cl_mem v
  unfold Dc Pb
  have : cl v * xm m n A i v ≤ xm m n A i v := by nlinarith [hc.2]
  have := neg_abs_le (interimPay (roundedMarket m n) A i (rd n (cl v)))
  linarith

theorem Ec_bound (j : S) (c : ℝ) : 0 ≤ Ec m n A j c ∧ Ec m n A j c ≤
      ∑ k' ∈ Finset.range (2 ^ n + 1), |interimRecv (roundedMarket m n) A j ((k' : ℝ) * dl n)| := by
  refine ⟨Ec_nonneg m hm n A hA j c, ?_⟩
  obtain ⟨-, -, -, k, hk, hkeq⟩ := ru_props n (cl_mem c)
  have hb := grid_bound m hm n A hA (interimRecv (roundedMarket m n) A j) _ k hk hkeq
  have hI : 0 ≤ ∫ u in cl c..(1 : ℝ), ym m n A j u :=
    intervalIntegral.integral_nonneg (cl_mem c).2 fun w _ =>
      ys_nonneg m hm n A hA j (ru_props n (cl_mem w)).1
  have hy0 : 0 ≤ ym m n A j c := ys_nonneg m hm n A hA j (ru_props n (cl_mem c)).1
  have hc := cl_mem c
  unfold Ec Rs
  have : 0 ≤ cl c * ym m n A j c := mul_nonneg hc.1 hy0
  have := le_abs_self (interimRecv (roundedMarket m n) A j (ru n (cl c)))
  linarith

theorem Dc_integrable (i : B) : Integrable (fun t : Profile B S => Dc m n A i (t.1 i)) (typeMeasure m) :=
  integrable_coord_bdd m hm _ (measurable_Dc m hm n A hA i) _ (Dc_bound m hm n A hA i) _
    ((measurable_pi_apply i).comp measurable_fst)

theorem Ec_integrable (j : S) : Integrable (fun t : Profile B S => Ec m n A j (t.2 j)) (typeMeasure m) :=
  integrable_coord_bdd m hm _ (measurable_Ec m hm n A hA j) _ (Ec_bound m hm n A hA j) _
    ((measurable_pi_apply j).comp measurable_snd)

theorem new_adm : IsAdmissible m (newMech m n A) :=
  have := typeMeasure_prob m hm
  {
  alloc_measurable M := (hA.1.alloc_measurable M).comp (measurable_roundP n)
  alloc_nonneg t ht M := hA.1.alloc_nonneg _ (roundP_cube n ht) M
  alloc_feasible t ht M hM := hA.1.alloc_feasible _ (roundP_cube n ht) M hM
  alloc_sum t ht := hA.1.alloc_sum _ (roundP_cube n ht)
  pay_integrable i :=
    (integrable_round m hm n (fun t => A.pay t i) (hA.1.pay_integrable i)).add (Dc_integrable m hm n A hA i)
  pay_interim_integrable i z hz := by
    have e : ∀ s : Profile B S, (updateBuyer s i z).1 i = z := fun s => by simp [updateBuyer]
    change Integrable (fun s => A.pay (roundP n (updateBuyer s i z)) i + Dc m n A i ((updateBuyer s i z).1 i)) _
    simp_rw [e]
    exact (new_pay_int m hm n A hA i hz).add (integrable_const _)
  recv_integrable j :=
    (integrable_round m hm n (fun t => A.recv t j) (hA.1.recv_integrable j)).sub (Ec_integrable m hm n A hA j)
  recv_interim_integrable j z hz := by
    have e : ∀ s : Profile B S, (updateSeller s j z).2 j = z := fun s => by simp [updateSeller]
    change Integrable (fun s => A.recv (roundP n (updateSeller s j z)) j - Ec m n A j ((updateSeller s j z).2 j)) _
    simp_rw [e]
    exact (new_recv_int m hm n A hA j hz).sub (integrable_const _) }

theorem new_WBB : IsExAnteWBB m (newMech m n A) := by
  have := typeMeasure_prob m hm
  unfold IsExAnteWBB
  have hp : ∀ i, ∫ t, A.pay (roundP n t) i ∂typeMeasure m ≤ ∫ t, (newMech m n A).pay t i ∂typeMeasure m := by
    intro i
    change _ ≤ ∫ t, (A.pay (roundP n t) i + Dc m n A i (t.1 i)) ∂typeMeasure m
    rw [integral_add (integrable_round m hm n (fun t => A.pay t i) (hA.1.pay_integrable i))
      (Dc_integrable m hm n A hA i)]
    have := integral_nonneg (μ := typeMeasure m) (f := fun t : Profile B S => Dc m n A i (t.1 i)) fun t => Dc_nonneg m hm n A hA i (t.1 i)
    linarith
  have hr : ∀ j, ∫ t, (newMech m n A).recv t j ∂typeMeasure m ≤ ∫ t, A.recv (roundP n t) j ∂typeMeasure m := by
    intro j
    change ∫ t, (A.recv (roundP n t) j - Ec m n A j (t.2 j)) ∂typeMeasure m ≤ _
    rw [integral_sub (integrable_round m hm n (fun t => A.recv t j) (hA.1.recv_integrable j))
      (Ec_integrable m hm n A hA j)]
    have := integral_nonneg (μ := typeMeasure m) (f := fun t : Profile B S => Ec m n A j (t.2 j)) fun t => Ec_nonneg m hm n A hA j (t.2 j)
    linarith
  have heq : ∑ j, ∫ t, A.recv (roundP n t) j ∂typeMeasure m = ∑ i, ∫ t, A.pay (roundP n t) i ∂typeMeasure m := by
    rw [← integral_finsetSum _ fun j _ => integrable_round m hm n (fun t => A.recv t j) (hA.1.recv_integrable j),
      ← integral_finsetSum _ fun i _ => integrable_round m hm n (fun t => A.pay t i) (hA.1.pay_integrable i)]
    refine integral_congr_ae ?_
    filter_upwards [ae_cube m hm] with t ht
    exact (hA.2.2.2 _ (roundP_cube n ht)).symm
  calc ∑ j, ∫ t, (newMech m n A).recv t j ∂typeMeasure m ≤ ∑ j, ∫ t, A.recv (roundP n t) j ∂typeMeasure m :=
        Finset.sum_le_sum fun j _ => hr j
    _ = ∑ i, ∫ t, A.pay (roundP n t) i ∂typeMeasure m := heq
    _ ≤ _ := Finset.sum_le_sum fun i _ => hp i

end

end SecondBestMatch.C2Aux

open MeasureTheory Set Filter Topology MatchingGFT.TightE

namespace SecondBestMatch.C2Aux

variable {B S : Type*} [Fintype B] [Fintype S] [DecidableEq B] [DecidableEq S]

theorem integrable_gftLike (m : Market B S) (hm : IsUnitMarket m) (q : Profile B S → Finset (B × S) → ℝ)
    (hq : ∀ M, Measurable fun t => q t M)
    (hcube : ∀ t, InUnitCube t → (∀ M, 0 ≤ q t M) ∧ ∑ M ∈ m.family, q t M = 1)
    (f : Profile B S → B × S → ℝ) (hf : ∀ e, Measurable fun t => f t e)
    (hfb : ∀ t, InUnitCube t → ∀ e, |f t e| ≤ 1) :
    Integrable (fun t => ∑ e ∈ m.edges, f t e * edgeProb m q t e) (typeMeasure m) := by
  have := typeMeasure_prob m hm
  have hmeas : Measurable fun t => ∑ e ∈ m.edges, f t e * edgeProb m q t e :=
    Finset.measurable_sum _ fun e _ => (hf e).mul (Finset.measurable_sum _ fun M _ => hq M)
  refine (integrable_const ((m.edges.card : ℝ))).mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_cube m hm] with t ht
  obtain ⟨hnn, hsum⟩ := hcube t ht
  rw [Real.norm_eq_abs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ e ∈ m.edges, |f t e * edgeProb m q t e| ≤ 1 := by
    intro e _
    have h0 : 0 ≤ edgeProb m q t e := Finset.sum_nonneg fun M _ => hnn M
    have h1 : edgeProb m q t e ≤ 1 := by
      rw [← hsum]; unfold edgeProb
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun M _ _ => hnn M
    rw [abs_mul, abs_of_nonneg h0]
    have := hfb t ht e
    nlinarith [abs_nonneg (f t e)]
  calc ∑ e ∈ m.edges, |f t e * edgeProb m q t e| ≤ ∑ e ∈ m.edges, (1 : ℝ) := Finset.sum_le_sum this
    _ = m.edges.card := by simp

theorem abs_sub_unit {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) : |a - b| ≤ 1 :=
  abs_sub_le_iff.2 ⟨by linarith [ha.2, hb.1], by linarith [ha.1, hb.2]⟩

section
variable (m : Market B S) (hm : IsUnitMarket m) (n : ℕ) (A : Mechanism B S)
  (hA : IsSBFeasible (roundedMarket m n) A)
include hA hm

theorem new_GFT : ordGFT (roundedMarket m n) A.alloc ≤ ordGFT m (newMech m n A).alloc := by
  have hq : ∀ M, Measurable fun t => (newMech m n A).alloc t M :=
    fun M => (hA.1.alloc_measurable M).comp (measurable_roundP n)
  have hcube : ∀ t, InUnitCube t → (∀ M, 0 ≤ (newMech m n A).alloc t M) ∧
      ∑ M ∈ m.family, (newMech m n A).alloc t M = 1 :=
    fun t ht => ⟨fun M => hA.1.alloc_nonneg _ (roundP_cube n ht) M, hA.1.alloc_sum _ (roundP_cube n ht)⟩
  unfold ordGFT
  rw [integral_round m hm n (fun t => ∑ e ∈ (roundedMarket m n).edges,
      (t.1 e.1 - t.2 e.2) * edgeProb (roundedMarket m n) A.alloc t e)
    (Finset.measurable_sum _ fun e _ => (((measurable_pi_apply e.1).comp measurable_fst).sub
      ((measurable_pi_apply e.2).comp measurable_snd)).mul
      (Finset.measurable_sum _ fun M _ => hA.1.alloc_measurable M)).aestronglyMeasurable]
  have h1 := integrable_gftLike m hm (newMech m n A).alloc hq hcube
    (fun s e => rd n (s.1 e.1) - ru n (s.2 e.2))
    (fun e => ((measurable_rd n).comp ((measurable_pi_apply e.1).comp measurable_fst)).sub
      ((measurable_ru n).comp ((measurable_pi_apply e.2).comp measurable_snd)))
    (fun t ht e => abs_sub_unit (rd_props n (ht.1 e.1)).1 (ru_props n (ht.2 e.2)).1)
  have h2 := integrable_gftLike m hm (newMech m n A).alloc hq hcube
    (fun s e => s.1 e.1 - s.2 e.2)
    (fun e => ((measurable_pi_apply e.1).comp measurable_fst).sub
      ((measurable_pi_apply e.2).comp measurable_snd))
    (fun t ht e => abs_sub_unit (ht.1 e.1) (ht.2 e.2))
  refine integral_mono_ae h1 h2 ?_
  filter_upwards [ae_cube m hm] with s hs
  refine Finset.sum_le_sum fun e _ => ?_
  have h0 : 0 ≤ edgeProb m (newMech m n A).alloc s e :=
    Finset.sum_nonneg fun M _ => (hcube s hs).1 M
  have hv := (rd_props n (hs.1 e.1)).2.1
  have hc := (ru_props n (hs.2 e.2)).2.1
  have e1 : (roundP n s).1 e.1 = rd n (s.1 e.1) := rfl
  have e2 : (roundP n s).2 e.2 = ru n (s.2 e.2) := rfl
  exact mul_le_mul_of_nonneg_right (by rw [e1, e2]; linarith) h0

theorem main : ∃ A' : Mechanism B S, IsSBFeasible m A' ∧
    ordGFT (roundedMarket m n) A.alloc ≤ ordGFT m A'.alloc := by
  obtain ⟨p', r', h1, h2, h3, h4⟩ := (lemma_2_3 m hm (newMech m n A).alloc).mp
    ⟨(newMech m n A).pay, (newMech m n A).recv, new_adm m hm n A hA, new_BIC m hm n A hA,
      new_IR m hm n A hA, new_WBB m hm n A hA⟩
  exact ⟨⟨(newMech m n A).alloc, p', r'⟩, ⟨h1, h2, h3, h4⟩, new_GFT m hm n A hA⟩

end

end SecondBestMatch.C2Aux

open MeasureTheory Set Filter Topology MatchingGFT.TightE SecondBestMatch in
theorem solution {B S : Type*} [Fintype B] [Fintype S] [DecidableEq B] [DecidableEq S] (m : Market B S) (hm : IsUnitMarket m) (n : ℕ) (hn : 1 ≤ n)
    (A : Mechanism B S) (hA : IsSBFeasible (roundedMarket m n) A) :
    ∃ A' : Mechanism B S, IsSBFeasible m A' ∧
      ordGFT (roundedMarket m n) A.alloc ≤ ordGFT m A'.alloc :=
  SecondBestMatch.C2Aux.main m hm n A hA
