-- Prove2me | solution 1 for SecondBestMatch.lagrangian_tight_half
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:37:14.456591+00:00
-- url     : https://prove2.me/submissions/c1df92bb-0a4d-4e6c-be7d-fdd41f07101e

import Mathlib
import Definitions.hex_67.hex_7c.Def_MatchingGFT_TightE_Market
import Definitions.hex_1c.hex_7d.Def_SecondBestMatch_IsUnitMarket
import Definitions.hex_63.hex_48.Def_SecondBestMatch_IsFiniteSupportMarket
import Definitions.hex_1b.hex_b4.Def_SecondBestMatch_InPolytope
import Definitions.hex_f9.hex_d2.Def_SecondBestMatch_ordGFT
import Definitions.hex_7d.hex_97.Def_SecondBestMatch_virtGFT
import Definitions.hex_34.hex_48.Def_SecondBestMatch_firstBestGFT


open MeasureTheory Set MatchingGFT.TightE
open Classical

namespace SecondBestMatch.TightAux

/-- finite weighted sum of Dirac masses -/
noncomputable def dsum {X : Type*} [MeasurableSpace X] {ι : Type*} (s : Finset ι) (w : ι → ℝ) (a : ι → X) :
    Measure X :=
  ∑ k ∈ s, ENNReal.ofReal (w k) • Measure.dirac (a k)

lemma dsum_apply {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] {ι : Type*} (s : Finset ι)
    (w : ι → ℝ) (a : ι → X) (A : Set X) :
    dsum s w a A = ∑ k ∈ s, ENNReal.ofReal (w k) * A.indicator 1 (a k) := by
  unfold dsum
  rw [Measure.finsetSum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Measure.smul_apply, Measure.dirac_apply, smul_eq_mul]

lemma dsum_real {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] {ι : Type*} (s : Finset ι)
    (w : ι → ℝ) (hw : ∀ k, 0 ≤ w k) (a : ι → X) (A : Set X) :
    (dsum s w a).real A = ∑ k ∈ s, if a k ∈ A then w k else 0 := by
  rw [Measure.real, dsum_apply, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h : a k ∈ A
    · simp [h, ENNReal.toReal_ofReal (hw k)]
    · simp [h]
  · intro k _
    by_cases h : a k ∈ A <;> simp [h]

instance dsum_finite {X : Type*} [MeasurableSpace X] {ι : Type*} (s : Finset ι) (w : ι → ℝ) (a : ι → X) :
    IsFiniteMeasure (dsum s w a) := by
  refine ⟨?_⟩
  unfold dsum
  rw [Measure.finsetSum_apply]
  refine ENNReal.sum_lt_top.2 fun k _ => ?_
  rw [Measure.smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

lemma integrable_dsum {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] {ι : Type*} (s : Finset ι)
    (w : ι → ℝ) (a : ι → X) (f : X → ℝ) : Integrable f (dsum s w a) := by
  unfold dsum
  refine integrable_finsetSum_measure.2 fun k _ => ?_
  refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
  exact (integrable_const (f (a k))).congr (ae_eq_dirac f).symm

lemma integral_dsum {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] {ι : Type*} (s : Finset ι)
    (w : ι → ℝ) (hw : ∀ k, 0 ≤ w k) (a : ι → X) (f : X → ℝ) :
    ∫ x, f x ∂dsum s w a = ∑ k ∈ s, w k * f (a k) := by
  unfold dsum
  rw [integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw k), smul_eq_mul]
  · intro k _
    refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
    exact (integrable_const (f (a k))).congr (ae_eq_dirac f).symm

/-- pi over `Fin 1` of a Dirac sum -/
lemma pi_dsum {ι : Type*} (s : Finset ι) (w : ι → ℝ) (a : ι → ℝ) (A : Set (Fin 1 → ℝ)) (hA : MeasurableSet A) :
    Measure.pi (fun _ : Fin 1 => dsum s w a) A =
      ∑ k ∈ s, ENNReal.ofReal (w k) * A.indicator 1 (fun _ : Fin 1 => a k) := by
  have hmp := (measurePreserving_funUnique (dsum s w a) (Fin 1)).symm
  refine (hmp.measure_preimage_equiv A).symm.trans ?_
  rw [dsum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1

/-- the profile with buyer value `x` and seller cost `y` -/
def pt (x y : ℝ) : Profile (Fin 1) (Fin 1) := (fun _ => x, fun _ => y)

lemma typeMeasure_eq (m : Market (Fin 1) (Fin 1)) (s : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ k, 0 ≤ w k)
    (a b : ℕ → ℝ) (hb : ∀ i, m.buyerLaw i = dsum s w a) (hs : ∀ j, m.sellerLaw j = dsum s w b) :
    typeMeasure m = dsum (s ×ˢ s) (fun p => w p.1 * w p.2) (fun p => pt (a p.1) (b p.2)) := by
  have e1 : m.buyerLaw = fun _ => dsum s w a := funext hb
  have e2 : m.sellerLaw = fun _ => dsum s w b := funext hs
  unfold typeMeasure buyerMeasure sellerMeasure
  rw [e1, e2]
  refine Measure.prod_eq fun A C hA hC => ?_
  rw [pi_dsum s w a A hA, pi_dsum s w b C hC, dsum_apply, Finset.sum_mul_sum, Finset.sum_product]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [ENNReal.ofReal_mul (hw k)]
  simp only [pt, Set.indicator, Set.mem_prod, Pi.one_apply]
  split_ifs <;> simp_all [mul_comm]

end SecondBestMatch.TightAux

open MeasureTheory Set MatchingGFT.TightE
open Classical

namespace SecondBestMatch.TightAux

noncomputable def Tt (N : ℕ) (z : ℝ) (k : ℕ) : ℝ := if k ≤ N then ((k : ℝ) + 1) ^ (z - 1) else 0
noncomputable def wt (N : ℕ) (z : ℝ) (k : ℕ) : ℝ := Tt N z k - Tt N z (k + 1)
noncomputable def av (N : ℕ) (k : ℕ) : ℝ := (k : ℝ) / N
noncomputable def bv (N : ℕ) (k : ℕ) : ℝ := 1 - (k : ℝ) / N

section
variable {N : ℕ} {z : ℝ}

lemma Tt_of_le {k : ℕ} (hk : k ≤ N) : Tt N z k = ((k : ℝ) + 1) ^ (z - 1) := if_pos hk
lemma Tt_of_gt {k : ℕ} (hk : N < k) : Tt N z k = 0 := if_neg (by omega)

lemma wt_pos (hz : z < 1) {k : ℕ} (hk : k ≤ N) : 0 < wt N z k := by
  unfold wt
  rw [Tt_of_le hk]
  rcases Nat.lt_or_ge k N with h | h
  · rw [Tt_of_le (by omega : k + 1 ≤ N)]
    have : ((k + 1 : ℕ) : ℝ) + 1 = ((k : ℝ) + 1) + 1 := by push_cast; ring
    rw [this, sub_pos]
    exact Real.rpow_lt_rpow_of_neg (by positivity) (by linarith) (by linarith)
  · rw [Tt_of_gt (by omega : N < k + 1), sub_zero]; positivity

lemma wt_nonneg (hz : z < 1) (k : ℕ) : 0 ≤ wt N z k := by
  rcases Nat.lt_or_ge N k with h | h
  · unfold wt; rw [Tt_of_gt h, Tt_of_gt (by omega)]; simp
  · exact (wt_pos hz h).le

/-- telescoping of the weights -/
lemma sum_Ico_wt (k : ℕ) (hk : k ≤ N + 1) : ∑ j ∈ Finset.Ico k (N + 1), wt N z j = Tt N z k := by
  have h := Finset.sum_range_sub' (fun i => Tt N z (k + i)) (N + 1 - k)
  rw [Finset.sum_Ico_eq_sum_range]
  simp only [wt]
  have e : k + (N + 1 - k) = N + 1 := by omega
  rw [show (∑ x ∈ Finset.range (N + 1 - k), (Tt N z (k + x) - Tt N z (k + x + 1))) =
    ∑ x ∈ Finset.range (N + 1 - k), (Tt N z (k + x) - Tt N z (k + (x + 1))) from rfl, h, e,
    Tt_of_gt (by omega : N < N + 1), add_zero, sub_zero]

lemma sum_wt : ∑ j ∈ Finset.range (N + 1), wt N z j = 1 := by
  rw [Finset.range_eq_Ico, sum_Ico_wt 0 (by omega), Tt_of_le (Nat.zero_le _)]; simp

lemma tail_wt (k : ℕ) (hk : k ≤ N) :
    (∑ j ∈ Finset.range (N + 1), if k < j then wt N z j else 0) = Tt N z (k + 1) := by
  rw [← Finset.sum_filter]
  have : (Finset.range (N + 1)).filter (fun j => k < j) = Finset.Ico (k + 1) (N + 1) := by
    ext j; simp [Finset.mem_Ico]; omega
  rw [this, sum_Ico_wt (k + 1) (by omega)]

/-- summation by parts -/
lemma sbp (f : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range n, (k : ℝ) * (f k - f (k + 1)) =
      ∑ j ∈ Finset.range n, f (j + 1) - n * f n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]; push_cast; ring

lemma sum_wt_mul :
    ∑ k ∈ Finset.range (N + 1), wt N z k * k = ∑ j ∈ Finset.range N, Tt N z (j + 1) := by
  have h := sbp (Tt N z) (N + 1)
  simp only [wt]
  rw [show (∑ k ∈ Finset.range (N + 1), (Tt N z k - Tt N z (k + 1)) * (k : ℝ)) =
      ∑ k ∈ Finset.range (N + 1), (k : ℝ) * (Tt N z k - Tt N z (k + 1)) from
      Finset.sum_congr rfl fun _ _ => mul_comm _ _, h, Finset.sum_range_succ,
    Tt_of_gt (by omega : N < N + 1)]
  ring

/-- Bernoulli: `(x+1)^z - x^z ≤ z x^(z-1)` -/
lemma rpow_succ_sub_le (hz0 : 0 < z) (hz1 : z < 1) {x : ℝ} (hx : 1 ≤ x) :
    (x + 1) ^ z - x ^ z ≤ z * x ^ (z - 1) := by
  have hx0 : 0 < x := by linarith
  have h1 : x + 1 = x * (1 + 1 / x) := by field_simp
  have hx1 : (0:ℝ) ≤ 1 / x := by positivity
  have hb := rpow_one_add_le_one_add_mul_self (s := 1 / x) (by linarith) hz0.le hz1.le
  rw [h1, Real.mul_rpow hx0.le (by positivity), Real.rpow_sub_one hx0.ne']
  have : x ^ z * (1 + 1 / x) ^ z ≤ x ^ z * (1 + z * (1 / x)) :=
    mul_le_mul_of_nonneg_left hb (by positivity)
  calc x ^ z * (1 + 1 / x) ^ z - x ^ z ≤ x ^ z * (1 + z * (1 / x)) - x ^ z := by linarith
    _ = z * (x ^ z / x) := by field_simp; ring

lemma sum_Tt_lower (hz0 : 0 < z) (hz1 : z < 1) :
    ((N : ℝ) + 2) ^ z - 2 ^ z ≤ z * ∑ j ∈ Finset.range N, Tt N z (j + 1) := by
  have h := Finset.sum_range_sub (fun i : ℕ => ((i : ℝ) + 2) ^ z) N
  simp only [Nat.cast_zero, zero_add] at h
  rw [← h, Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  have hj' : j + 1 ≤ N := by simp at hj; omega
  rw [Tt_of_le hj']
  have hj0 : (0:ℝ) ≤ j := Nat.cast_nonneg j
  have := rpow_succ_sub_le hz0 hz1 (x := (j : ℝ) + 2) (by linarith)
  push_cast
  rw [show (j : ℝ) + 1 + 2 = (j : ℝ) + 2 + 1 by ring, show (j : ℝ) + 1 + 1 = (j : ℝ) + 2 by ring]
  exact this

/-- the virtual-value condition `k w_k ≤ (1-z) T_{k+1}` -/
lemma vv_cond (hz0 : 0 < z) (hz1 : z < 1) {k : ℕ} (hk : k < N) :
    (k : ℝ) * wt N z k ≤ (1 - z) * Tt N z (k + 1) := by
  unfold wt
  rw [Tt_of_le hk.le, Tt_of_le (by omega : k + 1 ≤ N)]
  push_cast
  set r := ((k : ℝ) + 1) ^ (z - 1)
  set s := ((k : ℝ) + 1 + 1) ^ (z - 1)
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hs : 0 < s := by positivity
  -- r = s * ((k+2)/(k+1))^(1-z)
  have hu : r = s * (1 + 1 / ((k : ℝ) + 1)) ^ (1 - z) := by
    have e : 1 + 1 / ((k : ℝ) + 1) = ((k : ℝ) + 1 + 1) / ((k : ℝ) + 1) := by field_simp
    rw [e, Real.div_rpow (by positivity) (by positivity)]
    simp only [r, s]
    rw [mul_div_assoc', ← Real.rpow_add (by positivity)]
    rw [show z - 1 + (1 - z) = 0 by ring, Real.rpow_zero, one_div,
      ← Real.rpow_neg (by positivity), neg_sub]
  have hb := rpow_one_add_le_one_add_mul_self (s := 1 / ((k : ℝ) + 1))
    (by have : (0:ℝ) ≤ 1 / ((k : ℝ) + 1) := by positivity
        linarith) (by linarith : (0:ℝ) ≤ 1 - z) (by linarith : 1 - z ≤ (1:ℝ))
  have hr : r ≤ s * (1 + (1 - z) * (1 / ((k : ℝ) + 1))) := by
    rw [hu]; exact mul_le_mul_of_nonneg_left hb hs.le
  have hkk : (k : ℝ) * (1 / ((k : ℝ) + 1)) ≤ 1 := by
    rw [mul_one_div, div_le_one (by positivity)]; linarith
  have : (k : ℝ) * (r - s) ≤ (1 - z) * s * ((k : ℝ) * (1 / ((k : ℝ) + 1))) := by
    have := mul_le_mul_of_nonneg_left hr hk0
    have e : (k : ℝ) * (s * (1 + (1 - z) * (1 / ((k : ℝ) + 1)))) =
      (k : ℝ) * s + (1 - z) * s * ((k : ℝ) * (1 / ((k : ℝ) + 1))) := by ring
    rw [e] at this
    linarith
  calc (k : ℝ) * (r - s) ≤ (1 - z) * s * ((k : ℝ) * (1 / ((k : ℝ) + 1))) := this
    _ ≤ (1 - z) * s * 1 := by
        apply mul_le_mul_of_nonneg_left hkk; have : 0 ≤ 1 - z := by linarith
        positivity
    _ = (1 - z) * s := by ring

end

end SecondBestMatch.TightAux

open MeasureTheory Set MatchingGFT.TightE
open Classical

namespace SecondBestMatch.TightAux

section dl
variable {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] {ι : Type*}

lemma dsum_eq_univ (s : Finset ι) (w : ι → ℝ) (a : ι → X) (A : Set X) (h : ∀ k ∈ s, a k ∈ A) :
    dsum s w a A = dsum s w a univ := by
  rw [dsum_apply, dsum_apply]
  refine Finset.sum_congr rfl fun k hk => ?_
  simp [Set.indicator, h k hk]

lemma dsum_univ (s : Finset ι) (w : ι → ℝ) (hw : ∀ k, 0 ≤ w k) (a : ι → X) :
    dsum s w a univ = ENNReal.ofReal (∑ k ∈ s, w k) := by
  rw [dsum_apply, ENNReal.ofReal_sum_of_nonneg (fun k _ => hw k)]
  simp

lemma dsum_eq_zero (s : Finset ι) (w : ι → ℝ) (a : ι → X) (A : Set X) (h : ∀ k ∈ s, a k ∉ A) :
    dsum s w a A = 0 := by
  rw [dsum_apply]
  refine Finset.sum_eq_zero fun k hk => ?_
  simp [Set.indicator, h k hk]

lemma dsum_single_pos (s : Finset ι) (w : ι → ℝ) (a : ι → X) {k : ι} (hk : k ∈ s) (hwk : 0 < w k) :
    0 < dsum s w a {a k} := by
  rw [dsum_apply]
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum
    (f := fun j => ENNReal.ofReal (w j) * ({a k} : Set X).indicator 1 (a j)) (fun _ _ => bot_le) hk)
  simp [hwk]

lemma mem_atoms_dsum (s : Finset ι) (w : ι → ℝ) (a : ι → ℝ) {x : ℝ} (hx : x ∈ atoms (dsum s w a)) :
    ∃ k ∈ s, a k = x := by
  by_contra h
  push Not at h
  have h0 : dsum s w a {x} = 0 := dsum_eq_zero s w a {x} (fun k hk => by simpa using h k hk)
  exact hx.ne' h0

end dl

noncomputable def mu (N : ℕ) (z : ℝ) : Measure ℝ := dsum (Finset.range (N + 1)) (wt N z) (av N)
noncomputable def nu (N : ℕ) (z : ℝ) : Measure ℝ := dsum (Finset.range (N + 1)) (wt N z) (bv N)

noncomputable def mkt (N : ℕ) (z : ℝ) : Market (Fin 1) (Fin 1) where
  edges := {(0, 0)}
  family := {∅, {(0, 0)}}
  buyerLaw := fun _ => mu N z
  sellerLaw := fun _ => nu N z

section inst
variable {N : ℕ} {z : ℝ}

lemma mkt_edges : (mkt N z).edges = {(0, 0)} := rfl
lemma mkt_family : (mkt N z).family = {∅, {(0, 0)}} := rfl
lemma mkt_buyer (i : Fin 1) : (mkt N z).buyerLaw i = mu N z := rfl
lemma mkt_seller (j : Fin 1) : (mkt N z).sellerLaw j = nu N z := rfl

lemma av_lt (hN : 0 < N) {j k : ℕ} : av N j < av N k ↔ j < k := by
  unfold av
  rw [div_lt_div_iff_of_pos_right (by exact_mod_cast hN), Nat.cast_lt]

lemma av_inj (hN : 0 < N) {j k : ℕ} : av N j = av N k ↔ j = k := by
  unfold av
  rw [div_left_inj' (by exact_mod_cast hN.ne'), Nat.cast_inj]

lemma bv_lt (hN : 0 < N) {j k : ℕ} : bv N j < bv N k ↔ k < j := by
  unfold bv
  rw [sub_lt_sub_iff_left]
  exact av_lt hN

lemma av_succ (hN : 0 < N) (k : ℕ) : av N (k + 1) = av N k + 1 / N := by
  unfold av; push_cast; rw [add_div]

lemma av_mono {j k : ℕ} (h : j ≤ k) : av N j ≤ av N k := by
  unfold av
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg N)

lemma av_top (hN : 0 < N) : av N N = 1 := by
  unfold av; exact div_self (by exact_mod_cast hN.ne')

lemma bv_eq (k : ℕ) : bv N k = 1 - av N k := rfl

lemma mu_real (hz1 : z < 1) (A : Set ℝ) :
    (mu N z).real A = ∑ j ∈ Finset.range (N + 1), if av N j ∈ A then wt N z j else 0 :=
  dsum_real _ _ (wt_nonneg hz1) _ _

lemma nu_real (hz1 : z < 1) (A : Set ℝ) :
    (nu N z).real A = ∑ j ∈ Finset.range (N + 1), if bv N j ∈ A then wt N z j else 0 :=
  dsum_real _ _ (wt_nonneg hz1) _ _

lemma mu_real_single (hN : 0 < N) (hz1 : z < 1) {k : ℕ} (hk : k ≤ N) :
    (mu N z).real {av N k} = wt N z k := by
  rw [mu_real hz1]
  simp only [Set.mem_singleton_iff, av_inj hN]
  rw [Finset.sum_ite_eq', if_pos (Finset.mem_range.2 (by omega))]

lemma nu_real_single (hN : 0 < N) (hz1 : z < 1) {k : ℕ} (hk : k ≤ N) :
    (nu N z).real {bv N k} = wt N z k := by
  rw [nu_real hz1]
  have : ∀ j, bv N j = bv N k ↔ j = k := fun j => by
    unfold bv; rw [sub_right_inj]; exact av_inj hN
  simp only [Set.mem_singleton_iff, this]
  rw [Finset.sum_ite_eq', if_pos (Finset.mem_range.2 (by omega))]

lemma mu_real_Ioi (hN : 0 < N) (hz1 : z < 1) {k : ℕ} (hk : k ≤ N) :
    (mu N z).real (Ioi (av N k)) = Tt N z (k + 1) := by
  rw [mu_real hz1]
  simp only [Set.mem_Ioi, av_lt hN]
  exact tail_wt k hk

lemma nu_real_Iio (hN : 0 < N) (hz1 : z < 1) {k : ℕ} (hk : k ≤ N) :
    (nu N z).real (Iio (bv N k)) = Tt N z (k + 1) := by
  rw [nu_real hz1]
  simp only [Set.mem_Iio, bv_lt hN]
  exact tail_wt k hk

lemma av_atom (hz1 : z < 1) {k : ℕ} (hk : k ≤ N) : av N k ∈ atoms (mu N z) :=
  dsum_single_pos _ _ _ (Finset.mem_range.2 (by omega)) (wt_pos hz1 hk)

lemma bv_atom (hz1 : z < 1) {k : ℕ} (hk : k ≤ N) : bv N k ∈ atoms (nu N z) :=
  dsum_single_pos _ _ _ (Finset.mem_range.2 (by omega)) (wt_pos hz1 hk)

lemma sInf_ge (hN : 0 < N) (hz1 : z < 1) {k : ℕ} (hk : k < N) :
    av N k + 1 / N ≤ sInf (atoms (mu N z) ∩ Ioi (av N k)) := by
  apply le_csInf (Set.nonempty_of_mem (show av N (k + 1) ∈ atoms (mu N z) ∩ Ioi (av N k) from
    ⟨av_atom hz1 (by omega), (av_lt hN).2 (by omega)⟩))
  rintro x ⟨hx, hxk⟩
  obtain ⟨j, -, rfl⟩ := mem_atoms_dsum (Finset.range (N + 1)) (wt N z) (av N) hx
  have hkj : k < j := (av_lt hN).1 hxk
  rw [← av_succ hN]
  exact av_mono (by omega)

lemma sSup_le' (hN : 0 < N) (hz1 : z < 1) {k : ℕ} (hk : k < N) :
    sSup (atoms (nu N z) ∩ Iio (bv N k)) ≤ bv N k - 1 / N := by
  apply csSup_le (Set.nonempty_of_mem (show bv N (k + 1) ∈ atoms (nu N z) ∩ Iio (bv N k) from
    ⟨bv_atom hz1 (by omega), (bv_lt hN).2 (by omega)⟩))
  rintro x ⟨hx, hxk⟩
  obtain ⟨j, -, rfl⟩ := mem_atoms_dsum (Finset.range (N + 1)) (wt N z) (bv N) hx
  have hkj : k < j := (bv_lt hN).1 hxk
  rw [bv_eq, bv_eq]
  have := av_mono (N := N) (show k + 1 ≤ j by omega)
  rw [av_succ hN] at this
  linarith

lemma key_ratio (hN : 0 < N) (hz0 : 0 < z) (hz1 : z < 1) {k : ℕ} (hk : k < N) :
    (1 + (1 - z) / z) * av N k ≤ (1 - z) / z * (1 / N * Tt N z (k + 1) / wt N z k) := by
  have hw := wt_pos (N := N) hz1 hk.le
  have hv := vv_cond (N := N) hz0 hz1 hk
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have e1 : (1 + (1 - z) / z) * av N k = ((k : ℝ) * wt N z k) * (1 / (z * N * wt N z k)) := by
    unfold av; field_simp; ring
  have e2 : (1 - z) / z * (1 / N * Tt N z (k + 1) / wt N z k) =
      ((1 - z) * Tt N z (k + 1)) * (1 / (z * N * wt N z k)) := by
    field_simp
  rw [e1, e2]
  exact mul_le_mul_of_nonneg_right hv (by positivity)

lemma A_lt (hN : 0 < N) (hz0 : 0 < z) (hz1 : z < 1) {k : ℕ} (hk : k < N) :
    av N k + (1 - z) / z * discVirtualValue (mu N z) (av N k) ≤ 0 := by
  unfold discVirtualValue
  rw [mu_real_Ioi hN hz1 hk.le, mu_real_single hN hz1 hk.le]
  have hD := sInf_ge hN hz1 hk
  have hT : 0 ≤ Tt N z (k + 1) := by
    rw [Tt_of_le (by omega)]; positivity
  have hw := wt_pos (N := N) hz1 hk.le
  have hα : 0 ≤ (1 - z) / z := div_nonneg (by linarith) hz0.le
  have h1 : 1 / N * Tt N z (k + 1) / wt N z k ≤
      (sInf (atoms (mu N z) ∩ Ioi (av N k)) - av N k) * Tt N z (k + 1) / wt N z k :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hT) hw.le
  have h2 := key_ratio hN hz0 hz1 hk
  have h3 := mul_le_mul_of_nonneg_left h1 hα
  nlinarith

lemma A_top (hN : 0 < N) (hz1 : z < 1) :
    av N N + (1 - z) / z * discVirtualValue (mu N z) (av N N) = 1 + (1 - z) / z := by
  unfold discVirtualValue
  rw [mu_real_Ioi hN hz1 le_rfl, Tt_of_gt (by omega : N < N + 1), av_top hN]
  simp

lemma B_lt (hN : 0 < N) (hz0 : 0 < z) (hz1 : z < 1) {k : ℕ} (hk : k < N) :
    1 + (1 - z) / z ≤ bv N k + (1 - z) / z * discVirtualCost (nu N z) (bv N k) := by
  unfold discVirtualCost
  rw [nu_real_Iio hN hz1 hk.le, nu_real_single hN hz1 hk.le]
  have hD := sSup_le' hN hz1 hk
  have hT : 0 ≤ Tt N z (k + 1) := by
    rw [Tt_of_le (by omega)]; positivity
  have hw := wt_pos (N := N) hz1 hk.le
  have hα : 0 ≤ (1 - z) / z := div_nonneg (by linarith) hz0.le
  have h1 : 1 / N * Tt N z (k + 1) / wt N z k ≤
      (bv N k - sSup (atoms (nu N z) ∩ Iio (bv N k))) * Tt N z (k + 1) / wt N z k :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hT) hw.le
  have h2 := key_ratio hN hz0 hz1 hk
  have h3 := mul_le_mul_of_nonneg_left h1 hα
  rw [bv_eq] at h3 ⊢
  nlinarith

lemma B_top (hN : 0 < N) (hz1 : z < 1) :
    bv N N + (1 - z) / z * discVirtualCost (nu N z) (bv N N) = 0 := by
  unfold discVirtualCost
  rw [nu_real_Iio hN hz1 le_rfl, Tt_of_gt (by omega : N < N + 1), bv_eq, av_top hN]
  simp

lemma ell_le (hN : 0 < N) (hz0 : 0 < z) (hz1 : z < 1) {k l : ℕ} (hk : k ≤ N) (hl : l ≤ N) :
    (av N k + (1 - z) / z * discVirtualValue (mu N z) (av N k)) -
      (bv N l + (1 - z) / z * discVirtualCost (nu N z) (bv N l)) ≤
      if (k, l) = (N, N) then 1 + (1 - z) / z else 0 := by
  have hα : 0 ≤ (1 - z) / z := div_nonneg (by linarith) hz0.le
  have hB : 0 ≤ bv N l + (1 - z) / z * discVirtualCost (nu N z) (bv N l) := by
    rcases Nat.lt_or_ge l N with h | h
    · linarith [B_lt hN hz0 hz1 h]
    · rw [show l = N by omega, B_top hN hz1]
  rcases Nat.lt_or_ge k N with h | h
  · have := A_lt hN hz0 hz1 h
    rw [if_neg (by intro e; simp at e; omega)]
    linarith
  · have hkN : k = N := by omega
    rw [hkN, A_top hN hz1]
    rcases Nat.lt_or_ge l N with h' | h'
    · rw [if_neg (by intro e; simp at e; omega)]
      linarith [B_lt hN hz0 hz1 h']
    · have hlN : l = N := by omega
      rw [hlN, if_pos rfl, B_top hN hz1]; simp

end inst

end SecondBestMatch.TightAux

open MeasureTheory Set MatchingGFT.TightE
open Classical

namespace SecondBestMatch.TightAux

section asm
variable {N : ℕ} {z : ℝ}

lemma typeM (hz1 : z < 1) : typeMeasure (mkt N z) =
    dsum (Finset.range (N + 1) ×ˢ Finset.range (N + 1)) (fun p => wt N z p.1 * wt N z p.2)
      (fun p => pt (av N p.1) (bv N p.2)) :=
  typeMeasure_eq (mkt N z) (Finset.range (N + 1)) (wt N z) (wt_nonneg hz1) (av N) (bv N)
    (fun _ => rfl) (fun _ => rfl)

lemma w2_nonneg (hz1 : z < 1) (p : ℕ × ℕ) : 0 ≤ wt N z p.1 * wt N z p.2 :=
  mul_nonneg (wt_nonneg hz1 _) (wt_nonneg hz1 _)

lemma lag_eq (hz1 : z < 1) (q : Profile (Fin 1) (Fin 1) → Finset (Fin 1 × Fin 1) → ℝ) (α : ℝ) :
    ordGFT (mkt N z) q + α * virtGFT (mkt N z) q =
      ∑ p ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1), wt N z p.1 * wt N z p.2 *
        (((av N p.1 + α * discVirtualValue (mu N z) (av N p.1)) -
          (bv N p.2 + α * discVirtualCost (nu N z) (bv N p.2))) *
          edgeProb (mkt N z) q (pt (av N p.1) (bv N p.2)) (0, 0)) := by
  unfold ordGFT virtGFT
  rw [typeM hz1, integral_dsum _ _ (w2_nonneg hz1), integral_dsum _ _ (w2_nonneg hz1),
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [mkt_edges, Finset.sum_singleton, mkt_buyer, mkt_seller]
  simp only [pt]
  ring

lemma supp_prof {k l : ℕ} (hz1 : z < 1) (hk : k ≤ N) (hl : l ≤ N) :
    IsSupportProfile (mkt N z) (pt (av N k) (bv N l)) :=
  ⟨fun _ => av_atom hz1 hk, fun _ => bv_atom hz1 hl⟩

lemma eP_bounds (q : Profile (Fin 1) (Fin 1) → Finset (Fin 1 × Fin 1) → ℝ) (hq : InPolytope (mkt N z) q)
    (t : Profile (Fin 1) (Fin 1)) (ht : IsSupportProfile (mkt N z) t) :
    0 ≤ edgeProb (mkt N z) q t (0, 0) ∧ edgeProb (mkt N z) q t (0, 0) ≤ 1 := by
  unfold edgeProb
  refine ⟨Finset.sum_nonneg fun M _ => hq.nonneg t ht M, ?_⟩
  rw [← hq.sum_one t ht]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun M _ _ => hq.nonneg t ht M)

lemma lag_le (hN : 0 < N) (hz0 : 0 < z) (hz1 : z < 1)
    (q : Profile (Fin 1) (Fin 1) → Finset (Fin 1 × Fin 1) → ℝ) (hq : InPolytope (mkt N z) q) :
    ordGFT (mkt N z) q + (1 - z) / z * virtGFT (mkt N z) q ≤ (1 + (1 - z) / z) * wt N z N ^ 2 := by
  have hα : 0 ≤ (1 - z) / z := div_nonneg (by linarith) hz0.le
  rw [lag_eq hz1]
  calc _ ≤ ∑ p ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1), wt N z p.1 * wt N z p.2 *
        (if p = (N, N) then 1 + (1 - z) / z else 0) := by
        refine Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left ?_ (w2_nonneg hz1 p)
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
        have hk : p.1 ≤ N := by omega
        have hl : p.2 ≤ N := by omega
        have he := ell_le hN hz0 hz1 hk hl
        obtain ⟨e0, e1⟩ := eP_bounds q hq _ (supp_prof hz1 hk hl)
        rw [Prod.mk.eta] at he
        split_ifs at he ⊢ with h
        · nlinarith
        · nlinarith
    _ = (1 + (1 - z) / z) * wt N z N ^ 2 := by
        simp only [mul_ite, mul_zero]
        rw [Finset.sum_ite_eq', if_pos (by simp)]
        ring

noncomputable def dl (k : ℕ) : ℝ := if k = N then 1 else 0

lemma fb_term (hN : 0 < N) {k l : ℕ} :
    dl (N := N) k * av N l + dl (N := N) l * av N k - dl (N := N) k * dl (N := N) l ≤
      ⨆ M : (mkt N z).family, gft (M : Finset (Fin 1 × Fin 1)) (pt (av N k) (bv N l)) := by
  have hb : BddAbove (Set.range fun M : (mkt N z).family =>
      gft (M : Finset (Fin 1 × Fin 1)) (pt (av N k) (bv N l))) := (Set.finite_range _).bddAbove
  have h0 : (0 : ℝ) ≤ ⨆ M : (mkt N z).family, gft (M : Finset (Fin 1 × Fin 1)) (pt (av N k) (bv N l)) := by
    have := le_ciSup hb ⟨∅, by simp [mkt_family]⟩
    simpa [gft] using this
  have h1 : av N k - bv N l ≤
      ⨆ M : (mkt N z).family, gft (M : Finset (Fin 1 × Fin 1)) (pt (av N k) (bv N l)) := by
    have := le_ciSup hb ⟨{(0, 0)}, by simp [mkt_family]⟩
    simpa [gft, pt] using this
  have hbv : bv N l = 1 - av N l := bv_eq l
  unfold dl
  by_cases hk : k = N <;> by_cases hl : l = N
  · have hak : av N k = 1 := by rw [hk]; exact av_top hN
    have hal : av N l = 1 := by rw [hl]; exact av_top hN
    rw [if_pos hk, if_pos hl]; linarith
  · have hak : av N k = 1 := by rw [hk]; exact av_top hN
    rw [if_pos hk, if_neg hl]; linarith
  · have hal : av N l = 1 := by rw [hl]; exact av_top hN
    rw [if_neg hk, if_pos hl]; linarith
  · rw [if_neg hk, if_neg hl]; linarith

lemma fb_ge (hN : 0 < N) (hz1 : z < 1) :
    2 * wt N z N * (∑ k ∈ Finset.range (N + 1), wt N z k * av N k) - wt N z N ^ 2 ≤
      firstBestGFT (mkt N z) := by
  have hd : ∑ k ∈ Finset.range (N + 1), wt N z k * dl (N := N) k = wt N z N := by
    simp [dl, Finset.mem_range]
  unfold firstBestGFT
  rw [typeM hz1, integral_dsum _ _ (w2_nonneg hz1)]
  calc _ = (∑ k ∈ Finset.range (N + 1), wt N z k * dl (N := N) k) *
          (∑ l ∈ Finset.range (N + 1), wt N z l * av N l) +
        (∑ k ∈ Finset.range (N + 1), wt N z k * av N k) *
          (∑ l ∈ Finset.range (N + 1), wt N z l * dl (N := N) l) -
        (∑ k ∈ Finset.range (N + 1), wt N z k * dl (N := N) k) *
          (∑ l ∈ Finset.range (N + 1), wt N z l * dl (N := N) l) := by rw [hd]; ring
    _ = ∑ p ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1), wt N z p.1 * wt N z p.2 *
          (dl (N := N) p.1 * av N p.2 + dl (N := N) p.2 * av N p.1 - dl (N := N) p.1 * dl (N := N) p.2) := by
        rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib,
          ← Finset.sum_sub_distrib, Finset.sum_product]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        ring
    _ ≤ _ := Finset.sum_le_sum fun p _ =>
        mul_le_mul_of_nonneg_left (fb_term hN) (w2_nonneg hz1 p)

lemma E_eq (hN : 0 < N) :
    ∑ k ∈ Finset.range (N + 1), wt N z k * av N k =
      (∑ j ∈ Finset.range N, Tt N z (j + 1)) / N := by
  rw [← sum_wt_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold av; ring

lemma unit_mkt (hN : 0 < N) (hz1 : z < 1) : IsUnitMarket (mkt N z) := by
  have hsum : ∀ (a : ℕ → ℝ), dsum (Finset.range (N + 1)) (wt N z) a univ = 1 := fun a => by
    rw [dsum_univ _ _ (wt_nonneg hz1), sum_wt]; simp
  have hav : ∀ k ∈ Finset.range (N + 1), av N k ∈ Icc (0 : ℝ) 1 := fun k hk => by
    rw [Finset.mem_range] at hk
    refine ⟨by unfold av; positivity, ?_⟩
    rw [← av_top hN]; exact av_mono (by omega)
  have hbv : ∀ k ∈ Finset.range (N + 1), bv N k ∈ Icc (0 : ℝ) 1 := fun k hk => by
    obtain ⟨h0, h1⟩ := hav k hk
    rw [bv_eq]; exact ⟨by linarith, by linarith⟩
  have hprob : ∀ (a : ℕ → ℝ), (∀ k ∈ Finset.range (N + 1), a k ∈ Icc (0 : ℝ) 1) →
      IsTypeLaw (dsum (Finset.range (N + 1)) (wt N z) a) := fun a ha => by
    refine ⟨⟨hsum a⟩, dsum_eq_zero _ _ _ _ fun k hk h => ?_, integrable_dsum _ _ _ _⟩
    have := (ha k hk).1
    exact absurd h (not_lt.2 this)
  refine ⟨⟨?_, ⟨∅, by simp [mkt_family]⟩, ?_, fun _ => hprob _ hav, fun _ => hprob _ hbv⟩,
    fun _ => ?_, fun _ => ?_⟩
  · intro M _
    refine ⟨?_, fun e _ e' _ _ => Subsingleton.elim e e'⟩
    intro x _
    rw [mkt_edges, Finset.mem_singleton]; exact Subsingleton.elim _ _
  · intro M _ M' _
    have : M' ⊆ {(0, 0)} := fun x _ => by rw [Finset.mem_singleton]; exact Subsingleton.elim _ _
    rcases Finset.subset_singleton_iff.1 this with h | h <;> simp [mkt_family, h]
  · show mu N z (Icc 0 1) = 1
    unfold mu; rw [dsum_eq_univ _ _ _ _ hav, hsum]
  · show nu N z (Icc 0 1) = 1
    unfold nu; rw [dsum_eq_univ _ _ _ _ hbv, hsum]

lemma fin_mkt : IsFiniteSupportMarket (mkt N z) := by
  refine ⟨fun _ => ⟨(Finset.range (N + 1)).image (av N), ?_⟩,
    fun _ => ⟨(Finset.range (N + 1)).image (bv N), ?_⟩⟩
  · refine dsum_eq_zero _ _ _ _ fun k hk h => h ?_
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨k, hk, rfl⟩)
  · refine dsum_eq_zero _ _ _ _ fun k hk h => h ?_
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨k, hk, rfl⟩)

/-- the numerical heart -/
lemma key_num (hN : 0 < N) (hz0 : 0 < z) (hzh : z ≤ 1 / 2) (hNb : (4 / z) ^ z⁻¹ ≤ (N : ℝ)) :
    (1 + (1 - z) / z) * wt N z N ^ 2 ≤
      (1 / 2 + z) * (2 * wt N z N * (∑ k ∈ Finset.range (N + 1), wt N z k * av N k) - wt N z N ^ 2) := by
  have hz1 : z < 1 := by linarith
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  set S := ∑ j ∈ Finset.range N, Tt N z (j + 1) with hSdef
  rw [E_eq hN]
  set w := wt N z N with hwdef
  have hw : w = ((N : ℝ) + 1) ^ (z - 1) := by
    rw [hwdef]; unfold wt; rw [Tt_of_le le_rfl, Tt_of_gt (by omega : N < N + 1), sub_zero]
  have hw0 : 0 < w := by rw [hw]; positivity
  set X := ((N : ℝ) + 2) ^ z with hXdef
  have hS : X - 2 ^ z ≤ z * S := sum_Tt_lower hz0 hz1
  have h2z : (2 : ℝ) ^ z ≤ 1 + z := by
    have := rpow_one_add_le_one_add_mul_self (s := 1) (by norm_num) hz0.le hz1.le
    norm_num at this; linarith
  have hX : 4 / z ≤ X := by
    have h1 : ((4 / z) ^ z⁻¹) ^ z ≤ (N : ℝ) ^ z :=
      Real.rpow_le_rpow (by positivity) hNb hz0.le
    rw [Real.rpow_inv_rpow (by positivity) hz0.ne'] at h1
    have h2 : (N : ℝ) ^ z ≤ X := Real.rpow_le_rpow (by positivity) (by linarith) hz0.le
    linarith
  have hu : w * N ≤ X := by
    have e : w * ((N : ℝ) + 1) = ((N : ℝ) + 1) ^ z := by
      rw [hw, Real.rpow_sub_one (by positivity)]; field_simp
    have h1 : w * N ≤ w * ((N : ℝ) + 1) := mul_le_mul_of_nonneg_left (by linarith) hw0.le
    have h2 : ((N : ℝ) + 1) ^ z ≤ X := Real.rpow_le_rpow (by positivity) (by linarith) hz0.le
    linarith
  have hXz : 4 ≤ X * z := by
    have := mul_le_mul_of_nonneg_right hX hz0.le
    rw [div_mul_cancel₀ _ hz0.ne'] at this; exact this
  have h32 : 4 * 1 ≤ (X * z) * (3 / 2 - z) :=
    mul_le_mul hXz (by linarith) (by norm_num) (by linarith)
  have hq : (1 + 2 * z) * (1 + z) ≤ 3 := by nlinarith
  have hu0 : 0 ≤ w * N := by positivity
  have goal' : w * N ≤ (1 + 2 * z) * (z * S) - (1 / 2 + z) * z * (w * N) := by
    have a1 : (1 + 2 * z) * (X - 1 - z) ≤ (1 + 2 * z) * (z * S) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have a2 : (1 + (1 / 2 + z) * z) * (w * N) ≤ (1 + (1 / 2 + z) * z) * X :=
      mul_le_mul_of_nonneg_left hu (by positivity)
    nlinarith
  have e1 : (1 + (1 - z) / z) * w ^ 2 = (w / (z * N)) * (w * N) := by
    field_simp; ring
  have e2 : (w / (z * N)) * ((1 + 2 * z) * (z * S) - (1 / 2 + z) * z * (w * N)) =
      (1 / 2 + z) * (2 * w * (S / N) - w ^ 2) := by
    field_simp
    try ring
  rw [e1, ← e2]
  exact mul_le_mul_of_nonneg_left goal' (by positivity)

end asm

end SecondBestMatch.TightAux

open SecondBestMatch SecondBestMatch.TightAux MatchingGFT.TightE in
theorem solution (ε : ℝ) (hε : 0 < ε) :
    ∃ (α : ℝ) (m : Market (Fin 1) (Fin 1)), 0 ≤ α ∧ m.edges = {(0, 0)} ∧
      m.family = {∅, {(0, 0)}} ∧ IsUnitMarket m ∧ IsFiniteSupportMarket m ∧
      0 < firstBestGFT m ∧
      ∀ q, InPolytope m q → ordGFT m q + α * virtGFT m q ≤ (1 / 2 + ε) * firstBestGFT m := by
  set z := min ε (1 / 2) with hzdef
  have hz0 : 0 < z := lt_min hε (by norm_num)
  have hzh : z ≤ 1 / 2 := min_le_right _ _
  have hzε : z ≤ ε := min_le_left _ _
  have hz1 : z < 1 := by linarith
  set N := ⌈(4 / z) ^ z⁻¹⌉₊ + 1 with hNdef
  have hN : 0 < N := by omega
  have hNb : (4 / z) ^ z⁻¹ ≤ (N : ℝ) := by
    rw [hNdef]; push_cast
    linarith [Nat.le_ceil ((4 / z) ^ z⁻¹)]
  have hα : 0 ≤ (1 - z) / z := div_nonneg (by linarith) hz0.le
  have hw0 : 0 < wt N z N := wt_pos hz1 le_rfl
  have hkey := key_num hN hz0 hzh hNb
  have hfb := fb_ge (z := z) hN hz1
  have hpos : 0 < 2 * wt N z N * (∑ k ∈ Finset.range (N + 1), wt N z k * av N k) - wt N z N ^ 2 := by
    have h1 : 0 < (1 + (1 - z) / z) * wt N z N ^ 2 := by positivity
    by_contra hc
    push Not at hc
    have : (1 / 2 + z) * (2 * wt N z N * (∑ k ∈ Finset.range (N + 1), wt N z k * av N k) -
        wt N z N ^ 2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hc
    linarith
  have hFB : 0 < firstBestGFT (mkt N z) := lt_of_lt_of_le hpos hfb
  refine ⟨(1 - z) / z, mkt N z, hα, rfl, rfl, unit_mkt hN hz1, fin_mkt, hFB, fun q hq => ?_⟩
  calc ordGFT (mkt N z) q + (1 - z) / z * virtGFT (mkt N z) q
      ≤ (1 + (1 - z) / z) * wt N z N ^ 2 := lag_le hN hz0 hz1 q hq
    _ ≤ (1 / 2 + z) * firstBestGFT (mkt N z) :=
        hkey.trans (mul_le_mul_of_nonneg_left hfb (by linarith))
    _ ≤ (1 / 2 + ε) * firstBestGFT (mkt N z) :=
        mul_le_mul_of_nonneg_right (by linarith) hFB.le
