-- Prove2me | solution 1 for BurkholderDFI.ConvexPhi.eq_14_4
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-14T12:40:58.486794+00:00
-- url     : https://prove2.me/submissions/59c2b875-59bf-47e5-88fe-e38d7c67080e

import Mathlib
import Definitions.hex_6a.hex_1e.Def_BurkholderDFI_ConvexPhi_Davis
set_option autoImplicit false
namespace BurkholderDFI.ConvexPhi
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

lemma maxFnN_succ'' {Ω : Type*} (g : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    BurkholderDFI.SquareFnLp.maxFnN g (n+1) ω =
      BurkholderDFI.SquareFnLp.maxFnN g n ω ⊔ ENNReal.ofReal |g (n+1) ω| := by
  unfold BurkholderDFI.SquareFnLp.maxFnN
  have : Finset.Icc 1 (n+1) = insert (n+1) (Finset.Icc 1 n) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [this, Finset.iSup_insert, sup_comm]

lemma meas_maxFnN {Ω : Type*} [mΩ : MeasurableSpace Ω] (g : ℕ → Ω → ℝ)
    (hg : ∀ n, Measurable (g n)) (n : ℕ) :
    Measurable (BurkholderDFI.SquareFnLp.maxFnN g n) := by
  induction n with
  | zero =>
    have : BurkholderDFI.SquareFnLp.maxFnN g 0 = fun _ => 0 := by
      funext ω; simp [BurkholderDFI.SquareFnLp.maxFnN]
    rw [this]; exact measurable_const
  | succ n ih =>
    have : BurkholderDFI.SquareFnLp.maxFnN g (n+1) =
        fun ω => BurkholderDFI.SquareFnLp.maxFnN g n ω ⊔ ENNReal.ofReal |g (n+1) ω| := by
      funext ω; exact maxFnN_succ'' g n ω
    rw [this]
    exact ih.sup (ENNReal.measurable_ofReal.comp (hg _).abs)

lemma meas_dseq {Ω : Type*} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℕ mΩ} {f : ℕ → Ω → ℝ}
    {P : Measure Ω} (hf : Martingale f ℱ P) (k : ℕ) :
    Measurable (BurkholderDFI.SquareFnLp.dseq f k) := by
  have h : ∀ n, Measurable (f n) := fun n =>
    ((hf.1 n).mono (ℱ.le n)).measurable
  unfold BurkholderDFI.SquareFnLp.dseq
  by_cases h0 : k = 0
  · simp [h0]
  · by_cases h1 : k = 1
    · simp [h1, h]
    · simp only [h0, h1, if_false]; exact (h k).sub (h (k-1))

lemma meas_Z {Ω : Type*} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℕ mΩ} {f : ℕ → Ω → ℝ}
    {P : Measure Ω} (hf : Martingale f ℱ P) (k : ℕ) : Measurable (davisZ f k) := by
  have hd := meas_dseq hf
  have hm := meas_maxFnN _ hd (k-1)
  unfold davisZ
  refine Measurable.ite ?_ (hd k) measurable_const
  exact measurableSet_lt (measurable_const.mul hm.ennreal_toReal) (hd k).abs

lemma meas_Y {Ω : Type*} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℕ mΩ} {f : ℕ → Ω → ℝ}
    {P : Measure Ω} (hf : Martingale f ℱ P) (k : ℕ) : Measurable (davisY f k) := by
  have hd := meas_dseq hf
  have hm := meas_maxFnN _ hd (k-1)
  unfold davisY
  refine Measurable.ite ?_ (hd k) measurable_const
  exact measurableSet_le (hd k).abs (measurable_const.mul hm.ennreal_toReal)

lemma int_d {Ω : Type*} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℕ mΩ} {f : ℕ → Ω → ℝ}
    {P : Measure Ω} (hf : Martingale f ℱ P) (k : ℕ) :
    Integrable (BurkholderDFI.SquareFnLp.dseq f (k+1)) P := by
  cases k with
  | zero =>
    have : BurkholderDFI.SquareFnLp.dseq f 1 = f 1 := by
      funext ω; simp [BurkholderDFI.SquareFnLp.dseq]
    rw [this]; exact hf.integrable 1
  | succ n =>
    have : BurkholderDFI.SquareFnLp.dseq f (n+2) = f (n+2) - f (n+1) := by
      funext ω; simp [BurkholderDFI.SquareFnLp.dseq]
    rw [this]; exact (hf.integrable _).sub (hf.integrable _)

lemma dseq_eq {Ω : Type*} (f : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    BurkholderDFI.SquareFnLp.dseq f k ω = davisY f k ω + davisZ f k ω := by
  unfold davisY davisZ
  by_cases h : |BurkholderDFI.SquareFnLp.dseq f k ω| ≤
      2 * (BurkholderDFI.SquareFnLp.maxFnN (BurkholderDFI.SquareFnLp.dseq f) (k - 1) ω).toReal
  · rw [if_pos h, if_neg (not_lt.2 h)]; simp
  · rw [if_neg h, if_pos (not_le.1 h)]; simp

lemma abs_Z_le {Ω : Type*} (f : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    |davisZ f k ω| ≤ |BurkholderDFI.SquareFnLp.dseq f k ω| := by
  unfold davisZ; split_ifs <;> simp

lemma abs_Y_le {Ω : Type*} (f : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    |davisY f k ω| ≤ |BurkholderDFI.SquareFnLp.dseq f k ω| := by
  unfold davisY; split_ifs <;> simp

lemma Y_one {Ω : Type*} (f : ℕ → Ω → ℝ) : davisY f 1 = 0 := by
  funext ω
  unfold davisY
  simp [BurkholderDFI.SquareFnLp.maxFnN]

lemma step {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {f : ℕ → Ω → ℝ}
    (hf : Martingale f ℱ P) (k : ℕ) :
    ∀ᵐ ω ∂P, ENNReal.ofReal |davisB ℱ P f (k + 1) ω| ≤
      ENNReal.ofReal |davisZ f (k + 1) ω| +
        condLExp (ℱ k) P (fun x => ENNReal.ofReal |davisZ f (k + 1) x|) ω := by
  have hd := int_d hf k
  have hZi : Integrable (davisZ f (k+1)) P :=
    hd.norm.mono' (meas_Z hf _).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by simpa using abs_Z_le f (k+1) ω)
  have hYi : Integrable (davisY f (k+1)) P :=
    hd.norm.mono' (meas_Y hf _).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by simpa using abs_Y_le f (k+1) ω)
  have hL := condLExp_ofReal (μ := P) (ℱ k) hZi.abs
    (Filter.Eventually.of_forall fun ω => abs_nonneg _)
  have hA := abs_condExp_ae_le_condExp_abs (μ := P) (m := ℱ k) (davisZ f (k+1))
  have hB : ∀ᵐ ω ∂P, |(P[davisY f (k+1) | ℱ k]) ω| ≤ (P[fun x => |davisZ f (k+1) x| | ℱ k]) ω := by
    cases k with
    | zero =>
      rw [Y_one]
      have : P[(0 : Ω → ℝ) | ℱ 0] = 0 := condExp_zero
      rw [this]
      filter_upwards [condExp_nonneg (μ := P) (m := ℱ 0)
        (Filter.Eventually.of_forall fun x => abs_nonneg (davisZ f 1 x))] with ω hω
      simpa using hω
    | succ n =>
      have hdn : BurkholderDFI.SquareFnLp.dseq f (n+2) = f (n+2) - f (n+1) := by
        funext ω; simp [BurkholderDFI.SquareFnLp.dseq]
      have hsum : davisY f (n+2) = BurkholderDFI.SquareFnLp.dseq f (n+2) - davisZ f (n+2) := by
        funext ω; have := dseq_eq f (n+2) ω
        show davisY f (n+2) ω = BurkholderDFI.SquareFnLp.dseq f (n+2) ω - davisZ f (n+2) ω
        linarith
      have h1 : P[BurkholderDFI.SquareFnLp.dseq f (n+2) | ℱ (n+1)] =ᵐ[P] 0 := by
        rw [hdn]
        have a := condExp_sub (hf.integrable (n+2)) (hf.integrable (n+1)) (ℱ (n+1)) (μ := P)
        have b := hf.2 (n+1) (n+2) (by omega)
        have c : P[f (n+1) | ℱ (n+1)] = f (n+1) :=
          condExp_of_stronglyMeasurable (ℱ.le _) (hf.1 (n+1)) (hf.integrable _)
        filter_upwards [a, b] with ω h4 h5
        rw [h4]; simp only [Pi.sub_apply, c]; rw [h5]; simp
      rw [hsum]
      have a := condExp_sub (hd) hZi (ℱ (n+1)) (μ := P)
      filter_upwards [a, h1, hA] with ω h4 h5 h6
      rw [h4]; simp only [Pi.sub_apply]; rw [h5]
      have h7 : |(P[davisZ f (n+2) | ℱ (n+1)]) ω| ≤ (P[fun x => |davisZ f (n+2) x| | ℱ (n+1)]) ω := h6
      simpa [abs_sub_comm] using h7
  have hp : ∀ᵐ ω ∂P, 0 ≤ (P[fun x => |davisZ f (k+1) x| | ℱ k]) ω :=
    condExp_nonneg (Filter.Eventually.of_forall fun x => abs_nonneg (davisZ f (k+1) x))
  filter_upwards [hL, hB, hp] with ω h1 h2 hp
  unfold davisB
  simp only [Nat.add_sub_cancel]
  rw [h1]
  have : |davisZ f (k + 1) ω + (P[davisY f (k+1) | ℱ k]) ω| ≤
      |davisZ f (k + 1) ω| + (P[fun x => |davisZ f (k+1) x| | ℱ k]) ω :=
    (abs_add_le _ _).trans (add_le_add_right h2 _)
  calc _ ≤ ENNReal.ofReal (|davisZ f (k + 1) ω| + (P[fun x => |davisZ f (k+1) x| | ℱ k]) ω) :=
        ENNReal.ofReal_le_ofReal this
    _ = _ := ENNReal.ofReal_add (abs_nonneg _) hp

theorem main {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {f : ℕ → Ω → ℝ}
    (hf : Martingale f ℱ P) :
    ∀ᵐ ω ∂P,
      (∑' k : ℕ, ENNReal.ofReal |davisB ℱ P f (k + 1) ω|) ≤
        (∑' k : ℕ, ENNReal.ofReal |davisZ f (k + 1) ω|) +
        (∑' k : ℕ, condLExp (ℱ k) P
          (fun x => ENNReal.ofReal |davisZ f (k + 1) x|) ω) := by
  have h := ae_all_iff.2 (fun k => step hf k)
  filter_upwards [h] with ω hω
  rw [← ENNReal.tsum_add]
  exact ENNReal.tsum_le_tsum hω

end BurkholderDFI.ConvexPhi

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {f : ℕ → Ω → ℝ}
    (hf : Martingale f ℱ P) :
    ∀ᵐ ω ∂P,
      (∑' k : ℕ, ENNReal.ofReal |BurkholderDFI.ConvexPhi.davisB ℱ P f (k + 1) ω|) ≤
        (∑' k : ℕ, ENNReal.ofReal |BurkholderDFI.ConvexPhi.davisZ f (k + 1) ω|) +
        (∑' k : ℕ, condLExp (ℱ k) P
          (fun x => ENNReal.ofReal |BurkholderDFI.ConvexPhi.davisZ f (k + 1) x|) ω) :=
  BurkholderDFI.ConvexPhi.main hf
