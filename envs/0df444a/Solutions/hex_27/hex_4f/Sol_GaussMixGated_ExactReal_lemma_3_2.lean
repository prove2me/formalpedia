-- Prove2me | solution 1 for GaussMixGated.ExactReal.lemma_3_2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @mathandai2026
-- created : 2026-12-11T10:28:39.90708+00:00
-- url     : https://prove2.me/submissions/e54df090-14cc-4510-b0c2-0b8ebda7b1f2
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_d2.hex_07.Def_GaussMixGated_ExactReal_Jet
import Theorems.hex_10.hex_46.Thm_GaussMixGated_ExactReal_lemma_3_1
import Theorems.hex_81.hex_29.Thm_GaussMixGated_ExactReal_sketch_second_moment
import Theorems.hex_5a.hex_76.Thm_GaussMixGated_ExactReal_sketch_small_ball

/-!
# Lemma 3.2 (A finite gate): reduction to Lemma 3.1 and two facts about one sketch

Zheng–Xie–He, STOC 2027 #36, Lemma 3.2 (PDF p. 10). The source proof bounds the probability that
one sketch is small by `3^q (T/J_F)^{1/4}`, raises it to the eighth power using the independence of
the eight sketches, bounds rejection by Markov's inequality and a union bound, and averages over
the gate input with Lemma 3.1. This file carries out that assembly.

* `ofReal_gateAcceptance`: `α(u) = E_A [P(one sketch accepts at A)^8]` (Tonelli and `Measure.pi_pi`).
* `gateAcceptance_le_K`: the small-ball bound `sketch_small_ball`, raised to the eighth power, and
  `E J_F(A)^{-2} ≤ e^{12q}/M(u)²` (Lemma 3.1) give `α(u) ≤ K_q T²/M(u)²`.
* `one_sub_gateAcceptance_le`: union bound over the eight sketches, Markov with
  `E ‖W(x)‖² = J_F(x)` (`sketch_second_moment`), and `E J_F(A) ≤ 2^q M(u)` (Lemma 3.1).
* `jet_pos`, `momentM_pos`: for `F ≠ 0`, `J_F > 0` and `M(u) > 0` follow from the two sketch facts
  and Lemma 3.1, which also gives integrability of `J_F(A)`.
* `F = 0`: every sketch vanishes, so the gate always accepts.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace GaussMixGated.ExactReal.Lemma32Proof

open GaussMixGated.ExactReal

/-! ### The noise laws are probability measures -/

instance isProbabilityMeasure_gaussVec (n : ℕ) : IsProbabilityMeasure (gaussVec n) := by
  unfold gaussVec; infer_instance

instance isProbabilityMeasure_sketchNoise (n q : ℕ) : IsProbabilityMeasure (sketchNoise n q) := by
  unfold sketchNoise; infer_instance

instance isProbabilityMeasure_gateNoise (n q : ℕ) : IsProbabilityMeasure (gateNoise n q) := by
  unfold gateNoise; infer_instance

/-! ### Continuity of the sketches and measurability of the gate -/

open scoped ContDiff in
/-- Polynomial evaluation is smooth. -/
lemma contDiff_eval {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    ContDiff ℝ ∞ (fun z : Fin n → ℝ => MvPolynomial.eval z p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using (contDiff_const : ContDiff ℝ ∞ (fun _ : Fin n → ℝ => a))
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp => simpa using hp.mul (contDiff_apply ℝ ℝ i)

open scoped ContDiff in
/-- `D^h F_j(x)[y]` is jointly continuous in `(x, y)`. -/
lemma continuous_derivApply {n r : ℕ} (F : PolyMap n r) (h : ℕ) (j : Fin r) :
    Continuous (fun p : (Fin n → ℝ) × (Fin h → Fin n → ℝ) => derivApply F h p.1 j p.2) := by
  have hc : Continuous (iteratedFDeriv ℝ h (fun z : Fin n → ℝ => MvPolynomial.eval z (F j))) :=
    (contDiff_eval (F j)).continuous_iteratedFDeriv (by exact_mod_cast le_top)
  exact (hc.comp continuous_fst).eval continuous_snd

/-- The sketch (16) is jointly continuous in its noise and its input. -/
lemma continuous_sketch {n r : ℕ} (F : PolyMap n r) (q : ℕ) (v : ℝ) :
    Continuous (fun p : SketchNoise n q × (Fin n → ℝ) => sketch F q v p.1.1 p.1.2 p.2) := by
  refine continuous_pi fun j => ?_
  simp only [sketch]
  refine continuous_finsetSum _ fun h _ => ?_
  refine (continuous_const.mul ?_).mul ?_
  · exact (continuous_derivApply F h j).comp
      (continuous_snd.prodMk (continuous_pi fun l => (continuous_apply _).comp
        (continuous_fst.comp continuous_fst)))
  · exact continuous_finsetProd _ fun l _ => (continuous_apply l).comp
      (continuous_snd.comp continuous_fst)

lemma continuous_sqNorm {r : ℕ} : Continuous (fun y : Fin r → ℝ => sqNorm y) := by
  unfold sqNorm; fun_prop

lemma continuous_sqNorm_eval {n r : ℕ} (F : PolyMap n r) :
    Continuous (fun x : Fin n → ℝ => sqNorm (F.eval x)) := by
  unfold sqNorm PolyMap.eval
  exact continuous_finsetSum _ fun j _ => (MvPolynomial.continuous_eval (p := F j)).pow 2

lemma sqNorm_nonneg {r : ℕ} (y : Fin r → ℝ) : 0 ≤ sqNorm y :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The acceptance event of the gate is measurable in (sketches, gate input). -/
lemma measurableSet_gate {n r : ℕ} (F : PolyMap n r) (q : ℕ) (v T : ℝ) :
    MeasurableSet {p : (Fin 8 → SketchNoise n q) × (Fin n → ℝ) | GateAccepts F q v T p.1 p.2} := by
  have hset : {p : (Fin 8 → SketchNoise n q) × (Fin n → ℝ) | GateAccepts F q v T p.1 p.2} =
      ⋂ k : Fin 8, {p | sqNorm (sketch F q v (p.1 k).1 (p.1 k).2 p.2) ≤ T} := by
    ext p; simp [GateAccepts]
  rw [hset]
  refine MeasurableSet.iInter fun k => ?_
  have hin : Continuous (fun p : (Fin 8 → SketchNoise n q) × (Fin n → ℝ) => (p.1 k, p.2)) :=
    ((continuous_apply k).comp continuous_fst).prodMk continuous_snd
  have hc : Continuous (fun p : (Fin 8 → SketchNoise n q) × (Fin n → ℝ) =>
      sqNorm (sketch F q v (p.1 k).1 (p.1 k).2 p.2)) :=
    continuous_sqNorm.comp ((continuous_sketch F q v).comp hin)
  exact measurableSet_le hc.measurable measurable_const

/-- The gate event along measurable maps `ρ` (sketches) and `x` (gate input) is measurable. -/
lemma measurableSet_gateAccepts {α : Type*} [MeasurableSpace α] {n r q : ℕ} (F : PolyMap n r)
    (v T : ℝ) {ρ : α → (Fin 8 → SketchNoise n q)} {x : α → (Fin n → ℝ)}
    (hρ : Measurable ρ) (hx : Measurable x) :
    MeasurableSet {a | GateAccepts F q v T (ρ a) (x a)} := by
  have h := (measurableSet_gate F q v T).preimage (hρ.prodMk hx)
  simpa only [Set.preimage, Set.mem_ofPred_eq] using h

/-- The prior-history event along measurable maps is measurable. -/
lemma measurableSet_history {α : Type*} [MeasurableSpace α] {n : ℕ} {Ω₀ : Type*}
    [MeasurableSpace Ω₀] (H₀ : (Fin n → ℝ) → Ω₀ → Prop)
    (hH₀ : MeasurableSet {p : (Fin n → ℝ) × Ω₀ | H₀ p.1 p.2}) {x : α → (Fin n → ℝ)}
    {R : α → Ω₀} (hx : Measurable x) (hR : Measurable R) :
    MeasurableSet {a | H₀ (x a) (R a)} := by
  have h := hH₀.preimage (hx.prodMk hR)
  simpa only [Set.preimage, Set.mem_ofPred_eq] using h

/-! ### Basic facts -/

lemma continuous_sqNorm_sketch {n r : ℕ} (F : PolyMap n r) (q : ℕ) (v : ℝ) (x : Fin n → ℝ) :
    Continuous (fun ρ : SketchNoise n q => sqNorm (sketch F q v ρ.1 ρ.2 x)) :=
  continuous_sqNorm.comp ((continuous_sketch F q v).comp (continuous_id.prodMk continuous_const))

lemma continuous_jet {n r : ℕ} (F : PolyMap n r) (q : ℕ) (v : ℝ) :
    Continuous (fun x : Fin n → ℝ => jet F q v x) := by
  unfold jet frobSq
  refine continuous_finsetSum _ fun h _ => continuous_const.mul ?_
  refine continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun i _ => ?_
  exact ((continuous_derivApply F h j).comp (continuous_id.prodMk continuous_const)).pow 2

lemma jet_nonneg {n r : ℕ} (F : PolyMap n r) (q : ℕ) {v : ℝ} (hv : 0 ≤ v) (x : Fin n → ℝ) :
    0 ≤ jet F q v x := by
  unfold jet frobSq
  refine Finset.sum_nonneg fun h _ =>
    mul_nonneg (div_nonneg (pow_nonneg hv h) (Nat.cast_nonneg _)) ?_
  exact Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => sq_nonneg _

lemma momentM_nonneg {n r : ℕ} (F : PolyMap n r) (v : ℝ) (u : Fin n → ℝ) : 0 ≤ momentM F v u :=
  integral_nonneg fun _ => sqNorm_nonneg _

lemma Kconst_pos (q : ℕ) : 0 < Kconst q := by
  unfold Kconst; positivity

/-! ### The zero map -/

lemma sketch_zero {n r : ℕ} (q : ℕ) (v : ℝ) (g : Fin q → Fin n → ℝ) (γ : Fin q → ℝ)
    (x : Fin n → ℝ) : sketch (0 : PolyMap n r) q v g γ x = 0 := by
  funext j
  simp [sketch, derivApply, iteratedFDeriv_fun_zero]

lemma momentM_zero {n r : ℕ} (v : ℝ) (u : Fin n → ℝ) : momentM (0 : PolyMap n r) v u = 0 := by
  simp [momentM, PolyMap.eval, sqNorm]

lemma gateAcceptance_zero {n r : ℕ} (q : ℕ) (v T : ℝ) (hT : 0 < T) (u : Fin n → ℝ) :
    gateAcceptance (0 : PolyMap n r) q v T u = 1 := by
  have hset : {p : (Fin n → ℝ) × (Fin 8 → SketchNoise n q) |
      GateAccepts (0 : PolyMap n r) q v T p.2 (u + Real.sqrt v • p.1)} = Set.univ := by
    ext p
    simp [GateAccepts, sketch_zero, sqNorm, hT.le]
  rw [gateAcceptance, hset, probReal_univ]

/-! ### The gate in terms of one sketch -/

lemma measurableSet_oneSketch {n r : ℕ} (F : PolyMap n r) (q : ℕ) (v T : ℝ) (x : Fin n → ℝ) :
    MeasurableSet {ρ : SketchNoise n q | sqNorm (sketch F q v ρ.1 ρ.2 x) ≤ T} :=
  measurableSet_le (continuous_sqNorm_sketch F q v x).measurable measurable_const

/-- Eight independent sketches all accept with probability `P(one sketch accepts)^8`. -/
lemma gateNoise_accepts {n r : ℕ} (F : PolyMap n r) (q : ℕ) (v T : ℝ) (x : Fin n → ℝ) :
    gateNoise n q {ρ | GateAccepts F q v T ρ x} =
      sketchNoise n q {ρ | sqNorm (sketch F q v ρ.1 ρ.2 x) ≤ T} ^ 8 := by
  have hset : {ρ : Fin 8 → SketchNoise n q | GateAccepts F q v T ρ x} =
      Set.pi Set.univ (fun _ => {ρ : SketchNoise n q | sqNorm (sketch F q v ρ.1 ρ.2 x) ≤ T}) := by
    ext ρ; simp [GateAccepts, Set.mem_pi]
  rw [hset, gateNoise, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- `α(u) = E_A [P(one sketch accepts at A)^8]` with `A = u + √v G`. -/
lemma ofReal_gateAcceptance {n r : ℕ} (F : PolyMap n r) (q : ℕ) (v T : ℝ) (u : Fin n → ℝ) :
    ENNReal.ofReal (gateAcceptance F q v T u) =
      ∫⁻ a, sketchNoise n q {ρ | sqNorm (sketch F q v ρ.1 ρ.2 (u + Real.sqrt v • a)) ≤ T} ^ 8
        ∂gaussVec n := by
  have hE : MeasurableSet {p : (Fin n → ℝ) × (Fin 8 → SketchNoise n q) |
      GateAccepts F q v T p.2 (u + Real.sqrt v • p.1)} :=
    measurableSet_gateAccepts F v T
      (ρ := fun p : (Fin n → ℝ) × (Fin 8 → SketchNoise n q) => p.2)
      (x := fun p : (Fin n → ℝ) × (Fin 8 → SketchNoise n q) => u + Real.sqrt v • p.1)
      measurable_snd (by fun_prop)
  rw [gateAcceptance, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _),
    Measure.prod_apply hE]
  exact lintegral_congr fun a => gateNoise_accepts F q v T (u + Real.sqrt v • a)

/-! ### Positivity of `J_F` and `M` for a nonzero `F` -/

/-- For `F ≠ 0`, `J_F(x) > 0`: if `J_F(x) = 0`, the sketch would vanish almost surely
(`sketch_second_moment`) and so be accepted with probability one, while the small-ball bound
`sketch_small_ball` would give probability `0`. -/
lemma jet_pos {n r : ℕ} (F : PolyMap n r) (q : ℕ) (hF : F.DegLE q) (hF0 : F ≠ 0) (v T : ℝ)
    (hv : 0 < v) (hT : 0 < T) (x : Fin n → ℝ) : 0 < jet F q v x := by
  rcases (jet_nonneg F q hv.le x).lt_or_eq with h | h
  · exact h
  exfalso
  have hS := measurableSet_oneSketch F q v T x
  have h2 := sketch_second_moment F q v hv x
  rw [← h, ENNReal.ofReal_zero, lintegral_eq_zero_iff'
    (continuous_sqNorm_sketch F q v x).measurable.ennreal_ofReal.aemeasurable] at h2
  have hae : ∀ᵐ ρ ∂sketchNoise n q,
      ρ ∈ {ρ : SketchNoise n q | sqNorm (sketch F q v ρ.1 ρ.2 x) ≤ T} := by
    filter_upwards [h2] with ρ hρ
    simp only [Pi.zero_apply, ENNReal.ofReal_eq_zero] at hρ
    exact hρ.trans hT.le
  have hone : sketchNoise n q {ρ : SketchNoise n q | sqNorm (sketch F q v ρ.1 ρ.2 x) ≤ T} = 1 :=
    (prob_compl_eq_zero_iff hS).1 (ae_iff.1 hae)
  have hB := sketch_small_ball F q hF hF0 v T hv hT x
  rw [← h, div_zero, Real.zero_rpow (by norm_num), mul_zero, measureReal_def, hone,
    ENNReal.toReal_one] at hB
  exact absurd hB (by norm_num)

/-- For `F ≠ 0`, `M(u) > 0`: otherwise Lemma 3.1 would force `E J_F(A)^{-2} = 0`, although
`J_F > 0` everywhere. -/
lemma momentM_pos {n r : ℕ} (F : PolyMap n r) (q : ℕ) (hF : F.DegLE q) (hF0 : F ≠ 0) (v T : ℝ)
    (hv : 0 < v) (hT : 0 < T) (u : Fin n → ℝ) : 0 < momentM F v u := by
  rcases (momentM_nonneg F v u).lt_or_eq with h | h
  · exact h
  exfalso
  have h3 := (lemma_3_1 F q hF hF0 v hv u).2.2
  rw [← h] at h3
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero,
    ENNReal.ofReal_zero, nonpos_iff_eq_zero] at h3
  have hmeas : Measurable fun g : Fin n → ℝ =>
      ENNReal.ofReal ((jet F q v (u + Real.sqrt v • g))⁻¹ ^ 2) :=
    (((continuous_jet F q v).measurable.comp
      (by fun_prop : Measurable fun g : Fin n → ℝ => u + Real.sqrt v • g)).inv.pow_const
        2).ennreal_ofReal
  rw [lintegral_eq_zero_iff hmeas] at h3
  have hfalse : ∀ᵐ g ∂gaussVec n, False := by
    filter_upwards [h3] with g hg
    simp only [Pi.zero_apply, ENNReal.ofReal_eq_zero] at hg
    have := pow_pos (inv_pos.2 (jet_pos F q hF hF0 v T hv hT (u + Real.sqrt v • g))) 2
    linarith
  have h0 := ae_iff.1 hfalse
  simp at h0

/-! ### (17): `α(u) ≤ K_q T² / M(u)²` -/

lemma pow8_bound {p T J : ℝ} (q : ℕ) (hp0 : 0 ≤ p) (hT : 0 ≤ T) (hJ : 0 ≤ J)
    (hp : p ≤ 3 ^ q * (T / J) ^ (1 / 4 : ℝ)) :
    p ^ 8 ≤ (3 : ℝ) ^ (8 * q) * T ^ 2 * J⁻¹ ^ 2 := by
  have h2 : ((T / J) ^ (1 / 4 : ℝ)) ^ 8 = (T / J) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hT hJ)]
    norm_num
  calc p ^ 8 ≤ (3 ^ q * (T / J) ^ (1 / 4 : ℝ)) ^ 8 := pow_le_pow_left₀ hp0 hp 8
    _ = (3 : ℝ) ^ (8 * q) * T ^ 2 * J⁻¹ ^ 2 := by
      rw [mul_pow, h2, ← pow_mul]
      ring

lemma gateAcceptance_le_K {n r : ℕ} (F : PolyMap n r) (q : ℕ) (hF : F.DegLE q) (hF0 : F ≠ 0)
    (v T : ℝ) (hv : 0 < v) (hT : 0 < T) (u : Fin n → ℝ) :
    gateAcceptance F q v T u ≤ Kconst q * T ^ 2 / momentM F v u ^ 2 := by
  have hK : 0 ≤ Kconst q * T ^ 2 / momentM F v u ^ 2 := by
    have := Kconst_pos q
    positivity
  have h3 : (0 : ℝ) ≤ 3 ^ (8 * q) * T ^ 2 := by positivity
  rw [← ENNReal.ofReal_le_ofReal_iff hK, ofReal_gateAcceptance]
  calc ∫⁻ a, sketchNoise n q {ρ | sqNorm (sketch F q v ρ.1 ρ.2 (u + Real.sqrt v • a)) ≤ T} ^ 8
        ∂gaussVec n
      ≤ ∫⁻ a, ENNReal.ofReal ((3 : ℝ) ^ (8 * q) * T ^ 2) *
          ENNReal.ofReal ((jet F q v (u + Real.sqrt v • a))⁻¹ ^ 2) ∂gaussVec n := by
        refine lintegral_mono fun a => ?_
        have hB := sketch_small_ball F q hF hF0 v T hv hT (u + Real.sqrt v • a)
        have h8 := pow8_bound q measureReal_nonneg hT.le (jet_nonneg F q hv.le _) hB
        rw [← ENNReal.ofReal_mul h3, ← ENNReal.ofReal_toReal (measure_ne_top (sketchNoise n q) _),
          ← ENNReal.ofReal_pow ENNReal.toReal_nonneg]
        exact ENNReal.ofReal_le_ofReal h8
    _ = ENNReal.ofReal ((3 : ℝ) ^ (8 * q) * T ^ 2) *
          ∫⁻ a, ENNReal.ofReal ((jet F q v (u + Real.sqrt v • a))⁻¹ ^ 2) ∂gaussVec n :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal ((3 : ℝ) ^ (8 * q) * T ^ 2) *
          ENNReal.ofReal (Real.exp (12 * q) / momentM F v u ^ 2) := by
        gcongr
        exact (lemma_3_1 F q hF hF0 v hv u).2.2
    _ = ENNReal.ofReal (Kconst q * T ^ 2 / momentM F v u ^ 2) := by
        rw [← ENNReal.ofReal_mul h3]
        congr 1
        unfold Kconst
        ring

/-! ### (18): `1 − α(u) ≤ 8 · 2^q M(u) / T` -/

/-- For a fixed gate input, rejection means one of the eight sketches is large; a union bound and
Markov's inequality with `E ‖W(x)‖² = J_F(x)` bound its probability by `8 J_F(x) / T`. -/
lemma gateNoise_reject_le {n r : ℕ} (F : PolyMap n r) (q : ℕ) (v T : ℝ) (hv : 0 < v)
    (hT : 0 < T) (x : Fin n → ℝ) :
    gateNoise n q {ρ | ¬ GateAccepts F q v T ρ x} ≤
      8 * ENNReal.ofReal (jet F q v x) * (ENNReal.ofReal T)⁻¹ := by
  set B : Set (SketchNoise n q) := {σ | T < sqNorm (sketch F q v σ.1 σ.2 x)} with hB_def
  have hBm : MeasurableSet B :=
    measurableSet_lt measurable_const (continuous_sqNorm_sketch F q v x).measurable
  have hsub : {ρ : Fin 8 → SketchNoise n q | ¬ GateAccepts F q v T ρ x} ⊆
      ⋃ k : Fin 8, Function.eval k ⁻¹' B := by
    intro ρ hρ
    simp only [Set.mem_ofPred_eq, GateAccepts, not_forall, not_le] at hρ
    obtain ⟨k, hk⟩ := hρ
    exact Set.mem_iUnion.2 ⟨k, hk⟩
  have hmarg : ∀ k : Fin 8, gateNoise n q (Function.eval k ⁻¹' B) = sketchNoise n q B := fun k =>
    (measurePreserving_eval (fun _ : Fin 8 => sketchNoise n q) k).measure_preimage
      hBm.nullMeasurableSet
  have hT0 : ENNReal.ofReal T ≠ 0 := (ENNReal.ofReal_pos.2 hT).ne'
  have hmarkov : sketchNoise n q B ≤ ENNReal.ofReal (jet F q v x) * (ENNReal.ofReal T)⁻¹ := by
    calc sketchNoise n q B
        ≤ sketchNoise n q
            {σ | ENNReal.ofReal T ≤ ENNReal.ofReal (sqNorm (sketch F q v σ.1 σ.2 x))} :=
          measure_mono fun σ hσ => ENNReal.ofReal_le_ofReal (le_of_lt hσ)
      _ ≤ (∫⁻ σ, ENNReal.ofReal (sqNorm (sketch F q v σ.1 σ.2 x)) ∂sketchNoise n q) /
            ENNReal.ofReal T :=
          meas_ge_le_lintegral_div
            (continuous_sqNorm_sketch F q v x).measurable.ennreal_ofReal.aemeasurable hT0
            ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal (jet F q v x) * (ENNReal.ofReal T)⁻¹ := by
          rw [sketch_second_moment F q v hv x, div_eq_mul_inv]
  calc gateNoise n q {ρ | ¬ GateAccepts F q v T ρ x}
      ≤ gateNoise n q (⋃ k : Fin 8, Function.eval k ⁻¹' B) := measure_mono hsub
    _ ≤ ∑ k : Fin 8, gateNoise n q (Function.eval k ⁻¹' B) := measure_iUnion_fintype_le _ _
    _ = 8 * sketchNoise n q B := by
        simp only [hmarg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_ofNat]
    _ ≤ 8 * (ENNReal.ofReal (jet F q v x) * (ENNReal.ofReal T)⁻¹) := by gcongr
    _ = 8 * ENNReal.ofReal (jet F q v x) * (ENNReal.ofReal T)⁻¹ := (mul_assoc _ _ _).symm

lemma one_sub_gateAcceptance_le {n r : ℕ} (F : PolyMap n r) (q : ℕ) (hF : F.DegLE q)
    (hF0 : F ≠ 0) (v T : ℝ) (hv : 0 < v) (hT : 0 < T) (u : Fin n → ℝ) :
    1 - gateAcceptance F q v T u ≤ 8 * 2 ^ q * momentM F v u / T := by
  have hE : MeasurableSet {p : (Fin n → ℝ) × (Fin 8 → SketchNoise n q) |
      GateAccepts F q v T p.2 (u + Real.sqrt v • p.1)} :=
    measurableSet_gateAccepts F v T
      (ρ := fun p : (Fin n → ℝ) × (Fin 8 → SketchNoise n q) => p.2)
      (x := fun p : (Fin n → ℝ) × (Fin 8 → SketchNoise n q) => u + Real.sqrt v • p.1)
      measurable_snd (by fun_prop)
  have hsum := measureReal_add_measureReal_compl (μ := (gaussVec n).prod (gateNoise n q)) hE
  rw [probReal_univ] at hsum
  have hcompl : 1 - gateAcceptance F q v T u =
      ((gaussVec n).prod (gateNoise n q)).real {p : (Fin n → ℝ) × (Fin 8 → SketchNoise n q) |
        GateAccepts F q v T p.2 (u + Real.sqrt v • p.1)}ᶜ := by
    rw [gateAcceptance]; linarith
  -- `J_F(A)` is integrable: Lemma 3.1 gives `0 < M(u) ≤ E J_F(A)`
  have hM := momentM_pos F q hF hF0 v T hv hT u
  have hint : Integrable (fun g => jet F q v (u + Real.sqrt v • g)) (gaussVec n) := by
    by_contra hni
    have h1 := (lemma_3_1 F q hF hF0 v hv u).1
    rw [integral_undef hni] at h1
    linarith
  have hJ : ∫⁻ a, ENNReal.ofReal (jet F q v (u + Real.sqrt v • a)) ∂gaussVec n ≤
      ENNReal.ofReal (2 ^ q * momentM F v u) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun _ => jet_nonneg F q hv.le _)]
    exact ENNReal.ofReal_le_ofReal (lemma_3_1 F q hF hF0 v hv u).2.1
  rw [hcompl, measureReal_def]
  refine ENNReal.toReal_le_of_le_ofReal
    (div_nonneg (mul_nonneg (by positivity) hM.le) hT.le) ?_
  rw [Measure.prod_apply hE.compl]
  calc ∫⁻ a, gateNoise n q (Prod.mk a ⁻¹' {p : (Fin n → ℝ) × (Fin 8 → SketchNoise n q) |
          GateAccepts F q v T p.2 (u + Real.sqrt v • p.1)}ᶜ) ∂gaussVec n
      ≤ ∫⁻ a, 8 * ENNReal.ofReal (jet F q v (u + Real.sqrt v • a)) * (ENNReal.ofReal T)⁻¹
          ∂gaussVec n :=
        lintegral_mono fun a => gateNoise_reject_le F q v T hv hT (u + Real.sqrt v • a)
    _ = 8 * (∫⁻ a, ENNReal.ofReal (jet F q v (u + Real.sqrt v • a)) ∂gaussVec n) *
          (ENNReal.ofReal T)⁻¹ := by
        rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hT).ne'),
          lintegral_const_mul' _ _ (by norm_num)]
    _ ≤ 8 * ENNReal.ofReal (2 ^ q * momentM F v u) * (ENNReal.ofReal T)⁻¹ := by gcongr
    _ = ENNReal.ofReal (8 * 2 ^ q * momentM F v u / T) := by
        rw [mul_assoc (8 : ℝ), ENNReal.ofReal_div_of_pos hT, ENNReal.ofReal_mul (p := 8) (by norm_num),
          ENNReal.ofReal_ofNat, div_eq_mul_inv]

end GaussMixGated.ExactReal.Lemma32Proof

open GaussMixGated.ExactReal GaussMixGated.ExactReal.Lemma32Proof

theorem solution {n r : ℕ} (F : PolyMap n r) (q : ℕ) (hF : F.DegLE q) (v T : ℝ) (hv : 0 < v)
    (hT : 0 < T) (u : Fin n → ℝ) :
    (F ≠ 0 → gateAcceptance F q v T u ≤ min 1 (Kconst q * T ^ 2 / momentM F v u ^ 2)) ∧
    gateAcceptance F q v T u * momentM F v u ≤ Real.sqrt (Kconst q) * T ∧
    1 - gateAcceptance F q v T u ≤ 8 * 2 ^ q * momentM F v u / T ∧
    (F = 0 → gateAcceptance F q v T u = 1) := by
  have hα1 : gateAcceptance F q v T u ≤ 1 := measureReal_le_one
  have hM0 := momentM_nonneg F v u
  have hK := Kconst_pos q
  have part1 : F ≠ 0 → gateAcceptance F q v T u ≤ min 1 (Kconst q * T ^ 2 / momentM F v u ^ 2) :=
    fun hF0 => le_min hα1 (gateAcceptance_le_K F q hF hF0 v T hv hT u)
  have part4 : F = 0 → gateAcceptance F q v T u = 1 := by
    rintro rfl
    exact gateAcceptance_zero q v T hT u
  refine ⟨part1, ?_, ?_, part4⟩
  · -- (17), second inequality: `min(M, K_q T²/M) ≤ √K_q T`
    by_cases hF0 : F = 0
    · rw [part4 hF0, hF0, momentM_zero, mul_zero]
      positivity
    · have h1 := gateAcceptance_le_K F q hF hF0 v T hv hT u
      have hMpos := momentM_pos F q hF hF0 v T hv hT u
      by_cases hle : momentM F v u ≤ Real.sqrt (Kconst q) * T
      · calc gateAcceptance F q v T u * momentM F v u ≤ 1 * momentM F v u :=
              mul_le_mul_of_nonneg_right hα1 hM0
          _ ≤ Real.sqrt (Kconst q) * T := by linarith
      · rw [not_le] at hle
        have hsq : Real.sqrt (Kconst q) ^ 2 = Kconst q := Real.sq_sqrt hK.le
        have hMne : momentM F v u ≠ 0 := hMpos.ne'
        calc gateAcceptance F q v T u * momentM F v u
            ≤ Kconst q * T ^ 2 / momentM F v u ^ 2 * momentM F v u :=
              mul_le_mul_of_nonneg_right h1 hM0
          _ = Kconst q * T ^ 2 / momentM F v u := by field_simp
          _ ≤ Real.sqrt (Kconst q) * T := by
              rw [div_le_iff₀ hMpos]
              calc Kconst q * T ^ 2
                  = (Real.sqrt (Kconst q) * T) * (Real.sqrt (Kconst q) * T) := by
                    rw [show (Real.sqrt (Kconst q) * T) * (Real.sqrt (Kconst q) * T) =
                      Real.sqrt (Kconst q) ^ 2 * T ^ 2 by ring, hsq]
                _ ≤ (Real.sqrt (Kconst q) * T) * momentM F v u :=
                    mul_le_mul_of_nonneg_left hle.le (by positivity)
  · -- (18)
    by_cases hF0 : F = 0
    · rw [part4 hF0, sub_self]
      exact div_nonneg (mul_nonneg (by positivity) hM0) hT.le
    · exact one_sub_gateAcceptance_le F q hF hF0 v T hv hT u
