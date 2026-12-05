-- Prove2me | solution 1 for RegretMatching.Main.step_M8
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:48:17.022286+00:00
-- url     : https://prove2.me/submissions/8a343840-d409-49b8-b9b7-0a2359ac0b20

import Mathlib
import Definitions.hex_59.hex_e8.Def_RegretMatching_Main_Setting
import Theorems.hex_1a.hex_77.Thm_RegretMatching_Main_step_M1
import Theorems.hex_8b.hex_6a.Thm_RegretMatching_Main_step_M2
import Theorems.hex_be.hex_8f.Thm_RegretMatching_Main_step_M5
import Theorems.hex_18.hex_52.Thm_RegretMatching_Main_step_M7

open MeasureTheory ProbabilityTheory Filter Topology
open RegretMatching.Main Finset

private lemma sum_recip_sqrt (v : ℕ) :
    ∑ w ∈ Icc 1 v, (1 : ℝ) / Real.sqrt w ≤ 2 * Real.sqrt v := by
  induction v with
  | zero => simp
  | succ n ih =>
    have hI : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
      ext w
      simp only [mem_Icc, mem_insert]
      omega
    have hn : n+1 ∉ Icc 1 n := by simp
    rw [hI, sum_insert hn]
    push_cast
    have hp : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
    have hstep : 1 / Real.sqrt ((n : ℝ)+1) ≤
        2 * (Real.sqrt ((n : ℝ)+1) - Real.sqrt n) := by
      apply (div_le_iff₀ hp).2
      nlinarith only [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n),
        Real.sq_sqrt (show 0 ≤ (n : ℝ)+1 by positivity),
        sq_nonneg (Real.sqrt ((n : ℝ)+1) - Real.sqrt n)]
    linarith

private lemma block_bound (v t : ℕ) (ht : 1 ≤ t) :
    ∑ w ∈ Icc 1 v, ((w : ℝ)^2 / t + 1 / Real.sqrt w) ≤
      (v : ℝ)^3 / t + 2 * Real.sqrt v := by
  rw [sum_add_distrib]
  refine add_le_add ?_ (sum_recip_sqrt v)
  calc
    _ ≤ ∑ _w ∈ Icc 1 v, (v : ℝ)^2 / t := by
      apply sum_le_sum
      intro w hw
      have hle : (w : ℝ) ≤ v := by exact_mod_cast (mem_Icc.mp hw).2
      gcongr
    _ = _ := by simp [nsmul_eq_mul] <;> ring

theorem solution
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {S : ι → Type} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] [∀ i, Nonempty (S i)]
    (u : ι → (∀ i, S i) → ℝ) (M : ι → ℝ) (hM : ∀ i s, |u i s| ≤ M i)
    (μ : ℝ) (hμ : ∀ i, 2 * M i * ((Fintype.card (S i) : ℝ) - 1) < μ)
    (i : ι) :
    ∃ C : ℝ, ∀ (p₁ : ∀ i, S i → ℝ), (∀ i, p₁ i ∈ stdSimplex ℝ (S i)) →
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (play : ℕ → Ω → (∀ i, S i)), IsPlay (rmMixed u μ p₁) P play →
        ∀ (t v : ℕ), 1 ≤ t → 1 ≤ v → ∀ h : Fin t → (∀ i, S i),
          P {ω | hist play t ω = h} ≠ 0 →
          condExpHist P play h (fun ω => ((t + v : ℕ) : ℝ) ^ 2 * rho u i (hist play (t + v) ω))
            ≤ (t : ℝ) ^ 2 * rho u i h + C * ((v : ℝ) ^ 3 + t * Real.sqrt v) := by
  classical
  obtain ⟨L, _, recur⟩ := step_M1 u M hM μ hμ i
  obtain ⟨C, approxLaw⟩ := step_M5 u M hM μ hμ i
  obtain ⟨F, frozen⟩ := step_M7 u M hM μ hμ i
  let A := |C| + |F|
  let B := |μ| * ((Fintype.card (∀ i, S i) : ℝ) * (A * |M i|))
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  refine ⟨4 * B + |L|, ?_⟩
  intro p hp Ω _ P _ play hplay t v ht hv h hh
  have ht' : 0 < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
  let rate (w : ℕ) := (w : ℝ)^2 / t + 1 / Real.sqrt w
  let d (w : ℕ) := ∑ q ∈ (univ : Finset (S i)).offDiag,
    regretR u h i q.1 q.2 * condExpHist P play h (fun ω => regretA u i (play (t+w-1) ω) q.1 q.2)
  have drift (w : ℕ) (hw : 1 ≤ w) : d w ≤ B * rate w := by
    have alphaBound (s : ∀ l, S l) : |alpha u μ P play h i w (s i) s| ≤ A * rate w := by
      let x := alpha u μ P play h i w (s i) s
      let y := alphaHat u μ h (h ⟨t-1, by omega⟩) i w (s i) s
      have hxy : |x-y| ≤ C * ((w : ℝ)^2 / t) := approxLaw p hp Ω P play hplay t w ht hw h hh (s i) s
      have hy : |y| ≤ F / Real.sqrt w := frozen t w ht hw h (s i) s
      have hC : C ≤ A := (le_abs_self C).trans (by dsimp [A]; linarith [abs_nonneg F])
      have hF : F ≤ A := (le_abs_self F).trans (by dsimp [A]; linarith [abs_nonneg C])
      calc
        |x| = |x - y + y| := by rw [sub_add_cancel]
        _ ≤ |x-y| + |y| := abs_add_le _ _
        _ ≤ C * ((w : ℝ)^2 / t) + F / Real.sqrt w := add_le_add hxy hy
        _ ≤ A * ((w : ℝ)^2 / t) + A / Real.sqrt w :=
          add_le_add (mul_le_mul_of_nonneg_right hC (by positivity))
            (div_le_div_of_nonneg_right hF (Real.sqrt_nonneg _))
        _ = A * rate w := by dsimp [rate]; ring
    change (∑ q ∈ (univ : Finset (S i)).offDiag, _) ≤ _
    rw [step_M2 u M hM μ hμ p hp Ω P play hplay i t w ht hw h hh]
    let f (s : ∀ l, S l) := alpha u μ P play h i w (s i) s * u i s
    change μ * (∑ s, f s) ≤ _
    have per (s : ∀ l, S l) : |f s| ≤ A * rate w * |M i| := by
      dsimp only [f]
      rw [abs_mul]
      exact mul_le_mul (alphaBound s) ((hM i s).trans (le_abs_self _)) (abs_nonneg _)
        (mul_nonneg hA (by dsimp [rate]; positivity))
    have hs : |∑ s, f s| ≤ (Fintype.card (∀ l, S l) : ℝ) * (A * rate w * |M i|) := calc
      _ ≤ ∑ s, |f s| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _s : (∀ l, S l), A * rate w * |M i| := sum_le_sum fun s _ => per s
      _ = _ := by simp [nsmul_eq_mul]
    calc
      _ ≤ |μ * ∑ s, f s| := le_abs_self _
      _ = _ := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hs (abs_nonneg μ)
      _ = B * rate w := by dsimp only [B]; ring
  have sumBound : ∑ w ∈ Icc 1 v, d w ≤ B * ((v : ℝ)^3 / t + 2 * Real.sqrt v) := calc
    _ ≤ ∑ w ∈ Icc 1 v, B * rate w := sum_le_sum fun w hw => drift w (mem_Icc.mp hw).1
    _ = B * ∑ w ∈ Icc 1 v, rate w := (mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (block_bound v t ht) hB
  have recBound := recur p hp Ω P play hplay t v ht hv h hh
  apply recBound.trans
  change (t : ℝ)^2 * rho u i h + 2 * t * (∑ w ∈ Icc 1 v, d w) + L * (v : ℝ)^2 ≤ _
  have hv' : (1 : ℝ) ≤ v := by exact_mod_cast hv
  have hpow : (v : ℝ)^2 ≤ (v : ℝ)^3 := by nlinarith only [mul_nonneg (sq_nonneg (v : ℝ)) (sub_nonneg.mpr hv')]
  have hL : L * (v : ℝ)^2 ≤ |L| * (v : ℝ)^3 :=
    mul_le_mul (le_abs_self _) hpow (sq_nonneg _) (abs_nonneg _)
  have hd := mul_le_mul_of_nonneg_left sumBound (show 0 ≤ 2 * (t : ℝ) by positivity)
  have cancel : 2 * (t : ℝ) * (B * ((v : ℝ)^3 / t + 2 * Real.sqrt v)) =
      2 * B * (v : ℝ)^3 + 4 * B * t * Real.sqrt v := by field_simp [ht'.ne']; ring
  rw [cancel] at hd
  linarith only [hd, hL, mul_nonneg hB (show 0 ≤ (v : ℝ)^3 by positivity),
    mul_nonneg (abs_nonneg L) (show 0 ≤ (t : ℝ) * Real.sqrt v by positivity)]
