-- Prove2me | solution 1 for ProgCorrMFG.Approx.Cpl.frozen_flow_cost_gap
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T07:02:07.502339+00:00
-- url     : https://prove2.me/submissions/e52dd6b7-d1f7-4884-8d72-8b68e0006428

import Mathlib
import Definitions.hex_76.hex_19.Def_ProgCorrMFG_Approx_Model
import Definitions.hex_5a.hex_7d.Def_ProgCorrMFG_Approx_NPlayer
import Definitions.hex_8d.hex_09.Def_ProgCorrMFG_Approx_MFG
import Definitions.hex_54.hex_11.Def_ProgCorrMFG_Approx_FrozenFlow
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

-- ===== Solutions/Cpl/Gen.lean =====

/-! Generic finite-horizon recursions `p (t+1) = step t θ p` and resampling lemmas for
product measures. -/

namespace ProgCorrMFG.Approx.Cpl

open MeasureTheory ProbabilityTheory Filter Topology

section Gen

variable {T : ℕ} {Θ Y : Type}

theorem genPath_succ_of_ne (x₀ : Θ → Y) (step : Fin T → Θ → (Fin (T + 1) → Y) → Y) (θ : Θ)
    (k : ℕ) (j : Fin (T + 1)) (hj : j.1 ≠ k + 1) :
    genPath x₀ step θ (k + 1) j = genPath x₀ step θ k j := by
  simp only [genPath]
  split_ifs with h
  · rw [Function.update_of_ne]
    exact fun h' => hj (by rw [h'])
  · rfl

theorem genPath_stable (x₀ : Θ → Y) (step : Fin T → Θ → (Fin (T + 1) → Y) → Y) (θ : Θ)
    (j : Fin (T + 1)) : ∀ d, genPath x₀ step θ (j.1 + d) j = genPath x₀ step θ j.1 j := by
  intro d
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [← Nat.add_assoc, genPath_succ_of_ne _ _ _ _ _ (by omega), ih]

theorem genPath_le (x₀ : Θ → Y) (step : Fin T → Θ → (Fin (T + 1) → Y) → Y) (θ : Θ)
    (j : Fin (T + 1)) (k : ℕ) (hk : j.1 ≤ k) :
    genPath x₀ step θ k j = genPath x₀ step θ j.1 j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  exact genPath_stable x₀ step θ j d

theorem gen_zero (x₀ : Θ → Y) (step : Fin T → Θ → (Fin (T + 1) → Y) → Y) (θ : Θ) :
    gen x₀ step θ 0 = x₀ θ := by
  unfold gen
  rw [genPath_le x₀ step θ 0 T (by simp)]
  rfl

theorem gen_succ (x₀ : Θ → Y) (step : Fin T → Θ → (Fin (T + 1) → Y) → Y)
    (hstep : NonAntStep step) (θ : Θ) (t : Fin T) :
    gen x₀ step θ t.succ = step t θ (gen x₀ step θ) := by
  unfold gen
  rw [genPath_le x₀ step θ t.succ T (by simp)]
  have : (t.succ : Fin (T + 1)).1 = t.1 + 1 := rfl
  rw [this]
  simp only [genPath, t.2, dite_true]
  have e : (⟨t.1 + 1, by omega⟩ : Fin (T + 1)) = t.succ := rfl
  rw [e, Function.update_self]
  apply hstep
  intro s hs
  have hs' : s.1 ≤ t.1 := hs
  rw [genPath_le x₀ step θ s t.1 hs', genPath_le x₀ step θ s T (by omega)]

theorem gen_unique (x₀ : Θ → Y) (step : Fin T → Θ → (Fin (T + 1) → Y) → Y)
    (hstep : NonAntStep step) (θ : Θ) (s : Fin (T + 1) → Y) (h0 : s 0 = x₀ θ)
    (hs : ∀ t : Fin T, s t.succ = step t θ s) : s = gen x₀ step θ := by
  have key : ∀ n, ∀ j : Fin (T + 1), j.1 ≤ n → s j = gen x₀ step θ j := by
    intro n
    induction n with
    | zero =>
      intro j hj
      obtain rfl : j = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
      rw [h0, gen_zero]
    | succ n ih =>
      intro j hj
      rcases Nat.lt_or_ge j.1 (n + 1) with h | h
      · exact ih j (by omega)
      · have hjT : n < T := by have := j.2; omega
        have ej : j = (⟨n, hjT⟩ : Fin T).succ := Fin.ext (by simp; omega)
        rw [ej, hs, gen_succ x₀ step hstep]
        apply hstep
        intro s' hs'
        exact ih s' hs'
  funext j
  exact key j.1 j le_rfl

/-- Two recursions whose steps agree before time `t` (for every path) and with the same initial
value agree up to time `t`. -/
theorem gen_congr_le (x₀ x₀' : Θ → Y) (step step' : Fin T → Θ → (Fin (T + 1) → Y) → Y)
    (θ θ' : Θ) (k : ℕ) (h0 : x₀ θ = x₀' θ')
    (hs : ∀ s : Fin T, s.1 < k → ∀ p, step s θ p = step' s θ' p) :
    ∀ j : Fin (T + 1), j.1 ≤ k → gen x₀ step θ j = gen x₀' step' θ' j := by
  have key : ∀ n, n ≤ k → ∀ j : Fin (T + 1), genPath x₀ step θ n j = genPath x₀' step' θ' n j := by
    intro n
    induction n with
    | zero => intro _ j; simp [genPath, h0]
    | succ n ih =>
      intro hn j
      simp only [genPath]
      split_ifs with h
      · have e : genPath x₀ step θ n = genPath x₀' step' θ' n := funext (ih (by omega))
        rw [e, hs ⟨n, h⟩ (by simp; omega)]
      · exact ih (by omega) j
  intro j hj
  unfold gen
  rw [genPath_le x₀ step θ j T (by omega), genPath_le x₀' step' θ' j T (by omega)]
  exact key j.1 hj j

variable [MeasurableSpace Θ] [MeasurableSpace Y]

theorem measurable_gen (x₀ : Θ → Y) (step : Fin T → Θ → (Fin (T + 1) → Y) → Y)
    (hx₀ : Measurable x₀)
    (hstep : ∀ t, Measurable (fun q : Θ × (Fin (T + 1) → Y) => step t q.1 q.2)) :
    Measurable (gen x₀ step) := by
  have : ∀ k, Measurable (fun θ => genPath x₀ step θ k) := by
    intro k
    induction k with
    | zero => exact measurable_pi_lambda _ (fun _ => hx₀)
    | succ k ih =>
      by_cases hk : k < T
      · simp only [genPath, hk, dite_true]
        apply measurable_pi_lambda
        intro j
        by_cases hj : j = ⟨k + 1, by omega⟩
        · rw [hj]
          simp only [Function.update_self]
          exact (hstep ⟨k, hk⟩).comp (measurable_id.prodMk ih)
        · simp only [Function.update_of_ne hj]
          exact (measurable_pi_apply _).comp ih
      · simp only [genPath, hk, dite_false]
        exact ih
  exact this T

end Gen

section Resample

variable {δ : Type} [Fintype δ] [DecidableEq δ] {E : δ → Type} [∀ i, MeasurableSpace (E i)]

/-- Resampling one coordinate of a product of probability measures does not change integrals. -/
theorem lintegral_pi_resample (μ : ∀ i, Measure (E i)) [∀ i, IsProbabilityMeasure (μ i)]
    (H : (∀ i, E i) → ENNReal) (hH : Measurable H) (i : δ) :
    ∫⁻ x, H x ∂(Measure.pi μ) =
      ∫⁻ x, ∫⁻ y, H (Function.update x i y) ∂(μ i) ∂(Measure.pi μ) := by
  classical
  have hne : ∀ j, Nonempty (E j) := fun j => by
    have : (μ j) Set.univ ≠ 0 := by simp
    obtain ⟨y, -⟩ := nonempty_of_measure_ne_zero this
    exact ⟨y⟩
  obtain ⟨x₀⟩ : Nonempty (∀ i, E i) := ⟨fun j => (hne j).some⟩
  have hH' : Measurable (fun x => ∫⁻ y, H (Function.update x i y) ∂(μ i)) :=
    Measurable.lintegral_prod_right (hH.comp (measurable_update' (a := i)))
  rw [lintegral_eq_lmarginal_univ x₀, lintegral_eq_lmarginal_univ x₀]
  have hu : (Finset.univ : Finset δ) = insert i (Finset.univ.erase i) := by simp
  rw [hu, lmarginal_insert' _ hH (Finset.notMem_erase i _),
    lmarginal_insert' _ hH' (Finset.notMem_erase i _)]
  congr 1
  funext x
  simp only [Function.update_idem]
  rw [lintegral_const, measure_univ, mul_one]

/-- Resampling coordinate `j` of coordinate `t` of a doubly indexed product. -/
theorem lintegral_pi_pi_resample {τ κ : Type} [Fintype τ] [DecidableEq τ] [Fintype κ]
    [DecidableEq κ] {Z : Type} [MeasurableSpace Z] (ν : Measure Z) [IsProbabilityMeasure ν]
    (H : (τ → κ → Z) → ENNReal) (hH : Measurable H) (t : τ) (j : κ) :
    ∫⁻ x, H x ∂(Measure.pi fun _ : τ => Measure.pi fun _ : κ => ν) =
      ∫⁻ x, ∫⁻ z, H (Function.update x t (Function.update (x t) j z)) ∂ν
        ∂(Measure.pi fun _ : τ => Measure.pi fun _ : κ => ν) := by
  rw [lintegral_pi_resample (fun _ : τ => Measure.pi fun _ : κ => ν) H hH t]
  have hG : Measurable (fun x : τ → κ → Z =>
      ∫⁻ z, H (Function.update x t (Function.update (x t) j z)) ∂ν) := by
    apply Measurable.lintegral_prod_right
    apply hH.comp
    have h1 : Measurable (fun q : (τ → κ → Z) × Z => Function.update (q.1 t) j q.2) :=
      (measurable_update' (a := j)).comp (f := fun q : (τ → κ → Z) × Z => (q.1 t, q.2))
        (((measurable_pi_apply t).comp measurable_fst).prodMk measurable_snd)
    exact (measurable_update' (a := t)).comp (measurable_fst.prodMk h1)
  rw [lintegral_pi_resample (fun _ : τ => Measure.pi fun _ : κ => ν) _ hG t]
  congr 1
  funext x
  -- inner: ∫ v, H(update x t v) = ∫ v ∫ z H(update x t (update v j z))
  have hHv : Measurable (fun v : κ → Z => H (Function.update x t v)) :=
    hH.comp (measurable_update x)
  rw [lintegral_pi_resample (fun _ : κ => ν) _ hHv j]
  simp only [Function.update_self, Function.update_idem]

end Resample

end ProgCorrMFG.Approx.Cpl

-- ===== Solutions/Cpl/Basic.lean =====

namespace ProgCorrMFG.Approx.Cpl

open MeasureTheory ProbabilityTheory unitInterval Filter Topology

theorem distTV_nonneg {X : Type} [Fintype X] (μ μ' : Meas X) : 0 ≤ distTV μ μ' := by
  unfold distTV
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)

theorem distTV_le_one {X : Type} [Fintype X] (μ μ' : Meas X) : distTV μ μ' ≤ 1 := by
  show (1 / 2 : ℝ) * ∑ x, |μ.1 x - μ'.1 x| ≤ 1
  have h1 : ∑ x, μ.1 x = 1 := μ.2.2
  have h2 : ∑ x, μ'.1 x = 1 := μ'.2.2
  have hle : ∑ x, |μ.1 x - μ'.1 x| ≤ ∑ x, (μ.1 x + μ'.1 x) := by
    apply Finset.sum_le_sum
    intro x _
    have a : 0 ≤ μ.1 x := μ.2.1 x
    have b : 0 ≤ μ'.1 x := μ'.2.1 x
    rw [abs_le]; constructor <;> linarith
  rw [Finset.sum_add_distrib, h1, h2] at hle
  linarith

theorem distTV_self {X : Type} [Fintype X] (μ : Meas X) : distTV μ μ = 0 := by
  simp [distTV]

theorem distTV_comm {X : Type} [Fintype X] (μ μ' : Meas X) : distTV μ μ' = distTV μ' μ := by
  unfold distTV
  congr 1
  refine Finset.sum_congr rfl fun x _ => abs_sub_comm _ _

theorem distTV_triangle {X : Type} [Fintype X] (a b c : Meas X) :
    distTV a c ≤ distTV a b + distTV b c := by
  unfold distTV
  rw [← mul_add, ← Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (by norm_num)
  exact abs_sub_le _ _ _

theorem A3_bound {T : ℕ} {X G : Type} [Fintype X] [Nonempty X] [Fintype G] [MeasurableSpace X]
    [MeasurableSpace G] (M : Model T X G) (hA3 : M.A3) :
    ∃ B : ℝ, 0 ≤ B ∧ (∀ t x m g, |M.f t x m g| ≤ B) ∧ ∀ x m, |M.F x m| ≤ B := by
  classical
  obtain ⟨L, hf, hF⟩ := hA3
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  let c : Meas X := ⟨Pi.single x₀ 1, single_mem_stdSimplex ℝ x₀⟩
  let K : ℝ := (∑ q : Fin T × X × G, |M.f q.1 q.2.1 c q.2.2|) + ∑ x, |M.F x c|
  have hK1 : ∀ t x g, |M.f t x c g| ≤ K := by
    intro t x g
    have := Finset.single_le_sum (f := fun q : Fin T × X × G => |M.f q.1 q.2.1 c q.2.2|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ (t, x, g))
    have h2 : 0 ≤ ∑ x, |M.F x c| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    simp only [K]; linarith
  have hK2 : ∀ x, |M.F x c| ≤ K := by
    intro x
    have := Finset.single_le_sum (f := fun x => |M.F x c|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ x)
    have h2 : 0 ≤ ∑ q : Fin T × X × G, |M.f q.1 q.2.1 c q.2.2| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    simp only [K]; linarith
  have hLd : ∀ m, L * distTV m c ≤ |L| := by
    intro m
    have h0 := distTV_nonneg m c
    have h1 := distTV_le_one m c
    calc L * distTV m c ≤ |L| * distTV m c :=
          mul_le_mul_of_nonneg_right (le_abs_self L) h0
      _ ≤ |L| * 1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg L)
      _ = |L| := mul_one _
  refine ⟨K + |L|, ?_, ?_, ?_⟩
  · have := hK2 x₀
    have := abs_nonneg (M.F x₀ c)
    have := abs_nonneg L
    linarith
  · intro t x m g
    have h1 := hf t x g m c
    have h2 := abs_sub_abs_le_abs_sub (M.f t x m g) (M.f t x c g)
    have := hK1 t x g
    have := hLd m
    linarith
  · intro x m
    have h1 := hF x m c
    have h2 := abs_sub_abs_le_abs_sub (M.F x m) (M.F x c)
    have := hK2 x
    have := hLd m
    linarith

/-- (A3) with a nonnegative constant. -/
theorem A3_nonneg {T : ℕ} {X G : Type} [Fintype X] [MeasurableSpace X] [MeasurableSpace G]
    (M : Model T X G) (hA3 : M.A3) :
    ∃ L : ℝ, 0 ≤ L ∧ (∀ (t : Fin T) (x : X) (g : G) (m m' : Meas X),
      |M.f t x m g - M.f t x m' g| ≤ L * distTV m m') ∧
    ∀ (x : X) (m m' : Meas X), |M.F x m - M.F x m'| ≤ L * distTV m m' := by
  obtain ⟨L, hf, hF⟩ := hA3
  refine ⟨|L|, abs_nonneg L, fun t x g m m' => (hf t x g m m').trans ?_,
    fun x m m' => (hF x m m').trans ?_⟩ <;>
  exact mul_le_mul_of_nonneg_right (le_abs_self L) (distTV_nonneg _ _)

theorem finite_empMeas (X : Type) [Fintype X] (n : ℕ) (hn : 1 ≤ n) : Finite (EmpMeas X n) := by
  classical
  have hle : ∀ (m : EmpMeas X n) (y : X), m.1.1 y ≤ 1 := by
    intro m y
    have h1 : ∑ x, m.1.1 x = 1 := m.1.2.2
    have := Finset.single_le_sum (f := fun x => m.1.1 x) (fun x _ => m.1.2.1 x) (Finset.mem_univ y)
    simpa [h1] using this
  let f : EmpMeas X n → (X → Fin (n + 1)) := fun m y =>
    ⟨⌊m.1.1 y * n⌋₊, by
      have h1 : m.1.1 y * n ≤ n := by
        have := hle m y
        have hn' : (0 : ℝ) ≤ n := by positivity
        nlinarith
      have : ⌊m.1.1 y * n⌋₊ ≤ n := Nat.floor_le_of_le h1
      omega⟩
  refine Finite.of_injective f ?_
  intro m m' hmm
  apply Subtype.ext; apply Subtype.ext
  funext y
  have h := congrFun hmm y
  simp only [f, Fin.mk.injEq] at h
  obtain ⟨k, hk⟩ := m.2
  obtain ⟨k', hk'⟩ := m'.2
  have e1 : m.1.1 y * n = k y := hk y
  have e2 : m'.1.1 y * n = k' y := hk' y
  rw [e1, e2, Nat.floor_natCast, Nat.floor_natCast] at h
  have hn0 : (n : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have : m.1.1 y * n = m'.1.1 y * n := by rw [e1, e2, h]
  exact mul_right_cancel₀ hn0 this

section Emp

variable {X : Type} [Fintype X] [DecidableEq X]

theorem empOthers_apply {N : ℕ} (hN : 2 ≤ N) (x : Fin N → X) (j : Fin N) (y : X) :
    ((empOthers x j).1 : X → ℝ) y =
      (∑ k ∈ Finset.univ.erase j, if x k = y then (1 : ℝ) else 0) / ((N - 1 : ℕ) : ℝ) := by
  simp only [empOthers, hN, ↓reduceDIte]
  rfl

/-- Changing the states of some of the other players moves the empirical measure by at most
the fraction of changed players. -/
theorem distTV_empOthers_le {N : ℕ} (hN : 2 ≤ N) (x x' : Fin N → X) (j : Fin N) :
    distTV (empOthers x j).1 (empOthers x' j).1 ≤
      (∑ k ∈ Finset.univ.erase j, if x k = x' k then (0 : ℝ) else 1) / ((N - 1 : ℕ) : ℝ) := by
  have hpos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < N - 1 by omega)
  unfold distTV
  simp only [empOthers_apply hN]
  have key : ∀ y, |(∑ k ∈ Finset.univ.erase j, if x k = y then (1 : ℝ) else 0) /
      ((N - 1 : ℕ) : ℝ) - (∑ k ∈ Finset.univ.erase j, if x' k = y then (1 : ℝ) else 0) /
      ((N - 1 : ℕ) : ℝ)| ≤ (∑ k ∈ Finset.univ.erase j,
        |(if x k = y then (1 : ℝ) else 0) - (if x' k = y then (1 : ℝ) else 0)|) /
          ((N - 1 : ℕ) : ℝ) := by
    intro y
    rw [← sub_div, abs_div, abs_of_pos hpos, ← Finset.sum_sub_distrib]
    exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hpos.le
  calc (1 / 2 : ℝ) * ∑ y, |_ - _| ≤ (1 / 2 : ℝ) * ∑ y, (∑ k ∈ Finset.univ.erase j,
        |(if x k = y then (1 : ℝ) else 0) - (if x' k = y then (1 : ℝ) else 0)|) /
          ((N - 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => key y) (by norm_num)
    _ = (∑ k ∈ Finset.univ.erase j, (1 / 2 : ℝ) * ∑ y,
        |(if x k = y then (1 : ℝ) else 0) - (if x' k = y then (1 : ℝ) else 0)|) /
          ((N - 1 : ℕ) : ℝ) := by
        rw [← Finset.sum_div, Finset.sum_comm, ← Finset.mul_sum]
        ring
    _ = _ := by
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases h : x k = x' k
        · simp [h]
        · rw [if_neg h]
          have : ∑ y, |(if x k = y then (1 : ℝ) else 0) - (if x' k = y then (1 : ℝ) else 0)| =
              2 := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (x k)),
              ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm h, Finset.mem_univ (x' k)⟩)]
            rw [Finset.sum_eq_zero]
            · simp [h, Ne.symm h]; norm_num
            · intro y hy
              simp only [Finset.mem_erase] at hy
              simp [Ne.symm hy.1, Ne.symm hy.2.1]
          rw [this]; norm_num

end Emp

/-- The modulus `ω` of (A2): `ω(d) ≤ ω(η) + d/η`. -/
theorem omega_le {ω : ℝ → ℝ} (hmono : MonotoneOn ω (Set.Ici 0))
    (hb : ∀ s, 0 ≤ s → 0 ≤ ω s ∧ ω s ≤ 1) {η d : ℝ} (hη : 0 < η) (hd : 0 ≤ d) :
    ω d ≤ ω η + d / η := by
  rcases le_or_gt d η with h | h
  · have := hmono (Set.mem_Ici.mpr hd) (Set.mem_Ici.mpr hη.le) h
    have : 0 ≤ d / η := div_nonneg hd hη.le
    linarith
  · have h1 := (hb d hd).2
    have h2 := (hb η hη.le).1
    have : 1 ≤ d / η := by rw [le_div_iff₀ hη]; linarith
    linarith

/-- Given `c n → 0`, there is a choice of `η n > 0` with `ω(η n) + c n / η n → 0`. -/
theorem omega_choice {ω : ℝ → ℝ}
    (hlim : Tendsto ω (𝓝[>] 0) (𝓝 0)) {c : ℕ → ℝ} (hc0 : ∀ n, 0 ≤ c n)
    (hc : Tendsto c atTop (𝓝 0)) :
    ∃ η : ℕ → ℝ, (∀ n, 0 < η n) ∧ Tendsto (fun n => ω (η n) + c n / η n) atTop (𝓝 0) := by
  refine ⟨fun n => Real.sqrt (c n) + 1 / ((n : ℝ) + 1), fun n => by positivity, ?_⟩
  have hs : Tendsto (fun n => Real.sqrt (c n)) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp hc
    rw [Real.sqrt_zero] at this
    exact this
  have h1 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hη : Tendsto (fun n : ℕ => Real.sqrt (c n) + 1 / ((n : ℝ) + 1)) atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨by simpa using hs.add h1, Eventually.of_forall fun n => ?_⟩
    simp only [Set.mem_Ioi]
    positivity
  have hω := hlim.comp hη
  have hq : Tendsto (fun n => c n / (Real.sqrt (c n) + 1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => div_nonneg (hc0 n) (by positivity)) (fun n => ?_) hs
    have hpos : 0 < Real.sqrt (c n) + 1 / ((n : ℝ) + 1) := by positivity
    rw [div_le_iff₀ hpos]
    have e : c n = Real.sqrt (c n) * Real.sqrt (c n) := (Real.mul_self_sqrt (hc0 n)).symm
    have : 0 ≤ Real.sqrt (c n) := Real.sqrt_nonneg _
    have : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
    nlinarith
  simpa using hω.add hq

end ProgCorrMFG.Approx.Cpl

-- ===== Solutions/Cpl/Canon.lean =====

/-! The canonical sample space of the `N`-player game with a frozen flow `m`, and the three
coupled state processes used in the proofs of (6.2) and (6.3). -/


namespace ProgCorrMFG.Approx.Cpl

open MeasureTheory ProbabilityTheory unitInterval Filter Topology

section Defs

variable {T : ℕ} {X G S : Type} [Fintype X] [DecidableEq X] {N : ℕ} [NeZero N]
variable (M : Model T X G)

theorem ctrl_nonAnt (A : S → Strat T X G) (g : Dev T X G S N) (t : Fin T) (θ : Th T X S N)
    (p p' : Fin (T + 1) → Fin N → X) (h : ∀ s : Fin (T + 1), s ≤ t.castSucc → p s = p' s)
    (j : Fin N) : ctrl A g t θ p j = ctrl A g t θ p' j := by
  unfold ctrl
  split_ifs
  · apply (g t (θ.2.2.1 t) (θ.2.2.2 0)).2
    intro s hs
    rw [h s hs]
    exact ⟨rfl, rfl⟩
  · rw [h t.castSucc le_rfl]

theorem stepBar_nonAnt (m : Flow T X) (A : S → Strat T X G) :
    NonAntStep (stepBar (N := N) M m A) := by
  intro t θ p p' h
  funext j
  simp only [stepBar, h t.castSucc le_rfl]

theorem stepAct_nonAnt (A : S → Strat T X G) (g : Dev T X G S N) :
    NonAntStep (stepAct M A g) := by
  intro t θ p p' h
  funext j
  simp only [stepAct, h t.castSucc le_rfl, ctrl_nonAnt A g t θ p p' h j]

theorem stepHat_nonAnt (m : Flow T X) (A : S → Strat T X G) (g : Dev T X G S N) :
    NonAntStep (stepHat M m A g) := by
  intro t θ p p' h
  funext j
  simp only [stepHat, h t.castSucc le_rfl, ctrl_nonAnt A g t θ p p' h j]

theorem xbar_zero (m : Flow T X) (A : S → Strat T X G) (θ : Th T X S N) :
    xbar M m A θ 0 = θ.2.1 := gen_zero _ _ _

theorem xact_zero (A : S → Strat T X G) (g : Dev T X G S N) (θ : Th T X S N) :
    xact M A g θ 0 = θ.2.1 := gen_zero _ _ _

theorem xhat_zero (m : Flow T X) (A : S → Strat T X G) (g : Dev T X G S N) (θ : Th T X S N) :
    xhat M m A g θ 0 = θ.2.1 := gen_zero _ _ _

theorem xbar_succ (m : Flow T X) (A : S → Strat T X G) (θ : Th T X S N) (t : Fin T) (j : Fin N) :
    xbar M m A θ t.succ j = M.Ψ t (xbar M m A θ t.castSucc j) (m t.castSucc)
      (A (θ.2.2.2 j) t (xbar M m A θ t.castSucc j)) (θ.1 t j) := by
  unfold xbar
  rw [gen_succ _ _ (stepBar_nonAnt M m A)]
  rfl

theorem xact_succ (A : S → Strat T X G) (g : Dev T X G S N) (θ : Th T X S N) (t : Fin T)
    (j : Fin N) :
    xact M A g θ t.succ j = M.Ψ t (xact M A g θ t.castSucc j)
      (empOthers (xact M A g θ t.castSucc) j).1 (ctrl A g t θ (xact M A g θ) j) (θ.1 t j) := by
  unfold xact
  rw [gen_succ _ _ (stepAct_nonAnt M A g)]
  rfl

theorem xhat_succ (m : Flow T X) (A : S → Strat T X G) (g : Dev T X G S N) (θ : Th T X S N)
    (t : Fin T) (j : Fin N) :
    xhat M m A g θ t.succ j = M.Ψ t (xhat M m A g θ t.castSucc j)
      (if j = 0 then m t.castSucc else (empOthers (xhat M m A g θ t.castSucc) j).1)
      (ctrl A g t θ (xhat M m A g θ) j) (θ.1 t j) := by
  unfold xhat
  rw [gen_succ _ _ (stepHat_nonAnt M m A g)]
  rfl

/-- Updating the time-`t` noises does not change the processes up to time `t`. -/
theorem xbar_update (m : Flow T X) (A : S → Strat T X G) (θ : Th T X S N) (t : Fin T)
    (v : Fin N → I) (s : Fin (T + 1)) (hs : s ≤ t.castSucc) :
    xbar M m A (Function.update θ.1 t v, θ.2) s = xbar M m A θ s := by
  unfold xbar
  refine gen_congr_le (fun θ : Th T X S N => θ.2.1) (fun θ : Th T X S N => θ.2.1) (stepBar M m A)
    (stepBar M m A) (Function.update θ.1 t v, θ.2) θ t.1 rfl (fun s' hs' p => ?_) s hs
  have : s' ≠ t := fun h => by rw [h] at hs'; exact lt_irrefl _ hs'
  funext j
  show M.Ψ _ _ _ _ ((Function.update θ.1 t v) s' j) = M.Ψ _ _ _ _ (θ.1 s' j)
  rw [Function.update_of_ne this]

theorem xact_update (A : S → Strat T X G) (g : Dev T X G S N) (θ : Th T X S N) (t : Fin T)
    (v : Fin N → I) (s : Fin (T + 1)) (hs : s ≤ t.castSucc) :
    xact M A g (Function.update θ.1 t v, θ.2) s = xact M A g θ s := by
  unfold xact
  refine gen_congr_le (fun θ : Th T X S N => θ.2.1) (fun θ : Th T X S N => θ.2.1) (stepAct M A g)
    (stepAct M A g) (Function.update θ.1 t v, θ.2) θ t.1 rfl (fun s' hs' p => ?_) s hs
  have : s' ≠ t := fun h => by rw [h] at hs'; exact lt_irrefl _ hs'
  funext j
  show M.Ψ _ _ _ _ ((Function.update θ.1 t v) s' j) = M.Ψ _ _ _ _ (θ.1 s' j)
  rw [Function.update_of_ne this]
  rfl

theorem xhat_update (m : Flow T X) (A : S → Strat T X G) (g : Dev T X G S N) (θ : Th T X S N)
    (t : Fin T) (v : Fin N → I) (s : Fin (T + 1)) (hs : s ≤ t.castSucc) :
    xhat M m A g (Function.update θ.1 t v, θ.2) s = xhat M m A g θ s := by
  unfold xhat
  refine gen_congr_le (fun θ : Th T X S N => θ.2.1) (fun θ : Th T X S N => θ.2.1) (stepHat M m A g)
    (stepHat M m A g) (Function.update θ.1 t v, θ.2) θ t.1 rfl (fun s' hs' p => ?_) s hs
  have : s' ≠ t := fun h => by rw [h] at hs'; exact lt_irrefl _ hs'
  funext j
  show M.Ψ _ _ _ _ ((Function.update θ.1 t v) s' j) = M.Ψ _ _ _ _ (θ.1 s' j)
  rw [Function.update_of_ne this]
  rfl

/-- The full paths (all times) are needed by the controls; the path up to time `t` is unchanged. -/
theorem xact_update_path (A : S → Strat T X G) (g : Dev T X G S N) (θ : Th T X S N) (t : Fin T)
    (v : Fin N → I) :
    ctrl A g t (Function.update θ.1 t v, θ.2) (xact M A g (Function.update θ.1 t v, θ.2)) =
      ctrl A g t θ (xact M A g θ) := by
  funext j
  have := ctrl_nonAnt A g t (Function.update θ.1 t v, θ.2)
    (xact M A g (Function.update θ.1 t v, θ.2)) (xact M A g θ)
    (fun s hs => xact_update M A g θ t v s hs) j
  rw [this]
  rfl

end Defs

section Meas

variable {T : ℕ} {X G S : Type} [Fintype X] [DecidableEq X] [MeasurableSpace X]
  [DiscreteMeasurableSpace X] [Fintype G] [MeasurableSpace G] [DiscreteMeasurableSpace G]
  [MeasurableSpace S] {N : ℕ} [NeZero N]

theorem countable_compN (n : ℕ) (hn : 1 ≤ n) (t : Fin T) : Countable (CompN T X G n t) := by
  haveI : Finite (EmpMeas X n) := finite_empMeas X n hn
  unfold CompN; infer_instance

theorem measurable_strat_eval (t : Fin T) :
    Measurable (fun q : Strat T X G × X => q.1 t q.2) :=
  measurable_from_prod_countable_left (fun x => (measurable_pi_apply x).comp (measurable_pi_apply t))

variable (M : Model T X G)

theorem measurable_ctrl (hN : 2 ≤ N) (A : S → Strat T X G) (hA : Measurable A)
    (g : Dev T X G S N) (hg : ∀ t, Measurable (fun q : I × S => g t q.1 q.2)) (t : Fin T)
    (j : Fin N) :
    Measurable (fun q : Th T X S N × (Fin (T + 1) → Fin N → X) => ctrl A g t q.1 q.2 j) := by
  haveI : Countable (CompN T X G (N - 1) t) := countable_compN (N - 1) (by omega) t
  unfold ctrl
  split_ifs
  · have hev : Measurable (fun r : CompN T X G (N - 1) t × (Fin (T + 1) → Fin N → X) =>
        r.1.1 (fun s => r.2 s 0) (fun s => empOthers (r.2 s) 0)) :=
      measurable_from_prod_countable_left (fun _ => measurable_from_top)
    refine hev.comp (f := fun q : Th T X S N × (Fin (T + 1) → Fin N → X) =>
      (g t (q.1.2.2.1 t) (q.1.2.2.2 0), q.2)) (Measurable.prodMk ?_ measurable_snd)
    exact (hg t).comp (f := fun q : Th T X S N × (Fin (T + 1) → Fin N → X) =>
      (q.1.2.2.1 t, q.1.2.2.2 0)) (by fun_prop)
  · exact (measurable_strat_eval t).comp (f := fun q : Th T X S N × (Fin (T + 1) → Fin N → X) =>
      (A (q.1.2.2.2 j), q.2 t.castSucc j)) ((hA.comp (by fun_prop)).prodMk (by fun_prop))

theorem measurable_emp_path (j : Fin N) (s : Fin (T + 1)) :
    Measurable (fun p : Fin (T + 1) → Fin N → X => (empOthers (p s) j).1) :=
  measurable_of_countable _

theorem measurable_stepAct (hΨ : M.PsiMeasurable) (hN : 2 ≤ N) (A : S → Strat T X G)
    (hA : Measurable A) (g : Dev T X G S N) (hg : ∀ t, Measurable (fun q : I × S => g t q.1 q.2))
    (t : Fin T) :
    Measurable (fun q : Th T X S N × (Fin (T + 1) → Fin N → X) => stepAct M A g t q.1 q.2) := by
  apply measurable_pi_lambda
  intro j
  exact (hΨ t).comp (f := fun q : Th T X S N × (Fin (T + 1) → Fin N → X) =>
    (q.2 t.castSucc j, (empOthers (q.2 t.castSucc) j).1, ctrl A g t q.1 q.2 j, q.1.1 t j))
    ((by fun_prop : Measurable fun q : Th T X S N × (Fin (T + 1) → Fin N → X) => q.2 t.castSucc j).prodMk
      (((measurable_emp_path j t.castSucc).comp measurable_snd).prodMk
        ((measurable_ctrl hN A hA g hg t j).prodMk (by fun_prop))))

theorem measurable_stepHat (hΨ : M.PsiMeasurable) (hN : 2 ≤ N) (m : Flow T X)
    (A : S → Strat T X G)
    (hA : Measurable A) (g : Dev T X G S N) (hg : ∀ t, Measurable (fun q : I × S => g t q.1 q.2))
    (t : Fin T) :
    Measurable (fun q : Th T X S N × (Fin (T + 1) → Fin N → X) => stepHat M m A g t q.1 q.2) := by
  apply measurable_pi_lambda
  intro j
  have hm : Measurable (fun q : Th T X S N × (Fin (T + 1) → Fin N → X) =>
      (if j = 0 then m t.castSucc else (empOthers (q.2 t.castSucc) j).1)) := by
    split_ifs
    · exact measurable_const
    · exact (measurable_emp_path j t.castSucc).comp measurable_snd
  exact (hΨ t).comp (f := fun q : Th T X S N × (Fin (T + 1) → Fin N → X) =>
    (q.2 t.castSucc j, (if j = 0 then m t.castSucc else (empOthers (q.2 t.castSucc) j).1),
      ctrl A g t q.1 q.2 j, q.1.1 t j))
    ((by fun_prop : Measurable fun q : Th T X S N × (Fin (T + 1) → Fin N → X) => q.2 t.castSucc j).prodMk
      (hm.prodMk ((measurable_ctrl hN A hA g hg t j).prodMk (by fun_prop))))

theorem measurable_stepBar (hΨ : M.PsiMeasurable) (m : Flow T X) (A : S → Strat T X G)
    (hA : Measurable A) (t : Fin T) :
    Measurable (fun q : Th T X S N × (Fin (T + 1) → Fin N → X) => stepBar M m A t q.1 q.2) := by
  apply measurable_pi_lambda
  intro j
  exact (hΨ t).comp (f := fun q : Th T X S N × (Fin (T + 1) → Fin N → X) =>
    (q.2 t.castSucc j, m t.castSucc, A (q.1.2.2.2 j) t (q.2 t.castSucc j), q.1.1 t j))
    ((by fun_prop : Measurable fun q : Th T X S N × (Fin (T + 1) → Fin N → X) => q.2 t.castSucc j).prodMk
      (measurable_const.prodMk (((measurable_strat_eval t).comp (f := fun q : Th T X S N × (Fin (T + 1) → Fin N → X) =>
      (A (q.1.2.2.2 j), q.2 t.castSucc j)) ((hA.comp (by fun_prop)).prodMk (by fun_prop))).prodMk
        (by fun_prop))))

theorem measurable_xbar (hΨ : M.PsiMeasurable) (m : Flow T X) (A : S → Strat T X G)
    (hA : Measurable A) : Measurable (xbar (N := N) M m A) :=
  measurable_gen _ _ (by fun_prop) (measurable_stepBar M hΨ m A hA)

theorem measurable_xact (hΨ : M.PsiMeasurable) (hN : 2 ≤ N) (A : S → Strat T X G)
    (hA : Measurable A) (g : Dev T X G S N) (hg : ∀ t, Measurable (fun q : I × S => g t q.1 q.2)) :
    Measurable (xact M A g) :=
  measurable_gen _ _ (by fun_prop) (measurable_stepAct M hΨ hN A hA g hg)

theorem measurable_xhat (hΨ : M.PsiMeasurable) (hN : 2 ≤ N) (m : Flow T X) (A : S → Strat T X G)
    (hA : Measurable A) (g : Dev T X G S N) (hg : ∀ t, Measurable (fun q : I × S => g t q.1 q.2)) :
    Measurable (xhat M m A g) :=
  measurable_gen _ _ (by fun_prop) (measurable_stepHat M hΨ hN m A hA g hg)

end Meas

end ProgCorrMFG.Approx.Cpl

-- ===== Solutions/Cpl/Resample.lean =====


namespace ProgCorrMFG.Approx.Cpl

open MeasureTheory ProbabilityTheory unitInterval Filter Topology

variable {T : ℕ} {X S : Type} [MeasurableSpace X] [MeasurableSpace S] {N : ℕ}

/-- Resample the time-`t` noise of player `j`. -/
theorem lintegral_PTh_resample (m₀ : Measure X) [IsProbabilityMeasure m₀] (lam : Measure S)
    [IsProbabilityMeasure lam] (H : Th T X S N → ENNReal) (hH : Measurable H) (t : Fin T)
    (j : Fin N) :
    ∫⁻ θ, H θ ∂(PTh m₀ lam N) =
      ∫⁻ θ, ∫⁻ z, H (Function.update θ.1 t (Function.update (θ.1 t) j z), θ.2) ∂(volume : Measure I)
        ∂(PTh m₀ lam N) := by
  unfold PTh
  have hG : Measurable (fun θ : Th T X S N =>
      ∫⁻ z, H (Function.update θ.1 t (Function.update (θ.1 t) j z), θ.2) ∂(volume : Measure I)) := by
    apply Measurable.lintegral_prod_right
    apply hH.comp
    refine Measurable.prodMk ?_ (measurable_snd.comp measurable_fst)
    have h1 : Measurable (fun q : Th T X S N × I => Function.update (q.1.1 t) j q.2) :=
      (measurable_update' (a := j)).comp (f := fun q : Th T X S N × I => (q.1.1 t, q.2))
        (((measurable_pi_apply t).comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd)
    exact (measurable_update' (a := t)).comp ((measurable_fst.comp measurable_fst).prodMk h1)
  rw [lintegral_prod_symm _ hH.aemeasurable, lintegral_prod_symm _ hG.aemeasurable]
  congr 1
  funext y
  exact lintegral_pi_pi_resample (volume : Measure I) (fun x => H (x, y))
    (hH.comp (measurable_id.prodMk measurable_const)) t j

/-- Resample all time-`t` noises. -/
theorem lintegral_PTh_resample_slice (m₀ : Measure X) [IsProbabilityMeasure m₀] (lam : Measure S)
    [IsProbabilityMeasure lam] (H : Th T X S N → ENNReal) (hH : Measurable H) (t : Fin T) :
    ∫⁻ θ, H θ ∂(PTh m₀ lam N) =
      ∫⁻ θ, ∫⁻ v, H (Function.update θ.1 t v, θ.2)
        ∂(Measure.pi fun _ : Fin N => (volume : Measure I)) ∂(PTh m₀ lam N) := by
  unfold PTh
  have hG : Measurable (fun θ : Th T X S N =>
      ∫⁻ v, H (Function.update θ.1 t v, θ.2) ∂(Measure.pi fun _ : Fin N => (volume : Measure I))) := by
    apply Measurable.lintegral_prod_right
    apply hH.comp
    refine Measurable.prodMk ?_ (measurable_snd.comp measurable_fst)
    exact (measurable_update' (a := t)).comp ((measurable_fst.comp measurable_fst).prodMk
      measurable_snd)
  rw [lintegral_prod_symm _ hH.aemeasurable, lintegral_prod_symm _ hG.aemeasurable]
  congr 1
  funext y
  exact lintegral_pi_resample (fun _ : Fin T => Measure.pi fun _ : Fin N => (volume : Measure I))
    (fun x => H (x, y)) (hH.comp (measurable_id.prodMk measurable_const)) t


/-- One step of the coupling: the probability that the dynamics driven by two measures disagree,
for a fresh noise, is bounded by the expected modulus of (A2) 1). -/
theorem psi_disagree_le {G : Type} [Fintype X] [DiscreteMeasurableSpace X] [MeasurableSpace G]
    (M : Model T X G) (hΨ : M.PsiMeasurable) (ω : ℝ → ℝ)
    (hω : ∀ (t : Fin T) (x : X) (g : G) (m m' : Meas X),
      (volume : Measure I) {z | M.Ψ t x m g z ≠ M.Ψ t x m' g z} ≤ ENNReal.ofReal (ω (distTV m m')))
    (m₀ : Measure X) [IsProbabilityMeasure m₀] (lam : Measure S) [IsProbabilityMeasure lam]
    (t : Fin T) (j : Fin N) (Y : Th T X S N → X × Meas X × Meas X × G) (hY : Measurable Y)
    (hinv : ∀ θ z, Y (Function.update θ.1 t (Function.update (θ.1 t) j z), θ.2) = Y θ) :
    PTh m₀ lam N {θ | M.Ψ t (Y θ).1 (Y θ).2.1 (Y θ).2.2.2 (θ.1 t j) ≠
        M.Ψ t (Y θ).1 (Y θ).2.2.1 (Y θ).2.2.2 (θ.1 t j)} ≤
      ∫⁻ θ, ENNReal.ofReal (ω (distTV (Y θ).2.1 (Y θ).2.2.1)) ∂(PTh m₀ lam N) := by
  set D := {θ : Th T X S N | M.Ψ t (Y θ).1 (Y θ).2.1 (Y θ).2.2.2 (θ.1 t j) ≠
        M.Ψ t (Y θ).1 (Y θ).2.2.1 (Y θ).2.2.2 (θ.1 t j)} with hDdef
  have h1 : Measurable (fun θ : Th T X S N => M.Ψ t (Y θ).1 (Y θ).2.1 (Y θ).2.2.2 (θ.1 t j)) :=
    (hΨ t).comp (f := fun θ : Th T X S N => ((Y θ).1, (Y θ).2.1, (Y θ).2.2.2, θ.1 t j))
      (by fun_prop)
  have h2 : Measurable (fun θ : Th T X S N => M.Ψ t (Y θ).1 (Y θ).2.2.1 (Y θ).2.2.2 (θ.1 t j)) :=
    (hΨ t).comp (f := fun θ : Th T X S N => ((Y θ).1, (Y θ).2.2.1, (Y θ).2.2.2, θ.1 t j))
      (by fun_prop)
  have hD : MeasurableSet D := (measurableSet_eq_fun h1 h2).compl
  rw [← lintegral_indicator_one hD,
    lintegral_PTh_resample m₀ lam (D.indicator 1) ((measurable_const.indicator hD)) t j]
  refine lintegral_mono fun θ => ?_
  have e : ∀ z, D.indicator (1 : Th T X S N → ENNReal)
      (Function.update θ.1 t (Function.update (θ.1 t) j z), θ.2) =
      {z | M.Ψ t (Y θ).1 (Y θ).2.1 (Y θ).2.2.2 z ≠ M.Ψ t (Y θ).1 (Y θ).2.2.1 (Y θ).2.2.2 z}.indicator
        (1 : I → ENNReal) z := by
    intro z
    have hz : (Function.update θ.1 t (Function.update (θ.1 t) j z), θ.2) ∈ D ↔
        z ∈ {z | M.Ψ t (Y θ).1 (Y θ).2.1 (Y θ).2.2.2 z ≠ M.Ψ t (Y θ).1 (Y θ).2.2.1 (Y θ).2.2.2 z} := by
      rw [hDdef]; simp only [Set.mem_setOf_eq, hinv θ z, Function.update_self]
    by_cases h : z ∈ {z | M.Ψ t (Y θ).1 (Y θ).2.1 (Y θ).2.2.2 z ≠ M.Ψ t (Y θ).1 (Y θ).2.2.1 (Y θ).2.2.2 z}
    · rw [Set.indicator_of_mem (hz.mpr h), Set.indicator_of_mem h]; rfl
    · rw [Set.indicator_of_notMem (fun h' => h (hz.mp h')), Set.indicator_of_notMem h]
  simp_rw [e]
  rw [lintegral_indicator_one]
  · exact hω _ _ _ _ _
  · have h1' : Measurable (fun z : I => M.Ψ t (Y θ).1 (Y θ).2.1 (Y θ).2.2.2 z) :=
      (hΨ t).comp (f := fun z : I => ((Y θ).1, (Y θ).2.1, (Y θ).2.2.2, z)) (by fun_prop)
    have h2' : Measurable (fun z : I => M.Ψ t (Y θ).1 (Y θ).2.2.1 (Y θ).2.2.2 z) :=
      (hΨ t).comp (f := fun z : I => ((Y θ).1, (Y θ).2.2.1, (Y θ).2.2.2, z)) (by fun_prop)
    exact (measurableSet_eq_fun h1' h2').compl

end ProgCorrMFG.Approx.Cpl

-- ===== Solutions/Cpl/Product.lean =====


/-! The frozen-flow processes `X̄^j` are independent: their joint law is a product, and their
empirical measures satisfy a weak law of large numbers. -/

namespace ProgCorrMFG.Approx.Cpl

open MeasureTheory ProbabilityTheory unitInterval Filter Topology

variable {T : ℕ} {X G S : Type} [Fintype X] [DecidableEq X] [MeasurableSpace X]
  [DiscreteMeasurableSpace X] [Fintype G] [MeasurableSpace G] [DiscreteMeasurableSpace G]
  [MeasurableSpace S]

theorem sum_trans (M : Model T X G) (hΨ : M.PsiMeasurable) (m : Flow T X) (φ : Strat T X G)
    (t : Fin T) (x : X) : ∑ x', trans M m φ t x x' = 1 := by
  unfold trans
  have hm : ∀ x', MeasurableSet {z : I | M.Ψ t x (m t.castSucc) (φ t x) z = x'} := fun x' =>
    (hΨ t).comp (f := fun z : I => (x, m t.castSucc, φ t x, z)) (by fun_prop)
      (measurableSet_singleton x')
  rw [← measure_biUnion_finset (fun a _ b _ hab => ?_) (fun x' _ => hm x')]
  · have : (⋃ x' ∈ (Finset.univ : Finset X), {z : I | M.Ψ t x (m t.castSucc) (φ t x) z = x'}) =
        Set.univ := by
      ext z; simp
    rw [this, measure_univ]
  · exact Set.disjoint_left.mpr fun z h1 h2 => hab (h1.symm.trans h2)

theorem sum_piRec (M : Model T X G) (hΨ : M.PsiMeasurable) (m₀ : Measure X)
    [IsProbabilityMeasure m₀] (m : Flow T X) (φ : Strat T X G) (k : ℕ) :
    ∑ x, piRec M m₀ m φ k x = 1 := by
  induction k with
  | zero =>
    simp only [piRec]
    rw [sum_measure_singleton, Finset.coe_univ, measure_univ]
  | succ k ih =>
    simp only [piRec]
    split_ifs with h
    · rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, sum_trans M hΨ, mul_one, ih]
    · exact ih

theorem piRec_le_one (M : Model T X G) (hΨ : M.PsiMeasurable) (m₀ : Measure X)
    [IsProbabilityMeasure m₀] (m : Flow T X) (φ : Strat T X G) (k : ℕ) (x : X) :
    piRec M m₀ m φ k x ≤ 1 := by
  rw [← sum_piRec M hΨ m₀ m φ k]
  exact Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ x)

section Prod

variable {N : ℕ} [NeZero N]

/-- The joint state/strategy vector of the frozen-flow processes. -/
noncomputable def Vbar (M : Model T X G) (m : Flow T X) (A : S → Strat T X G) (t : Fin (T + 1))
    (θ : Th T X S N) : Fin N → X × Strat T X G :=
  fun k => (xbar M m A θ t k, A (θ.2.2.2 k))

theorem measurable_Vbar (M : Model T X G) (hΨ : M.PsiMeasurable) (m : Flow T X)
    (A : S → Strat T X G) (hA : Measurable A) (t : Fin (T + 1)) :
    Measurable (Vbar (N := N) M m A t) := by
  apply measurable_pi_lambda
  intro k
  exact (((measurable_pi_apply k).comp (measurable_pi_apply t)).comp (measurable_xbar M hΨ m A hA)).prodMk
    (hA.comp (f := fun θ : Th T X S N => θ.2.2.2 k) (by fun_prop))

/-- Product formula for the law of the frozen-flow processes. -/
theorem Vbar_law (M : Model T X G) (hΨ : M.PsiMeasurable) (m₀ : Measure X)
    [IsProbabilityMeasure m₀] (lam : Measure S) [IsProbabilityMeasure lam] (m : Flow T X)
    (A : S → Strat T X G) (hA : Measurable A) (k : ℕ) (hk : k < T + 1)
    (y : Fin N → X × Strat T X G) :
    PTh m₀ lam N (Vbar M m A ⟨k, hk⟩ ⁻¹' {y}) =
      ∏ i, lam (A ⁻¹' {(y i).2}) * piRec M m₀ m (y i).2 k (y i).1 := by
  classical
  induction k generalizing y with
  | zero =>
    have hset : Vbar M m A ⟨0, hk⟩ ⁻¹' {y} =
        (Set.univ : Set (Fin T → Fin N → I)) ×ˢ ((Set.univ.pi fun i => {(y i).1}) ×ˢ
          ((Set.univ : Set (Fin T → I)) ×ˢ (Set.univ.pi fun i => A ⁻¹' {(y i).2}))) := by
      ext θ
      have h0 : xbar M m A θ ⟨0, hk⟩ = θ.2.1 := xbar_zero M m A θ
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Vbar, h0, Set.mem_prod, Set.mem_univ,
        Set.mem_pi, true_and, funext_iff, Prod.ext_iff]
      constructor
      · intro h; exact ⟨fun i _ => (h i).1, fun i _ => (h i).2⟩
      · intro h i; exact ⟨h.1 i trivial, h.2 i trivial⟩
    rw [hset]
    unfold PTh
    rw [Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi]
    simp only [measure_univ, one_mul, piRec]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => mul_comm _ _
  | succ k ih =>
    have hkT : k < T := by omega
    set t : Fin T := ⟨k, hkT⟩ with ht
    have hts : (⟨k + 1, hk⟩ : Fin (T + 1)) = t.succ := rfl
    have htc : (⟨k, by omega⟩ : Fin (T + 1)) = t.castSucc := rfl
    have hV : Measurable (Vbar (N := N) M m A t.succ) := measurable_Vbar M hΨ m A hA _
    have hVc : Measurable (Vbar (N := N) M m A t.castSucc) := measurable_Vbar M hΨ m A hA _
    have hmeas : MeasurableSet (Vbar (N := N) M m A t.succ ⁻¹' {y}) :=
      hV (measurableSet_singleton y)
    rw [hts, ← lintegral_indicator_one hmeas,
      lintegral_PTh_resample_slice m₀ lam ((Vbar M m A t.succ ⁻¹' {y}).indicator 1)
      (measurable_const.indicator hmeas) t]
    -- the inner integral is a product of transition probabilities
    let r : X × Strat T X G → X × Strat T X G → ENNReal := fun b c =>
      if b.2 = c.2 then trans M m b.2 t b.1 c.1 else 0
    have inner : ∀ θ : Th T X S N, ∫⁻ v, (Vbar M m A t.succ ⁻¹' {y}).indicator 1
        (Function.update θ.1 t v, θ.2) ∂(Measure.pi fun _ : Fin N => (volume : Measure I)) =
        ∏ i, r (Vbar M m A t.castSucc θ i) (y i) := by
      intro θ
      have hset : {v : Fin N → I | (Function.update θ.1 t v, θ.2) ∈ Vbar M m A t.succ ⁻¹' {y}} =
          Set.univ.pi fun i => {z : I | A (θ.2.2.2 i) = (y i).2 ∧
            M.Ψ t (xbar M m A θ t.castSucc i) (m t.castSucc)
              (A (θ.2.2.2 i) t (xbar M m A θ t.castSucc i)) z = (y i).1} := by
        ext v
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_pi,
          Set.mem_univ, true_implies]
        rw [funext_iff]
        refine forall_congr' fun i => ?_
        simp only [Vbar, Prod.ext_iff]
        rw [xbar_succ, xbar_update M m A θ t v t.castSucc le_rfl]
        dsimp only
        rw [Function.update_self]
        exact and_comm
      have hmv : MeasurableSet {v : Fin N → I | (Function.update θ.1 t v, θ.2) ∈
          Vbar M m A t.succ ⁻¹' {y}} :=
        hmeas.preimage ((measurable_update θ.1 (a := t)).prodMk measurable_const)
      calc ∫⁻ v, (Vbar M m A t.succ ⁻¹' {y}).indicator 1 (Function.update θ.1 t v, θ.2)
            ∂(Measure.pi fun _ : Fin N => (volume : Measure I))
          = (Measure.pi fun _ : Fin N => (volume : Measure I))
              {v : Fin N → I | (Function.update θ.1 t v, θ.2) ∈ Vbar M m A t.succ ⁻¹' {y}} := by
            rw [← lintegral_indicator_one hmv]
            rfl
        _ = ∏ i, r (Vbar M m A t.castSucc θ i) (y i) := by
            rw [hset, Measure.pi_pi]
            refine Finset.prod_congr rfl fun i _ => ?_
            by_cases h : A (θ.2.2.2 i) = (y i).2
            · simp only [r, Vbar, h, if_true]
              unfold trans
              congr 1
              ext z
              simp [h]
            · simp only [r, Vbar, h, if_false, false_and, Set.setOf_false, measure_empty]
    simp_rw [inner]
    -- integrate a function of the finite-valued `Vbar`
    have hfun : ∫⁻ θ, ∏ i, r (Vbar M m A t.castSucc θ i) (y i) ∂(PTh m₀ lam N) =
        ∑ y' : Fin N → X × Strat T X G, (∏ i, r (y' i) (y i)) *
          PTh m₀ lam N (Vbar M m A t.castSucc ⁻¹' {y'}) := by
      rw [← lintegral_map (f := fun y' : Fin N → X × Strat T X G => ∏ i, r (y' i) (y i))
        (measurable_of_countable _) hVc, lintegral_fintype]
      refine Finset.sum_congr rfl fun y' _ => ?_
      rw [Measure.map_apply hVc (measurableSet_singleton _)]
    rw [hfun]
    have ih' := fun y' => ih (by omega) y'
    rw [htc] at ih'
    simp_rw [ih']
    simp_rw [← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun i (b : X × Strat T X G) =>
      r b (y i) * (lam (A ⁻¹' {b.2}) * piRec M m₀ m b.2 k b.1))]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [piRec, hkT, dite_true]
    rw [← Finset.univ_product_univ, Finset.sum_product, Finset.sum_comm]
    rw [Finset.sum_eq_single (y i).2]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [r, if_true]
      ring
    · intro b _ hb
      refine Finset.sum_eq_zero fun x _ => ?_
      simp [r, hb]
    · simp

end Prod

end ProgCorrMFG.Approx.Cpl

-- ===== Solutions/Cpl/LLN.lean =====


namespace ProgCorrMFG.Approx.Cpl

open MeasureTheory ProbabilityTheory unitInterval Filter Topology

variable {T : ℕ} {X G S : Type} [Fintype X] [DecidableEq X] [MeasurableSpace X]
  [DiscreteMeasurableSpace X] [Fintype G] [MeasurableSpace G] [DiscreteMeasurableSpace G]
  [MeasurableSpace S] {N : ℕ} [NeZero N]

/-- The one-player law of (state, strategy) at time `t`. -/
noncomputable def qlaw (M : Model T X G) (m₀ : Measure X) (lam : Measure S) (m : Flow T X)
    (A : S → Strat T X G) (t : Fin (T + 1)) (b : X × Strat T X G) : ℝ :=
  (lam (A ⁻¹' {b.2}) * piRec M m₀ m b.2 t.1 b.1).toReal

theorem integral_prod_Vbar (M : Model T X G) (hΨ : M.PsiMeasurable) (m₀ : Measure X)
    [IsProbabilityMeasure m₀] (lam : Measure S) [IsProbabilityMeasure lam] (m : Flow T X)
    (A : S → Strat T X G) (hA : Measurable A) (t : Fin (T + 1))
    (c : Fin N → X × Strat T X G → ℝ) :
    ∫ θ, ∏ i, c i (Vbar M m A t θ i) ∂(PTh m₀ lam N) =
      ∏ i, ∑ b, qlaw M m₀ lam m A t b * c i b := by
  have hV := measurable_Vbar (N := N) M hΨ m A hA t
  haveI : IsFiniteMeasure ((PTh m₀ lam N).map (Vbar M m A t)) := Measure.isFiniteMeasure_map _ _
  rw [← integral_map (f := fun y : Fin N → X × Strat T X G => ∏ i, c i (y i)) hV.aemeasurable
    (measurable_of_countable _).aestronglyMeasurable, integral_fintype Integrable.of_finite,
    Fintype.prod_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [smul_eq_mul, measureReal_def, Measure.map_apply hV (measurableSet_singleton _)]
  have := Vbar_law M hΨ m₀ lam m A hA t.1 t.2 y
  rw [show (⟨t.1, t.2⟩ : Fin (T + 1)) = t from rfl] at this
  rw [this, ENNReal.toReal_prod, ← Finset.prod_mul_distrib]
  rfl

theorem sum_lam_preimage (lam : Measure S) [IsProbabilityMeasure lam] (A : S → Strat T X G)
    (hA : Measurable A) : ∑ φ : Strat T X G, lam (A ⁻¹' {φ}) = 1 := by
  rw [← measure_biUnion_finset (fun a _ b _ hab => ?_) (fun φ _ => hA (measurableSet_singleton φ))]
  · have : (⋃ φ ∈ (Finset.univ : Finset (Strat T X G)), A ⁻¹' {φ}) = Set.univ := by
      ext s; simp
    rw [this, measure_univ]
  · exact Set.disjoint_left.mpr fun s h1 h2 => hab (h1.symm.trans h2)

theorem sum_qlaw (M : Model T X G) (hΨ : M.PsiMeasurable) (m₀ : Measure X)
    [IsProbabilityMeasure m₀] (lam : Measure S) [IsProbabilityMeasure lam] (m : Flow T X)
    (A : S → Strat T X G) (hA : Measurable A) (t : Fin (T + 1)) :
    ∑ b, qlaw M m₀ lam m A t b = 1 := by
  unfold qlaw
  rw [← ENNReal.toReal_sum (fun b _ => ENNReal.mul_ne_top (measure_ne_top _ _)
    (ne_top_of_le_ne_top ENNReal.one_ne_top (piRec_le_one M hΨ m₀ m _ _ _)))]
  rw [← Finset.univ_product_univ, Finset.sum_product, Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_piRec M hΨ m₀ m, mul_one, sum_lam_preimage lam A hA]
  simp

theorem qlaw_nonneg (M : Model T X G) (m₀ : Measure X) (lam : Measure S) (m : Flow T X)
    (A : S → Strat T X G) (t : Fin (T + 1)) (b : X × Strat T X G) : 0 ≤ qlaw M m₀ lam m A t b :=
  ENNReal.toReal_nonneg

theorem meas_le_one {X : Type} [Fintype X] (μ : Meas X) (y : X) : (μ : X → ℝ) y ≤ 1 := by
  have h1 : ∑ x, μ.1 x = 1 := μ.2.2
  have := Finset.single_le_sum (f := fun x => μ.1 x) (fun x _ => μ.2.1 x) (Finset.mem_univ y)
  simpa [h1] using this

theorem meas_nonneg {X : Type} [Fintype X] (μ : Meas X) (y : X) : 0 ≤ (μ : X → ℝ) y := μ.2.1 y

/-- Second moment bound for the centered occupation numbers. -/
theorem second_moment_le (M : Model T X G) (hΨ : M.PsiMeasurable) (m₀ : Measure X)
    [IsProbabilityMeasure m₀] (lam : Measure S) [IsProbabilityMeasure lam] (m : Flow T X)
    (A : S → Strat T X G) (hA : Measurable A) (hcons : Consistent M m₀ lam m A)
    (t : Fin (T + 1)) (j : Fin N) (y : X) :
    ∫ θ, (∑ k ∈ Finset.univ.erase j,
        ((if xbar M m A θ t k = y then (1 : ℝ) else 0) - ((m t : Meas X) : X → ℝ) y)) ^ 2
        ∂(PTh m₀ lam N) ≤ ((N - 1 : ℕ) : ℝ) := by
  classical
  set p := ((m t : Meas X) : X → ℝ) y with hp
  let f : X × Strat T X G → ℝ := fun b => (if b.1 = y then (1 : ℝ) else 0) - p
  have hf : ∀ (θ : Th T X S N) (k : Fin N),
      (if xbar M m A θ t k = y then (1 : ℝ) else 0) - p = f (Vbar M m A t θ k) :=
    fun θ k => rfl
  have hf1 : ∀ b, f b ^ 2 ≤ 1 := by
    intro b
    have h0 := meas_nonneg (m t) y
    have h1 := meas_le_one (m t) y
    simp only [f]
    split_ifs <;> nlinarith
  have hsumf : ∑ b, qlaw M m₀ lam m A t b * f b = 0 := by
    simp only [f, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_qlaw M hΨ m₀ lam m A hA t,
      one_mul]
    rw [← Finset.univ_product_univ, Finset.sum_product]
    have : ∑ x : X, ∑ φ : Strat T X G, qlaw M m₀ lam m A t (x, φ) * (if x = y then 1 else 0) =
        ∑ φ : Strat T X G, qlaw M m₀ lam m A t (y, φ) := by
      rw [Finset.sum_eq_single y]
      · simp
      · intro x _ hx; simp [hx]
      · simp
    rw [this]
    have hc := hcons t y
    simp only [qlaw] at *
    rw [hc]; ring
  -- expand the square
  have hexp : ∀ θ, (∑ k ∈ Finset.univ.erase j,
      ((if xbar M m A θ t k = y then (1 : ℝ) else 0) - p)) ^ 2 =
      ∑ k ∈ Finset.univ.erase j, ∑ l ∈ Finset.univ.erase j,
        ∏ i, ((if i = k then f (Vbar M m A t θ i) else 1) * (if i = l then f (Vbar M m A t θ i) else 1)) := by
    intro θ
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.prod_ite_eq']
    simp [hf]
  simp_rw [hexp]
  have hint : ∀ k l, Integrable (fun θ => ∏ i, ((if i = k then f (Vbar M m A t θ i) else 1) *
      (if i = l then f (Vbar M m A t θ i) else 1))) (PTh m₀ lam N) := by
    intro k l
    have hV := measurable_Vbar (N := N) M hΨ m A hA t
    haveI : IsFiniteMeasure ((PTh m₀ lam N).map (Vbar M m A t)) := Measure.isFiniteMeasure_map _ _
    exact (Integrable.of_finite : Integrable (fun y : Fin N → X × Strat T X G =>
      ∏ i, ((if i = k then f (y i) else 1) * (if i = l then f (y i) else 1)))
      ((PTh m₀ lam N).map (Vbar M m A t))).comp_measurable hV
  rw [integral_finsetSum _ (fun k _ => integrable_finsetSum _ fun l _ => hint k l)]
  rw [Finset.sum_congr rfl (fun k _ => integral_finsetSum _ (fun l _ => hint k l))]
  rw [Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ =>
    integral_prod_Vbar M hΨ m₀ lam m A hA t
    (fun i b => (if i = k then f b else 1) * (if i = l then f b else 1))))]
  calc ∑ k ∈ Finset.univ.erase j, ∑ l ∈ Finset.univ.erase j, ∏ i, ∑ b,
        qlaw M m₀ lam m A t b * ((if i = k then f b else 1) * (if i = l then f b else 1))
      ≤ ∑ k ∈ Finset.univ.erase j, (1 : ℝ) := by
        refine Finset.sum_le_sum fun k hk => ?_
        rw [Finset.sum_eq_single k]
        · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
          have hrest : ∏ i ∈ Finset.univ.erase k, ∑ b, qlaw M m₀ lam m A t b *
              ((if i = k then f b else 1) * (if i = k then f b else 1)) = 1 := by
            refine Finset.prod_eq_one fun i hi => ?_
            simp only [if_neg (Finset.ne_of_mem_erase hi), mul_one]
            exact sum_qlaw M hΨ m₀ lam m A hA t
          rw [hrest, mul_one]
          simp only [if_true]
          calc ∑ b, qlaw M m₀ lam m A t b * (f b * f b) ≤ ∑ b, qlaw M m₀ lam m A t b * 1 :=
                Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left
                  (by rw [← sq]; exact hf1 b) (qlaw_nonneg _ _ _ _ _ _ _)
            _ = 1 := by simp [sum_qlaw M hΨ m₀ lam m A hA t]
        · intro l _ hlk
          apply Finset.prod_eq_zero (Finset.mem_univ k)
          simp only [if_true, if_neg (Ne.symm hlk), mul_one]
          exact hsumf
        · intro h; exact absurd hk h
    _ = ((N - 1 : ℕ) : ℝ) := by
        simp [Finset.card_erase_of_mem (Finset.mem_univ j)]


theorem abs_le_eps_add_sq_div (u ε : ℝ) (hε : 0 < ε) : |u| ≤ ε + u ^ 2 / ε := by
  rcases le_or_gt |u| ε with h | h
  · have : 0 ≤ u ^ 2 / ε := div_nonneg (sq_nonneg u) hε.le
    linarith
  · have h2 : |u| * ε ≤ u ^ 2 := by
      rw [← sq_abs]; nlinarith [abs_nonneg u]
    have : |u| ≤ u ^ 2 / ε := by rw [le_div_iff₀ hε]; exact h2
    linarith

/-- Weak law of large numbers for the frozen-flow empirical measures. -/
theorem lln_dist (M : Model T X G) (hΨ : M.PsiMeasurable) (m₀ : Measure X)
    [IsProbabilityMeasure m₀] (lam : Measure S) [IsProbabilityMeasure lam] (m : Flow T X)
    (A : S → Strat T X G) (hA : Measurable A) (hcons : Consistent M m₀ lam m A)
    (hN : 2 ≤ N) (t : Fin (T + 1)) (j : Fin N) (ε : ℝ) (hε : 0 < ε) :
    ∫ θ, distTV (empOthers (xbar M m A θ t) j).1 (m t) ∂(PTh m₀ lam N) ≤
      (Fintype.card X : ℝ) / 2 * (ε + 1 / (((N - 1 : ℕ) : ℝ) * ε)) := by
  classical
  have hpos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < N - 1 by omega)
  have hxb := measurable_xbar (N := N) M hΨ m A hA
  -- the centered sums
  let e : X → Th T X S N → ℝ := fun y θ => ∑ k ∈ Finset.univ.erase j,
    ((if xbar M m A θ t k = y then (1 : ℝ) else 0) - ((m t : Meas X) : X → ℝ) y)
  have hcard : ((Finset.univ.erase j).card : ℝ) = ((N - 1 : ℕ) : ℝ) := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
  have hdist : ∀ θ, distTV (empOthers (xbar M m A θ t) j).1 (m t) =
      (1 / 2 : ℝ) * ∑ y, |e y θ / ((N - 1 : ℕ) : ℝ)| := by
    intro θ
    unfold distTV
    congr 1
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [empOthers_apply hN]
    congr 1
    simp only [e, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard]
    field_simp
  have hmeas_e : ∀ y, Measurable (e y) := fun y =>
    (measurable_of_countable (fun p : Fin (T + 1) → Fin N → X => ∑ k ∈ Finset.univ.erase j,
      ((if p t k = y then (1 : ℝ) else 0) - ((m t : Meas X) : X → ℝ) y))).comp hxb
  have hb_e : ∀ y θ, |e y θ| ≤ N := by
    intro y θ
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ k ∈ Finset.univ.erase j, |(if xbar M m A θ t k = y then (1 : ℝ) else 0) -
        ((m t : Meas X) : X → ℝ) y| ≤ 1 := by
      intro k _
      have h0 := meas_nonneg (m t) y
      have h1 := meas_le_one (m t) y
      split_ifs <;> rw [abs_le] <;> constructor <;> linarith
    refine (Finset.sum_le_sum this).trans ?_
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hcard]
    have : ((N - 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le N 1
    linarith
  have hint_e2 : ∀ y, Integrable (fun θ => (e y θ) ^ 2) (PTh m₀ lam N) := fun y =>
    Integrable.of_bound ((hmeas_e y).pow_const 2).aestronglyMeasurable ((N : ℝ) ^ 2)
      (Eventually.of_forall fun θ => by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hb_e y θ) 2)
  have hint_abs : ∀ y, Integrable (fun θ => |e y θ / ((N - 1 : ℕ) : ℝ)|) (PTh m₀ lam N) := fun y =>
    Integrable.of_bound (((hmeas_e y).div_const _).abs).aestronglyMeasurable ((N : ℝ) / ((N - 1 : ℕ) : ℝ))
      (Eventually.of_forall fun θ => by
        rw [Real.norm_eq_abs, abs_abs, abs_div, abs_of_pos hpos]
        exact div_le_div_of_nonneg_right (hb_e y θ) hpos.le)
  simp_rw [hdist]
  rw [integral_const_mul, integral_finsetSum _ (fun y _ => hint_abs y)]
  have hy : ∀ y, ∫ θ, |e y θ / ((N - 1 : ℕ) : ℝ)| ∂(PTh m₀ lam N) ≤
      ε + 1 / (((N - 1 : ℕ) : ℝ) * ε) := by
    intro y
    have h2 := second_moment_le M hΨ m₀ lam m A hA hcons t j y
    calc ∫ θ, |e y θ / ((N - 1 : ℕ) : ℝ)| ∂(PTh m₀ lam N)
        ≤ ∫ θ, (ε + (e y θ) ^ 2 / (((N - 1 : ℕ) : ℝ) ^ 2 * ε)) ∂(PTh m₀ lam N) := by
          refine integral_mono (hint_abs y) ((integrable_const ε).add
            ((hint_e2 y).div_const _)) fun θ => ?_
          have := abs_le_eps_add_sq_div (e y θ / ((N - 1 : ℕ) : ℝ)) ε hε
          calc |e y θ / ((N - 1 : ℕ) : ℝ)| ≤ ε + (e y θ / ((N - 1 : ℕ) : ℝ)) ^ 2 / ε := this
            _ = ε + (e y θ) ^ 2 / (((N - 1 : ℕ) : ℝ) ^ 2 * ε) := by
                rw [div_pow, div_div]
      _ = ε + (∫ θ, (e y θ) ^ 2 ∂(PTh m₀ lam N)) / (((N - 1 : ℕ) : ℝ) ^ 2 * ε) := by
          rw [integral_add (integrable_const ε) ((hint_e2 y).div_const _), integral_const,
            integral_div]
          simp
      _ ≤ ε + ((N - 1 : ℕ) : ℝ) / (((N - 1 : ℕ) : ℝ) ^ 2 * ε) := by
          have : 0 < ((N - 1 : ℕ) : ℝ) ^ 2 * ε := by positivity
          have h2' : ∫ θ, (e y θ) ^ 2 ∂(PTh m₀ lam N) ≤ ((N - 1 : ℕ) : ℝ) := h2
          have := div_le_div_of_nonneg_right h2' this.le
          linarith
      _ = ε + 1 / (((N - 1 : ℕ) : ℝ) * ε) := by
          field_simp
  calc (1 / 2 : ℝ) * ∑ y, ∫ θ, |e y θ / ((N - 1 : ℕ) : ℝ)| ∂(PTh m₀ lam N)
      ≤ (1 / 2 : ℝ) * ∑ y : X, (ε + 1 / (((N - 1 : ℕ) : ℝ) * ε)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => hy y) (by norm_num)
    _ = (Fintype.card X : ℝ) / 2 * (ε + 1 / (((N - 1 : ℕ) : ℝ) * ε)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- The explicit rate for `N = n + 2`. -/
theorem lln_dist' (M : Model T X G) (hΨ : M.PsiMeasurable) (m₀ : Measure X)
    [IsProbabilityMeasure m₀] (lam : Measure S) [IsProbabilityMeasure lam] (m : Flow T X)
    (A : S → Strat T X G) (hA : Measurable A) (hcons : Consistent M m₀ lam m A)
    (n : ℕ) (t : Fin (T + 1)) (j : Fin (n + 2)) :
    ∫ θ, distTV (empOthers (xbar M m A θ t) j).1 (m t) ∂(PTh m₀ lam (n + 2)) ≤
      (Fintype.card X : ℝ) / Real.sqrt ((n : ℝ) + 1) := by
  have hs : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have := lln_dist M hΨ m₀ lam m A hA hcons (N := n + 2) (by omega) t j
    (1 / Real.sqrt ((n : ℝ) + 1)) (by positivity)
  refine this.trans (le_of_eq ?_)
  have e1 : ((n + 2 - 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast [show n + 2 - 1 = n + 1 by omega]; ring
  rw [e1]
  have hsq : Real.sqrt ((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1) = (n : ℝ) + 1 :=
    Real.mul_self_sqrt (by positivity)
  field_simp
  rw [Real.sq_sqrt (by positivity)]; ring

end ProgCorrMFG.Approx.Cpl

-- ===== Solutions/Cpl/Couple.lean =====


namespace ProgCorrMFG.Approx.Cpl

open MeasureTheory ProbabilityTheory unitInterval Filter Topology

theorem integrable_comp_finite {Ω β : Type} [MeasurableSpace Ω] [MeasurableSpace β] [Finite β]
    [MeasurableSingletonClass β] (P : Measure Ω) [IsFiniteMeasure P] (V : Ω → β)
    (hV : Measurable V) (h : β → ℝ) : Integrable (fun ω => h (V ω)) P := by
  haveI : IsFiniteMeasure (P.map V) := Measure.isFiniteMeasure_map _ _
  have : Integrable h (P.map V) := Integrable.of_finite
  exact this.comp_measurable hV

variable {T : ℕ} {X G S : Type} [Fintype X] [DecidableEq X] [MeasurableSpace X]
  [DiscreteMeasurableSpace X] [Fintype G] [MeasurableSpace G] [DiscreteMeasurableSpace G]
  [MeasurableSpace S] {N : ℕ} [NeZero N]

/-- The hypotheses on `ω` coming from (A2) 1). -/
structure OmegaHyp (M : Model T X G) (ω : ℝ → ℝ) : Prop where
  mono : MonotoneOn ω (Set.Ici 0)
  bnd : ∀ s, 0 ≤ s → 0 ≤ ω s ∧ ω s ≤ 1
  lim : Tendsto ω (𝓝[>] 0) (𝓝 0)
  psi : ∀ (t : Fin T) (x : X) (g : G) (m m' : Meas X),
    (volume : Measure I) {z | M.Ψ t x m g z ≠ M.Ψ t x m' g z} ≤ ENNReal.ofReal (ω (distTV m m'))

theorem omegaHyp_of_A2 (M : Model T X G) (hA2 : M.A2) : ∃ ω, OmegaHyp M ω := by
  obtain ⟨⟨ω, h1, h2, h3, h4⟩, -⟩ := hA2
  exact ⟨ω, ⟨h1, h2, h3, h4⟩⟩

theorem psi_disagree_real (M : Model T X G) (hΨ : M.PsiMeasurable) {ω : ℝ → ℝ}
    (hω : OmegaHyp M ω) (m₀ : Measure X) [IsProbabilityMeasure m₀] (lam : Measure S)
    [IsProbabilityMeasure lam] (t : Fin T) (j : Fin N)
    (Y : Th T X S N → X × Meas X × Meas X × G) (hY : Measurable Y)
    (hinv : ∀ θ z, Y (Function.update θ.1 t (Function.update (θ.1 t) j z), θ.2) = Y θ)
    (hYω : Measurable (fun θ => ω (distTV (Y θ).2.1 (Y θ).2.2.1))) :
    (PTh m₀ lam N).real {θ | M.Ψ t (Y θ).1 (Y θ).2.1 (Y θ).2.2.2 (θ.1 t j) ≠
        M.Ψ t (Y θ).1 (Y θ).2.2.1 (Y θ).2.2.2 (θ.1 t j)} ≤
      ∫ θ, ω (distTV (Y θ).2.1 (Y θ).2.2.1) ∂(PTh m₀ lam N) := by
  have h := psi_disagree_le M hΨ ω hω.psi m₀ lam t j Y hY hinv
  have hnn : ∀ θ, 0 ≤ ω (distTV (Y θ).2.1 (Y θ).2.2.1) := fun θ =>
    (hω.bnd _ (distTV_nonneg _ _)).1
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnn) hYω.aestronglyMeasurable]
  refine ENNReal.toReal_mono ?_ h
  refine ne_top_of_le_ne_top (b := ∫⁻ _, 1 ∂(PTh m₀ lam N)) (by simp) (lintegral_mono fun θ => ?_)
  rw [ENNReal.ofReal_le_one]
  exact (hω.bnd _ (distTV_nonneg _ _)).2

section Fixed

variable (M : Model T X G) (m₀ : Measure X) [IsProbabilityMeasure m₀] (lam : Measure S)
  [IsProbabilityMeasure lam] (m : Flow T X) (A : S → Strat T X G) (g : Dev T X G S N)

theorem measurableSet_ne_path {Ω : Type} [MeasurableSpace Ω] (f h : Ω → Fin (T + 1) → Fin N → X)
    (hf : Measurable f) (hh : Measurable h) (s : Fin (T + 1)) (j : Fin N) :
    MeasurableSet {θ | f θ s j ≠ h θ s j} :=
  (measurableSet_eq_fun ((measurable_pi_apply j).comp ((measurable_pi_apply s).comp hf))
    ((measurable_pi_apply j).comp ((measurable_pi_apply s).comp hh))).compl

/-- One step for a player who follows the suggestion. -/
theorem step_others (hΨ : M.PsiMeasurable) {ω : ℝ → ℝ} (hω : OmegaHyp M ω) (hN : 2 ≤ N)
    (hA : Measurable A) (hg : ∀ t, Measurable (fun q : I × S => g t q.1 q.2))
    (t : Fin T) (j : Fin N) (hj : j ≠ 0) :
    (PTh m₀ lam N).real {θ | xact M A g θ t.succ j ≠ xbar M m A θ t.succ j} ≤
      (PTh m₀ lam N).real {θ | xact M A g θ t.castSucc j ≠ xbar M m A θ t.castSucc j} +
      ∫ θ, ω (distTV (empOthers (xact M A g θ t.castSucc) j).1 (m t.castSucc)) ∂(PTh m₀ lam N) := by
  have hxa := measurable_xact M hΨ hN A hA g hg
  have hxb := measurable_xbar (N := N) M hΨ m A hA
  let Y : Th T X S N → X × Meas X × Meas X × G := fun θ =>
    (xbar M m A θ t.castSucc j, (empOthers (xact M A g θ t.castSucc) j).1, m t.castSucc,
      A (θ.2.2.2 j) t (xbar M m A θ t.castSucc j))
  have hY : Measurable Y := by
    refine Measurable.prodMk ((measurable_pi_apply j).comp ((measurable_pi_apply _).comp hxb)) ?_
    refine Measurable.prodMk ((measurable_emp_path j t.castSucc).comp hxa) ?_
    refine Measurable.prodMk measurable_const ?_
    exact (measurable_strat_eval t).comp (f := fun θ : Th T X S N =>
      (A (θ.2.2.2 j), xbar M m A θ t.castSucc j))
      ((hA.comp (f := fun θ : Th T X S N => θ.2.2.2 j) (by fun_prop)).prodMk
        ((measurable_pi_apply j).comp ((measurable_pi_apply _).comp hxb)))
  have hinv : ∀ θ z, Y (Function.update θ.1 t (Function.update (θ.1 t) j z), θ.2) = Y θ := by
    intro θ z
    simp only [Y, xbar_update M m A θ t _ t.castSucc le_rfl,
      xact_update M A g θ t _ t.castSucc le_rfl]
  have hYω : Measurable (fun θ => ω (distTV (Y θ).2.1 (Y θ).2.2.1)) :=
    (measurable_of_countable (fun p : Fin (T + 1) → Fin N → X =>
      ω (distTV (empOthers (p t.castSucc) j).1 (m t.castSucc)))).comp hxa
  have hsub : {θ | xact M A g θ t.succ j ≠ xbar M m A θ t.succ j} ⊆
      {θ | xact M A g θ t.castSucc j ≠ xbar M m A θ t.castSucc j} ∪
      {θ | M.Ψ t (Y θ).1 (Y θ).2.1 (Y θ).2.2.2 (θ.1 t j) ≠
        M.Ψ t (Y θ).1 (Y θ).2.2.1 (Y θ).2.2.2 (θ.1 t j)} := by
    intro θ hθ
    by_contra hc
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hc
    apply hθ
    rw [xact_succ, xbar_succ, hc.1]
    have hc2 := hc.2
    simp only [Y] at hc2
    rw [← hc2]
    unfold ctrl
    rw [if_neg hj, hc.1]
  have hm2 : MeasurableSet {θ : Th T X S N | M.Ψ t (Y θ).1 (Y θ).2.1 (Y θ).2.2.2 (θ.1 t j) ≠
        M.Ψ t (Y θ).1 (Y θ).2.2.1 (Y θ).2.2.2 (θ.1 t j)} := by
    have h1 : Measurable (fun θ : Th T X S N => M.Ψ t (Y θ).1 (Y θ).2.1 (Y θ).2.2.2 (θ.1 t j)) :=
      (hΨ t).comp (f := fun θ : Th T X S N => ((Y θ).1, (Y θ).2.1, (Y θ).2.2.2, θ.1 t j))
        (by fun_prop)
    have h2 : Measurable (fun θ : Th T X S N => M.Ψ t (Y θ).1 (Y θ).2.2.1 (Y θ).2.2.2 (θ.1 t j)) :=
      (hΨ t).comp (f := fun θ : Th T X S N => ((Y θ).1, (Y θ).2.2.1, (Y θ).2.2.2, θ.1 t j))
        (by fun_prop)
    exact (measurableSet_eq_fun h1 h2).compl
  calc (PTh m₀ lam N).real {θ | xact M A g θ t.succ j ≠ xbar M m A θ t.succ j}
      ≤ (PTh m₀ lam N).real ({θ | xact M A g θ t.castSucc j ≠ xbar M m A θ t.castSucc j} ∪
        {θ | M.Ψ t (Y θ).1 (Y θ).2.1 (Y θ).2.2.2 (θ.1 t j) ≠
          M.Ψ t (Y θ).1 (Y θ).2.2.1 (Y θ).2.2.2 (θ.1 t j)}) := measureReal_mono hsub
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ _ := add_le_add le_rfl (psi_disagree_real M hΨ hω m₀ lam t j Y hY hinv hYω)

/-- The set where the actual and the hatted processes differ before time `k`. -/
def BadSet (k : ℕ) : Set (Th T X S N) :=
  {θ | ∃ s : Fin (T + 1), s.1 ≤ k ∧ xact M A g θ s ≠ xhat M m A g θ s}

theorem step_bad (hΨ : M.PsiMeasurable) {ω : ℝ → ℝ} (hω : OmegaHyp M ω) (hN : 2 ≤ N)
    (hA : Measurable A) (hg : ∀ t, Measurable (fun q : I × S => g t q.1 q.2)) (t : Fin T) :
    (PTh m₀ lam N).real (BadSet M m A g (t.1 + 1)) ≤ (PTh m₀ lam N).real (BadSet M m A g t.1) +
      ∫ θ, ω (distTV (empOthers (xact M A g θ t.castSucc) 0).1 (m t.castSucc)) ∂(PTh m₀ lam N) := by
  have hxa := measurable_xact M hΨ hN A hA g hg
  have hxh := measurable_xhat M hΨ hN m A hA g hg
  let Y : Th T X S N → X × Meas X × Meas X × G := fun θ =>
    (xact M A g θ t.castSucc 0, (empOthers (xact M A g θ t.castSucc) 0).1, m t.castSucc,
      ctrl A g t θ (xact M A g θ) 0)
  have hY : Measurable Y := by
    refine Measurable.prodMk ((measurable_pi_apply 0).comp ((measurable_pi_apply _).comp hxa)) ?_
    refine Measurable.prodMk ((measurable_emp_path 0 t.castSucc).comp hxa) ?_
    refine Measurable.prodMk measurable_const ?_
    exact (measurable_ctrl hN A hA g hg t 0).comp (measurable_id.prodMk hxa)
  have hinv : ∀ θ z, Y (Function.update θ.1 t (Function.update (θ.1 t) 0 z), θ.2) = Y θ := by
    intro θ z
    simp only [Y, xact_update M A g θ t _ t.castSucc le_rfl, xact_update_path M A g θ t _]
  have hYω : Measurable (fun θ => ω (distTV (Y θ).2.1 (Y θ).2.2.1)) :=
    (measurable_of_countable (fun p : Fin (T + 1) → Fin N → X =>
      ω (distTV (empOthers (p t.castSucc) 0).1 (m t.castSucc)))).comp hxa
  have hsub : BadSet M m A g (t.1 + 1) ⊆ BadSet M m A g t.1 ∪
      {θ | M.Ψ t (Y θ).1 (Y θ).2.1 (Y θ).2.2.2 (θ.1 t 0) ≠
        M.Ψ t (Y θ).1 (Y θ).2.2.1 (Y θ).2.2.2 (θ.1 t 0)} := by
    intro θ hθ
    by_contra hc
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not, BadSet, not_exists, not_and]
      at hc
    obtain ⟨s, hs, hne⟩ := hθ
    rcases Nat.lt_or_ge s.1 (t.1 + 1) with h | h
    · exact hne (hc.1 s (by omega))
    · have hs' : s = t.succ := Fin.ext (by simp; omega)
      subst hs'
      apply hne
      have hagree : ∀ s' : Fin (T + 1), s' ≤ t.castSucc → xact M A g θ s' = xhat M m A g θ s' :=
        fun s' hs' => hc.1 s' hs'
      funext j
      rw [xact_succ, xhat_succ]
      have hpath := hagree t.castSucc le_rfl
      have hctrl : ctrl A g t θ (xhat M m A g θ) j = ctrl A g t θ (xact M A g θ) j :=
        (ctrl_nonAnt A g t θ _ _ (fun s' hs' => (hagree s' hs').symm) j)
      rw [hctrl, ← hpath]
      by_cases hj : j = 0
      · subst hj
        rw [if_pos rfl]
        exact hc.2
      · rw [if_neg hj]
  have hm2 : MeasurableSet {θ : Th T X S N | M.Ψ t (Y θ).1 (Y θ).2.1 (Y θ).2.2.2 (θ.1 t 0) ≠
        M.Ψ t (Y θ).1 (Y θ).2.2.1 (Y θ).2.2.2 (θ.1 t 0)} := by
    have h1 : Measurable (fun θ : Th T X S N => M.Ψ t (Y θ).1 (Y θ).2.1 (Y θ).2.2.2 (θ.1 t 0)) :=
      (hΨ t).comp (f := fun θ : Th T X S N => ((Y θ).1, (Y θ).2.1, (Y θ).2.2.2, θ.1 t 0))
        (by fun_prop)
    have h2 : Measurable (fun θ : Th T X S N => M.Ψ t (Y θ).1 (Y θ).2.2.1 (Y θ).2.2.2 (θ.1 t 0)) :=
      (hΨ t).comp (f := fun θ : Th T X S N => ((Y θ).1, (Y θ).2.2.1, (Y θ).2.2.2, θ.1 t 0))
        (by fun_prop)
    exact (measurableSet_eq_fun h1 h2).compl
  calc (PTh m₀ lam N).real (BadSet M m A g (t.1 + 1))
      ≤ (PTh m₀ lam N).real (BadSet M m A g t.1 ∪
        {θ | M.Ψ t (Y θ).1 (Y θ).2.1 (Y θ).2.2.2 (θ.1 t 0) ≠
          M.Ψ t (Y θ).1 (Y θ).2.2.1 (Y θ).2.2.2 (θ.1 t 0)}) := measureReal_mono hsub
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ _ := add_le_add le_rfl (psi_disagree_real M hΨ hω m₀ lam t 0 Y hY hinv hYω)

theorem badSet_zero : BadSet M m A g 0 = (∅ : Set (Th T X S N)) := by
  ext θ
  simp only [BadSet, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  intro s hs
  have : s = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
  subst this
  rw [xact_zero, xhat_zero]
  exact fun h => h rfl

/-- Expected distance of the actual empirical measure to the flow. -/
theorem dist_emp_act_le (hΨ : M.PsiMeasurable) (hN : 2 ≤ N) (hA : Measurable A)
    (hg : ∀ t, Measurable (fun q : I × S => g t q.1 q.2)) (s : Fin (T + 1)) (j : Fin N) :
    ∫ θ, distTV (empOthers (xact M A g θ s) j).1 (m s) ∂(PTh m₀ lam N) ≤
      (∑ k ∈ Finset.univ.erase j, (PTh m₀ lam N).real {θ | xact M A g θ s k ≠ xbar M m A θ s k}) /
        ((N - 1 : ℕ) : ℝ) +
      ∫ θ, distTV (empOthers (xbar M m A θ s) j).1 (m s) ∂(PTh m₀ lam N) := by
  classical
  have hxa := measurable_xact M hΨ hN A hA g hg
  have hxb := measurable_xbar (N := N) M hΨ m A hA
  have hpos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < N - 1 by omega)
  have hpt : ∀ θ, distTV (empOthers (xact M A g θ s) j).1 (m s) ≤
      (∑ k ∈ Finset.univ.erase j, if xact M A g θ s k = xbar M m A θ s k then (0 : ℝ) else 1) /
        ((N - 1 : ℕ) : ℝ) + distTV (empOthers (xbar M m A θ s) j).1 (m s) := fun θ =>
    (distTV_triangle _ _ _).trans (add_le_add (distTV_empOthers_le hN _ _ j) le_rfl)
  have hW : Measurable (fun θ : Th T X S N => (xact M A g θ, xbar M m A θ)) := hxa.prodMk hxb
  have i1 := integrable_comp_finite (PTh m₀ lam N) _ hxa
    (fun p => distTV (empOthers (p s) j).1 (m s))
  have i2 : Integrable (fun θ => (∑ k ∈ Finset.univ.erase j,
      if xact M A g θ s k = xbar M m A θ s k then (0 : ℝ) else 1) / ((N - 1 : ℕ) : ℝ))
      (PTh m₀ lam N) := integrable_comp_finite (PTh m₀ lam N) _ hW (fun p =>
    (∑ k ∈ Finset.univ.erase j, if p.1 s k = p.2 s k then (0 : ℝ) else 1) / ((N - 1 : ℕ) : ℝ))
  have i3 : Integrable (fun θ => distTV (empOthers (xbar M m A θ s) j).1 (m s)) (PTh m₀ lam N) :=
    integrable_comp_finite (PTh m₀ lam N) _ hxb (fun p => distTV (empOthers (p s) j).1 (m s))
  calc ∫ θ, distTV (empOthers (xact M A g θ s) j).1 (m s) ∂(PTh m₀ lam N)
      ≤ ∫ θ, ((∑ k ∈ Finset.univ.erase j,
          if xact M A g θ s k = xbar M m A θ s k then (0 : ℝ) else 1) / ((N - 1 : ℕ) : ℝ) +
          distTV (empOthers (xbar M m A θ s) j).1 (m s)) ∂(PTh m₀ lam N) :=
        integral_mono i1 (i2.add i3) hpt
    _ = _ := ?_
  rw [integral_add i2 i3, integral_div]
  congr 2
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun k _ => ?_
    have hmk := measurableSet_ne_path _ _ hxa hxb s k
    rw [← integral_indicator_one hmk]
    congr 1
    funext θ
    simp only [Set.indicator, Set.mem_setOf_eq, Pi.one_apply]
    split_ifs with h1 h2 h2 <;> simp_all
  · intro k _
    exact integrable_comp_finite (PTh m₀ lam N) _ hW (fun p =>
      if p.1 s k = p.2 s k then (0 : ℝ) else 1)

end Fixed

end ProgCorrMFG.Approx.Cpl

-- ===== Solutions/Cpl/Asym.lean =====


namespace ProgCorrMFG.Approx.Cpl

open MeasureTheory ProbabilityTheory unitInterval Filter Topology

variable {T : ℕ} {X G S : Type} [Fintype X] [DecidableEq X] [MeasurableSpace X]
  [DiscreteMeasurableSpace X] [Fintype G] [MeasurableSpace G] [DiscreteMeasurableSpace G]
  [MeasurableSpace S]

section Asym

variable (M : Model T X G) (m₀ : Measure X) [IsProbabilityMeasure m₀] (lam : Measure S)
  [IsProbabilityMeasure lam] (m : Flow T X) (A : S → Strat T X G)
  (g : ∀ n : ℕ, Dev T X G S (n + 2))

theorem tendsto_aux_rates :
    Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1) + (Fintype.card X : ℝ) / Real.sqrt ((n : ℝ) + 1))
      atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h2 : Tendsto (fun n : ℕ => Real.sqrt ((n : ℝ) + 1)) atTop atTop := by
    refine Real.tendsto_sqrt_atTop.comp ?_
    exact tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have h3 : Tendsto (fun n : ℕ => (Fintype.card X : ℝ) / Real.sqrt ((n : ℝ) + 1)) atTop (𝓝 0) :=
    h2.const_div_atTop _
  simpa using h1.add h3

/-- The expected distance bound derived from a bound on the disagreement probabilities. -/
theorem dist_bound_of (hΨ : M.PsiMeasurable) (hA : Measurable A)
    (hcons : Consistent M m₀ lam m A)
    (hg : ∀ n t, Measurable (fun q : I × S => g n t q.1 q.2)) (s : Fin (T + 1))
    (b : ℕ → ℝ) (hb : ∀ n (j : Fin (n + 2)), j ≠ 0 →
      (PTh m₀ lam (n + 2)).real {θ | xact M A (g n) θ s j ≠ xbar M m A θ s j} ≤ b n)
    (n : ℕ) (j : Fin (n + 2)) :
    ∫ θ, distTV (empOthers (xact M A (g n) θ s) j).1 (m s) ∂(PTh m₀ lam (n + 2)) ≤
      b n + (1 / ((n : ℝ) + 1) + (Fintype.card X : ℝ) / Real.sqrt ((n : ℝ) + 1)) := by
  classical
  have h1 := dist_emp_act_le M m₀ lam m A (g n) hΨ (by omega) hA (hg n) s j
  have h2 := lln_dist' M hΨ m₀ lam m A hA hcons n s j
  have e1 : ((n + 2 - 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by
    push_cast [show n + 2 - 1 = n + 1 by omega]; ring
  have hsum : ∑ k ∈ Finset.univ.erase j,
      (PTh m₀ lam (n + 2)).real {θ | xact M A (g n) θ s k ≠ xbar M m A θ s k} ≤
      ((n : ℝ) + 1) * b n + 1 := by
    have hle : ∀ k ∈ Finset.univ.erase j,
        (PTh m₀ lam (n + 2)).real {θ | xact M A (g n) θ s k ≠ xbar M m A θ s k} ≤
        b n + (if k = 0 then 1 else 0) := by
      intro k _
      by_cases hk : k = 0
      · rw [if_pos hk]
        have := measureReal_le_one (μ := PTh m₀ lam (n + 2))
          (s := {θ | xact M A (g n) θ s k ≠ xbar M m A θ s k})
        have hb0 : 0 ≤ b n := le_trans measureReal_nonneg (hb n 1 (by simp))
        linarith
      · rw [if_neg hk, add_zero]; exact hb n k hk
    refine (Finset.sum_le_sum hle).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : ∑ k ∈ Finset.univ.erase j, (if k = (0 : Fin (n + 2)) then (1 : ℝ) else 0) ≤ 1 := by
      rw [Finset.sum_ite_eq']
      split_ifs <;> norm_num
    push_cast [show n + 2 - 1 = n + 1 by omega]
    linarith
  have hb0 : 0 ≤ b n := le_trans measureReal_nonneg (hb n 1 (by simp))
  have hdiv : (∑ k ∈ Finset.univ.erase j,
      (PTh m₀ lam (n + 2)).real {θ | xact M A (g n) θ s k ≠ xbar M m A θ s k}) /
        ((n + 2 - 1 : ℕ) : ℝ) ≤ b n + 1 / ((n : ℝ) + 1) := by
    rw [e1, div_le_iff₀ (by positivity)]
    have : (b n + 1 / ((n : ℝ) + 1)) * ((n : ℝ) + 1) = ((n : ℝ) + 1) * b n + 1 := by
      field_simp
    rw [this]; exact hsum
  linarith

/-- Integrated form of `ω(d) ≤ ω(η) + d/η`. -/
theorem integral_omega_le {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {ω : ℝ → ℝ} (hω : OmegaHyp M ω) (D : Ω → ℝ) (hD0 : ∀ x, 0 ≤ D x) (hDi : Integrable D P)
    (hωi : Integrable (fun x => ω (D x)) P) (η : ℝ) (hη : 0 < η) :
    ∫ x, ω (D x) ∂P ≤ ω η + (∫ x, D x ∂P) / η := by
  have : ∫ x, ω (D x) ∂P ≤ ∫ x, (ω η + D x / η) ∂P :=
    integral_mono hωi ((integrable_const _).add (hDi.div_const _))
      (fun x => omega_le hω.mono hω.bnd hη (hD0 x))
  rw [integral_add (integrable_const _) (hDi.div_const _), integral_const, integral_div] at this
  simpa using this

/-- (E1): the players who follow are asymptotically indistinguishable from their frozen-flow
copies. -/
theorem others_close (hΨ : M.PsiMeasurable) {ω : ℝ → ℝ} (hω : OmegaHyp M ω) (hA : Measurable A)
    (hcons : Consistent M m₀ lam m A)
    (hg : ∀ n t, Measurable (fun q : I × S => g n t q.1 q.2)) :
    ∀ k (hk : k < T + 1), ∃ b : ℕ → ℝ, (∀ n, 0 ≤ b n) ∧ Tendsto b atTop (𝓝 0) ∧
      ∀ n (j : Fin (n + 2)), j ≠ 0 →
        (PTh m₀ lam (n + 2)).real {θ | xact M A (g n) θ ⟨k, hk⟩ j ≠ xbar M m A θ ⟨k, hk⟩ j} ≤
          b n := by
  intro k
  induction k with
  | zero =>
    intro hk
    refine ⟨fun _ => 0, fun _ => le_rfl, tendsto_const_nhds, fun n j _ => ?_⟩
    have : {θ : Th T X S (n + 2) | xact M A (g n) θ ⟨0, hk⟩ j ≠ xbar M m A θ ⟨0, hk⟩ j} = ∅ := by
      ext θ
      have e : (⟨0, hk⟩ : Fin (T + 1)) = 0 := rfl
      simp [e, xact_zero, xbar_zero]
    rw [this, measureReal_empty]
  | succ k ih =>
    intro hk
    have hkT : k < T := by omega
    obtain ⟨b, hb0, hbt, hb⟩ := ih (by omega)
    let t : Fin T := ⟨k, hkT⟩
    have htc : (⟨k, by omega⟩ : Fin (T + 1)) = t.castSucc := rfl
    rw [htc] at hb
    let c : ℕ → ℝ := fun n => b n + (1 / ((n : ℝ) + 1) + (Fintype.card X : ℝ) / Real.sqrt ((n : ℝ) + 1))
    have hc0 : ∀ n, 0 ≤ c n := fun n => by
      have := hb0 n; positivity
    have hct : Tendsto c atTop (𝓝 0) := by
      have := hbt.add (tendsto_aux_rates (X := X))
      simp only [add_zero] at this
      exact this
    obtain ⟨η, hη0, hηt⟩ := omega_choice hω.lim hc0 hct
    refine ⟨fun n => b n + (ω (η n) + c n / η n), fun n => ?_, ?_, fun n j hj => ?_⟩
    · have := hb0 n
      have := (hω.bnd (η n) (hη0 n).le).1
      have := div_nonneg (hc0 n) (hη0 n).le
      linarith
    · simpa using hbt.add hηt
    · have hstep := step_others M m₀ lam m A (g n) hΨ hω (by omega) hA (hg n) t j hj
      have hts : (⟨k + 1, hk⟩ : Fin (T + 1)) = t.succ := rfl
      rw [hts]
      have hxa := measurable_xact M hΨ (N := n + 2) (by omega) A hA (g n) (hg n)
      have hD := dist_bound_of M m₀ lam m A g hΨ hA hcons hg t.castSucc b hb n j
      have hωi : Integrable (fun θ => ω (distTV (empOthers (xact M A (g n) θ t.castSucc) j).1
          (m t.castSucc))) (PTh m₀ lam (n + 2)) :=
        integrable_comp_finite _ _ hxa (fun p => ω (distTV (empOthers (p t.castSucc) j).1
          (m t.castSucc)))
      have hDi : Integrable (fun θ => distTV (empOthers (xact M A (g n) θ t.castSucc) j).1
          (m t.castSucc)) (PTh m₀ lam (n + 2)) :=
        integrable_comp_finite _ _ hxa (fun p => distTV (empOthers (p t.castSucc) j).1
          (m t.castSucc))
      have hio := integral_omega_le M (PTh m₀ lam (n + 2)) hω _ (fun _ => distTV_nonneg _ _) hDi
        hωi (η n) (hη0 n)
      have : (∫ θ, distTV (empOthers (xact M A (g n) θ t.castSucc) j).1 (m t.castSucc)
          ∂(PTh m₀ lam (n + 2))) / η n ≤ c n / η n :=
        div_le_div_of_nonneg_right hD (hη0 n).le
      have := hb n j hj
      linarith

/-- (E2): the expected distance between the empirical measure seen by any player and the flow
vanishes. -/
theorem dist_close (hΨ : M.PsiMeasurable) {ω : ℝ → ℝ} (hω : OmegaHyp M ω) (hA : Measurable A)
    (hcons : Consistent M m₀ lam m A)
    (hg : ∀ n t, Measurable (fun q : I × S => g n t q.1 q.2)) (s : Fin (T + 1)) :
    ∃ c : ℕ → ℝ, (∀ n, 0 ≤ c n) ∧ Tendsto c atTop (𝓝 0) ∧
      ∀ n (j : Fin (n + 2)),
        ∫ θ, distTV (empOthers (xact M A (g n) θ s) j).1 (m s) ∂(PTh m₀ lam (n + 2)) ≤ c n := by
  obtain ⟨b, hb0, hbt, hb⟩ := others_close M m₀ lam m A g hΨ hω hA hcons hg s.1 s.2
  refine ⟨fun n => b n + (1 / ((n : ℝ) + 1) + (Fintype.card X : ℝ) / Real.sqrt ((n : ℝ) + 1)),
    fun n => by have := hb0 n; positivity, by simpa using hbt.add (tendsto_aux_rates (X := X)),
    fun n j => dist_bound_of M m₀ lam m A g hΨ hA hcons hg s b hb n j⟩

/-- (E3): the actual process and the hatted process (player `0` driven by the flow) agree with
probability tending to one. -/
theorem bad_small (hΨ : M.PsiMeasurable) {ω : ℝ → ℝ} (hω : OmegaHyp M ω) (hA : Measurable A)
    (hcons : Consistent M m₀ lam m A)
    (hg : ∀ n t, Measurable (fun q : I × S => g n t q.1 q.2)) :
    ∀ k, k ≤ T → ∃ d : ℕ → ℝ, Tendsto d atTop (𝓝 0) ∧
      ∀ n, (PTh m₀ lam (n + 2)).real (BadSet M m A (g n) k) ≤ d n := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨fun _ => 0, tendsto_const_nhds, fun n => ?_⟩
    rw [badSet_zero, measureReal_empty]
  | succ k ih =>
    intro hk
    have hkT : k < T := by omega
    obtain ⟨d, hdt, hd⟩ := ih (by omega)
    let t : Fin T := ⟨k, hkT⟩
    obtain ⟨c, hc0, hct, hc⟩ := dist_close M m₀ lam m A g hΨ hω hA hcons hg t.castSucc
    obtain ⟨η, hη0, hηt⟩ := omega_choice hω.lim hc0 hct
    refine ⟨fun n => d n + (ω (η n) + c n / η n), by simpa using hdt.add hηt, fun n => ?_⟩
    have hstep := step_bad M m₀ lam m A (g n) hΨ hω (by omega) hA (hg n) t
    have hxa := measurable_xact M hΨ (N := n + 2) (by omega) A hA (g n) (hg n)
    have hωi : Integrable (fun θ => ω (distTV (empOthers (xact M A (g n) θ t.castSucc) 0).1
        (m t.castSucc))) (PTh m₀ lam (n + 2)) :=
      integrable_comp_finite _ _ hxa (fun p => ω (distTV (empOthers (p t.castSucc) 0).1
        (m t.castSucc)))
    have hDi : Integrable (fun θ => distTV (empOthers (xact M A (g n) θ t.castSucc) 0).1
        (m t.castSucc)) (PTh m₀ lam (n + 2)) :=
      integrable_comp_finite _ _ hxa (fun p => distTV (empOthers (p t.castSucc) 0).1
        (m t.castSucc))
    have hio := integral_omega_le M (PTh m₀ lam (n + 2)) hω _ (fun _ => distTV_nonneg _ _) hDi
      hωi (η n) (hη0 n)
    have : (∫ θ, distTV (empOthers (xact M A (g n) θ t.castSucc) 0).1 (m t.castSucc)
        ∂(PTh m₀ lam (n + 2))) / η n ≤ c n / η n :=
      div_le_div_of_nonneg_right (hc n 0) (hη0 n).le
    have := hd n
    show _ ≤ _
    simp only [t] at hstep
    linarith

end Asym

end ProgCorrMFG.Approx.Cpl

-- ===== Solutions/Cpl/Core.lean =====


namespace ProgCorrMFG.Approx.Cpl

open MeasureTheory ProbabilityTheory unitInterval Filter Topology

instance instMSCCompN {T : ℕ} {X G : Type} [Fintype X] (n : ℕ) (t : Fin T) :
    MeasurableSingletonClass (CompN T X G n t) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

variable {T : ℕ} {X G S : Type} [Fintype X] [DecidableEq X] [MeasurableSpace X]
  [DiscreteMeasurableSpace X] [Fintype G] [MeasurableSpace G] [DiscreteMeasurableSpace G]
  [MeasurableSpace S] {N : ℕ} [NeZero N]

/-- The deviation actually used along `θ`. -/
def devOf (g : Dev T X G S N) (θ : Th T X S N) : (t : Fin T) → CompN T X G (N - 1) t :=
  fun t => g t (θ.2.2.1 t) (θ.2.2.2 0)

theorem measurable_devOf (hN : 2 ≤ N) (g : Dev T X G S N)
    (hg : ∀ t, Measurable (fun q : I × S => g t q.1 q.2)) : Measurable (devOf g) := by
  apply measurable_pi_lambda
  intro t
  exact (hg t).comp (f := fun θ : Th T X S N => (θ.2.2.1 t, θ.2.2.2 0)) (by fun_prop)

/-- Player `0`'s cost as a function of a path of all players and the deviation. -/
noncomputable def costOfPath (M : Model T X G) (μ : (Fin (T + 1) → Fin N → X) → Fin (T + 1) → Meas X)
    (p : Fin (T + 1) → Fin N → X) (d : (t : Fin T) → CompN T X G (N - 1) t) : ℝ :=
  (∑ t : Fin T, M.f t (p t.castSucc 0) (μ p t.castSucc)
      ((d t).1 (fun s => p s 0) (fun s => empOthers (p s) 0))) +
    M.F (p (Fin.last T) 0) (μ p (Fin.last T))

theorem costAct_eq (M : Model T X G) (A : S → Strat T X G) (g : Dev T X G S N) (θ : Th T X S N) :
    costAct M A g θ = costOfPath M (fun p s => (empOthers (p s) 0).1) (xact M A g θ) (devOf g θ) := by
  simp [costAct, costOfPath, ctrl, devOf]

theorem costHat_eq (M : Model T X G) (m : Flow T X) (A : S → Strat T X G) (g : Dev T X G S N)
    (θ : Th T X S N) :
    costHat M m A g θ = costOfPath M (fun _ s => m s) (xhat M m A g θ) (devOf g θ) := by
  simp [costHat, costOfPath, ctrl, devOf]

theorem abs_costOfPath_le (M : Model T X G) (B : ℝ) (hfB : ∀ t x m g, |M.f t x m g| ≤ B)
    (hFB : ∀ x m, |M.F x m| ≤ B) (μ : (Fin (T + 1) → Fin N → X) → Fin (T + 1) → Meas X)
    (p : Fin (T + 1) → Fin N → X) (d : (t : Fin T) → CompN T X G (N - 1) t) :
    |costOfPath M μ p d| ≤ (T + 1) * B := by
  unfold costOfPath
  refine (abs_add_le _ _).trans ?_
  have h1 : |∑ t : Fin T, M.f t (p t.castSucc 0) (μ p t.castSucc)
      ((d t).1 (fun s => p s 0) (fun s => empOthers (p s) 0))| ≤ T * B := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun t _ => hfB _ _ _ _).trans ?_
    simp
  have h2 := hFB (p (Fin.last T) 0) (μ p (Fin.last T))
  linarith

theorem measurable_costOfPath (M : Model T X G) (hN : 2 ≤ N)
    (μ : (Fin (T + 1) → Fin N → X) → Fin (T + 1) → Meas X) {Ω : Type} [MeasurableSpace Ω]
    (P : Ω → Fin (T + 1) → Fin N → X) (D : Ω → (t : Fin T) → CompN T X G (N - 1) t)
    (hP : Measurable P) (hD : Measurable D) :
    Measurable (fun ω => costOfPath M μ (P ω) (D ω)) := by
  haveI : ∀ t : Fin T, Countable (CompN T X G (N - 1) t) := fun t =>
    countable_compN (N - 1) (by omega) t
  exact (measurable_of_countable (fun q : (Fin (T + 1) → Fin N → X) ×
    ((t : Fin T) → CompN T X G (N - 1) t) => costOfPath M μ q.1 q.2)).comp (hP.prodMk hD)

/-- Pointwise comparison of the two costs. -/
theorem cost_diff_le (M : Model T X G) (m : Flow T X) (A : S → Strat T X G) (g : Dev T X G S N)
    (B L : ℝ) (hB : 0 ≤ B) (hL : 0 ≤ L) (hfB : ∀ t x m g, |M.f t x m g| ≤ B)
    (hFB : ∀ x m, |M.F x m| ≤ B)
    (hfL : ∀ (t : Fin T) (x : X) (g : G) (m m' : Meas X),
      |M.f t x m g - M.f t x m' g| ≤ L * distTV m m')
    (hFL : ∀ (x : X) (m m' : Meas X), |M.F x m - M.F x m'| ≤ L * distTV m m')
    (θ : Th T X S N) :
    |costAct M A g θ - costHat M m A g θ| ≤
      2 * ((T + 1) * B) * (BadSet M m A g T).indicator 1 θ +
        L * ∑ s : Fin (T + 1), distTV (empOthers (xact M A g θ s) 0).1 (m s) := by
  have hsum0 : 0 ≤ L * ∑ s : Fin (T + 1), distTV (empOthers (xact M A g θ s) 0).1 (m s) :=
    mul_nonneg hL (Finset.sum_nonneg fun _ _ => distTV_nonneg _ _)
  by_cases hθ : θ ∈ BadSet M m A g T
  · rw [Set.indicator_of_mem hθ, Pi.one_apply, mul_one]
    rw [costAct_eq, costHat_eq]
    have h1 := abs_costOfPath_le M B hfB hFB (fun p s => (empOthers (p s) 0).1) (xact M A g θ)
      (devOf g θ)
    have h2 := abs_costOfPath_le M B hfB hFB (fun _ s => m s) (xhat M m A g θ) (devOf g θ)
    have := abs_sub _ _ |>.trans (add_le_add h1 h2)
    linarith [abs_sub (costOfPath M (fun p s => (empOthers (p s) 0).1) (xact M A g θ) (devOf g θ))
      (costOfPath M (fun _ s => m s) (xhat M m A g θ) (devOf g θ))]
  · rw [Set.indicator_of_notMem hθ, mul_zero, zero_add]
    have heq : xhat M m A g θ = xact M A g θ := by
      funext s
      by_contra h
      exact hθ ⟨s, by omega, fun h' => h h'.symm⟩
    rw [costAct_eq, costHat_eq, heq]
    unfold costOfPath
    rw [Fin.sum_univ_castSucc (fun s => distTV (empOthers (xact M A g θ s) 0).1 (m s)), mul_add,
      Finset.mul_sum]
    have e : ∀ a b c d : ℝ, a + b - (c + d) = (a - c) + (b - d) := fun _ _ _ _ => by ring
    rw [e, ← Finset.sum_sub_distrib]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => ?_)
      exact hfL _ _ _ _ _
    · exact hFL _ _ _

/-- The core estimate: for a consistent frozen flow, the cost of player `0` in the `N`-player
game is asymptotically the cost of the hatted process, for every sequence of deviations. -/
theorem core (M : Model T X G) (hΨ : M.PsiMeasurable) (hA2 : M.A2) (hA3 : M.A3) [Nonempty X]
    (m₀ : Measure X) [IsProbabilityMeasure m₀] (lam : Measure S) [IsProbabilityMeasure lam]
    (m : Flow T X) (A : S → Strat T X G) (hA : Measurable A) (hcons : Consistent M m₀ lam m A)
    (g : ∀ n : ℕ, Dev T X G S (n + 2))
    (hg : ∀ n t, Measurable (fun q : I × S => g n t q.1 q.2)) :
    Tendsto (fun n => ∫ θ, |costAct M A (g n) θ - costHat M m A (g n) θ| ∂(PTh m₀ lam (n + 2)))
      atTop (𝓝 0) := by
  obtain ⟨ω, hω⟩ := omegaHyp_of_A2 M hA2
  obtain ⟨B, hB, hfB, hFB⟩ := A3_bound M hA3
  obtain ⟨L, hL, hfL, hFL⟩ := A3_nonneg M hA3
  obtain ⟨d, hdt, hd⟩ := bad_small M m₀ lam m A g hΨ hω hA hcons hg T le_rfl
  have hc := fun s => dist_close M m₀ lam m A g hΨ hω hA hcons hg s
  choose c hc0 hct hcb using hc
  have hbound : ∀ n, ∫ θ, |costAct M A (g n) θ - costHat M m A (g n) θ| ∂(PTh m₀ lam (n + 2)) ≤
      2 * ((T + 1) * B) * d n + L * ∑ s : Fin (T + 1), c s n := by
    intro n
    have hxa := measurable_xact M hΨ (N := n + 2) (by omega) A hA (g n) (hg n)
    have hxh := measurable_xhat M hΨ (N := n + 2) (by omega) m A hA (g n) (hg n)
    have hdv := measurable_devOf (N := n + 2) (by omega) (g n) (hg n)
    have hbad : MeasurableSet (BadSet M m A (g n) T) := by
      have : BadSet M m A (g n) T = ⋃ s : Fin (T + 1), {θ | xact M A (g n) θ s ≠ xhat M m A (g n) θ s} := by
        ext θ; simp only [BadSet, Set.mem_setOf_eq, Set.mem_iUnion]
        exact ⟨fun ⟨s, _, h⟩ => ⟨s, h⟩, fun ⟨s, h⟩ => ⟨s, by omega, h⟩⟩
      rw [this]
      exact MeasurableSet.iUnion fun s => (measurableSet_eq_fun
        ((measurable_pi_apply s).comp hxa) ((measurable_pi_apply s).comp hxh)).compl
    have hm1 : Measurable (fun θ => costAct M A (g n) θ) := by
      simp_rw [costAct_eq]
      exact measurable_costOfPath M (by omega) _ _ _ hxa hdv
    have hm2 : Measurable (fun θ => costHat M m A (g n) θ) := by
      simp_rw [costHat_eq]
      exact measurable_costOfPath M (by omega) _ _ _ hxh hdv
    have hint : Integrable (fun θ => |costAct M A (g n) θ - costHat M m A (g n) θ|)
        (PTh m₀ lam (n + 2)) := by
      refine Integrable.of_bound ((hm1.sub hm2).abs).aestronglyMeasurable (2 * ((T + 1) * B))
        (Eventually.of_forall fun θ => ?_)
      rw [Real.norm_eq_abs, abs_abs, costAct_eq, costHat_eq]
      have h1 := abs_costOfPath_le M B hfB hFB (fun p s => (empOthers (p s) 0).1)
        (xact M A (g n) θ) (devOf (g n) θ)
      have h2 := abs_costOfPath_le M B hfB hFB (fun _ s => m s) (xhat M m A (g n) θ)
        (devOf (g n) θ)
      linarith [abs_sub (costOfPath M (fun p s => (empOthers (p s) 0).1) (xact M A (g n) θ)
        (devOf (g n) θ)) (costOfPath M (fun _ s => m s) (xhat M m A (g n) θ) (devOf (g n) θ))]
    have hdi : ∀ s : Fin (T + 1), Integrable (fun θ => distTV (empOthers (xact M A (g n) θ s) 0).1
        (m s)) (PTh m₀ lam (n + 2)) := fun s =>
      integrable_comp_finite _ _ hxa (fun p => distTV (empOthers (p s) 0).1 (m s))
    have hi2 : Integrable (fun θ => 2 * ((T + 1) * B) * (BadSet M m A (g n) T).indicator 1 θ +
        L * ∑ s : Fin (T + 1), distTV (empOthers (xact M A (g n) θ s) 0).1 (m s))
        (PTh m₀ lam (n + 2)) :=
      (((integrable_const (1 : ℝ)).indicator hbad).const_mul _).add
        ((integrable_finset_sum _ fun s _ => hdi s).const_mul _)
    have hI : ∫ θ, (2 * ((T + 1) * B) * (BadSet M m A (g n) T).indicator 1 θ +
        L * ∑ s : Fin (T + 1), distTV (empOthers (xact M A (g n) θ s) 0).1 (m s))
          ∂(PTh m₀ lam (n + 2)) =
        2 * ((T + 1) * B) * (PTh m₀ lam (n + 2)).real (BadSet M m A (g n) T) +
        L * ∑ s : Fin (T + 1), ∫ θ, distTV (empOthers (xact M A (g n) θ s) 0).1 (m s)
          ∂(PTh m₀ lam (n + 2)) := by
      have ia : Integrable (fun θ => 2 * ((T + 1) * B) * (BadSet M m A (g n) T).indicator 1 θ)
          (PTh m₀ lam (n + 2)) := by
        exact ((integrable_const (1 : ℝ)).indicator hbad).const_mul _
      have ib : Integrable (fun θ => L * ∑ s : Fin (T + 1),
          distTV (empOthers (xact M A (g n) θ s) 0).1 (m s)) (PTh m₀ lam (n + 2)) :=
        (integrable_finset_sum _ fun s _ => hdi s).const_mul _
      rw [integral_add ia ib, integral_const_mul, integral_const_mul,
        integral_finset_sum _ fun s _ => hdi s, integral_indicator_one hbad]
    have h0 := integral_mono hint hi2
      (fun θ => cost_diff_le M m A (g n) B L hB hL hfB hFB hfL hFL θ)
    rw [hI] at h0
    have h1 : 2 * ((T + 1) * B) * (PTh m₀ lam (n + 2)).real (BadSet M m A (g n) T) ≤
        2 * ((T + 1) * B) * d n :=
      mul_le_mul_of_nonneg_left (hd n) (by positivity)
    have h2 : L * ∑ s : Fin (T + 1), ∫ θ, distTV (empOthers (xact M A (g n) θ s) 0).1 (m s)
        ∂(PTh m₀ lam (n + 2)) ≤ L * ∑ s : Fin (T + 1), c s n :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => hcb s n 0) hL
    linarith
  have hlim : Tendsto (fun n => 2 * ((T + 1) * B) * d n + L * ∑ s : Fin (T + 1), c s n) atTop
      (𝓝 0) := by
    have h1 := hdt.const_mul (2 * ((T + 1) * B))
    have h2 := (tendsto_finsetSum (Finset.univ : Finset (Fin (T + 1)))
      (fun s _ => hct s)).const_mul L
    simpa using h1.add h2
  exact squeeze_zero (fun n => integral_nonneg fun θ => abs_nonneg _) hbound hlim

end ProgCorrMFG.Approx.Cpl


open MeasureTheory ProbabilityTheory unitInterval Filter Topology ProgCorrMFG.Approx
  ProgCorrMFG.Approx.Cpl

theorem solution {T : ℕ} {X G S : Type} [Fintype X] [DecidableEq X] [Nonempty X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] [Fintype G] [MeasurableSpace G]
    [DiscreteMeasurableSpace G] [MeasurableSpace S]
    (M : Model T X G) (hΨ : M.PsiMeasurable) (hA2 : M.A2) (hA3 : M.A3)
    (m₀ : Measure X) [IsProbabilityMeasure m₀] (lam : Measure S) [IsProbabilityMeasure lam]
    (m : Flow T X) (A : S → Strat T X G) (hA : Measurable A) (hcons : Consistent M m₀ lam m A)
    (g : ∀ n : ℕ, Dev T X G S (n + 2))
    (hg : ∀ n t, Measurable (fun q : I × S => g n t q.1 q.2)) :
    Tendsto (fun n => ∫ θ, |costAct M A (g n) θ - costHat M m A (g n) θ| ∂(PTh m₀ lam (n + 2)))
      atTop (𝓝 0) :=
  core M hΨ hA2 hA3 m₀ lam m A hA hcons g hg
