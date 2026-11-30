-- Prove2me | Definitions.hex_dc.hex_5f.Def_EthierKurtz_gp_support_C
-- name    : EthierKurtz_gp_support_C
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T20:13:01.387776+00:00
-- url     : https://prove2.me/theorems/dc5ff6db-4ec5-4eb5-b4a6-a5fede6b690e
-- title:
--   Gaussian potentials III: Hörmander conditions, Fourier analysis, Schur test
-- statement:
--   Support library (part 3 of 4) for the Gaussian potential estimates of Stroock–Varadhan, Chapter 7, §7.1.
--
--   For the truncated parabolic kernel
--   $$K_\eta((t,x),(s,y))=\mathbf 1_{\{s-t>\eta\}}\,e^{-\lambda(s-t)}\,k(t,s,y-x)$$
--   it proves the Hörmander-type smoothness conditions on parabolic cylinders (in both variables) with a constant depending only on $d,c,M$; the Fourier representation of $\int\chi\,P_C(\partial_e\partial_{e'}f)$ and Plancherel on time slices; the $L^2$ Schur test and an $L^2$ duality lemma. Sorry-free.
-- source:
--   Stroock–Varadhan, Multidimensional Diffusion Processes (Springer 1979), Chapter 7, §7.1 (the operator G_λ for coefficients a(t) independent of x and its L^p estimates; Calderón–Zygmund estimates of the Appendix); Krylov, Lectures on Elliptic and Parabolic Equations in Sobolev Spaces (AMS GSM 96, 2008), Ch. 4.

import Definitions.hex_0a.hex_44.Def_EthierKurtz_gp_support_B
section
open MeasureTheory
open scoped ENNReal NNReal
namespace EthierKurtz.AN
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
noncomputable def KK (κ : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (lam η : ℝ)
    (z w : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ :=
  if η < w.1 - z.1 then Real.exp (-lam * (w.1 - z.1)) * κ z.1 w.1 (w.2 - z.2) else 0
lemma tail_rpow {sg : ℝ} (hsg : 0 < sg) : 1 / (sg * Real.sqrt sg) = sg ^ (-(3 / 2 : ℝ)) := by
  rw [Real.sqrt_eq_rpow, Real.rpow_neg hsg.le, one_div]
  congr 1
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hsg, Real.rpow_one]
lemma lint_tail {a : ℝ} (ha : 0 < a) :
    ∫⁻ sg in Set.Ioi a, ENNReal.ofReal (1 / (sg * Real.sqrt sg)) =
      ENNReal.ofReal (2 / Real.sqrt a) := by
  rw [setLIntegral_congr_fun measurableSet_Ioi (fun sg (hsg : sg ∈ Set.Ioi a) =>
    by rw [tail_rpow (lt_trans ha hsg)])]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt (by norm_num) ha)
    ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun sg hsg =>
      Real.rpow_nonneg (lt_trans ha hsg).le _))]
  rw [integral_Ioi_rpow_of_lt (by norm_num) ha]
  congr 1
  rw [Real.sqrt_eq_rpow, show (-(3 / 2 : ℝ) + 1) = -(1/2) by norm_num, Real.rpow_neg ha.le]
  field_simp
lemma lint_tail_t (s a C : ℝ) (ha : 0 < a) :
    ∫⁻ t, (Set.Iio (s - a)).indicator
      (fun t => ENNReal.ofReal (C / ((s - t) * Real.sqrt (s - t)))) t ≤
      ENNReal.ofReal (2 * C / Real.sqrt a) := by
  have h1 : ∀ t, (Set.Iio (s - a)).indicator
      (fun t => ENNReal.ofReal (C / ((s - t) * Real.sqrt (s - t)))) t =
      (fun sg => (Set.Ioi a).indicator
        (fun sg => ENNReal.ofReal (C / (sg * Real.sqrt sg))) sg) (s - t) := by
    intro t
    simp only [Set.indicator, Set.mem_Iio, Set.mem_Ioi]
    congr 1
    exact propext ⟨fun h => by linarith, fun h => by linarith⟩
  simp_rw [h1]
  rw [lintegral_sub_left_eq_self (fun sg => (Set.Ioi a).indicator
        (fun sg => ENNReal.ofReal (C / (sg * Real.sqrt sg))) sg) s]
  rw [lintegral_indicator measurableSet_Ioi]
  rcases le_or_gt C 0 with hC | hC
  · calc ∫⁻ sg in Set.Ioi a, ENNReal.ofReal (C / (sg * Real.sqrt sg))
        = ∫⁻ sg in Set.Ioi a, 0 := by
          refine setLIntegral_congr_fun measurableSet_Ioi fun sg hsg => ?_
          have : 0 < sg := lt_trans ha hsg
          rw [ENNReal.ofReal_eq_zero]
          exact div_nonpos_of_nonpos_of_nonneg hC (by positivity)
      _ ≤ _ := by simp
  refine le_of_eq ?_
  calc ∫⁻ sg in Set.Ioi a, ENNReal.ofReal (C / (sg * Real.sqrt sg))
      = ∫⁻ sg in Set.Ioi a, ENNReal.ofReal C * ENNReal.ofReal (1 / (sg * Real.sqrt sg)) := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun sg hsg => ?_
        rw [← ENNReal.ofReal_mul hC.le, mul_one_div]
    _ = ENNReal.ofReal (2 * C / Real.sqrt a) := by
        rw [lintegral_const_mul _ (by fun_prop), lint_tail ha, ← ENNReal.ofReal_mul hC.le]
        congr 1; ring
lemma exp_diff_le {lam sg sg' m : ℝ} (hlam : 0 ≤ lam) (hm : 0 < m) (h1 : m ≤ sg) (h2 : m ≤ sg') :
    |Real.exp (-lam * sg) - Real.exp (-lam * sg')| ≤ |sg - sg'| / m := by
  have key : ∀ a b : ℝ, m ≤ a → a ≤ b →
      Real.exp (-lam * a) - Real.exp (-lam * b) ≤ (b - a) / m := by
    intro a b ha hab
    have e1 : Real.exp (-lam * a) - Real.exp (-lam * b) =
        Real.exp (-lam * a) * (1 - Real.exp (-(lam * (b - a)))) := by
      rw [mul_sub, mul_one, ← Real.exp_add]; ring_nf
    have e2 : 1 - Real.exp (-(lam * (b - a))) ≤ lam * (b - a) := by
      have := Real.add_one_le_exp (-(lam * (b - a))); linarith
    have e3 : Real.exp (-lam * a) ≤ Real.exp (-lam * m) :=
      Real.exp_le_exp.2 (by nlinarith)
    have e4 : lam * m * Real.exp (-lam * m) ≤ 1 := by
      have := Real.add_one_le_exp (lam * m)
      have h5 : Real.exp (lam * m) * Real.exp (-lam * m) = 1 := by
        rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos (-lam * m)]
    rw [e1]
    have hba : 0 ≤ b - a := by linarith
    have h6 : 0 ≤ 1 - Real.exp (-(lam * (b - a))) := by
      have : Real.exp (-(lam * (b - a))) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
      linarith
    calc Real.exp (-lam * a) * (1 - Real.exp (-(lam * (b - a))))
        ≤ Real.exp (-lam * m) * (lam * (b - a)) :=
          mul_le_mul e3 e2 h6 (Real.exp_pos _).le
      _ = (lam * m * Real.exp (-lam * m)) * (b - a) / m := by field_simp
      _ ≤ 1 * (b - a) / m := by gcongr
      _ = (b - a) / m := by ring
  rcases le_total sg sg' with h | h
  · have := key sg sg' h1 h
    have h' : Real.exp (-lam * sg') ≤ Real.exp (-lam * sg) := Real.exp_le_exp.2 (by nlinarith)
    rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith), neg_sub]
    exact this
  · have := key sg' sg h2 h
    have h' : Real.exp (-lam * sg) ≤ Real.exp (-lam * sg') := Real.exp_le_exp.2 (by nlinarith)
    rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith), neg_sub]
    exact this
lemma inv_cube_le {sg sg₀ : ℝ} (h0 : 0 < sg₀) (h : 3 / 4 * sg₀ ≤ sg) :
    1 / (sg * Real.sqrt sg) ≤ 2 / (sg₀ * Real.sqrt sg₀) := by
  have hsg : 0 < sg := by linarith
  have hs : Real.sqrt sg₀ * (3 / 4) ≤ Real.sqrt sg := by
    calc Real.sqrt sg₀ * (3 / 4) = Real.sqrt (sg₀ * (9 / 16)) := by
          rw [Real.sqrt_mul h0.le, show (9 / 16 : ℝ) = (3 / 4) ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
      _ ≤ Real.sqrt sg := Real.sqrt_le_sqrt (by linarith)
  have hs0 : 0 < Real.sqrt sg₀ := Real.sqrt_pos.2 h0
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul h hs (by positivity) hsg.le]
structure KB (κ : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (A1 A2 A3 A4 : ℝ) : Prop where
  meas : ∀ t s, t < s → Measurable (κ t s)
  L1 : ∀ t s, t < s → ∫⁻ u, ‖κ t s u‖ₑ ≤ ENNReal.ofReal (A1 / (s - t))
  M2 : ∀ t s, t < s → ∫⁻ u, ENNReal.ofReal (‖u‖ ^ 2) * ‖κ t s u‖ₑ ≤ ENNReal.ofReal A2
  Sh : ∀ t s, t < s → ∀ δ, ∫⁻ u, ‖κ t s (u + δ) - κ t s u‖ₑ ≤
    ENNReal.ofReal (A3 * ‖δ‖ / ((s - t) * Real.sqrt (s - t)))
  Ts : ∀ t s s', t < s → s ≤ s' → ∫⁻ u, ‖κ t s' u - κ t s u‖ₑ ≤
    ENNReal.ofReal (A4 * Real.sqrt (s' - s) / ((s - t) * Real.sqrt (s - t)))
lemma cheb {f : EuclideanSpace ℝ (Fin d) → ℝ} {A2 ρ : ℝ} (hρ : 0 < ρ)
    (hf : ∫⁻ u, ENNReal.ofReal (‖u‖ ^ 2) * ‖f u‖ₑ ≤ ENNReal.ofReal A2) :
    ∫⁻ u, {u : EuclideanSpace ℝ (Fin d) | ρ < ‖u‖}.indicator (fun u => ‖f u‖ₑ) u ≤
      ENNReal.ofReal (A2 / ρ ^ 2) := by
  have hρ2 : 0 < ρ ^ 2 := by positivity
  rw [ENNReal.ofReal_div_of_pos hρ2, ENNReal.le_div_iff_mul_le (by simp [hρ.ne']) (by simp), mul_comm,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine le_trans (lintegral_mono fun u => ?_) hf
  simp only [Set.indicator, Set.mem_ofPred_eq]
  split_ifs with h
  · gcongr
  · simp
lemma norm_le_coord {v : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr : 0 ≤ r) (h : ∀ i, |v i| ≤ r) :
    ‖v‖ ≤ Real.sqrt d * r := by
  rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq hr, ← Real.sqrt_mul (Nat.cast_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ i, ‖v i‖ ^ 2 ≤ ∑ _i : Fin d, r ^ 2 := by
        gcongr with i
        rw [Real.norm_eq_abs]; exact h i
    _ = d * r ^ 2 := by simp
lemma coord_le_norm (v : EuclideanSpace ℝ (Fin d)) (i : Fin d) : |v i| ≤ ‖v‖ := by
  have := PiLp.norm_apply_le v i
  simpa [Real.norm_eq_abs] using this
lemma enorm_KK_le {κ : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {lam η : ℝ} (hlam : 0 ≤ lam)
    (hη : 0 ≤ η) (z w : ℝ × EuclideanSpace ℝ (Fin d)) :
    ‖KK κ lam η z w‖ₑ ≤ if η < w.1 - z.1 then ‖κ z.1 w.1 (w.2 - z.2)‖ₑ else 0 := by
  unfold KK
  split_ifs with h
  · rw [enorm_mul]
    have : ‖Real.exp (-lam * (w.1 - z.1))‖ₑ ≤ 1 := by
      rw [Real.enorm_eq_ofReal (Real.exp_pos _).le]
      exact ENNReal.ofReal_le_one.2 (Real.exp_le_one_iff.2 (by nlinarith))
    calc _ ≤ 1 * ‖κ z.1 w.1 (w.2 - z.2)‖ₑ := by gcongr
      _ = _ := one_mul _
  · simp
lemma meas_ite {α : Type*} [MeasurableSpace α] (p : Prop) [Decidable p] {f : α → ℝ≥0∞}
    (hf : p → Measurable f) : Measurable (fun x => if p then f x else 0) := by
  by_cases hp : p
  · simpa [hp] using hf hp
  · simp [hp]
lemma ite_diff_le (a b : Prop) [Decidable a] [Decidable b] {E1 E2 : ℝ} (k1 k2 : ℝ)
    (hE1 : |E1| ≤ 1) (hE2 : |E2| ≤ 1) :
    ‖(if a then E1 * k1 else 0) - (if b then E2 * k2 else 0)‖ₑ ≤
      ENNReal.ofReal |E1 - E2| * ‖k1‖ₑ + ‖k1 - k2‖ₑ +
        (if (a ↔ b) then 0 else 1) * (‖k1‖ₑ + ‖k2‖ₑ) := by
  have n1 : ‖E1‖ₑ ≤ 1 := by
    rw [Real.enorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_one.2 hE1
  have n2 : ‖E2‖ₑ ≤ 1 := by
    rw [Real.enorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_one.2 hE2
  by_cases ha : a <;> by_cases hb : b <;> simp only [ha, hb, if_true, if_false, iff_self,
    iff_true, true_iff, iff_false, false_iff, not_true, not_false_eq_true, zero_mul, add_zero,
    one_mul, sub_zero, zero_sub, enorm_neg]
  · rw [show E1 * k1 - E2 * k2 = (E1 - E2) * k1 + E2 * (k1 - k2) by ring]
    refine (enorm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [enorm_mul, Real.enorm_eq_ofReal_abs]
    · rw [enorm_mul]
      calc ‖E2‖ₑ * ‖k1 - k2‖ₑ ≤ 1 * ‖k1 - k2‖ₑ := by gcongr
        _ = _ := one_mul _
  · rw [enorm_mul]
    calc ‖E1‖ₑ * ‖k1‖ₑ ≤ 1 * ‖k1‖ₑ := by gcongr
      _ ≤ _ := by rw [one_mul]; exact le_add_left le_self_add
  · rw [enorm_mul]
    calc ‖E2‖ₑ * ‖k2‖ₑ ≤ 1 * ‖k2‖ₑ := by gcongr
      _ ≤ _ := by rw [one_mul]; exact le_add_left le_add_self
  · simp
lemma lint_sub_left {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (y : EuclideanSpace ℝ (Fin d)) :
    ∫⁻ x, f (y - x) = ∫⁻ u, f u := lintegral_sub_left_eq_self f y
lemma H2_case1 {κ : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {A1 A2 A3 A4 : ℝ}
    (hB : KB κ A1 A2 A3 A4) (hA2 : 0 ≤ A2)
    {lam η : ℝ} (hlam : 0 ≤ lam) (hη : 0 ≤ η) {r : ℝ} (hr : 0 < r) {s₀ s : ℝ}
    {y₀ y : EuclideanSpace ℝ (Fin d)} (hy : ∀ i, |y i - y₀ i| ≤ r) (t : ℝ)
    (h1 : |t - s₀| ≤ 4 * r ^ 2) :
    ∫⁻ x, {z : ℝ × EuclideanSpace ℝ (Fin d) | 4 * r ^ 2 < |z.1 - s₀| ∨
        ∃ i, 2 * r < |z.2 i - y₀ i|}.indicator
      (fun z => ‖KK κ lam η z (s, y) - KK κ lam η z (s₀, y₀)‖ₑ) (t, x) ≤
      ENNReal.ofReal (2 * A2 / r ^ 2) := by
  set R := {z : ℝ × EuclideanSpace ℝ (Fin d) | 4 * r ^ 2 < |z.1 - s₀| ∨
        ∃ i, 2 * r < |z.2 i - y₀ i|}
  set P1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun x => if η < s - t then
    {x : EuclideanSpace ℝ (Fin d) | r < ‖y - x‖}.indicator (fun x => ‖κ t s (y - x)‖ₑ) x else 0
  set P2 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun x => if η < s₀ - t then
    {x : EuclideanSpace ℝ (Fin d) | 2 * r < ‖y₀ - x‖}.indicator
      (fun x => ‖κ t s₀ (y₀ - x)‖ₑ) x else 0
  have hpt : ∀ x, R.indicator (fun z => ‖KK κ lam η z (s, y) - KK κ lam η z (s₀, y₀)‖ₑ) (t, x)
      ≤ P1 x + P2 x := by
    intro x
    by_cases hx : (t, x) ∈ R
    · rw [Set.indicator_of_mem hx]
      obtain ⟨i, hi⟩ : ∃ i, 2 * r < |x i - y₀ i| := by
        rcases hx with h | h
        · exact absurd h (not_lt.2 h1)
        · exact h
      have n1 : 2 * r < ‖y₀ - x‖ := by
        have := coord_le_norm (y₀ - x) i
        simp only [PiLp.sub_apply] at this
        rw [abs_sub_comm] at hi
        linarith
      have n2 : r < ‖y - x‖ := by
        have := coord_le_norm (y - x) i
        simp only [PiLp.sub_apply] at this
        have h3 := hy i
        have h4 := abs_sub_le (x i) (y i) (y₀ i)
        rw [abs_sub_comm (x i) (y i)] at h4
        linarith
      refine (enorm_sub_le).trans (add_le_add ?_ ?_)
      · refine (enorm_KK_le hlam hη _ _).trans ?_
        simp only [P1]
        split_ifs with h
        · rw [Set.indicator_of_mem (show x ∈ {x : EuclideanSpace ℝ (Fin d) | r < ‖y - x‖} from n2)]
        · exact le_rfl
      · refine (enorm_KK_le hlam hη _ _).trans ?_
        simp only [P2]
        split_ifs with h
        · rw [Set.indicator_of_mem
            (show x ∈ {x : EuclideanSpace ℝ (Fin d) | 2 * r < ‖y₀ - x‖} from n1)]
        · exact le_rfl
    · rw [Set.indicator_of_notMem hx]; exact zero_le'
  have hP2m : Measurable P2 := by
    refine meas_ite _ fun h => Measurable.indicator ?_ ?_
    · exact ((hB.meas t s₀ (by linarith)).comp (measurable_const.sub measurable_id)).enorm
    · exact measurableSet_lt measurable_const (measurable_const.sub measurable_id).norm
  have hP1 : ∫⁻ x, P1 x ≤ ENNReal.ofReal (A2 / r ^ 2) := by
    simp only [P1]
    split_ifs with h
    · have e : ∀ x, {x : EuclideanSpace ℝ (Fin d) | r < ‖y - x‖}.indicator
          (fun x => ‖κ t s (y - x)‖ₑ) x =
          (fun u => {u : EuclideanSpace ℝ (Fin d) | r < ‖u‖}.indicator
            (fun u => ‖κ t s u‖ₑ) u) (y - x) := fun x => by simp [Set.indicator]
      simp_rw [e]
      rw [lint_sub_left (f := fun u => {u : EuclideanSpace ℝ (Fin d) | r < ‖u‖}.indicator
            (fun u => ‖κ t s u‖ₑ) u) y]
      exact cheb hr (hB.M2 t s (by linarith))
    · simp
  have hP2 : ∫⁻ x, P2 x ≤ ENNReal.ofReal (A2 / r ^ 2) := by
    simp only [P2]
    split_ifs with h
    · have e : ∀ x, {x : EuclideanSpace ℝ (Fin d) | 2 * r < ‖y₀ - x‖}.indicator
          (fun x => ‖κ t s₀ (y₀ - x)‖ₑ) x =
          (fun u => {u : EuclideanSpace ℝ (Fin d) | 2 * r < ‖u‖}.indicator
            (fun u => ‖κ t s₀ u‖ₑ) u) (y₀ - x) := fun x => by simp [Set.indicator]
      simp_rw [e]
      rw [lint_sub_left (f := fun u => {u : EuclideanSpace ℝ (Fin d) | 2 * r < ‖u‖}.indicator
            (fun u => ‖κ t s₀ u‖ₑ) u) y₀]
      refine (cheb (by linarith) (hB.M2 t s₀ (by linarith))).trans ?_
      gcongr
      nlinarith
    · simp
  calc _ ≤ ∫⁻ x, (P1 x + P2 x) := lintegral_mono hpt
    _ = (∫⁻ x, P1 x) + ∫⁻ x, P2 x := lintegral_add_right _ hP2m
    _ ≤ ENNReal.ofReal (A2 / r ^ 2) + ENNReal.ofReal (A2 / r ^ 2) := add_le_add hP1 hP2
    _ = ENNReal.ofReal (2 * A2 / r ^ 2) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
lemma exp_abs_le_one {lam sg : ℝ} (hlam : 0 ≤ lam) (hsg : 0 ≤ sg) : |Real.exp (-lam * sg)| ≤ 1 := by
  rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_one_iff.2 (by nlinarith)
lemma H2_case2 {κ : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {A1 A2 A3 A4 : ℝ}
    (hB : KB κ A1 A2 A3 A4) (hA1 : 0 ≤ A1) (hA3 : 0 ≤ A3) (hA4 : 0 ≤ A4)
    {lam η : ℝ} (hlam : 0 ≤ lam) (hη : 0 ≤ η) {r : ℝ} (hr : 0 < r) {s₀ s : ℝ}
    {y₀ y : EuclideanSpace ℝ (Fin d)} (hs : |s - s₀| ≤ r ^ 2) (hy : ∀ i, |y i - y₀ i| ≤ r)
    (t : ℝ) (h2 : t < s₀ - 4 * r ^ 2) :
    ∫⁻ x, {z : ℝ × EuclideanSpace ℝ (Fin d) | 4 * r ^ 2 < |z.1 - s₀| ∨
        ∃ i, 2 * r < |z.2 i - y₀ i|}.indicator
      (fun z => ‖KK κ lam η z (s, y) - KK κ lam η z (s₀, y₀)‖ₑ) (t, x) ≤
      ENNReal.ofReal ((2 * Real.sqrt d * A3 + A1 + 2 * A4) * r /
          ((s₀ - t) * Real.sqrt (s₀ - t))) +
        (Set.Icc (min s s₀ - η) (max s s₀ - η)).indicator
          (fun _ => ENNReal.ofReal (A1 / r ^ 2)) t := by
  have hs' := abs_le.1 hs
  have hr2 : 0 < r ^ 2 := by positivity
  have hsg₀ : 4 * r ^ 2 < s₀ - t := by linarith
  have hsg₀p : 0 < s₀ - t := by linarith
  have hsg : 3 / 4 * (s₀ - t) ≤ s - t := by linarith
  have hsg3 : 3 * r ^ 2 < s - t := by linarith
  have hts : t < s := by linarith
  have hts₀ : t < s₀ := by linarith
  have hsgp : 0 < s - t := by linarith
  set m : ℝ≥0∞ := if (η < s - t ↔ η < s₀ - t) then 0 else 1 with hm
  set Δ := Real.exp (-lam * (s - t)) - Real.exp (-lam * (s₀ - t)) with hΔ
  set Q1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun x => ‖κ t s (y - x) - κ t s (y₀ - x)‖ₑ
  set Q2 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun x => ENNReal.ofReal |Δ| * ‖κ t s (y₀ - x)‖ₑ
  set Q3 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun x => ‖κ t s (y₀ - x) - κ t s₀ (y₀ - x)‖ₑ
  set Q4 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun x =>
    m * (‖κ t s (y₀ - x)‖ₑ + ‖κ t s₀ (y₀ - x)‖ₑ)
  have mk : Measurable fun x : EuclideanSpace ℝ (Fin d) => κ t s (y₀ - x) :=
    (hB.meas t s hts).comp (measurable_const.sub measurable_id)
  have mk₀ : Measurable fun x : EuclideanSpace ℝ (Fin d) => κ t s₀ (y₀ - x) :=
    (hB.meas t s₀ hts₀).comp (measurable_const.sub measurable_id)
  have hpt : ∀ x, {z : ℝ × EuclideanSpace ℝ (Fin d) | 4 * r ^ 2 < |z.1 - s₀| ∨
        ∃ i, 2 * r < |z.2 i - y₀ i|}.indicator
      (fun z => ‖KK κ lam η z (s, y) - KK κ lam η z (s₀, y₀)‖ₑ) (t, x) ≤
      Q1 x + Q2 x + Q3 x + Q4 x := by
    intro x
    refine (Set.indicator_le_self _ _ _).trans ?_
    simp only
    rw [show KK κ lam η (t, x) (s, y) - KK κ lam η (t, x) (s₀, y₀) =
      (KK κ lam η (t, x) (s, y) - KK κ lam η (t, x) (s, y₀)) +
      (KK κ lam η (t, x) (s, y₀) - KK κ lam η (t, x) (s₀, y₀)) by ring]
    refine (enorm_add_le _ _).trans ?_
    rw [add_assoc, add_assoc]
    refine add_le_add ?_ ?_
    · simp only [KK, Q1]
      split_ifs with h
      · rw [← mul_sub, enorm_mul]
        have : ‖Real.exp (-lam * (s - t))‖ₑ ≤ 1 := by
          rw [Real.enorm_eq_ofReal_abs]
          exact ENNReal.ofReal_le_one.2 (exp_abs_le_one hlam hsgp.le)
        calc _ ≤ 1 * ‖κ t s (y - x) - κ t s (y₀ - x)‖ₑ := by gcongr
          _ = _ := one_mul _
      · simp
    · simp only [KK]
      refine (ite_diff_le _ _ _ _ (exp_abs_le_one hlam hsgp.le)
        (exp_abs_le_one hlam hsg₀p.le)).trans ?_
      simp only [Q2, Q3, Q4, hm, hΔ]
      rw [add_assoc]
  have mQ2 : Measurable Q2 := measurable_const.mul mk.enorm
  have mQ3 : Measurable Q3 := (mk.sub mk₀).enorm
  have mQ4 : Measurable Q4 := measurable_const.mul (mk.enorm.add mk₀.enorm)
  have iK : ∫⁻ x, ‖κ t s (y₀ - x)‖ₑ ≤ ENNReal.ofReal (A1 / (s - t)) := by
    rw [lint_sub_left (f := fun u => ‖κ t s u‖ₑ) y₀]; exact hB.L1 t s hts
  have iK₀ : ∫⁻ x, ‖κ t s₀ (y₀ - x)‖ₑ ≤ ENNReal.ofReal (A1 / (s₀ - t)) := by
    rw [lint_sub_left (f := fun u => ‖κ t s₀ u‖ₑ) y₀]; exact hB.L1 t s₀ hts₀
  have hcube : 1 / ((s - t) * Real.sqrt (s - t)) ≤ 2 / ((s₀ - t) * Real.sqrt (s₀ - t)) :=
    inv_cube_le hsg₀p hsg
  have hsq0 : 2 * r < Real.sqrt (s₀ - t) := by
    rw [show 2 * r = Real.sqrt ((2 * r) ^ 2) by rw [Real.sqrt_sq (by linarith)]]
    exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  have hsqp : 0 < Real.sqrt (s₀ - t) := Real.sqrt_pos.2 hsg₀p
  have hQ1 : ∫⁻ x, Q1 x ≤ ENNReal.ofReal (2 * Real.sqrt d * A3 * r /
      ((s₀ - t) * Real.sqrt (s₀ - t))) := by
    have e : ∀ x, Q1 x = (fun u => ‖κ t s (u + (y - y₀)) - κ t s u‖ₑ) (y₀ - x) := by
      intro x; simp only [Q1]; congr 3; abel
    simp_rw [e]
    rw [lint_sub_left (f := fun u => ‖κ t s (u + (y - y₀)) - κ t s u‖ₑ) y₀]
    refine (hB.Sh t s hts _).trans (ENNReal.ofReal_le_ofReal ?_)
    have hδ : ‖y - y₀‖ ≤ Real.sqrt d * r := norm_le_coord hr.le (fun i => by simpa using hy i)
    calc A3 * ‖y - y₀‖ / ((s - t) * Real.sqrt (s - t))
        = A3 * ‖y - y₀‖ * (1 / ((s - t) * Real.sqrt (s - t))) := by ring
      _ ≤ A3 * (Real.sqrt d * r) * (2 / ((s₀ - t) * Real.sqrt (s₀ - t))) := by
          gcongr
      _ = _ := by ring
  have hQ2 : ∫⁻ x, Q2 x ≤ ENNReal.ofReal (A1 * r / ((s₀ - t) * Real.sqrt (s₀ - t))) := by
    simp only [Q2]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (show ENNReal.ofReal |Δ| * ∫⁻ x, ‖κ t s (y₀ - x)‖ₑ ≤
      ENNReal.ofReal |Δ| * ENNReal.ofReal (A1 / (s - t)) by gcongr).trans ?_
    rw [← ENNReal.ofReal_mul (abs_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hm' : 0 < 3 / 4 * (s₀ - t) := by linarith
    have hΔle : |Δ| ≤ r ^ 2 / (3 / 4 * (s₀ - t)) := by
      refine (exp_diff_le hlam hm' hsg (by linarith)).trans ?_
      gcongr
      rw [show s - t - (s₀ - t) = s - s₀ by ring]; exact hs
    have hA1sg : A1 / (s - t) ≤ A1 / (3 / 4 * (s₀ - t)) := by gcongr
    calc |Δ| * (A1 / (s - t)) ≤ r ^ 2 / (3 / 4 * (s₀ - t)) * (A1 / (3 / 4 * (s₀ - t))) :=
          mul_le_mul hΔle hA1sg (by positivity) (by positivity)
      _ = 16 / 9 * A1 * r * (r / ((s₀ - t) * (s₀ - t))) := by field_simp; ring
      _ ≤ 16 / 9 * A1 * r * (1 / 2 / ((s₀ - t) * Real.sqrt (s₀ - t))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have h7 : Real.sqrt (s₀ - t) * Real.sqrt (s₀ - t) = s₀ - t :=
            Real.mul_self_sqrt hsg₀p.le
          have h8 := mul_le_mul_of_nonneg_left hsq0.le
            (mul_nonneg hsg₀p.le hsqp.le)
          nlinarith
      _ ≤ A1 * r / ((s₀ - t) * Real.sqrt (s₀ - t)) := by
          have hY : 0 ≤ A1 * r / ((s₀ - t) * Real.sqrt (s₀ - t)) := by positivity
          have : 16 / 9 * A1 * r * (1 / 2 / ((s₀ - t) * Real.sqrt (s₀ - t))) =
            8 / 9 * (A1 * r / ((s₀ - t) * Real.sqrt (s₀ - t))) := by ring
          rw [this]; linarith
  have hQ3 : ∫⁻ x, Q3 x ≤ ENNReal.ofReal (2 * A4 * r / ((s₀ - t) * Real.sqrt (s₀ - t))) := by
    have e : ∀ x, Q3 x = (fun u => ‖κ t s u - κ t s₀ u‖ₑ) (y₀ - x) := fun x => rfl
    simp_rw [e]
    rw [lint_sub_left (f := fun u => ‖κ t s u - κ t s₀ u‖ₑ) y₀]
    rcases le_or_gt s s₀ with hss | hss
    · simp_rw [enorm_sub_rev (κ t s _)]
      refine (hB.Ts t s s₀ hts hss).trans (ENNReal.ofReal_le_ofReal ?_)
      have : Real.sqrt (s₀ - s) ≤ r := by
        rw [show r = Real.sqrt (r ^ 2) by rw [Real.sqrt_sq hr.le]]
        exact Real.sqrt_le_sqrt (by linarith)
      calc A4 * Real.sqrt (s₀ - s) / ((s - t) * Real.sqrt (s - t))
          = A4 * Real.sqrt (s₀ - s) * (1 / ((s - t) * Real.sqrt (s - t))) := by ring
        _ ≤ A4 * r * (2 / ((s₀ - t) * Real.sqrt (s₀ - t))) := by gcongr
        _ = _ := by ring
    · refine (hB.Ts t s₀ s hts₀ hss.le).trans (ENNReal.ofReal_le_ofReal ?_)
      have : Real.sqrt (s - s₀) ≤ r := by
        rw [show r = Real.sqrt (r ^ 2) by rw [Real.sqrt_sq hr.le]]
        exact Real.sqrt_le_sqrt (by linarith)
      calc A4 * Real.sqrt (s - s₀) / ((s₀ - t) * Real.sqrt (s₀ - t))
          ≤ A4 * r / ((s₀ - t) * Real.sqrt (s₀ - t)) := by gcongr
        _ ≤ _ := by
          gcongr
          nlinarith
  have hQ4 : ∫⁻ x, Q4 x ≤ (Set.Icc (min s s₀ - η) (max s s₀ - η)).indicator
          (fun _ => ENNReal.ofReal (A1 / r ^ 2)) t := by
    simp only [Q4]
    rw [lintegral_const_mul' _ _ (by rw [hm]; split_ifs <;> simp),
      lintegral_add_right _ mk₀.enorm]
    by_cases hiff : (η < s - t ↔ η < s₀ - t)
    · rw [hm, if_pos hiff, zero_mul]; exact zero_le'
    · rw [hm, if_neg hiff, one_mul]
      have hmem : t ∈ Set.Icc (min s s₀ - η) (max s s₀ - η) := by
        constructor
        · by_contra hc
          push Not at hc
          have h1 : η < s - t := by
            have := min_le_left s s₀; linarith
          have h2 : η < s₀ - t := by
            have := min_le_right s s₀; linarith
          exact hiff ⟨fun _ => h2, fun _ => h1⟩
        · by_contra hc
          push Not at hc
          have h1 : ¬ η < s - t := by
            have := le_max_left s s₀; push Not; linarith
          have h2 : ¬ η < s₀ - t := by
            have := le_max_right s s₀; push Not; linarith
          exact hiff ⟨fun h => absurd h h1, fun h => absurd h h2⟩
      rw [Set.indicator_of_mem hmem]
      refine (add_le_add iK iK₀).trans ?_
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have a1 : A1 / (s - t) ≤ A1 / (3 * r ^ 2) := by gcongr
      have a2 : A1 / (s₀ - t) ≤ A1 / (4 * r ^ 2) := by gcongr
      have a3 : A1 / (3 * r ^ 2) + A1 / (4 * r ^ 2) ≤ A1 / r ^ 2 := by
        rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) hr2]
        nlinarith [mul_pos hr2 hr2, mul_nonneg hA1 (mul_pos hr2 hr2).le]
      linarith
  calc _ ≤ ∫⁻ x, (Q1 x + Q2 x + Q3 x + Q4 x) := lintegral_mono hpt
    _ = (∫⁻ x, Q1 x) + (∫⁻ x, Q2 x) + (∫⁻ x, Q3 x) + ∫⁻ x, Q4 x := by
        rw [lintegral_add_right _ mQ4, lintegral_add_right _ mQ3, lintegral_add_right _ mQ2]
    _ ≤ ENNReal.ofReal (2 * Real.sqrt d * A3 * r / ((s₀ - t) * Real.sqrt (s₀ - t))) +
        ENNReal.ofReal (A1 * r / ((s₀ - t) * Real.sqrt (s₀ - t))) +
        ENNReal.ofReal (2 * A4 * r / ((s₀ - t) * Real.sqrt (s₀ - t))) +
        (Set.Icc (min s s₀ - η) (max s s₀ - η)).indicator
          (fun _ => ENNReal.ofReal (A1 / r ^ 2)) t := by gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 2
        ring
noncomputable def B1c (d : ℕ) (A1 A2 A3 A4 : ℝ) : ℝ :=
  16 * A2 + 2 * Real.sqrt d * A3 + 2 * A1 + 2 * A4
lemma measSet_reg (s₀ : ℝ) (y₀ : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    MeasurableSet {z : ℝ × EuclideanSpace ℝ (Fin d) | 4 * r ^ 2 < |z.1 - s₀| ∨
        ∃ i, 2 * r < |z.2 i - y₀ i|} := by
  rw [Set.setOf_or]
  refine (measurableSet_lt measurable_const
    (continuous_abs.comp (continuous_fst.sub continuous_const)).measurable).union ?_
  have : {z : ℝ × EuclideanSpace ℝ (Fin d) | ∃ i, 2 * r < |z.2 i - y₀ i|} =
      ⋃ i, {z : ℝ × EuclideanSpace ℝ (Fin d) | 2 * r < |z.2 i - y₀ i|} := by
    ext z; simp
  rw [this]
  exact MeasurableSet.iUnion fun i => measurableSet_lt measurable_const
    (continuous_abs.comp (((EuclideanSpace.proj i).continuous.comp continuous_snd).sub
      continuous_const)).measurable
lemma H2_gen {κ : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {A1 A2 A3 A4 : ℝ}
    (hB : KB κ A1 A2 A3 A4) (hA1 : 0 ≤ A1) (hA2 : 0 ≤ A2) (hA3 : 0 ≤ A3) (hA4 : 0 ≤ A4)
    {lam η : ℝ} (hlam : 0 ≤ lam) (hη : 0 ≤ η) (w₀ : ℝ × EuclideanSpace ℝ (Fin d)) (r : ℝ)
    (hr : 0 < r) (w : ℝ × EuclideanSpace ℝ (Fin d)) (hw1 : |w.1 - w₀.1| ≤ r ^ 2)
    (hw2 : ∀ i, |w.2 i - w₀.2 i| ≤ r) :
    ∫⁻ z in {z : ℝ × EuclideanSpace ℝ (Fin d) | 4 * r ^ 2 < |z.1 - w₀.1| ∨
        ∃ i, 2 * r < |z.2 i - w₀.2 i|},
      ‖KK κ lam η z w - KK κ lam η z w₀‖ₑ ≤ ENNReal.ofReal (B1c d A1 A2 A3 A4) := by
  obtain ⟨s₀, y₀⟩ := w₀
  obtain ⟨s, y⟩ := w
  simp only at hw1 hw2 ⊢
  have hr2 : 0 < r ^ 2 := by positivity
  set Cb := 2 * Real.sqrt d * A3 + A1 + 2 * A4 with hCb
  have hCb0 : 0 ≤ Cb := by positivity
  set Φ : ℝ → ℝ≥0∞ := fun t =>
    (Set.Icc (s₀ - 4 * r ^ 2) (s₀ + 4 * r ^ 2)).indicator
      (fun _ => ENNReal.ofReal (2 * A2 / r ^ 2)) t +
    (Set.Iio (s₀ - 4 * r ^ 2)).indicator
      (fun t => ENNReal.ofReal (Cb * r / ((s₀ - t) * Real.sqrt (s₀ - t)))) t +
    (Set.Icc (min s s₀ - η) (max s s₀ - η)).indicator (fun _ => ENNReal.ofReal (A1 / r ^ 2)) t
  have hslice : ∀ t, ∫⁻ x, {z : ℝ × EuclideanSpace ℝ (Fin d) | 4 * r ^ 2 < |z.1 - s₀| ∨
        ∃ i, 2 * r < |z.2 i - y₀ i|}.indicator
      (fun z => ‖KK κ lam η z (s, y) - KK κ lam η z (s₀, y₀)‖ₑ) (t, x) ≤ Φ t := by
    intro t
    by_cases h1 : |t - s₀| ≤ 4 * r ^ 2
    · refine (H2_case1 hB hA2 hlam hη hr hw2 t h1).trans ?_
      have hm : t ∈ Set.Icc (s₀ - 4 * r ^ 2) (s₀ + 4 * r ^ 2) := by
        have := abs_le.1 h1; constructor <;> linarith
      simp only [Φ]
      rw [Set.indicator_of_mem hm, add_assoc]
      exact le_self_add
    · rcases lt_or_gt_of_ne (show t - s₀ ≠ 0 by intro h; apply h1; rw [h]; simp; positivity)
        with h2 | h2
      · have h2' : t < s₀ - 4 * r ^ 2 := by
          rw [abs_of_neg h2] at h1; linarith
        refine (H2_case2 hB hA1 hA3 hA4 hlam hη hr hw1 hw2 t h2').trans ?_
        simp only [Φ]
        rw [Set.indicator_of_mem (show t ∈ Set.Iio (s₀ - 4 * r ^ 2) from h2')]
        exact add_le_add le_add_self le_rfl
      · have h3 : s₀ + 4 * r ^ 2 < t := by
          rw [abs_of_pos h2] at h1; linarith
        have hs' := abs_le.1 hw1
        have z : ∀ x, {z : ℝ × EuclideanSpace ℝ (Fin d) | 4 * r ^ 2 < |z.1 - s₀| ∨
            ∃ i, 2 * r < |z.2 i - y₀ i|}.indicator
          (fun z => ‖KK κ lam η z (s, y) - KK κ lam η z (s₀, y₀)‖ₑ) (t, x) = 0 := by
          intro x
          refine Set.indicator_apply_eq_zero.2 fun _ => ?_
          simp only [KK]
          rw [if_neg (by linarith), if_neg (by linarith)]
          simp
        simp only [z, lintegral_zero]
        exact bot_le
  have mΦ2 : Measurable fun t => (Set.Iio (s₀ - 4 * r ^ 2)).indicator
      (fun t => ENNReal.ofReal (Cb * r / ((s₀ - t) * Real.sqrt (s₀ - t)))) t :=
    Measurable.indicator (by fun_prop) measurableSet_Iio
  have mΦ3 : Measurable fun t => (Set.Icc (min s s₀ - η) (max s s₀ - η)).indicator
      (fun _ => ENNReal.ofReal (A1 / r ^ 2)) t :=
    Measurable.indicator measurable_const measurableSet_Icc
  rw [← lintegral_indicator (measSet_reg s₀ y₀ r), Measure.volume_eq_prod]
  refine (lintegral_prod_le _).trans ?_
  refine (lintegral_mono hslice).trans ?_
  simp only [Φ]
  rw [lintegral_add_right _ mΦ3, lintegral_add_right _ mΦ2,
    lintegral_indicator_const measurableSet_Icc, lintegral_indicator_const measurableSet_Icc,
    Real.volume_Icc, Real.volume_Icc]
  have t2 := lint_tail_t s₀ (4 * r ^ 2) (Cb * r) (by positivity)
  have hsq : Real.sqrt (4 * r ^ 2) = 2 * r := by
    rw [show 4 * r ^ 2 = (2 * r) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  rw [hsq] at t2
  have hmm : max s s₀ - η - (min s s₀ - η) ≤ r ^ 2 := by
    rcases le_total s s₀ with h | h
    · rw [max_eq_right h, min_eq_left h]; linarith [(abs_le.1 hw1).1]
    · rw [max_eq_left h, min_eq_right h]; linarith [(abs_le.1 hw1).2]
  calc ENNReal.ofReal (2 * A2 / r ^ 2) * ENNReal.ofReal (s₀ + 4 * r ^ 2 - (s₀ - 4 * r ^ 2)) +
        (∫⁻ t, (Set.Iio (s₀ - 4 * r ^ 2)).indicator
          (fun t => ENNReal.ofReal (Cb * r / ((s₀ - t) * Real.sqrt (s₀ - t)))) t) +
        ENNReal.ofReal (A1 / r ^ 2) * ENNReal.ofReal (max s s₀ - η - (min s s₀ - η))
      ≤ ENNReal.ofReal (2 * A2 / r ^ 2) * ENNReal.ofReal (8 * r ^ 2) +
        ENNReal.ofReal (2 * (Cb * r) / (2 * r)) +
        ENNReal.ofReal (A1 / r ^ 2) * ENNReal.ofReal (r ^ 2) := by
          gcongr
          · exact le_of_eq (by ring_nf)
    _ = ENNReal.ofReal (B1c d A1 A2 A3 A4) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        simp only [B1c, hCb]
        field_simp
        ring
instance negInv_vol : (volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))).IsNegInvariant := by
  have : (volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  exact Measure.IsAddHaarMeasure.isNegInvariant_of_regular _
lemma KK_refl (κ : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (lam η : ℝ)
    (z w : ℝ × EuclideanSpace ℝ (Fin d)) :
    KK (fun t s u => κ (-s) (-t) u) lam η (-w) (-z) = KK κ lam η z w := by
  simp only [KK, Prod.fst_neg, Prod.snd_neg, neg_neg]
  rw [show -z.1 - -w.1 = w.1 - z.1 by ring, show -z.2 - -w.2 = w.2 - z.2 by abel]
lemma KB_refl {κ : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {A1 A2 A3 A4 : ℝ}
    (hB : KB κ A1 A2 A3 A4)
    (hTt : ∀ t t' s, t ≤ t' → t' < s → ∫⁻ u, ‖κ t s u - κ t' s u‖ₑ ≤
      ENNReal.ofReal (A4 * Real.sqrt (t' - t) / ((s - t') * Real.sqrt (s - t')))) :
    KB (fun t s u => κ (-s) (-t) u) A1 A2 A3 A4 where
  meas t s h := hB.meas (-s) (-t) (by linarith)
  L1 t s h := by
    have := hB.L1 (-s) (-t) (by linarith)
    rwa [show -t - -s = s - t by ring] at this
  M2 t s h := hB.M2 (-s) (-t) (by linarith)
  Sh t s h δ := by
    have := hB.Sh (-s) (-t) (by linarith) δ
    rwa [show -t - -s = s - t by ring] at this
  Ts t s s' h h' := by
    have := hTt (-s') (-s) (-t) (by linarith) (by linarith)
    rwa [show -s - -s' = s' - s by ring, show -t - -s = s - t by ring] at this
lemma H3_gen {κ : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {A1 A2 A3 A4 : ℝ}
    (hB : KB κ A1 A2 A3 A4)
    (hTt : ∀ t t' s, t ≤ t' → t' < s → ∫⁻ u, ‖κ t s u - κ t' s u‖ₑ ≤
      ENNReal.ofReal (A4 * Real.sqrt (t' - t) / ((s - t') * Real.sqrt (s - t'))))
    (hA1 : 0 ≤ A1) (hA2 : 0 ≤ A2) (hA3 : 0 ≤ A3) (hA4 : 0 ≤ A4)
    {lam η : ℝ} (hlam : 0 ≤ lam) (hη : 0 ≤ η) (z₀ : ℝ × EuclideanSpace ℝ (Fin d)) (r : ℝ)
    (hr : 0 < r) (z : ℝ × EuclideanSpace ℝ (Fin d)) (hz1 : |z.1 - z₀.1| ≤ r ^ 2)
    (hz2 : ∀ i, |z.2 i - z₀.2 i| ≤ r) :
    ∫⁻ w in {w : ℝ × EuclideanSpace ℝ (Fin d) | 4 * r ^ 2 < |w.1 - z₀.1| ∨
        ∃ i, 2 * r < |w.2 i - z₀.2 i|},
      ‖KK κ lam η z w - KK κ lam η z₀ w‖ₑ ≤ ENNReal.ofReal (B1c d A1 A2 A3 A4) := by
  have h := H2_gen (KB_refl hB hTt) hA1 hA2 hA3 hA4 hlam hη (-z₀) r hr (-z)
    (by simp only [Prod.fst_neg]; rw [show -z.1 - -z₀.1 = -(z.1 - z₀.1) by ring, abs_neg]; exact hz1)
    (fun i => by
      simp only [Prod.snd_neg, PiLp.neg_apply]
      rw [show -z.2 i - -z₀.2 i = -(z.2 i - z₀.2 i) by ring, abs_neg]; exact hz2 i)
  refine le_trans (le_of_eq ?_) h
  rw [← lintegral_indicator (measSet_reg z₀.1 z₀.2 r),
    ← lintegral_indicator (measSet_reg (-z₀).1 (-z₀).2 r), ← lintegral_neg_eq_self]
  congr 1
  funext w
  simp only [Set.indicator, Set.mem_setOf_eq, Prod.fst_neg, Prod.snd_neg, PiLp.neg_apply]
  have e1 : |w.1 - -z₀.1| = |-w.1 - z₀.1| := by
    rw [show w.1 - -z₀.1 = -(-w.1 - z₀.1) by ring, abs_neg]
  have e2 : ∀ i, |w.2 i - -z₀.2 i| = |-w.2 i - z₀.2 i| := fun i => by
    rw [show w.2 i - -z₀.2 i = -(-w.2 i - z₀.2 i) by ring, abs_neg]
  have k1 : ∀ v, KK (fun t s u => κ (-s) (-t) u) lam η w (-v) = KK κ lam η v (-w) := fun v => by
    rw [← KK_refl κ lam η v (-w), neg_neg]
  simp only [e1, e2, k1]
end EthierKurtz.AN
end
section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal
set_option synthInstance.maxHeartbeats 400000
namespace EthierKurtz.AN
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
variable {c M : ℝ} {a₀ : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
lemma cube_eq {c sg : ℝ} (hc : 0 < c) (hsg : 0 < sg) :
    Real.sqrt (c * sg / 2) ^ 3 = (c / 2 * Real.sqrt (c / 2)) * (sg * Real.sqrt sg) := by
  rw [show c * sg / 2 = (c / 2) * sg by ring, Real.sqrt_mul (by positivity), mul_pow]
  have h1 : Real.sqrt (c / 2) ^ 3 = c / 2 * Real.sqrt (c / 2) := by
    rw [pow_succ, Real.sq_sqrt (by positivity)]
  have h2 : Real.sqrt sg ^ 3 = sg * Real.sqrt sg := by
    rw [pow_succ, Real.sq_sqrt hsg.le]
  rw [h1, h2]
lemma GoodCoef.M_nonneg (ha : GoodCoef c M a₀) : 0 ≤ M := (norm_nonneg _).trans (ha.2.2.2 0)
noncomputable def kA1 (c : ℝ) : ℝ := 2 * (mom d 2 + 1) / c
noncomputable def kA2 (c M : ℝ) : ℝ :=
  2 * (mom d 4 + mom d 2) + 2 * (mom d 2 * (mom d 2 + 1)) * (2 * M / c + 1)
noncomputable def kA3 (c : ℝ) : ℝ := (mom d 3 + 3 * mom d 1) / (c / 2 * Real.sqrt (c / 2))
noncomputable def kA4 (c M : ℝ) : ℝ :=
  Real.sqrt M * mom d 1 * (mom d 3 + 3 * mom d 1) / (c / 2 * Real.sqrt (c / 2))
lemma kern_smooth' (ha : GoodCoef c M a₀) (hc : 0 < c) {e e' : E} (he : ‖e‖ ≤ 1)
    (he' : ‖e'‖ ≤ 1) {t s : ℝ} (hts : t < s) {C : E →L[ℝ] E} (hC : IsPSD C) {D : ℝ}
    (hD : 0 ≤ D) (hCD : ‖C‖ ≤ M * D) :
    ∫⁻ u, ‖Pg C (kern a₀ c e e' t s) u - kern a₀ c e e' t s u‖ₑ ≤
      ENNReal.ofReal (kA4 (d := d) c M * Real.sqrt D / ((s - t) * Real.sqrt (s - t))) := by
  refine (kern_smooth_L1 ha hc he he' hts hC).trans (ENNReal.ofReal_le_ofReal ?_)
  have hsg : 0 < s - t := by linarith
  rw [cube_eq hc hsg]
  have hM := ha.M_nonneg
  have h1 : Real.sqrt ‖C‖ ≤ Real.sqrt M * Real.sqrt D := by
    rw [← Real.sqrt_mul hM]; exact Real.sqrt_le_sqrt hCD
  have hm1 := mom_nonneg (d := d) 1
  have hm3 := mom_nonneg (d := d) 3
  have hpos : 0 < c / 2 * Real.sqrt (c / 2) * ((s - t) * Real.sqrt (s - t)) := by positivity
  rw [kA4]
  calc Real.sqrt ‖C‖ * mom d 1 * ((mom d 3 + 3 * mom d 1) /
        (c / 2 * Real.sqrt (c / 2) * ((s - t) * Real.sqrt (s - t))))
      ≤ Real.sqrt M * Real.sqrt D * mom d 1 * ((mom d 3 + 3 * mom d 1) /
        (c / 2 * Real.sqrt (c / 2) * ((s - t) * Real.sqrt (s - t)))) := by gcongr
    _ = _ := by field_simp
lemma kern_KB (ha : GoodCoef c M a₀) (hc : 0 < c) {e e' : E} (he : ‖e‖ ≤ 1)
    (he' : ‖e'‖ ≤ 1) :
    KB (kern a₀ c e e') (kA1 (d := d) c) (kA2 (d := d) c M) (kA3 (d := d) c)
      (kA4 (d := d) c M) where
  meas t s h := (kern_bdd ha hc he he' h).1.measurable
  L1 t s h := by
    refine (kern_L1 ha hc he he' h).trans (le_of_eq ?_)
    congr 1; rw [kA1]; field_simp
  M2 t s h := kern_mom2 ha hc he he' h
  Sh t s h δ := by
    refine (kern_shift ha hc he he' h δ).trans (le_of_eq ?_)
    have hsg : 0 < s - t := by linarith
    congr 1; rw [cube_eq hc hsg, kA3]; field_simp
  Ts t s s' h h' := by
    rw [kern_semi_s ha hc he he' h h']
    exact kern_smooth' ha hc he he' h (Aint_psd ha hc.le h') (by linarith)
      (Aint_norm ha h')
lemma kern_Tt (ha : GoodCoef c M a₀) (hc : 0 < c) {e e' : E} (he : ‖e‖ ≤ 1)
    (he' : ‖e'‖ ≤ 1) (t t' s : ℝ) (h : t ≤ t') (h' : t' < s) :
    ∫⁻ u, ‖kern a₀ c e e' t s u - kern a₀ c e e' t' s u‖ₑ ≤
      ENNReal.ofReal (kA4 (d := d) c M * Real.sqrt (t' - t) / ((s - t') * Real.sqrt (s - t'))) := by
  rw [kern_semi_t ha hc he he' h h']
  exact kern_smooth' ha hc he he' h' (Aint_psd ha hc.le h) (by linarith) (Aint_norm ha h)
lemma kA_nonneg (ha : GoodCoef c M a₀) (hc : 0 < c) :
    0 ≤ kA1 (d := d) c ∧ 0 ≤ kA2 (d := d) c M ∧ 0 ≤ kA3 (d := d) c ∧ 0 ≤ kA4 (d := d) c M := by
  have hM := ha.M_nonneg
  have := mom_nonneg (d := d) 1
  have := mom_nonneg (d := d) 2
  have := mom_nonneg (d := d) 3
  have := mom_nonneg (d := d) 4
  refine ⟨by rw [kA1]; positivity, by rw [kA2]; positivity, by rw [kA3]; positivity,
    by rw [kA4]; positivity⟩
lemma Kη_eq_KK (c lam η : ℝ) (e e' : E) : Kη a₀ c lam η e e' = KK (kern a₀ c e e') lam η := rfl
end EthierKurtz.AN
end
section
open MeasureTheory ProbabilityTheory SchwartzMap
open scoped RealInnerProductSpace FourierTransform ENNReal NNReal
set_option synthInstance.maxHeartbeats 400000
namespace EthierKurtz.AN
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
noncomputable def ec (r : ℝ) : ℂ := Complex.exp (↑(2 * Real.pi * r) * Complex.I)
lemma norm_ec (r : ℝ) : ‖ec r‖ = 1 := Complex.norm_exp_ofReal_mul_I _
lemma ec_add (a b : ℝ) : ec (a + b) = ec a * ec b := by
  rw [ec, ec, ec, ← Complex.exp_add]; congr 1; push_cast; ring
lemma continuous_ec : Continuous ec := by unfold ec; fun_prop
lemma integral_char_gm {C : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hC : IsPSD C) (ξ : E) :
    ∫ w, ec ⟪ξ, w⟫ ∂gm C = ((Real.exp (-(2 * Real.pi ^ 2 * ⟪ξ, C ξ⟫)) : ℝ) : ℂ) := by
  have h := charFun_gm hC ((2 * Real.pi) • ξ)
  rw [charFun_apply] at h
  have e : ∀ w : E, ec ⟪ξ, w⟫ = Complex.exp (↑⟪w, (2 * Real.pi) • ξ⟫ * Complex.I) := by
    intro w
    rw [ec, real_inner_smul_right, real_inner_comm]
  simp_rw [e, h]
  rw [Complex.ofReal_exp]
  congr 1
  rw [map_smul, real_inner_smul_left, real_inner_smul_right]
  push_cast; ring
lemma fourier_ec (f : E → ℂ) (ξ : E) : 𝓕 f ξ = ∫ v, ec (-⟪v, ξ⟫) * f v := by
  rw [Real.fourier_eq']
  congr 1; funext v; rw [smul_eq_mul, ec]; congr 2; push_cast; ring
lemma fourierInv_ec (f : E → ℂ) (y : E) : 𝓕⁻ f y = ∫ v, ec ⟪v, y⟫ * f v := by
  rw [Real.fourierInv_eq']
  rfl
lemma FL {C : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)} (hC : IsPSD C)
    (g χ : 𝓢(E, ℂ)) :
    ∫ x, χ x * Pg C (⇑g) x = ∫ ξ, 𝓕 (⇑χ) (-ξ) *
      ((Real.exp (-(2 * Real.pi ^ 2 * ⟪ξ, C ξ⟫)) : ℝ) : ℂ) * 𝓕 (⇑g) ξ := by
  set m : E → ℂ := fun ξ => ((Real.exp (-(2 * Real.pi ^ 2 * ⟪ξ, C ξ⟫)) : ℝ) : ℂ)
  have hG : Integrable (𝓕 (⇑g)) := by
    rw [← fourier_coe]; exact (𝓕 g).integrable
  have hGc : Continuous (𝓕 (⇑g)) := by
    rw [← fourier_coe]; exact (𝓕 g).continuous
  have hm : Continuous m := by
    simp only [m]; exact Complex.continuous_ofReal.comp (Real.continuous_exp.comp (by fun_prop))
  have step1 : ∀ x, Pg C (⇑g) x = ∫ ξ, ec ⟪ξ, x⟫ * m ξ * 𝓕 (⇑g) ξ := by
    intro x
    have inv : ∀ y, g y = ∫ ξ, ec ⟪ξ, y⟫ * 𝓕 (⇑g) ξ := by
      intro y
      have := congrArg (fun φ : 𝓢(E, ℂ) => φ y)
        (FourierTransform.fourierInv_fourier_eq g : 𝓕⁻ (𝓕 g : 𝓢(E, ℂ)) = g)
      rw [← this, fourierInv_coe, fourier_coe, fourierInv_ec]
    rw [Pg, show (fun w => g (x + w)) = fun w => ∫ ξ, ec ⟪ξ, x + w⟫ * 𝓕 (⇑g) ξ from
      funext fun w => inv (x + w)]
    rw [integral_integral_swap]
    · congr 1; funext ξ
      simp_rw [inner_add_right, ec_add, mul_assoc]
      rw [integral_const_mul, integral_mul_const, integral_char_gm hC]
    · refine Integrable.mono' ((integrable_const (1 : ℝ)).mul_prod hG.norm) ?_ ?_
      · exact (Continuous.aestronglyMeasurable (by
          refine Continuous.mul ?_ (hGc.comp continuous_snd)
          exact continuous_ec.comp (by fun_prop)))
      · filter_upwards with p
        show ‖ec ⟪p.2, x + p.1⟫ * 𝓕 (⇑g) p.2‖ ≤ 1 * ‖𝓕 (⇑g) p.2‖
        rw [norm_mul, norm_ec]
  simp_rw [step1]
  have hχ : Integrable (⇑χ) := χ.integrable
  calc ∫ x, χ x * ∫ ξ, ec ⟪ξ, x⟫ * m ξ * 𝓕 (⇑g) ξ
      = ∫ x, ∫ ξ, χ x * (ec ⟪ξ, x⟫ * m ξ * 𝓕 (⇑g) ξ) := by
        congr 1; funext x; rw [integral_const_mul]
    _ = ∫ ξ, ∫ x, χ x * (ec ⟪ξ, x⟫ * m ξ * 𝓕 (⇑g) ξ) := by
        rw [integral_integral_swap]
        refine Integrable.mono' (hχ.norm.mul_prod hG.norm) ?_ ?_
        · exact (Continuous.aestronglyMeasurable (by
            refine Continuous.mul (χ.continuous.comp continuous_fst) (Continuous.mul
              (Continuous.mul ?_ (hm.comp continuous_snd)) (hGc.comp continuous_snd))
            exact continuous_ec.comp (by fun_prop)))
        · filter_upwards with p
          show ‖χ p.1 * (ec ⟪p.2, p.1⟫ * m p.2 * 𝓕 (⇑g) p.2)‖ ≤ ‖χ p.1‖ * ‖𝓕 (⇑g) p.2‖
          simp only [norm_mul, norm_ec, m, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (Real.exp_pos _), one_mul]
          have : Real.exp (-(2 * Real.pi ^ 2 * ⟪p.2, C p.2⟫)) ≤ 1 :=
            Real.exp_le_one_iff.2 (by nlinarith [hC.2 p.2, Real.pi_pos])
          have h1 := norm_nonneg (χ p.1)
          have h2 := norm_nonneg (𝓕 (⇑g) p.2)
          nlinarith [mul_nonneg h1 h2]
    _ = _ := by
        congr 1; funext ξ
        rw [show (fun x => χ x * (ec ⟪ξ, x⟫ * m ξ * 𝓕 (⇑g) ξ)) =
          fun x => (ec ⟪ξ, x⟫ * χ x) * (m ξ * 𝓕 (⇑g) ξ) by
            funext x; ring]
        rw [integral_mul_const, fourier_ec (⇑χ) (-ξ)]
        rw [show (∫ x, ec ⟪ξ, x⟫ * χ x) = ∫ v, ec (-⟪v, -ξ⟫) * χ v by
            congr 1; funext v; rw [inner_neg_right, neg_neg, real_inner_comm]]
        ring
open LineDeriv in
lemma fourier_lineDeriv_norm (Φ : 𝓢(E, ℂ)) (m : E) (ξ : E) :
    ‖𝓕 (⇑(∂_{m} Φ : 𝓢(E, ℂ))) ξ‖ = 2 * Real.pi * |⟪ξ, m⟫| * ‖𝓕 (⇑Φ) ξ‖ := by
  have h := congrArg (fun φ : 𝓢(E, ℂ) => φ ξ) (fourier_lineDerivOp_eq Φ m)
  have ht : (fun x : E => ⟪x, m⟫).HasTemperateGrowth := ((innerSL ℝ).flip m).hasTemperateGrowth
  rw [← fourier_coe, ← fourier_coe, h, SchwartzMap.smul_apply, smulLeftCLM_apply_apply ht,
    norm_smul, norm_smul, Real.norm_eq_abs]
  simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I,
    abs_of_pos Real.pi_pos, mul_one]
  ring
lemma fderiv_ofReal_comp {f : E → ℝ} (hf : Differentiable ℝ f) (y v : E) :
    fderiv ℝ (fun x => (f x : ℂ)) y v = ((fderiv ℝ f y v : ℝ) : ℂ) := by
  have := (Complex.ofRealCLM.hasFDerivAt (x := f y)).comp y (hf y).hasFDerivAt
  rw [show (fun x => (f x : ℂ)) = Complex.ofRealCLM ∘ f from rfl, this.fderiv]
  simp
open LineDeriv in
lemma second_deriv_schwartz {f : E → ℝ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (hs : HasCompactSupport f)
    (e e' : E) :
    let Φ := (hs.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp hf)
    ∀ y, (∂_{e} (∂_{e'} Φ : 𝓢(E, ℂ)) : 𝓢(E, ℂ)) y = ((fderiv ℝ (fderiv ℝ f) y e e' : ℝ) : ℂ) := by
  intro Φ y
  have hd : Differentiable ℝ f := hf.differentiable (by simp)
  have hd2 : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)).differentiable one_ne_zero
  rw [lineDerivOp_apply_eq_fderiv]
  have e1 : (⇑(∂_{e'} Φ : 𝓢(E, ℂ))) = fun z => ((fderiv ℝ f z e' : ℝ) : ℂ) := by
    funext z
    rw [lineDerivOp_apply_eq_fderiv]
    exact fderiv_ofReal_comp hd z e'
  rw [e1, fderiv_ofReal_comp (fun z => (hd2 z).clm_apply (differentiableAt_const e')) y e]
  congr 1
  rw [fderiv_clm_apply (hd2 y) (differentiableAt_const e')]
  simp
lemma cenorm_real (r : ℝ) : ‖(r : ℂ)‖ₑ = ‖r‖ₑ := by
  rw [enorm_eq_nnnorm, enorm_eq_nnnorm, Complex.nnnorm_real]
open LineDeriv in
lemma B_bound {C : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)} (hC : IsPSD C)
    {f χ : E → ℝ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (hfs : HasCompactSupport f)
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχs : HasCompactSupport χ)
    {e e' : E} (he : ‖e‖ ≤ 1) (he' : ‖e'‖ ≤ 1) :
    ‖∫ x, χ x * Pg C (fun y => fderiv ℝ (fderiv ℝ f) y e e') x‖ₑ ≤
      ∫⁻ ξ, ‖𝓕 (fun x => (χ x : ℂ)) (-ξ)‖ₑ *
        ENNReal.ofReal (Real.exp (-(2 * Real.pi ^ 2 * ⟪ξ, C ξ⟫)) *
          (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2)) * ‖𝓕 (fun x => (f x : ℂ)) ξ‖ₑ := by
  set Φ := (hfs.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hf)
  set X := (hχs.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hχ)
  set G : 𝓢(E, ℂ) := ∂_{e} (∂_{e'} Φ : 𝓢(E, ℂ))
  have hG : ∀ y, G y = ((fderiv ℝ (fderiv ℝ f) y e e' : ℝ) : ℂ) :=
    second_deriv_schwartz hf hfs e e'
  have hX : ∀ x, X x = (χ x : ℂ) := fun x => rfl
  have hPg : ∀ x, Pg C (⇑G) x = ((Pg C (fun y => fderiv ℝ (fderiv ℝ f) y e e') x : ℝ) : ℂ) := by
    intro x
    simp only [Pg, hG]
    exact integral_ofReal
  have key : ((∫ x, χ x * Pg C (fun y => fderiv ℝ (fderiv ℝ f) y e e') x : ℝ) : ℂ) =
      ∫ x, X x * Pg C (⇑G) x := by
    rw [← integral_complex_ofReal]
    congr 1; funext x; rw [hX, hPg]; push_cast; ring
  rw [← cenorm_real, key, FL hC G X]
  refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun ξ => ?_)
  rw [enorm_mul, enorm_mul]
  have h1 : 𝓕 (⇑X) = 𝓕 (fun x => (χ x : ℂ)) := rfl
  rw [h1]
  have h2 : ‖𝓕 (⇑G) ξ‖ₑ ≤ ENNReal.ofReal (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) *
      ‖𝓕 (fun x => (f x : ℂ)) ξ‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [fourier_lineDeriv_norm, fourier_lineDeriv_norm]
    have a1 : |⟪ξ, e⟫| ≤ ‖ξ‖ := (abs_real_inner_le_norm _ _).trans
      (by simpa using mul_le_mul_of_nonneg_left he (norm_nonneg ξ))
    have a2 : |⟪ξ, e'⟫| ≤ ‖ξ‖ := (abs_real_inner_le_norm _ _).trans
      (by simpa using mul_le_mul_of_nonneg_left he' (norm_nonneg ξ))
    have hΦ : 𝓕 (⇑Φ) ξ = 𝓕 (fun x => (f x : ℂ)) ξ := rfl
    rw [hΦ]
    have hp := Real.pi_pos
    have n0 := norm_nonneg (𝓕 (fun x => (f x : ℂ)) ξ)
    calc 2 * Real.pi * |⟪ξ, e⟫| * (2 * Real.pi * |⟪ξ, e'⟫| * ‖𝓕 (fun x => (f x : ℂ)) ξ‖)
        = 4 * Real.pi ^ 2 * (|⟪ξ, e⟫| * |⟪ξ, e'⟫|) * ‖𝓕 (fun x => (f x : ℂ)) ξ‖ := by ring
      _ ≤ 4 * Real.pi ^ 2 * (‖ξ‖ * ‖ξ‖) * ‖𝓕 (fun x => (f x : ℂ)) ξ‖ := by
          gcongr
      _ = _ := by ring
  rw [cenorm_real, Real.enorm_eq_ofReal (Real.exp_pos _).le]
  calc ‖𝓕 (fun x => (χ x : ℂ)) (-ξ)‖ₑ * ENNReal.ofReal (Real.exp (-(2 * Real.pi ^ 2 * ⟪ξ, C ξ⟫)))
        * ‖𝓕 (⇑G) ξ‖ₑ
      ≤ ‖𝓕 (fun x => (χ x : ℂ)) (-ξ)‖ₑ * ENNReal.ofReal (Real.exp (-(2 * Real.pi ^ 2 * ⟪ξ, C ξ⟫)))
        * (ENNReal.ofReal (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) * ‖𝓕 (fun x => (f x : ℂ)) ξ‖ₑ) := by
        gcongr
    _ = _ := by
        rw [ENNReal.ofReal_mul (Real.exp_pos _).le]; ring
instance negInv_volE : (volume : Measure (EuclideanSpace ℝ (Fin d))).IsNegInvariant :=
  Measure.IsAddHaarMeasure.isNegInvariant_of_regular _
lemma plancherel_slice {φ : E → ℝ} (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (hs : HasCompactSupport φ) :
    ∫⁻ ξ, ‖𝓕 (fun x => (φ x : ℂ)) ξ‖ₑ ^ 2 = ∫⁻ x, ‖φ x‖ₑ ^ 2 := by
  set Φ := (hs.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hφ)
  have h := integral_norm_sq_fourier Φ
  have i1 : Integrable (fun ξ => ‖(𝓕 Φ) ξ‖ ^ 2) := ((𝓕 Φ).memLp 2).integrable_norm_pow two_ne_zero
  have i2 : Integrable (fun x => ‖Φ x‖ ^ 2) := (Φ.memLp 2).integrable_norm_pow two_ne_zero
  have e1 : ∫⁻ ξ, ‖𝓕 (fun x => (φ x : ℂ)) ξ‖ₑ ^ 2 = ENNReal.ofReal (∫ ξ, ‖(𝓕 Φ) ξ‖ ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal i1 (Filter.Eventually.of_forall fun _ => by positivity)]
    congr 1; funext ξ
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, fourier_coe]; rfl
  have e2 : ∫⁻ x, ‖φ x‖ₑ ^ 2 = ENNReal.ofReal (∫ x, ‖Φ x‖ ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal i2 (Filter.Eventually.of_forall fun _ => by positivity)]
    congr 1; funext x
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ← cenorm_real]; rfl
  rw [e1, e2, h]
lemma plancherel_slice_neg {φ : E → ℝ} (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (hs : HasCompactSupport φ) :
    ∫⁻ ξ, ‖𝓕 (fun x => (φ x : ℂ)) (-ξ)‖ₑ ^ 2 = ∫⁻ x, ‖φ x‖ₑ ^ 2 := by
  rw [lintegral_neg_eq_self (fun ξ => ‖𝓕 (fun x => (φ x : ℂ)) ξ‖ₑ ^ 2), plancherel_slice hφ hs]
end EthierKurtz.AN
end
section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal
set_option synthInstance.maxHeartbeats 400000
namespace EthierKurtz.AN
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
noncomputable def kk (c sg : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  if 0 < sg then ENNReal.ofReal (Real.exp (-(2 * Real.pi ^ 2 * (c * sg * ‖ξ‖ ^ 2))) *
    (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2)) else 0
lemma kk_meas (c : ℝ) : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) => kk c p.1 p.2) := by
  unfold kk
  refine Measurable.ite (measurableSet_lt measurable_const measurable_fst) ?_ measurable_const
  exact ENNReal.measurable_ofReal.comp (Continuous.measurable (by fun_prop))
lemma lint_kk {c : ℝ} (hc : 0 < c) (ξ : E) : ∫⁻ sg, kk c sg ξ ≤ ENNReal.ofReal (2 / c) := by
  have e : ∀ sg, kk c sg ξ = (Set.Ioi (0:ℝ)).indicator (fun sg =>
      ENNReal.ofReal (Real.exp (-(2 * Real.pi ^ 2 * c * ‖ξ‖ ^ 2) * sg)) *
        ENNReal.ofReal (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2)) sg := by
    intro sg
    simp only [kk, Set.indicator, Set.mem_Ioi]
    split_ifs
    · rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]; congr 2; ring
    · rfl
  simp_rw [e]
  rw [lintegral_indicator measurableSet_Ioi, lintegral_mul_const _ (by fun_prop)]
  rcases eq_or_ne ξ 0 with h | h
  · simp [h]
  · have hb : 0 < 2 * Real.pi ^ 2 * c * ‖ξ‖ ^ 2 := by
      have := norm_pos_iff.2 h; positivity
    rw [lint_exp_Ioi hb, ← ENNReal.ofReal_mul (by positivity)]
    refine le_of_eq (congrArg _ ?_)
    have := norm_pos_iff.2 h
    field_simp
    norm_num
lemma enn_amgm (a b : ℝ≥0∞) : a * b ≤ (a ^ 2 + b ^ 2) / 2 := by
  rcases eq_or_ne a ⊤ with ha | ha
  · rcases eq_or_ne b 0 with hb | hb
    · simp [hb]
    · simp [ha, hb, ENNReal.top_div]
  rcases eq_or_ne b ⊤ with hb | hb
  · rcases eq_or_ne a 0 with ha' | ha'
    · simp [ha']
    · simp [hb, ha', ENNReal.top_div]
  lift a to ℝ≥0 using ha
  lift b to ℝ≥0 using hb
  rw [ENNReal.le_div_iff_mul_le (by simp) (by simp)]
  have : (a : ℝ) * b * 2 ≤ (a : ℝ) ^ 2 + b ^ 2 := by nlinarith [sq_nonneg ((a : ℝ) - b)]
  have h2 : a * b * 2 ≤ a ^ 2 + b ^ 2 := by exact_mod_cast this
  exact_mod_cast h2
lemma lint_kk_t {c : ℝ} (hc : 0 < c) (s : ℝ) (ξ : E) :
    ∫⁻ t, kk c (s - t) ξ ≤ ENNReal.ofReal (2 / c) := by
  rw [lintegral_sub_left_eq_self (fun sg => kk c sg ξ) s]; exact lint_kk hc ξ
lemma lint_kk_s {c : ℝ} (hc : 0 < c) (t : ℝ) (ξ : E) :
    ∫⁻ s, kk c (s - t) ξ ≤ ENNReal.ofReal (2 / c) := by
  rw [lintegral_sub_right_eq_self (fun sg => kk c sg ξ) t]; exact lint_kk hc ξ
lemma stepC {c : ℝ} (hc : 0 < c) {η lam : ℝ} (hη : 0 ≤ η) (hlam : 0 ≤ lam)
    (X Y : ℝ → E → ℝ≥0∞) (hX : Measurable (Function.uncurry X))
    (hY : Measurable (Function.uncurry Y)) :
    ∫⁻ t, ∫⁻ s, ENNReal.ofReal (if η < s - t then Real.exp (-lam * (s - t)) else 0) *
        ∫⁻ ξ, X t ξ * kk c (s - t) ξ * Y s ξ ≤
      ENNReal.ofReal (1 / c) * ((∫⁻ t, ∫⁻ ξ, X t ξ ^ 2) + ∫⁻ s, ∫⁻ ξ, Y s ξ ^ 2) := by
  have hk := kk_meas (d := d) c
  have p1 : ∀ t s, ENNReal.ofReal (if η < s - t then Real.exp (-lam * (s - t)) else 0) *
      ∫⁻ ξ, X t ξ * kk c (s - t) ξ * Y s ξ ≤
      ∫⁻ ξ, (kk c (s - t) ξ * X t ξ ^ 2 / 2 + kk c (s - t) ξ * Y s ξ ^ 2 / 2) := by
    intro t s
    by_cases h : η < s - t
    · rw [if_pos h]
      have h1 : ENNReal.ofReal (Real.exp (-lam * (s - t))) ≤ 1 :=
        ENNReal.ofReal_le_one.2 (Real.exp_le_one_iff.2 (by nlinarith))
      calc _ ≤ 1 * ∫⁻ ξ, X t ξ * kk c (s - t) ξ * Y s ξ := by gcongr
        _ = ∫⁻ ξ, kk c (s - t) ξ * (X t ξ * Y s ξ) := by
            rw [one_mul]; congr 1; funext ξ; ring
        _ ≤ _ := by
            refine lintegral_mono fun ξ => ?_
            calc kk c (s - t) ξ * (X t ξ * Y s ξ) ≤
                kk c (s - t) ξ * ((X t ξ ^ 2 + Y s ξ ^ 2) / 2) := by gcongr; exact enn_amgm _ _
              _ = _ := by rw [ENNReal.add_div, mul_add, mul_div_assoc, mul_div_assoc]
    · rw [if_neg h]; simp
  have mX : Measurable (fun q : (ℝ × ℝ) × E => kk c (q.1.2 - q.1.1) q.2 * X q.1.1 q.2 ^ 2 / 2) := by
    refine ((hk.comp (f := fun q : (ℝ × ℝ) × E => (q.1.2 - q.1.1, q.2)) (by fun_prop)).mul
      ((hX.comp (f := fun q : (ℝ × ℝ) × E => (q.1.1, q.2)) (by fun_prop)).pow_const _)).div_const _
  have mY : Measurable (fun q : (ℝ × ℝ) × E => kk c (q.1.2 - q.1.1) q.2 * Y q.1.2 q.2 ^ 2 / 2) := by
    refine ((hk.comp (f := fun q : (ℝ × ℝ) × E => (q.1.2 - q.1.1, q.2)) (by fun_prop)).mul
      ((hY.comp (f := fun q : (ℝ × ℝ) × E => (q.1.2, q.2)) (by fun_prop)).pow_const _)).div_const _
  have mX1 : Measurable (fun p : ℝ × ℝ => ∫⁻ ξ, kk c (p.2 - p.1) ξ * X p.1 ξ ^ 2 / 2) :=
    mX.lintegral_prod_right'
  have mY1 : Measurable (fun p : ℝ × ℝ => ∫⁻ ξ, kk c (p.2 - p.1) ξ * Y p.2 ξ ^ 2 / 2) :=
    mY.lintegral_prod_right'
  have mX2 : Measurable (fun t : ℝ => ∫⁻ s, ∫⁻ ξ, kk c (s - t) ξ * X t ξ ^ 2 / 2) :=
    mX1.lintegral_prod_right'
  have hXp : ∫⁻ t, ∫⁻ s, ∫⁻ ξ, kk c (s - t) ξ * X t ξ ^ 2 / 2 ≤
      ENNReal.ofReal (2 / c) / 2 * ∫⁻ t, ∫⁻ ξ, X t ξ ^ 2 := by
    have mXt : Measurable (fun t => ∫⁻ ξ, X t ξ ^ 2) := (hX.pow_const 2).lintegral_prod_right'
    rw [← lintegral_const_mul _ mXt]
    refine lintegral_mono fun t => ?_
    have m1 : Measurable (fun p : ℝ × E => kk c (p.1 - t) p.2 * X t p.2 ^ 2 / 2) :=
      ((hk.comp (f := fun p : ℝ × E => (p.1 - t, p.2)) (by fun_prop)).mul
        ((hX.comp (f := fun p : ℝ × E => (t, p.2)) (by fun_prop)).pow_const _)).div_const _
    have m5 : Measurable (fun ξ => X t ξ ^ 2) :=
      (hX.comp (f := fun ξ : E => (t, ξ)) (by fun_prop)).pow_const _
    rw [lintegral_lintegral_swap m1.aemeasurable, ← lintegral_const_mul _ m5]
    refine lintegral_mono fun ξ => ?_
    have m2 : Measurable (fun s : ℝ => kk c (s - t) ξ) :=
      hk.comp (f := fun s : ℝ => (s - t, ξ)) (by fun_prop)
    simp_rw [mul_div_assoc]
    rw [lintegral_mul_const _ m2]
    calc (∫⁻ s, kk c (s - t) ξ) * (X t ξ ^ 2 / 2) ≤ ENNReal.ofReal (2 / c) * (X t ξ ^ 2 / 2) := by
          gcongr; exact lint_kk_s hc t ξ
      _ = _ := by rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]; ring
  have hYp : ∫⁻ t, ∫⁻ s, ∫⁻ ξ, kk c (s - t) ξ * Y s ξ ^ 2 / 2 ≤
      ENNReal.ofReal (2 / c) / 2 * ∫⁻ s, ∫⁻ ξ, Y s ξ ^ 2 := by
    have mYt : Measurable (fun s => ∫⁻ ξ, Y s ξ ^ 2) := (hY.pow_const 2).lintegral_prod_right'
    rw [lintegral_lintegral_swap mY1.aemeasurable,
      ← lintegral_const_mul _ mYt]
    refine lintegral_mono fun s => ?_
    have m1 : Measurable (fun p : ℝ × E => kk c (s - p.1) p.2 * Y s p.2 ^ 2 / 2) :=
      ((hk.comp (f := fun p : ℝ × E => (s - p.1, p.2)) (by fun_prop)).mul
        ((hY.comp (f := fun p : ℝ × E => (s, p.2)) (by fun_prop)).pow_const _)).div_const _
    have m5 : Measurable (fun ξ => Y s ξ ^ 2) :=
      (hY.comp (f := fun ξ : E => (s, ξ)) (by fun_prop)).pow_const _
    rw [lintegral_lintegral_swap m1.aemeasurable, ← lintegral_const_mul _ m5]
    refine lintegral_mono fun ξ => ?_
    have m2 : Measurable (fun t : ℝ => kk c (s - t) ξ) :=
      hk.comp (f := fun t : ℝ => (s - t, ξ)) (by fun_prop)
    simp_rw [mul_div_assoc]
    rw [lintegral_mul_const _ m2]
    calc (∫⁻ t, kk c (s - t) ξ) * (Y s ξ ^ 2 / 2) ≤ ENNReal.ofReal (2 / c) * (Y s ξ ^ 2 / 2) := by
          gcongr; exact lint_kk_t hc s ξ
      _ = _ := by rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]; ring
  have h2 : ENNReal.ofReal (2 / c) / 2 = ENNReal.ofReal (1 / c) := by
    rw [show (2 / c) = 2 * (1 / c) by ring, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat,
      mul_comm, ENNReal.mul_div_cancel_right (by norm_num) (by norm_num)]
  calc _ ≤ ∫⁻ t, ∫⁻ s, ∫⁻ ξ, (kk c (s - t) ξ * X t ξ ^ 2 / 2 + kk c (s - t) ξ * Y s ξ ^ 2 / 2) :=
        lintegral_mono fun t => lintegral_mono fun s => p1 t s
    _ = (∫⁻ t, ∫⁻ s, ∫⁻ ξ, kk c (s - t) ξ * X t ξ ^ 2 / 2) +
        ∫⁻ t, ∫⁻ s, ∫⁻ ξ, kk c (s - t) ξ * Y s ξ ^ 2 / 2 := by
        rw [← lintegral_add_left mX2]
        congr 1; funext t
        have m3 : Measurable (fun s => ∫⁻ ξ, kk c (s - t) ξ * X t ξ ^ 2 / 2) :=
          mX1.comp (f := fun s : ℝ => (t, s)) (by fun_prop)
        rw [← lintegral_add_left m3]
        congr 1; funext s
        have m4 : Measurable (fun ξ => kk c (s - t) ξ * X t ξ ^ 2 / 2) :=
          mX.comp (f := fun ξ : E => ((t, s), ξ)) (by fun_prop)
        rw [← lintegral_add_left m4]
    _ ≤ ENNReal.ofReal (2 / c) / 2 * (∫⁻ t, ∫⁻ ξ, X t ξ ^ 2) +
        ENNReal.ofReal (2 / c) / 2 * ∫⁻ s, ∫⁻ ξ, Y s ξ ^ 2 := add_le_add hXp hYp
    _ = _ := by rw [h2, mul_add]
end EthierKurtz.AN
end
section
open MeasureTheory
open scoped ENNReal NNReal
namespace EthierKurtz.AN
lemma enorm_integral_mul_le {X : Type*} [MeasurableSpace X] (μ : Measure X) {h g : X → ℝ}
    (hh : MemLp h 2 μ) (hg : MemLp g 2 μ) :
    ‖∫ x, h x * g x ∂μ‖ₑ ≤ eLpNorm h 2 μ * eLpNorm g 2 μ := by
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  have := eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1) hg.1 hh.1 (μ := μ)
  rw [eLpNorm_one_eq_lintegral_enorm] at this
  simpa [smul_eq_mul] using this
lemma integral_sq_eq {X : Type*} [MeasurableSpace X] (μ : Measure X) {h : X → ℝ}
    (hh : MemLp h 2 μ) : ENNReal.ofReal (∫ x, h x * h x ∂μ) = eLpNorm h 2 μ ^ 2 := by
  have hi : Integrable (fun x => h x * h x) μ := hh.integrable_mul hh
  rw [ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun x => mul_self_nonneg _)]
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num
  congr 1; funext x
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs, pow_two]
lemma L2_dual {X : Type*} [MeasurableSpace X] (μ : Measure X) {h : X → ℝ} (hh : MemLp h 2 μ)
    {B : ℝ≥0∞} (P : (X → ℝ) → Prop)
    (hdense : ∀ ε : ℝ≥0∞, 0 < ε → ∃ ψ, P ψ ∧ MemLp ψ 2 μ ∧ eLpNorm (h - ψ) 2 μ ≤ ε)
    (hbd : ∀ ψ, P ψ → MemLp ψ 2 μ → ‖∫ x, h x * ψ x ∂μ‖ₑ ≤ B * eLpNorm ψ 2 μ) :
    eLpNorm h 2 μ ≤ B := by
  rcases eq_or_ne B ⊤ with hB | hB
  · simp [hB]
  set N := eLpNorm h 2 μ with hN
  have hNt : N ≠ ⊤ := hh.eLpNorm_ne_top
  have key : N ^ 2 ≤ B * N := by
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    set δ : ℝ≥0∞ := (ε : ℝ≥0∞) / (B + N + 1)
    have hden : B + N + 1 ≠ ⊤ := by simp [hB, hNt]
    have hδ : 0 < δ := ENNReal.div_pos (by exact_mod_cast hε.ne') hden
    obtain ⟨ψ, hPψ, hψ, hhψ⟩ := hdense δ hδ
    have hd : MemLp (h - ψ) 2 μ := hh.sub hψ
    have e1 : ∫ x, h x * h x ∂μ = ∫ x, h x * ψ x ∂μ + ∫ x, h x * (h - ψ) x ∂μ := by
      have i1 : Integrable (fun x => h x * ψ x) μ := hh.integrable_mul hψ
      have i2 : Integrable (fun x => h x * (h - ψ) x) μ := hh.integrable_mul hd
      rw [← integral_add i1 i2]
      congr 1; funext x; simp only [Pi.sub_apply]; ring
    have e2 : N ^ 2 ≤ ‖∫ x, h x * ψ x ∂μ‖ₑ + ‖∫ x, h x * (h - ψ) x ∂μ‖ₑ := by
      rw [← integral_sq_eq μ hh, e1]
      refine (ENNReal.ofReal_le_ofReal (le_abs_self _)).trans ?_
      refine (ENNReal.ofReal_le_ofReal (abs_add_le _ _)).trans ?_
      rw [ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _), ← Real.enorm_eq_ofReal_abs,
        ← Real.enorm_eq_ofReal_abs]
    have e3 : eLpNorm ψ 2 μ ≤ N + δ := by
      have := eLpNorm_sub_le hh.1 hd.1 (p := 2) (μ := μ) (by norm_num)
      simp only [sub_sub_cancel] at this
      exact this.trans (add_le_add le_rfl hhψ)
    calc N ^ 2 ≤ B * (N + δ) + N * δ := by
          refine e2.trans (add_le_add ((hbd ψ hPψ hψ).trans ?_) ?_)
          · gcongr
          · exact (enorm_integral_mul_le μ hh hd).trans (by gcongr)
      _ = B * N + (B + N) * δ := by ring
      _ ≤ B * N + ε := by
          refine add_le_add le_rfl ?_
          calc (B + N) * δ ≤ (B + N + 1) * δ := by
                exact mul_le_mul_of_nonneg_right le_self_add (by positivity)
            _ = ε := ENNReal.mul_div_cancel (by simp) hden
  rcases eq_or_ne N 0 with h0 | h0
  · rw [h0]; exact zero_le'
  · rw [pow_two] at key
    exact (ENNReal.mul_le_mul_iff_left h0 hNt).1 key
lemma scale_amgm {x a F Ψ : ℝ≥0∞} (hF : F ≠ ⊤) (hΨ : Ψ ≠ ⊤) (ha : a ≠ ⊤)
    (h : ∀ θ : ℝ, 0 < θ →
      x ≤ a * (ENNReal.ofReal θ ^ 2 * F ^ 2 + ENNReal.ofReal θ⁻¹ ^ 2 * Ψ ^ 2)) :
    x ≤ 2 * a * F * Ψ := by
  lift F to ℝ≥0 using hF
  lift Ψ to ℝ≥0 using hΨ
  lift a to ℝ≥0 using ha
  set f : ℝ := (F : ℝ)
  set p : ℝ := (Ψ : ℝ)
  set b : ℝ := (a : ℝ)
  have hf : 0 ≤ f := F.2
  have hp : 0 ≤ p := Ψ.2
  have hb : 0 ≤ b := a.2
  have hx : ∀ δ : ℝ, 0 < δ → x ≤ ENNReal.ofReal (2 * b * (f + δ) * (p + δ)) := by
    intro δ hδ
    set θ := Real.sqrt ((p + δ) / (f + δ))
    have hθ : 0 < θ := Real.sqrt_pos.2 (by positivity)
    have hθ2 : θ ^ 2 = (p + δ) / (f + δ) := Real.sq_sqrt (by positivity)
    have hθi2 : θ⁻¹ ^ 2 = (f + δ) / (p + δ) := by rw [inv_pow, hθ2, inv_div]
    have eq : (a : ℝ≥0∞) * (ENNReal.ofReal θ ^ 2 * (F : ℝ≥0∞) ^ 2 +
        ENNReal.ofReal θ⁻¹ ^ 2 * (Ψ : ℝ≥0∞) ^ 2) =
        ENNReal.ofReal (b * (θ ^ 2 * f ^ 2 + θ⁻¹ ^ 2 * p ^ 2)) := by
      rw [ENNReal.ofReal_mul hb, ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_pow hθ.le 2, ENNReal.ofReal_pow (inv_pos.2 hθ).le 2,
        ENNReal.ofReal_pow hf 2, ENNReal.ofReal_pow hp 2]
      simp [f, p, b]
    refine ((h θ hθ).trans (le_of_eq eq)).trans ?_
    · refine ENNReal.ofReal_le_ofReal ?_
      rw [hθ2, hθi2]
      have h1 : (p + δ) / (f + δ) * f ^ 2 ≤ (p + δ) * (f + δ) := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        have q : f ^ 2 ≤ (f + δ) * (f + δ) := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left q (add_nonneg hp hδ.le)]
      have h2 : (f + δ) / (p + δ) * p ^ 2 ≤ (p + δ) * (f + δ) := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        have q : p ^ 2 ≤ (p + δ) * (p + δ) := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left q (add_nonneg hf hδ.le)]
      have := mul_le_mul_of_nonneg_left (add_le_add h1 h2) hb
      linarith
  have ht : Filter.Tendsto (fun δ : ℝ => ENNReal.ofReal (2 * b * (f + δ) * (p + δ)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (ENNReal.ofReal (2 * b * (f + 0) * (p + 0)))) := by
    refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
    exact (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
  have := ge_of_tendsto ht (eventually_nhdsWithin_of_forall fun δ hδ => hx δ hδ)
  refine this.trans (le_of_eq ?_)
  rw [add_zero, add_zero, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity)]
  simp [f, p, b]
end EthierKurtz.AN
end
section
open MeasureTheory
open scoped ENNReal NNReal
namespace EthierKurtz.AN
lemma ennreal_sqrt_sq (x : ℝ≥0∞) : (x ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = x := by
  rw [← ENNReal.rpow_mul]; norm_num
lemma cs_lintegral {X : Type*} [MeasurableSpace X] (μ : Measure X) {a b : X → ℝ≥0∞}
    (ha : AEMeasurable a μ) (hb : AEMeasurable b μ) :
    (∫⁻ x, a x * b x ∂μ) ^ (2 : ℝ) ≤ (∫⁻ x, a x ∂μ) * ∫⁻ x, a x * b x ^ (2 : ℝ) ∂μ := by
  have hpq : (2 : ℝ).HolderConjugate 2 := Real.HolderConjugate.two_two
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq (f := fun x => a x ^ (1 / 2 : ℝ))
    (g := fun x => a x ^ (1 / 2 : ℝ) * b x) (ha.pow_const _) ((ha.pow_const _).mul hb)
  have e1 : ∀ x, (fun x => a x ^ (1 / 2 : ℝ)) x * (fun x => a x ^ (1 / 2 : ℝ) * b x) x =
      a x * b x := fun x => by
    simp only
    rw [← mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]; norm_num
  simp only [Pi.mul_apply, e1, ennreal_sqrt_sq] at h
  have e2 : ∀ x, (a x ^ (1 / 2 : ℝ) * b x) ^ (2 : ℝ) = a x * b x ^ (2 : ℝ) := fun x => by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ennreal_sqrt_sq]
  simp only [e2] at h
  calc (∫⁻ x, a x * b x ∂μ) ^ (2 : ℝ)
      ≤ ((∫⁻ x, a x ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ x, a x * b x ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) :=
        ENNReal.rpow_le_rpow h (by norm_num)
    _ = _ := by rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ennreal_sqrt_sq, ennreal_sqrt_sq]
lemma schur_L2 {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ] {K : X → X → ℝ}
    (hK : Measurable (Function.uncurry K)) {B : ℝ≥0∞} (hrow : ∀ z, ∫⁻ w, ‖K z w‖ₑ ∂μ ≤ B)
    (hcol : ∀ w, ∫⁻ z, ‖K z w‖ₑ ∂μ ≤ B) {g : X → ℝ} (hg : AEMeasurable g μ) :
    ∫⁻ z, (∫⁻ w, ‖K z w‖ₑ * ‖g w‖ₑ ∂μ) ^ (2 : ℝ) ∂μ ≤ B ^ 2 * ∫⁻ w, ‖g w‖ₑ ^ (2 : ℝ) ∂μ := by
  obtain ⟨g', hg'm, hgg'⟩ := hg
  have e : ∀ z, ∫⁻ w, ‖K z w‖ₑ * ‖g w‖ₑ ∂μ = ∫⁻ w, ‖K z w‖ₑ * ‖g' w‖ₑ ∂μ := fun z =>
    lintegral_congr_ae (hgg'.mono fun w hw => by simp only [hw])
  have e' : ∫⁻ w, ‖g w‖ₑ ^ (2 : ℝ) ∂μ = ∫⁻ w, ‖g' w‖ₑ ^ (2 : ℝ) ∂μ :=
    lintegral_congr_ae (hgg'.mono fun w hw => by simp only [hw])
  simp_rw [e, e']
  have hKz : ∀ z, Measurable fun w => ‖K z w‖ₑ := fun z =>
    (hK.comp (measurable_const.prodMk measurable_id)).enorm
  calc ∫⁻ z, (∫⁻ w, ‖K z w‖ₑ * ‖g' w‖ₑ ∂μ) ^ (2 : ℝ) ∂μ
      ≤ ∫⁻ z, B * ∫⁻ w, ‖K z w‖ₑ * ‖g' w‖ₑ ^ (2 : ℝ) ∂μ ∂μ := by
        refine lintegral_mono fun z => (cs_lintegral μ (hKz z).aemeasurable
          hg'm.enorm.aemeasurable).trans ?_
        gcongr
        exact hrow z
    _ = B * ∫⁻ w, (∫⁻ z, ‖K z w‖ₑ ∂μ) * ‖g' w‖ₑ ^ (2 : ℝ) ∂μ := by
        have hm : Measurable (Function.uncurry fun z w => ‖K z w‖ₑ * ‖g' w‖ₑ ^ (2 : ℝ)) :=
          hK.enorm.mul ((hg'm.comp measurable_snd).enorm.pow_const _)
        have hm' : Measurable fun z => ∫⁻ w, ‖K z w‖ₑ * ‖g' w‖ₑ ^ (2 : ℝ) ∂μ :=
          hm.lintegral_prod_right'
        rw [lintegral_const_mul _ hm', lintegral_lintegral_swap hm.aemeasurable]
        congr 1
        refine lintegral_congr fun w => ?_
        have hk : Measurable fun z => ‖K z w‖ₑ := (hK.comp (measurable_id.prodMk measurable_const)).enorm
        rw [lintegral_mul_const _ hk]
    _ ≤ B * ∫⁻ w, B * ‖g' w‖ₑ ^ (2 : ℝ) ∂μ := by
        gcongr with w
        exact hcol w
    _ = _ := by
        rw [lintegral_const_mul _ (hg'm.enorm.pow_const _), ← mul_assoc, pow_two]
lemma eLpNorm_two_eq {X : Type*} [MeasurableSpace X] (μ : Measure X) (f : X → ℝ) :
    eLpNorm f 2 μ = (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  norm_num
lemma schur_eLpNorm {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ] {K : X → X → ℝ}
    (hK : Measurable (Function.uncurry K)) {B : ℝ≥0∞} (hrow : ∀ z, ∫⁻ w, ‖K z w‖ₑ ∂μ ≤ B)
    (hcol : ∀ w, ∫⁻ z, ‖K z w‖ₑ ∂μ ≤ B) {g : X → ℝ} (hg : AEMeasurable g μ) :
    eLpNorm (fun z => ∫ w, K z w * g w ∂μ) 2 μ ≤ B * eLpNorm g 2 μ := by
  rw [eLpNorm_two_eq, eLpNorm_two_eq]
  have h1 : ∀ z, ‖∫ w, K z w * g w ∂μ‖ₑ ≤ ∫⁻ w, ‖K z w‖ₑ * ‖g w‖ₑ ∂μ := fun z =>
    (enorm_integral_le_lintegral_enorm _).trans (le_of_eq (by simp [enorm_mul]))
  calc (∫⁻ z, ‖∫ w, K z w * g w ∂μ‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ)
      ≤ (B ^ 2 * ∫⁻ w, ‖g w‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
        refine ENNReal.rpow_le_rpow ?_ (by norm_num)
        refine (lintegral_mono fun z => ENNReal.rpow_le_rpow (h1 z) (by norm_num)).trans ?_
        exact schur_L2 μ hK hrow hcol hg
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
        congr 1
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
lemma schur_ae_integrable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    {K : X → X → ℝ} (hK : Measurable (Function.uncurry K)) {B : ℝ≥0∞} (hB : B ≠ ∞)
    (hrow : ∀ z, ∫⁻ w, ‖K z w‖ₑ ∂μ ≤ B) (hcol : ∀ w, ∫⁻ z, ‖K z w‖ₑ ∂μ ≤ B) {g : X → ℝ}
    (hg : MemLp g 2 μ) : ∀ᵐ z ∂μ, Integrable (fun w => K z w * g w) μ := by
  have hfin : ∫⁻ z, (∫⁻ w, ‖K z w‖ₑ * ‖g w‖ₑ ∂μ) ^ (2 : ℝ) ∂μ < ∞ := by
    refine (schur_L2 μ hK hrow hcol hg.1.aemeasurable).trans_lt ?_
    refine ENNReal.mul_lt_top (ENNReal.pow_lt_top hB.lt_top) ?_
    have := hg.2
    rw [eLpNorm_two_eq] at this
    have h2 := ENNReal.rpow_lt_top_of_nonneg (by norm_num : (0:ℝ) ≤ 2) this.ne
    rwa [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one] at h2
  have hm : AEMeasurable (fun z => (∫⁻ w, ‖K z w‖ₑ * ‖g w‖ₑ ∂μ) ^ (2 : ℝ)) μ := by
    refine (AEMeasurable.lintegral_prod_right' (μ := μ) (ν := μ)
      (f := fun p : X × X => ‖K p.1 p.2‖ₑ * ‖g p.2‖ₑ) ?_).pow_const _
    have h2 : AEMeasurable (fun z : X × X => g z.2) (μ.prod μ) :=
      AEMeasurable.comp_snd (μ := μ) hg.1.aemeasurable
    exact hK.enorm.aemeasurable.mul h2.enorm
  filter_upwards [ae_lt_top' hm hfin.ne] with z hz
  refine ⟨(hK.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable.mul hg.1, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  have : (∫⁻ w, ‖K z w‖ₑ * ‖g w‖ₑ ∂μ) < ∞ := by
    by_contra hc
    rw [not_lt, top_le_iff] at hc
    rw [hc, ENNReal.top_rpow_of_pos (by norm_num)] at hz
    exact lt_irrefl _ hz
  simpa [enorm_mul] using this
lemma aesm_T {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ] {K : X → X → ℝ}
    (hK : Measurable (Function.uncurry K)) {g : X → ℝ} (hg : AEStronglyMeasurable g μ) :
    AEStronglyMeasurable (fun z => ∫ w, K z w * g w ∂μ) μ := by
  have h2 : AEStronglyMeasurable (fun z : X × X => g z.2) (μ.prod μ) :=
    AEStronglyMeasurable.comp_snd (μ := μ) hg
  exact AEStronglyMeasurable.integral_prod_right' (f := fun p : X × X => K p.1 p.2 * g p.2)
    (hK.aestronglyMeasurable.mul h2)
lemma L2_of_dense {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ] {K : X → X → ℝ}
    (hK : Measurable (Function.uncurry K)) {B₀ : ℝ≥0∞} (hB₀ : B₀ ≠ ∞)
    (hrow : ∀ z, ∫⁻ w, ‖K z w‖ₑ ∂μ ≤ B₀) (hcol : ∀ w, ∫⁻ z, ‖K z w‖ₑ ∂μ ≤ B₀)
    (P : (X → ℝ) → Prop) {B₂ : ℝ≥0∞} (hB₂ : B₂ ≠ ∞)
    (hP : ∀ g, P g → MemLp g 2 μ → eLpNorm (fun z => ∫ w, K z w * g w ∂μ) 2 μ ≤ B₂ * eLpNorm g 2 μ)
    (hdense : ∀ f, MemLp f 2 μ → ∀ ε : ℝ≥0∞, 0 < ε → ∃ g, P g ∧ MemLp g 2 μ ∧
      eLpNorm (f - g) 2 μ ≤ ε)
    {f : X → ℝ} (hf : MemLp f 2 μ) :
    eLpNorm (fun z => ∫ w, K z w * f w ∂μ) 2 μ ≤ B₂ * eLpNorm f 2 μ := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  set δ : ℝ≥0∞ := (ε : ℝ≥0∞) / (B₀ + B₂ + 1)
  have hden : B₀ + B₂ + 1 ≠ ∞ := by simp [hB₀, hB₂]
  have hδ : 0 < δ := ENNReal.div_pos (by exact_mod_cast hε.ne') hden
  obtain ⟨g, hPg, hg, hfg⟩ := hdense f hf δ hδ
  have hTf := aesm_T μ hK hf.1
  have hTg := aesm_T μ hK hg.1
  have hfg2 : MemLp (f - g) 2 μ := hf.sub hg
  have e1 : (fun z => ∫ w, K z w * f w ∂μ) - (fun z => ∫ w, K z w * g w ∂μ) =ᵐ[μ]
      fun z => ∫ w, K z w * (f - g) w ∂μ := by
    filter_upwards [schur_ae_integrable μ hK hB₀ hrow hcol hf,
      schur_ae_integrable μ hK hB₀ hrow hcol hg] with z h1 h2
    simp only [Pi.sub_apply, mul_sub]
    rw [integral_sub h1 h2]
  have k1 : eLpNorm (fun z => ∫ w, K z w * f w ∂μ) 2 μ ≤
      eLpNorm ((fun z => ∫ w, K z w * f w ∂μ) - (fun z => ∫ w, K z w * g w ∂μ)) 2 μ +
      eLpNorm (fun z => ∫ w, K z w * g w ∂μ) 2 μ := by
    have := eLpNorm_add_le (hTf.sub hTg) hTg (p := 2) (μ := μ) (by norm_num)
    simpa using this
  rw [eLpNorm_congr_ae e1] at k1
  have k2 := schur_eLpNorm μ hK hrow hcol hfg2.1.aemeasurable
  have k3 := hP g hPg hg
  have k4 : eLpNorm g 2 μ ≤ eLpNorm f 2 μ + δ := by
    have := eLpNorm_sub_le hf.1 hfg2.1 (p := 2) (μ := μ) (by norm_num)
    simp only [sub_sub_cancel] at this
    exact this.trans (add_le_add_right hfg _)
  calc eLpNorm (fun z => ∫ w, K z w * f w ∂μ) 2 μ
      ≤ B₀ * δ + B₂ * (eLpNorm f 2 μ + δ) := by
        refine k1.trans (add_le_add (k2.trans ?_) (k3.trans ?_))
        · gcongr
        · gcongr
    _ = B₂ * eLpNorm f 2 μ + (B₀ + B₂) * δ := by ring
    _ ≤ B₂ * eLpNorm f 2 μ + ε := by
        refine add_le_add le_rfl ?_
        calc (B₀ + B₂) * δ ≤ (B₀ + B₂ + 1) * δ := by exact mul_le_mul_of_nonneg_right le_self_add (by positivity)
          _ = ε := ENNReal.mul_div_cancel (by simp) hden
end EthierKurtz.AN
end


