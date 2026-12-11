-- Prove2me | solution 1 for CalendarDependentRM.lemma_5_2
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-11T16:17:24.932383+00:00
-- url     : https://prove2.me/submissions/37de3598-a4e1-44de-a4eb-a20441516f87

import Definitions.hex_88.hex_c5.Def_CalendarDependentRM_PolicyRun

open MeasureTheory ProbabilityTheory
open scoped BigOperators

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace CalendarDependentRM
namespace Lemma52

noncomputable section

open Classical

variable {S : Type*} [Fintype S]

private def expectation (w f : S → ℝ) : ℝ := ∑ s, w s * f s

private theorem expectation_mono {w f g : S → ℝ} (hw : ∀ s, 0 ≤ w s)
    (h : ∀ s, f s ≤ g s) : expectation w f ≤ expectation w g :=
  Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (h s) (hw s)

private theorem expectation_const (w : S → ℝ) (a : ℝ) :
    expectation w (fun _ => a) = (∑ s, w s) * a := by
  simp [expectation, Finset.sum_mul]

private theorem expectation_add (w f g : S → ℝ) :
    expectation w (fun s => f s + g s) = expectation w f + expectation w g := by
  simp [expectation, mul_add, Finset.sum_add_distrib]

private theorem expectation_scale (w f : S → ℝ) (a : ℝ) :
    expectation w (fun s => a * f s) = a * expectation w f := by
  simp only [expectation, Finset.mul_sum]
  congr 1
  funext s
  ring


private theorem sum_snoc {n : ℕ} (f : (Fin (n + 1) → S) → ℝ) :
    ∑ d, f d = ∑ q : S, ∑ p : Fin n → S, f (Fin.snoc p q) := by
  rw [← (Fin.snocEquiv (fun _ : Fin (n + 1) => S)).sum_comp f, Fintype.sum_prod_type]
  rfl

private def lastState (s₀ : S) : (n : ℕ) → (Fin n → S) → S
  | 0, _ => s₀
  | n + 1, d => d (Fin.last n)

@[simp] private theorem lastState_snoc (s₀ : S) {n : ℕ} (d : Fin n → S) (q : S) :
    lastState s₀ (n + 1) (Fin.snoc d q) = q := by simp [lastState]

private def pathFold {A : Type*} (s₀ : S) (z : A)
    (step : ℕ → S → S → A → A) : (n : ℕ) → (Fin n → S) → A
  | 0, _ => z
  | n + 1, d => step n (lastState s₀ n (Fin.init d)) (d (Fin.last n))
      (pathFold s₀ z step n (Fin.init d))

@[simp] private theorem pathFold_snoc {A : Type*} (s₀ : S) (z : A)
    (step : ℕ → S → S → A → A) {n : ℕ} (d : Fin n → S) (q : S) :
    pathFold s₀ z step (n + 1) (Fin.snoc d q) =
      step n (lastState s₀ n d) q (pathFold s₀ z step n d) := by simp [pathFold]

variable (s₀ : S) (a b : ℕ → S → S → ℝ)

private abbrev weight := pathFold s₀ (1 : ℝ) (fun n p q v => v * a n p q)
private abbrev score := pathFold s₀ (0 : ℝ) (fun n p q v => v + b n p q)

private def mass : ℕ → S → ℝ
  | 0, q => if q = s₀ then 1 else 0
  | n + 1, q => ∑ p, mass n p * a n p q

private theorem mass_nonneg (ha : ∀ n p q, 0 ≤ a n p q) (n : ℕ) (q : S) :
    0 ≤ mass s₀ a n q := by
  induction n generalizing q with
  | zero => simp only [mass]; split <;> norm_num
  | succ n ih => exact Finset.sum_nonneg fun p _ => mul_nonneg (ih p) (ha n p q)

private theorem mass_sum (ha : ∀ n p, ∑ q, a n p q = 1) (n : ℕ) :
    ∑ q, mass s₀ a n q = 1 := by
  induction n with
  | zero => simp [mass]
  | succ n ih =>
    simp only [mass]
    rw [Finset.sum_comm]
    simpa only [← Finset.mul_sum, ha, mul_one] using ih

/-- Bayes reversal of one transition, with a normalized row at null endpoints. -/
private def reverse (n : ℕ) (q p : S) : ℝ :=
  if mass s₀ a (n + 1) q = 0 then mass s₀ a n p
  else mass s₀ a n p * a n p q / mass s₀ a (n + 1) q

private theorem reverse_nonneg (ha : ∀ n p q, 0 ≤ a n p q) (n : ℕ) (q p : S) :
    0 ≤ reverse s₀ a n q p := by
  unfold reverse
  split
  · exact mass_nonneg s₀ a ha n p
  · exact div_nonneg (mul_nonneg (mass_nonneg s₀ a ha n p) (ha n p q))
      (mass_nonneg s₀ a ha (n + 1) q)

private theorem reverse_sum (ha : ∀ n p, ∑ q, a n p q = 1) (n : ℕ) (q : S) :
    ∑ p, reverse s₀ a n q p = 1 := by
  by_cases h : mass s₀ a (n + 1) q = 0
  · simp only [reverse, h, if_true, mass_sum s₀ a ha]
  · simp only [reverse, h, if_false, ← Finset.sum_div]
    change mass s₀ a (n + 1) q / mass s₀ a (n + 1) q = 1
    exact div_self h

private theorem mass_reverse (ha : ∀ n p q, 0 ≤ a n p q) (n : ℕ) (q p : S) :
    mass s₀ a (n + 1) q * reverse s₀ a n q p = mass s₀ a n p * a n p q := by
  by_cases h : mass s₀ a (n + 1) q = 0
  · have hh : mass s₀ a n p * a n p q ≤ mass s₀ a (n + 1) q :=
      Finset.single_le_sum (fun r _ => mul_nonneg (mass_nonneg s₀ a ha n r) (ha n r q))
        (Finset.mem_univ p)
    rw [h, zero_mul]
    exact le_antisymm (mul_nonneg (mass_nonneg s₀ a ha n p) (ha n p q)) (h ▸ hh)
  · simp only [reverse, h, if_false]
    field_simp

private theorem reverse_minorized (ha : ∀ n p q, 0 ≤ a n p q)
    (hs : ∀ n p, ∑ q, a n p q = 1) {ε : ℝ} (he : ε ≤ 1) {n : ℕ}
    (hn : ∀ p q, ε ≤ a n p q) (q p : S) :
    ε * mass s₀ a n p ≤ reverse s₀ a n q p := by
  unfold reverse
  split
  · simpa only [one_mul] using mul_le_mul_of_nonneg_right he (mass_nonneg s₀ a ha n p)
  · rename_i h
    have hpos := lt_of_le_of_ne (mass_nonneg s₀ a ha (n + 1) q) (Ne.symm h)
    have hle : mass s₀ a (n + 1) q ≤ 1 := by
      rw [← mass_sum s₀ a hs (n + 1)]
      exact Finset.single_le_sum (fun r _ => mass_nonneg s₀ a ha (n + 1) r) (Finset.mem_univ q)
    refine le_trans ?_ ((le_div_iff₀ hpos).2 ?_)
      (b := mass s₀ a n p * a n p q)
    · rw [mul_comm ε]
      exact mul_le_mul_of_nonneg_left (hn p q) (mass_nonneg s₀ a ha n p)
    · simpa only [mul_one] using mul_le_mul_of_nonneg_left hle
        (mul_nonneg (mass_nonneg s₀ a ha n p) (ha n p q))

private def avg : ℕ → S → ℝ
  | 0, _ => 0
  | n + 1, q => expectation (reverse s₀ a n q) (fun p => avg n p + b n p q)

/-- Replace the hidden prefix score by its mean given the first visible state. -/
private def projected (l : ℕ) : (n : ℕ) → (Fin n → S) → ℝ :=
  pathFold s₀ 0 (fun n p q v => if n + 1 ≤ l then avg s₀ a b (n + 1) q else v + b n p q)

private theorem projected_snoc (l : ℕ) {n : ℕ} (d : Fin n → S) (q : S) :
    projected s₀ a b l (n + 1) (Fin.snoc d q) =
      if n + 1 ≤ l then avg s₀ a b (n + 1) q
      else projected s₀ a b l n d + b n (lastState s₀ n d) q := by
  simp [projected]


private def joint (n : ℕ) (q : S) (f : (Fin n → S) → ℝ) : ℝ :=
  ∑ d, if lastState s₀ n d = q then weight s₀ a n d * f d else 0

private theorem weighted_group {n : ℕ} (f : (Fin n → S) → ℝ) (g : S → ℝ) :
    (∑ d, weight s₀ a n d * f d * g (lastState s₀ n d)) =
      ∑ p, joint s₀ a n p f * g p := by
  simp only [joint, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.sum_eq_single (lastState s₀ n d)]
  · simp
  · intro p _ hp
    simp [Ne.symm hp]
  · simp

private theorem joint_snoc {n : ℕ} (q : S) (f : (Fin (n + 1) → S) → ℝ) :
    joint s₀ a (n + 1) q f =
      ∑ d : Fin n → S, weight s₀ a n d * a n (lastState s₀ n d) q * f (Fin.snoc d q) := by
  unfold joint
  rw [sum_snoc, Finset.sum_eq_single q]
  · simp
  · intro r _ hr
    simp [hr]
  · simp

private theorem joint_const (n : ℕ) (q : S) :
    joint s₀ a n q (fun _ => 1) = mass s₀ a n q := by
  induction n generalizing q with
  | zero => simp [joint, mass, lastState, pathFold, eq_comm]
  | succ n ih =>
    rw [joint_snoc]
    simpa only [mul_one, weighted_group s₀ a (fun _ => 1), ih, mass] using
      (weighted_group s₀ a (fun _ : Fin n → S => (1 : ℝ)) (fun p => a n p q))

private theorem joint_score (ha : ∀ n p q, 0 ≤ a n p q) (n : ℕ) (q : S) :
    joint s₀ a n q (score s₀ b n) = mass s₀ a n q * avg s₀ a b n q := by
  induction n generalizing q with
  | zero => simp [joint, avg, pathFold]
  | succ n ih =>
    rw [joint_snoc]
    simp only [pathFold_snoc, avg, expectation, Finset.mul_sum]
    calc
      _ = (∑ d : Fin n → S, weight s₀ a n d * score s₀ b n d * a n (lastState s₀ n d) q) +
          (∑ d : Fin n → S, weight s₀ a n d * 1 *
            (a n (lastState s₀ n d) q * b n (lastState s₀ n d) q)) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun d _ => by ring
      _ = _ := by
        rw [weighted_group s₀ a (score s₀ b n) (fun p => a n p q),
          weighted_group s₀ a (fun _ => 1) (fun p => a n p q * b n p q), ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [ih, joint_const, ← mul_assoc (mass s₀ a (n + 1) q), mass_reverse s₀ a ha]
        ring

private def agrees {n : ℕ} (l : ℕ) (d e : Fin n → S) : Prop :=
  ∀ j : Fin n, l ≤ j.val + 1 → d j = e j

private theorem agrees_snoc {n l : ℕ} (hl : l ≤ n + 1) (d e : Fin n → S) (p q : S) :
    agrees l (Fin.snoc d p) (Fin.snoc e q) ↔ agrees l d e ∧ p = q := by
  constructor
  · intro h
    exact ⟨fun j hj => by simpa using h j.castSucc hj, by simpa using h (Fin.last n) hl⟩
  · rintro ⟨h, rfl⟩ j
    refine Fin.lastCases ?_ (fun r => ?_) j
    · simp
    · simpa using h r

private theorem agrees_top {n : ℕ} (d e : Fin (n + 1) → S) :
    agrees (n + 1) d e ↔ lastState s₀ (n + 1) d = lastState s₀ (n + 1) e := by
  constructor
  · intro h
    exact h (Fin.last n) (by simp)
  · intro h j hj
    have he : j = Fin.last n := Fin.ext (by simp at *; omega)
    subst j
    exact h

private theorem projected_eq_of_agrees {n l : ℕ} (hl : l ≤ n)
    {d e : Fin n → S} (h : agrees l d e) :
    projected s₀ a b l n d = projected s₀ a b l n e := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← Fin.snoc_init_self d, ← Fin.snoc_init_self e] at h ⊢
    obtain ⟨hp, hq⟩ := (agrees_snoc hl _ _ _ _).1 h
    rw [projected_snoc, projected_snoc, hq]
    split
    · rfl
    · rename_i hlt
      rw [ih (by omega) hp]
      congr 2
      cases n with
      | zero => rfl
      | succ n => exact hp (Fin.last n) (by simp; omega)

/-- On a fixed suffix, the projected score has the same weighted moment as the full score. -/
private theorem cell_moment (ha : ∀ n p q, 0 ≤ a n p q) {n l : ℕ}
    (hl : 1 ≤ l) (hn : l ≤ n) (e : Fin n → S) :
    (∑ d, if agrees l d e then weight s₀ a n d * score s₀ b n d else 0) =
      (∑ d, if agrees l d e then weight s₀ a n d else 0) * projected s₀ a b l n e := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases htop : l = n + 1
    · subst l
      simp only [agrees_top s₀]
      change joint s₀ a (n + 1) _ (score s₀ b (n + 1)) = _
      have hmass (q : S) : (∑ d, if lastState s₀ (n + 1) d = q then
          weight s₀ a (n + 1) d else 0) = mass s₀ a (n + 1) q := by
        simpa [joint] using joint_const s₀ a (n + 1) q
      rw [hmass]
      rw [joint_score s₀ a b ha]
      suffices projected s₀ a b (n + 1) (n + 1) e = avg s₀ a b (n + 1) (lastState s₀ (n + 1) e) by rw [this]
      rw [← Fin.snoc_init_self e, projected_snoc, lastState_snoc, if_pos le_rfl]
    · have hn' : l ≤ n := by omega
      rw [← Fin.snoc_init_self e, sum_snoc, sum_snoc,
        Finset.sum_eq_single (e (Fin.last n)), Finset.sum_eq_single (e (Fin.last n))]
      · simp only [agrees_snoc hn, and_true, pathFold_snoc, projected_snoc, if_neg (by omega : ¬n + 1 ≤ l)]
        have heq : ∀ d : Fin n → S, agrees l d (Fin.init e) →
            lastState s₀ n d = lastState s₀ n (Fin.init e) := by
          intro d h
          cases n with
          | zero => omega
          | succ n => exact h (Fin.last n) hn'
        let p := lastState s₀ n (Fin.init e)
        let q := e (Fin.last n)
        have hex : (∑ d : Fin n → S, if agrees l d (Fin.init e) then
            weight s₀ a n d * a n (lastState s₀ n d) q else 0) =
            (∑ d : Fin n → S, if agrees l d (Fin.init e) then weight s₀ a n d else 0) * a n p q := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun d _ => by split_ifs with h <;> simp [heq d, h, p]
        rw [hex]
        calc
          _ = ((∑ d : Fin n → S, if agrees l d (Fin.init e) then
                    weight s₀ a n d * score s₀ b n d else 0) +
                (∑ d : Fin n → S, if agrees l d (Fin.init e) then weight s₀ a n d else 0) * b n p q) *
                a n p q := by
            simp only [add_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun d _ => ?_
            split_ifs with h
            · rw [heq d h]
              ring
            · ring
          _ = _ := by rw [ih hn' (Fin.init e)]; dsimp [p, q]; ring
      · intro p _ hp
        simp [show ∀ d : Fin n → S, ¬ agrees l (Fin.snoc d p) e from
          fun d h => hp (by simpa using h (Fin.last n) hn)]
      · simp
      · intro p _ hp
        simp [show ∀ d : Fin n → S, ¬ agrees l (Fin.snoc d p) e from
          fun d h => hp (by simpa using h (Fin.last n) hn)]
      · simp


/-- The common component of the reversed rows bounds the oscillation of the prefix means. -/
private theorem avg_span [Nonempty S] (ha : ∀ n p q, 0 ≤ a n p q)
    (hs : ∀ n p, ∑ q, a n p q = 1) {ε L : ℝ} (he : ε ≤ 1) (hL : 0 ≤ L)
    (hm : ∀ n, n ≠ 0 → ∀ p q, ε ≤ a n p q)
    (hb : ∀ n p q, b n p q ∈ Set.Icc 0 (ε * L)) (n : ℕ) (q r : S) :
    avg s₀ a b n q - avg s₀ a b n r ≤ L := by
  induction n generalizing q r with
  | zero => simpa [avg] using hL
  | succ n ih =>
    let w := reverse s₀ a n
    have wn (s p : S) : 0 ≤ w s p := reverse_nonneg s₀ a ha n s p
    have ws (s : S) : ∑ p, w s p = 1 := reverse_sum s₀ a hs n s
    have lo (s : S) : 0 ≤ expectation (w s) (fun p => b n p s) :=
      Finset.sum_nonneg fun p _ => mul_nonneg (wn s p) (hb n p s).1
    have hi (s : S) : expectation (w s) (fun p => b n p s) ≤ ε * L := by
      simpa [expectation_const, ws] using
        expectation_mono (wn s) (fun p => (hb n p s).2)
    change expectation (w q) (fun p => avg s₀ a b n p + b n p q) -
      expectation (w r) (fun p => avg s₀ a b n p + b n p r) ≤ L
    rw [expectation_add, expectation_add]
    by_cases hn : n = 0
    · subst n
      simp only [avg, expectation_const, mul_zero, zero_add] at *
      nlinarith [hi q, lo r, mul_nonneg (sub_nonneg.mpr he) hL]
    · let f := avg s₀ a b n
      let v (s p : S) := w s p - ε * mass s₀ a n p
      have vn (s p : S) : 0 ≤ v s p := sub_nonneg.mpr
        (reverse_minorized s₀ a ha hs he (hm n hn) s p)
      have vs (s : S) : ∑ p, v s p = 1 - ε := by
        simp [v, Finset.sum_sub_distrib, ← Finset.mul_sum, ws, mass_sum s₀ a hs]
      obtain ⟨u, _, hu⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
      have hlo (s : S) : (1 - ε) * f u ≤ expectation (v s) f := by
        simpa [expectation_const, vs] using expectation_mono (vn s) (fun p => hu p (Finset.mem_univ p))
      have hhi (s : S) : expectation (v s) f ≤ (1 - ε) * (f u + L) := by
        exact (expectation_mono (vn s) (fun p => sub_le_iff_le_add.mp (ih p u))).trans_eq
          (by rw [expectation_const, vs, add_comm])
      have hsplit (s : S) : expectation (w s) f =
          expectation (v s) f + expectation (fun p => ε * mass s₀ a n p) f := by
        simp only [expectation, ← Finset.sum_add_distrib, v, sub_mul, sub_add_cancel]
      change expectation (w q) f + _ - (expectation (w r) f + _) ≤ _
      rw [hsplit q, hsplit r]
      linarith [hi q, lo r, hhi q, hlo r]

private theorem finite_hoeffding (w f : S → ℝ) (hw : ∀ p, 0 ≤ w p)
    (hs : ∑ p, w p = 1) {A lam : ℝ} (hA : 0 ≤ A)
    (hspan : ∀ p q, f p - f q ≤ A) :
    expectation w (fun p => Real.exp (lam * f p)) ≤
      Real.exp (lam * expectation w f + A ^ 2 * lam ^ 2 / 2) := by
  letI : MeasurableSpace S := ⊤
  haveI : DiscreteMeasurableSpace S := ⟨fun _ => trivial⟩
  let μ : Measure S := ∑ p, ENNReal.ofReal (w p) • Measure.dirac p
  have hμ (p : S) : μ.real {p} = w p := by
    simp only [μ, Measure.real, Measure.finsetSum_apply, Measure.smul_apply, Measure.dirac_apply,
      smul_eq_mul, Set.indicator_apply, Set.mem_singleton_iff]
    rw [Finset.sum_eq_single p]
    · simp [hw p]
    · intro r _ hr
      simp [hr]
    · simp
  haveI : IsProbabilityMeasure μ := by
    rw [isProbabilityMeasure_iff]
    simp [μ, Measure.finsetSum_apply, ← ENNReal.ofReal_sum_of_nonneg (fun p _ => hw p), hs]
  have hint (g : S → ℝ) : ∫ p, g p ∂μ = expectation w g := by
    rw [integral_fintype Integrable.of_finite]
    simp [hμ, expectation, smul_eq_mul]
  let c := expectation w f
  have hmem (p : S) : f p - c ∈ Set.Icc (-A) A := by
    have hupper : expectation w (fun _ => f p - A) ≤ expectation w f :=
      expectation_mono hw fun q => by linarith [hspan p q]
    have hlower : expectation w f ≤ expectation w (fun _ => f p + A) :=
      expectation_mono hw fun q => by linarith [hspan q p]
    simp only [expectation_const, hs, one_mul] at hupper hlower
    exact ⟨by dsimp [c]; linarith, by dsimp [c]; linarith⟩
  have hc : ∫ p, (f p - c) ∂μ = 0 := by
    rw [integral_sub Integrable.of_finite (integrable_const c), integral_const, hint]
    simp [c]
  have hh := (hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
    (X := fun p => f p - c) (μ := μ) Measurable.of_discrete.aemeasurable
    (ae_of_all _ hmem) hc).mgf_le lam
  rw [mgf, hint] at hh
  simp only [NNReal.coe_pow, NNReal.coe_div, coe_nnnorm, Real.norm_eq_abs,
    NNReal.coe_ofNat, show A - -A = 2 * A by ring, abs_of_nonneg (by positivity : 0 ≤ 2 * A)] at hh
  rw [show (2 * A / 2) ^ 2 * lam ^ 2 / 2 = A ^ 2 * lam ^ 2 / 2 by ring] at hh
  calc
    _ = Real.exp (lam * c) * expectation w (fun p => Real.exp (lam * (f p - c))) := by
      rw [← expectation_scale]
      congr 1
      funext p
      rw [← Real.exp_add]
      congr 1
      ring
    _ ≤ Real.exp (lam * c) * Real.exp (A ^ 2 * lam ^ 2 / 2) := by gcongr
    _ = _ := (Real.exp_add _ _).symm

/-- Iterate Hoeffding’s bound while revealing states in reverse order. -/
private theorem joint_mgf [Nonempty S] (ha : ∀ n p q, 0 ≤ a n p q)
    (hs : ∀ n p, ∑ q, a n p q = 1) {ε L : ℝ} (he : ε ≤ 1) (hL : 0 ≤ L)
    (hm : ∀ n, n ≠ 0 → ∀ p q, ε ≤ a n p q)
    (hb : ∀ n p q, b n p q ∈ Set.Icc 0 (ε * L))
    {l : ℕ} (hl : 1 ≤ l) (lam : ℝ) {n : ℕ} (hn : l ≤ n) (q : S) :
    joint s₀ a n q (fun d => Real.exp (lam * projected s₀ a b l n d)) ≤
      mass s₀ a n q * Real.exp (lam * avg s₀ a b n q + (n - l : ℕ) * ((2 * L) ^ 2 * lam ^ 2 / 2)) := by
  induction n generalizing q with
  | zero => omega
  | succ n ih =>
    by_cases htop : n + 1 = l
    · unfold joint
      have hf (d : Fin (n + 1) → S) : projected s₀ a b l (n + 1) d =
          avg s₀ a b (n + 1) (lastState s₀ (n + 1) d) := by
        rw [← Fin.snoc_init_self d, projected_snoc, lastState_snoc, if_pos (by omega)]
      simp only [hf, Nat.sub_eq_zero_of_le (show n + 1 ≤ l by omega), Nat.cast_zero, zero_mul, add_zero]
      rw [← joint_const s₀ a (n + 1) q, joint, Finset.sum_mul]
      apply le_of_eq (Finset.sum_congr rfl fun d _ => ?_)
      split_ifs with hd <;> simp [hd]
    · have hn' : l ≤ n := by omega
      let c := (2 * L) ^ 2 * lam ^ 2 / 2
      have hcast : ((n + 1 - l : ℕ) : ℝ) = ((n - l : ℕ) : ℝ) + 1 := by
        exact_mod_cast (show n + 1 - l = n - l + 1 by omega)
      rw [joint_snoc]
      simp only [projected_snoc, if_neg (show ¬n + 1 ≤ l by omega), mul_add lam, Real.exp_add]
      let g := fun p => a n p q * Real.exp (lam * b n p q)
      let f := fun d : Fin n → S => Real.exp (lam * projected s₀ a b l n d)
      calc
        _ = ∑ d, weight s₀ a n d * f d * g (lastState s₀ n d) :=
          Finset.sum_congr rfl fun d _ => by dsimp [f, g]; ring
        _ = ∑ p, joint s₀ a n p f * g p := weighted_group s₀ a f g
        _ ≤ ∑ p, (mass s₀ a n p * Real.exp (lam * avg s₀ a b n p + (n - l : ℕ) * c)) * g p :=
          Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_right (ih hn' p)
            (mul_nonneg (ha n p q) (Real.exp_pos _).le)
        _ = (mass s₀ a (n + 1) q * Real.exp ((n - l : ℕ) * c)) *
            expectation (reverse s₀ a n q) (fun p => Real.exp (lam * (avg s₀ a b n p + b n p q))) := by
          rw [expectation, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          simp only [g, mul_add lam, Real.exp_add]
          calc
            _ = (mass s₀ a n p * a n p q) * (Real.exp (lam * avg s₀ a b n p) *
                Real.exp ((n - l : ℕ) * c) * Real.exp (lam * b n p q)) := by ring
            _ = _ := by rw [← mass_reverse s₀ a ha n q p]; ring
        _ ≤ (mass s₀ a (n + 1) q * Real.exp ((n - l : ℕ) * c)) *
            Real.exp (lam * avg s₀ a b (n + 1) q + c) := by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg (mass_nonneg s₀ a ha _ _) (Real.exp_pos _).le)
          apply finite_hoeffding _ _ (reverse_nonneg s₀ a ha n q) (reverse_sum s₀ a hs n q) (by positivity)
          intro p r
          linarith [avg_span s₀ a b ha hs he hL hm hb n p r, (hb n p q).2, (hb n r q).1,
            mul_nonneg (sub_nonneg.mpr he) hL]
        _ = _ := by
          rw [mul_assoc, hcast]
          simp only [← Real.exp_add]
          congr 2
          change _ = lam * avg s₀ a b (n + 1) q + (((n - l : ℕ) : ℝ) + 1) * c
          ring


private def takePath {n m : ℕ} (h : m ≤ n) (d : Fin n → S) : Fin m → S :=
  fun j => d (Fin.castLE h j)

@[simp] private theorem prefix_snoc {n m : ℕ} (h : m ≤ n) (d : Fin n → S) (q : S) :
    takePath (Nat.le_succ_of_le h) (Fin.snoc d q) = takePath h d := by
  funext j
  exact Fin.snoc_castSucc _ _ (Fin.castLE h j)

private theorem sum_takePath (hs : ∀ n p, ∑ q, a n p q = 1)
    {n m : ℕ} (h : m ≤ n) (f : (Fin m → S) → ℝ) :
    (∑ d, weight s₀ a n d * f (takePath h d)) = ∑ d, weight s₀ a m d * f d := by
  induction n with
  | zero =>
    have hm : m = 0 := by omega
    subst m
    rfl
  | succ n ih =>
    by_cases hn : m ≤ n
    · rw [sum_snoc]
      simp only [pathFold_snoc]
      rw [Finset.sum_comm]
      convert ih hn using 1
      refine Finset.sum_congr rfl fun d _ => ?_
      have hp (r : S) : takePath h (Fin.snoc d r) = takePath hn d := prefix_snoc hn d r
      simp_rw [hp]
      change (∑ r, weight s₀ a n d * a n (lastState s₀ n d) r * f (takePath hn d)) = _
      simp_rw [show ∀ r : S, (weight s₀ a n d * a n (lastState s₀ n d) r) * f (takePath hn d) =
        (weight s₀ a n d * f (takePath hn d)) * a n (lastState s₀ n d) r from fun r => by ring]
      rw [← Finset.mul_sum, hs, mul_one]
    · have hm : m = n + 1 := by omega
      subst m
      rfl

private def prevAt {n : ℕ} (d : Fin n → S) (j : Fin n) : S :=
  if h : j.val = 0 then s₀ else d ⟨j.val - 1, by omega⟩

private theorem prevAt_snoc_castSucc {n : ℕ} (d : Fin n → S) (q : S) (j : Fin n) :
    prevAt s₀ (Fin.snoc d q) j.castSucc = prevAt s₀ d j := by
  unfold prevAt
  simp only [Fin.val_castSucc]
  split
  · rfl
  · exact Fin.snoc_castSucc _ _ ⟨j.val - 1, by omega⟩

private theorem prevAt_snoc_last {n : ℕ} (d : Fin n → S) (q : S) :
    prevAt s₀ (Fin.snoc d q) (Fin.last n) = lastState s₀ n d := by
  cases n with
  | zero => rfl
  | succ n =>
    simp only [prevAt, Fin.val_last, Nat.succ_ne_zero, dite_false, Nat.add_sub_cancel, lastState]
    exact Fin.snoc_castSucc _ _ (Fin.last n)

private theorem weight_prod (n : ℕ) (d : Fin n → S) :
    weight s₀ a n d = ∏ j : Fin n, a j.val (prevAt s₀ d j) (d j) := by
  induction n with
  | zero => simp [pathFold]
  | succ n ih =>
    rw [Fin.prod_univ_castSucc]
    have hprev (j : Fin n) : prevAt s₀ d j.castSucc = prevAt s₀ (Fin.init d) j := by
      simpa only [Fin.snoc_init_self] using prevAt_snoc_castSucc s₀ (Fin.init d) (d (Fin.last n)) j
    have hlast : prevAt s₀ d (Fin.last n) = lastState s₀ n (Fin.init d) := by
      simpa only [Fin.snoc_init_self] using prevAt_snoc_last s₀ (Fin.init d) (d (Fin.last n))
    simp only [hprev, hlast, Fin.val_castSucc, Fin.val_last]
    change weight s₀ a n (Fin.init d) * _ = _
    rw [ih (Fin.init d)]
    rfl

private theorem score_sum (n : ℕ) (d : Fin n → S) :
    score s₀ b n d = ∑ j : Fin n, b j.val (prevAt s₀ d j) (d j) := by
  induction n with
  | zero => simp [pathFold]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have hprev (j : Fin n) : prevAt s₀ d j.castSucc = prevAt s₀ (Fin.init d) j := by
      simpa only [Fin.snoc_init_self] using prevAt_snoc_castSucc s₀ (Fin.init d) (d (Fin.last n)) j
    have hlast : prevAt s₀ d (Fin.last n) = lastState s₀ n (Fin.init d) := by
      simpa only [Fin.snoc_init_self] using prevAt_snoc_last s₀ (Fin.init d) (d (Fin.last n))
    simp only [hprev, hlast, Fin.val_castSucc, Fin.val_last]
    change score s₀ b n (Fin.init d) + _ = _
    rw [ih (Fin.init d)]
    rfl

private theorem sum_reach {n : ℕ} (q : S) (G : S → Prop) [DecidablePred G] (f : (Fin n → S) → ℝ) :
    (∑ d : Fin (n + 1) → S,
      if lastState s₀ n (Fin.init d) = q ∧ G (lastState s₀ (n + 1) d) then
        weight s₀ a (n + 1) d * f (Fin.init d) else 0) =
      joint s₀ a n q f * ∑ r, if G r then a n q r else 0 := by
  rw [sum_snoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases hr : G r
  · simp only [pathFold_snoc, lastState_snoc, Fin.init_snoc, hr, and_true, if_true, joint, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => ?_
    split_ifs with hd
    · rw [hd]; ring
    · rw [zero_mul]
  · simp [hr]

private theorem finite_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace S] [MeasurableSingletonClass S]
    (D : Ω → S) (hD : Measurable D) (f : S → ℝ) :
    (∫ ω, f (D ω) ∂P) = ∑ d, P.real (D ⁻¹' {d}) * f d := by
  haveI : IsProbabilityMeasure (Measure.map D P) := Measure.isProbabilityMeasure_map hD.aemeasurable
  have hin : Integrable f (Measure.map D P) := Integrable.of_finite
  rw [← integral_map hD.aemeasurable hin.aestronglyMeasurable, integral_fintype hin]
  simp only [Measure.real, Measure.map_apply hD (measurableSet_singleton _), smul_eq_mul]

private theorem finite_cond_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace S] [MeasurableSingletonClass S]
    (D : Ω → S) (hD : Measurable D) (E : S → Prop) [DecidablePred E] (f : S → ℝ) :
    (∫ ω, f (D ω) ∂(ProbabilityTheory.cond P {ω | E (D ω)})) =
      (∑ d, if E d then P.real (D ⁻¹' {d}) * f d else 0) /
        (∑ d, if E d then P.real (D ⁻¹' {d}) else 0) := by
  have hE : MeasurableSet {ω | E (D ω)} :=
    (MeasurableSet.of_discrete (s := {d | E d})).preimage hD
  have hind (g : S → ℝ) :
      ∫ ω, {ω | E (D ω)}.indicator (fun ω => g (D ω)) ω ∂P =
        ∑ d, if E d then P.real (D ⁻¹' {d}) * g d else 0 := by
    have hfun : {ω | E (D ω)}.indicator (fun ω => g (D ω)) = fun ω => if E (D ω) then g (D ω) else 0 := by
      funext ω
      simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    rw [hfun, finite_integral D hD (fun d => if E d then g d else 0)]
    exact Finset.sum_congr rfl fun d _ => by split_ifs <;> simp
  have hden : (∑ d, if E d then P.real (D ⁻¹' {d}) else 0) = P.real {ω | E (D ω)} := by
    have hh := integral_indicator_one (μ := P) hE
    change (∫ ω, {ω | E (D ω)}.indicator (fun _ => (1 : ℝ)) ω ∂P) = _ at hh
    rw [hind (fun _ => 1)] at hh
    simpa only [mul_one] using hh
  rw [ProbabilityTheory.cond, integral_smul_measure, ← integral_indicator hE, hind, hden]
  simp [Measure.real, ENNReal.toReal_inv, div_eq_mul_inv, mul_comm]


section Application

variable {R J : Type*} [Fintype J] {K T : ℕ} (I : Instance R J K T)
  {γ : ℝ} {x : Fin K → J → Fin T → Fin T → ℝ} (i : R)

private def kernel (k : Fin K) (n : ℕ) : Fin T → Fin T → ℝ :=
  if h : n < K then I.chain.trans ⟨n, h⟩ else I.chain.trans k

private def stageLoad (n : ℕ) (p q : Fin T) : ℝ :=
  if h : n < K then ∑ s ∈ Finset.Iic q, I.meanN γ x i ⟨n, h⟩ s p else 0

private def pathLoad (m : ℕ) (d : Fin K → Fin T) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin K => j.val < m), ∑ s, ∑ p,
    if I.chain.reach j s p d then I.meanN γ x i j s p else 0

private theorem pathLoad_score {m : ℕ} (hm : m ≤ K) (d : Fin K → Fin T) :
    pathLoad I (γ := γ) (x := x) i m d =
      score I.chain.D0 (stageLoad I (γ := γ) (x := x) i) m (takePath hm d) := by
  rw [score_sum]
  unfold pathLoad
  refine Finset.sum_bij' (fun j hj => (⟨j.val, (Finset.mem_filter.mp hj).2⟩ : Fin m))
    (fun j _ => Fin.castLE hm j) ?_ ?_ ?_ ?_ ?_
  · simp
  · simp
  · intro j _; exact Fin.ext rfl
  · intro j _; exact Fin.ext rfl
  · intro j hj
    simp only [stageLoad, dif_pos j.isLt]
    change (∑ s, ∑ p, if I.chain.reach j s p d then I.meanN γ x i j s p else 0) =
      ∑ s ∈ Finset.Iic (d j), I.meanN γ x i j s (I.chain.prev d j)
    rw [show Finset.Iic (d j) = Finset.univ.filter (fun s => s ≤ d j) by ext; simp, Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_eq_single (I.chain.prev d j)]
    · simp [DemandChain.reach]
    · intro p _ hp
      simp [DemandChain.reach, Ne.symm hp]
    · simp

private theorem weight_eq_pathProb (k : Fin K) (d : Fin K → Fin T) :
    weight I.chain.D0 (kernel I k) K d = I.chain.pathProb d := by
  rw [weight_prod, DemandChain.pathProb]
  exact Finset.prod_congr rfl fun j _ => by simp only [kernel, dif_pos j.isLt]; rfl

private theorem meanN_bounds (hx : I.Feasible x) (hg : γ ∈ Set.Icc (0 : ℝ) 1)
    (k : Fin K) (t q : Fin T) : I.meanN γ x i k t q ∈ Set.Icc (0 : ℝ) 1 := by
  have ha (j : J) : (I.a i j : ℝ) ≤ 1 := by
    unfold Instance.a
    split <;> norm_num
  refine ⟨Finset.sum_nonneg (fun j _ => mul_nonneg (by positivity) (mul_nonneg hg.1 (hx.nonneg _ _ _ _))), ?_⟩
  rw [Instance.meanN, ← I.lam_sum k t]
  apply Finset.sum_le_sum
  intro j _
  calc
    _ ≤ 1 * (1 * x k j t q) :=
      mul_le_mul (ha j) (mul_le_mul_of_nonneg_right hg.2 (hx.nonneg _ _ _ _))
        (mul_nonneg hg.1 (hx.nonneg _ _ _ _)) zero_le_one
    _ ≤ _ := by simpa using hx.le_lam k j t q

private theorem stageLoad_bounds (hx : I.Feasible x) (hg : γ ∈ Set.Icc (0 : ℝ) 1)
    (n : ℕ) (p q : Fin T) : stageLoad I (γ := γ) (x := x) i n p q ∈ Set.Icc 0 (T : ℝ) := by
  unfold stageLoad
  split
  · rename_i hn
    refine ⟨Finset.sum_nonneg (fun s _ => (meanN_bounds I i hx hg ⟨n, hn⟩ s p).1), ?_⟩
    calc
      _ ≤ ∑ s ∈ (Finset.univ : Finset (Fin T)), I.meanN γ x i ⟨n, hn⟩ s p :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun s _ _ => (meanN_bounds I i hx hg ⟨n, hn⟩ s p).1)
      _ ≤ ∑ _ : Fin T, (1 : ℝ) := Finset.sum_le_sum fun s _ => (meanN_bounds I i hx hg ⟨n, hn⟩ s p).2
      _ = _ := by simp
  · exact ⟨le_rfl, by positivity⟩

private theorem capacity_cond (hx : I.Feasible x) (hg : 0 ≤ γ) (k : Fin K) (t q : Fin T) :
    (∑ d, if I.chain.reach k t q d then I.chain.pathProb d * pathLoad I (γ := γ) (x := x) i k.val d else 0) /
          I.chain.prob (I.chain.reach k t q) + ∑ s ∈ Finset.Iic t, I.meanN γ x i k s q ≤ γ * I.c i := by
  unfold pathLoad
  have hterm (d : Fin K → Fin T) :
      (if I.chain.reach k t q d then I.chain.pathProb d *
        (∑ j ∈ Finset.univ.filter (fun j : Fin K => j.val < k.val), ∑ s, ∑ p,
          if I.chain.reach j s p d then I.meanN γ x i j s p else 0) else 0) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin K => j.val < k.val), ∑ s : Fin T, ∑ p : Fin T,
        (if I.chain.reach j s p d ∧ I.chain.reach k t q d then I.chain.pathProb d else 0) *
          I.meanN γ x i j s p := by
    by_cases hd : I.chain.reach k t q d
    · simp only [hd, if_true, and_true, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun s _ =>
        Finset.sum_congr rfl fun p _ => ?_
      split_ifs <;> simp
    · simp [hd]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := Finset.univ (α := Fin K → Fin T)), ← Finset.sum_mul,
    Finset.sum_div, mul_div_right_comm]
  have hp (j : Fin K) (s p : Fin T) :
      (∑ d, if I.chain.reach j s p d ∧ I.chain.reach k t q d then I.chain.pathProb d else 0) /
        I.chain.prob (I.chain.reach k t q) = I.chain.condProb (I.chain.reach j s p) (I.chain.reach k t q) := by
    unfold DemandChain.condProb DemandChain.prob
    congr 1
    exact Finset.sum_congr rfl fun d _ => by split_ifs <;> rfl
  simp_rw [hp]
  have hprod (j : Fin K) (s p : Fin T) :
      I.chain.condProb (I.chain.reach j s p) (I.chain.reach k t q) * I.meanN γ x i j s p =
        γ * ∑ e, (I.a i e : ℝ) * I.chain.condProb (I.chain.reach j s p) (I.chain.reach k t q) * x j e s p := by
    simp only [Instance.meanN, Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => by ring
  have hcurrent (s : Fin T) : I.meanN γ x i k s q = γ * ∑ e, (I.a i e : ℝ) * x k e s q := by
    simp only [Instance.meanN, Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => by ring
  simp_rw [hprod, hcurrent, ← Finset.mul_sum, ← mul_add]
  exact mul_le_mul_of_nonneg_left (hx.capacity i k t q) hg


private theorem kernel_nonneg (k : Fin K) (n : ℕ) (p q : Fin T) : 0 ≤ kernel I k n p q := by
  unfold kernel
  split <;> exact I.chain.trans_nonneg _ _ _

private theorem kernel_sum (k : Fin K) (n : ℕ) (p : Fin T) : ∑ q, kernel I k n p q = 1 := by
  unfold kernel
  by_cases hn : n < K <;> simp [hn, I.chain.trans_sum]

private theorem kernel_minorized (k : Fin K) {ε : ℝ} (hmin : I.chain.Minorized ε)
    (hk : k.val ≠ 0) (n : ℕ) (hn : n ≠ 0) (p q : Fin T) : ε ≤ kernel I k n p q := by
  unfold kernel
  split
  · exact hmin _ hn p q
  · exact hmin _ hk p q

private theorem weight_nonneg (ha : ∀ n p q, 0 ≤ a n p q) (n : ℕ) (d : Fin n → S) :
    0 ≤ weight s₀ a n d := by
  rw [weight_prod]
  exact Finset.prod_nonneg fun j _ => ha _ _ _

private theorem taken_sum (hs : ∀ n p, ∑ q, a n p q = 1) {n m : ℕ} (h : m ≤ n)
    (E : (Fin m → S) → Prop) [DecidablePred E] (f : (Fin m → S) → ℝ) :
    (∑ d, if E (takePath h d) then weight s₀ a n d * f (takePath h d) else 0) =
      ∑ d, if E d then weight s₀ a m d * f d else 0 := by
  convert sum_takePath s₀ a hs h (fun d => if E d then f d else 0) using 1 <;>
    exact Finset.sum_congr rfl (fun d _ => by split_ifs <;> simp)

private theorem prev_takePath (k : Fin K) (d : Fin K → Fin T) :
    I.chain.prev d k = lastState I.chain.D0 k.val (takePath k.isLt.le d) := by
  rcases k with ⟨_ | n, hk⟩ <;> rfl

private theorem reach_takePath (k : Fin K) (t q : Fin T) (d : Fin K → Fin T) :
    I.chain.reach k t q d ↔
      lastState I.chain.D0 k.val (Fin.init (takePath k.isLt d)) = q ∧
        t ≤ lastState I.chain.D0 (k.val + 1) (takePath k.isLt d) := by
  rw [DemandChain.reach, and_comm, prev_takePath]
  rfl

/-- The reachability factor cancels from the conditional mean of the past score. -/
private theorem capacity_avg (hx : I.Feasible x) (hg : 0 ≤ γ) (k : Fin K) (t q : Fin T)
    {ε : ℝ} (hε : 0 < ε) (hmin : I.chain.Minorized ε) (hk : k.val ≠ 0)
    (hpos : 0 < mass I.chain.D0 (kernel I k) k.val q) :
    avg I.chain.D0 (kernel I k) (stageLoad I (γ := γ) (x := x) i) k.val q +
      ∑ s ∈ Finset.Iic t, I.meanN γ x i k s q ≤ γ * I.c i := by
  let a := kernel I k
  let b := stageLoad I (γ := γ) (x := x) i
  let tail := ∑ r : Fin T, if t ≤ r then a k.val q r else 0
  have htail : 0 < tail := by
    have hle : a k.val q t ≤ tail := by
      simpa only [if_pos le_rfl] using Finset.single_le_sum
        (f := fun r => if t ≤ r then a k.val q r else 0)
        (fun r _ => by split <;> first | exact kernel_nonneg I k _ _ _ | exact le_rfl) (Finset.mem_univ t)
    exact hε.trans_le ((kernel_minorized I k hmin hk _ hk _ _).trans hle)
  have hf (d : Fin K → Fin T) : pathLoad I (γ := γ) (x := x) i k.val d =
      score I.chain.D0 b k.val (Fin.init (takePath k.isLt d)) := pathLoad_score I i k.isLt.le d
  have hsum (f : (Fin k.val → Fin T) → ℝ) :
      (∑ d, if I.chain.reach k t q d then I.chain.pathProb d * f (Fin.init (takePath k.isLt d)) else 0) =
        joint I.chain.D0 a k.val q f * tail := by
    simp_rw [reach_takePath, ← weight_eq_pathProb I k]
    have hred := taken_sum I.chain.D0 a (kernel_sum I k) k.isLt
      (fun d => lastState I.chain.D0 k.val (Fin.init d) = q ∧ t ≤ lastState I.chain.D0 (k.val + 1) d)
      (f ∘ Fin.init)
    refine Eq.trans (Finset.sum_congr rfl fun d _ => ?_) (hred.trans ?_)
    · split_ifs <;> rfl
    · refine Eq.trans (Finset.sum_congr rfl fun d _ => ?_) (sum_reach I.chain.D0 a q (fun r => t ≤ r) f)
      split_ifs <;> rfl
  have hm := hsum (score I.chain.D0 b k.val)
  have hd := hsum (fun _ => 1)
  simp only [← hf] at hm
  rw [joint_score I.chain.D0 a b (kernel_nonneg I k)] at hm
  simp only [mul_one, joint_const] at hd
  have hc := capacity_cond I i hx hg k t q
  rw [DemandChain.prob, hm, hd] at hc
  rw [show mass I.chain.D0 a k.val q * avg I.chain.D0 a b k.val q * tail /
      (mass I.chain.D0 a k.val q * tail) = avg I.chain.D0 a b k.val q by
    apply (div_eq_iff (mul_ne_zero hpos.ne' htail.ne')).2
    ring] at hc
  exact hc

variable [MeasurableSpace J] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  (run : PolicyRun I γ x P)

private theorem integral_run (k : Fin K) (E : (Fin K → Fin T) → Prop) [DecidablePred E] (f : (Fin K → Fin T) → ℝ) :
    (∫ ω, f (fun j => run.D j ω) ∂(ProbabilityTheory.cond P {ω | E (fun j => run.D j ω)})) =
      (∑ d, if E d then weight I.chain.D0 (kernel I k) K d * f d else 0) /
        (∑ d, if E d then weight I.chain.D0 (kernel I k) K d else 0) := by
  rw [finite_cond_integral (fun ω j => run.D j ω) (measurable_pi_lambda _ run.measurable_D) E f]
  have hreal (d : Fin K → Fin T) : P.real ((fun ω j => run.D j ω) ⁻¹' {d}) =
      weight I.chain.D0 (kernel I k) K d := by
    rw [weight_eq_pathProb]
    convert run.law_D d using 2
    ext ω
    exact ⟨fun h j => congrFun (show (fun j => run.D j ω) = d from h) j, fun h => funext h⟩
  simp only [hreal]

private def cellValue (k : Fin K) (l : ℕ) (e : Fin K → Fin T) : ℝ :=
  (∑ d, if agrees (max 1 l) (takePath k.isLt.le d) (takePath k.isLt.le e) then
    weight I.chain.D0 (kernel I k) K d * pathLoad I (γ := γ) (x := x) i k.val d else 0) /
  (∑ d, if agrees (max 1 l) (takePath k.isLt.le d) (takePath k.isLt.le e) then
    weight I.chain.D0 (kernel I k) K d else 0)

private theorem M_eq_cell (k : Fin K) (l : ℕ) (ω : Ω) :
    run.M i k.val l ω = cellValue I (γ := γ) (x := x) i k l (fun j => run.D j ω) := by
  have hp (d e : Fin K → Fin T) :
      (∀ j : Fin K, l ≤ j.val + 1 → j.val + 1 ≤ k.val → d j = e j) ↔
        agrees (max 1 l) (takePath k.isLt.le d) (takePath k.isLt.le e) := by
    constructor
    · intro h j hj
      exact h (Fin.castLE k.isLt.le j) (by simp at *; omega) (show j.val + 1 ≤ k.val from j.isLt)
    · intro h j hj hk
      exact h ⟨j.val, by omega⟩ (by simp; omega)
  have hv (ω' : Ω) : run.V i k.val ω' = pathLoad I (γ := γ) (x := x) i k.val (fun j => run.D j ω') := rfl
  simp_rw [PolicyRun.M, hv, hp]
  exact integral_run I run k (fun d => agrees (max 1 l) (takePath k.isLt.le d)
    (takePath k.isLt.le (fun j => run.D j ω))) (pathLoad I i k.val)

private theorem cell_eq_projected (k : Fin K) (l : ℕ) (hl : max 1 l ≤ k.val)
    (e : Fin K → Fin T) (he : weight I.chain.D0 (kernel I k) K e ≠ 0) :
    cellValue I (γ := γ) (x := x) i k l e =
      projected I.chain.D0 (kernel I k) (stageLoad I (γ := γ) (x := x) i) (max 1 l) k.val
        (takePath k.isLt.le e) := by
  let a := kernel I k
  let b := stageLoad I (γ := γ) (x := x) i
  let E (d : Fin k.val → Fin T) := agrees (max 1 l) d (takePath k.isLt.le e)
  have hden : (∑ d : Fin K → Fin T, if E (takePath k.isLt.le d) then weight I.chain.D0 a K d else 0) ≠ 0 := by
    have hle := Finset.single_le_sum (s := Finset.univ)
      (f := fun d : Fin K → Fin T => if E (takePath k.isLt.le d) then weight I.chain.D0 a K d else 0)
      (fun d _ => by split_ifs; exacts [weight_nonneg _ _ (kernel_nonneg I k) K d, le_rfl]) (Finset.mem_univ e)
    have he' : E (takePath k.isLt.le e) := fun _ _ => rfl
    rw [if_pos he'] at hle
    have hw := weight_nonneg I.chain.D0 a (kernel_nonneg I k) K e
    exact (lt_of_lt_of_le (lt_of_le_of_ne hw he.symm) hle).ne'
  have hsum (f : (Fin k.val → Fin T) → ℝ) :=
    taken_sum I.chain.D0 a (kernel_sum I k) k.isLt.le E f
  have hsum1 := hsum (fun _ => 1)
  simp only [mul_one] at hsum1
  change (∑ d, if E (takePath k.isLt.le d) then weight I.chain.D0 a K d * pathLoad I (γ := γ) (x := x) i k.val d else 0) /
    (∑ d, if E (takePath k.isLt.le d) then weight I.chain.D0 a K d else 0) = _
  simp_rw [pathLoad_score I i k.isLt.le]
  rw [hsum, hsum1]
  rw [hsum1] at hden
  change _ / _ = projected I.chain.D0 a b _ _ _
  rw [cell_moment I.chain.D0 a b (kernel_nonneg I k) (by omega : 1 ≤ max 1 l) hl]
  exact (div_eq_iff hden).2 (mul_comm _ _)

end Application
end
end Lemma52
end CalendarDependentRM

open CalendarDependentRM CalendarDependentRM.Lemma52 in
theorem solution {R J : Type*} [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J]
    {K T : ℕ} {I : Instance R J K T} {ε : ℝ} (hε : 0 < ε) (hmin : I.chain.Minorized ε) {γ : ℝ}
    {x : Fin K → J → Fin T → Fin T → ℝ} (hx : I.Feasible x)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (run : PolicyRun I γ x P) (k : Fin K) (i : R) (ℓ : ℕ) (hℓ : ℓ ≤ (k : ℕ)) (t q : Fin T)
    {lamb : ℝ} (hl : 0 ≤ lamb) :
    ∫ ω, Real.exp (lamb * (run.M i (k : ℕ) ℓ ω + ∑ s ∈ Finset.Iic t, I.meanN γ x i k s q))
        ∂(ProbabilityTheory.cond P {ω | run.Dprev k ω = q}) ≤
      Real.exp ((2 / ε ^ 6) * (((k : ℕ) : ℝ) - (ℓ : ℝ)) * lamb ^ 2 + γ * (I.c i : ℝ) * lamb) := by
  classical
  let C := ∑ s ∈ Finset.Iic t, I.meanN γ x i k s q
  change (∫ ω, Real.exp (lamb * (run.M i k.val ℓ ω + C))
    ∂(ProbabilityTheory.cond P {ω | run.Dprev k ω = q})) ≤ _
  by_cases hk : k.val = 0
  · have hℓ₀ : ℓ = 0 := by omega
    have hm (ω : Ω) : run.M i 0 0 ω = 0 := by simp [PolicyRun.M, PolicyRun.V]
    have hc := capacity_cond I i hx run.gamma_mem.1 k t q
    simp [hk, pathLoad] at hc
    have hc' : C ≤ γ * (I.c i : ℝ) := hc
    simp only [hk, hℓ₀, hm, zero_add, Nat.cast_zero, sub_zero, mul_zero, zero_mul]
    by_cases hnull : P {ω | run.Dprev k ω = q} = 0
    · rw [cond_eq_zero_of_meas_eq_zero hnull, integral_zero_measure]
      positivity
    · haveI := cond_isProbabilityMeasure hnull
      rw [integral_const]
      simp only [probReal_univ, one_smul]
      apply Real.exp_le_exp.mpr
      simpa [C, mul_comm] using mul_le_mul_of_nonneg_left hc' hl
  · let a := kernel I k
    let b := stageLoad I (γ := γ) (x := x) i
    let A := I.chain.D0
    let l := max 1 ℓ
    have hln : l ≤ k.val := by dsimp [l]; omega
    have hlo : 1 ≤ l := le_max_left _ _
    letI : Nonempty (Fin T) := ⟨q⟩
    have ha := kernel_nonneg I k
    have hs := kernel_sum I k
    have hminor := kernel_minorized I k hmin hk
    have hT : (T : ℝ) * ε ≤ 1 := by
      rw [← I.chain.trans_sum k q]
      simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin T)))
        (fun p _ => hmin k hk q p)
    have he : ε ≤ 1 := by
      have hle : ε ≤ I.chain.trans k q q := hmin k hk q q
      refine hle.trans ?_
      rw [← I.chain.trans_sum k q]
      exact Finset.single_le_sum (fun p _ => I.chain.trans_nonneg k q p) (Finset.mem_univ q)
    let L := 1 / ε ^ 3
    have hL : 0 ≤ L := by dsimp [L]; positivity
    have hTL : (T : ℝ) ≤ ε * L := by
      have h1 : (T : ℝ) ≤ 1 / ε := (le_div_iff₀ hε).2 hT
      apply h1.trans
      have he' : ε ^ 2 ≤ ε := by nlinarith [mul_nonneg hε.le (sub_nonneg.mpr he)]
      rw [show ε * L = 1 / ε ^ 2 by dsimp [L]; field_simp]
      exact one_div_le_one_div_of_le (by positivity) he'
    have hb (n : ℕ) (p r : Fin T) : b n p r ∈ Set.Icc 0 (ε * L) :=
      ⟨(stageLoad_bounds I i hx run.gamma_mem n p r).1,
        (stageLoad_bounds I i hx run.gamma_mem n p r).2.trans hTL⟩
    let f (d : Fin k.val → Fin T) := Real.exp (lamb * projected A a b l k.val d)
    have hbridge (g : (Fin k.val → Fin T) → ℝ) :
        (∑ d : Fin K → Fin T, if I.chain.prev d k = q then weight A a K d * g (takePath k.isLt.le d) else 0) =
          joint A a k.val q g := by
      simp_rw [prev_takePath]
      have hred := taken_sum A a hs k.isLt.le (fun d => lastState A k.val d = q) g
      refine Eq.trans (Finset.sum_congr rfl fun d _ => ?_) (hred.trans ?_)
      · split_ifs <;> rfl
      · unfold joint
        exact Finset.sum_congr rfl fun d _ => by split_ifs <;> rfl
    have hden := hbridge (fun _ => 1)
    simp only [mul_one, joint_const] at hden
    have hnum : (∑ d : Fin K → Fin T, if I.chain.prev d k = q then weight A a K d *
        Real.exp (lamb * (cellValue I (γ := γ) (x := x) i k ℓ d + C)) else 0) =
        joint A a k.val q f * Real.exp (lamb * C) := by
      rw [← hbridge f, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d _ => ?_
      split_ifs
      · by_cases hw : weight A a K d = 0
        · simp [hw]
        · rw [cell_eq_projected I i k ℓ hln d hw, mul_add lamb, Real.exp_add]
          exact (mul_assoc _ _ _).symm
      · simp
    simp_rw [M_eq_cell I i run k ℓ, PolicyRun.Dprev]
    rw [integral_run I run k (fun d => I.chain.prev d k = q)
      (fun d => Real.exp (lamb * (cellValue I (γ := γ) (x := x) i k ℓ d + C)))]
    rw [hnum, hden]
    by_cases hnull : mass A a k.val q = 0
    · rw [hnull, div_zero]
      positivity
    · have hpos : 0 < mass A a k.val q := lt_of_le_of_ne (mass_nonneg A a ha _ _) (Ne.symm hnull)
      have hmg := joint_mgf A a b ha hs he hL hminor hb hlo lamb hln q
      have hc := capacity_avg I i hx run.gamma_mem.1 k t q hε hmin hk hpos
      change avg A a b k.val q + C ≤ γ * I.c i at hc
      let c := (2 * L) ^ 2 * lamb ^ 2 / 2
      have hcoef : c = (2 / ε ^ 6) * lamb ^ 2 := by
        dsimp [c, L]
        field_simp
      have hdiff : ((k.val - l : ℕ) : ℝ) ≤ (k.val : ℝ) - (ℓ : ℝ) := by
        rw [Nat.cast_sub hln]
        have hh : (ℓ : ℝ) ≤ (l : ℝ) := by exact_mod_cast le_max_right 1 ℓ
        linarith
      calc
        _ ≤ (mass A a k.val q * Real.exp (lamb * avg A a b k.val q + (k.val - l : ℕ) * c)) *
            Real.exp (lamb * C) / mass A a k.val q :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hmg (Real.exp_pos _).le) hpos.le
        _ = Real.exp (lamb * avg A a b k.val q + (k.val - l : ℕ) * c + lamb * C) := by
          rw [mul_assoc, ← Real.exp_add]
          exact mul_div_cancel_left₀ _ hpos.ne'
        _ ≤ _ := by
          apply Real.exp_le_exp.mpr
          have hexp := mul_le_mul_of_nonneg_right hdiff (show 0 ≤ c by dsimp [c]; positivity)
          have hmean := mul_le_mul_of_nonneg_left hc hl
          rw [hcoef] at hexp ⊢
          linarith

