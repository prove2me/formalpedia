-- Prove2me | solution 1 for RegretMatching.Main.step_M1
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:35:42.316241+00:00
-- url     : https://prove2.me/submissions/397d35c3-4396-4b75-b39d-43dd0c064882

import Mathlib
import Definitions.hex_59.hex_e8.Def_RegretMatching_Main_Setting

open MeasureTheory ProbabilityTheory Filter Topology

namespace RegretMatching.Main

open Finset

private theorem rm_path_scalar (a b T V : ℝ) (ha : |a| ≤ T) (hb : |b| ≤ V) :
    |(max (a + b) 0) ^ 2 - (max a 0) ^ 2| ≤ V * (2 * T + V) ∧
    (max (a + b) 0) ^ 2 ≤ (max a 0) ^ 2 + 2 * max a 0 * b + V ^ 2 := by
  have hd : |max (a + b) 0 - max a 0| ≤ V := by
    simpa only [add_sub_cancel_left] using (abs_max_sub_max_le_abs (a + b) a 0).trans
      (show |a + b - a| ≤ V by simpa using hb)
  have hT := (abs_nonneg a).trans ha
  have hV := (abs_nonneg b).trans hb
  have hx : max a 0 ≤ T := max_le ((le_abs_self a).trans ha) hT
  have hy : max (a + b) 0 ≤ T + V := max_le
    (add_le_add ((le_abs_self a).trans ha) ((le_abs_self b).trans hb)) (add_nonneg hT hV)
  constructor
  · rw [show (max (a + b) 0) ^ 2 - (max a 0) ^ 2 =
        (max (a + b) 0 - max a 0) * (max (a + b) 0 + max a 0) by ring,
        abs_mul, abs_of_nonneg (add_nonneg (le_max_right (a+b) 0) (le_max_right a 0))]
    exact mul_le_mul hd (by linarith : max (a + b) 0 + max a 0 ≤ 2 * T + V)
      (add_nonneg (le_max_right _ _) (le_max_right _ _)) hV
  · have hs : (max (a + b) 0) ^ 2 ≤ (max a 0 + b) ^ 2 := by
      rcases le_total (a + b) 0 with hab | hab
      · simpa [max_eq_right hab] using sq_nonneg (max a 0 + b)
      · rw [max_eq_left hab]
        have h : a + b ≤ max a 0 + b := add_le_add (le_max_left a 0) le_rfl
        exact sq_le_sq' (by linarith) h
    have hb2 := sq_le_sq' (abs_le.mp hb).1 (abs_le.mp hb).2
    nlinarith only [hs, hb2]

private theorem rm_path
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {S : ι → Type} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] [∀ i, Nonempty (S i)]
    (u : ι → (∀ i, S i) → ℝ) (M : ι → ℝ) (hM : ∀ i s, |u i s| ≤ M i)
    (i : ι) :
    ∃ C : ℝ,
      (∀ (t v : ℕ), 1 ≤ t → 1 ≤ v → ∀ h : Fin (t + v) → (∀ i, S i),
        |((t + v : ℕ) : ℝ) ^ 2 * rho u i h
            - (t : ℝ) ^ 2 * rho u i (fun τ : Fin t => h (Fin.castAdd v τ))|
          ≤ C * ((t : ℝ) * v + (v : ℝ) ^ 2)) ∧
      (∀ (t v : ℕ), 1 ≤ t → 1 ≤ v → ∀ x : ℕ → (∀ i, S i),
        ((t + v : ℕ) : ℝ) ^ 2 * rho u i (fun τ : Fin (t + v) => x τ)
          ≤ (t : ℝ) ^ 2 * rho u i (fun τ : Fin t => x τ)
            + 2 * t * ∑ w ∈ Finset.Icc 1 v, ∑ p ∈ (Finset.univ : Finset (S i)).offDiag,
                regretR u (fun τ : Fin t => x τ) i p.1 p.2 * regretA u i (x (t + w - 1)) p.1 p.2
            + C * (v : ℝ) ^ 2) := by
  classical
  let D := (univ : Finset (S i)).offDiag
  let B := 2 * M i
  let K := 2 * B ^ 2
  let H (x : ℕ → (∀ j, S j)) (n : ℕ) : Fin n → (∀ j, S j) := fun τ => x τ
  have hB : 0 ≤ B := by
    let s : ∀ j, S j := fun j => Classical.choice (inferInstance : Nonempty (S j))
    exact mul_nonneg (by norm_num) ((abs_nonneg _).trans (hM i s))
  have hA (s : ∀ j, S j) (p : S i × S i) : |regretA u i s p.1 p.2| ≤ B := by
    unfold regretA
    split_ifs
    · have h₁ := abs_le.mp (hM i (Function.update s i p.2))
      have h₂ := abs_le.mp (hM i s)
      dsimp [B]
      exact abs_le.mpr ⟨by linarith [h₁.1, h₂.2], by linarith [h₁.2, h₂.1]⟩
    · simpa using hB
  have block (t v : ℕ) (ht : 1 ≤ t) (x : ℕ → (∀ j, S j)) :
      |((t + v : ℕ) : ℝ) ^ 2 * rho u i (H x (t + v)) - (t : ℝ) ^ 2 * rho u i (H x t)|
        ≤ (D.card : ℝ) * K * ((t : ℝ) * v + (v : ℝ) ^ 2) ∧
      ((t + v : ℕ) : ℝ) ^ 2 * rho u i (H x (t + v)) ≤ (t : ℝ) ^ 2 * rho u i (H x t) +
        2 * t * ∑ w ∈ Icc 1 v, ∑ p ∈ D,
          regretR u (H x t) i p.1 p.2 * regretA u i (x (t + w - 1)) p.1 p.2 +
        (D.card : ℝ) * K * (v : ℝ) ^ 2 := by
    let f (p : S i × S i) (m : ℕ) := regretA u i (x m) p.1 p.2
    let a (n : ℕ) (p : S i × S i) := ∑ m ∈ range n, f p m
    let b (p : S i × S i) := ∑ w ∈ Icc 1 v, f p (t + w - 1)
    have splitSum (p : S i × S i) : a (t + v) p = a t p + b p := by
      dsimp only [a, b]
      rw [sum_range_add, ← Ico_add_one_right_eq_Icc 1 v, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
      congr 1
      apply sum_congr rfl
      intro m _
      rw [show t + (1 + m) - 1 = t + m by omega]
    have scale (n : ℕ) (hn : 1 ≤ n) (p : S i × S i) :
        (n : ℝ) * regretR u (H x n) i p.1 p.2 = max (a n p) 0 := by
      have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
      rw [regretR, mul_max_of_nonneg _ _ (Nat.cast_nonneg n), mul_zero, regretD,
        ← mul_assoc, show (n : ℝ) * (1 / (n : ℝ)) = 1 by field_simp, one_mul, sum_filter]
      exact congrArg (fun z : ℝ => max z 0) (Fin.sum_univ_eq_sum_range (f p) n)
    have energy (n : ℕ) (hn : 1 ≤ n) :
        (n : ℝ) ^ 2 * rho u i (H x n) = ∑ p ∈ D, (max (a n p) 0) ^ 2 := by
      unfold rho
      rw [mul_sum]
      apply sum_congr rfl
      intro p _
      rw [← scale n hn p, mul_pow]
    have bounds (p : S i × S i) := rm_path_scalar (a t p) (b p) ((t : ℝ) * B) ((v : ℝ) * B)
    have ha (p : S i × S i) : |a t p| ≤ (t : ℝ) * B := calc
      _ ≤ ∑ m ∈ range t, |f p m| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _m ∈ range t, B := sum_le_sum fun m _ => hA (x m) p
      _ = _ := by simp [nsmul_eq_mul]
    have hb (p : S i × S i) : |b p| ≤ (v : ℝ) * B := calc
      _ ≤ ∑ w ∈ Icc 1 v, |f p (t + w - 1)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _w ∈ Icc 1 v, B := sum_le_sum fun w _ => hA (x (t + w - 1)) p
      _ = _ := by simp [nsmul_eq_mul]
    have htv : 1 ≤ t + v := by omega
    constructor
    · rw [energy _ htv, energy _ ht, ← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ _p ∈ D, K * ((t : ℝ) * v + (v : ℝ) ^ 2) := by
          apply sum_le_sum
          intro p _
          rw [splitSum]
          refine ((bounds p (ha p) (hb p)).1).trans ?_
          dsimp only [K]
          nlinarith only [sq_nonneg ((v : ℝ) * B)]
        _ = _ := by simp [nsmul_eq_mul, mul_assoc]
    · have cross (p : S i × S i) : 2 * max (a t p) 0 * b p =
          ∑ w ∈ Icc 1 v, 2 * t * (regretR u (H x t) i p.1 p.2 * f p (t + w - 1)) := by
        rw [← scale t ht p]
        dsimp only [b]
        rw [mul_sum]
        apply sum_congr rfl
        intro w _
        ring
      rw [energy _ htv, energy _ ht]
      calc
        _ ≤ ∑ p ∈ D, ((max (a t p) 0) ^ 2 + 2 * max (a t p) 0 * b p +
            K * (v : ℝ) ^ 2) := by
          apply sum_le_sum
          intro p _
          rw [splitSum]
          refine ((bounds p (ha p) (hb p)).2).trans ?_
          dsimp only [K]
          nlinarith only [sq_nonneg ((v : ℝ) * B)]
        _ = _ := by
          rw [sum_add_distrib, sum_add_distrib]
          simp_rw [cross]
          rw [sum_comm (s := D) (t := Icc 1 v)]
          simp only [sum_const, nsmul_eq_mul, mul_sum, mul_assoc, f]
  refine ⟨(D.card : ℝ) * K, ?_, fun t v ht _ x => (block t v ht x).2⟩
  intro t v ht _ h
  let x (m : ℕ) := if hm : m < t + v then h ⟨m, hm⟩ else h ⟨0, by omega⟩
  have hfull : H x (t + v) = h := by
    funext τ
    simp [H, x, τ.isLt]
  have hpre : H x t = fun τ : Fin t => h (Fin.castAdd v τ) := by
    funext τ
    have hm : τ.val < t + v := by omega
    simp [H, x, hm, Fin.castAdd] <;> rfl
  simpa only [hfull, hpre] using (block t v ht x).1

end RegretMatching.Main

namespace RegretMatching.Main

theorem _root_.solution
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {S : ι → Type} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] [∀ i, Nonempty (S i)]
    (u : ι → (∀ i, S i) → ℝ) (M : ι → ℝ) (hM : ∀ i s, |u i s| ≤ M i)
    (μ : ℝ) (hμ : ∀ i, 2 * M i * ((Fintype.card (S i) : ℝ) - 1) < μ)
    (i : ι) :
    ∃ C : ℝ,
      (∀ (t v : ℕ), 1 ≤ t → 1 ≤ v → ∀ h : Fin (t + v) → (∀ i, S i),
        |((t + v : ℕ) : ℝ) ^ 2 * rho u i h
            - (t : ℝ) ^ 2 * rho u i (fun τ : Fin t => h (Fin.castAdd v τ))|
          ≤ C * ((t : ℝ) * v + (v : ℝ) ^ 2)) ∧
      (∀ (p₁ : ∀ i, S i → ℝ), (∀ i, p₁ i ∈ stdSimplex ℝ (S i)) →
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (play : ℕ → Ω → (∀ i, S i)), IsPlay (rmMixed u μ p₁) P play →
        ∀ (t v : ℕ), 1 ≤ t → 1 ≤ v → ∀ h : Fin t → (∀ i, S i),
          P {ω | hist play t ω = h} ≠ 0 →
          condExpHist P play h (fun ω => ((t + v : ℕ) : ℝ) ^ 2 * rho u i (hist play (t + v) ω))
            ≤ (t : ℝ) ^ 2 * rho u i h
              + 2 * t * ∑ w ∈ Finset.Icc 1 v, ∑ p ∈ (Finset.univ : Finset (S i)).offDiag,
                  regretR u h i p.1 p.2 *
                    condExpHist P play h (fun ω => regretA u i (play (t + w - 1) ω) p.1 p.2)
              + C * (v : ℝ) ^ 2) := by
  classical
  obtain ⟨C, hd, hb⟩ := rm_path u M hM i
  refine ⟨C, hd, ?_⟩
  intro p₁ hp₁ Ω mΩ P hP play hplay t v ht hv h hh
  have histFiber (n : ℕ) (a : Fin n → (∀ j, S j)) :
      MeasurableSet {ω | hist play n ω = a} := by
    have he : {ω | hist play n ω = a} = ⋂ τ : Fin n, {ω | play τ ω = a τ} := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_iInter]
      exact ⟨fun e τ => congrFun e τ, fun e => funext e⟩
    rw [he]
    exact MeasurableSet.iInter fun τ => hplay.1 τ (a τ)
  let Q : Measure Ω := ProbabilityTheory.cond P {ω | hist play t ω = h}
  letI : IsProbabilityMeasure Q := cond_isProbabilityMeasure hh
  have hprefix : ∀ᵐ ω ∂Q, hist play t ω = h := ae_cond_mem (μ := P) (histFiber t h)
  have finiteInt {β : Type} [Finite β] (g : Ω → β)
      (hg : ∀ b, MeasurableSet {ω | g ω = b}) (f : β → ℝ) :
      Integrable (fun ω => f (g ω)) Q := by
    let s : SimpleFunc Ω β := ⟨g, hg, Set.toFinite _⟩
    exact (s.map f).integrable_of_isFiniteMeasure
  let L (ω : Ω) := ((t + v : ℕ) : ℝ) ^ 2 * rho u i (hist play (t + v) ω)
  let base := (t : ℝ) ^ 2 * rho u i h
  let c := 2 * (t : ℝ)
  let err := C * (v : ℝ) ^ 2
  let pairs := (Finset.univ : Finset (S i)).offDiag
  let R (p : S i × S i) := regretR u h i p.1 p.2
  let A (w : ℕ) (p : S i × S i) (ω : Ω) := regretA u i (play (t + w - 1) ω) p.1 p.2
  let row (w : ℕ) (ω : Ω) := ∑ p ∈ pairs, R p * A w p ω
  let block (ω : Ω) := ∑ w ∈ Finset.Icc 1 v, row w ω
  have hL : Integrable L Q := finiteInt (hist play (t + v)) (histFiber (t + v))
    (fun a => ((t + v : ℕ) : ℝ) ^ 2 * rho u i a)
  have hA (w : ℕ) (p : S i × S i) : Integrable (A w p) Q :=
    finiteInt (play (t + w - 1)) (hplay.1 (t + w - 1)) (fun s => regretA u i s p.1 p.2)
  have hrow (w : ℕ) : Integrable (row w) Q :=
    integrable_finsetSum pairs (fun p _ => (hA w p).const_mul (R p))
  have hblock : Integrable block Q :=
    integrable_finsetSum (Finset.Icc 1 v) (fun w _ => hrow w)
  have hbase : Integrable (fun _ : Ω => base) Q := integrable_const _
  have hfirst : Integrable (fun ω => base + c * block ω) Q := hbase.add (hblock.const_mul c)
  have herr : Integrable (fun _ : Ω => err) Q := integrable_const _
  have hright : Integrable (fun ω => base + c * block ω + err) Q := hfirst.add herr
  have hpoint : ∀ᵐ ω ∂Q, L ω ≤ base + c * block ω + err := by
    filter_upwards [hprefix] with ω hω
    have H := hb t v ht hv (fun n => play n ω)
    change L ω ≤ (t : ℝ) ^ 2 * rho u i (hist play t ω) + c *
      (∑ w ∈ Finset.Icc 1 v, ∑ p ∈ pairs,
        regretR u (hist play t ω) i p.1 p.2 * A w p ω) + err at H
    rw [hω] at H
    exact H
  have rowInt (w : ℕ) : (∫ ω, row w ω ∂Q) = ∑ p ∈ pairs, R p * ∫ ω, A w p ω ∂Q := by
    dsimp only [row]
    rw [integral_finsetSum pairs (fun p _ => (hA w p).const_mul (R p))]
    simp only [integral_const_mul]
  have blockInt : (∫ ω, block ω ∂Q) = ∑ w ∈ Finset.Icc 1 v,
      ∑ p ∈ pairs, R p * ∫ ω, A w p ω ∂Q := by
    dsimp only [block]
    rw [integral_finsetSum (Finset.Icc 1 v) (fun w _ => hrow w)]
    simp only [rowInt]
  have H := integral_mono_ae hL hright hpoint
  rw [integral_add hfirst herr, integral_add hbase (hblock.const_mul c),
    integral_const_mul c block, blockInt] at H
  change (∫ ω, L ω ∂Q) ≤ base + c * (∑ w ∈ Finset.Icc 1 v,
    ∑ p ∈ pairs, R p * ∫ ω, A w p ω ∂Q) + err
  simpa only [integral_const, probReal_univ, one_smul] using H

end RegretMatching.Main
