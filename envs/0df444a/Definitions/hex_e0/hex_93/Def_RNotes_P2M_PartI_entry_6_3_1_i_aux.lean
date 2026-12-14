-- Prove2me | Definitions.hex_e0.hex_93.Def_RNotes_P2M_PartI_entry_6_3_1_i_aux
-- name    : RNotes_P2M_PartI_entry_6_3_1_i_aux
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-14T06:50:55.793488+00:00
-- url     : https://prove2.me/theorems/e09303ce-f8ab-5ff1-ba20-4fc8e168fae3
-- title:
--   Lost Notebook formalization support module P2M.PartI.entry_6_3_1_i_aux
-- statement:
--   Support module `RNotes.P2M.PartI.entry_6_3_1_i_aux` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 23 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.entry_6_3_1_i_aux of the rnote repository at d8d674d3.

import Definitions.hex_fa.hex_45.Def_RamanujanLostNotebook_PartI_ch06_ch6Continuants
import Definitions.hex_e1.hex_24.Def_RamanujanLostNotebook_PartI_ch06_ch6G
import Definitions.hex_67.hex_7c.Def_RamanujanLostNotebook_PartI_ch06_ch6P
import Definitions.hex_fc.hex_55.Def_RamanujanLostNotebook_PartI_ch06_ch6HasCF
import Definitions.hex_40.hex_f5.Def_RamanujanLostNotebook_PartI_ch06_ch6MainNum
import Definitions.hex_60.hex_db.Def_RamanujanLostNotebook_PartI_ch06_ch6RegularCF
import Definitions.hex_3a.hex_9b.Def_RamanujanLostNotebook_PartI_ch06_ch6Term
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_80.hex_7b.Def_RNotes_PartII_Chapter01_Entry_1_7_3
import Definitions.hex_4b.hex_d9.Def_RNotes_PartII_Chapter01_Entry_1_7_15
import Definitions.hex_3f.hex_77.Def_RNotes_Foundation_FiniteAnalyticQPochhammer
import Definitions.hex_37.hex_4b.Def_RNotes_PartII_Chapter01_Entry_1_4_3
import Definitions.hex_a6.hex_03.Def_RNotes_PartII_Chapter01_Entry_1_6_1
import Definitions.hex_33.hex_a8.Def_RNotes_Foundation_AnalyticQBinomial
import Definitions.hex_da.hex_eb.Def_RNotes_P2M_PartI_lemma_6_2_2_i
import Definitions.hex_57.hex_af.Def_RNotes_P2M_PartI_lemma_6_2_2_ii
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Auxiliary lemmas for Entry 6.3.1(i)

Reusable continuant convergence and tail-limit machinery, following
`.goedel/route-ahead-slurm.md` section `entry_6_3_1_i`.
-/
namespace RamanujanLostNotebook.PartI

open RNotes
open RNotes.PartII.Chapter01
open Filter
open scoped BigOperators Topology

noncomputable section

/-- Step 1 of the route: the continuant invariant. If `T n = d n * T (n+1) +
u (n+1) * T (n+2)` for all `n`, then the two continuant pairs satisfy the
corresponding linear relations with `T 0` and `T 1`. -/
theorem ch6_continuant_invariant (u d T : ℕ → ℂ)
    (hrec : ∀ n, T n = d n * T (n+1) + u (n+1) * T (n+2)) (n : ℕ) :
    (ch6Continuants u d n).1.2 * T (n+1) +
        (ch6Continuants u d n).1.1 * (u (n+1) * T (n+2)) = T 0 ∧
    (ch6Continuants u d n).2.2 * T (n+1) +
        (ch6Continuants u d n).2.1 * (u (n+1) * T (n+2)) = T 1 := by
  induction n with
  | zero =>
    constructor
    · simpa [ch6Continuants] using (hrec 0).symm
    · simp [ch6Continuants]
  | succ n ih =>
    have hs : ch6Continuants u d (n+1) =
        (((ch6Continuants u d n).1.2,
          d (n+1) * (ch6Continuants u d n).1.2 + u (n+1) * (ch6Continuants u d n).1.1),
         ((ch6Continuants u d n).2.2,
          d (n+1) * (ch6Continuants u d n).2.2 + u (n+1) * (ch6Continuants u d n).2.1)) := by
      change ch6Continuants u d (n+1) = _
      rw [ch6Continuants]
    rw [hs]
    simp only [Prod.fst, Prod.snd]
    constructor
    · calc
        _ = (ch6Continuants u d n).1.2 * T (n+1) +
              (ch6Continuants u d n).1.1 * (u (n+1) * T (n+2)) := by
            rw [hrec (n+1)]
            ring
        _ = _ := ih.1
    · calc
        _ = (ch6Continuants u d n).2.2 * T (n+1) +
              (ch6Continuants u d n).2.1 * (u (n+1) * T (n+2)) := by
            rw [hrec (n+1)]
            ring
        _ = _ := ih.2

/-- Extraction of the limit from the continuant invariant, in the case where the
tail `T` tends to `1` and the partial numerators `u` tend to `0`. -/
theorem ch6_extract (T u : ℕ → ℂ) (a p : ℕ → ℂ) (z : ℂ)
    (hT : Tendsto T atTop (𝓝 1))
    (hsum : Summable (fun n => ‖u (n+1)‖))
    (C : ℝ) (hC0 : 0 ≤ C) (hC : ∀ n, ‖p n‖ ≤ C)
    (hinv : ∀ n, a n * T (n+1) + p n * (u (n+1) * T (n+2)) = z) :
    Tendsto a atTop (𝓝 z) := by
  have hT' : Tendsto (fun n : ℕ => T (n+1)) atTop (𝓝 1) :=
    hT.comp (tendsto_atTop_atTop.2 fun N => ⟨N, fun n hn => by omega⟩)
  obtain ⟨K, hK⟩ := (Metric.isBounded_range_of_tendsto T hT).exists_norm_le
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK _ ⟨0, rfl⟩)
  have hK' : ∀ n, ‖T n‖ ≤ K := fun n => hK _ ⟨n, rfl⟩
  have hu : Tendsto (fun n : ℕ => u (n+1)) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa using hsum.tendsto_atTop_zero
  have herr : Tendsto (fun n : ℕ => p n * (u (n+1) * T (n+2))) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero, norm_mul]
    have hbound : Tendsto (fun n : ℕ => (C*K) * ‖u (n+1)‖) atTop (𝓝 0) := by
      simpa using hu.norm.const_mul (C*K)
    apply squeeze_zero' (Filter.Eventually.of_forall fun _ => by positivity) ?_ hbound
    apply Filter.Eventually.of_forall
    intro n
    calc
      ‖p n‖ * (‖u (n+1)‖ * ‖T (n+2)‖) ≤ C * (‖u (n+1)‖ * K) :=
        mul_le_mul (hC n) (mul_le_mul_of_nonneg_left (hK' (n+2)) (norm_nonneg _))
          (by positivity) hC0
      _ = (C*K) * ‖u (n+1)‖ := by ring
  have hprod : Tendsto (fun n : ℕ => a n * T (n+1)) atTop (𝓝 z) := by
    have h := (tendsto_const_nhds (x:=z)).sub herr
    rw [sub_zero] at h
    apply h.congr
    intro n
    change z - p n * (u (n+1) * T (n+2)) = a n * T (n+1)
    linear_combination -(hinv n)
  have hd := hprod.div hT' (one_ne_zero : (1:ℂ) ≠ 0)
  rw [div_one] at hd
  refine Filter.Tendsto.congr' ?_ hd
  filter_upwards [hT'.eventually_ne (one_ne_zero : (1:ℂ) ≠ 0)] with n hn
  change a n * T (n+1) / T (n+1) = a n
  field_simp [hn]

/-- The continuant convergence in the case `d = 1` and `T → 1`: both the numerator
and denominator continuants converge to `T 0` and `T 1`. -/
theorem ch6_continuant_tendsto_one (u T : ℕ → ℂ)
    (hT : Tendsto T atTop (𝓝 1))
    (hrec : ∀ n, T n = T (n+1) + u (n+1) * T (n+2))
    (hsum : Summable (fun n => ‖u (n+1)‖)) :
    Tendsto (fun n => (ch6Continuants u (fun _ => 1) n).1.2) atTop (𝓝 (T 0)) ∧
    Tendsto (fun n => (ch6Continuants u (fun _ => 1) n).2.2) atTop (𝓝 (T 1)) := by
  let M : ℕ → ℝ := fun n => ∏ j ∈ Finset.range n, (1 + ‖u (j+1)‖)
  have hM_nonneg : ∀ n, 0 ≤ M n := by
    intro n
    exact Finset.prod_nonneg fun j _ => by positivity
  have hM_mono : ∀ n, M n ≤ M (n+1) := by
    intro n
    simp only [M, Finset.prod_range_succ]
    exact le_mul_of_one_le_right (hM_nonneg n) (by linarith [norm_nonneg (u (n+1))])
  have hbound1 : ∀ n, ‖(ch6Continuants u (fun _ => 1) n).1.2‖ ≤ M n ∧
      ‖(ch6Continuants u (fun _ => 1) n).1.1‖ ≤ M n := by
    intro n
    induction n with
    | zero => simp [M, ch6Continuants]
    | succ n ih =>
      have hstep : (ch6Continuants u (fun _ => 1) (n+1)).1.2 =
          (ch6Continuants u (fun _ => 1) n).1.2 +
            u (n+1) * (ch6Continuants u (fun _ => 1) n).1.1 := by
        rw [ch6Continuants]; simp
      have hstep' : (ch6Continuants u (fun _ => 1) (n+1)).1.1 =
          (ch6Continuants u (fun _ => 1) n).1.2 := by
        rw [ch6Continuants]
      constructor
      · rw [hstep]
        calc
          ‖(ch6Continuants u (fun _ => 1) n).1.2 +
              u (n+1) * (ch6Continuants u (fun _ => 1) n).1.1‖
              ≤ ‖(ch6Continuants u (fun _ => 1) n).1.2‖ +
                  ‖u (n+1) * (ch6Continuants u (fun _ => 1) n).1.1‖ := norm_add_le _ _
          _ = ‖(ch6Continuants u (fun _ => 1) n).1.2‖ +
                ‖u (n+1)‖ * ‖(ch6Continuants u (fun _ => 1) n).1.1‖ := by rw [norm_mul]
          _ ≤ M n + ‖u (n+1)‖ * M n := by
            apply add_le_add
            · exact ih.1
            · exact mul_le_mul_of_nonneg_left ih.2 (norm_nonneg _)
          _ = M (n+1) := by
            simp only [M, Finset.prod_range_succ]
            ring
      · rw [hstep']
        exact ih.1.trans (hM_mono n)
  have hbound2 : ∀ n, ‖(ch6Continuants u (fun _ => 1) n).2.2‖ ≤ M n ∧
      ‖(ch6Continuants u (fun _ => 1) n).2.1‖ ≤ M n := by
    intro n
    induction n with
    | zero => simp [M, ch6Continuants]
    | succ n ih =>
      have hstep : (ch6Continuants u (fun _ => 1) (n+1)).2.2 =
          (ch6Continuants u (fun _ => 1) n).2.2 +
            u (n+1) * (ch6Continuants u (fun _ => 1) n).2.1 := by
        rw [ch6Continuants]; simp
      have hstep' : (ch6Continuants u (fun _ => 1) (n+1)).2.1 =
          (ch6Continuants u (fun _ => 1) n).2.2 := by
        rw [ch6Continuants]
      constructor
      · rw [hstep]
        calc
          ‖(ch6Continuants u (fun _ => 1) n).2.2 +
              u (n+1) * (ch6Continuants u (fun _ => 1) n).2.1‖
              ≤ ‖(ch6Continuants u (fun _ => 1) n).2.2‖ +
                  ‖u (n+1) * (ch6Continuants u (fun _ => 1) n).2.1‖ := norm_add_le _ _
          _ = ‖(ch6Continuants u (fun _ => 1) n).2.2‖ +
                ‖u (n+1)‖ * ‖(ch6Continuants u (fun _ => 1) n).2.1‖ := by rw [norm_mul]
          _ ≤ M n + ‖u (n+1)‖ * M n := by
            apply add_le_add
            · exact ih.1
            · exact mul_le_mul_of_nonneg_left ih.2 (norm_nonneg _)
          _ = M (n+1) := by
            simp only [M, Finset.prod_range_succ]
            ring
      · rw [hstep']
        exact ih.1.trans (hM_mono n)
  have hM_tendsto : Tendsto M atTop (𝓝 (∏' j : ℕ, (1 + ‖u (j+1)‖))) := by
    have hmult : Multipliable (fun n : ℕ => (1 + ‖u (n+1)‖)) := by
      apply multipliable_one_add_of_summable
      simpa using hsum
    simpa [M] using hmult.tendsto_prod_tprod_nat
  obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto M hM_tendsto).exists_norm_le
  have hC' : ∀ n, M n ≤ C := by
    intro n
    have := hC _ ⟨n, rfl⟩
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hM_nonneg n)] using this
  have hC0 : 0 ≤ C := (hM_nonneg 0).trans (hC' 0)
  constructor
  · exact ch6_extract T u (fun n => (ch6Continuants u (fun _ => 1) n).1.2)
      (fun n => (ch6Continuants u (fun _ => 1) n).1.1) (T 0)
      hT hsum C hC0 (fun n => (hbound1 n).2.trans (hC' n))
      (fun n => (ch6_continuant_invariant u (fun _ => 1) T (fun n => by simpa using hrec n) n).1)
  · exact ch6_extract T u (fun n => (ch6Continuants u (fun _ => 1) n).2.2)
      (fun n => (ch6Continuants u (fun _ => 1) n).2.1) (T 1)
      hT hsum C hC0 (fun n => (hbound2 n).2.trans (hC' n))
      (fun n => (ch6_continuant_invariant u (fun _ => 1) T (fun n => by simpa using hrec n) n).2)

/-- The product tails of Entry 6.3.1(i): even and odd tails of `ch6P`, with the
free parameter `a` kept general so that the same definition serves `a = 0`. -/
noncomputable def ch6Tail (a b l q : ℂ) (n : ℕ) : ℂ :=
  if n % 2 = 0 then
    ch6P (a * q ^ (n/2)) (b * q ^ (n/2)) (l * q ^ n) q
  else
    ch6P (a * q ^ ((n+1)/2)) (b * q ^ (n/2)) (l * q ^ n) q

/-- The tails satisfy the step-1 recurrence with partial numerators
`ch6MainNum a b l q` and denominators `1`. -/
theorem ch6Tail_rec (a b l q : ℂ) (hq : ‖q‖ < 1)
    (hb : ∀ k : ℕ, 1 + b * q ^ (k + 1) ≠ 0) (n : ℕ) :
    ch6Tail a b l q n = ch6Tail a b l q (n+1) +
      ch6MainNum a b l q (n+1) * ch6Tail a b l q (n+2) := by
  obtain ⟨m, hm | hm⟩ := Nat.even_or_odd' n
  · subst n
    have hb' : ∀ k : ℕ, 1 + (b * q^m) * q^(k+1) ≠ 0 := by
      intro k
      rw [show (b*q^m)*q^(k+1) = b*q^(m+k+1) by rw [pow_add]; ring]
      exact hb (m+k)
    have h := (lemma_6_2_2_i (a*q^m) (b*q^m) (l*q^(2*m)) q hq hb').2
    have hp1 : (a*q^m)*q = a*q^(m+1) := by rw [pow_succ']; ring
    have hp2 : (l*q^(2*m))*q = l*q^(2*m+1) := by rw [pow_succ']; ring
    have hp3 : (l*q^(2*m))*q^2 = l*q^(2*m+2) := by rw [pow_add]; ring
    have hp4 : (b*q^m)*q = b*q^(m+1) := by rw [pow_succ']; ring
    simp only [ch6Tail, ch6MainNum,
      show (2*m)%2 = 0 by omega, show (2*m+1)%2 = 1 by omega,
      show (2*m+2)%2 = 0 by omega,
      show (2*m)/2 = m by omega, show (2*m+1)/2 = m by omega,
      show ((2*m+1)+1)/2 = m+1 by omega, show (2*m+2)/2 = m+1 by omega]
    simp only [if_true, if_false]
    simpa [hp1, hp2, hp3, hp4] using h
  · subst n
    have hb' : ∀ k : ℕ, 1 + (b * q^m) * q^(k+1) ≠ 0 := by
      intro k
      rw [show (b*q^m)*q^(k+1) = b*q^(m+k+1) by rw [pow_add]; ring]
      exact hb (m+k)
    have h := (lemma_6_2_2_ii (a*q^(m+1)) (b*q^m) (l*q^(2*m+1)) q hq hb').2
    have hp1 : (b*q^m)*q = b*q^(m+1) := by rw [pow_succ']; ring
    have hp2 : (l*q^(2*m+1))*q = l*q^(2*m+2) := by rw [pow_succ']; ring
    have hp3 : (a*q^(m+1))*q = a*q^(m+2) := by rw [pow_succ']; ring
    have hp4 : (l*q^(2*m+1))*q^2 = l*q^(2*m+3) := by rw [pow_add]; ring
    simp only [ch6Tail, ch6MainNum,
      show (2*m+1)%2 = 1 by omega, show (2*m+2)%2 = 0 by omega,
      show (2*m+3)%2 = 1 by omega,
      show (2*m+1)/2 = m by omega, show (2*m+2)/2 = m+1 by omega,
      show ((2*m+2)+1)/2 = m+1 by omega, show (2*m+3)/2 = m+1 by omega,
      show ((2*m+3)+1)/2 = m+2 by omega]
    simp only [if_true, if_false]
    simpa [hp1, hp2, hp3, hp4] using h

/-- The shifted analytic product factor in the tail limit. -/
private noncomputable def e631iW (b q : ℂ) (m : ℕ) : ℂ :=
  qPochhammerInfinity ((-b*q)*q^m) q

private theorem e631iW_lim (b q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (e631iW b q) atTop (𝓝 1) :=
  tendsto_qPochhammerInfinity_parameter_qpow (-b*q) q hq

private theorem e631iW_ne (b q : ℂ) (hq : ‖q‖ < 1)
    (hb : ∀ k : ℕ, 1+b*q^(k+1) ≠ 0) (m : ℕ) :
    e631iW b q m ≠ 0 := by
  unfold e631iW
  refine qPochhammerInfinity_ne_zero_of_finiteQPoch _ _ hq ?_
  intro k
  apply finiteQPoch_ne_zero_of_factors
  intro j
  rw [qPochhammerFactor]
  have hpow : (1:ℂ) - (-b*q*q^m)*q^j = 1 + b*q^(m+j+1) := by ring
  rw [hpow]
  exact hb (m+j)

private theorem e631i_qPoch (a q : ℂ) (n : ℕ) :
    qPoch a q n = Upstream.finiteQPoch a q n := by
  unfold qPoch
  exact (finiteQPoch_eq_prod_range a q n).symm

private theorem e631i_qPochInf (a q : ℂ) :
    qPochInf a q = qPochhammerInfinity a q := rfl

private theorem e631i_backwardTriangular_succ (k : ℕ) :
    Entry_1_6_1.backwardTriangular (k+1) =
      Entry_1_6_1.backwardTriangular k + k := by
  have ha := Entry_1_6_1.backwardTriangular_add k
  have hb := Entry_1_6_1.backwardTriangular_add (k+1)
  have hc := RNotesQseries.triangular_succ k
  change RNotesQseries.triangular (k+1) =
    RNotesQseries.triangular k + (k+1) at hc
  omega

private theorem e631i_product (l q : ℂ) (n k : ℕ) :
    (∏ j ∈ Finset.range k, ((0:ℂ) + (l*q^n)*q^j)) =
      l^k * q^(n*k + Entry_1_6_1.backwardTriangular k) := by
  have h : (∏ j ∈ Finset.range k, ((l*q^n)*q^j)) =
      (l*q^n)^k * q^(Entry_1_6_1.backwardTriangular k) := by
    induction k with
    | zero => simp [Entry_1_6_1.backwardTriangular]
    | succ k ih =>
      rw [Finset.prod_range_succ, ih, e631i_backwardTriangular_succ]
      ring
  rw [show (∏ j ∈ Finset.range k, ((0:ℂ) + (l*q^n)*q^j)) =
      (∏ j ∈ Finset.range k, ((l*q^n)*q^j)) by simp]
  rw [h, mul_pow, ← pow_mul, mul_assoc, ← pow_add]

/-- The `k`-th term of the tail series. -/
private noncomputable def e631iTerm (b l q : ℂ) (n k : ℕ) : ℂ :=
  ch6Term 0 (b * q^(n/2)) (l * q^n) q k

private theorem e631iTerm_formula (b l q : ℂ) (n k : ℕ) :
    e631iTerm b l q n k =
      l^k * q^(n*k + k^2) / (qPoch q q k * qPoch (-b*q^(n/2+1)) q k) := by
  unfold e631iTerm ch6Term
  rw [e631i_product]
  have hden : -(b*q^(n/2))*q = -b*q^(n/2+1) := by rw [pow_succ']; ring
  rw [hden]
  have htri : Entry_1_6_1.backwardTriangular k +
      RNotesQseries.triangular k = k^2 := by
    rw [add_comm]
    exact Entry_1_7_15.triangular_add_backwardTriangular k
  rw [show (l^k * q^(n*k + Entry_1_6_1.backwardTriangular k)) * q^(k*(k+1)/2) =
      l^k * q^(n*k + k^2) by
    rw [show k*(k+1)/2 = RNotesQseries.triangular k by rfl]
    rw [mul_assoc, ← pow_add, add_assoc, htri]]

private theorem e631iTerm_factor (b l q : ℂ) (n k : ℕ) :
    e631iTerm b l q n k =
      (l^k * q^(k^2) / (qPoch q q k)) *
        (q^(n*k) / qPoch (-b*q^(n/2+1)) q k) := by
  rw [e631iTerm_formula]
  rw [show q^(n*k+k^2) = q^(n*k) * q^(k^2) by rw [pow_add]]
  ring

private theorem e631iTerm_lim (b l q : ℂ) (hq : ‖q‖ < 1) (k : ℕ) :
    Tendsto (fun n : ℕ => e631iTerm b l q n k) atTop
      (𝓝 (if k = 0 then 1 else 0)) := by
  have hqpow : Tendsto (fun n : ℕ => q^(n*k)) atTop (𝓝 (if k = 0 then 1 else 0)) := by
    by_cases hk : k = 0
    · subst k
      simp
    · have hkpos : 0 < k := Nat.pos_of_ne_zero hk
      have hqk : ‖q^k‖ < 1 := by
        rw [norm_pow]
        exact pow_lt_one₀ (norm_nonneg q) hq hk
      have h := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hqk
      have heq : (fun n : ℕ => q^(n*k)) = (fun n : ℕ => (q^k)^n) := by
        funext n
        rw [Nat.mul_comm n k, pow_mul]
      rw [heq, if_neg hk]
      simpa using h
  have hqPoch : Tendsto (fun n : ℕ => qPoch (-b*q^(n/2+1)) q k) atTop (𝓝 1) := by
    have h := tendsto_finiteQPoch_parameter_qpow (-b*q) q hq k
    have hidx : Tendsto (fun n : ℕ => n/2) atTop atTop :=
      tendsto_atTop_atTop.2 (fun N => ⟨2*N, fun n hn => by omega⟩)
    have hcomp := h.comp hidx
    refine hcomp.congr' ?_
    filter_upwards with n
    simp only [Function.comp_apply]
    rw [e631i_qPoch]
    rw [show (-b*q)*q^(n/2) = -b*q^(n/2+1) by rw [pow_succ']; ring]
  have hconst : Tendsto (fun n : ℕ => l^k * q^(k^2) / (qPoch q q k)) atTop
      (𝓝 (l^k * q^(k^2) / (qPoch q q k))) := tendsto_const_nhds
  have hdiv : Tendsto (fun n : ℕ => q^(n*k) / qPoch (-b*q^(n/2+1)) q k) atTop
      (𝓝 ((if k = 0 then 1 else 0) / 1)) := hqpow.div hqPoch (by norm_num)
  have hprod := hconst.mul hdiv
  have heq : (fun n : ℕ => e631iTerm b l q n k) =
      (fun n : ℕ => (l^k * q^(k^2) / (qPoch q q k)) *
        (q^(n*k) / qPoch (-b*q^(n/2+1)) q k)) := by
    funext n
    exact e631iTerm_factor b l q n k
  rw [heq]
  have hlim : (l^k * q^(k^2) / (qPoch q q k)) *
      ((if k = 0 then 1 else 0) / 1) = (if k = 0 then 1 else 0) := by
    by_cases hk : k = 0
    · subst k
      simp [qPoch]
    · simp [hk]
  rw [hlim] at hprod
  exact hprod

private theorem e631iW_upper_bound (b q : ℂ) (hq : ‖q‖ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m, ‖e631iW b q m‖ ≤ C := by
  obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto (e631iW b q) (e631iW_lim b q hq)).exists_norm_le
  exact ⟨C, (norm_nonneg _).trans (hC _ ⟨0, rfl⟩), fun m => hC _ ⟨m, rfl⟩⟩

private theorem e631iW_lower_bound (b q : ℂ) (hq : ‖q‖ < 1)
    (hb : ∀ k : ℕ, 1+b*q^(k+1) ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ m, C ≤ ‖e631iW b q m‖ := by
  have hinv : Tendsto (fun m : ℕ => (e631iW b q m)⁻¹) atTop (𝓝 1) := by
    simpa using (e631iW_lim b q hq).inv₀ (one_ne_zero : (1:ℂ) ≠ 0)
  obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto
    (fun m : ℕ => (e631iW b q m)⁻¹) hinv).exists_norm_le
  have hC0 : 0 < C := by
    have h := hC _ ⟨0, rfl⟩
    have hne : (e631iW b q 0)⁻¹ ≠ 0 := inv_ne_zero (e631iW_ne b q hq hb 0)
    have : 0 < ‖(e631iW b q 0)⁻¹‖ := norm_pos_iff.mpr hne
    linarith
  refine ⟨1/C, one_div_pos.mpr hC0, fun m => ?_⟩
  have hne : e631iW b q m ≠ 0 := e631iW_ne b q hq hb m
  have hpos : 0 < ‖e631iW b q m‖ := norm_pos_iff.mpr hne
  have h := hC _ ⟨m, rfl⟩
  rw [norm_inv] at h
  rw [inv_le_iff_one_le_mul₀ hpos] at h
  rw [div_le_iff₀ hC0]
  rwa [mul_comm]

private theorem e631i_qPoch_eq (b q : ℂ) (hq : ‖q‖ < 1)
    (hb : ∀ k : ℕ, 1+b*q^(k+1) ≠ 0) (n k : ℕ) :
    qPoch (-b*q^(n/2+1)) q k = e631iW b q (n/2) / e631iW b q (n/2+k) := by
  have hfac := qPochhammerInfinity_eq_finite_mul_shift (-b*q^(n/2+1)) q hq k
  have hW1 : e631iW b q (n/2) = qPochInf (-b*q^(n/2+1)) q := by
    unfold e631iW
    congr 1
    rw [pow_succ']; ring
  have hW2 : e631iW b q (n/2+k) = qPochInf ((-b*q^(n/2+1))*q^k) q := by
    unfold e631iW
    congr 1
    rw [pow_add]; ring
  rw [hW1, hW2]
  rw [eq_div_iff (by
    rw [← hW2]
    exact e631iW_ne b q hq hb (n/2+k))]
  rw [e631i_qPoch, e631i_qPochInf, e631i_qPochInf]
  exact hfac.symm

private theorem e631iTerm_bound (b l q : ℂ) (hq : ‖q‖ < 1)
    (hb : ∀ k : ℕ, 1+b*q^(k+1) ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n k,
      ‖e631iTerm b l q n k‖ ≤ C * ‖Entry_1_6_1.squareTerm l q k‖ := by
  obtain ⟨C1, hC10, hC1⟩ := e631iW_upper_bound b q hq
  obtain ⟨C2, hC20, hC2⟩ := e631iW_lower_bound b q hq hb
  refine ⟨C1/C2, div_nonneg hC10 hC20.le, fun n k => ?_⟩
  have hsq : ‖Entry_1_6_1.squareTerm l q k‖ =
      ‖l‖^k * ‖q‖^(k^2) / ‖qPoch q q k‖ := by
    rw [Entry_1_6_1.squareTerm, e631i_qPoch, norm_div, norm_mul, norm_pow, norm_pow]
  have hA : ‖l^k * q^(k^2) / (qPoch q q k)‖ =
      ‖l‖^k * ‖q‖^(k^2) / ‖qPoch q q k‖ := by
    rw [norm_div, norm_mul, norm_pow, norm_pow]
  have hA0 : 0 ≤ ‖l‖^k * ‖q‖^(k^2) / ‖qPoch q q k‖ := by positivity
  have hB : ‖q^(n*k) / qPoch (-b*q^(n/2+1)) q k‖ ≤ C1/C2 := by
    rw [norm_div, norm_pow]
    have hqPoch : ‖qPoch (-b*q^(n/2+1)) q k‖ =
        ‖e631iW b q (n/2)‖ / ‖e631iW b q (n/2+k)‖ := by
      rw [e631i_qPoch_eq b q hq hb n k, norm_div]
    rw [hqPoch, div_div_eq_mul_div, mul_div_assoc]
    have hq1 : ‖q‖^(n*k) ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
    have hratio : ‖e631iW b q (n/2+k)‖ / ‖e631iW b q (n/2)‖ ≤ C1/C2 :=
      div_le_div₀ hC10 (hC1 (n/2+k)) hC20 (hC2 (n/2))
    calc
      ‖q‖^(n*k) * (‖e631iW b q (n/2+k)‖ / ‖e631iW b q (n/2)‖)
          ≤ 1 * (C1/C2) := by
            apply mul_le_mul hq1 hratio (by positivity) (by positivity)
      _ = C1/C2 := one_mul _
  rw [e631iTerm_factor, norm_mul, hA, hsq]
  calc
    (‖l‖^k * ‖q‖^(k^2) / ‖qPoch q q k‖) *
        ‖q^(n*k) / qPoch (-b*q^(n/2+1)) q k‖
        ≤ (‖l‖^k * ‖q‖^(k^2) / ‖qPoch q q k‖) * (C1/C2) :=
          mul_le_mul_of_nonneg_left hB hA0
    _ = (C1/C2) * (‖l‖^k * ‖q‖^(k^2) / ‖qPoch q q k‖) := by ring

private theorem e631iW_eq (b q : ℂ) (n : ℕ) :
    qPochInf (-(b*q^(n/2))*q) q = e631iW b q (n/2) := by
  unfold e631iW qPochInf qPochhammerInfinity qPochhammerFactor
  congr 1
  funext k
  ring

theorem ch6Tail_lim (b l q : ℂ) (hq : ‖q‖ < 1)
    (hb : ∀ k : ℕ, 1+b*q^(k+1) ≠ 0) :
    Tendsto (ch6Tail 0 b l q) atTop (𝓝 1) := by
  have hW : Tendsto (fun n : ℕ => e631iW b q (n/2)) atTop (𝓝 1) := by
    have hidx : Tendsto (fun n : ℕ => n/2) atTop atTop :=
      tendsto_atTop_atTop.2 (fun N => ⟨2*N, fun n hn => by omega⟩)
    exact (e631iW_lim b q hq).comp hidx
  have hG : Tendsto (fun n : ℕ => ∑' k : ℕ, e631iTerm b l q n k) atTop (𝓝 1) := by
    obtain ⟨C, hC0, hC⟩ := e631iTerm_bound b l q hq hb
    have hs : Summable (fun k => C * ‖Entry_1_6_1.squareTerm l q k‖) :=
      (Entry_1_6_1.squareTerm_summable l q hq).norm.mul_left C
    have hlim := tendsto_tsum_of_dominated_convergence hs
      (fun k => e631iTerm_lim b l q hq k)
      (Filter.Eventually.of_forall fun n k => hC n k)
    have hg : (∑' k : ℕ, (if k = 0 then (1:ℂ) else 0)) = 1 := by
      simpa using (hasSum_ite_eq (0:ℕ) (1:ℂ)).tsum_eq
    rw [hg] at hlim
    exact hlim
  have heq : (fun n : ℕ => ch6Tail 0 b l q n) =
      (fun n : ℕ => e631iW b q (n/2) * ∑' k : ℕ, e631iTerm b l q n k) := by
    funext n
    unfold ch6Tail ch6P
    split_ifs <;> simp only [zero_mul]
    · rw [e631iW_eq]
      rfl
    · rw [e631iW_eq]
      rfl
  simpa only [heq, one_mul] using hW.mul hG

/-- The partial numerators of Entry 6.3.1(i) are summable in norm. -/
theorem ch6MainNum_summable (b l q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => ‖ch6MainNum 0 b l q (n+1)‖) := by
  set r : ℝ := Real.sqrt ‖q‖ with hrdef
  have hq0 : 0 ≤ ‖q‖ := norm_nonneg q
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr1 : r < 1 := by
    rw [hrdef]
    simpa using Real.sqrt_lt_sqrt hq0 hq
  have hgeom : Summable (fun n : ℕ => (‖b‖+‖l‖) * r^n) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left _
  refine hgeom.of_norm_bounded_eventually_nat (Filter.Eventually.of_forall ?_)
  intro n
  have hqpow : ∀ k : ℕ, ‖q‖^k = r^(2*k) := by
    intro k
    have h : ‖q‖ = r^2 := by rw [hrdef, Real.sq_sqrt hq0]
    rw [h, pow_mul]
  have hqle : ∀ k : ℕ, n ≤ 2*k → ‖q‖^k ≤ r^n := by
    intro k hk
    rw [hqpow k]
    exact pow_le_pow_of_le_one hr0 hr1.le hk
  have hA : ‖q‖^((n+1)/2) ≤ r^n := hqle ((n+1)/2) (by omega)
  have hB : ‖q‖^(n+1) ≤ r^n := hqle (n+1) (by omega)
  have hbound : ‖ch6MainNum 0 b l q (n+1)‖ ≤ (‖b‖+‖l‖) * r^n := by
    have hnorm : ‖ch6MainNum 0 b l q (n+1)‖ ≤
        ‖b‖ * ‖q‖^((n+1)/2) + ‖l‖ * ‖q‖^(n+1) := by
      unfold ch6MainNum
      simp only [zero_mul]
      calc
        ‖(if (n+1) % 2 = 1 then (0:ℂ) else b * q ^ ((n+1)/2)) + l * q^(n+1)‖
            ≤ ‖(if (n+1) % 2 = 1 then (0:ℂ) else b * q ^ ((n+1)/2))‖ +
                ‖l * q^(n+1)‖ := norm_add_le _ _
        _ ≤ ‖b‖ * ‖q‖^((n+1)/2) + ‖l‖ * ‖q‖^(n+1) := by
          apply add_le_add
          · split_ifs
            · rw [norm_zero]
              positivity
            · rw [norm_mul, norm_pow]
          · rw [norm_mul, norm_pow]
    calc
      ‖ch6MainNum 0 b l q (n+1)‖ ≤
          ‖b‖ * ‖q‖^((n+1)/2) + ‖l‖ * ‖q‖^(n+1) := hnorm
      _ ≤ ‖b‖ * r^n + ‖l‖ * r^n := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left hA (norm_nonneg b)
        · exact mul_le_mul_of_nonneg_left hB (norm_nonneg l)
      _ = (‖b‖+‖l‖) * r^n := by ring
  simpa using hbound

end
end RamanujanLostNotebook.PartI


