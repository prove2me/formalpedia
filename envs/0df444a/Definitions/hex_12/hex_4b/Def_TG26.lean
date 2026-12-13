-- Prove2me | Definitions.hex_12.hex_4b.Def_TG26
-- name    : TG26
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-12T02:29:19.972012+00:00
-- url     : https://prove2.me/theorems/124b93f4-3b79-56a7-9ac1-8132b8c38595
-- title:
--   Type I port chunk TG26
-- statement:
--   Ported chunk of the calr3/ternary-goldbach formalization: TG26
-- source:
--   https://github.com/calr3/ternary-goldbach

import Definitions.hex_a5.hex_61.Def_TG25
import Mathlib
open MeasureTheory
open scoped BigOperators Classical

-- ==== MinorArcs/TypeIIS1.lean ====

/-!
# Type II sums [H, §5.1]: the sum `S₁`

`S₁(U, W) = ∑_{max(U, x/2W) < m ≤ x/W, m odd} (∑_{d > U, d | m} μ(d))²` [H, (5.6)], `v = 2`.

* `S1_eq`: the reduction [H, (5.7)–(5.8)]: `S₁ = ∑_{s odd} ∑_{r₁, r₂} μ(r₁)μ(r₂) #{l}` via the
  change of variables `(m, d₁, d₂) ↔ (s, r₁, r₂, l)`, `d_i = r_i l`, `l = (d₁, d₂)`, `m = s r₁ r₂ l`;
* `integral_g2` (in `T2Defs.lean`): [H, (5.19)];
* `S1_bound`: **[H, (5.34)]** `S₁ ≤ (x/W) H₂(x/WU) + 1.27 ζ(3/2)³ x^{3/2}/(W^{3/2} U)`, from
  Lemma 5.1.1 (`lemma_5_1_1`) applied for each `s` with `y = S/s`, `z = x/(Ws)`.

`T2_le` ([H, (5.31)]) is proved in `T2Bound.lean`, from our computations and a mean-square bound
for `g₂` from Ramaré's bound on `∑ μ(n)/n` (`G2Tail.lean`). (5.37) and the corrected (5.36) are
proved in `H2Bound.lean`.
-/

open Real Finset MeasureTheory
open ArithmeticFunction (moebius sigma)
open scoped ArithmeticFunction.Moebius ArithmeticFunction.sigma

namespace TernaryGoldbach.Prelim

/-- `cntSq P a b` is the number of `l ∈ (⌊a⌋, ⌊b⌋]` that are squarefree and coprime to `P`:
this fixes the value of the `cntSq` counting function used in [H, (5.6)–(5.8)]. -/
axiom cntSq_eq_sum (P : ℕ) (a b : ℝ) :
    cntSq P a b = ∑ l ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, if Squarefree l ∧ Nat.Coprime l P then (1 : ℝ) else 0

end TernaryGoldbach.Prelim

namespace TernaryGoldbach.MinorArcs
open TernaryGoldbach.Prelim

/-! ### The reduction (5.7)–(5.8) -/

/-- The `l`-range of [H, (5.8)] for `y = B/(Us)`, `z = B/s`. -/
theorem mem_lrange {B U : ℝ} (hB : 0 < B) (hU : 0 < U) {s r₁ r₂ l : ℕ} (hs : 1 ≤ s)
    (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂) :
    l ∈ Ioc ⌊aL (B / U / s) (B / s) r₁ r₂⌋₊ ⌊bL (B / s) r₁ r₂⌋₊ ↔
      U < r₁ * l ∧ U < r₂ * l ∧ B / 2 < s * r₁ * r₂ * l ∧ (s * r₁ * r₂ * l : ℝ) ≤ B := by
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have h1 : (0 : ℝ) < r₁ := by exact_mod_cast hr₁
  have h2 : (0 : ℝ) < r₂ := by exact_mod_cast hr₂
  have ha0 : 0 ≤ aL (B / U / s) (B / s) r₁ r₂ := by unfold aL; positivity
  have hb0 : 0 ≤ bL (B / s) r₁ r₂ := by unfold bL; positivity
  rw [mem_Ioc, Nat.floor_lt ha0, Nat.le_floor_iff hb0]
  have e1 : B / s / (B / U / s * r₁) = U / r₁ := by field_simp
  have e2 : B / s / (B / U / s * r₂) = U / r₂ := by field_simp
  simp only [aL, bL, max_lt_iff, e1, e2]
  rw [div_lt_iff₀ h1, div_lt_iff₀ h2, div_lt_iff₀ (by positivity), le_div_iff₀ (by positivity),
    le_div_iff₀ hs0, div_lt_iff₀ hs0]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    refine ⟨by linarith, by linarith, by nlinarith, by nlinarith⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨⟨⟨by linarith, by linarith⟩, by nlinarith⟩, by nlinarith⟩

/-- `S₁(U, W)` [H, (5.6)] with `v = 2`. -/
noncomputable def S1 (x U W : ℝ) : ℝ :=
  ∑ m ∈ Ioc ⌊max U (x / (2 * W))⌋₊ ⌊x / W⌋₊,
    if Odd m then (∑ d ∈ m.divisors.filter (fun d : ℕ => U < (d : ℝ)), (μ d : ℝ)) ^ 2 else 0

/-- The inner sum of [H, (5.8)] for fixed `s`, with `y = B/(Us)`, `z = B/s`, `B = x/W`. -/
noncomputable def innerS (B U : ℝ) (s : ℕ) : ℝ :=
  ∑ r₁ ∈ Icc 1 ⌊B / U / s⌋₊, ∑ r₂ ∈ Icc 1 ⌊B / U / s⌋₊,
    if Nat.Coprime r₁ r₂ ∧ Odd (r₁ * r₂) then
      (μ r₁ : ℝ) * μ r₂ * cntSq (2 * (r₁ * r₂)) (aL (B / U / s) (B / s) r₁ r₂) (bL (B / s) r₁ r₂)
    else 0

theorem sum_eq_sum_ite_of_subset {J I : Finset ℕ} (h : J ⊆ I) (f : ℕ → ℝ) :
    ∑ x ∈ J, f x = ∑ x ∈ I, if x ∈ J then f x else 0 := by
  rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.2 h]

theorem moebius_mul_sq {r l : ℕ} (h : Squarefree (r * l)) : (μ (r * l) : ℝ) = μ r * μ l := by
  have hc := (Nat.squarefree_mul_iff.1 h).1
  rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hc]; push_cast; ring

/-- The left side of [H, (5.7)] as a sum over triples `(m, d₁, d₂)`. -/
theorem S1_eq_triples {x U W : ℝ} (hx : 0 < x) (hW : 0 < W) (hU : 0 < U) :
    S1 x U W = ∑ p ∈ (Icc 1 ⌊x / W⌋₊ ×ˢ Icc 1 ⌊x / W⌋₊ ×ˢ Icc 1 ⌊x / W⌋₊).filter
      (fun p : ℕ × ℕ × ℕ => Odd p.1 ∧ x / W / 2 < p.1 ∧ p.2.1 ∣ p.1 ∧ p.2.2 ∣ p.1 ∧
        U < p.2.1 ∧ U < p.2.2 ∧ Squarefree p.2.1 ∧ Squarefree p.2.2),
      (μ p.2.1 : ℝ) * μ p.2.2 := by
  rw [S1]
  have hx2 : x / (2 * W) = x / W / 2 := by field_simp
  rw [hx2]
  set B := x / W
  set I := Icc 1 ⌊B⌋₊
  rw [sum_filter, sum_product]
  simp only [sum_product]
  rw [sum_eq_sum_ite_of_subset (I := I)]
  swap
  · intro m hm; simp only [mem_Ioc, I, mem_Icc] at hm ⊢; omega
  refine sum_congr rfl fun m hm => ?_
  have hm1 : 1 ≤ m := (mem_Icc.1 hm).1
  have hDsum : ∑ d ∈ m.divisors.filter (fun d : ℕ => U < (d : ℝ)), (μ d : ℝ) =
      ∑ d ∈ I, if d ∣ m ∧ U < d then (μ d : ℝ) else 0 := by
    rw [← sum_filter]
    congr 1
    ext d
    simp only [mem_filter, Nat.mem_divisors, I, mem_Icc]
    constructor
    · rintro ⟨⟨h1, _⟩, h2⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos h1 hm1, (Nat.le_of_dvd hm1 h1).trans (mem_Icc.1 hm).2⟩, h1, h2⟩
    · rintro ⟨_, h1, h2⟩; exact ⟨⟨h1, by omega⟩, h2⟩
  rw [hDsum, sq, sum_mul_sum]
  by_cases hc : m ∈ Ioc ⌊max U (B / 2)⌋₊ ⌊B⌋₊ ∧ Odd m
  · rw [if_pos hc.1, if_pos hc.2]
    have hmB : B / 2 < m := by
      have := (Nat.floor_lt (le_max_of_le_left hU.le)).1 (mem_Ioc.1 hc.1).1
      exact lt_of_le_of_lt (le_max_right _ _) this
    refine sum_congr rfl fun d₁ _ => sum_congr rfl fun d₂ _ => ?_
    by_cases hs : Squarefree d₁ ∧ Squarefree d₂
    · rw [ite_zero_mul_ite_zero]
      have ho := hc.2
      exact if_congr (by tauto) rfl rfl
    · have : (μ d₁ : ℝ) * μ d₂ = 0 := by
        rcases not_and_or.1 hs with h | h <;>
          simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]
      split_ifs <;> simp_all
  · rw [show ∀ t : ℝ, (if m ∈ Ioc ⌊max U (B / 2)⌋₊ ⌊B⌋₊ then (if Odd m then t else 0) else 0) = 0
      from fun t => by
        split_ifs with h1 h2
        · exact absurd ⟨h1, h2⟩ hc
        · rfl
        · rfl]
    symm
    refine sum_eq_zero fun d₁ _ => sum_eq_zero fun d₂ _ => if_neg ?_
    rintro ⟨ho, hmB, hd₁, -, hU₁, -⟩
    apply hc
    refine ⟨?_, ho⟩
    rw [mem_Ioc, Nat.floor_lt (le_max_of_le_left hU.le)]
    refine ⟨max_lt ?_ hmB, (mem_Icc.1 hm).2⟩
    exact lt_of_lt_of_le hU₁ (by exact_mod_cast Nat.le_of_dvd hm1 hd₁)

theorem mem_rrange {B U : ℝ} (hU : 0 < U) {s r₁ r₂ l : ℕ} (hs : 1 ≤ s) (hr₁ : 1 ≤ r₁)
    (h₂ : U < (r₂ : ℝ) * l) (hB : (s * r₁ * r₂ * l : ℝ) ≤ B) : r₁ ∈ Icc 1 ⌊B / U / s⌋₊ := by
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have h1 : (0 : ℝ) < r₁ := by exact_mod_cast hr₁
  refine mem_Icc.2 ⟨hr₁, Nat.le_floor ?_⟩
  rw [div_div, le_div_iff₀ (by positivity)]
  have : (s : ℝ) * r₁ * U ≤ s * r₁ * (r₂ * l) := by gcongr
  nlinarith

/-- The right side of [H, (5.8)] as a sum over quadruples `(s, r₁, r₂, l)`. -/
theorem sum_innerS_eq {B U : ℝ} (hB : 0 < B) (hU : 1 ≤ U) :
    ∑ s ∈ (Icc 1 ⌊B⌋₊).filter Odd, innerS B U s =
    ∑ q ∈ (Icc 1 ⌊B⌋₊ ×ˢ Icc 1 ⌊B⌋₊ ×ˢ Icc 1 ⌊B⌋₊ ×ˢ Icc 1 ⌊B⌋₊).filter
      (fun q : ℕ × ℕ × ℕ × ℕ => Odd q.1 ∧ Nat.Coprime q.2.1 q.2.2.1 ∧ Odd (q.2.1 * q.2.2.1) ∧
        Squarefree q.2.1 ∧ Squarefree q.2.2.1 ∧ Squarefree q.2.2.2 ∧
        Nat.Coprime q.2.2.2 (2 * (q.2.1 * q.2.2.1)) ∧
        U < (q.2.1 : ℝ) * q.2.2.2 ∧ U < (q.2.2.1 : ℝ) * q.2.2.2 ∧
        B / 2 < (q.1 : ℝ) * q.2.1 * q.2.2.1 * q.2.2.2 ∧ (q.1 * q.2.1 * q.2.2.1 * q.2.2.2 : ℝ) ≤ B),
      (μ q.2.1 : ℝ) * μ q.2.2.1 := by
  have hU0 : 0 < U := by linarith
  set I := Icc 1 ⌊B⌋₊
  rw [sum_filter, sum_filter, sum_product]
  refine sum_congr rfl fun s hs => ?_
  simp only [sum_product]
  have hs1 : 1 ≤ s := (mem_Icc.1 hs).1
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs1
  by_cases ho : Odd s
  swap
  · rw [if_neg ho]; symm
    exact sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => if_neg (by tauto)
  rw [if_pos ho, innerS]
  have hJ : Icc 1 ⌊B / U / s⌋₊ ⊆ I := by
    refine Icc_subset_Icc le_rfl (Nat.floor_le_floor ?_)
    rw [div_div, div_le_iff₀ (by positivity)]
    have hs1' : (1 : ℝ) ≤ s := by exact_mod_cast hs1
    have : (1 : ℝ) ≤ U * s := by nlinarith
    nlinarith
  rw [sum_eq_sum_ite_of_subset hJ]
  refine sum_congr rfl fun r₁ hr₁ => ?_
  have h1 := (mem_Icc.1 hr₁).1
  by_cases hJ₁ : r₁ ∈ Icc 1 ⌊B / U / s⌋₊
  swap
  · rw [if_neg hJ₁]; symm
    refine sum_eq_zero fun r₂ hr₂ => sum_eq_zero fun l hl => if_neg ?_
    rintro ⟨-, -, -, -, -, -, -, -, hU₂, -, hB'⟩
    exact hJ₁ (mem_rrange hU0 hs1 h1 hU₂ hB')
  rw [if_pos hJ₁, sum_eq_sum_ite_of_subset hJ]
  refine sum_congr rfl fun r₂ hr₂ => ?_
  have h2 := (mem_Icc.1 hr₂).1
  have hL : Ioc ⌊aL (B / U / s) (B / s) r₁ r₂⌋₊ ⌊bL (B / s) r₁ r₂⌋₊ ⊆ I := by
    intro l hl
    have hl' := (mem_lrange hB hU0 hs1 h1 h2).1 hl
    have hl1 : 1 ≤ l := by have := (mem_Ioc.1 hl).1; omega
    refine mem_Icc.2 ⟨hl1, Nat.le_floor ?_⟩
    have : (l : ℝ) ≤ s * r₁ * r₂ * l := by
      have : (1 : ℝ) ≤ s * r₁ * r₂ := by
        have : (1 : ℕ) ≤ s * r₁ * r₂ := Nat.one_le_iff_ne_zero.2 (by positivity)
        exact_mod_cast this
      nlinarith [show (0 : ℝ) ≤ l from Nat.cast_nonneg l]
    linarith [hl'.2.2.2]
  by_cases hJ₂ : r₂ ∈ Icc 1 ⌊B / U / s⌋₊
  swap
  · rw [if_neg hJ₂]; symm
    refine sum_eq_zero fun l hl => if_neg ?_
    rintro ⟨-, -, -, -, -, -, -, hU₁, -, -, hB'⟩
    refine hJ₂ (mem_rrange hU0 hs1 h2 hU₁ ?_)
    calc (s * r₂ * r₁ * l : ℝ) = s * r₁ * r₂ * l := by ring
      _ ≤ B := hB'
  rw [if_pos hJ₂, cntSq_eq_sum, sum_eq_sum_ite_of_subset hL]
  by_cases hg : Nat.Coprime r₁ r₂ ∧ Odd (r₁ * r₂)
  swap
  · rw [if_neg hg]; symm
    exact sum_eq_zero fun l _ => if_neg (by tauto)
  rw [if_pos hg, mul_sum]
  refine sum_congr rfl fun l hl => ?_
  have hmem := mem_lrange (l := l) hB hU0 hs1 h1 h2
  by_cases hs : Squarefree r₁ ∧ Squarefree r₂
  · by_cases hl' : l ∈ Ioc ⌊aL (B / U / s) (B / s) r₁ r₂⌋₊ ⌊bL (B / s) r₁ r₂⌋₊
    · have := hmem.1 hl'
      rw [if_pos hl']
      by_cases hc : Squarefree l ∧ Nat.Coprime l (2 * (r₁ * r₂))
      · rw [if_pos hc, mul_one, if_pos]
        exact ⟨ho, hg.1, hg.2, hs.1, hs.2, hc.1, hc.2, this.1, this.2.1, this.2.2.1, this.2.2.2⟩
      · rw [if_neg hc, mul_zero, if_neg]
        rintro ⟨-, -, -, -, -, h5, h6, -⟩; exact hc ⟨h5, h6⟩
    · rw [if_neg hl', mul_zero, if_neg]
      rintro ⟨-, -, -, -, -, -, -, h7, h8, h9, h10⟩; exact hl' (hmem.2 ⟨h7, h8, h9, h10⟩)
  · have : (μ r₁ : ℝ) * μ r₂ = 0 := by
      rcases not_and_or.1 hs with h | h <;>
        simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]
    rw [this, zero_mul]
    split_ifs <;> simp_all

/-- The change of variables `(s, r₁, r₂, l) ↦ (s r₁ r₂ l, r₁ l, r₂ l)` between (5.7) and (5.8). -/
theorem quads_eq_triples {B U : ℝ} (hB : 0 < B) (_hU : 0 < U) :
    ∑ q ∈ (Icc 1 ⌊B⌋₊ ×ˢ Icc 1 ⌊B⌋₊ ×ˢ Icc 1 ⌊B⌋₊ ×ˢ Icc 1 ⌊B⌋₊).filter
      (fun q : ℕ × ℕ × ℕ × ℕ => Odd q.1 ∧ Nat.Coprime q.2.1 q.2.2.1 ∧ Odd (q.2.1 * q.2.2.1) ∧
        Squarefree q.2.1 ∧ Squarefree q.2.2.1 ∧ Squarefree q.2.2.2 ∧
        Nat.Coprime q.2.2.2 (2 * (q.2.1 * q.2.2.1)) ∧
        U < (q.2.1 : ℝ) * q.2.2.2 ∧ U < (q.2.2.1 : ℝ) * q.2.2.2 ∧
        B / 2 < (q.1 : ℝ) * q.2.1 * q.2.2.1 * q.2.2.2 ∧ (q.1 * q.2.1 * q.2.2.1 * q.2.2.2 : ℝ) ≤ B),
      (μ q.2.1 : ℝ) * μ q.2.2.1 =
    ∑ p ∈ (Icc 1 ⌊B⌋₊ ×ˢ Icc 1 ⌊B⌋₊ ×ˢ Icc 1 ⌊B⌋₊).filter
      (fun p : ℕ × ℕ × ℕ => Odd p.1 ∧ B / 2 < p.1 ∧ p.2.1 ∣ p.1 ∧ p.2.2 ∣ p.1 ∧
        U < p.2.1 ∧ U < p.2.2 ∧ Squarefree p.2.1 ∧ Squarefree p.2.2),
      (μ p.2.1 : ℝ) * μ p.2.2 := by
  refine sum_nbij' (fun q => (q.1 * q.2.1 * q.2.2.1 * q.2.2.2, q.2.1 * q.2.2.2, q.2.2.1 * q.2.2.2))
    (fun p => (p.1 / Nat.lcm p.2.1 p.2.2, p.2.1 / Nat.gcd p.2.1 p.2.2,
      p.2.2 / Nat.gcd p.2.1 p.2.2, Nat.gcd p.2.1 p.2.2)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨s, r₁, r₂, l⟩ hq
    simp only [mem_filter, mem_product, mem_Icc] at hq ⊢
    obtain ⟨⟨⟨hs1, -⟩, ⟨hr₁, -⟩, ⟨hr₂, -⟩, ⟨hl1, -⟩⟩, ho, hcop, hodd, hsq₁, hsq₂, hsql, hcl,
      hU₁, hU₂, hB₁, hB₂⟩ := hq
    have hm1 : 1 ≤ s * r₁ * r₂ * l := Nat.one_le_iff_ne_zero.2 (by positivity)
    have hmN : s * r₁ * r₂ * l ≤ ⌊B⌋₊ := Nat.le_floor (by push_cast; exact hB₂)
    have hd₁ : r₁ * l ∣ s * r₁ * r₂ * l := ⟨s * r₂, by ring⟩
    have hd₂ : r₂ * l ∣ s * r₁ * r₂ * l := ⟨s * r₁, by ring⟩
    have hlo : Odd l := Nat.coprime_two_right.1 (hcl.coprime_dvd_right (dvd_mul_right 2 _))
    have hc₁ : Nat.Coprime r₁ l :=
      (hcl.coprime_dvd_right (Dvd.intro_left _ (by ring : 2 * r₂ * r₁ = 2 * (r₁ * r₂)))).symm
    have hc₂ : Nat.Coprime r₂ l :=
      (hcl.coprime_dvd_right (Dvd.intro_left _ (by ring : 2 * r₁ * r₂ = 2 * (r₁ * r₂)))).symm
    refine ⟨⟨⟨hm1, hmN⟩, ⟨Nat.one_le_iff_ne_zero.2 (by positivity),
      (Nat.le_of_dvd (by omega) hd₁).trans hmN⟩, ⟨Nat.one_le_iff_ne_zero.2 (by positivity),
      (Nat.le_of_dvd (by omega) hd₂).trans hmN⟩⟩, ?_, by push_cast; exact hB₁, hd₁, hd₂,
      by push_cast; exact hU₁, by push_cast; exact hU₂,
      Nat.squarefree_mul_iff.2 ⟨hc₁, hsq₁, hsql⟩, Nat.squarefree_mul_iff.2 ⟨hc₂, hsq₂, hsql⟩⟩
    rw [mul_assoc s, mul_assoc s]
    exact Nat.odd_mul.2 ⟨ho, Nat.odd_mul.2 ⟨hodd, hlo⟩⟩ |>.of_dvd_nat (by
      rw [← mul_assoc s, ← mul_assoc s, mul_assoc (s * r₁)])
  · rintro ⟨m, d₁, d₂⟩ hp
    simp only [mem_filter, mem_product, mem_Icc] at hp ⊢
    obtain ⟨⟨⟨hm1, hmN⟩, ⟨hd₁1, hd₁N⟩, ⟨hd₂1, hd₂N⟩⟩, ho, hB₁, hd₁, hd₂, hU₁, hU₂, hsq₁, hsq₂⟩ := hp
    have hg : 0 < Nat.gcd d₁ d₂ := Nat.gcd_pos_of_pos_left _ hd₁1
    obtain ⟨r₁, hr₁⟩ := Nat.gcd_dvd_left d₁ d₂
    obtain ⟨r₂, hr₂⟩ := Nat.gcd_dvd_right d₁ d₂
    set g := Nat.gcd d₁ d₂ with hgdef
    have hcop : Nat.Coprime r₁ r₂ := by
      have := Nat.coprime_div_gcd_div_gcd (m := d₁) (n := d₂) hg
      rwa [← hgdef, hr₁, hr₂, Nat.mul_div_cancel_left _ hg, Nat.mul_div_cancel_left _ hg] at this
    clear_value g
    subst hr₁ hr₂
    rw [Nat.mul_div_cancel_left _ hg, Nat.mul_div_cancel_left _ hg, Nat.lcm_mul_left,
      hcop.lcm_eq_mul]
    obtain ⟨s, rfl⟩ : g * (r₁ * r₂) ∣ m := by
      rw [← hcop.lcm_eq_mul, ← Nat.lcm_mul_left]; exact Nat.lcm_dvd hd₁ hd₂
    have hL0 : 0 < g * (r₁ * r₂) := by
      rcases Nat.eq_zero_or_pos (g * (r₁ * r₂)) with h | h
      · rw [h, zero_mul] at hm1; omega
      · exact h
    rw [Nat.mul_div_cancel_left _ hL0]
    have hr₁0 : 0 < r₁ := Nat.pos_of_ne_zero (by rintro rfl; simp at hd₁1)
    have hr₂0 : 0 < r₂ := Nat.pos_of_ne_zero (by rintro rfl; simp at hd₂1)
    have hs0 : 0 < s := Nat.pos_of_ne_zero (by rintro rfl; simp at hm1)
    have hsN : s ≤ ⌊B⌋₊ := le_trans (Nat.le_mul_of_pos_left s hL0) hmN
    have hsq₁' := Nat.squarefree_mul_iff.1 hsq₁
    have hsq₂' := Nat.squarefree_mul_iff.1 hsq₂
    have hodd' := Nat.odd_mul.1 ho
    have hgo := (Nat.odd_mul.1 hodd'.1).1
    have hro := (Nat.odd_mul.1 hodd'.1).2
    have hmeq : ((g * (r₁ * r₂) * s : ℕ) : ℝ) = (s : ℝ) * r₁ * r₂ * g := by push_cast; ring
    refine ⟨⟨⟨hs0, hsN⟩, ⟨hr₁0, le_trans (Nat.le_mul_of_pos_left _ hg) hd₁N⟩,
      ⟨hr₂0, le_trans (Nat.le_mul_of_pos_left _ hg) hd₂N⟩, ⟨hg, ?_⟩⟩, hodd'.2, hcop, hro,
      hsq₁'.2.2, hsq₂'.2.2, hsq₁'.2.1, ?_, ?_, ?_, ?_, ?_⟩
    · exact le_trans (Nat.le_mul_of_pos_right _ hr₁0) hd₁N
    · refine Nat.Coprime.mul_right (Nat.coprime_two_right.2 hgo) ?_
      exact Nat.Coprime.mul_right hsq₁'.1 hsq₂'.1
    · push_cast at hU₁; linarith
    · push_cast at hU₂; linarith
    · rw [← hmeq]; exact hB₁
    · rw [← hmeq]; exact (Nat.cast_le.2 hmN).trans (Nat.floor_le hB.le)
  · rintro ⟨s, r₁, r₂, l⟩ hq
    simp only [mem_filter, mem_product, mem_Icc] at hq
    obtain ⟨⟨-, ⟨hr₁, -⟩, ⟨hr₂, -⟩, ⟨hl1, -⟩⟩, -, hcop, -⟩ := hq
    have hl0 : 0 < l := hl1
    simp only [Nat.gcd_mul_right, hcop.gcd_eq_one, one_mul, Nat.lcm_mul_right, hcop.lcm_eq_mul,
      Nat.mul_div_cancel _ hl0]
    rw [show s * r₁ * r₂ * l = s * (r₁ * r₂ * l) by ring,
      Nat.mul_div_cancel _ (Nat.mul_pos (Nat.mul_pos hr₁ hr₂) hl0)]
  · rintro ⟨m, d₁, d₂⟩ hp
    simp only [mem_filter, mem_product, mem_Icc] at hp
    obtain ⟨⟨-, ⟨hd₁1, -⟩, -⟩, -, -, hd₁, hd₂, -⟩ := hp
    have hg : 0 < Nat.gcd d₁ d₂ := Nat.gcd_pos_of_pos_left _ hd₁1
    simp only [Prod.mk.injEq]
    refine ⟨?_, Nat.div_mul_cancel (Nat.gcd_dvd_left _ _), Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)⟩
    have hL : d₁ / Nat.gcd d₁ d₂ * (d₂ / Nat.gcd d₁ d₂) * Nat.gcd d₁ d₂ = Nat.lcm d₁ d₂ := by
      rw [mul_right_comm, Nat.div_mul_cancel (Nat.gcd_dvd_left _ _), Nat.lcm,
        Nat.mul_div_assoc _ (Nat.gcd_dvd_right _ _)]
    rw [show ∀ a b c e : ℕ, a * b * c * e = a * (b * c * e) from fun a b c e => by ring, hL,
      Nat.div_mul_cancel (Nat.lcm_dvd hd₁ hd₂)]
  · rintro ⟨s, r₁, r₂, l⟩ hq
    simp only [mem_filter, mem_product, mem_Icc] at hq
    obtain ⟨-, -, -, -, -, -, hsql, hcl, -⟩ := hq
    have hc₁ : Nat.Coprime r₁ l :=
      (hcl.coprime_dvd_right (Dvd.intro_left _ (by ring : 2 * r₂ * r₁ = 2 * (r₁ * r₂)))).symm
    have hc₂ : Nat.Coprime r₂ l :=
      (hcl.coprime_dvd_right (Dvd.intro_left _ (by ring : 2 * r₁ * r₂ = 2 * (r₁ * r₂)))).symm
    simp only
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hc₁,
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hc₂]
    have := ArithmeticFunction.moebius_sq_eq_one_of_squarefree hsql
    push_cast
    have h' : ((μ l : ℤ) : ℝ) ^ 2 = 1 := by exact_mod_cast this
    linear_combination (-(μ r₁ : ℝ) * μ r₂) * h'


/-- **The reduction [H, (5.7)–(5.8)]**: `S₁(U, W) = ∑_{s ≤ x/W odd} innerS(x/W, U, s)`. -/
theorem S1_eq {x U W : ℝ} (hx : 0 < x) (hW : 0 < W) (hU : 1 ≤ U) :
    S1 x U W = ∑ s ∈ (Icc 1 ⌊x / W⌋₊).filter Odd, innerS (x / W) U s := by
  rw [S1_eq_triples hx hW (by linarith), sum_innerS_eq (div_pos hx hW) hU,
    quads_eq_triples (div_pos hx hW) (by linarith)]

variable [Fact TernaryGoldbach.RamareMoebius] in
/-- **[H, (5.31)]**: `T₂(S) ≤ 0.37273` for `S ≥ 16` (`T2Bound.lean`: `T₂ ≈ ¼ ∫₁^S g₂(y)/y dy`, our
computations, and the mean-square bound for `g₂` beyond `10⁴`, `G2Tail.lean`). -/
theorem T2_le {S : ℝ} (hS : 16 ≤ S) : T2 S ≤ 0.37273 := T2_le' hS

variable [Fact TernaryGoldbach.RamareMoebius] in
theorem H2_ge {S : ℝ} : 4 / π ^ 2 * T2 S ≤ H2 S := by
  unfold H2
  split_ifs with h
  · have := le_max_left (T2 S) 0; have : (0 : ℝ) < 4 / π ^ 2 := by positivity
    nlinarith
  · have h1 := T2_le (not_lt.1 h)
    have hpi : (3.141592 : ℝ) < π := Real.pi_gt_d6
    have hpi2 : (9.8696 : ℝ) < π ^ 2 := by nlinarith
    calc 4 / π ^ 2 * T2 S ≤ 4 / π ^ 2 * 0.37273 := by gcongr
      _ ≤ 0.15107 := by rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith

/-- `(1 + 1/√2)(1 - 2^{-3/2})³ ≤ 1`. -/
theorem const_S1_le : (1 + 1 / √2) * (1 - 2 ^ (-(3 / 2) : ℝ)) ^ 3 ≤ 1 := by
  have h2 : (1.414 : ℝ) < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2' : √2 < 1.415 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have ha : (2 : ℝ) ^ (-(3 / 2) : ℝ) = 1 / (2 * √2) := by
    rw [rpow_neg (by norm_num), rpow_three_halves 2 (by norm_num), one_div]
  rw [ha]
  have hb : 0.3533 ≤ 1 / (2 * √2) := by rw [le_div_iff₀ (by positivity)]; nlinarith
  have hb' : 1 / (2 * √2) ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
  have hc : 1 + 1 / √2 ≤ 1.7073 := by
    have : 1 / √2 ≤ 0.7073 := by rw [div_le_iff₀ (by positivity)]; nlinarith
    linarith
  have hd : (1 - 1 / (2 * √2)) ^ 3 ≤ 0.6467 ^ 3 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 3
  have he : 0 ≤ (1 - 1 / (2 * √2)) ^ 3 := pow_nonneg (by linarith) 3
  calc (1 + 1 / √2) * (1 - 1 / (2 * √2)) ^ 3 ≤ 1.7073 * 0.6467 ^ 3 := by
        gcongr
    _ ≤ 1 := by norm_num

/-- The inner sum of (5.8) splits as the main term of (5.10) plus the sum bounded in
Lemma 5.1.1. -/
theorem innerS_sub {B U : ℝ} (s : ℕ) :
    innerS B U s - 4 * (B / s) / π ^ 2 * ∑ r₁ ∈ Icc 1 ⌊B / U / s⌋₊, ∑ r₂ ∈ Icc 1 ⌊B / U / s⌋₊,
        (if Nat.Coprime r₁ r₂ ∧ Odd (r₁ * r₂) then
          (μ r₁ : ℝ) * μ r₂ / ((σ 1 r₁ : ℝ) * σ 1 r₂) else 0) * wM (B / U / s) r₁ r₂ =
      ∑ r₁ ∈ Icc 1 ⌊B / U / s⌋₊, ∑ r₂ ∈ Icc 1 ⌊B / U / s⌋₊,
        (if Nat.Coprime r₁ r₂ ∧ Odd (r₁ * r₂) then
          (μ r₁ : ℝ) * μ r₂ * (cntSq (2 * (r₁ * r₂)) (aL (B / U / s) (B / s) r₁ r₂)
            (bL (B / s) r₁ r₂) - 4 * (B / s) / π ^ 2 / ((σ 1 r₁ : ℝ) * σ 1 r₂) *
              wM (B / U / s) r₁ r₂) else 0) := by
  rw [innerS, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun r₁ _ => ?_
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun r₂ _ => ?_
  split_ifs
  · ring
  · ring

variable [Fact TernaryGoldbach.RamareMoebius] in
/-- **[H, (5.34)]**: for `x, W > 0` and `U ≥ 1`,
`S₁(U, W) ≤ (x/W) H₂(x/(WU)) + 1.27 ζ(3/2)³ x^{3/2}/(W^{3/2} U)`. -/
theorem S1_bound {x U W : ℝ} (hx : 0 < x) (hW : 0 < W) (hU : 1 ≤ U) :
    S1 x U W ≤ x / W * H2 (x / (W * U)) +
      1.27 * (riemannZeta (3 / 2)).re ^ 3 * x ^ (3 / 2 : ℝ) / (W ^ (3 / 2 : ℝ) * U) := by
  have hU0 : 0 < U := by linarith
  have hB : 0 < x / W := div_pos hx hW
  set B := x / W with hBdef
  set S := B / U with hSdef
  have hS : x / (W * U) = S := by rw [hSdef, hBdef, div_div]
  rw [hS, S1_eq hx hW hU]
  set ζ := (riemannZeta (3 / 2)).re
  set c : ℝ := 1 - 2 ^ (-(3 / 2) : ℝ)
  set E := 1.27 * (1 + 1 / √2) * (c * ζ) ^ 2
  set main : ℕ → ℝ := fun s => 4 * (B / s) / π ^ 2 * ∑ r₁ ∈ Icc 1 ⌊B / U / s⌋₊,
    ∑ r₂ ∈ Icc 1 ⌊B / U / s⌋₊, (if Nat.Coprime r₁ r₂ ∧ Odd (r₁ * r₂) then
      (μ r₁ : ℝ) * μ r₂ / ((σ 1 r₁ : ℝ) * σ 1 r₂) else 0) * wM (B / U / s) r₁ r₂
  set I := Icc 1 ⌊B⌋₊
  -- Each inner sum is its main term plus an error.
  have hs_err : ∀ s ∈ I.filter Odd, innerS B U s ≤ main s + E * (B / U / s) * √(B / s) := by
    intro s hs
    have hs1 : 1 ≤ s := (mem_Icc.1 (mem_filter.1 hs).1).1
    have hs0 : (0 : ℝ) < s := by exact_mod_cast hs1
    have h := lemma_5_1_1 (y := B / U / s) (z := B / s) (by positivity) (by positivity)
    rw [← innerS_sub] at h
    have := (abs_le.1 h).2
    simp only [main, E, c, ζ]; linarith
  have hmain : ∑ s ∈ I.filter Odd, main s = 4 * B / π ^ 2 * T2 S := by
    have hsub : (Icc 1 ⌊S⌋₊).filter Odd ⊆ I.filter Odd := by
      refine filter_subset_filter _ (Icc_subset_Icc le_rfl (Nat.floor_le_floor ?_))
      rw [hSdef, div_le_iff₀ hU0]; nlinarith
    rw [← sum_subset hsub]
    · rw [T2, ← sum_filter, mul_sum]
      refine sum_congr rfl fun s hs => ?_
      have hs1 : 1 ≤ s := (mem_Icc.1 (mem_filter.1 hs).1).1
      have hs0 : (0 : ℝ) < s := by exact_mod_cast hs1
      have hy : 0 < B / U / s := by positivity
      simp only [main]
      rw [show (fun u : ℝ => g2 (u * S / s)) = fun u => g2 (u * (B / U / s)) by
        ext u; rw [hSdef, mul_div_assoc], integral_g2 hy]
      field_simp
    · intro s hs hs'
      have hs1 : 1 ≤ s := (mem_Icc.1 (mem_filter.1 hs).1).1
      have hlt : S < s := by
        by_contra h; push Not at h
        exact hs' (mem_filter.2 ⟨mem_Icc.2 ⟨hs1, Nat.le_floor h⟩, (mem_filter.1 hs).2⟩)
      have hy : ⌊B / U / s⌋₊ = 0 := by
        rw [Nat.floor_eq_zero, ← hSdef, div_lt_one (by positivity)]; exact hlt
      simp only [main, hy]; simp
  have herr : ∑ s ∈ I.filter Odd, E * (B / U / s) * √(B / s) ≤ E * (B / U) * √B * (c * ζ) := by
    have hE : 0 ≤ E := by positivity
    calc ∑ s ∈ I.filter Odd, E * (B / U / s) * √(B / s)
        = E * (B / U) * √B * ∑ s ∈ I.filter Odd, 1 / (s : ℝ) ^ (3 / 2 : ℝ) := by
          rw [mul_sum]
          refine sum_congr rfl fun s hs => ?_
          have hs0 : (0 : ℝ) < s := by exact_mod_cast (mem_Icc.1 (mem_filter.1 hs).1).1
          rw [rpow_three_halves _ hs0.le, sqrt_div' _ hs0.le]
          have : 0 < √(s : ℝ) := sqrt_pos.2 hs0
          field_simp
      _ ≤ E * (B / U) * √B * (c * ζ) := by
          gcongr
          exact sum_odd_rpow_le_zeta _
  have hζ : 0 ≤ ζ := zeta_three_halves_nonneg
  have hc : 0 ≤ c := one_sub_two_rpow_pos.le
  have hconst : E * (c * ζ) ≤ 1.27 * ζ ^ 3 := by
    have := const_S1_le
    calc E * (c * ζ) = 1.27 * ((1 + 1 / √2) * c ^ 3) * ζ ^ 3 := by simp only [E]; ring
      _ ≤ 1.27 * 1 * ζ ^ 3 := by gcongr
      _ = 1.27 * ζ ^ 3 := by ring
  have hpow : x ^ (3 / 2 : ℝ) / (W ^ (3 / 2 : ℝ) * U) = B / U * √B := by
    rw [← div_div, ← div_rpow hx.le hW.le, ← hBdef, rpow_three_halves _ hB.le]; ring
  calc ∑ s ∈ I.filter Odd, innerS B U s
      ≤ ∑ s ∈ I.filter Odd, (main s + E * (B / U / s) * √(B / s)) := sum_le_sum hs_err
    _ = 4 * B / π ^ 2 * T2 S + ∑ s ∈ I.filter Odd, E * (B / U / s) * √(B / s) := by
        rw [sum_add_distrib, hmain]
    _ ≤ B * H2 S + 1.27 * ζ ^ 3 * x ^ (3 / 2 : ℝ) / (W ^ (3 / 2 : ℝ) * U) := by
        have h1 : 4 * B / π ^ 2 * T2 S ≤ B * H2 S := by
          have := H2_ge (S := S)
          calc 4 * B / π ^ 2 * T2 S = B * (4 / π ^ 2 * T2 S) := by ring
            _ ≤ B * H2 S := by gcongr
        have h2 : E * (B / U) * √B * (c * ζ) ≤ 1.27 * ζ ^ 3 * x ^ (3 / 2 : ℝ) /
            (W ^ (3 / 2 : ℝ) * U) := by
          rw [mul_div_assoc, hpow]
          have : 0 ≤ B / U * √B := by positivity
          calc E * (B / U) * √B * (c * ζ) = E * (c * ζ) * (B / U * √B) := by ring
            _ ≤ 1.27 * ζ ^ 3 * (B / U * √B) := by gcongr
        linarith

end TernaryGoldbach.MinorArcs
-- ==== MinorArcs/TypeIIReduction.lean ====

/-!
# Type II sums: reduction to `S₁`, `S₂` [H, (5.2)–(5.5)]

* `eta2_eq_integral`: `η₂(mn/x) = 4 ∫ 1[x/2W < m ≤ x/W, W/2 < n ≤ W] dW/W` [H, (5.2)];
* `typeII_eq_integral`: `S_{II} = 4 ∫_V^{x/U} IIsum(W) dW/W` [H, (5.3)];
* `norm_IIsum_le`: Cauchy–Schwarz, `|IIsum(W)| ≤ √S₁ (√S₂ + √S₃)` [H, (5.4)–(5.5)], with
  [H, (5.5)] (`ψ(y) - θ(y) < 1.4262 √y`, [RS62, Thm. 13]) for `S₃`;
* `norm_typeII_le`: `|S_{II}| ≤ 4 ∫_V^{x/U} g(W) dW/W` for any integrable majorant `g`.
-/

open Real Finset MeasureTheory
open ArithmeticFunction (vonMangoldt moebius)
open scoped ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius
open TernaryGoldbach.Helfgott (eta2)

namespace TernaryGoldbach.MinorArcs

/-- `η₂(y) = 4 log(hi/lo)` with `lo = max(1/(2y), 1)`, `hi = min(1/y, 2)` (scaled by `n`). -/
theorem eta2_eq_log {x : ℝ} (hx : 0 < x) {m n : ℝ} (hm : 0 < m) (hn : 0 < n) :
    (max (x / (2 * m)) n < min (x / m) (2 * n) →
      eta2 (m * n / x) = 4 * (Real.log (min (x / m) (2 * n)) - Real.log (max (x / (2 * m)) n))) ∧
    (min (x / m) (2 * n) ≤ max (x / (2 * m)) n → eta2 (m * n / x) = 0) := by
  set y := m * n / x with hy
  have hy0 : 0 < y := by positivity
  have hxm : x / m = n / y := by rw [hy]; field_simp
  have hx2m : x / (2 * m) = n / (2 * y) := by rw [hy]; field_simp
  rw [hxm, hx2m]
  constructor
  · intro h
    have hy1 : y < 1 := by
      by_contra h'; push Not at h'
      have : n / y ≤ n := div_le_self hn.le h'
      have := lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le h (min_le_left _ _)); linarith
    have hy4 : 1 / 4 < y := by
      by_contra h'; push Not at h'
      have h1 : 2 * n ≤ n / (2 * y) := by rw [le_div_iff₀ (by positivity)]; nlinarith
      have := lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le h (min_le_right _ _)); linarith
    unfold eta2
    rw [if_pos hy0]
    rcases le_total y (1 / 2) with h2 | h2
    · have e1 : max (n / (2 * y)) n = n / (2 * y) :=
        max_eq_left (by rw [le_div_iff₀ (by positivity)]; nlinarith)
      have e2 : min (n / y) (2 * n) = 2 * n :=
        min_eq_right (by rw [le_div_iff₀ hy0]; nlinarith)
      have hl : Real.log (2 * y) ≤ 0 := Real.log_nonpos (by positivity) (by linarith)
      have l1 : Real.log (2 * y) = Real.log 2 + Real.log y := Real.log_mul (by norm_num) hy0.ne'
      have l2 : Real.log (2 * n) = Real.log 2 + Real.log n := Real.log_mul two_ne_zero hn.ne'
      have l3 : Real.log (n / (2 * y)) = Real.log n - (Real.log 2 + Real.log y) := by
        rw [Real.log_div hn.ne' (by positivity), l1]
      have l4 : Real.log (1 / 4) = -2 * Real.log 2 := by
        rw [one_div, Real.log_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
      have l5 := Real.log_lt_log (by norm_num) hy4
      rw [e1, e2, abs_of_nonpos hl, l1, l2, l3, max_eq_left (by linarith)]; ring
    · have e1 : max (n / (2 * y)) n = n :=
        max_eq_right (by rw [div_le_iff₀ (by positivity)]; nlinarith)
      have e2 : min (n / y) (2 * n) = n / y :=
        min_eq_left (by rw [div_le_iff₀ hy0]; nlinarith)
      have hl : 0 ≤ Real.log (2 * y) := Real.log_nonneg (by linarith)
      have l1 : Real.log (2 * y) = Real.log 2 + Real.log y := Real.log_mul (by norm_num) hy0.ne'
      have l3 : Real.log (n / y) = Real.log n - Real.log y := Real.log_div hn.ne' hy0.ne'
      have : Real.log y < 0 := Real.log_neg hy0 hy1
      rw [e1, e2, abs_of_nonneg hl, l1, l3, max_eq_left (by linarith)]; ring
  · intro h
    apply Helfgott.eta2_eq_zero
    rintro ⟨h1, h2⟩
    have a1 : n / (2 * y) < n / y := div_lt_div_of_pos_left hn hy0 (by linarith)
    have a2 : n < n / y := by rw [lt_div_iff₀ hy0]; nlinarith
    have a3 : n / (2 * y) < 2 * n := by rw [div_lt_iff₀ (by positivity)]; nlinarith
    have : max (n / (2 * y)) n < min (n / y) (2 * n) :=
      max_lt (lt_min a1 a3) (lt_min a2 (by linarith))
    linarith

/-- **[H, (5.2)–(5.3)]**: `η₂(mn/x) = 4 ∫ 1[x/2W < m ≤ x/W, W/2 < n ≤ W] dW/W` (over any
`[A, B] ⊇ [max(x/2m, n), min(x/m, 2n)]`, `A > 0`). -/
theorem eta2_eq_integral {x : ℝ} (hx : 0 < x) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {A B : ℝ}
    (hA : 0 < A) (hAB : A ≤ B) (hAlo : A ≤ max (x / (2 * m)) n)
    (hhiB : min (x / m) (2 * n) ≤ B) :
    eta2 (m * n / x) = 4 * ∫ W in A..B,
      (if x / (2 * W) < m ∧ (m : ℝ) ≤ x / W ∧ W / 2 < n ∧ (n : ℝ) ≤ W then 1 / W else 0) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set lo := max (x / (2 * m)) (n : ℝ) with hlo
  set hi := min (x / m) (2 * (n : ℝ)) with hhi
  have hlo0 : 0 < lo := lt_of_lt_of_le hn0 (le_max_right _ _)
  -- Change the integrand off the countable set `{x/2m, x/m}`.
  have hae : ∫ W in A..B,
      (if x / (2 * W) < m ∧ (m : ℝ) ≤ x / W ∧ W / 2 < n ∧ (n : ℝ) ≤ W then 1 / W else 0) =
      ∫ W in A..B, (if lo ≤ W ∧ W < hi then 1 / W else 0) := by
    refine intervalIntegral.integral_congr_ae ?_
    have hc : ({x / (2 * m), x / m} : Set ℝ).Countable := (Set.toFinite _).countable
    filter_upwards [hc.ae_notMem volume] with W hW hWI
    rw [Set.uIoc_of_le hAB] at hWI
    have hW0 : 0 < W := lt_trans hA hWI.1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hW
    have c1 : x / (2 * W) < m ↔ x / (2 * m) ≤ W := by
      rw [div_lt_iff₀ (by positivity), div_le_iff₀ (by positivity)]
      constructor
      · intro h; linarith
      · intro h
        rcases h.lt_or_eq with h | h
        · linarith
        · exfalso; apply hW.1; field_simp; linarith
    have c2 : (m : ℝ) ≤ x / W ↔ W < x / m := by
      rw [le_div_iff₀ hW0, lt_div_iff₀ hm0]
      constructor
      · intro h
        rcases h.lt_or_eq with h | h
        · linarith
        · exfalso; apply hW.2; field_simp; linarith
      · intro h; linarith
    have c3 : W / 2 < n ↔ W < 2 * n := by constructor <;> intro h <;> linarith
    have hiff : (x / (2 * W) < m ∧ (m : ℝ) ≤ x / W ∧ W / 2 < n ∧ (n : ℝ) ≤ W) ↔
        (lo ≤ W ∧ W < hi) := by
      rw [c1, c2, c3, hlo, hhi, max_le_iff, lt_min_iff]; tauto
    exact if_congr hiff rfl rfl
  rw [hae]
  rcases lt_or_ge lo hi with hlh | hlh
  · rw [(eta2_eq_log hx hm0 hn0).1 hlh]
    congr 1
    set F : ℝ → ℝ := fun W => Real.log (max lo (min W hi))
    have hint : IntervalIntegrable (fun W => if lo ≤ W ∧ W < hi then 1 / W else 0) volume A B := by
      have : (fun W : ℝ => if lo ≤ W ∧ W < hi then 1 / W else 0) =
          (Set.Ico lo hi).indicator (fun W => 1 / W) := by
        ext W; simp [Set.indicator, Set.mem_Ico]
      rw [this, intervalIntegrable_iff_integrableOn_Icc_of_le hAB]
      refine IntegrableOn.indicator ?_ measurableSet_Ico
      refine ContinuousOn.integrableOn_Icc ?_
      exact continuousOn_const.div continuousOn_id fun W hW => (lt_of_lt_of_le hA hW.1).ne'
    rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hAB (f := F) ?_ ?_ hint]
    · simp only [F]
      rw [min_eq_right hhiB, max_eq_right hlh.le, max_eq_left (min_le_of_left_le hAlo)]
    · refine ContinuousOn.log ?_ fun W _ => (lt_of_lt_of_le hlo0 (le_max_left _ _)).ne'
      exact (continuous_const.max (continuous_id.min continuous_const)).continuousOn
    · intro W hW
      rcases lt_or_ge W lo with h1 | h1
      · rw [if_neg (by rintro ⟨h, -⟩; linarith)]
        refine (hasDerivWithinAt_const W _ (Real.log lo)).congr_of_eventuallyEq ?_ ?_
        · filter_upwards [Ioo_mem_nhdsGT h1] with W' hW'
          simp only [F]; rw [max_eq_left (min_le_of_left_le hW'.2.le)]
        · simp only [F]; rw [max_eq_left (min_le_of_left_le h1.le)]
      rcases lt_or_ge W hi with h2 | h2
      · rw [if_pos ⟨h1, h2⟩]
        have hW0 : 0 < W := lt_of_lt_of_le hlo0 h1
        refine ((Real.hasDerivAt_log hW0.ne').hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_).congr_deriv
          (one_div W).symm
        · filter_upwards [Ioo_mem_nhdsGT h2] with W' hW'
          simp only [F]; rw [min_eq_left hW'.2.le, max_eq_right (le_trans h1 hW'.1.le)]
        · simp only [F]; rw [min_eq_left h2.le, max_eq_right h1]
      · rw [if_neg (by rintro ⟨-, h⟩; linarith)]
        refine (hasDerivWithinAt_const W _ (Real.log hi)).congr_of_eventuallyEq ?_ ?_
        · filter_upwards [self_mem_nhdsWithin] with W' hW'
          simp only [F]; rw [min_eq_right (le_trans h2 (le_of_lt hW')), max_eq_right hlh.le]
        · simp only [F]; rw [min_eq_right h2, max_eq_right hlh.le]
  · rw [(eta2_eq_log hx hm0 hn0).2 hlh]
    have : (fun W : ℝ => if lo ≤ W ∧ W < hi then 1 / W else 0) = fun _ => 0 := by
      ext W; rw [if_neg]; rintro ⟨h1, h2⟩; linarith
    rw [this]; simp


/-- The indicator weight `1[x/2W < m ≤ x/W, W/2 < n ≤ W]/W`. -/
noncomputable def indW (x : ℝ) (m n : ℕ) (W : ℝ) : ℝ :=
  if x / (2 * W) < m ∧ (m : ℝ) ≤ x / W ∧ W / 2 < n ∧ (n : ℝ) ≤ W then 1 / W else 0

theorem indW_intervalIntegrable (x : ℝ) (m n : ℕ) {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B) :
    IntervalIntegrable (indW x m n) volume A B := by
  have : indW x m n = {W : ℝ | x / (2 * W) < m ∧ (m : ℝ) ≤ x / W ∧ W / 2 < n ∧ (n : ℝ) ≤ W}.indicator
      (fun W => 1 / W) := by
    ext W; simp [indW, Set.indicator]
  rw [this, intervalIntegrable_iff_integrableOn_Icc_of_le hAB]
  refine IntegrableOn.indicator ?_ ?_
  · exact ContinuousOn.integrableOn_Icc
      (continuousOn_const.div continuousOn_id fun W hW => (lt_of_lt_of_le hA hW.1).ne')
  · refine MeasurableSet.inter (measurableSet_lt
      (measurable_const.div (measurable_const.mul measurable_id)) measurable_const) ?_
    refine MeasurableSet.inter (measurableSet_le measurable_const
      (measurable_const.div measurable_id)) ?_
    exact MeasurableSet.inter (measurableSet_lt (measurable_id.div_const 2) measurable_const)
      (measurableSet_le measurable_const measurable_id)

theorem intervalIntegrable_ofReal_mul {f : ℝ → ℝ} {A B : ℝ} (h : IntervalIntegrable f volume A B)
    (c : ℂ) : IntervalIntegrable (fun W => c * (f W : ℂ)) volume A B :=
  ⟨h.1.ofReal.const_mul c, h.2.ofReal.const_mul c⟩

theorem intervalIntegrable_sum' {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ} {a b : ℝ}
    (h : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun W => ∑ i ∈ s, f i W) volume a b := by
  have := IntervalIntegrable.sum s h
  convert this using 1 <;> first | rfl | (ext W; simp [Finset.sum_apply]) | ring | simp_all

/-- `∑_{d | m, d > U} μ(d)`. -/
noncomputable def coefM (U m : ℕ) : ℂ := ∑ d ∈ m.divisors.filter (U < ·), (μ d : ℂ)

theorem coefM_eq_zero {U m : ℕ} (hm : m ≤ U) : coefM U m = 0 := by
  refine sum_eq_zero fun d hd => ?_
  simp only [mem_filter, Nat.mem_divisors] at hd
  have := Nat.le_of_dvd (by omega) hd.1.1; omega

open Classical in
/-- The integrand of [H, (5.3)]: `∑_{x/2W < m ≤ x/W odd} c_m ∑_{max(V, W/2) < n ≤ W odd}
Λ(n) e(αmn)`, `c_m = ∑_{d | m, d > U} μ(d)`. -/
noncomputable def IIsum (α x : ℝ) (U V : ℕ) (W : ℝ) : ℂ :=
  ∑ m ∈ Ioc ⌊x / (2 * W)⌋₊ ⌊x / W⌋₊, if Odd m then coefM U m *
    ∑ n ∈ Ioc ⌊max (V : ℝ) (W / 2)⌋₊ ⌊W⌋₊, (if Odd n then (Λ n : ℂ) * e (α * m * n) else 0) else 0

/-- **[H, (5.3)]**: `S_{II} = 4 ∫_V^{x/U} IIsum(W) dW/W`. -/
theorem typeII_eq_integral (α : ℝ) {x : ℝ} (hx : 0 < x) {U V : ℕ} (hU : 1 ≤ U) (hV : 1 ≤ V)
    (hVU : (V : ℝ) ≤ x / U) :
    typeII α x U V = 4 * ∫ W in (V : ℝ)..x / U, IIsum α x U V W / W := by
  set N := ⌊x⌋₊
  have hV0 : (0 : ℝ) < V := by exact_mod_cast hV
  have hU0 : (0 : ℝ) < U := by exact_mod_cast hU
  have hint : ∀ m n : ℕ, IntervalIntegrable (indW x m n) volume V (x / U) :=
    fun m n => indW_intervalIntegrable x m n hV0 hVU
  -- Step 1: insert the integral formula for `η₂`.
  have h1 : typeII α x U V = ∑ m ∈ Icc 1 N, ∑ n ∈ Icc 1 N,
      ∫ W in (V : ℝ)..x / U, ((if Odd m ∧ Odd n ∧ V < n then
        4 * coefM U m * (Λ n : ℂ) * e (α * m * n) else 0) * ((indW x m n W : ℝ) : ℂ)) := by
    rw [typeII]
    refine sum_congr rfl fun m hm => ?_
    have hm1 := (mem_Icc.1 hm).1
    split_ifs with hmo
    · rw [mul_sum]
      refine sum_congr rfl fun n hn => ?_
      have hn1 := (mem_Icc.1 hn).1
      rw [intervalIntegral.integral_const_mul]
      by_cases hc : Odd n ∧ V < n
      · rw [if_pos hc, if_pos ⟨hmo, hc⟩]
        by_cases hmU : m ≤ U
        · have h0 : (∑ d ∈ m.divisors.filter (U < ·), (μ d : ℂ)) = 0 := coefM_eq_zero hmU
          simp [h0, coefM_eq_zero hmU]
        · push Not at hmU
          have hmU' : (U : ℝ) < m := by exact_mod_cast hmU
          have hnV : (V : ℝ) < n := by exact_mod_cast hc.2
          rw [eta2_eq_integral hx hm1 hn1 hV0 hVU (le_trans hnV.le (le_max_right _ _))
            (le_trans (min_le_left _ _) (div_le_div_of_nonneg_left hx.le hU0 hmU'.le)),
            intervalIntegral.integral_ofReal]
          simp only [coefM, indW]; push_cast; ring
      · rw [if_neg hc, if_neg (fun h => hc h.2)]; simp
    · refine (sum_eq_zero fun n _ => ?_).symm
      rw [if_neg (fun h => hmo h.1)]; simp
  -- Step 2: swap sums and integral.
  rw [h1]
  have hF : ∀ m n : ℕ, IntervalIntegrable (fun W => (if Odd m ∧ Odd n ∧ V < n then
      4 * coefM U m * (Λ n : ℂ) * e (α * m * n) else 0) * ((indW x m n W : ℝ) : ℂ))
      volume V (x / U) := fun m n => intervalIntegrable_ofReal_mul (hint m n) _
  rw [sum_congr rfl fun m _ => (intervalIntegral.integral_finsetSum fun n _ => hF m n).symm,
    ← intervalIntegral.integral_finsetSum fun m _ => intervalIntegrable_sum' _ fun n _ => hF m n,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun W hW => ?_
  rw [Set.uIcc_of_le hVU] at hW
  have hW0 : 0 < W := lt_of_lt_of_le hV0 hW.1
  have hWx : W ≤ x := hW.2.trans (div_le_self hx.le (by exact_mod_cast hU))
  rw [IIsum, sum_div, mul_sum]
  have hIoc₁ : Ioc ⌊x / (2 * W)⌋₊ ⌊x / W⌋₊ ⊆ Icc 1 N := by
    intro m hm
    simp only [mem_Ioc] at hm
    refine mem_Icc.2 ⟨by omega, hm.2.trans (Nat.floor_le_floor ?_)⟩
    rw [div_le_iff₀ hW0]
    nlinarith [hW.1, show (1 : ℝ) ≤ V by exact_mod_cast hV]
  rw [← sum_subset hIoc₁]
  swap
  · intro m hm hm'
    refine sum_eq_zero fun n _ => ?_
    have : ¬ (x / (2 * W) < m ∧ (m : ℝ) ≤ x / W) := by
      rintro ⟨h1, h2⟩
      exact hm' (mem_Ioc.2 ⟨(Nat.floor_lt (by positivity)).2 h1, Nat.le_floor h2⟩)
    rw [show indW x m n W = 0 from if_neg (fun h => this ⟨h.1, h.2.1⟩)]; simp
  refine sum_congr rfl fun m hm => ?_
  simp only [mem_Ioc] at hm
  have hm1 : x / (2 * W) < m := (Nat.floor_lt (by positivity)).1 hm.1
  have hm2 : (m : ℝ) ≤ x / W := (Nat.le_floor_iff (by positivity)).1 hm.2
  have hIoc₂ : Ioc ⌊max (V : ℝ) (W / 2)⌋₊ ⌊W⌋₊ ⊆ Icc 1 N := by
    intro n hn
    simp only [mem_Ioc] at hn
    exact mem_Icc.2 ⟨by omega, hn.2.trans (Nat.floor_le_floor hWx)⟩
  split_ifs with hmo
  · rw [mul_sum, sum_div, mul_sum, ← sum_subset hIoc₂]
    · refine sum_congr rfl fun n hn => ?_
      simp only [mem_Ioc] at hn
      have hn1 := (Nat.floor_lt (by positivity)).1 hn.1
      have hn2 : (n : ℝ) ≤ W := (Nat.le_floor_iff hW0.le).1 hn.2
      have hnV : V < n := by
        have : (V : ℝ) < n := lt_of_le_of_lt (le_max_left _ _) hn1
        exact_mod_cast this
      have hnW : W / 2 < n := lt_of_le_of_lt (le_max_right _ _) hn1
      rw [show indW x m n W = 1 / W from if_pos ⟨hm1, hm2, hnW, hn2⟩]
      by_cases hno : Odd n
      · rw [if_pos ⟨hmo, hno, hnV⟩, if_pos hno]; push_cast; field_simp
      · rw [if_neg (fun h => hno h.2.1), if_neg hno]; simp
    · intro n hn hn'
      have : ¬ (V < n ∧ W / 2 < n ∧ (n : ℝ) ≤ W) := by
        rintro ⟨h1, h2, h3⟩
        refine hn' (mem_Ioc.2 ⟨(Nat.floor_lt (by positivity)).2 (max_lt ?_ h2), Nat.le_floor h3⟩)
        exact_mod_cast h1
      by_cases hc : Odd m ∧ Odd n ∧ V < n
      · rw [if_pos hc, show indW x m n W = 0 from if_neg (fun h => this ⟨hc.2.2, h.2.2⟩)]; simp
      · rw [if_neg hc]; simp
  · rw [sum_eq_zero fun n _ => by rw [if_neg (fun h => hmo h.1)]; simp]; simp


/-! ### Cauchy–Schwarz [H, (5.4)–(5.5)] -/

theorem sum_Ioc_int_eq_nat {A B : ℝ} (hA : 0 ≤ A) (f : ℤ → ℝ) :
    ∑ m ∈ Ioc ⌊A⌋ ⌊B⌋, f m = ∑ m ∈ Ioc ⌊A⌋₊ ⌊B⌋₊, f m := by
  have h1 : (⌊A⌋₊ : ℤ) = ⌊A⌋ := Int.natCast_floor_eq_floor hA
  have h2 : ⌊B⌋ ≤ (⌊B⌋₊ : ℤ) := by
    rcases le_or_gt 0 B with hB | hB
    · rw [Int.natCast_floor_eq_floor hB]
    · have : ⌊B⌋ < 0 := Int.floor_lt.2 (by simpa using hB)
      omega
  have h3 : ∀ n : ℕ, ⌊A⌋₊ < n → n ≤ ⌊B⌋₊ → (n : ℤ) ≤ ⌊B⌋ := by
    intro n hn1 hn2
    have hB : 0 ≤ B := by
      by_contra h; push Not at h
      rw [Nat.floor_of_nonpos h.le] at hn2; omega
    rw [← Int.natCast_floor_eq_floor hB]; exact_mod_cast hn2
  refine sum_nbij' (fun m => m.toNat) (fun n => (n : ℤ)) (fun m hm => ?_) (fun n hn => ?_)
    (fun m hm => ?_) (fun n _ => by simp) (fun m hm => ?_)
  · simp only [mem_Ioc] at hm ⊢; omega
  · simp only [mem_Ioc] at hn ⊢; exact ⟨by omega, h3 n hn.1 hn.2⟩
  · simp only [mem_Ioc] at hm; omega
  · simp only [mem_Ioc] at hm
    rw [Int.toNat_of_nonneg (by omega)]

variable [Fact TernaryGoldbach.PlattGRH] in
/-- [H, (5.4)–(5.5)]: `|IIsum(W)| ≤ √S₁(U, W) (√S₂(U', W', W) + √S₃(W))` with
`U' = max(U, x/2W)`, `W' = max(V, W/2)`, `S₃(W) ≤ (x/2W + 1)(1.4262 √W)²` ([RS62, Thm. 13]). -/
theorem norm_IIsum_le (α : ℝ) {x : ℝ} (hx : 0 < x) {U V : ℕ} (hV : 2 ≤ V) {W : ℝ} (hW : 0 < W) :
    ‖IIsum α x U V W‖ ≤ √(S1 x U W) * (√(S2 α x (max U (x / (2 * W))) (max V (W / 2)) W) +
      √((x / (2 * W) + 1) * (1.4262 ^ 2 * W))) := by
  set W' := max (V : ℝ) (W / 2)
  set U' := max (U : ℝ) (x / (2 * W))
  set R := (Ioc ⌊U'⌋₊ ⌊x / W⌋₊).filter Odd
  set P : ℕ → ℂ := fun m => primeExpSum W' W (α * m)
  set Q : ℕ → ℂ := fun m => ∑ n ∈ Ioc ⌊W'⌋₊ ⌊W⌋₊,
    (if n.Prime then 0 else if Odd n then (Λ n : ℂ) * e (α * m * n) else 0)
  set c : ℕ → ℝ := fun m => ∑ d ∈ m.divisors.filter (U < ·), (μ d : ℝ)
  have hW'2 : (2 : ℝ) ≤ W' := le_trans (by exact_mod_cast hV) (le_max_left _ _)
  -- `IIsum = ∑_{m ∈ R} c_m (P_m + Q_m)`.
  have hT : ∀ m : ℕ, (∑ n ∈ Ioc ⌊W'⌋₊ ⌊W⌋₊, (if Odd n then (Λ n : ℂ) * e (α * m * n) else 0)) =
      P m + Q m := by
    intro m
    simp only [P, Q, primeExpSum]
    rw [sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun n hn => ?_
    by_cases hp : n.Prime
    · have hn2 : 2 < n := by
        have := (Nat.floor_lt (by linarith)).1 (mem_Ioc.1 hn).1
        have : (2 : ℝ) < n := by linarith
        exact_mod_cast this
      have hodd : Odd n := hp.odd_of_ne_two (by omega)
      rw [if_pos hodd, if_pos hp, if_pos hp, add_zero, ArithmeticFunction.vonMangoldt_apply_prime hp]
    · rw [if_neg hp, if_neg hp, zero_add]
  have hII : IIsum α x U V W = ∑ m ∈ R, (c m : ℂ) * (P m + Q m) := by
    rw [IIsum, sum_filter]
    have hsub : Ioc ⌊U'⌋₊ ⌊x / W⌋₊ ⊆ Ioc ⌊x / (2 * W)⌋₊ ⌊x / W⌋₊ :=
      Ioc_subset_Ioc_left (Nat.floor_le_floor (le_max_right _ _))
    rw [← sum_subset hsub]
    · refine sum_congr rfl fun m _ => ?_
      split_ifs
      · rw [hT m]; simp only [coefM, c]; push_cast; rfl
      · rfl
    · intro m hm hm'
      have hmU : m ≤ U := by
        simp only [mem_Ioc] at hm hm'
        by_contra h; push Not at h
        apply hm' ⟨?_, hm.2⟩
        rw [Nat.floor_lt (by positivity)]
        exact max_lt (by exact_mod_cast h) ((Nat.floor_lt (by positivity)).1 hm.1)
      rw [coefM_eq_zero hmU]; simp
  -- Cauchy–Schwarz.
  have hS1 : ∑ m ∈ R, c m ^ 2 = S1 x U W := by
    rw [S1, sum_filter]
    refine sum_congr rfl fun m _ => ?_
    simp only [c, Nat.cast_lt]
  have hS2 : ∑ m ∈ R, ‖P m‖ ^ 2 = S2 α x U' W' W := by
    rw [S2, oddSqSum, sum_Ioc_int_eq_nat (le_trans (Nat.cast_nonneg U) (le_max_left _ _)),
      sum_filter]
    refine sum_congr rfl fun m _ => ?_
    simp only [P, Int.odd_coe_nat, Int.cast_natCast]
  have hQ : ∀ m, ‖Q m‖ ≤ 1.4262 * √W := by
    intro m
    refine (norm_sum_le _ _).trans ?_
    refine le_trans ?_ (Prelim.sum_vonMangoldt_nonprime_lt hW).le
    have hsub : Ioc ⌊W'⌋₊ ⌊W⌋₊ ⊆ Icc 1 ⌊W⌋₊ := fun n hn => by
      simp only [mem_Ioc] at hn; exact mem_Icc.2 ⟨by omega, hn.2⟩
    refine le_trans (sum_le_sum fun n _ => ?_) (sum_le_sum_of_subset_of_nonneg hsub
      fun n _ _ => by split_ifs <;> simp [ArithmeticFunction.vonMangoldt_nonneg])
    split_ifs with h1 h2
    · simp
    · rw [norm_mul, norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    · simp [ArithmeticFunction.vonMangoldt_nonneg]
  have hcard : (#R : ℝ) ≤ x / (2 * W) + 1 := by
    have h1 : #R ≤ #(Ioc ⌊x / (2 * W)⌋₊ ⌊x / W⌋₊) :=
      (card_filter_le _ _).trans (card_le_card (Ioc_subset_Ioc_left
        (Nat.floor_le_floor (le_max_right _ _))))
    rw [Nat.card_Ioc] at h1
    have h2 : (#R : ℝ) ≤ (⌊x / W⌋₊ : ℝ) - ⌊x / (2 * W)⌋₊ := by
      have := Nat.cast_le (α := ℝ) |>.2 h1
      push_cast [Nat.cast_sub (Nat.floor_le_floor (by
        rw [div_le_div_iff₀ (by positivity) hW]; nlinarith : x / (2 * W) ≤ x / W))] at this
      exact this
    have h3 := Nat.floor_le (div_nonneg hx.le hW.le)
    have h4 := Nat.lt_floor_add_one (x / (2 * W))
    have : x / W - x / (2 * W) = x / (2 * W) := by field_simp; ring
    linarith
  have hS3 : ∑ m ∈ R, ‖Q m‖ ^ 2 ≤ (x / (2 * W) + 1) * (1.4262 ^ 2 * W) := by
    calc ∑ m ∈ R, ‖Q m‖ ^ 2 ≤ ∑ m ∈ R, (1.4262 * √W) ^ 2 :=
          sum_le_sum fun m _ => pow_le_pow_left₀ (norm_nonneg _) (hQ m) 2
      _ = #R * (1.4262 ^ 2 * W) := by rw [sum_const, nsmul_eq_mul, mul_pow, sq_sqrt hW.le]
      _ ≤ _ := by gcongr
  rw [hII]
  calc ‖∑ m ∈ R, (c m : ℂ) * (P m + Q m)‖
      ≤ ∑ m ∈ R, |c m| * (‖P m‖ + ‖Q m‖) := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun m _ => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        gcongr; exact norm_add_le _ _
    _ = ∑ m ∈ R, |c m| * ‖P m‖ + ∑ m ∈ R, |c m| * ‖Q m‖ := by
        rw [← sum_add_distrib]; refine sum_congr rfl fun m _ => by ring
    _ ≤ √(∑ m ∈ R, |c m| ^ 2) * √(∑ m ∈ R, ‖P m‖ ^ 2) +
          √(∑ m ∈ R, |c m| ^ 2) * √(∑ m ∈ R, ‖Q m‖ ^ 2) :=
        add_le_add (Real.sum_mul_le_sqrt_mul_sqrt _ _ _) (Real.sum_mul_le_sqrt_mul_sqrt _ _ _)
    _ ≤ _ := by
        simp only [sq_abs]
        rw [hS1, hS2, ← mul_add]
        gcongr


variable [Fact TernaryGoldbach.PlattGRH] in
/-- **[H, (5.3)–(5.5)]**: `|S_{II}| ≤ 4 ∫_V^{x/U} g(W) dW/W` for any integrable `g` with
`√S₁(U, W) (√S₂(U', W', W) + √S₃(W)) ≤ g(W)` on `[V, x/U]` (`U' = max(U, x/2W)`,
`W' = max(V, W/2)`, `S₃(W) ≤ (x/2W + 1)(1.4262² W)`). -/
theorem norm_typeII_le (α : ℝ) {x : ℝ} (hx : 0 < x) {U V : ℕ} (hU : 1 ≤ U) (hV : 2 ≤ V)
    (hVU : (V : ℝ) ≤ x / U) {g : ℝ → ℝ}
    (hg : IntervalIntegrable (fun W => g W / W) volume V (x / U))
    (hbound : ∀ W ∈ Set.Icc (V : ℝ) (x / U),
      √(S1 x U W) * (√(S2 α x (max U (x / (2 * W))) (max V (W / 2)) W) +
        √((x / (2 * W) + 1) * (1.4262 ^ 2 * W))) ≤ g W) :
    ‖typeII α x U V‖ ≤ 4 * ∫ W in (V : ℝ)..x / U, g W / W := by
  have hV0 : (0 : ℝ) < V := by exact_mod_cast (by omega : 0 < V)
  rw [typeII_eq_integral α hx hU (by omega) hVU, norm_mul, Complex.norm_ofNat]
  gcongr
  refine intervalIntegral.norm_integral_le_of_norm_le hVU (Filter.Eventually.of_forall ?_) hg
  intro W hW
  have hW0 : 0 < W := lt_trans hV0 hW.1
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hW0]
  gcongr
  exact (norm_IIsum_le α hx hV hW0).trans (hbound W ⟨hW.1.le, hW.2⟩)

end TernaryGoldbach.MinorArcs
-- ==== MinorArcs/TypeIITools.lean ====

/-!
# Integrals for the Type II total [H, §6.2.3]
-/

open Real Finset MeasureTheory

namespace TernaryGoldbach.MinorArcs

/-- `∫_V^{x/U} H₂(x/WU) dW/W = ∫_1^{x/UV} H₂(s) ds/s ≤ 0.15107 log(x/UV) + 0.0231` ([H, (6.25)],
with the corrected (5.36)), and the integrand is integrable. -/
theorem integral_H2_comp {x U V : ℝ} (hx : 0 < x) (hU : 0 < U) (hV : 0 < V) (hVU : V ≤ x / U) :
    IntervalIntegrable (fun W => H2 (x / (W * U)) / W) volume V (x / U) ∧
    ∫ W in V..x / U, H2 (x / (W * U)) / W ≤ 0.15107 * Real.log (x / (U * V)) + 0.0231 := by
  set φ : ℝ → ℝ := fun W => x / (W * U)
  set φ' : ℝ → ℝ := fun W => -(x / (U * W ^ 2))
  set G : ℝ → ℝ := fun s => H2 s / s
  have hxU : 0 < x / U := by positivity
  have hmin : min V (x / U) = V := min_eq_left hVU
  have hmax : max V (x / U) = x / U := max_eq_right hVU
  have hcont : ContinuousOn φ (Set.uIcc V (x / U)) := by
    refine ContinuousOn.div continuousOn_const (continuousOn_id.mul continuousOn_const) ?_
    intro W hW; rw [Set.uIcc_of_le hVU] at hW
    exact (mul_pos (lt_of_lt_of_le hV hW.1) hU).ne'
  have hderiv : ∀ W ∈ Set.Ioo (min V (x / U)) (max V (x / U)), HasDerivAt φ (φ' W) W := by
    intro W hW
    rw [hmin, hmax] at hW
    have hW0 : 0 < W := lt_trans hV hW.1
    have := ((hasDerivAt_id W).mul_const U).inv (mul_pos hW0 hU).ne' |>.const_mul x
    convert this using 1 <;> try rfl
    have hU0 : U ≠ 0 := hU.ne'
    have hW0' : W ≠ 0 := hW0.ne'
    simp only [φ', id]
    field_simp
    try field_simp
  have hnonpos : ∀ W ∈ Set.Ioo (min V (x / U)) (max V (x / U)), φ' W ≤ 0 := by
    intro W _; simp only [φ']; have : 0 ≤ x / (U * W ^ 2) := by positivity
    linarith
  have hφV : φ V = x / (U * V) := by simp only [φ]; rw [mul_comm]
  have hφ1 : φ (x / U) = 1 := by simp only [φ]; field_simp
  have heq : ∀ W, 0 < W → H2 (x / (W * U)) / W = -((G ∘ φ) W * φ' W) := by
    intro W hW
    simp only [Function.comp, G, φ, φ']
    field_simp
  have hGint : IntervalIntegrable G volume (φ V) (φ (x / U)) := by
    rw [hφV, hφ1]; exact (intervalIntegrable_H2_div _).symm
  have hint1 := (intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonpos hcont hderiv hnonpos).2 hGint
  have hint : IntervalIntegrable (fun W => H2 (x / (W * U)) / W) volume V (x / U) := by
    refine hint1.neg.congr ?_
    rw [Set.uIoc_of_le hVU]
    intro W hW
    simp only [Pi.neg_apply]
    exact (heq W (lt_trans hV hW.1)).symm
  refine ⟨hint, ?_⟩
  have hI : ∫ W in V..x / U, H2 (x / (W * U)) / W = ∫ s in (1 : ℝ)..x / (U * V), G s := by
    rw [intervalIntegral.integral_congr (g := fun W => -((G ∘ φ) W * φ' W)) (fun W hW => by
        rw [Set.uIcc_of_le hVU] at hW; exact heq W (lt_of_lt_of_le hV hW.1)),
      intervalIntegral.integral_neg, intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos hcont hderiv hnonpos,
      hφV, hφ1, intervalIntegral.integral_symm, neg_neg]
  rw [hI]
  exact integral_H2_le (by rw [le_div_iff₀ (by positivity)]; rw [le_div_iff₀ hU] at hVU; linarith)


/-- `∫_a^b dW/(W log(W/c)) = log log(b/c) - log log(a/c)` for `0 < c < a ≤ b`. -/
theorem integral_inv_mul_log {c a b : ℝ} (hc : 0 < c) (hca : c < a) (hab : a ≤ b) :
    ∫ W in a..b, 1 / (W * Real.log (W / c)) =
      Real.log (Real.log (b / c)) - Real.log (Real.log (a / c)) := by
  have hpos : ∀ W ∈ Set.uIcc a b, 0 < W ∧ 0 < Real.log (W / c) := by
    intro W hW; rw [Set.uIcc_of_le hab] at hW
    have : c < W := lt_of_lt_of_le hca hW.1
    exact ⟨by linarith, Real.log_pos (by rw [one_lt_div hc]; exact this)⟩
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun W => Real.log (Real.log (W / c))) (fun W hW => ?_) ?_
  · obtain ⟨hW0, hL⟩ := hpos W hW
    have h1 : HasDerivAt (fun W => W / c) (1 / c) W := (hasDerivAt_id W).div_const c
    have h2 := (h1.log (by positivity)).log hL.ne'
    convert h2 using 1 <;> try rfl
    field_simp
  · refine ContinuousOn.intervalIntegrable ?_
    refine continuousOn_const.div (continuousOn_id.mul ?_) fun W hW => ?_
    · exact ContinuousOn.log (continuousOn_id.div_const c) fun W hW =>
        (div_pos (hpos W hW).1 hc).ne'
    · exact (mul_pos (hpos W hW).1 (hpos W hW).2).ne'

/-- `∫_a^b dW/(W √W) = 2/√a - 2/√b ≤ 2/√a`. -/
theorem integral_inv_mul_sqrt_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ W in a..b, 1 / (W * √W) ≤ 2 / √a := by
  have hpos : ∀ W ∈ Set.uIcc a b, 0 < W := by
    intro W hW; rw [Set.uIcc_of_le hab] at hW; exact lt_of_lt_of_le ha hW.1
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun W => -2 / √W)
    (f' := fun W => 1 / (W * √W)) (a := a) (b := b) (fun W hW => by
      have hW := hpos W hW
      have h1 := ((Real.hasDerivAt_sqrt hW.ne').inv (Real.sqrt_pos.2 hW).ne').const_mul (-2)
      convert h1 using 1 <;> try rfl
      have hsq : √W * √W = W := Real.mul_self_sqrt hW.le
      have hsp : (0 : ℝ) < √W := Real.sqrt_pos.2 hW
      field_simp
      try nlinarith [hsq])
    (ContinuousOn.intervalIntegrable (continuousOn_const.div
      (continuousOn_id.mul Real.continuous_sqrt.continuousOn)
      fun W hW => (mul_pos (hpos W hW) (Real.sqrt_pos.2 (hpos W hW))).ne'))
  rw [hI]
  have : 0 < √b := Real.sqrt_pos.2 (lt_of_lt_of_le ha hab)
  have : 0 < 2 / √b := by positivity
  have e1 : -2 / √b = -(2 / √b) := by ring
  have e2 : -2 / √a = -(2 / √a) := by ring
  rw [e1, e2]; linarith

/-- `∫_a^b dW/√W = 2√b - 2√a`. -/
theorem integral_inv_sqrt {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ W in a..b, 1 / √W = 2 * √b - 2 * √a := by
  have hpos : ∀ W ∈ Set.uIcc a b, 0 < W := by
    intro W hW; rw [Set.uIcc_of_le hab] at hW; exact lt_of_lt_of_le ha hW.1
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun W => 2 * √W)
    (fun W hW => ?_) ?_
  · have hW := hpos W hW
    convert (Real.hasDerivAt_sqrt hW.ne').const_mul 2 using 1 <;> try rfl
    have hsp : (0 : ℝ) < √W := Real.sqrt_pos.2 hW
    field_simp
  · exact ContinuousOn.intervalIntegrable (continuousOn_const.div
      Real.continuous_sqrt.continuousOn fun W hW => (Real.sqrt_pos.2 (hpos W hW)).ne')


/-- A crude form of [H, (6.22)]: for `ce ≤ a ≤ b`,
`∫_a^b dW/(√W √(log(W/c))) ≤ 2e√c + 4√(b/log(b/c))`. ([H] has `2.3 √(T/log T)` after a numerical
check; we split at `ce²` instead.) -/
theorem integral_inv_sqrt_log_le {c a b : ℝ} (hc : 0 < c) (hca : c * rexp 1 ≤ a) (hab : a ≤ b) :
    ∫ W in a..b, 1 / (√W * √(Real.log (W / c))) ≤
      2 * rexp 1 * √c + 4 * √(b / Real.log (b / c)) := by
  have he : 1 < rexp 1 := by have := Real.add_one_lt_exp (one_ne_zero); linarith
  have ha : 0 < a := lt_of_lt_of_le (by positivity) hca
  have hL1 : ∀ W, c * rexp 1 ≤ W → 1 ≤ Real.log (W / c) := by
    intro W hW
    rw [Real.le_log_iff_exp_le (div_pos (lt_of_lt_of_le (by positivity) hW) hc),
      le_div_iff₀ hc]; linarith
  set f : ℝ → ℝ := fun W => 1 / (√W * √(Real.log (W / c)))
  have hcontf : ContinuousOn f (Set.Icc a b) := by
    refine continuousOn_const.div (Real.continuous_sqrt.continuousOn.mul ?_) fun W hW => ?_
    · refine Real.continuous_sqrt.comp_continuousOn (ContinuousOn.log
        (continuousOn_id.div_const c) fun W hW => ?_)
      exact (div_pos (lt_of_lt_of_le ha hW.1) hc).ne'
    · have h1 := lt_of_lt_of_le ha hW.1
      have h2 := hL1 W (hca.trans hW.1)
      exact (mul_pos (Real.sqrt_pos.2 h1) (Real.sqrt_pos.2 (by linarith))).ne'
  set m := max a (min b (c * rexp 1 ^ 2))
  have ham : a ≤ m := le_max_left _ _
  have hmb : m ≤ b := max_le hab (min_le_left _ _)
  have hint : ∀ u v, a ≤ u → u ≤ v → v ≤ b → IntervalIntegrable f volume u v := fun u v hu huv hv =>
    (hcontf.mono (Set.Icc_subset_Icc hu hv)).intervalIntegrable_of_Icc huv
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint a m le_rfl ham hmb)
    (hint m b ham hmb le_rfl)]
  have hF0 : 0 ≤ 4 * √(b / Real.log (b / c)) := by positivity
  -- First piece: `f ≤ 1/√W`.
  have h1 : ∫ W in a..m, f W ≤ 2 * rexp 1 * √c := by
    calc ∫ W in a..m, f W ≤ ∫ W in a..m, 1 / √W := by
          refine intervalIntegral.integral_mono_on ham (hint a m le_rfl ham hmb) ?_ fun W hW => ?_
          · exact ContinuousOn.intervalIntegrable_of_Icc ham (continuousOn_const.div
              Real.continuous_sqrt.continuousOn fun W hW => (Real.sqrt_pos.2
                (lt_of_lt_of_le ha hW.1)).ne')
          · have hW0 := lt_of_lt_of_le ha hW.1
            have hL := hL1 W (hca.trans hW.1)
            simp only [f]
            rw [div_le_div_iff₀ (mul_pos (Real.sqrt_pos.2 hW0) (Real.sqrt_pos.2 (by linarith)))
              (Real.sqrt_pos.2 hW0), one_mul, one_mul]
            exact le_mul_of_one_le_right (Real.sqrt_nonneg _) (by
              rw [Real.one_le_sqrt]; exact hL)
      _ = 2 * √m - 2 * √a := integral_inv_sqrt ha ham
      _ ≤ 2 * rexp 1 * √c := by
          rcases le_or_gt (min b (c * rexp 1 ^ 2)) a with h | h
          · have : m = a := max_eq_left h
            rw [this]; simp; positivity
          · have : m = min b (c * rexp 1 ^ 2) := max_eq_right h.le
            have hm : √m ≤ √(c * rexp 1 ^ 2) := Real.sqrt_le_sqrt (this ▸ min_le_right _ _)
            rw [Real.sqrt_mul hc.le, Real.sqrt_sq (by positivity)] at hm
            have : 0 ≤ √a := Real.sqrt_nonneg a
            nlinarith
  -- Second piece: `f ≤ 4F'` with `F = √(W/log(W/c))`, valid for `log(W/c) ≥ 2`.
  have h2 : ∫ W in m..b, f W ≤ 4 * √(b / Real.log (b / c)) := by
    rcases hmb.eq_or_lt with heq | hlt
    · rw [heq, intervalIntegral.integral_same]; exact hF0
    have hm2 : c * rexp 1 ^ 2 ≤ m := by
      have : min b (c * rexp 1 ^ 2) = c * rexp 1 ^ 2 := by
        by_contra hne
        have : min b (c * rexp 1 ^ 2) = b := (min_choice _ _).resolve_right hne
        have := le_max_right a (min b (c * rexp 1 ^ 2)); linarith
      rw [← this]; exact le_max_right _ _
    have hL2 : ∀ W, m ≤ W → 2 ≤ Real.log (W / c) := by
      intro W hW
      rw [Real.le_log_iff_exp_le (div_pos (by nlinarith [Real.exp_pos 1]) hc), le_div_iff₀ hc,
        show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith
    set F : ℝ → ℝ := fun W => √(W / Real.log (W / c))
    set F' : ℝ → ℝ := fun W => (Real.log (W / c) - 1) / Real.log (W / c) ^ 2 /
      (2 * √(W / Real.log (W / c)))
    have hW0 : ∀ W, m ≤ W → 0 < W := fun W hW => lt_of_lt_of_le (lt_of_lt_of_le ha ham) hW
    have hderiv : ∀ W ∈ Set.uIcc m b, HasDerivAt F (F' W) W := by
      intro W hW; rw [Set.uIcc_of_le hmb] at hW
      have hW' := hW0 W hW.1
      have hL := hL2 W hW.1
      have hlog : HasDerivAt (fun W => Real.log (W / c)) (1 / W) W := by
        have h := ((hasDerivAt_id W).div_const c).log (div_pos hW' hc).ne'
        simp only [id] at h
        convert h using 1 <;> first | rfl | (field_simp) | ring | simp_all
      have hg := (hasDerivAt_id W).div hlog (by linarith)
      have hsq := hg.sqrt (div_pos hW' (by linarith)).ne'
      convert hsq using 1
      · ext y; simp [F]
      · simp only [F', id, Pi.div_apply]; field_simp
    have hcontF' : ContinuousOn F' (Set.uIcc m b) := by
      rw [Set.uIcc_of_le hmb]
      have hlogc : ContinuousOn (fun W => Real.log (W / c)) (Set.Icc m b) :=
        ContinuousOn.log (continuousOn_id.div_const c) fun W hW =>
          (div_pos (hW0 W hW.1) hc).ne'
      refine ContinuousOn.div (ContinuousOn.div (hlogc.sub continuousOn_const) (hlogc.pow 2)
        fun W hW => by have := hL2 W hW.1; positivity) (continuousOn_const.mul
          (Real.continuous_sqrt.comp_continuousOn (continuousOn_id.div hlogc fun W hW => by
            have := hL2 W hW.1; linarith))) fun W hW => ?_
      have := hL2 W hW.1; have := hW0 W hW.1
      have : 0 < √(W / Real.log (W / c)) := Real.sqrt_pos.2 (by positivity)
      positivity
    have hint' : IntervalIntegrable F' volume m b := hcontF'.intervalIntegrable
    calc ∫ W in m..b, f W ≤ ∫ W in m..b, 4 * F' W := by
          refine intervalIntegral.integral_mono_on hmb (hint m b ham hmb le_rfl)
            (hint'.const_mul 4) fun W hW => ?_
          have hW' := hW0 W hW.1
          have hL := hL2 W hW.1
          set L := Real.log (W / c)
          simp only [f, F']
          have hsW : 0 < √W := Real.sqrt_pos.2 hW'
          have hsL : 0 < √L := Real.sqrt_pos.2 (by linarith)
          have hsq : √(W / L) = √W / √L := Real.sqrt_div' W (by linarith)
          have hLL : √L * √L = L := Real.mul_self_sqrt (by linarith)
          rw [hsq]
          have e : 4 * ((L - 1) / L ^ 2 / (2 * (√W / √L))) = 2 * (L - 1) / (L * (√W * √L)) := by
            have key : ∀ (L s w : ℝ), 0 < s → 0 < w → s * s = L →
                4 * ((L - 1) / L ^ 2 / (2 * (w / s))) = 2 * (L - 1) / (L * (w * s)) := by
              intro L s w hs hw h; subst h; field_simp; ring
            exact key L (√L) (√W) hsL hsW hLL
          rw [e, div_le_div_iff₀ (mul_pos hsW hsL) (by positivity)]
          nlinarith [mul_pos hsW hsL]
      _ = 4 * (F b - F m) := by
          rw [intervalIntegral.integral_const_mul,
            intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint']
      _ ≤ 4 * √(b / Real.log (b / c)) := by
          have : 0 ≤ F m := Real.sqrt_nonneg _
          simp only [F] at this ⊢; linarith
  linarith

end TernaryGoldbach.MinorArcs
-- ==== MinorArcs/TypeIITotal.lean ====

variable [Fact TernaryGoldbach.PlattGRH]

/-!
# Type II total [H, §6.2.3]

* `norm_typeII_le'`: `|S_{II}| ≤ 4 ∫_V^{x/U} G(W) dW` for a pointwise majorant `W·G(W)` of
  `√S₁(√S₂ + √S₃)`;
* `pointwise_637`, `integral_G637_le`, **`typeII_637`**: our version of [H, (6.37)] (`q ≤ V/2e`,
  any `δ`), from (5.34) (`S1_bound`), (5.54) (`prop_5_2_4_e`), (2.19), (5.36), (5.37).
  Main term exactly [H]'s; secondary terms with cruder constants (see the docstring).
-/

open Real Finset MeasureTheory

namespace TernaryGoldbach.MinorArcs

/-- `norm_typeII_le` with the integrand `G = g/W` given directly. -/
theorem norm_typeII_le' (α : ℝ) {x : ℝ} (hx : 0 < x) {U V : ℕ} (hU : 1 ≤ U) (hV : 2 ≤ V)
    (hVU : (V : ℝ) ≤ x / U) {G : ℝ → ℝ} (hG : IntervalIntegrable G volume V (x / U))
    (hbound : ∀ W ∈ Set.Icc (V : ℝ) (x / U),
      √(S1 x U W) * (√(S2 α x (max U (x / (2 * W))) (max V (W / 2)) W) +
        √((x / (2 * W) + 1) * (1.4262 ^ 2 * W))) ≤ W * G W) :
    ‖typeII α x U V‖ ≤ 4 * ∫ W in (V : ℝ)..x / U, G W := by
  have hV0 : (0 : ℝ) < V := by exact_mod_cast (by omega : 0 < V)
  have heq : Set.EqOn G (fun W => W * G W / W) (Set.uIoc (V : ℝ) (x / U)) := by
    intro W hW; rw [Set.uIoc_of_le hVU] at hW
    have : W ≠ 0 := (lt_trans hV0 hW.1).ne'
    simp only; field_simp
  have h := norm_typeII_le α hx hU hV hVU (g := fun W => W * G W) (hG.congr heq) hbound
  rwa [intervalIntegral.integral_congr_ae (g := G) (Filter.Eventually.of_forall
    fun W hW => (heq hW).symm)] at h

theorem logSqSum_le_half {W' W : ℝ} (hW : 2e6 ≤ W) (hW' : W / 2 ≤ W') :
    logSqSum W' W ≤ 1 / 2 * W * Real.log W := by
  refine le_trans ?_ (Prelim.sum_log_sq_primes_le hW)
  refine sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ => sq_nonneg _
  exact filter_subset_filter _ (Ioc_subset_Ioc_left (Nat.floor_le_floor hW'))


/-- `κ₀ζ(3/2)³ = 1.27 ζ(3/2)³` [H, (6.16)]. -/
noncomputable def zeta3 : ℝ := 1.27 * (riemannZeta (3 / 2)).re ^ 3

omit [Fact TernaryGoldbach.PlattGRH] in
theorem zeta3_nonneg : 0 ≤ zeta3 := by
  unfold zeta3; have := zeta_three_halves_nonneg; positivity

/-- `κ₁ = 2/π² + κ₀ζ(3/2)³ √(x/V)/U` [H, (6.18)] (we keep it as an expression). -/
noncomputable def kap1 (x U V : ℝ) : ℝ := 2 / π ^ 2 + zeta3 * √(x / V) / U

omit [Fact TernaryGoldbach.PlattGRH] in
theorem sqrt_le_amgm {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) : √(u * v) ≤ (u + v) / 2 := by
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [sq_nonneg (u - v)]

omit [Fact TernaryGoldbach.PlattGRH] in
theorem sqrt_one_add_le {t : ℝ} (ht : 0 ≤ t) : √(1 + t) ≤ 1 + √t := by
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [Real.sq_sqrt ht, Real.sqrt_nonneg t]

/-- The integrand `G(W)` of our version of [H, (6.20)–(6.37)] (`W·G(W)` bounds
`√S₁ (√S₂ + √S₃)` for `q ≤ V/2e`). -/
noncomputable def G637 (x U V : ℝ) (q : ℕ) (β W : ℝ) : ℝ :=
  x / √(8 * Nat.totient q) * β / 2 * (1 / W) +
    x / √(8 * Nat.totient q) * β / 2 * Real.log (2 * q) * (1 / (W * Real.log (W / (2 * q)))) +
    x / √(8 * Nat.totient q) / (2 * β) * (H2 (x / (W * U)) / W) +
    x / √(8 * Nat.totient q) / (2 * β) * (zeta3 * √x / U) * (1 / (W * √W)) +
    √(kap1 x U V * q * x / (2 * Nat.totient q)) * (√W / W) +
    √(kap1 x U V * q * x / (2 * Nat.totient q)) * √(Real.log (2 * q)) *
      (√W / (W * √(Real.log (W / (2 * q))))) +
    1.4262 * x * √(kap1 x U V * (1 / 2 + 1 / U)) * (1 / (W * √W))

set_option maxHeartbeats 2000000 in
variable [Fact TernaryGoldbach.RamareMoebius] in
/-- The pointwise bound behind [H, (6.20)–(6.37)] in the range `W ≥ V ≥ 2eq`. -/
theorem pointwise_637 {α x Q : ℝ} {a k : ℤ} {q : ℕ} (hq : 1 ≤ q) (hcop : IsCoprime a (q : ℤ))
    (hα : |2 * α - a / q - k| ≤ 1 / (q * Q)) (hx : 0 < x) {U V : ℕ} (hU : 1 ≤ U)
    (hV : (2000000 : ℝ) ≤ V) (hQ : 3.5 * (x / U) ≤ Q) (hqV : 2 * rexp 1 * q ≤ V) {β : ℝ} (hβ : 0 < β)
    {W : ℝ} (hW : W ∈ Set.Icc (V : ℝ) (x / U)) :
    √(S1 x U W) * (√(S2 α x (max U (x / (2 * W))) (max V (W / 2)) W) +
      √((x / (2 * W) + 1) * (1.4262 ^ 2 * W))) ≤ W * G637 x U V q β W := by
  obtain ⟨hVW, hWx⟩ := hW
  have hU1 : (1 : ℝ) ≤ U := by exact_mod_cast hU
  have hU0 : (0 : ℝ) < U := by linarith
  have hW0 : 0 < W := by linarith
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hφ : (0 : ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.2 hq
  have he : (2 : ℝ) < rexp 1 := by have := Real.add_one_lt_exp (one_ne_zero (α := ℝ)); linarith
  have h2qW : 2 * (q : ℝ) * rexp 1 ≤ W := by linarith
  have hL1 : 1 ≤ Real.log (W / (2 * q)) := by
    rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ (by positivity)]; linarith
  set L := Real.log (W / (2 * q))
  have hlogW : Real.log W = L + Real.log (2 * q) := by
    simp only [L]; rw [Real.log_div hW0.ne' (by positivity)]; ring
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hl2q : 0 < Real.log (2 * q) := Real.log_pos (by linarith)
  -- `S₁ ≤ (x/W) h`, `0 ≤ h ≤ κ₁`.
  set h := H2 (x / (W * U)) + zeta3 * √(x / W) / U
  have hS1 : S1 x U W ≤ x / W * h := by
    refine (S1_bound hx hW0 hU1).trans (le_of_eq ?_)
    simp only [h, zeta3]
    rw [rpow_three_halves _ hx.le, rpow_three_halves _ hW0.le, Real.sqrt_div' _ hW0.le]
    have : 0 < √W := Real.sqrt_pos.2 hW0
    field_simp
  have hh0 : 0 ≤ h := by
    have := H2_nonneg (x / (W * U)); have := zeta3_nonneg; positivity
  have hhk : h ≤ kap1 x U V := by
    simp only [h, kap1]
    have h1 := H2_le (x / (W * U))
    have h2 : √(x / W) ≤ √(x / V) := Real.sqrt_le_sqrt
      (div_le_div_of_nonneg_left hx.le (by linarith) hVW)
    have := zeta3_nonneg
    have : zeta3 * √(x / W) / U ≤ zeta3 * √(x / V) / U := by gcongr
    linarith
  -- `S₂ ≤ P + R`.
  have hW'1 : W / 2 ≤ max (V : ℝ) (W / 2) := le_max_right _ _
  have hW'2 : max (V : ℝ) (W / 2) ≤ W := max_le hVW (by linarith)
  have hS2 := prop_5_2_4_e hq hcop hα hx (by nlinarith) (by linarith) (by linarith) hW'1 hW'2
    (le_max_right _ _) (U' := max (U : ℝ) (x / (2 * W)))
  have hlog := logSqSum_le_half (by linarith) hW'1 (W := W)
  set P := x / (4 * Nat.totient q * L) * (1 / 2 * W * Real.log W)
  set R := q / Nat.totient q * (W / L) * (1 / 2 * W * Real.log W)
  have hlW : 0 ≤ Real.log W := by linarith
  have hP0 : 0 ≤ P := by positivity
  have hR0 : 0 ≤ R := by positivity
  have hS2' : S2 α x (max U (x / (2 * W))) (max V (W / 2)) W ≤ P + R := by
    refine hS2.trans ?_
    simp only [P, R]
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_left hlog (by positivity)
  set κ := kap1 x U V
  have hκ0 : 0 ≤ κ := hh0.trans hhk
  set a := √(x / W * h)
  set S3 := (x / (2 * W) + 1) * (1.4262 ^ 2 * W)
  have hsqrt_add : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → √(u + v) ≤ √u + √v := fun u v hu hv => by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [Real.sq_sqrt hu, Real.sq_sqrt hv, Real.sqrt_nonneg u, Real.sqrt_nonneg v,
      mul_nonneg (Real.sqrt_nonneg u) (Real.sqrt_nonneg v)]
  have hL0 : 0 < L := by linarith
  have hsW : 0 < √W := Real.sqrt_pos.2 hW0
  have hsL : 0 < √L := Real.sqrt_pos.2 hL0
  -- T1: the main term, by AM-GM.
  have T1 : a * √P ≤ x / √(8 * Nat.totient q) *
      ((β * (1 + Real.log (2 * q) / L) + h / β) / 2) := by
    have e1 : x / W * h * P = (x / √(8 * Nat.totient q)) ^ 2 *
        ((β * (1 + Real.log (2 * q) / L)) * (h / β)) := by
      simp only [P]
      rw [div_pow, Real.sq_sqrt (by positivity), hlogW]
      field_simp; ring
    rw [← Real.sqrt_mul (by positivity), e1, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by positivity)]
    gcongr
    exact sqrt_le_amgm (by positivity) (by positivity)
  -- T2.
  have T2 : a * √R ≤ √(κ * q * x / (2 * Nat.totient q)) * √W *
      (1 + √(Real.log (2 * q)) / √L) := by
    have ha : a ≤ √(κ * x / W) := Real.sqrt_le_sqrt (by
      rw [show κ * x / W = x / W * κ by ring]; exact mul_le_mul_of_nonneg_left hhk (by positivity))
    have e2 : κ * x / W * R = κ * q * x / (2 * Nat.totient q) * (W * (1 + Real.log (2 * q) / L)) := by
      simp only [R]; rw [hlogW]; field_simp
    calc a * √R ≤ √(κ * x / W) * √R := mul_le_mul_of_nonneg_right ha (Real.sqrt_nonneg _)
      _ = √(κ * q * x / (2 * Nat.totient q)) * √W * √(1 + Real.log (2 * q) / L) := by
          rw [← Real.sqrt_mul (by positivity), e2, Real.sqrt_mul (by positivity),
            Real.sqrt_mul hW0.le]; ring
      _ ≤ _ := by
          gcongr
          refine (sqrt_one_add_le (by positivity)).trans (le_of_eq ?_)
          rw [Real.sqrt_div' _ hL0.le]
  -- T3.
  have T3 : a * √S3 ≤ 1.4262 * x * √(κ * (1 / 2 + 1 / U)) / √W := by
    have ha : a ≤ √(κ * x / W) := Real.sqrt_le_sqrt (by
      rw [show κ * x / W = x / W * κ by ring]; exact mul_le_mul_of_nonneg_left hhk (by positivity))
    have hS3 : κ * x / W * S3 ≤ (1.4262 * x * √(κ * (1 / 2 + 1 / U)) / √W) ^ 2 := by
      have hl : κ * x / W * S3 = 1.4262 ^ 2 * κ * x * (x / 2 + W) / W := by
        simp only [S3]; field_simp
      rw [hl, div_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hW0.le]
      apply div_le_div_of_nonneg_right _ hW0.le
      have hWU : W ≤ x * (1 / U) := by rw [mul_one_div]; exact hWx
      have h1 : κ * x * W ≤ κ * x * (x * (1 / U)) := mul_le_mul_of_nonneg_left hWU (by positivity)
      nlinarith
    calc a * √S3 ≤ √(κ * x / W) * √S3 := mul_le_mul_of_nonneg_right ha (Real.sqrt_nonneg _)
      _ = √(κ * x / W * S3) := (Real.sqrt_mul (by positivity) _).symm
      _ ≤ _ := Real.sqrt_le_left (by positivity) |>.2 hS3
  -- Assemble.
  have hS1' : √(S1 x U W) ≤ a := Real.sqrt_le_sqrt hS1
  have hS2'' : √(S2 α x (max U (x / (2 * W))) (max V (W / 2)) W) ≤ √P + √R :=
    (Real.sqrt_le_sqrt hS2').trans (hsqrt_add P R hP0 hR0)
  have hfin : W * G637 x U V q β W = x / √(8 * Nat.totient q) *
      ((β * (1 + Real.log (2 * q) / L) + h / β) / 2) +
      √(κ * q * x / (2 * Nat.totient q)) * √W * (1 + √(Real.log (2 * q)) / √L) +
      1.4262 * x * √(κ * (1 / 2 + 1 / U)) / √W := by
    simp only [G637, h, κ, L]
    rw [Real.sqrt_div' _ hW0.le]
    have h8 : 0 < √(8 * (Nat.totient q : ℝ)) := Real.sqrt_pos.2 (by positivity)
    generalize √(8 * (Nat.totient q : ℝ)) = s8 at *
    generalize √(kap1 x U V * q * x / (2 * Nat.totient q)) = s3 at *
    generalize √(kap1 x U V * (1 / 2 + 1 / U)) = s4 at *
    generalize √(Real.log (W / (2 * q))) = sL at *
    generalize H2 (x / (W * U)) = HH at *
    field_simp
    ring
  rw [hfin]
  calc √(S1 x U W) * (√(S2 α x (max U (x / (2 * W))) (max V (W / 2)) W) + √S3)
      ≤ a * (√P + √R + √S3) := by
        gcongr
    _ = a * √P + a * √R + a * √S3 := by ring
    _ ≤ _ := by linarith


set_option maxHeartbeats 2000000 in
omit [Fact TernaryGoldbach.PlattGRH] in
/-- Integrating `G637` over `[V, x/U]`. -/
theorem integral_G637_le {x : ℝ} (hx : 0 < x) {U V : ℕ} {q : ℕ} (hq : 1 ≤ q) (hU : 1 ≤ U)
    (hV : 0 < (V : ℝ)) (hVU : (V : ℝ) ≤ x / U) (hqV : 2 * rexp 1 * q ≤ V) {β : ℝ} (hβ : 0 < β) :
    IntervalIntegrable (G637 x U V q β) volume V (x / U) ∧
    ∫ W in (V : ℝ)..x / U, G637 x U V q β W ≤
      x / √(8 * Nat.totient q) * β / 2 * (Real.log (x / (U * V)) + Real.log (2 * q) *
        (Real.log (Real.log (x / U / (2 * q))) - Real.log (Real.log (V / (2 * q))))) +
      x / √(8 * Nat.totient q) / (2 * β) *
        (0.15107 * Real.log (x / (U * V)) + 0.0231 + 2 * zeta3 * √(x / V) / U) +
      √(kap1 x U V * q * x / (2 * Nat.totient q)) * (2 * √(x / U) + √(Real.log (2 * q)) *
        (2 * rexp 1 * √(2 * q) + 4 * √(x / U / Real.log (x / U / (2 * q))))) +
      1.4262 * x * √(kap1 x U V * (1 / 2 + 1 / U)) * (2 / √V) := by
  have hU0 : (0 : ℝ) < U := by exact_mod_cast hU
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have he : (2 : ℝ) < rexp 1 := by have := Real.add_one_lt_exp (one_ne_zero (α := ℝ)); linarith
  have h2q : 2 * (q : ℝ) < V := by nlinarith
  have hpos : ∀ W ∈ Set.uIcc (V : ℝ) (x / U), 0 < W := fun W hW => by
    rw [Set.uIcc_of_le hVU] at hW; exact lt_of_lt_of_le hV hW.1
  have hLpos : ∀ W ∈ Set.uIcc (V : ℝ) (x / U), 0 < Real.log (W / (2 * q)) := fun W hW => by
    rw [Set.uIcc_of_le hVU] at hW
    exact Real.log_pos (by rw [one_lt_div (by positivity)]; linarith [hW.1])
  set c1 := x / √(8 * Nat.totient q) * β / 2
  set c2 := x / √(8 * Nat.totient q) / (2 * β)
  set c3 := √(kap1 x U V * q * x / (2 * Nat.totient q))
  set c4 := 1.4262 * x * √(kap1 x U V * (1 / 2 + 1 / U))
  -- The seven pieces.
  set f1 : ℝ → ℝ := fun W => 1 / W
  set f2 : ℝ → ℝ := fun W => 1 / (W * Real.log (W / (2 * q)))
  set f3 : ℝ → ℝ := fun W => H2 (x / (W * U)) / W
  set f4 : ℝ → ℝ := fun W => 1 / (W * √W)
  set f5 : ℝ → ℝ := fun W => √W / W
  set f6 : ℝ → ℝ := fun W => √W / (W * √(Real.log (W / (2 * q))))
  have hcl : ContinuousOn (fun W => Real.log (W / (2 * q))) (Set.uIcc (V : ℝ) (x / U)) :=
    ContinuousOn.log (continuousOn_id.div_const _) fun W hW => (div_pos (hpos W hW) (by positivity)).ne'
  have hsq : ContinuousOn (fun W : ℝ => √W) (Set.uIcc (V : ℝ) (x / U)) :=
    Real.continuous_sqrt.continuousOn
  have i1 : IntervalIntegrable f1 volume V (x / U) := ContinuousOn.intervalIntegrable
    (continuousOn_const.div continuousOn_id fun W hW => (hpos W hW).ne')
  have i2 : IntervalIntegrable f2 volume V (x / U) := ContinuousOn.intervalIntegrable
    (continuousOn_const.div (continuousOn_id.mul hcl) fun W hW =>
      (mul_pos (hpos W hW) (hLpos W hW)).ne')
  obtain ⟨i3, I3⟩ := integral_H2_comp hx hU0 hV hVU
  have i4 : IntervalIntegrable f4 volume V (x / U) := ContinuousOn.intervalIntegrable
    (continuousOn_const.div (continuousOn_id.mul hsq) fun W hW =>
      (mul_pos (hpos W hW) (Real.sqrt_pos.2 (hpos W hW))).ne')
  have i5 : IntervalIntegrable f5 volume V (x / U) := ContinuousOn.intervalIntegrable
    (hsq.div continuousOn_id fun W hW => (hpos W hW).ne')
  have i6 : IntervalIntegrable f6 volume V (x / U) := ContinuousOn.intervalIntegrable
    (hsq.div (continuousOn_id.mul (Real.continuous_sqrt.comp_continuousOn hcl)) fun W hW =>
      (mul_pos (hpos W hW) (Real.sqrt_pos.2 (hLpos W hW))).ne')
  have hG : G637 x U V q β = fun W => c1 * f1 W + c1 * Real.log (2 * q) * f2 W + c2 * f3 W +
      c2 * (zeta3 * √x / U) * f4 W + c3 * f5 W + c3 * √(Real.log (2 * q)) * f6 W + c4 * f4 W := by
    ext W; rfl
  have i3' : IntervalIntegrable f3 volume V (x / U) := i3
  have I3' : ∫ W in (V : ℝ)..x / U, f3 W ≤ 0.15107 * Real.log (x / (U * V)) + 0.0231 := I3
  have p1 := (i1.const_mul c1).add (i2.const_mul (c1 * Real.log (2 * q)))
  have p2 := p1.add (i3'.const_mul c2)
  have p3 := p2.add (i4.const_mul (c2 * (zeta3 * √x / U)))
  have p4 := p3.add (i5.const_mul c3)
  have p5 := p4.add (i6.const_mul (c3 * √(Real.log (2 * q))))
  have iG : IntervalIntegrable (G637 x U V q β) volume V (x / U) := by
    rw [hG]; exact p5.add (i4.const_mul c4)
  refine ⟨iG, ?_⟩
  -- Evaluate / bound each piece.
  have J1 : ∫ W in (V : ℝ)..x / U, f1 W = Real.log (x / (U * V)) := by
    rw [integral_one_div_of_pos hV (by positivity), div_div, mul_comm (U : ℝ)]
  have J2 : ∫ W in (V : ℝ)..x / U, f2 W =
      Real.log (Real.log (x / U / (2 * q))) - Real.log (Real.log (V / (2 * q))) :=
    integral_inv_mul_log (by positivity) h2q hVU
  have J4 : ∫ W in (V : ℝ)..x / U, f4 W ≤ 2 / √V := integral_inv_mul_sqrt_le hV hVU
  have J5 : ∫ W in (V : ℝ)..x / U, f5 W ≤ 2 * √(x / U) := by
    rw [intervalIntegral.integral_congr (g := fun W => 1 / √W) fun W hW => by
      have h0 := hpos W hW
      simp only [f5]; rw [div_eq_div_iff h0.ne' (Real.sqrt_pos.2 h0).ne', one_mul,
        Real.mul_self_sqrt h0.le], integral_inv_sqrt hV hVU]
    have := Real.sqrt_nonneg (V : ℝ); linarith
  have J6 : ∫ W in (V : ℝ)..x / U, f6 W ≤
      2 * rexp 1 * √(2 * q) + 4 * √(x / U / Real.log (x / U / (2 * q))) := by
    rw [intervalIntegral.integral_congr (g := fun W => 1 / (√W * √(Real.log (W / (2 * q)))))
      fun W hW => by
        have h0 := hpos W hW
        have h1 := Real.sqrt_pos.2 (hLpos W hW)
        simp only [f6]
        rw [div_eq_div_iff (by positivity) (by positivity), one_mul,
          ← mul_assoc, Real.mul_self_sqrt h0.le]]
    exact integral_inv_sqrt_log_le (by positivity) (by linarith) hVU
  rw [hG]
  rw [intervalIntegral.integral_add p5 (i4.const_mul c4), intervalIntegral.integral_add p4
    (i6.const_mul _), intervalIntegral.integral_add p3 (i5.const_mul c3),
    intervalIntegral.integral_add p2 (i4.const_mul _), intervalIntegral.integral_add p1
    (i3'.const_mul c2), intervalIntegral.integral_add (i1.const_mul c1) (i2.const_mul _)]
  simp only [intervalIntegral.integral_const_mul]
  rw [J1, J2]
  have hc1 : 0 ≤ c1 := by positivity
  have hc2 : 0 ≤ c2 := by positivity
  have hc3 : 0 ≤ c3 := Real.sqrt_nonneg _
  have hc4 : 0 ≤ c4 := by have := Real.sqrt_nonneg (kap1 x U V * (1 / 2 + 1 / U)); positivity
  have hz : 0 ≤ zeta3 * √x / U := by have := zeta3_nonneg; positivity
  have e4 : zeta3 * √x / U * (2 / √V) = 2 * zeta3 * √(x / V) / U := by
    rw [Real.sqrt_div' _ hV.le]; ring
  have K3 := mul_le_mul_of_nonneg_left I3' hc2
  have K4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left J4 hz) hc2
  have K5 := mul_le_mul_of_nonneg_left J5 hc3
  have K6 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left J6 (Real.sqrt_nonneg
    (Real.log (2 * q)))) hc3
  have K7 := mul_le_mul_of_nonneg_left J4 hc4
  rw [e4] at K4
  nlinarith [K3, K4, K5, K6, K7]

set_option maxHeartbeats 2000000 in
variable [Fact TernaryGoldbach.RamareMoebius] in
/-- **Type II total, our version of [H, (6.37)]** (`q ≤ V/2e`, any `δ`): with `φ = φ(q)`,
`Λ₀ = log(x/UV)`, `Φ = log 2q · (log log(x/2Uq) - log log(V/2q))`, `κ₁ = 2/π² + 1.27ζ(3/2)³√(x/V)/U`,
`|S_{II}| ≤ x/√(2φ) · √((Λ₀ + Φ)(0.60428 Λ₀ + 8 · 1.27ζ(3/2)³ √(x/V)/U))`
`+ 4√(κ₁qx/2φ) (2√(x/U) + √(log 2q)(2e√(2q) + 4√((x/U)/log(x/2Uq))))`
`+ 8 · 1.4262 x √(κ₁(1/2 + 1/U))/√V`.
The main term is [H]'s `x/√(2φ(q)) √((log x/UV + Φ)(κ₆ log x/UV + 2κ₇))` with the exact
`κ₀ζ(3/2)³`-term in place of `2κ₇`; the secondary terms have cruder constants than [H]'s
`√2κ₂√(q/φ)(1 + 1.15√(log 2q/log(x/2Uq)))x/√U + κ₉ x/√V`. -/
theorem typeII_637 {α x Q : ℝ} {a k : ℤ} {q : ℕ} (hq : 1 ≤ q) (hcop : IsCoprime a (q : ℤ))
    (hα : |2 * α - a / q - k| ≤ 1 / (q * Q)) (hx : 0 < x) {U V : ℕ} (hU : 1 ≤ U)
    (hV : (2000000 : ℝ) ≤ V) (hVU : (V : ℝ) ≤ x / U) (hQ : 3.5 * (x / U) ≤ Q)
    (hqV : 2 * rexp 1 * q ≤ V) :
    ‖typeII α x U V‖ ≤
      x / √(2 * Nat.totient q) * √((Real.log (x / (U * V)) + Real.log (2 * q) *
        (Real.log (Real.log (x / U / (2 * q))) - Real.log (Real.log (V / (2 * q))))) *
        (0.60428 * Real.log (x / (U * V)) + 0.0924 + 8 * zeta3 * √(x / V) / U)) +
      4 * √(kap1 x U V * q * x / (2 * Nat.totient q)) * (2 * √(x / U) + √(Real.log (2 * q)) *
        (2 * rexp 1 * √(2 * q) + 4 * √(x / U / Real.log (x / U / (2 * q))))) +
      8 * 1.4262 * x * √(kap1 x U V * (1 / 2 + 1 / U)) / √V := by
  have hU1 : (1 : ℝ) ≤ U := by exact_mod_cast hU
  have hU0 : (0 : ℝ) < U := by linarith
  have hV0 : (0 : ℝ) < V := by linarith
  have hV2 : 2 ≤ V := by exact_mod_cast (show (2 : ℝ) ≤ V by linarith)
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hφ : (0 : ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.2 hq
  have he : (2 : ℝ) < rexp 1 := by have := Real.add_one_lt_exp (one_ne_zero (α := ℝ)); linarith
  have hκ : 0 ≤ kap1 x U V := by unfold kap1; have := zeta3_nonneg; positivity
  have hζ := zeta3_nonneg
  set φ := (Nat.totient q : ℝ)
  set Λ₀ := Real.log (x / (U * V))
  set Φ := Real.log (2 * q) * (Real.log (Real.log (x / U / (2 * q))) -
    Real.log (Real.log (V / (2 * q))))
  set B := 0.15107 * Λ₀ + 0.0231 + 2 * zeta3 * √(x / V) / U
  have hRHS3 : 0 ≤ 8 * 1.4262 * x * √(kap1 x U V * (1 / 2 + 1 / U)) / √V := by positivity
  have hl2q : 0 < Real.log (2 * q) := Real.log_pos (by linarith)
  have hRHS2 : 0 ≤ 4 * √(kap1 x U V * q * x / (2 * φ)) * (2 * √(x / U) + √(Real.log (2 * q)) *
      (2 * rexp 1 * √(2 * q) + 4 * √(x / U / Real.log (x / U / (2 * q))))) := by positivity
  have hRHS1 : 0 ≤ x / √(2 * φ) * √((Λ₀ + Φ) * (0.60428 * Λ₀ + 0.0924 + 8 * zeta3 * √(x / V) / U)) := by
    positivity
  rcases hVU.lt_or_eq with hlt | heq
  swap
  · -- Degenerate range.
    have hint : IntervalIntegrable (G637 x U V q 1) volume V (x / U) := by
      first | (rw [← heq]) | (rw [← heq]; exact IntervalIntegrable.refl)
    have h := norm_typeII_le' α hx hU hV2 hVU hint (fun W hW =>
      pointwise_637 hq hcop hα hx hU hV hQ hqV one_pos hW)
    rw [← heq, intervalIntegral.integral_same, mul_zero] at h
    linarith
  -- Main case.
  have hΛ : 0 < Λ₀ := Real.log_pos (by
    rw [lt_div_iff₀ (by positivity)]; rw [lt_div_iff₀ hU0] at hlt; linarith)
  have hL1 : 1 ≤ Real.log (V / (2 * q)) := by
    rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ (by positivity)]; linarith
  have hΦ : 0 ≤ Φ := by
    refine mul_nonneg hl2q.le (sub_nonneg.2 (Real.log_le_log (by linarith)
      (Real.log_le_log (by positivity) (div_le_div_of_nonneg_right hVU (by positivity)))))
  set A := Λ₀ + Φ
  have hA : 0 < A := by linarith
  have hB : 0 < B := by positivity
  set β := √(B / A)
  have hβ : 0 < β := Real.sqrt_pos.2 (div_pos hB hA)
  obtain ⟨iG, IG⟩ := integral_G637_le hx hq hU hV0 hVU hqV hβ
  have h := norm_typeII_le' α hx hU hV2 hVU iG (fun W hW =>
    pointwise_637 hq hcop hα hx hU hV hQ hqV hβ hW)
  refine h.trans ((mul_le_mul_of_nonneg_left IG (by norm_num)).trans (le_of_eq ?_))
  -- `β = √B/√A` balances the main term.
  have hsA : 0 < √A := Real.sqrt_pos.2 hA
  have hsB : 0 < √B := Real.sqrt_pos.2 hB
  have hβe : β = √B / √A := Real.sqrt_div' _ hA.le
  have h8 : √(8 * φ) = 2 * √(2 * φ) := by
    rw [show 8 * φ = 2 ^ 2 * (2 * φ) by ring, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  have h4 : √(A * (0.60428 * Λ₀ + 0.0924 + 8 * zeta3 * √(x / V) / U)) = 2 * (√A * √B) := by
    rw [show A * (0.60428 * Λ₀ + 0.0924 + 8 * zeta3 * √(x / V) / U) = 2 ^ 2 * (A * B) by simp only [B]; ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num), Real.sqrt_mul hA.le]
  rw [h4, hβe, h8]
  have h2φ : 0 < √(2 * φ) := Real.sqrt_pos.2 (by positivity)
  have hAA : √A * √A = A := Real.mul_self_sqrt hA.le
  have hBB : √B * √B = B := Real.mul_self_sqrt hB.le
  have balance : ∀ X s a b : ℝ, 0 < s → 0 < a → 0 < b →
      4 * (X / (2 * s) * (b / a) / 2 * (a * a) + X / (2 * s) / (2 * (b / a)) * (b * b)) =
        X / s * (2 * (a * b)) := by
    intro X s a b hs ha hb; field_simp; ring
  have hbal := balance x (√(2 * φ)) (√A) (√B) h2φ hsA hsB
  rw [hAA, hBB] at hbal
  linear_combination hbal

end TernaryGoldbach.MinorArcs


