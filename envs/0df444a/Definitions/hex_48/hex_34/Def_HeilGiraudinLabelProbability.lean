-- Prove2me | Definitions.hex_48.hex_34.Def_HeilGiraudinLabelProbability
-- name    : HeilGiraudinLabelProbability
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T14:49:06.90907+00:00
-- url     : https://prove2.me/theorems/483419af-cbf4-5b62-95db-acec5890fba4
-- title:
--   Heilbronn Giraudin module GiraudinLabelProbability
-- statement:
--   Module `GiraudinLabelProbability` of the Giraudin Heilbronn family construction (six-level digit design, lift box division by $r^3$), as part of the Heilbronn family theorem upload. Definitions and proved lemmas from mvp593/math heilbronn-triangle, retargeted to Lean v4.33.1 with minimal drift fixes documented in the branch.
-- source:
--   mvp593/math heilbronn-triangle/Submission/GiraudinLabelProbability.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1 (ite/dite renames, prod_le_prod, isClosed_of_discrete, convert fixes).

import Mathlib
import Definitions.hex_8c.hex_d2.Def_HeilFiniteFieldNorm
import Definitions.hex_a6.hex_79.Def_HeilGiraudinControlColumn

namespace Heilbronn.Giraudin

open Finset

/-- If a nonnegative statistic vanishes on pairwise distinct labels, its
average over three independent uniform labels is controlled by the fraction of
repeated-label triples. -/
theorem repeated_label_average_le {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] (f : α → α → α → ℝ) (M : ℝ)
    (hM : 0 ≤ M) (hbound : ∀ a b c, f a b c ≤ M)
    (hzero : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → f a b c = 0) :
    (∑ a, ∑ b, ∑ c, f a b c) / (Fintype.card α : ℝ)^3 ≤
      3 * M / (Fintype.card α : ℝ) := by
  classical
  have hcard : 0 < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos
  have hpoint (a b c : α) : f a b c ≤
      (if a = b then M else 0) + (if a = c then M else 0) +
        (if b = c then M else 0) := by
    have hf := hbound a b c
    by_cases hab : a = b
    · simp only [if_pos hab]
      split_ifs <;> linarith
    by_cases hac : a = c
    · simp only [if_neg hab, if_pos hac, zero_add]
      split_ifs <;> linarith
    by_cases hbc : b = c
    · simp only [if_neg hab, if_neg hac, if_pos hbc, add_zero]
      linarith
    simp only [if_neg hab, if_neg hac, if_neg hbc, add_zero,
      hzero a b c hab hac hbc, le_refl]
  apply (div_le_iff₀ (pow_pos hcard 3)).2
  calc
    (∑ a, ∑ b, ∑ c, f a b c) ≤
        ∑ a : α, ∑ b : α, ∑ c : α,
          ((if a = b then M else 0) + (if a = c then M else 0) +
            (if b = c then M else 0)) := by
      apply Finset.sum_le_sum
      intro a ha
      apply Finset.sum_le_sum
      intro b hb
      exact Finset.sum_le_sum fun c hc => hpoint a b c
    _ = 3 * (Fintype.card α : ℝ)^2 * M := by
      simp only [Finset.sum_add_distrib]
      simp
      ring
    _ = (3 * M / (Fintype.card α : ℝ)) * (Fintype.card α : ℝ)^3 := by
      field_simp

#print axioms Heilbronn.Giraudin.repeated_label_average_le

/-- The repeated-pair contribution pays the larger moment only if the
third label is also in the same image fiber. A union bound includes triples
with all three labels equal, without having to subtract overlaps. -/
theorem repeated_label_average_le_of_fiber_moment {α β : Type*} [Fintype α]
    [DecidableEq α] [Nonempty α] [DecidableEq β]
    (φ : α → β) (f : α → α → α → ℝ) (U W : ℝ) (K : ℕ)
    (hU : 0 ≤ U) (hW : 0 ≤ W)
    (hfiber : ∀ a, Fintype.card {b : α // φ a = φ b} ≤ K)
    (hzero : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → f a b c = 0)
    (hbound : ∀ a b c, f a b c ≤ U + W)
    (hsmall : ∀ a b c, ¬(φ a = φ b ∧ φ a = φ c) → f a b c ≤ U) :
    (∑ a, ∑ b, ∑ c, f a b c) / (Fintype.card α : ℝ)^3 ≤
      3 * (U + W * (K : ℝ) / Fintype.card α) / Fintype.card α := by
  classical
  let g : α → α → ℝ := fun a c => U + if φ a = φ c then W else 0
  have hg (a c : α) : 0 ≤ g a c := by dsimp [g]; split_ifs <;> linarith
  have hfg (a b c : α) : f a b c ≤
      (if a = b then g a c else 0) + (if a = c then g a b else 0) +
        (if b = c then g a b else 0) := by
    have hnonneg (P : Prop) [Decidable P] (a c : α) :
        0 ≤ (if P then g a c else 0) := by split_ifs <;> simp [hg]
    by_cases hab : a = b
    · have h : f a b c ≤ g a c := by
        by_cases he : φ a = φ c
        · simpa [g, he] using hbound a b c
        · simpa [g, he] using hsmall a b c (fun contra => he contra.2)
      rw [if_pos hab]
      linarith only [h, hnonneg (a = c) a b, hnonneg (b = c) a b]
    by_cases hac : a = c
    · have h : f a b c ≤ g a b := by
        by_cases he : φ a = φ b
        · simpa [g, he] using hbound a b c
        · simpa [g, he] using hsmall a b c (fun contra => he contra.1)
      rw [if_neg hab, if_pos hac]
      linarith only [h, hnonneg (b = c) a b]
    by_cases hbc : b = c
    · have h : f a b c ≤ g a b := by
        by_cases he : φ a = φ b
        · simpa [g, he] using hbound a b c
        · simpa [g, he] using hsmall a b c (fun contra => he contra.1)
      simpa [hab, hac, hbc] using h
    simp [hab, hac, hbc, hzero a b c hab hac hbc]
  let n : ℝ := Fintype.card α
  have hn : 0 < n := by dsimp [n]; exact_mod_cast Fintype.card_pos
  have hsum (a : α) : (∑ c, g a c) ≤ n * U + W * K := by
    unfold g
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← Fintype.card_subtype]
    have hf : (Fintype.card {b : α // φ a = φ b} : ℝ) ≤ K := by exact_mod_cast hfiber a
    rw [mul_comm W]
    exact add_le_add_right (mul_le_mul_of_nonneg_right hf hW) _
  have hs : (∑ a, ∑ c, g a c) ≤ n * (n * U + W * K) := by
    calc
      _ ≤ ∑ _a : α, (n * U + W * K) := Finset.sum_le_sum fun a _ => hsum a
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hraw : (∑ a, ∑ b, ∑ c, f a b c) ≤ 3 * (∑ a, ∑ c, g a c) := by
    calc
      _ ≤ ∑ a : α, ∑ b : α, ∑ c : α,
          ((if a = b then g a c else 0) + (if a = c then g a b else 0) +
            (if b = c then g a b else 0)) :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
          Finset.sum_le_sum fun c _ => hfg a b c
      _ = _ := by simp [Finset.sum_add_distrib]; ring
  change (∑ a, ∑ b, ∑ c, f a b c) / n^3 ≤ 3 * (U + W * K / n) / n
  apply (div_le_iff₀ (pow_pos hn 3)).2
  calc
    _ ≤ 3 * (∑ a, ∑ c, g a c) := hraw
    _ ≤ 3 * (n * (n * U + W * K)) := mul_le_mul_of_nonneg_left hs (by norm_num)
    _ = _ := by field_simp

#print axioms Heilbronn.Giraudin.repeated_label_average_le_of_fiber_moment

/-- A repeated-label event with conditional weight at most `A` times a
nonnegative statistic inherits the statistic's arbitrary finite-label moment
bound `M`. The explicit factor `3/card α` is the repeated-pair probability. -/
theorem weighted_repeated_label_average_le {α Ω : Type*} [Fintype α]
    [DecidableEq α] [Nonempty α] [Fintype Ω]
    (weight statistic probability : α → α → α → Ω → ℝ)
    (A M : ℝ) (hA : 0 ≤ A) (hM : 0 ≤ M)
    (hweight : ∀ a b c ω, 0 ≤ weight a b c ω)
    (hmoment : ∀ a b c,
      (∑ ω, weight a b c ω * statistic a b c ω) ≤ M)
    (hzero : ∀ a b c ω, a ≠ b → a ≠ c → b ≠ c →
      probability a b c ω = 0)
    (hbad : ∀ a b c ω, a = b ∨ a = c ∨ b = c →
      probability a b c ω ≤ A * statistic a b c ω) :
    (∑ a, ∑ b, ∑ c, ∑ ω,
      weight a b c ω * probability a b c ω) /
      (Fintype.card α : ℝ)^3 ≤ 3 * A * M / (Fintype.card α : ℝ) := by
  classical
  have hbound (a b c : α) :
      (∑ ω, weight a b c ω * probability a b c ω) ≤ A * M := by
    by_cases hrep : a = b ∨ a = c ∨ b = c
    · calc
        (∑ ω, weight a b c ω * probability a b c ω) ≤
            ∑ ω, weight a b c ω * (A * statistic a b c ω) :=
          Finset.sum_le_sum fun ω _ =>
            mul_le_mul_of_nonneg_left (hbad a b c ω hrep) (hweight a b c ω)
        _ = A * (∑ ω, weight a b c ω * statistic a b c ω) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro ω hω
          ring
        _ ≤ A * M := mul_le_mul_of_nonneg_left (hmoment a b c) hA
    · have hab : a ≠ b := fun h => hrep (Or.inl h)
      have hac : a ≠ c := fun h => hrep (Or.inr (Or.inl h))
      have hbc : b ≠ c := fun h => hrep (Or.inr (Or.inr h))
      simp only [hzero a b c _ hab hac hbc, mul_zero, Finset.sum_const_zero]
      exact mul_nonneg hA hM
  have h := repeated_label_average_le
    (fun a b c => ∑ ω, weight a b c ω * probability a b c ω)
    (A * M) (mul_nonneg hA hM) hbound (by
      intro a b c hab hac hbc
      simp only [hzero a b c _ hab hac hbc, mul_zero, Finset.sum_const_zero])
  simpa only [mul_assoc] using h

#print axioms Heilbronn.Giraudin.weighted_repeated_label_average_le

/-- A map with fibers of size at most `K` takes the same value on two
independent uniform samples with probability at most `K / card α`. -/
theorem same_fiber_probability_le {α β : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] [Fintype β] [DecidableEq β]
    (φ : α → β) (K : ℕ)
    (hfiber : ∀ a, Fintype.card {b : α // φ a = φ b} ≤ K) :
    (Fintype.card {z : α × α // φ z.1 = φ z.2} : ℝ) /
      (Fintype.card α : ℝ)^2 ≤ (K : ℝ) / (Fintype.card α : ℝ) := by
  classical
  let E : {z : α × α // φ z.1 = φ z.2} ≃
      Σ a : α, {b : α // φ a = φ b} := {
    toFun := fun z => ⟨z.1.1, ⟨z.1.2, z.2⟩⟩
    invFun := fun z => ⟨(z.1, z.2.1), z.2.2⟩
    left_inv := by
      intro z
      cases z with
      | mk z hz => cases z; rfl
    right_inv := by
      intro z
      cases z with
      | mk a b => cases b; rfl
  }
  have hcount : Fintype.card {z : α × α // φ z.1 = φ z.2} ≤
      Fintype.card α * K := by
    rw [Fintype.card_congr E, Fintype.card_sigma]
    calc
      (∑ a : α, Fintype.card {b : α // φ a = φ b}) ≤
          ∑ _a : α, K := Finset.sum_le_sum fun a _ => hfiber a
      _ = Fintype.card α * K := by simp
  have hpos : 0 < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos
  apply (div_le_iff₀ (pow_pos hpos 2)).2
  have hcast : (Fintype.card {z : α × α // φ z.1 = φ z.2} : ℝ) ≤
      (Fintype.card α : ℝ) * K := by exact_mod_cast hcount
  calc
    (Fintype.card {z : α × α // φ z.1 = φ z.2} : ℝ) ≤
        (Fintype.card α : ℝ) * K := hcast
    _ = (K : ℝ) / (Fintype.card α : ℝ) *
        (Fintype.card α : ℝ)^2 := by field_simp

#print axioms Heilbronn.Giraudin.same_fiber_probability_le

/-- The source's rank-one branch has probability `1/r` after a repeated-pair
factor `1/r^3`. Its `2+6r` divisor moment therefore remains of order
`1/r^3`. This isolates the elementary balancing arithmetic; it does not
supply either probabilistic estimate. -/
theorem rank_one_branch_moment_scale {r : ℕ} (hr : 2 ≤ r) {M : ℝ}
    (hM : M ≤ 2 + 6 * (r : ℝ)) :
    M / (r : ℝ)^4 ≤ 7 / (r : ℝ)^3 := by
  have hrpos : 0 < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < (r : ℝ)^4)).2
  have hlin : 2 + 6 * (r : ℝ) ≤ 7 * (r : ℝ) := by
    nlinarith [show (2 : ℝ) ≤ r by exact_mod_cast hr]
  calc
    M ≤ 2 + 6 * (r : ℝ) := hM
    _ ≤ 7 * (r : ℝ) := hlin
    _ = (7 / (r : ℝ)^3) * (r : ℝ)^4 := by field_simp

#print axioms Heilbronn.Giraudin.rank_one_branch_moment_scale

/-- Exactly two of three independent labels agree. -/
def exactlyTwoEqual {α : Type*} [DecidableEq α] (a b c : α) : Prop :=
  (a = b ∧ b ≠ c) ∨ (a = c ∧ a ≠ b) ∨ (b = c ∧ a ≠ b)

/-- Indicator of the event that exactly two labels agree. -/
noncomputable def exactlyTwoEqualIndicator {α : Type*} [DecidableEq α]
    (a b c : α) : ℝ := by
  classical
  exact if exactlyTwoEqual a b c then 1 else 0

/-- For three uniform independent labels, the probability that exactly one
pair agrees is at most `3 / card α`. -/
theorem exactly_two_equal_probability_le {α : Type*} [Fintype α]
    [DecidableEq α] [Nonempty α] :
    (∑ a : α, ∑ b : α, ∑ c : α, exactlyTwoEqualIndicator a b c) /
      (Fintype.card α : ℝ)^3 ≤ 3 / (Fintype.card α : ℝ) := by
  have h := repeated_label_average_le (f := fun (a b c : α) =>
      exactlyTwoEqualIndicator a b c)
      (M := 1) (by norm_num) (fun a b c => by
        simp only [exactlyTwoEqualIndicator]
        split_ifs <;> norm_num) (fun a b c hab hac hbc => by
        have hnot : ¬ exactlyTwoEqual a b c := by
          simp [exactlyTwoEqual, hab, hac, hbc]
        simp [exactlyTwoEqualIndicator, hnot])
  simpa using h

#print axioms Heilbronn.Giraudin.exactly_two_equal_probability_le

/-- Simplify the label-pair estimate for a degree-three field with its zero
label removed. -/
theorem three_over_field_nonzero_card_le {r : ℕ} (hr : 2 ≤ r) :
    3 / ((r : ℝ)^3 - 1) ≤ 4 / (r : ℝ)^3 := by
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hrpow : (2 : ℝ)^3 ≤ (r : ℝ)^3 := by gcongr
  have hden : 0 < (r : ℝ)^3 - 1 := by norm_num at hrpow; linarith
  have hr3 : 4 ≤ (r : ℝ)^3 := by norm_num at hrpow; linarith
  rw [div_le_div_iff₀ hden (by positivity : (0 : ℝ) < (r : ℝ)^3)]
  nlinarith

#print axioms Heilbronn.Giraudin.three_over_field_nonzero_card_le

/-- Finite enumeration of the cubic field's elements. -/
noncomputable instance galoisField3Fintype (r : ℕ) [Fact r.Prime] :
    Fintype (GaloisField r 3) := Fintype.ofFinite _

/-- Nonzero elements used as labels in the cubic field. -/
abbrev NonzeroGaloisField3 (r : ℕ) [Fact r.Prime] :=
  {x : GaloisField r 3 // x ≠ 0}

noncomputable instance nonzeroGaloisField3Fintype (r : ℕ) [Fact r.Prime] :
    Fintype (NonzeroGaloisField3 r) := Fintype.ofFinite _

instance nonzeroGaloisField3Nonempty (r : ℕ) [Fact r.Prime] :
    Nonempty (NonzeroGaloisField3 r) := ⟨⟨1, one_ne_zero⟩⟩

noncomputable instance nonzeroGaloisField3DecidableEq (r : ℕ) [Fact r.Prime] :
    DecidableEq (NonzeroGaloisField3 r) := Classical.decEq _

/-- The nonzero labels in the cubic Galois field number `r^3 - 1`. -/
theorem nonzero_galoisField3_card (r : ℕ) [Fact r.Prime] :
    Fintype.card (NonzeroGaloisField3 r) = r^3 - 1 := by
  classical
  have hfield : Fintype.card (GaloisField r 3) = r^3 := by
    rw [← Nat.card_eq_fintype_card]
    exact (Heilbronn.Encoding.galoisField3_parameters r).2
  rw [Fintype.card_subtype_compl (fun x : GaloisField r 3 => x = 0)]
  simp [hfield]

#print axioms Heilbronn.Giraudin.nonzero_galoisField3_card

/-- For three independent uniform nonzero labels in the cubic field, the
probability of exactly one repeated pair is at most `4/r^3`. -/
theorem nonzero_galoisField3_exactly_two_probability_le (r : ℕ)
    [Fact r.Prime] :
    (∑ a : NonzeroGaloisField3 r, ∑ b : NonzeroGaloisField3 r,
      ∑ c : NonzeroGaloisField3 r, exactlyTwoEqualIndicator a b c) /
      ((r : ℝ)^3 - 1)^3 ≤ 4 / (r : ℝ)^3 := by
  have hr : 2 ≤ r := (Fact.out : Nat.Prime r).two_le
  have h := exactly_two_equal_probability_le (α := NonzeroGaloisField3 r)
  rw [nonzero_galoisField3_card] at h
  have hcast : ((r^3 - 1 : ℕ) : ℝ) = (r : ℝ)^3 - 1 := by
    rw [Nat.cast_sub (Nat.one_le_pow 3 r (by omega)), Nat.cast_pow]
    norm_num
  rw [hcast] at h
  calc
    _ ≤ 3 / ((r : ℝ)^3 - 1) := by simpa using h
    _ ≤ 4 / (r : ℝ)^3 := three_over_field_nonzero_card_le hr

#print axioms Heilbronn.Giraudin.nonzero_galoisField3_exactly_two_probability_le

/-- A fiber of the first power-basis coordinate, restricted to nonzero field
labels, has at most `r^2` elements. The other two basis coordinates inject it
into a pair of base-field elements. -/
abbrev NonzeroPhiFiber (r : ℕ) [Fact r.Prime] (a : ZMod r) :=
  {x : NonzeroGaloisField3 r // Heilbronn.Encoding.galoisField3Phi r x.1 = a}

noncomputable instance nonzeroPhiFiberFintype (r : ℕ) [Fact r.Prime]
    (a : ZMod r) : Fintype (NonzeroPhiFiber r a) := Fintype.ofFinite _

theorem nonzero_galoisField3_phi_fiber_card_le (r : ℕ) [Fact r.Prime]
    (a : ZMod r) : Fintype.card (NonzeroPhiFiber r a) ≤ r^2 := by
  classical
  let f : NonzeroPhiFiber r a → ZMod r × ZMod r := fun x =>
    ((Heilbronn.Encoding.galoisField3Basis r).repr x.1.1 1,
      (Heilbronn.Encoding.galoisField3Basis r).repr x.1.1 2)
  have hf : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    apply Subtype.ext
    apply (Heilbronn.Encoding.galoisField3Basis r).repr.injective
    ext i
    fin_cases i
    · exact x.2.trans y.2.symm
    · exact congrArg Prod.fst hxy
    · exact congrArg Prod.snd hxy
  calc
    Fintype.card (NonzeroPhiFiber r a) ≤ Fintype.card (ZMod r × ZMod r) :=
      Fintype.card_le_of_injective f hf
    _ = r^2 := by simp [ZMod.card]; ring

#print axioms Heilbronn.Giraudin.nonzero_galoisField3_phi_fiber_card_le

/-- Excluding one specified label leaves at most `r^2-1` labels in a
coordinate fiber. -/
theorem nonzero_galoisField3_phi_fiber_card_ne_le (r : ℕ) [Fact r.Prime]
    (a : ZMod r) (x : NonzeroPhiFiber r a) :
    Fintype.card {y : NonzeroPhiFiber r a // y ≠ x} ≤ r^2 - 1 := by
  classical
  have hlt : Fintype.card {y : NonzeroPhiFiber r a // y ≠ x} <
      Fintype.card (NonzeroPhiFiber r a) :=
    Fintype.card_subtype_lt (p := fun y : NonzeroPhiFiber r a => y ≠ x)
      (x := x) (by simp)
  have hcard := nonzero_galoisField3_phi_fiber_card_le r a
  omega

#print axioms Heilbronn.Giraudin.nonzero_galoisField3_phi_fiber_card_ne_le

/-- The source's conditional rank-one fiber ratio is at most `1/r`. -/
theorem conditional_phi_fiber_ratio_le {r : ℕ} (hr : 2 ≤ r) :
    ((r : ℝ)^2 - 1) / ((r : ℝ)^3 - 2) ≤ 1 / (r : ℝ) := by
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hrpos : 0 < (r : ℝ) := by linarith
  have hrpow : (2 : ℝ)^3 ≤ (r : ℝ)^3 := by gcongr
  have hden : 0 < (r : ℝ)^3 - 2 := by norm_num at hrpow; linarith
  rw [div_le_div_iff₀ hden hrpos]
  nlinarith

#print axioms Heilbronn.Giraudin.conditional_phi_fiber_ratio_le

/-- The nonzero labels other than a fixed label, as the conditional sample
space in the rank-one branch. -/
abbrev NonzeroLabelExcept (r : ℕ) [Fact r.Prime]
    (x : NonzeroGaloisField3 r) := {y : NonzeroGaloisField3 r // y ≠ x}

noncomputable instance nonzeroLabelExceptFintype (r : ℕ) [Fact r.Prime]
    (x : NonzeroGaloisField3 r) : Fintype (NonzeroLabelExcept r x) := Fintype.ofFinite _

/-- Labels in the fixed coordinate fiber, excluding the conditioned label. -/
abbrev NonzeroPhiFiberExcept (r : ℕ) [Fact r.Prime]
    (x : NonzeroGaloisField3 r) :=
  {y : NonzeroGaloisField3 r //
    Heilbronn.Encoding.galoisField3Phi r y.1 =
      Heilbronn.Encoding.galoisField3Phi r x.1 ∧ y ≠ x}

noncomputable instance nonzeroPhiFiberExceptFintype (r : ℕ) [Fact r.Prime]
    (x : NonzeroGaloisField3 r) : Fintype (NonzeroPhiFiberExcept r x) := Fintype.ofFinite _

theorem nonzero_galoisField3_phi_fiber_except_card_le (r : ℕ)
    [Fact r.Prime] (x : NonzeroGaloisField3 r) :
    Fintype.card (NonzeroPhiFiberExcept r x) ≤ r^2 - 1 := by
  classical
  let xF : NonzeroPhiFiber r (Heilbronn.Encoding.galoisField3Phi r x.1) :=
    ⟨x, rfl⟩
  let pull : {y : NonzeroPhiFiber r
      (Heilbronn.Encoding.galoisField3Phi r x.1) // y ≠ xF} →
      NonzeroGaloisField3 r := fun y => y.1.1
  let e : NonzeroPhiFiberExcept r x → {y : NonzeroPhiFiber r
      (Heilbronn.Encoding.galoisField3Phi r x.1) // y ≠ xF} := fun y =>
    ⟨⟨y.1, y.2.1⟩, by
      intro h
      apply y.2.2
      exact congrArg (fun z : NonzeroPhiFiber r
        (Heilbronn.Encoding.galoisField3Phi r x.1) => z.1) h⟩
  have he : Function.Injective e := by
    intro y z h
    apply Subtype.ext
    have hpull : pull (e y) = pull (e z) := congrArg pull h
    exact hpull
  exact Nat.le_trans (Fintype.card_le_of_injective e he)
    (nonzero_galoisField3_phi_fiber_card_ne_le r _ xF)

#print axioms Heilbronn.Giraudin.nonzero_galoisField3_phi_fiber_except_card_le

/-- Given a fixed nonzero label, a uniformly chosen distinct label has the
same `φ`-coordinate with probability at most `1/r`. -/
theorem nonzero_galoisField3_conditional_phi_probability_le (r : ℕ)
    [Fact r.Prime] (x : NonzeroGaloisField3 r) :
    (Fintype.card (NonzeroPhiFiberExcept r x) : ℝ) /
      (Fintype.card (NonzeroLabelExcept r x) : ℝ) ≤ 1 / (r : ℝ) := by
  have hr : 2 ≤ r := (Fact.out : Nat.Prime r).two_le
  have hnum := nonzero_galoisField3_phi_fiber_except_card_le r x
  have hden : Fintype.card (NonzeroLabelExcept r x) = r^3 - 2 := by
    classical
    rw [Fintype.card_subtype_compl (fun y : NonzeroGaloisField3 r => y = x)]
    rw [Fintype.card_subtype_eq x, nonzero_galoisField3_card]
    omega
  have hnumR : (Fintype.card (NonzeroPhiFiberExcept r x) : ℝ) ≤
      (r : ℝ)^2 - 1 := by
    have hcast : ((r^2 - 1 : ℕ) : ℝ) = (r : ℝ)^2 - 1 := by
      rw [Nat.cast_sub (Nat.one_le_pow 2 r (by omega)), Nat.cast_pow]
      norm_num
    have hnumCast : (Fintype.card (NonzeroPhiFiberExcept r x) : ℝ) ≤
        ((r^2 - 1 : ℕ) : ℝ) := by exact_mod_cast hnum
    rw [hcast] at hnumCast
    exact hnumCast
  have hdenR : (Fintype.card (NonzeroLabelExcept r x) : ℝ) =
      (r : ℝ)^3 - 2 := by
    rw [hden]
    have hrpow : 2 ≤ r^3 := by
      have h := Nat.pow_le_pow_left hr 3
      norm_num at h
      omega
    rw [Nat.cast_sub hrpow, Nat.cast_pow]
    norm_num
  rw [hdenR]
  have hdenPos : 0 < (r : ℝ)^3 - 2 := by
    have hrR : (2 : ℝ) ≤ r := by exact_mod_cast hr
    have hpow : (2 : ℝ)^3 ≤ (r : ℝ)^3 := by gcongr
    norm_num at hpow
    nlinarith
  calc
    _ ≤ ((r : ℝ)^2 - 1) / ((r : ℝ)^3 - 2) :=
      div_le_div_of_nonneg_right hnumR (le_of_lt hdenPos)
    _ ≤ 1 / (r : ℝ) := conditional_phi_fiber_ratio_le hr

#print axioms Heilbronn.Giraudin.nonzero_galoisField3_conditional_phi_probability_le

/-- An event whose label projection lies in a specified subset has joint
label/outcome probability bounded by the probability of that subset. -/
theorem event_probability_le_label_support {α β : Type*} [Fintype α]
    [DecidableEq α] [Nonempty α] [Fintype β] [DecidableEq β] [Nonempty β]
    (P : α → β → Prop) (Q : α → Prop)
    [DecidablePred (fun z : α × β => P z.1 z.2)] [DecidablePred Q]
    (hPQ : ∀ a b, P a b → Q a) :
    (Fintype.card {z : α × β // P z.1 z.2} : ℝ) /
      ((Fintype.card α : ℝ) * Fintype.card β) ≤
      (Fintype.card {a : α // Q a} : ℝ) / (Fintype.card α : ℝ) := by
  classical
  let E : {z : α × β // P z.1 z.2} ≃ Σ a : α, {b : β // P a b} := {
    toFun := fun z => ⟨z.1.1, ⟨z.1.2, z.2⟩⟩
    invFun := fun z => ⟨(z.1, z.2.1), z.2.2⟩
    left_inv := by intro z; cases z with | mk z hz => cases z; rfl
    right_inv := by intro z; cases z with | mk a b => cases b; rfl
  }
  let f : (Σ a : α, {b : β // P a b}) → {a : α // Q a} × β :=
    fun z => (⟨z.1, hPQ z.1 z.2.1 z.2.2⟩, z.2.1)
  have hf : Function.Injective f := by
    intro z w h
    cases z with
    | mk a b => cases w with
      | mk a' b' =>
          simp only [f, Prod.mk.injEq] at h
          rcases h with ⟨ha, hb⟩
          have haa : a = a' := congrArg Subtype.val ha
          subst a'
          apply Sigma.ext
          · rfl
          · cases b
            cases b'
            simp_all
  have hcount : Fintype.card {z : α × β // P z.1 z.2} ≤
      Fintype.card {a : α // Q a} * Fintype.card β := by
    calc
      Fintype.card {z : α × β // P z.1 z.2} ≤
          Fintype.card ({a : α // Q a} × β) := by
        rw [Fintype.card_congr E]
        exact Fintype.card_le_of_injective f hf
      _ = Fintype.card {a : α // Q a} * Fintype.card β := by
        rw [Fintype.card_prod]
  have hA : 0 < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos
  have hB : 0 < (Fintype.card β : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [div_le_div_iff₀ (mul_pos hA hB) hA]
  have hc : (Fintype.card {z : α × β // P z.1 z.2} : ℝ) ≤
      (Fintype.card {a : α // Q a} : ℝ) * Fintype.card β := by exact_mod_cast hcount
  nlinarith [mul_le_mul_of_nonneg_right hc (le_of_lt hA)]

#print axioms Heilbronn.Giraudin.event_probability_le_label_support

/-- A nonnegative outcome weight with conditional total mass at most `C`
contributes at most `C` times the label-support fraction to an event whose
label projection lies in that support. -/
theorem weighted_event_probability_le_label_support {α β : Type*} [Fintype α]
    [Nonempty α] [Fintype β]
    (P : α → β → Prop) (Q : α → Prop)
    [∀ a, DecidablePred (P a)] [DecidablePred Q]
    (w : α → β → ℝ) (C : ℝ)
    (hPQ : ∀ a b, P a b → Q a)
    (hw : ∀ a b, 0 ≤ w a b)
    (hmass : ∀ a, (∑ b, w a b) ≤ C) :
    (∑ a, ∑ b, if P a b then w a b else 0) / (Fintype.card α : ℝ) ≤
      C * (Fintype.card {a : α // Q a} : ℝ) / (Fintype.card α : ℝ) := by
  classical
  have hsum (a : α) :
      (∑ b, if P a b then w a b else 0) ≤
        if Q a then C else 0 := by
    by_cases hqa : Q a
    · simp [hqa]
      calc
        (∑ b, if P a b then w a b else 0) ≤ ∑ b, w a b := by
          apply Finset.sum_le_sum
          intro b hb
          split_ifs with hp
          · rfl
          · exact hw a b
        _ ≤ C := hmass a
    · have hz : ∀ b, ¬ P a b := by
        intro b hp
        exact hqa (hPQ a b hp)
      simp [hqa, hz]
  have hsumall :
      (∑ a, ∑ b, if P a b then w a b else 0) ≤
        ∑ a, if Q a then C else 0 :=
    Finset.sum_le_sum fun a ha => hsum a
  have hsumcard :
      (∑ a, if Q a then C else 0) =
        C * (Fintype.card {a : α // Q a} : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      Fintype.card_subtype, mul_comm]
  have hA : 0 < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [hsumcard] at hsumall
  exact (div_le_div_iff_of_pos_right hA).2 hsumall

#print axioms Heilbronn.Giraudin.weighted_event_probability_le_label_support

/-- Three independent uniform labels sharing one image occur with frequency
at most the square of the largest fiber fraction. -/
theorem same_image_triple_probability_le {α β : Type*} [Fintype α]
    [DecidableEq α] [Nonempty α] [Fintype β] [DecidableEq β]
    (φ : α → β) (K : ℕ)
    (hfiber : ∀ a, Fintype.card {b : α // φ a = φ b} ≤ K) :
    (Fintype.card {z : α × α × α // φ z.1 = φ z.2.1 ∧ φ z.1 = φ z.2.2} : ℝ) /
      (Fintype.card α : ℝ)^3 ≤ (K : ℝ)^2 / (Fintype.card α : ℝ)^2 := by
  classical
  let F (a : α) := {b : α // φ a = φ b}
  let E : {z : α × α × α // φ z.1 = φ z.2.1 ∧ φ z.1 = φ z.2.2} ≃
      Σ a : α, F a × F a := {
    toFun := fun z => ⟨z.1.1, (⟨z.1.2.1, z.2.1⟩, ⟨z.1.2.2, z.2.2⟩)⟩
    invFun := fun z => ⟨(z.1, z.2.1.1, z.2.2.1), ⟨z.2.1.2, z.2.2.2⟩⟩
    left_inv := by intro z; cases z with | mk z hz => cases z; rfl
    right_inv := by intro z; cases z with | mk a bc => cases bc; rfl
  }
  have hcount :
      Fintype.card {z : α × α × α // φ z.1 = φ z.2.1 ∧ φ z.1 = φ z.2.2} ≤
        Fintype.card α * K^2 := by
    rw [Fintype.card_congr E, Fintype.card_sigma]
    calc
      (∑ a : α, Fintype.card (F a × F a)) ≤ ∑ _a : α, K^2 := by
        apply Finset.sum_le_sum
        intro a ha
        rw [Fintype.card_prod]
        simpa [pow_two] using Nat.mul_self_le_mul_self (hfiber a)
      _ = Fintype.card α * K^2 := by simp
  have hcard : 0 < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos
  apply (div_le_iff₀ (pow_pos hcard 3)).2
  have hcast :
      (Fintype.card {z : α × α × α // φ z.1 = φ z.2.1 ∧ φ z.1 = φ z.2.2} : ℝ) ≤
        (Fintype.card α : ℝ) * (K : ℝ)^2 := by exact_mod_cast hcount
  calc
    (Fintype.card {z : α × α × α // φ z.1 = φ z.2.1 ∧ φ z.1 = φ z.2.2} : ℝ) ≤
        (Fintype.card α : ℝ) * (K : ℝ)^2 := hcast
    _ = ((K : ℝ)^2 / (Fintype.card α : ℝ)^2) * (Fintype.card α : ℝ)^3 := by
      field_simp

#print axioms Heilbronn.Giraudin.same_image_triple_probability_le

/-- The probability that three independent nonzero cubic-field labels have
identical first power-basis coordinates is bounded by the squared maximal
coordinate-fiber fraction. -/
theorem nonzero_galoisField3_same_phi_triple_probability_le (r : ℕ)
    [Fact r.Prime] :
    (Fintype.card {z : NonzeroGaloisField3 r × NonzeroGaloisField3 r ×
      NonzeroGaloisField3 r //
        Heilbronn.Encoding.galoisField3Phi r z.1.1 =
          Heilbronn.Encoding.galoisField3Phi r z.2.1.1 ∧
        Heilbronn.Encoding.galoisField3Phi r z.1.1 =
          Heilbronn.Encoding.galoisField3Phi r z.2.2.1} : ℝ) /
      (Fintype.card (NonzeroGaloisField3 r) : ℝ)^3 ≤
        ((r^2 : ℕ) : ℝ)^2 /
          (Fintype.card (NonzeroGaloisField3 r) : ℝ)^2 := by
  exact same_image_triple_probability_le
      (α := NonzeroGaloisField3 r)
      (φ := fun x => Heilbronn.Encoding.galoisField3Phi r x.1)
      (K := r^2)
      (hfiber := fun a => by
        let e : {b : NonzeroGaloisField3 r //
            Heilbronn.Encoding.galoisField3Phi r a.1 =
              Heilbronn.Encoding.galoisField3Phi r b.1} ≃
            NonzeroPhiFiber r (Heilbronn.Encoding.galoisField3Phi r a.1) := {
          toFun := fun b => ⟨b.1, b.2.symm⟩
          invFun := fun b => ⟨b.1, b.2.symm⟩
          left_inv := by intro b; cases b; rfl
          right_inv := by intro b; cases b; rfl
        }
        exact Nat.le_trans (Nat.le_of_eq (Fintype.card_congr e))
          (nonzero_galoisField3_phi_fiber_card_le r
            (Heilbronn.Encoding.galoisField3Phi r a.1)))

#print axioms Heilbronn.Giraudin.nonzero_galoisField3_same_phi_triple_probability_le

/-- The same collision estimate in the coordinate-function presentation used
by the sampled Giraudin event. -/
theorem nonzero_galoisField3_same_phi_function_triple_probability_le (r : ℕ)
    [Fact r.Prime] :
    (Fintype.card {x : Fin 3 → NonzeroGaloisField3 r //
      Heilbronn.Encoding.galoisField3Phi r (x 0).1 =
        Heilbronn.Encoding.galoisField3Phi r (x 1).1 ∧
      Heilbronn.Encoding.galoisField3Phi r (x 0).1 =
        Heilbronn.Encoding.galoisField3Phi r (x 2).1} : ℝ) /
      (Fintype.card (Fin 3 → NonzeroGaloisField3 r) : ℝ) ≤
        ((r^2 : ℕ) : ℝ)^2 /
          (Fintype.card (NonzeroGaloisField3 r) : ℝ)^2 := by
  classical
  let α := NonzeroGaloisField3 r
  let e : (Fin 3 → α) ≃ α × α × α :=
    (Fin.consEquiv (fun _ : Fin 3 => α)).symm.trans
      (Equiv.prodCongr (Equiv.refl α) (finTwoArrowEquiv α))
  have heval (x : Fin 3 → α) :
      e x = (x 0, x 1, x 2) := by
    simp [e, Fin.consEquiv, finTwoArrowEquiv, Fin.tail]
  have hsub : Fintype.card {x : Fin 3 → α //
      Heilbronn.Encoding.galoisField3Phi r (x 0).1 =
        Heilbronn.Encoding.galoisField3Phi r (x 1).1 ∧
      Heilbronn.Encoding.galoisField3Phi r (x 0).1 =
        Heilbronn.Encoding.galoisField3Phi r (x 2).1} =
      Fintype.card {z : α × α × α //
        Heilbronn.Encoding.galoisField3Phi r z.1.1 =
          Heilbronn.Encoding.galoisField3Phi r z.2.1.1 ∧
        Heilbronn.Encoding.galoisField3Phi r z.1.1 =
          Heilbronn.Encoding.galoisField3Phi r z.2.2.1} := by
    apply Fintype.card_congr
    refine Equiv.subtypeEquiv e ?_
    intro x
    rw [heval]
  have htotal : Fintype.card (Fin 3 → α) = Fintype.card α ^ 3 := by
    simp [Fintype.card_fin]
  rw [hsub, htotal]
  simpa [α, Nat.cast_pow] using
    nonzero_galoisField3_same_phi_triple_probability_le r

#print axioms Heilbronn.Giraudin.nonzero_galoisField3_same_phi_function_triple_probability_le

end Heilbronn.Giraudin


