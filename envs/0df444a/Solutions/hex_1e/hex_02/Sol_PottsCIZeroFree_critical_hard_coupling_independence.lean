-- Prove2me | solution 1 for PottsCIZeroFree.critical_hard_coupling_independence
-- status  : ACCEPTED   (prove)
-- author  : @ANON CHIHAYA
-- created : 2026-12-08T13:37:04.108149+00:00
-- url     : https://prove2.me/submissions/0c025997-acae-4b6d-85c1-c6a7af249ecd

import Mathlib
import Definitions.hex_7b.hex_7a.Def_mm_transport
import Definitions.hex_dc.hex_43.Def_PottsCIZeroFree_normPinnedPoly
import Definitions.hex_5e.hex_59.Def_PottsCIZeroFree_CouplingIndependent

/-!
# `PottsCIZeroFree.critical_hard_coupling_independence`

The first part of this file is a transplant of the complete Lean proof of the
Carlson--Vigoda hard root coupling-independence bound on the critical line `q ≥ 11Δ/6`,
`ZeroFreeness.Appendix.CV.option_root_ci_critical`, from the Lean formalization accompanying
the paper (module `ZeroFreeness/Coupling/CV/RootCI.lean` and its import closure, 131 modules
concatenated in topological order; each module is wrapped in its own `section`). The `import`
lines were removed, declarations that the final theorem does not use were deleted, and
the exhaustive `decide` check of the Carlson--Vigoda two-incidence certificate
was replaced by an equivalent kernel-checked factorisation through per-side bounds. The last part bridges that development's `PinningData`/`FinDist.W`
objects to the platform definitions.
For compile speed, some proofs were also rewritten without changing any statement: most
`simp`/`simpa` calls are now the `simp only` calls reported by `simp?`, `nlinarith` calls
that `linarith` already closes are now `linarith`, and a few slow steps (`tauto`, `congr`,
unrestricted `linarith`/`nlinarith`) were replaced by direct terms or restricted calls.
-/

-- Linters only produce warnings; they are switched off to keep the compile time low.
set_option linter.all false

/-! ### Transplanted module `ZeroFreeness.Coupling.Foundations.FinDist` (`ZeroFreeness/Coupling/Foundations/FinDist.lean`) -/

section

/-!
# Finite distributions, couplings, and optimal transport cost

Foundations for the Wasserstein–Hamming machinery of the note
"A Self-Contained Hamming-CI Proof for the Antiferromagnetic Potts Model on the
Whole Interval" (Section 1 and Section 5).

We work with probability distributions on finite types, represented by real
weight functions.  `W d μ ν` is the optimal transport cost between `μ` and `ν`
for a cost function `d`, defined as an infimum over couplings; for `d` the
Hamming distance this is the quantity `W_Ham` of the paper.

Main results:

* `PottsCI.FinDist.W_le_cost`, `le_W`: the defining bounds of the infimum;
* `PottsCI.FinDist.W_triangle`: the triangle inequality, via the gluing
  construction `Coupling.glue`;
* `PottsCI.FinDist.W_bind_le`: transport between two one-step laws is bounded
  by the coupled average of pointwise transports;
* `PottsCI.FinDist.W_bind_contract`: a pointwise one-step contraction
  estimate lifts to arbitrary starting distributions;
* `PottsCI.FinDist.stationary_comparison`: Lemma 5.1 of the paper.
-/

namespace PottsCI

open Finset

variable {S : Type*} {T : Type*} {U : Type*} {S' : Type*} {T' : Type*}
variable [Fintype S] [Fintype T] [Fintype U] [Fintype S'] [Fintype T']

/-- A probability distribution on a finite type, with real weights. -/
@[ext]
structure FinDist (S : Type*) [Fintype S] where
  /-- The weight (probability mass) function. -/
  w : S → ℝ
  nonneg : ∀ x, 0 ≤ w x
  sum_one : ∑ x, w x = 1

namespace FinDist

/-- The uniform distribution on a nonempty finite type. -/
noncomputable def uniform (S : Type*) [Fintype S] [Nonempty S] : FinDist S where
  w := fun _ => (Fintype.card S : ℝ)⁻¹
  nonneg := fun _ => by positivity
  sum_one := by
    have hcard : (Fintype.card S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hcard]

/-- Point mass at `x₀`. -/
def pure [DecidableEq S] (x₀ : S) : FinDist S where
  w := fun x => if x = x₀ then 1 else 0
  nonneg := fun x => by split <;> norm_num
  sum_one := by simp only [sum_ite_eq', mem_univ, ↓reduceIte]

/-- Push a distribution through a probability kernel: the law after one step of
the kernel `K` started from `μ`.  This is `μ P` in matrix notation. -/
def bind (μ : FinDist S) (K : S → FinDist T) : FinDist T where
  w := fun y => ∑ x, μ.w x * (K x).w y
  nonneg := fun y => Finset.sum_nonneg fun x _ => mul_nonneg (μ.nonneg x) ((K x).nonneg y)
  sum_one := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, FinDist.sum_one, mul_one]
    exact μ.sum_one

@[simp] lemma bind_w (μ : FinDist S) (K : S → FinDist T) (y : T) :
    (μ.bind K).w y = ∑ x, μ.w x * (K x).w y := rfl

/-- A coupling of two finite distributions: a joint distribution with the
prescribed marginals. -/
structure Coupling (μ : FinDist S) (ν : FinDist T) where
  /-- The joint weight function. -/
  w : S → T → ℝ
  nonneg : ∀ x y, 0 ≤ w x y
  sum_row : ∀ x, ∑ y, w x y = μ.w x
  sum_col : ∀ y, ∑ x, w x y = ν.w y

namespace Coupling

variable {μ : FinDist S} {ν : FinDist T} {ρ : FinDist U}

/-- The product (independent) coupling. -/
def prod (μ : FinDist S) (ν : FinDist T) : Coupling μ ν where
  w := fun x y => μ.w x * ν.w y
  nonneg := fun x y => mul_nonneg (μ.nonneg x) (ν.nonneg y)
  sum_row := fun x => by rw [← Finset.mul_sum, ν.sum_one, mul_one]
  sum_col := fun y => by rw [← Finset.sum_mul, μ.sum_one, one_mul]

/-- The diagonal coupling of a distribution with itself. -/
def diag [DecidableEq S] (α : FinDist S) : Coupling α α where
  w := fun x y => if y = x then α.w x else 0
  nonneg := fun x y => by
    split
    · exact α.nonneg x
    · exact le_rfl
  sum_row := fun x => by simp only [sum_ite_eq', mem_univ, ↓reduceIte]
  sum_col := fun y => by
    rw [Finset.sum_eq_single y]
    · simp only [↓reduceIte]
    · intro x _ hxy
      exact if_neg fun h => hxy h.symm
    · intro h
      exact absurd (Finset.mem_univ y) h

/-- Total mass of a coupling is `1`. -/
lemma total_mass (γ : Coupling μ ν) : ∑ x, ∑ y, γ.w x y = 1 := by
  simp_rw [γ.sum_row]; exact μ.sum_one

/-- If a column has zero marginal then the whole column vanishes. -/
lemma eq_zero_of_col (γ : Coupling μ ν) {y : T} (hy : ν.w y = 0) (x : S) : γ.w x y = 0 := by
  have h0 : ∑ x, γ.w x y = 0 := by rw [γ.sum_col y, hy]
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => γ.nonneg i y)).mp h0 x (Finset.mem_univ x)

/-- If a row has zero marginal then the whole row vanishes. -/
lemma eq_zero_of_row (γ : Coupling μ ν) {x : S} (hx : μ.w x = 0) (y : T) : γ.w x y = 0 := by
  have h0 : ∑ y, γ.w x y = 0 := by rw [γ.sum_row x, hx]
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => γ.nonneg x j)).mp h0 y (Finset.mem_univ y)

/-- Transportation cost of a coupling against a cost function. -/
def cost (γ : Coupling μ ν) (d : S → T → ℝ) : ℝ := ∑ x, ∑ y, γ.w x y * d x y

lemma cost_nonneg (γ : Coupling μ ν) {d : S → T → ℝ} (hd : ∀ x y, 0 ≤ d x y) :
    0 ≤ γ.cost d :=
  Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
    mul_nonneg (γ.nonneg x y) (hd x y)

lemma cost_le_bound (γ : Coupling μ ν) {d : S → T → ℝ} {B : ℝ} (hd : ∀ x y, d x y ≤ B) :
    γ.cost d ≤ B := by
  have h : γ.cost d ≤ ∑ x, ∑ y, γ.w x y * B := by
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    exact mul_le_mul_of_nonneg_left (hd x y) (γ.nonneg x y)
  calc γ.cost d ≤ ∑ x, ∑ y, γ.w x y * B := h
    _ = (∑ x, ∑ y, γ.w x y) * B := by simp_rw [← Finset.sum_mul]
    _ = B := by rw [γ.total_mass, one_mul]

private lemma glue_sum_z (γ₁ : Coupling μ ν) (γ₂ : Coupling ν ρ) (x : S) (y : T) :
    ∑ z, γ₁.w x y * γ₂.w y z / ν.w y = γ₁.w x y := by
  by_cases hy : ν.w y = 0
  · simp only [γ₁.eq_zero_of_col hy, zero_mul, zero_div, sum_const_zero]
  · have hstep : ∑ z, γ₁.w x y * γ₂.w y z / ν.w y
        = γ₁.w x y * (∑ z, γ₂.w y z) / ν.w y := by
      rw [Finset.mul_sum, Finset.sum_div]
    rw [hstep, γ₂.sum_row y, mul_div_assoc, div_self hy, mul_one]

private lemma glue_sum_x (γ₁ : Coupling μ ν) (γ₂ : Coupling ν ρ) (y : T) (z : U) :
    ∑ x, γ₁.w x y * γ₂.w y z / ν.w y = γ₂.w y z := by
  by_cases hy : ν.w y = 0
  · simp only [γ₂.eq_zero_of_row hy, mul_zero, zero_div, sum_const_zero]
  · have hstep : ∑ x, γ₁.w x y * γ₂.w y z / ν.w y
        = (∑ x, γ₁.w x y) * γ₂.w y z / ν.w y := by
      rw [Finset.sum_mul, Finset.sum_div]
    rw [hstep, γ₁.sum_col y, mul_comm, mul_div_assoc, div_self hy, mul_one]

/-- The glued coupling: transport `μ → ν` by `γ₁` and then `ν → ρ` by `γ₂`,
disintegrating through the middle marginal. -/
noncomputable def glue (γ₁ : Coupling μ ν) (γ₂ : Coupling ν ρ) : Coupling μ ρ where
  w := fun x z => ∑ y, γ₁.w x y * γ₂.w y z / ν.w y
  nonneg := fun x z => Finset.sum_nonneg fun y _ =>
    div_nonneg (mul_nonneg (γ₁.nonneg x y) (γ₂.nonneg y z)) (ν.nonneg y)
  sum_row := fun x => by
    rw [Finset.sum_comm]
    simp_rw [glue_sum_z γ₁ γ₂ x]
    exact γ₁.sum_row x
  sum_col := fun z => by
    rw [Finset.sum_comm]
    simp_rw [glue_sum_x γ₁ γ₂ (z := z)]
    exact γ₂.sum_col z

/-- Cost of the glued coupling obeys the triangle inequality. -/
lemma glue_cost_le (γ₁ : Coupling μ ν) (γ₂ : Coupling ν ρ)
    {d₁ : S → T → ℝ} {d₂ : T → U → ℝ} {d₃ : S → U → ℝ}
    (htri : ∀ x y z, d₃ x z ≤ d₁ x y + d₂ y z) :
    (γ₁.glue γ₂).cost d₃ ≤ γ₁.cost d₁ + γ₂.cost d₂ := by
  have ht0 : ∀ (x : S) (y : T) (z : U), 0 ≤ γ₁.w x y * γ₂.w y z / ν.w y := fun x y z =>
    div_nonneg (mul_nonneg (γ₁.nonneg x y) (γ₂.nonneg y z)) (ν.nonneg y)
  have hexpand : (γ₁.glue γ₂).cost d₃
      = ∑ x, ∑ z, ∑ y, γ₁.w x y * γ₂.w y z / ν.w y * d₃ x z := by
    unfold cost glue
    simp_rw [Finset.sum_mul]
  have hbound : ∑ x, ∑ z, ∑ y, γ₁.w x y * γ₂.w y z / ν.w y * d₃ x z
      ≤ ∑ x, ∑ z, ∑ y, γ₁.w x y * γ₂.w y z / ν.w y * (d₁ x y + d₂ y z) :=
    Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun z _ =>
      Finset.sum_le_sum fun y _ =>
        mul_le_mul_of_nonneg_left (htri x y z) (ht0 x y z)
  have h1 : ∑ x, ∑ z, ∑ y, γ₁.w x y * γ₂.w y z / ν.w y * d₁ x y = γ₁.cost d₁ := by
    unfold cost
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_mul, glue_sum_z γ₁ γ₂ x y]
  have h2 : ∑ x, ∑ z, ∑ y, γ₁.w x y * γ₂.w y z / ν.w y * d₂ y z = γ₂.cost d₂ := by
    unfold cost
    calc ∑ x, ∑ z, ∑ y, γ₁.w x y * γ₂.w y z / ν.w y * d₂ y z
        = ∑ z, ∑ x, ∑ y, γ₁.w x y * γ₂.w y z / ν.w y * d₂ y z := Finset.sum_comm
      _ = ∑ z, ∑ y, ∑ x, γ₁.w x y * γ₂.w y z / ν.w y * d₂ y z :=
          Finset.sum_congr rfl fun z _ => Finset.sum_comm
      _ = ∑ z, ∑ y, γ₂.w y z * d₂ y z := by
          refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ => ?_
          rw [← Finset.sum_mul, glue_sum_x γ₁ γ₂ y z]
      _ = ∑ y, ∑ z, γ₂.w y z * d₂ y z := Finset.sum_comm
  have hsplit : ∑ x, ∑ z, ∑ y, γ₁.w x y * γ₂.w y z / ν.w y * (d₁ x y + d₂ y z)
      = γ₁.cost d₁ + γ₂.cost d₂ := by
    simp_rw [mul_add, Finset.sum_add_distrib]
    rw [h1, h2]
  rw [hexpand]
  exact hbound.trans_eq hsplit

/-- Componentwise coupling of two one-step laws given a coupling of the
starting distributions and couplings of the kernels. -/
def mixBind {α : FinDist S} {β : FinDist T} (γ : Coupling α β)
    (K : S → FinDist S') (L : T → FinDist T')
    (κ : ∀ x y, Coupling (K x) (L y)) : Coupling (α.bind K) (β.bind L) where
  w := fun s' t' => ∑ x, ∑ y, γ.w x y * (κ x y).w s' t'
  nonneg := fun s' t' => Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
    mul_nonneg (γ.nonneg x y) ((κ x y).nonneg s' t')
  sum_row := fun s' => by
    calc ∑ t', ∑ x, ∑ y, γ.w x y * (κ x y).w s' t'
        = ∑ x, ∑ t', ∑ y, γ.w x y * (κ x y).w s' t' := Finset.sum_comm
      _ = ∑ x, ∑ y, ∑ t', γ.w x y * (κ x y).w s' t' :=
          Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ x, ∑ y, γ.w x y * (K x).w s' := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          rw [← Finset.mul_sum, (κ x y).sum_row s']
      _ = ∑ x, α.w x * (K x).w s' := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← Finset.sum_mul, γ.sum_row x]
      _ = (α.bind K).w s' := rfl
  sum_col := fun t' => by
    calc ∑ s', ∑ x, ∑ y, γ.w x y * (κ x y).w s' t'
        = ∑ x, ∑ s', ∑ y, γ.w x y * (κ x y).w s' t' := Finset.sum_comm
      _ = ∑ x, ∑ y, ∑ s', γ.w x y * (κ x y).w s' t' :=
          Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ x, ∑ y, γ.w x y * (L y).w t' := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          rw [← Finset.mul_sum, (κ x y).sum_col t']
      _ = ∑ y, ∑ x, γ.w x y * (L y).w t' := Finset.sum_comm
      _ = ∑ y, β.w y * (L y).w t' := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [← Finset.sum_mul, γ.sum_col y]
      _ = (β.bind L).w t' := rfl

lemma mixBind_cost {α : FinDist S} {β : FinDist T} (γ : Coupling α β)
    (K : S → FinDist S') (L : T → FinDist T') (κ : ∀ x y, Coupling (K x) (L y))
    (d : S' → T' → ℝ) :
    (γ.mixBind K L κ).cost d = ∑ x, ∑ y, γ.w x y * (κ x y).cost d := by
  unfold cost mixBind
  calc ∑ s', ∑ t', (∑ x, ∑ y, γ.w x y * (κ x y).w s' t') * d s' t'
      = ∑ s', ∑ t', ∑ x, ∑ y, γ.w x y * (κ x y).w s' t' * d s' t' := by
        refine Finset.sum_congr rfl fun s' _ => Finset.sum_congr rfl fun t' _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun x _ => by rw [Finset.sum_mul]
    _ = ∑ s', ∑ x, ∑ t', ∑ y, γ.w x y * (κ x y).w s' t' * d s' t' :=
        Finset.sum_congr rfl fun s' _ => Finset.sum_comm
    _ = ∑ x, ∑ s', ∑ t', ∑ y, γ.w x y * (κ x y).w s' t' * d s' t' := Finset.sum_comm
    _ = ∑ x, ∑ s', ∑ y, ∑ t', γ.w x y * (κ x y).w s' t' * d s' t' :=
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun s' _ => Finset.sum_comm
    _ = ∑ x, ∑ y, ∑ s', ∑ t', γ.w x y * (κ x y).w s' t' * d s' t' :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ x, ∑ y, γ.w x y * (κ x y).cost d := by
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        unfold cost
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s' _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t' _ => ?_
        rw [mul_assoc]

end Coupling

/-! ## The optimal transport cost -/

/-- The set of achievable transport costs between `μ` and `ν`. -/
def costSet (d : S → T → ℝ) (μ : FinDist S) (ν : FinDist T) : Set ℝ :=
  Set.range fun γ : Coupling μ ν => γ.cost d

lemma costSet_nonempty (d : S → T → ℝ) (μ : FinDist S) (ν : FinDist T) :
    (costSet d μ ν).Nonempty := ⟨_, ⟨Coupling.prod μ ν, rfl⟩⟩

lemma costSet_bddBelow {d : S → T → ℝ} (hd : ∀ x y, 0 ≤ d x y) (μ : FinDist S) (ν : FinDist T) :
    BddBelow (costSet d μ ν) := by
  refine ⟨0, ?_⟩
  rintro r ⟨γ, rfl⟩
  exact γ.cost_nonneg hd

/-- Optimal transport cost between two finite distributions for cost `d`:
the infimum of `γ.cost d` over all couplings `γ`.  For `d = ham` this is the
`W_Ham` of the paper. -/
noncomputable def W (d : S → T → ℝ) (μ : FinDist S) (ν : FinDist T) : ℝ :=
  sInf (costSet d μ ν)

section Wlemmas

variable {d : S → T → ℝ} {μ : FinDist S} {ν : FinDist T}

lemma W_le_cost (hd : ∀ x y, 0 ≤ d x y) (γ : Coupling μ ν) :
    W d μ ν ≤ γ.cost d :=
  csInf_le (costSet_bddBelow hd μ ν) ⟨γ, rfl⟩

lemma W_nonneg (hd : ∀ x y, 0 ≤ d x y) : 0 ≤ W d μ ν := by
  refine le_csInf (costSet_nonempty d μ ν) ?_
  rintro r ⟨γ, rfl⟩
  exact γ.cost_nonneg hd

lemma le_W {c : ℝ} (h : ∀ γ : Coupling μ ν, c ≤ γ.cost d) : c ≤ W d μ ν := by
  refine le_csInf (costSet_nonempty d μ ν) ?_
  rintro r ⟨γ, rfl⟩
  exact h γ

lemma W_le_bound {B : ℝ} (hd : ∀ x y, 0 ≤ d x y) (hB : ∀ x y, d x y ≤ B) :
    W d μ ν ≤ B :=
  (W_le_cost hd (Coupling.prod μ ν)).trans ((Coupling.prod μ ν).cost_le_bound hB)

/-- Near-optimal couplings exist. -/
lemma exists_coupling_lt (_hd : ∀ x y, 0 ≤ d x y) {ε : ℝ} (hε : 0 < ε) :
    ∃ γ : Coupling μ ν, γ.cost d < W d μ ν + ε := by
  obtain ⟨r, hr, hlt⟩ := exists_lt_of_csInf_lt (costSet_nonempty d μ ν)
    (lt_add_of_pos_right (W d μ ν) hε)
  obtain ⟨γ, rfl⟩ := hr
  exact ⟨γ, hlt⟩

end Wlemmas

/-- The transport cost from a distribution to itself vanishes (for a cost
vanishing on the diagonal). -/
lemma W_self [DecidableEq S] {d : S → S → ℝ} (hd : ∀ x y, 0 ≤ d x y)
    (hd0 : ∀ x, d x x = 0) (μ : FinDist S) : W d μ μ = 0 := by
  refine le_antisymm ?_ (W_nonneg hd)
  have hcost : (Coupling.diag μ).cost d = 0 := by
    unfold Coupling.cost
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
    show (if y = x then μ.w x else 0) * d x y = 0
    rcases eq_or_ne y x with h | h
    · subst h; rw [if_pos rfl, hd0, mul_zero]
    · rw [if_neg h, zero_mul]
  calc W d μ μ ≤ (Coupling.diag μ).cost d := W_le_cost hd _
    _ = 0 := hcost

/-- Triangle inequality for the optimal transport cost, via gluing. -/
lemma W_triangle {d₁ : S → T → ℝ} {d₂ : T → U → ℝ} {d₃ : S → U → ℝ}
    (hd₁ : ∀ x y, 0 ≤ d₁ x y) (hd₂ : ∀ x y, 0 ≤ d₂ x y) (hd₃ : ∀ x y, 0 ≤ d₃ x y)
    (htri : ∀ x y z, d₃ x z ≤ d₁ x y + d₂ y z)
    (μ : FinDist S) (ν : FinDist T) (ρ : FinDist U) :
    W d₃ μ ρ ≤ W d₁ μ ν + W d₂ ν ρ := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨γ₁, h₁⟩ := exists_coupling_lt (μ := μ) (ν := ν) hd₁ (half_pos hε)
  obtain ⟨γ₂, h₂⟩ := exists_coupling_lt (μ := ν) (ν := ρ) hd₂ (half_pos hε)
  have hglue := γ₁.glue_cost_le γ₂ htri
  have hW := W_le_cost hd₃ (γ₁.glue γ₂)
  linarith

/-- Transport between two one-step laws is bounded by the coupled average of
the pointwise transports. -/
lemma W_bind_le {d' : S' → T' → ℝ} (hd' : ∀ x y, 0 ≤ d' x y)
    {α : FinDist S} {β : FinDist T} (γ : Coupling α β)
    (K : S → FinDist S') (L : T → FinDist T') :
    W d' (α.bind K) (β.bind L) ≤ ∑ x, ∑ y, γ.w x y * W d' (K x) (L y) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hκ : ∀ x : S, ∀ y : T, ∃ κ : Coupling (K x) (L y),
      κ.cost d' < W d' (K x) (L y) + ε := fun x y => exists_coupling_lt hd' hε
  choose κ hκ using hκ
  have h1 : W d' (α.bind K) (β.bind L) ≤ (γ.mixBind K L κ).cost d' := W_le_cost hd' _
  rw [γ.mixBind_cost K L κ d'] at h1
  have h2 : ∑ x, ∑ y, γ.w x y * (κ x y).cost d'
      ≤ ∑ x, ∑ y, γ.w x y * (W d' (K x) (L y) + ε) := by
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    exact mul_le_mul_of_nonneg_left (hκ x y).le (γ.nonneg x y)
  have h3 : ∑ x, ∑ y, γ.w x y * (W d' (K x) (L y) + ε)
      = (∑ x, ∑ y, γ.w x y * W d' (K x) (L y)) + ε := by
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    rw [γ.total_mass, one_mul]
  linarith

/-- Averaged perturbation bound: same starting law, two kernels. -/
lemma W_bind_diag [DecidableEq S] {d' : S' → T' → ℝ} (hd' : ∀ x y, 0 ≤ d' x y)
    (α : FinDist S) (K : S → FinDist S') (L : S → FinDist T') :
    W d' (α.bind K) (α.bind L) ≤ ∑ x, α.w x * W d' (K x) (L x) := by
  refine (W_bind_le hd' (Coupling.diag α) K L).trans_eq ?_
  refine Finset.sum_congr rfl fun x _ => ?_
  have hterm : ∀ y, (Coupling.diag α).w x y * W d' (K x) (L y)
      = if y = x then α.w x * W d' (K x) (L y) else 0 := by
    intro y
    show (if y = x then α.w x else 0) * W d' (K x) (L y) = _
    rcases eq_or_ne y x with h | h
    · simp only [h, ↓reduceIte]
    · simp only [h, ↓reduceIte, zero_mul]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq' Finset.univ x fun y => α.w x * W d' (K x) (L y)]
  simp only [mem_univ, ↓reduceIte]

/-- A pointwise contraction estimate for a kernel lifts to arbitrary starting
distributions. -/
lemma W_bind_contract {d : S → S → ℝ} {d' : S' → S' → ℝ}
    (hd : ∀ x y, 0 ≤ d x y) (hd' : ∀ x y, 0 ≤ d' x y)
    {c : ℝ} (hc : 0 ≤ c) (K : S → FinDist S')
    (hK : ∀ x y, W d' (K x) (K y) ≤ c * d x y) (α β : FinDist S) :
    W d' (α.bind K) (β.bind K) ≤ c * W d α β := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hεc : 0 < ε / (c + 1) := by positivity
  obtain ⟨γ, hγ⟩ := exists_coupling_lt (μ := α) (ν := β) hd hεc
  have h1 := W_bind_le hd' γ K K
  have h2 : ∑ x, ∑ y, γ.w x y * W d' (K x) (K y) ≤ ∑ x, ∑ y, γ.w x y * (c * d x y) := by
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    exact mul_le_mul_of_nonneg_left (hK x y) (γ.nonneg x y)
  have h3 : ∑ x, ∑ y, γ.w x y * (c * d x y) = c * γ.cost d := by
    unfold Coupling.cost
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  have h4 : c * γ.cost d ≤ c * (W d α β + ε / (c + 1)) :=
    mul_le_mul_of_nonneg_left hγ.le hc
  have h5 : c * (ε / (c + 1)) ≤ ε := by
    rw [mul_div_assoc']
    rw [div_le_iff₀ (by linarith : (0:ℝ) < c + 1)]
    linarith
  linarith

/-! ## Stationary comparison (Lemma 5.1 of the paper) -/

/-- A distribution is stationary for a kernel if one step leaves it unchanged. -/
def IsStationary (K : S → FinDist S) (π : FinDist S) : Prop := π.bind K = π

/-- **Lemma 5.1 (Stationary comparison).**  If `P` contracts the transport
cost at rate `c < 1` from arbitrary starting laws, and `Q` is a one-step
perturbation of `P` of size `D`, then the stationary laws of `P` and `Q` are
within `D / (1 - c)`. -/
theorem stationary_comparison [DecidableEq S] {d : S → S → ℝ}
    (hd : ∀ x y, 0 ≤ d x y) (htri : ∀ x y z, d x z ≤ d x y + d y z)
    (P Q : S → FinDist S) (πP πQ : FinDist S)
    (hπP : IsStationary P πP) (hπQ : IsStationary Q πQ)
    {c : ℝ} (_hc0 : 0 ≤ c) (hc1 : c < 1)
    (hcontr : ∀ α β : FinDist S, W d (α.bind P) (β.bind P) ≤ c * W d α β)
    {D : ℝ} (hD : ∀ x, W d (P x) (Q x) ≤ D) :
    W d πP πQ ≤ D / (1 - c) := by
  have key : W d πP πQ ≤ c * W d πP πQ + D := by
    have hstep : W d πP πQ = W d (πP.bind P) (πQ.bind Q) := by
      rw [hπP, hπQ]
    have htriW := W_triangle hd hd hd htri (πP.bind P) (πQ.bind P) (πQ.bind Q)
    have hleft : W d (πP.bind P) (πQ.bind P) ≤ c * W d πP πQ := hcontr πP πQ
    have hright : W d (πQ.bind P) (πQ.bind Q) ≤ D := by
      refine (W_bind_diag hd πQ P Q).trans ?_
      have hsum : ∑ x, πQ.w x * W d (P x) (Q x) ≤ ∑ x, πQ.w x * D :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hD x) (πQ.nonneg x)
      have htot : ∑ x, πQ.w x * D = D := by rw [← Finset.sum_mul, πQ.sum_one, one_mul]
      linarith
    linarith [hstep ▸ htriW]
  have h1c : (0:ℝ) < 1 - c := by linarith
  rw [le_div_iff₀ h1c]
  linarith

end FinDist

end PottsCI

end

/-! ### Transplanted module `ZeroFreeness.Potts.Model.Real.Model` (`ZeroFreeness/Potts/Model/Real/Model.lean`) -/

section

/-!
# The finite Potts model with pinned boundary data

This file contains only the elementary model layer used by the coupling-
independence arguments.  A pinning is represented by its graph of free
vertices and, at each free vertex, the number of pinned neighbours of each
colour.  We define the soft Potts weight, partition function, normalized Gibbs
law, and the hard endpoint.

The final part proves a self-contained finite greedy list-colouring theorem and
uses it to establish hard feasibility when the number of colours is at least
the maximum constraint degree plus two.
-/

namespace PottsCI

open Finset

attribute [local instance] Classical.propDecidable

variable {V : Type*} {C : Type*}
variable [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]

/-- The data left after some vertices have been pinned: the simple graph on the
free vertices and the number of pinned neighbours of every colour. -/
structure PinningData (V C : Type*) where
  /-- The graph induced by the free vertices. -/
  graph : SimpleGraph V
  /-- `boundaryCount u c` is the number of pinned neighbours of `u` coloured
  `c`. -/
  boundaryCount : V → C → ℕ

namespace PinningData

variable (I : PinningData V C)

/-- The number of free-edge and pinned-neighbour constraints incident to `u`.
-/
noncomputable def constraintDegree (u : V) : ℕ :=
  I.graph.degree u + ∑ c, I.boundaryCount u c

/-- Every free vertex has total constraint degree at most `Δ`. -/
def DegreeBound (Δ : ℕ) : Prop := ∀ u, I.constraintDegree u ≤ Δ

/-! ## Soft Potts weights -/

/-- The antiferromagnetic Potts factor on one free edge: `x` for equal
colours, and `1` for unequal colours. -/
def edgeFactor (x : ℝ) (σ : V → C) (e : Sym2 V) : ℝ :=
  Sym2.lift
    ⟨fun u v => if σ u = σ v then x else 1, fun u v => by simp only [eq_comm]⟩ e

omit [Fintype V] [DecidableEq V] [Fintype C] in
@[simp]
lemma edgeFactor_mk (x : ℝ) (σ : V → C) (u v : V) :
    edgeFactor x σ s(u, v) = if σ u = σ v then x else 1 := rfl

/-- The unnormalized Potts weight of a colouring of the free vertices. -/
noncomputable def weight (x : ℝ) (σ : V → C) : ℝ :=
  (∏ u, x ^ I.boundaryCount u (σ u)) *
    ∏ e ∈ I.graph.edgeFinset, edgeFactor x σ e

/-- The pinned Potts partition function. -/
noncomputable def partition (x : ℝ) : ℝ :=
  ∑ σ : V → C, I.weight x σ

omit [DecidableEq V] [Fintype C] in
lemma weight_nonneg {x : ℝ} (hx : 0 ≤ x) (σ : V → C) : 0 ≤ I.weight x σ := by
  unfold weight
  refine mul_nonneg (Finset.prod_nonneg fun u _ => pow_nonneg hx _)
    (Finset.prod_nonneg fun e _ => ?_)
  induction e using Sym2.ind with
  | _ u v =>
    rw [edgeFactor_mk]
    split
    · exact hx
    · exact zero_le_one

omit [DecidableEq V] [Fintype C] in
lemma weight_pos {x : ℝ} (hx : 0 < x) (σ : V → C) : 0 < I.weight x σ := by
  unfold weight
  refine mul_pos (Finset.prod_pos fun u _ => pow_pos hx _)
    (Finset.prod_pos fun e _ => ?_)
  induction e using Sym2.ind with
  | _ u v =>
    rw [edgeFactor_mk]
    split
    · exact hx
    · exact one_pos

lemma partition_pos_of_parameter_pos [Nonempty C] {x : ℝ} (hx : 0 < x) :
    0 < I.partition x :=
  Finset.sum_pos (fun σ _ => I.weight_pos hx σ) Finset.univ_nonempty

/-- The normalized Gibbs law.  Its two proof arguments make explicit that the
parameter is nonnegative and that the normalizing partition function is
strictly positive. -/
noncomputable def gibbs (x : ℝ) (hx : 0 ≤ x) (hZ : 0 < I.partition x) :
    FinDist (V → C) where
  w := fun σ => I.weight x σ / I.partition x
  nonneg := fun σ => div_nonneg (I.weight_nonneg hx σ) hZ.le
  sum_one := by
    rw [← Finset.sum_div]
    exact div_self hZ.ne'

/-! ## The hard endpoint -/

/-- A hard colouring is proper on the free graph and avoids every colour
already present at a pinned neighbour. -/
def HardAdmissible (σ : V → C) : Prop :=
  (∀ u v, I.graph.Adj u v → σ u ≠ σ v) ∧
    ∀ u, I.boundaryCount u (σ u) = 0

omit [DecidableEq V] [Fintype C] in
/-- At the hard endpoint the Potts weight is the indicator of hard
admissibility. -/
lemma weight_zero_eq (σ : V → C) :
    I.weight 0 σ = if I.HardAdmissible σ then 1 else 0 := by
  unfold weight
  by_cases h : I.HardAdmissible σ
  · rw [if_pos h]
    obtain ⟨hproper, hboundary⟩ := h
    have hboundaryProduct : ∏ u, (0 : ℝ) ^ I.boundaryCount u (σ u) = 1 :=
      Finset.prod_eq_one fun u _ => by rw [hboundary u, pow_zero]
    have hedgeProduct : ∏ e ∈ I.graph.edgeFinset, edgeFactor 0 σ e = 1 := by
      refine Finset.prod_eq_one fun e he => ?_
      induction e using Sym2.ind with
      | _ u v =>
        rw [SimpleGraph.mem_edgeFinset] at he
        have hadj : I.graph.Adj u v := (SimpleGraph.mem_edgeSet _).mp he
        rw [edgeFactor_mk, if_neg (hproper u v hadj)]
    rw [hboundaryProduct, hedgeProduct, one_mul]
  · rw [if_neg h]
    by_cases hproper : ∀ u v, I.graph.Adj u v → σ u ≠ σ v
    · have hboundary : ¬ ∀ u, I.boundaryCount u (σ u) = 0 :=
        fun hb => h ⟨hproper, hb⟩
      push Not at hboundary
      obtain ⟨u₀, hu₀⟩ := hboundary
      have hboundaryProduct : ∏ u, (0 : ℝ) ^ I.boundaryCount u (σ u) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ u₀) (by rw [zero_pow hu₀])
      rw [hboundaryProduct, zero_mul]
    · push Not at hproper
      obtain ⟨u, v, hadj, heq⟩ := hproper
      have hmem : s(u, v) ∈ I.graph.edgeFinset := by
        rw [SimpleGraph.mem_edgeFinset]
        exact (SimpleGraph.mem_edgeSet _).mpr hadj
      have hedgeProduct : ∏ e ∈ I.graph.edgeFinset, edgeFactor 0 σ e = 0 :=
        Finset.prod_eq_zero hmem (by rw [edgeFactor_mk, if_pos heq])
      rw [hedgeProduct, mul_zero]

/-! ## A finite greedy list-colouring theorem -/

omit [Fintype C] in
/-- A finite simple graph is list-colourable whenever every vertex list has
more colours than the vertex degree.  This elementary theorem is stated
independently of the Potts model so that the only graph argument used for hard
feasibility is explicit. -/
lemma exists_proper_listColoring [Nonempty C] (G : SimpleGraph V) (L : V → Finset C)
    (hL : ∀ u, G.degree u + 1 ≤ (L u).card) :
    ∃ σ : V → C, (∀ u v, G.Adj u v → σ u ≠ σ v) ∧ ∀ u, σ u ∈ L u := by
  have colourSubset : ∀ s : Finset V, ∃ σ : V → C,
      (∀ u ∈ s, ∀ v ∈ s, G.Adj u v → σ u ≠ σ v) ∧
        ∀ u ∈ s, σ u ∈ L u := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨fun _ => Classical.arbitrary C, by simp, by simp⟩
    | @insert u₀ s hu₀ ih =>
      obtain ⟨σ, hproper, hlist⟩ := ih
      have husedCard : ((s.filter fun v => G.Adj u₀ v).image σ).card < (L u₀).card := by
        have himage : ((s.filter fun v => G.Adj u₀ v).image σ).card ≤
            (s.filter fun v => G.Adj u₀ v).card := Finset.card_image_le
        have hneighbours : (s.filter fun v => G.Adj u₀ v).card ≤ G.degree u₀ := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          refine Finset.card_le_card fun v hv => ?_
          rw [SimpleGraph.mem_neighborFinset]
          exact (Finset.mem_filter.mp hv).2
        have hlistSize := hL u₀
        omega
      have hfresh : (L u₀ \ ((s.filter fun v => G.Adj u₀ v).image σ)).Nonempty := by
        rw [← Finset.card_pos]
        have hdiff := Finset.le_card_sdiff ((s.filter fun v => G.Adj u₀ v).image σ) (L u₀)
        omega
      obtain ⟨c₀, hc₀⟩ := hfresh
      have hc₀List : c₀ ∈ L u₀ := (Finset.mem_sdiff.mp hc₀).1
      have hc₀Fresh : c₀ ∉ (s.filter fun v => G.Adj u₀ v).image σ :=
        (Finset.mem_sdiff.mp hc₀).2
      refine ⟨Function.update σ u₀ c₀, ?_, ?_⟩
      · intro u hu v hv hadj
        rcases Finset.mem_insert.mp hu with rfl | hu' <;>
          rcases Finset.mem_insert.mp hv with rfl | hv'
        · exact absurd hadj G.irrefl
        · have hvne : v ≠ u := fun h => hu₀ (h ▸ hv')
          rw [Function.update_apply, Function.update_apply, if_pos rfl, if_neg hvne]
          intro hcc
          exact hc₀Fresh
            (Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨hv', hadj⟩, hcc.symm⟩)
        · have hune : u ≠ v := fun h => hu₀ (h ▸ hu')
          rw [Function.update_apply, Function.update_apply, if_pos rfl, if_neg hune]
          intro hcc
          exact hc₀Fresh
            (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨hu', hadj.symm⟩, hcc⟩)
        · have hune : u ≠ u₀ := fun h => hu₀ (h ▸ hu')
          have hvne : v ≠ u₀ := fun h => hu₀ (h ▸ hv')
          rw [Function.update_apply, Function.update_apply, if_neg hune, if_neg hvne]
          exact hproper u hu' v hv' hadj
      · intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · rw [Function.update_apply, if_pos rfl]
          exact hc₀List
        · have hune : u ≠ u₀ := fun h => hu₀ (h ▸ hu')
          rw [Function.update_apply, if_neg hune]
          exact hlist u hu'
  obtain ⟨σ, hproper, hlist⟩ := colourSubset Finset.univ
  exact ⟨σ,
    fun u v hadj => hproper u (Finset.mem_univ u) v (Finset.mem_univ v) hadj,
    fun u => hlist u (Finset.mem_univ u)⟩

/-- The hard effective list at `u`: the colours absent from its pinned
neighbourhood. -/
noncomputable def hardList (u : V) : Finset C :=
  Finset.univ.filter fun c => I.boundaryCount u c = 0

omit [DecidableEq V] [DecidableEq C] in
/-- Under `q ≥ Δ + 2`, every hard effective list has at least two more
colours than the free degree. -/
lemma card_hardList {Δ : ℕ} (hdegree : I.DegreeBound Δ)
    (hcolours : Δ + 2 ≤ Fintype.card C) (u : V) :
    I.graph.degree u + 2 ≤ (I.hardList u).card := by
  have hsplit : (Finset.univ.filter fun c => I.boundaryCount u c = 0).card +
      (Finset.univ.filter fun c => ¬ I.boundaryCount u c = 0).card = Fintype.card C := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ]
  have hforbidden : (Finset.univ.filter fun c => ¬ I.boundaryCount u c = 0).card ≤
      ∑ c, I.boundaryCount u c := by
    calc
      (Finset.univ.filter fun c => ¬ I.boundaryCount u c = 0).card =
          ∑ c ∈ Finset.univ.filter (fun c => ¬ I.boundaryCount u c = 0), 1 := by
            rw [Finset.card_eq_sum_ones]
      _ ≤ ∑ c ∈ Finset.univ.filter (fun c => ¬ I.boundaryCount u c = 0),
          I.boundaryCount u c := by
            refine Finset.sum_le_sum fun c hc => ?_
            have hcpos := (Finset.mem_filter.mp hc).2
            omega
      _ ≤ ∑ c, I.boundaryCount u c := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
            intro c _ _
            exact Nat.zero_le _
  have htotal := hdegree u
  unfold constraintDegree at htotal
  unfold hardList
  omega

/-- Hard feasibility for finite pinned Potts instances. -/
lemma exists_hardAdmissible [Nonempty C] {Δ : ℕ} (hdegree : I.DegreeBound Δ)
    (hcolours : Δ + 2 ≤ Fintype.card C) :
    ∃ σ : V → C, I.HardAdmissible σ := by
  obtain ⟨σ, hproper, hlist⟩ := exists_proper_listColoring I.graph I.hardList (fun u => by
    have hsize := I.card_hardList hdegree hcolours u
    omega)
  refine ⟨σ, hproper, fun u => ?_⟩
  exact (Finset.mem_filter.mp (hlist u)).2

/-- The hard partition function is positive under `q ≥ Δ + 2`. -/
lemma partition_zero_pos [Nonempty C] {Δ : ℕ} (hdegree : I.DegreeBound Δ)
    (hcolours : Δ + 2 ≤ Fintype.card C) : 0 < I.partition 0 := by
  obtain ⟨σ₀, hσ₀⟩ := I.exists_hardAdmissible hdegree hcolours
  have hweight : I.weight 0 σ₀ = 1 := by
    rw [I.weight_zero_eq, if_pos hσ₀]
  have hle : I.weight 0 σ₀ ≤ I.partition 0 :=
    Finset.single_le_sum (f := fun σ => I.weight 0 σ)
      (fun σ _ => I.weight_nonneg le_rfl σ) (Finset.mem_univ σ₀)
  rw [hweight] at hle
  linarith

/-- Positivity of the partition function throughout the nonnegative soft
regime, including the hard endpoint under the degree and colour assumptions.
-/
lemma partition_pos [Nonempty C] {Δ : ℕ} {x : ℝ} (hx : 0 ≤ x)
    (hdegree : I.DegreeBound Δ) (hcolours : Δ + 2 ≤ Fintype.card C) :
    0 < I.partition x := by
  rcases eq_or_lt_of_le hx with hzero | hpos
  · rw [← hzero]
    exact I.partition_zero_pos hdegree hcolours
  · exact I.partition_pos_of_parameter_pos hpos

end PinningData

end PottsCI

end

/-! ### Transplanted module `ZeroFreeness.Potts.Model.Real.ActiveConstraints` (`ZeroFreeness/Potts/Model/Real/ActiveConstraints.lean`) -/

section

/-!
# Active constraints for the soft Potts model

This file formalizes the elementary soft-to-hard expansion used by the
near-Vigoda and Carlson--Vigoda coupling arguments.  Every free edge is one
physical constraint, while a boundary colour of multiplicity `m` contributes
`m` separately labelled constraint occurrences.  Expanding

`x * 1[equality] + 1 * 1[inequality] = x + (1-x) * 1[inequality]`

over those occurrences gives an exact sum over active sets.  This module also
identifies the normalized conditional spin law with the uniform law on its
hard fibre.  Component-flip arguments remain in the model-specific coupling
modules.
-/

namespace PottsCI

open Finset

attribute [local instance] Classical.propDecidable

variable {V : Type*} {C : Type*}
variable [Fintype V] [Fintype C]

namespace PinningData

variable (I : PinningData V C)

/-- A free edge, carrying a proof that it belongs to the free graph. -/
abbrev FreeEdge (I : PinningData V C) := ↥I.graph.edgeFinset

/-- A separately labelled boundary occurrence.  The last coordinate records
which one of the `boundaryCount u c` pinned neighbours is meant. -/
abbrev BoundaryOccurrence (I : PinningData V C) :=
  Σ u : V, Σ c : C, Fin (I.boundaryCount u c)

/-- The finite type of all physical constraint occurrences. -/
abbrev Constraint (I : PinningData V C) := FreeEdge I ⊕ BoundaryOccurrence I

/-- A free edge is satisfied when it is bichromatic; a boundary occurrence of
colour `c` at `u` is satisfied when the free spin at `u` is not `c`. -/
def constraintSatisfied (σ : V → C) : Constraint I → Prop
  | Sum.inl e =>
      Sym2.lift
        ⟨fun u v => σ u ≠ σ v, fun u v => by simp only [ne_eq, ne_comm]⟩ e.1
  | Sum.inr ⟨u, c, _⟩ => σ u ≠ c

/-- The ordinary Potts factor belonging to one physical constraint. -/
noncomputable def constraintFactor (x : ℝ) (σ : V → C) (k : Constraint I) : ℝ :=
  if I.constraintSatisfied σ k then 1 else x

/-- The active contribution of one constraint: it is `1-x` if this constraint
may be activated at `σ`, and zero otherwise. -/
noncomputable def activationFactor (x : ℝ) (σ : V → C) (k : Constraint I) : ℝ :=
  if I.constraintSatisfied σ k then 1 - x else 0

/-- The contribution of a fixed active set.  Each member contributes its
activation weight; each inactive physical constraint contributes `x`. -/
noncomputable def activeSetWeight (x : ℝ) (σ : V → C)
    (A : Finset (Constraint I)) : ℝ := by
  classical
  exact (∏ k ∈ A, I.activationFactor x σ k) * ∏ _k ∈ Finset.univ \ A, x

/-- A colouring satisfies all hard inequalities selected by `A`. -/
def ActiveCompatible (σ : V → C) (A : Finset (Constraint I)) : Prop :=
  ∀ k ∈ A, I.constraintSatisfied σ k

/-- The set of constraints eligible for activation at `σ`. -/
noncomputable def eligibleSet (σ : V → C) : Finset (Constraint I) :=
  Finset.univ.filter fun k => I.constraintSatisfied σ k

/-- The scalar attached to an active set.  It does not depend on the spin
configuration; compatibility with the selected hard inequalities is recorded
separately. -/
noncomputable def activeScalar (x : ℝ) (A : Finset (Constraint I)) : ℝ := by
  exact (1 - x) ^ A.card * x ^ (Fintype.card (Constraint I) - A.card)

/-- The unnormalized joint spin--active-set weight. -/
noncomputable def jointActiveWeight (x : ℝ) (A : Finset (Constraint I))
    (σ : V → C) : ℝ :=
  if I.ActiveCompatible σ A then I.activeScalar x A else 0

/-- The hard fibre selected by an active set. -/
noncomputable def compatibleColorings (A : Finset (Constraint I)) : Finset (V → C) :=
  Finset.univ.filter fun σ => I.ActiveCompatible σ A

omit [Fintype C] in
@[simp]
lemma constraintFactor_freeEdge (x : ℝ) (σ : V → C) (e : FreeEdge I) :
    I.constraintFactor x σ (Sum.inl e) = edgeFactor x σ e.1 := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v =>
    simp only [constraintFactor, constraintSatisfied, Sym2.lift_mk, edgeFactor_mk]
    by_cases huv : σ u = σ v <;> simp only [huv, ne_eq, not_true_eq_false, ↓reduceIte,
        not_false_eq_true]

omit [Fintype C] in
@[simp]
lemma constraintFactor_boundary (x : ℝ) (σ : V → C) (u : V) (c : C)
    (i : Fin (I.boundaryCount u c)) :
    I.constraintFactor x σ (Sum.inr ⟨u, c, i⟩) =
      if σ u = c then x else 1 := by
  by_cases huc : σ u = c <;> simp only [constraintFactor, constraintSatisfied, huc, ne_eq,
      not_true_eq_false, ↓reduceIte, not_false_eq_true]

/-- Multiplying the factors of all separately labelled boundary occurrences
recovers the boundary part of the Potts weight. -/
lemma boundaryConstraintProduct (x : ℝ) (σ : V → C) :
    (∏ b : BoundaryOccurrence I, I.constraintFactor x σ (Sum.inr b)) =
      ∏ u, x ^ I.boundaryCount u (σ u) := by
  rw [Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun u _ => ?_
  rw [Fintype.prod_sigma]
  classical
  rw [Finset.prod_eq_single (σ u)]
  · simp only [constraintFactor_boundary, ↓reduceIte, prod_const, card_univ, Fintype.card_fin]
  · intro c _ hcu
    have huc : σ u ≠ c := fun h => hcu h.symm
    simp only [constraintFactor_boundary, huc, ↓reduceIte, prod_const_one]
  · simp only [mem_univ, not_true_eq_false, constraintFactor_boundary, ↓reduceIte, prod_const,
      card_univ, Fintype.card_fin, IsEmpty.forall_iff]

omit [Fintype C] in
/-- Multiplying the constraint factors over the free-edge occurrences recovers
the free-edge part of the Potts weight. -/
lemma freeEdgeConstraintProduct (x : ℝ) (σ : V → C) :
    (∏ e : FreeEdge I, I.constraintFactor x σ (Sum.inl e)) =
      ∏ e ∈ I.graph.edgeFinset, edgeFactor x σ e := by
  calc
    (∏ e : FreeEdge I, I.constraintFactor x σ (Sum.inl e)) =
        ∏ e : FreeEdge I, edgeFactor x σ e.1 := by
          refine Finset.prod_congr rfl fun e _ => ?_
          exact I.constraintFactor_freeEdge x σ e
    _ = ∏ e ∈ I.graph.edgeFinset, edgeFactor x σ e :=
      Finset.prod_coe_sort I.graph.edgeFinset (edgeFactor x σ)

/-- The original Potts weight is the product of its separately labelled
physical constraint factors. -/
lemma weight_eq_constraintProduct (x : ℝ) (σ : V → C) :
    I.weight x σ = ∏ k : Constraint I, I.constraintFactor x σ k := by
  rw [Fintype.prod_sum_type, I.freeEdgeConstraintProduct, I.boundaryConstraintProduct]
  simp only [weight, mul_comm]

omit [Fintype C] in
/-- The one-constraint soft-to-hard identity. -/
lemma constraintFactor_eq_activation_add (x : ℝ) (σ : V → C) (k : Constraint I) :
    I.constraintFactor x σ k = I.activationFactor x σ k + x := by
  by_cases hk : I.constraintSatisfied σ k
  · simp only [constraintFactor, hk, ↓reduceIte, activationFactor, sub_add_cancel]
  · simp only [constraintFactor, hk, ↓reduceIte, activationFactor, zero_add]

/-- Exact expansion of one spin weight as a sum over active sets. -/
lemma weight_eq_sum_activeSetWeight (x : ℝ) (σ : V → C) :
    I.weight x σ = ∑ A : Finset (Constraint I), I.activeSetWeight x σ A := by
  rw [I.weight_eq_constraintProduct]
  calc
    (∏ k : Constraint I, I.constraintFactor x σ k) =
        ∏ k : Constraint I, (I.activationFactor x σ k + x) := by
          refine Finset.prod_congr rfl fun k _ => ?_
          exact I.constraintFactor_eq_activation_add x σ k
    _ = ∑ A : Finset (Constraint I), I.activeSetWeight x σ A := by
      simpa only [Fintype.prod_sum_type, univ_eq_attach, activeSetWeight, prod_const,
        compl_eq_univ_sdiff] using
        (Fintype.prod_add (fun k : Constraint I => I.activationFactor x σ k)
          (fun _k : Constraint I => x))

@[simp]
lemma mem_eligibleSet (σ : V → C) (k : Constraint I) :
    k ∈ I.eligibleSet σ ↔ I.constraintSatisfied σ k := by
  simp only [eligibleSet, mem_filter, mem_univ, true_and]

/-- Closed form of the active-set scalar. -/
lemma activeScalar_eq (x : ℝ) (A : Finset (Constraint I)) :
    I.activeScalar x A =
      (1 - x) ^ A.card * x ^ (Fintype.card (Constraint I) - A.card) := by
  rfl

/-- On a compatible colouring, a fixed active set contributes its common
scalar and hence is independent of that colouring. -/
lemma activeSetWeight_eq_activeScalar {x : ℝ} {σ : V → C}
    {A : Finset (Constraint I)}
    (hA : I.ActiveCompatible σ A) :
    I.activeSetWeight x σ A = I.activeScalar x A := by
  classical
  have hactive : (∏ k ∈ A, I.activationFactor x σ k) = (1 - x) ^ A.card := by
    calc
      (∏ k ∈ A, I.activationFactor x σ k) = ∏ _k ∈ A, (1 - x : ℝ) := by
        refine Finset.prod_congr rfl fun k hk => ?_
        simp only [activationFactor, hA k hk, ↓reduceIte]
      _ = (1 - x) ^ A.card := Finset.prod_const _
  have hinactive : (∏ _k ∈ Finset.univ \ A, (x : ℝ)) =
      x ^ (Fintype.card (Constraint I) - A.card) := by
    rw [Finset.prod_const]
    congr 1
    simp only [card_sdiff, card_univ, Fintype.card_sum, Fintype.card_coe, Fintype.card_sigma,
      Fintype.card_fin, inter_univ]
  unfold activeSetWeight activeScalar
  rw [hactive, hinactive]

/-- An active set containing an unsatisfied constraint has zero contribution.
-/
lemma activeSetWeight_eq_zero {x : ℝ} {σ : V → C}
    {A : Finset (Constraint I)}
    (hA : ¬I.ActiveCompatible σ A) :
    I.activeSetWeight x σ A = 0 := by
  unfold ActiveCompatible at hA
  push Not at hA
  obtain ⟨k, hkA, hksat⟩ := hA
  unfold activeSetWeight
  rw [Finset.prod_eq_zero hkA]
  · exact zero_mul _
  · rw [activationFactor, if_neg hksat]

/-- A fixed-active-set contribution is exactly its joint spin--active-set
weight. -/
lemma activeSetWeight_eq_jointActiveWeight (x : ℝ) (σ : V → C)
    (A : Finset (Constraint I)) :
    I.activeSetWeight x σ A = I.jointActiveWeight x A σ := by
  by_cases hA : I.ActiveCompatible σ A
  · rw [I.activeSetWeight_eq_activeScalar hA, jointActiveWeight, if_pos hA]
  · rw [I.activeSetWeight_eq_zero hA, jointActiveWeight, if_neg hA]

/-- Summing out the active set recovers the original Potts spin weight. -/
lemma sum_jointActiveWeight_eq_weight (x : ℝ) (σ : V → C) :
    (∑ A : Finset (Constraint I), I.jointActiveWeight x A σ) = I.weight x σ := by
  rw [I.weight_eq_sum_activeSetWeight]
  symm
  refine Finset.sum_congr rfl fun A _ => ?_
  exact I.activeSetWeight_eq_jointActiveWeight x σ A

/-- The total joint mass above a fixed active set is its common scalar times
the cardinality of the corresponding hard fibre. -/
lemma sum_jointActiveWeight_fixedActive (x : ℝ) (A : Finset (Constraint I)) :
    (∑ σ : V → C, I.jointActiveWeight x A σ) =
      (I.compatibleColorings A).card * I.activeScalar x A := by
  classical
  calc
    (∑ σ : V → C, I.jointActiveWeight x A σ) =
        (∑ σ : V → C, if I.ActiveCompatible σ A then (1 : ℝ) else 0) *
          I.activeScalar x A := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun σ _ => ?_
            by_cases hσ : I.ActiveCompatible σ A <;>
              simp only [jointActiveWeight, hσ, ↓reduceIte, one_mul, zero_mul]
    _ = (I.compatibleColorings A).card * I.activeScalar x A := by
      congr 1
      simp only [sum_boole, compatibleColorings]

/-- The joint weight is nonnegative throughout the probabilistic interval. -/
lemma jointActiveWeight_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (A : Finset (Constraint I)) (σ : V → C) :
    0 ≤ I.jointActiveWeight x A σ := by
  by_cases hA : I.ActiveCompatible σ A
  · rw [jointActiveWeight, if_pos hA, I.activeScalar_eq]
    exact mul_nonneg (pow_nonneg (sub_nonneg.mpr hx1) _) (pow_nonneg hx0 _)
  · rw [jointActiveWeight, if_neg hA]

/-! ## The normalized conditional law -/

/-- The unnormalized marginal weight of an active set. -/
noncomputable def activeMass (x : ℝ) (A : Finset (Constraint I)) : ℝ :=
  ∑ σ : V → C, I.jointActiveWeight x A σ

lemma activeMass_eq (x : ℝ) (A : Finset (Constraint I)) :
    I.activeMass x A =
      (I.compatibleColorings A).card * I.activeScalar x A := by
  exact I.sum_jointActiveWeight_fixedActive x A

/-- Positive active-set mass forces the selected hard fibre to be nonempty.
This is the point that must not be omitted at `x = 0` or `x = 1`. -/
lemma compatibleColorings_nonempty_of_activeMass_pos {x : ℝ}
    {A : Finset (Constraint I)} (hmass : 0 < I.activeMass x A) :
    (I.compatibleColorings A).Nonempty := by
  by_contra hnone
  have hempty : I.compatibleColorings A = ∅ :=
    Finset.not_nonempty_iff_eq_empty.mp hnone
  rw [I.activeMass_eq, hempty] at hmass
  simp only [card_empty, CharP.cast_eq_zero, zero_mul, lt_self_iff_false] at hmass

/-- Positive active-set mass also forces its common scalar to be positive. -/
lemma activeScalar_pos_of_activeMass_pos {x : ℝ} {A : Finset (Constraint I)}
    (hmass : 0 < I.activeMass x A) : 0 < I.activeScalar x A := by
  have hproduct :
      0 < (I.compatibleColorings A).card * I.activeScalar x A := by
    rw [← I.activeMass_eq]
    exact hmass
  exact pos_of_mul_pos_right hproduct (Nat.cast_nonneg _)

/-- The normalized spin law obtained by conditioning the joint model on an
active set of strictly positive mass. -/
noncomputable def spinLawGivenActive (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (A : Finset (Constraint I)) (hmass : 0 < I.activeMass x A) : FinDist (V → C) where
  w := fun σ => I.jointActiveWeight x A σ / I.activeMass x A
  nonneg := fun σ => div_nonneg (I.jointActiveWeight_nonneg hx0 hx1 A σ) hmass.le
  sum_one := by
    rw [← Finset.sum_div]
    exact div_self hmass.ne'

@[simp]
lemma spinLawGivenActive_w (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (A : Finset (Constraint I)) (hmass : 0 < I.activeMass x A) (σ : V → C) :
    (I.spinLawGivenActive x hx0 hx1 A hmass).w σ =
      I.jointActiveWeight x A σ / I.activeMass x A := rfl

/-- The uniform probability law on the compatible hard fibre, represented on
the full colouring space and extended by zero outside the fibre. -/
noncomputable def uniformHardFibre (A : Finset (Constraint I))
    (hne : (I.compatibleColorings A).Nonempty) : FinDist (V → C) where
  w := fun σ =>
    if I.ActiveCompatible σ A then ((I.compatibleColorings A).card : ℝ)⁻¹ else 0
  nonneg := fun σ => by
    split
    · exact inv_nonneg.mpr (Nat.cast_nonneg _)
    · exact le_rfl
  sum_one := by
    classical
    have hcard : ((I.compatibleColorings A).card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hne)
    calc
      (∑ σ : V → C,
          if I.ActiveCompatible σ A then ((I.compatibleColorings A).card : ℝ)⁻¹ else 0) =
          (∑ σ : V → C, if I.ActiveCompatible σ A then (1 : ℝ) else 0) *
            ((I.compatibleColorings A).card : ℝ)⁻¹ := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun σ _ => ?_
              by_cases hσ : I.ActiveCompatible σ A <;> simp only [hσ, ↓reduceIte, one_mul, zero_mul]
      _ = ((I.compatibleColorings A).card : ℝ) *
            ((I.compatibleColorings A).card : ℝ)⁻¹ := by
              congr 1
              simp only [sum_boole, compatibleColorings]
      _ = 1 := mul_inv_cancel₀ hcard

@[simp]
lemma uniformHardFibre_w (A : Finset (Constraint I))
    (hne : (I.compatibleColorings A).Nonempty) (σ : V → C) :
    (I.uniformHardFibre A hne).w σ =
      if I.ActiveCompatible σ A then ((I.compatibleColorings A).card : ℝ)⁻¹ else 0 := rfl

/-- The genuine conditional-law statement: whenever the active set has
positive joint mass, conditioning on it makes the spin law uniform on the
proper list-colourings selected by its active hard inequalities. -/
theorem spinLawGivenActive_eq_uniformHardFibre {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (A : Finset (Constraint I)) (hmass : 0 < I.activeMass x A) :
    I.spinLawGivenActive x hx0 hx1 A hmass =
      I.uniformHardFibre A (I.compatibleColorings_nonempty_of_activeMass_pos hmass) := by
  apply PottsCI.FinDist.ext
  funext σ
  have hscalar : I.activeScalar x A ≠ 0 :=
    (I.activeScalar_pos_of_activeMass_pos hmass).ne'
  have hcard : ((I.compatibleColorings A).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr
      (I.compatibleColorings_nonempty_of_activeMass_pos hmass))
  by_cases hσ : I.ActiveCompatible σ A
  · rw [I.spinLawGivenActive_w, I.uniformHardFibre_w, if_pos hσ,
      jointActiveWeight, if_pos hσ, I.activeMass_eq]
    field_simp
  · rw [I.spinLawGivenActive_w, I.uniformHardFibre_w, if_neg hσ,
      jointActiveWeight, if_neg hσ, zero_div]

end PinningData

end PottsCI

end

/-! ### Transplanted module `ZeroFreeness.Potts.Model.Real.SoftKernel` (`ZeroFreeness/Potts/Model/Real/SoftKernel.lean`) -/

section

/-!
# The active-constraint soft kernel

This file formalizes the probabilistic composition used in the soft Potts
coupling arguments.  At a strictly positive parameter, one update first
samples the active constraints conditional on the present colouring, then
runs an arbitrary Markov kernel that preserves the uniform law on the
resulting hard fibre, and finally forgets the active set.

The proof is finite and exact.  Active sets of zero joint mass are allowed:
their transition kernel may be arbitrary, since the conditional active-set
law never selects them.  No irreducibility or reversibility assumption is
needed.
-/

namespace PottsCI

open Finset

attribute [local instance] Classical.propDecidable

variable {V C : Type*}
variable [Fintype V] [Fintype C]

namespace PinningData

variable (I : PinningData V C)

/-- A Markov kernel on colourings which stays inside a selected hard fibre
when it starts there, and preserves the uniform law on every nonempty fibre.

The support field records the intended hard dynamics explicitly.  The
stationarity proof below only consumes `stationary`; keeping both fields makes
the interface match the flip kernels used in the paper. -/
structure HardFibreKernel (A : Finset (Constraint I)) where
  kernel : (V → C) → FinDist (V → C)
  supported : ∀ σ τ, I.ActiveCompatible σ A →
    ¬ I.ActiveCompatible τ A → (kernel σ).w τ = 0
  stationary : ∀ hne : (I.compatibleColorings A).Nonempty,
    FinDist.IsStationary kernel (I.uniformHardFibre A hne)

/-- The conditional law of the active set given a colouring.  Strict
positivity of `x` makes the normalizing spin weight nonzero. -/
noncomputable def activeLawGivenSpin (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1)
    (σ : V → C) : FinDist (Finset (Constraint I)) where
  w := fun A => I.jointActiveWeight x A σ / I.weight x σ
  nonneg := fun A => div_nonneg
    (I.jointActiveWeight_nonneg hx0.le hx1.le A σ) (I.weight_pos hx0 σ).le
  sum_one := by
    rw [← Finset.sum_div, I.sum_jointActiveWeight_eq_weight]
    exact div_self (I.weight_pos hx0 σ).ne'

@[simp]
lemma activeLawGivenSpin_w (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1)
    (σ : V → C) (A : Finset (Constraint I)) :
    (I.activeLawGivenSpin x hx0 hx1 σ).w A =
      I.jointActiveWeight x A σ / I.weight x σ := rfl

/-- Sample an active set, take one step of its hard-fibre kernel, and discard
the active set.  Kernels belonging to zero-mass active sets are harmless and
may be chosen arbitrarily. -/
noncomputable def softKernel (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1)
    (H : ∀ A : Finset (Constraint I), HardFibreKernel I A) :
    (V → C) → FinDist (V → C) :=
  fun σ => (I.activeLawGivenSpin x hx0 hx1 σ).bind fun A => (H A).kernel σ

@[simp]
lemma softKernel_w (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1)
    (H : ∀ A : Finset (Constraint I), HardFibreKernel I A)
    (σ τ : V → C) :
    (I.softKernel x hx0 hx1 H σ).w τ =
      ∑ A : Finset (Constraint I),
        I.jointActiveWeight x A σ / I.weight x σ * ((H A).kernel σ).w τ := rfl

private lemma weighted_hard_step (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1)
    (H : ∀ A : Finset (Constraint I), HardFibreKernel I A)
    (A : Finset (Constraint I)) (τ : V → C) :
    (∑ σ : V → C, I.jointActiveWeight x A σ * ((H A).kernel σ).w τ) =
      I.jointActiveWeight x A τ := by
  by_cases hmass : 0 < I.activeMass x A
  · have hne : (I.compatibleColorings A).Nonempty :=
      I.compatibleColorings_nonempty_of_activeMass_pos hmass
    have hconditional :
        FinDist.IsStationary (H A).kernel
          (I.spinLawGivenActive x hx0.le hx1.le A hmass) := by
      rw [I.spinLawGivenActive_eq_uniformHardFibre hx0.le hx1.le A hmass]
      exact (H A).stationary hne
    have hcomponent := congrArg (fun μ : FinDist (V → C) => μ.w τ) hconditional
    have hnormalized :
        (∑ σ : V → C,
          I.jointActiveWeight x A σ / I.activeMass x A * ((H A).kernel σ).w τ) =
          I.jointActiveWeight x A τ / I.activeMass x A := by
      exact hcomponent
    calc
      (∑ σ : V → C,
          I.jointActiveWeight x A σ * ((H A).kernel σ).w τ) =
          I.activeMass x A *
            (∑ σ : V → C,
              I.jointActiveWeight x A σ / I.activeMass x A *
                ((H A).kernel σ).w τ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun σ _ => ?_
            field_simp
      _ = I.activeMass x A *
          (I.jointActiveWeight x A τ / I.activeMass x A) := by
            rw [hnormalized]
      _ = I.jointActiveWeight x A τ := by
            field_simp
  · have hmass0 : I.activeMass x A = 0 := by
      have hnonneg : 0 ≤ I.activeMass x A :=
        Finset.sum_nonneg fun σ _ => I.jointActiveWeight_nonneg hx0.le hx1.le A σ
      linarith
    have hjoint0 : ∀ σ : V → C, I.jointActiveWeight x A σ = 0 := by
      intro σ
      have hle : I.jointActiveWeight x A σ ≤ I.activeMass x A := by
        exact Finset.single_le_sum
          (fun ρ _ => I.jointActiveWeight_nonneg hx0.le hx1.le A ρ)
          (Finset.mem_univ σ)
      have hnonneg := I.jointActiveWeight_nonneg hx0.le hx1.le A σ
      linarith
    simp only [hjoint0, zero_mul, sum_const_zero]

/-- The Potts Gibbs law is stationary for the active-constraint soft kernel.

This is the exact finite Gibbs-sampler composition theorem used by both soft
flip arguments: conditional hard-fibre stationarity is the only dynamical
input. -/
theorem softKernel_stationary [Nonempty C]
    (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1)
    (H : ∀ A : Finset (Constraint I), HardFibreKernel I A) :
    FinDist.IsStationary (I.softKernel x hx0 hx1 H)
      (I.gibbs x hx0.le (I.partition_pos_of_parameter_pos hx0)) := by
  apply FinDist.ext
  funext τ
  simp only [FinDist.bind_w, softKernel_w]
  let Z := I.partition x
  have hZ : 0 < Z := I.partition_pos_of_parameter_pos hx0
  change
    (∑ σ : V → C,
      I.weight x σ / Z *
        ∑ A : Finset (Constraint I),
          I.jointActiveWeight x A σ / I.weight x σ * ((H A).kernel σ).w τ) =
      I.weight x τ / Z
  calc
    (∑ σ : V → C,
        I.weight x σ / Z *
          ∑ A : Finset (Constraint I),
            I.jointActiveWeight x A σ / I.weight x σ * ((H A).kernel σ).w τ) =
        ∑ σ : V → C, ∑ A : Finset (Constraint I),
          I.jointActiveWeight x A σ * ((H A).kernel σ).w τ / Z := by
            refine Finset.sum_congr rfl fun σ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun A _ => ?_
            have hw : I.weight x σ ≠ 0 := (I.weight_pos hx0 σ).ne'
            field_simp
    _ = ∑ A : Finset (Constraint I), ∑ σ : V → C,
          I.jointActiveWeight x A σ * ((H A).kernel σ).w τ / Z := by
            rw [Finset.sum_comm]
    _ = ∑ A : Finset (Constraint I),
          (∑ σ : V → C,
            I.jointActiveWeight x A σ * ((H A).kernel σ).w τ) / Z := by
            refine Finset.sum_congr rfl fun A _ => ?_
            rw [Finset.sum_div]
    _ = ∑ A : Finset (Constraint I), I.jointActiveWeight x A τ / Z := by
            refine Finset.sum_congr rfl fun A _ => ?_
            rw [I.weighted_hard_step x hx0 hx1 H A τ]
    _ = (∑ A : Finset (Constraint I), I.jointActiveWeight x A τ) / Z := by
            rw [Finset.sum_div]
    _ = I.weight x τ / Z := by
            rw [I.sum_jointActiveWeight_eq_weight]

end PinningData

end PottsCI

end

/-! ### Transplanted module `ZeroFreeness.Coupling.Foundations.PathCoupling` (`ZeroFreeness/Coupling/Foundations/PathCoupling.lean`) -/

section

/-!
# Hamming distance, path coupling, and the total-variation bound

The Hamming metric on configuration spaces `V → C`, the path-coupling
argument (one-step contraction for adjacent configurations extends to
arbitrary pairs, and then to arbitrary starting distributions), and the
maximal-coupling bound `W ≤ B·‖μ − ν‖₁/2` used for the `x → 0` limit
(`EndpointContinuity`) and in CLMM Lemma 5.13 (`SphereCoupling`).
-/

namespace PottsCI

open Finset

variable {V : Type*} {C : Type*} [Fintype V] [DecidableEq C]

/-- Hamming distance between two configurations, as a natural number. -/
def hamCard (x y : V → C) : ℕ := (Finset.univ.filter fun u => x u ≠ y u).card

/-- Hamming distance as a real-valued cost function; this is the `Ham` of the
paper, and `FinDist.W ham` is the paper's `W_Ham`. -/
def ham (x y : V → C) : ℝ := hamCard x y

lemma ham_nonneg : ∀ x y : V → C, 0 ≤ ham x y := fun _ _ => Nat.cast_nonneg _

lemma hamCard_self (x : V → C) : hamCard x x = 0 := by simp only [hamCard, ne_eq, not_true_eq_false,
    filter_false, card_empty]

lemma ham_self (x : V → C) : ham x x = 0 := by simp only [ham, hamCard_self, CharP.cast_eq_zero]

lemma hamCard_comm (x y : V → C) : hamCard x y = hamCard y x := by
  unfold hamCard
  congr 1
  ext u
  simp only [ne_eq, mem_filter, mem_univ, true_and, ne_comm]

lemma ham_comm (x y : V → C) : ham x y = ham y x := by
  unfold ham; rw [hamCard_comm]

lemma hamCard_eq_zero {x y : V → C} (h : hamCard x y = 0) : x = y := by
  funext u
  by_contra hne
  have hu : u ∈ Finset.univ.filter fun v => x v ≠ y v := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hne
  rw [hamCard, Finset.card_eq_zero] at h
  rw [h] at hu
  exact absurd hu (Finset.notMem_empty u)

lemma hamCard_triangle [DecidableEq V] (x y z : V → C) :
    hamCard x z ≤ hamCard x y + hamCard y z := by
  unfold hamCard
  have hsub : (Finset.univ.filter fun u => x u ≠ z u)
      ⊆ (Finset.univ.filter fun u => x u ≠ y u) ∪ (Finset.univ.filter fun u => y u ≠ z u) := by
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra hcon
    push Not at hcon
    exact hu (hcon.1.trans hcon.2)
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

lemma ham_triangle [DecidableEq V] (x y z : V → C) : ham x z ≤ ham x y + ham y z := by
  unfold ham
  exact_mod_cast hamCard_triangle x y z

lemma hamCard_le_card (x y : V → C) : hamCard x y ≤ Fintype.card V := by
  refine (Finset.card_filter_le _ _).trans ?_
  rw [Finset.card_univ]

lemma ham_le_card (x y : V → C) : ham x y ≤ Fintype.card V := by
  unfold ham
  exact_mod_cast hamCard_le_card x y

/-- Going one step along a Hamming geodesic: if `x` and `y` are at Hamming
distance `k+1`, there is `z` adjacent to `x` with `hamCard z y = k`. -/
lemma exists_intermediate [DecidableEq V] {x y : V → C} {k : ℕ} (h : hamCard x y = k + 1) :
    ∃ z : V → C, hamCard x z = 1 ∧ hamCard z y = k := by
  have hne : (Finset.univ.filter fun u => x u ≠ y u).Nonempty := by
    rw [← Finset.card_pos, ← hamCard, h]
    exact Nat.succ_pos k
  obtain ⟨u, hu⟩ := hne
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
  refine ⟨Function.update x u (y u), ?_, ?_⟩
  · have hset : (Finset.univ.filter fun v => x v ≠ Function.update x u (y u) v) = {u} := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Function.update_apply]
      rcases eq_or_ne v u with rfl | hv
      · simpa only [↓reduceIte, ne_eq, iff_true] using hu
      · simp only [hv, ↓reduceIte, ne_eq, not_true_eq_false]
    rw [hamCard, hset, Finset.card_singleton]
  · have hset : (Finset.univ.filter fun v => Function.update x u (y u) v ≠ y v)
        = (Finset.univ.filter fun v => x v ≠ y v).erase u := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
        Function.update_apply]
      rcases eq_or_ne v u with rfl | hv
      · simp only [↓reduceIte, ne_eq, not_true_eq_false, false_and]
      · simp only [hv, ↓reduceIte, ne_eq, not_false_eq_true, true_and]
    rw [hamCard, hset, Finset.card_erase_of_mem (by simpa only [ne_eq, mem_filter, mem_univ,
        true_and] using hu), ← hamCard, h]
    omega

/-! ## The maximal-coupling (total variation) bound -/

/-- Transport cost is at most `B/2` times the `ℓ¹`-distance of the weight
functions, for any cost bounded by `B` and vanishing on the diagonal.  Proof by
the maximal coupling: couple the common mass `min μ ν` diagonally and the
residual masses independently. -/
lemma W_le_half_l1 {S : Type*} [Fintype S] [DecidableEq S] {d : S → S → ℝ} {B : ℝ}
    (hd : ∀ x y, 0 ≤ d x y) (hd0 : ∀ x, d x x = 0) (hB : ∀ x y, d x y ≤ B)
    (μ ν : FinDist S) :
    FinDist.W d μ ν ≤ B * (∑ x, |μ.w x - ν.w x|) / 2 := by
  classical
  set m : S → ℝ := fun x => min (μ.w x) (ν.w x) with hm
  set t : ℝ := ∑ x, (μ.w x - m x) with htdef
  have hm0 : ∀ x, 0 ≤ m x := fun x => le_min (μ.nonneg x) (ν.nonneg x)
  have hmμ : ∀ x, m x ≤ μ.w x := fun x => min_le_left _ _
  have hmν : ∀ x, m x ≤ ν.w x := fun x => min_le_right _ _
  have hμm0 : ∀ x, 0 ≤ μ.w x - m x := fun x => sub_nonneg.mpr (hmμ x)
  have hνm0 : ∀ x, 0 ≤ ν.w x - m x := fun x => sub_nonneg.mpr (hmν x)
  have ht0 : 0 ≤ t := Finset.sum_nonneg fun x _ => hμm0 x
  -- `t` is also the total residual mass on the `ν` side
  have htν : t = ∑ x, (ν.w x - m x) := by
    rw [htdef, Finset.sum_sub_distrib, Finset.sum_sub_distrib, μ.sum_one, ν.sum_one]
  -- `∑ |μ - ν| = 2 t`
  have habs : ∀ x, |μ.w x - ν.w x| = (μ.w x - m x) + (ν.w x - m x) := by
    intro x
    rcases le_total (μ.w x) (ν.w x) with h | h
    · rw [abs_of_nonpos (by linarith)]
      simp only [hm]
      rw [min_eq_left h]
      ring
    · rw [abs_of_nonneg (by linarith)]
      simp only [hm]
      rw [min_eq_right h]
      ring
  have hl1 : ∑ x, |μ.w x - ν.w x| = 2 * t := by
    calc ∑ x, |μ.w x - ν.w x| = ∑ x, ((μ.w x - m x) + (ν.w x - m x)) :=
          Finset.sum_congr rfl fun x _ => habs x
      _ = t + t := by rw [Finset.sum_add_distrib, ← htdef, ← htν]
      _ = 2 * t := by ring
  rcases eq_or_lt_of_le ht0 with ht | ht
  · -- no residual mass: `μ = ν`
    have hμν : μ = ν := by
      have hzero : ∀ x ∈ Finset.univ, μ.w x - m x = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun x _ => hμm0 x).mp (htdef.symm.trans ht.symm)
      have hzero' : ∀ x ∈ Finset.univ, ν.w x - m x = 0 := by
        have hn : (0:ℝ) = ∑ x, (ν.w x - m x) := ht.trans htν
        exact (Finset.sum_eq_zero_iff_of_nonneg fun x _ => hνm0 x).mp hn.symm
      ext x
      have h1 := hzero x (Finset.mem_univ x)
      have h2 := hzero' x (Finset.mem_univ x)
      linarith
    subst hμν
    rw [FinDist.W_self hd hd0]
    have hz : ∑ x, |μ.w x - μ.w x| = 0 := by simp only [sub_self, abs_zero, sum_const_zero]
    rw [hz]
    simp only [mul_zero, zero_div, Std.le_refl]
  · -- positive residual mass: exhibit the maximal coupling
    have htne : t ≠ 0 := ne_of_gt ht
    have hγ0 : ∀ x y : S, 0 ≤ (if y = x then m x else 0) + (μ.w x - m x) * (ν.w y - m y) / t := by
      intro x y
      refine add_nonneg ?_ (div_nonneg (mul_nonneg (hμm0 x) (hνm0 y)) ht0)
      split
      · exact hm0 x
      · exact le_rfl
    have hrow : ∀ x : S,
        ∑ y, ((if y = x then m x else 0) + (μ.w x - m x) * (ν.w y - m y) / t) = μ.w x := by
      intro x
      rw [Finset.sum_add_distrib]
      have h1 : ∑ y : S, (if y = x then m x else 0) = m x := by simp only [sum_ite_eq', mem_univ,
          ↓reduceIte]
      have h2 : ∑ y : S, (μ.w x - m x) * (ν.w y - m y) / t = μ.w x - m x := by
        rw [← Finset.sum_div, ← Finset.mul_sum, ← htν, mul_div_assoc, div_self htne, mul_one]
      rw [h1, h2]
      ring
    have hcol : ∀ y : S,
        ∑ x, ((if y = x then m x else 0) + (μ.w x - m x) * (ν.w y - m y) / t) = ν.w y := by
      intro y
      rw [Finset.sum_add_distrib]
      have h1 : ∑ x : S, (if y = x then m x else 0) = m y := by simp only [sum_ite_eq, mem_univ,
          ↓reduceIte]
      have h2 : ∑ x : S, (μ.w x - m x) * (ν.w y - m y) / t = ν.w y - m y := by
        rw [← Finset.sum_div, ← Finset.sum_mul, ← htdef, mul_comm, mul_div_assoc,
          div_self htne, mul_one]
      rw [h1, h2]
      ring
    set γ : FinDist.Coupling μ ν :=
      ⟨fun x y => (if y = x then m x else 0) + (μ.w x - m x) * (ν.w y - m y) / t,
        hγ0, hrow, hcol⟩ with hγdef
    have hcost : γ.cost d ≤ B * t := by
      have hterm : ∀ x y : S, γ.w x y * d x y
          = (if y = x then m x else 0) * d x y
            + (μ.w x - m x) * (ν.w y - m y) / t * d x y := by
        intro x y
        show ((if y = x then m x else 0) + (μ.w x - m x) * (ν.w y - m y) / t) * d x y = _
        ring
      have hpart1 : ∑ x, ∑ y, (if y = x then m x else 0) * d x y = 0 := by
        refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
        rcases eq_or_ne y x with rfl | h
        · rw [if_pos rfl, hd0, mul_zero]
        · rw [if_neg h, zero_mul]
      have hpart2 : ∑ x, ∑ y, (μ.w x - m x) * (ν.w y - m y) / t * d x y ≤ B * t := by
        have hb : ∀ x y : S, (μ.w x - m x) * (ν.w y - m y) / t * d x y
            ≤ (μ.w x - m x) * (ν.w y - m y) / t * B := fun x y =>
          mul_le_mul_of_nonneg_left (hB x y)
            (div_nonneg (mul_nonneg (hμm0 x) (hνm0 y)) ht0)
        calc ∑ x, ∑ y, (μ.w x - m x) * (ν.w y - m y) / t * d x y
            ≤ ∑ x, ∑ y, (μ.w x - m x) * (ν.w y - m y) / t * B :=
              Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hb x y
          _ = (∑ x, (μ.w x - m x)) * (∑ y, (ν.w y - m y)) * t⁻¹ * B := by
              simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum]
              conv_rhs => rw [Finset.sum_mul]
          _ = t * t * t⁻¹ * B := by rw [← htdef, ← htν]
          _ = B * t := by field_simp
      calc γ.cost d = ∑ x, ∑ y, γ.w x y * d x y := rfl
        _ = ∑ x, ∑ y, ((if y = x then m x else 0) * d x y
              + (μ.w x - m x) * (ν.w y - m y) / t * d x y) :=
            Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => hterm x y
        _ = (∑ x, ∑ y, (if y = x then m x else 0) * d x y)
              + ∑ x, ∑ y, (μ.w x - m x) * (ν.w y - m y) / t * d x y := by
            simp_rw [Finset.sum_add_distrib]
        _ ≤ 0 + B * t := add_le_add hpart1.le hpart2
        _ = B * t := by ring
    calc FinDist.W d μ ν ≤ γ.cost d := FinDist.W_le_cost hd γ
      _ ≤ B * t := hcost
      _ = B * (∑ x, |μ.w x - ν.w x|) / 2 := by rw [hl1]; ring

end PottsCI

end

/-! ### Transplanted module `ZeroFreeness.Coupling.Vigoda.ComponentCoupling` (`ZeroFreeness/Coupling/Vigoda/ComponentCoupling.lean`) -/

section

/-!
# Components and hard flip kernels for the near-Vigoda argument

This file formalizes the graph-theoretic layer below the one-step
near-Vigoda coupling.  In particular it supplies:

* two-colour components and component swaps;
* preservation of proper list-colourings and the double-flip identity;
* the Vigoda proposal kernel, reversibility, and stationarity on a hard fibre;
* the Hamming bounds used to complete a partial coupling;
* an exact structural interface for two active instances which agree away
  from their unique disagreement vertex.

The global, cross-proposal allocation of root-containing and off-root flip
masses is not asserted here; it is proved later, as
`conditionalHardCouplingEstimate` in `PottsCITheorem`.
-/

namespace PottsCI
namespace Vigoda

open Finset

attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false

variable {V C : Type*}
variable [Fintype V] [Fintype C]

/-! ## Hard list instances and two-colour components -/

/-- A finite graph together with the allowed colour list at every vertex. -/
structure HardListInstance (V C : Type*) where
  graph : SimpleGraph V
  list : V → Finset C

/-- Proper list-colourings of a hard instance. -/
def HardListInstance.IsProper (F : HardListInstance V C) (X : V → C) : Prop :=
  (∀ u v, F.graph.Adj u v → X u ≠ X v) ∧ ∀ u, X u ∈ F.list u

/-- Alternating adjacency for the colour pair `c₁,c₂`. -/
def alternatingAdj (G : SimpleGraph V) (X : V → C) (c₁ c₂ : C) (u v : V) : Prop :=
  G.Adj u v ∧ ((X u = c₁ ∧ X v = c₂) ∨ (X u = c₂ ∧ X v = c₁))

lemma alternatingAdj_comm_colours {G : SimpleGraph V} {X : V → C} {c₁ c₂ : C} {u v : V} :
    alternatingAdj G X c₁ c₂ u v ↔ alternatingAdj G X c₂ c₁ u v := by
  unfold alternatingAdj
  tauto

lemma alternatingAdj_symm {G : SimpleGraph V} {X : V → C} {c₁ c₂ : C} {u v : V}
    (h : alternatingAdj G X c₁ c₂ u v) : alternatingAdj G X c₁ c₂ v u := by
  refine ⟨h.1.symm, ?_⟩
  rcases h.2 with h | h
  · exact Or.inr ⟨h.2, h.1⟩
  · exact Or.inl ⟨h.2, h.1⟩

/-- The two-colour component containing `u`, represented as a finite set. -/
noncomputable def flipSet (G : SimpleGraph V) (X : V → C) (u : V) (c : C) : Finset V :=
  Finset.univ.filter fun w =>
    Relation.ReflTransGen (alternatingAdj G X (X u) c) u w

@[simp]
lemma mem_flipSet {G : SimpleGraph V} {X : V → C} {u : V} {c : C} {w : V} :
    w ∈ flipSet G X u c ↔
      Relation.ReflTransGen (alternatingAdj G X (X u) c) u w := by
  simp only [flipSet, mem_filter, mem_univ, true_and]

@[simp]
lemma self_mem_flipSet {G : SimpleGraph V} {X : V → C} {u : V} {c : C} :
    u ∈ flipSet G X u c :=
  mem_flipSet.mpr Relation.ReflTransGen.refl

lemma flipSet_nonempty {G : SimpleGraph V} {X : V → C} {u : V} {c : C} :
    (flipSet G X u c).Nonempty := ⟨u, self_mem_flipSet⟩

lemma flipSet_card_pos {G : SimpleGraph V} {X : V → C} {u : V} {c : C} :
    0 < (flipSet G X u c).card :=
  Finset.card_pos.mpr flipSet_nonempty

/-- Every vertex of a two-colour component has one of its two colours. -/
lemma colour_eq_of_mem_flipSet {G : SimpleGraph V} {X : V → C} {u : V} {c : C} {w : V}
    (hw : w ∈ flipSet G X u c) : X w = X u ∨ X w = c := by
  rw [mem_flipSet] at hw
  induction hw with
  | refl => exact Or.inl rfl
  | tail _ hstep _ =>
      rcases hstep.2 with h | h
      · exact Or.inr h.2
      · exact Or.inl h.2

/-- Swap `c₁` and `c₂` on `S`, leaving all other vertices unchanged. -/
noncomputable def flipConfiguration (X : V → C) (S : Finset V) (c₁ c₂ : C) : V → C :=
  fun w => if w ∈ S then if X w = c₁ then c₂ else c₁ else X w

@[simp]
lemma flipConfiguration_of_mem {X : V → C} {S : Finset V} {c₁ c₂ : C} {w : V}
    (hw : w ∈ S) :
    flipConfiguration X S c₁ c₂ w = if X w = c₁ then c₂ else c₁ := by
  simp only [flipConfiguration, hw, ↓reduceIte]

@[simp]
lemma flipConfiguration_of_not_mem {X : V → C} {S : Finset V} {c₁ c₂ : C} {w : V}
    (hw : w ∉ S) : flipConfiguration X S c₁ c₂ w = X w := by
  simp only [flipConfiguration, hw, ↓reduceIte]

lemma flipConfiguration_ne_iff {G : SimpleGraph V} {X : V → C} {u : V} {c : C}
    (hc : c ≠ X u) (w : V) :
    flipConfiguration X (flipSet G X u c) (X u) c w ≠ X w ↔
      w ∈ flipSet G X u c := by
  constructor
  · intro hne
    by_contra hw
    exact hne (flipConfiguration_of_not_mem hw)
  · intro hw
    rw [flipConfiguration_of_mem hw]
    by_cases h : X w = X u
    · simp only [h, ↓reduceIte, ne_eq, hc, not_false_eq_true]
    · rcases colour_eq_of_mem_flipSet hw with h' | h'
      · exact absurd h' h
      · rw [if_neg h, h']
        exact Ne.symm hc

/-- Every graph neighbour just outside a two-colour component avoids both
component colours. -/
lemma proper_boundary_colour {F : HardListInstance V C} {X : V → C}
    (hX : F.IsProper X) {u : V} {c : C} {w z : V}
    (hw : w ∈ flipSet F.graph X u c) (hz : z ∉ flipSet F.graph X u c)
    (hadj : F.graph.Adj w z) : X z ≠ X u ∧ X z ≠ c := by
  constructor
  · intro hzu
    apply hz
    rw [mem_flipSet]
    refine (mem_flipSet.mp hw).tail ⟨hadj, ?_⟩
    rcases colour_eq_of_mem_flipSet hw with h | h
    · exact absurd (h.trans hzu.symm) (hX.1 w z hadj)
    · exact Or.inr ⟨h, hzu⟩
  · intro hzc
    apply hz
    rw [mem_flipSet]
    refine (mem_flipSet.mp hw).tail ⟨hadj, ?_⟩
    rcases colour_eq_of_mem_flipSet hw with h | h
    · exact Or.inl ⟨h, hzc⟩
    · exact absurd (h.trans hzc.symm) (hX.1 w z hadj)

/-- Whether the proposed component swap respects all lists. -/
def flipAllowed (F : HardListInstance V C) (S : Finset V) (Y : V → C) : Prop :=
  ∀ w ∈ S, Y w ∈ F.list w

/-- An allowed component swap preserves proper list-colourings. -/
lemma flip_preserves_proper {F : HardListInstance V C} {X : V → C}
    (hX : F.IsProper X) {u : V} {c : C} (hc : c ≠ X u)
    (hAllowed : flipAllowed F (flipSet F.graph X u c)
      (flipConfiguration X (flipSet F.graph X u c) (X u) c)) :
    F.IsProper (flipConfiguration X (flipSet F.graph X u c) (X u) c) := by
  constructor
  · intro w z hadj
    by_cases hw : w ∈ flipSet F.graph X u c <;>
      by_cases hz : z ∈ flipSet F.graph X u c
    · rw [flipConfiguration_of_mem hw, flipConfiguration_of_mem hz]
      have hne := hX.1 w z hadj
      rcases colour_eq_of_mem_flipSet hw with h1 | h1 <;>
        rcases colour_eq_of_mem_flipSet hz with h2 | h2
      · exact absurd (h1.trans h2.symm) hne
      · rw [if_pos h1, if_neg (fun hh => hc (h2.symm.trans hh))]
        exact hc
      · rw [if_neg (fun hh => hc (h1.symm.trans hh)), if_pos h2]
        exact fun hh => hc hh.symm
      · exact absurd (h1.trans h2.symm) hne
    · rw [flipConfiguration_of_mem hw, flipConfiguration_of_not_mem hz]
      obtain ⟨hz1, hz2⟩ := proper_boundary_colour hX hw hz hadj
      split
      · exact fun hh => hz2 hh.symm
      · exact fun hh => hz1 hh.symm
    · rw [flipConfiguration_of_not_mem hw, flipConfiguration_of_mem hz]
      obtain ⟨hz1, hz2⟩ := proper_boundary_colour hX hz hw hadj.symm
      split
      · exact hz2
      · exact hz1
    · rw [flipConfiguration_of_not_mem hw, flipConfiguration_of_not_mem hz]
      exact hX.1 w z hadj
  · intro w
    by_cases hw : w ∈ flipSet F.graph X u c
    · exact hAllowed w hw
    · rw [flipConfiguration_of_not_mem hw]
      exact hX.2 w

@[simp]
lemma flipConfiguration_at_start {G : SimpleGraph V} {X : V → C} {u : V} {c : C} :
    flipConfiguration X (flipSet G X u c) (X u) c u = c := by
  rw [flipConfiguration_of_mem self_mem_flipSet, if_pos rfl]

/-- Double-flip identity: the reverse proposal has the same component and
returns to the original colouring. -/
lemma flip_involutive {F : HardListInstance V C} {X : V → C}
    (hX : F.IsProper X) {u : V} {c : C} (hc : c ≠ X u) :
    let X' := flipConfiguration X (flipSet F.graph X u c) (X u) c
    flipSet F.graph X' u (X u) = flipSet F.graph X u c ∧
      flipConfiguration X' (flipSet F.graph X u c) c (X u) = X := by
  dsimp only
  have hX'u : flipConfiguration X (flipSet F.graph X u c) (X u) c u = c :=
    flipConfiguration_at_start
  have hswap : ∀ w ∈ flipSet F.graph X u c,
      (flipConfiguration X (flipSet F.graph X u c) (X u) c w = c ↔ X w = X u) ∧
      (flipConfiguration X (flipSet F.graph X u c) (X u) c w = X u ↔ X w = c) := by
    intro w hw
    rw [flipConfiguration_of_mem hw]
    rcases colour_eq_of_mem_flipSet hw with h | h
    · rw [if_pos h]
      constructor
      · exact ⟨fun _ => h, fun _ => rfl⟩
      · exact ⟨fun hcu => absurd hcu hc,
          fun hwc => absurd (h.symm.trans hwc) (fun hh => hc hh.symm)⟩
    · have hne : X w ≠ X u := by simpa only [h, ne_eq] using hc
      rw [if_neg hne]
      constructor
      · exact ⟨fun hh => absurd hh.symm hc,
          fun hwu => absurd (h.symm.trans hwu) hc⟩
      · exact ⟨fun _ => h, fun _ => rfl⟩
  have hstepIff : ∀ w z, w ∈ flipSet F.graph X u c → z ∈ flipSet F.graph X u c →
      (alternatingAdj F.graph
          (flipConfiguration X (flipSet F.graph X u c) (X u) c) c (X u) w z ↔
        alternatingAdj F.graph X (X u) c w z) := by
    intro w z hw hz
    unfold alternatingAdj
    constructor
    · rintro ⟨hadj, h | h⟩
      · exact ⟨hadj, Or.inl ⟨((hswap w hw).1).mp h.1, ((hswap z hz).2).mp h.2⟩⟩
      · exact ⟨hadj, Or.inr ⟨((hswap w hw).2).mp h.1, ((hswap z hz).1).mp h.2⟩⟩
    · rintro ⟨hadj, h | h⟩
      · exact ⟨hadj, Or.inl ⟨((hswap w hw).1).mpr h.1, ((hswap z hz).2).mpr h.2⟩⟩
      · exact ⟨hadj, Or.inr ⟨((hswap w hw).2).mpr h.1, ((hswap z hz).1).mpr h.2⟩⟩
  have hforward : ∀ w,
      Relation.ReflTransGen (alternatingAdj F.graph X (X u) c) u w →
      Relation.ReflTransGen
        (alternatingAdj F.graph
          (flipConfiguration X (flipSet F.graph X u c) (X u) c) c (X u)) u w := by
    intro w hw
    induction hw with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b z hab hstep ih =>
        have hbS : b ∈ flipSet F.graph X u c := mem_flipSet.mpr hab
        have hzS : z ∈ flipSet F.graph X u c := mem_flipSet.mpr (hab.tail hstep)
        exact ih.tail ((hstepIff b z hbS hzS).mpr hstep)
  have hbackward : ∀ w,
      Relation.ReflTransGen
        (alternatingAdj F.graph
          (flipConfiguration X (flipSet F.graph X u c) (X u) c) c (X u)) u w →
      w ∈ flipSet F.graph X u c := by
    intro w hw
    induction hw with
    | refl => exact self_mem_flipSet
    | @tail b z hab hstep ih =>
        by_contra hz
        obtain ⟨h1, h2⟩ := proper_boundary_colour hX ih hz hstep.1
        have hz' : flipConfiguration X (flipSet F.graph X u c) (X u) c z = X z :=
          flipConfiguration_of_not_mem hz
        rcases hstep.2 with h | h
        · exact h1 (hz' ▸ h.2)
        · exact h2 (hz' ▸ h.2)
  constructor
  · ext w
    rw [mem_flipSet, hX'u, mem_flipSet]
    constructor
    · intro hw
      exact mem_flipSet.mp (hbackward w hw)
    · exact hforward w
  · funext w
    by_cases hw : w ∈ flipSet F.graph X u c
    · rw [flipConfiguration_of_mem hw]
      rcases colour_eq_of_mem_flipSet hw with h | h
      · have hX'w : flipConfiguration X (flipSet F.graph X u c) (X u) c w = c :=
          ((hswap w hw).1).mpr h
        rw [hX'w, if_pos rfl, h]
      · have hX'w : flipConfiguration X (flipSet F.graph X u c) (X u) c w = X u :=
          ((hswap w hw).2).mpr h
        rw [hX'w, if_neg (fun hh => hc hh.symm), h]
    · rw [flipConfiguration_of_not_mem hw, flipConfiguration_of_not_mem hw]

/-! ## The Vigoda profile and hard transition -/

/-- A two-point distribution, used for accept/reject proposals. -/
def twoPoint {S : Type*} [Fintype S] [DecidableEq S]
    (accepted rejected : S) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : FinDist S where
  w := fun s => (if s = accepted then p else 0) +
    (if s = rejected then 1 - p else 0)
  nonneg := fun s => add_nonneg (by split <;> linarith) (by split <;> linarith)
  sum_one := by
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    ring

@[simp]
lemma twoPoint_w {S : Type*} [Fintype S] [DecidableEq S]
    (accepted rejected : S) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (s : S) :
    (twoPoint accepted rejected p hp0 hp1).w s =
      (if s = accepted then p else 0) + (if s = rejected then 1 - p else 0) := rfl

/-! ## Reversibility and stationarity of the hard transition -/

/-- Uniform probability law on the nonempty proper-colouring fibre. -/
noncomputable def uniformProperFibre (F : HardListInstance V C)
    (hne : ∃ X : V → C, F.IsProper X) : FinDist (V → C) where
  w := fun X => if F.IsProper X then
    (((Finset.univ.filter fun Y : V → C => F.IsProper Y).card : ℝ))⁻¹ else 0
  nonneg := fun X => by split <;> positivity
  sum_one := by
    obtain ⟨X, hX⟩ := hne
    have hpos : 0 < (Finset.univ.filter fun Y : V → C => F.IsProper Y).card := by
      exact Finset.card_pos.mpr ⟨X, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hX⟩⟩
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      mul_inv_cancel₀ (by exact_mod_cast hpos.ne')]

@[simp]
lemma uniformProperFibre_w (F : HardListInstance V C)
    (hne : ∃ X : V → C, F.IsProper X) (X : V → C) :
    (uniformProperFibre F hne).w X = if F.IsProper X then
      (((Finset.univ.filter fun Y : V → C => F.IsProper Y).card : ℝ))⁻¹ else 0 := rfl

/-! ## The concrete list instance selected by an active set -/

/-- Graph formed by the active free-edge occurrences. -/
noncomputable def activeGraph (I : PinningData V C)
    (A : Finset (PinningData.Constraint I)) : SimpleGraph V where
  Adj u v := ∃ e : PinningData.FreeEdge I,
    (Sum.inl e : PinningData.Constraint I) ∈ A ∧ e.1 = s(u, v)
  symm := ⟨by
    rintro u v ⟨e, he, hvalue⟩
    exact ⟨e, he, hvalue.trans Sym2.eq_swap⟩⟩
  loopless := ⟨by
    intro u
    rintro ⟨e, _, hvalue⟩
    have he := e.2
    rw [hvalue] at he
    simp only [SimpleGraph.mem_edgeFinset, Sym2.mk_isDiag_iff,
        SimpleGraph.not_mem_edgeSet_of_isDiag] at he⟩

/-- Colours not deleted by any active labelled boundary occurrence. -/
noncomputable def activeList (I : PinningData V C)
    (A : Finset (PinningData.Constraint I)) (u : V) : Finset C :=
  Finset.univ.filter fun c =>
    ¬ ∃ i : Fin (I.boundaryCount u c),
      (Sum.inr ⟨u, c, i⟩ : PinningData.Constraint I) ∈ A

/-- The hard list instance represented by an active set. -/
noncomputable def activeHardListInstance (I : PinningData V C)
    (A : Finset (PinningData.Constraint I)) : HardListInstance V C where
  graph := activeGraph I A
  list := activeList I A

/-- Exact bridge between the constraint-occurrence definition of an active
fibre and ordinary proper list-colourings. -/
theorem activeHardListInstance_isProper_iff
    (I : PinningData V C) (A : Finset (PinningData.Constraint I)) (X : V → C) :
    (activeHardListInstance I A).IsProper X ↔ I.ActiveCompatible X A := by
  constructor
  · rintro ⟨hedge, hlist⟩ k hk
    rcases k with e | b
    · rcases e with ⟨e, heI⟩
      induction e using Sym2.ind with
      | _ u v =>
          have hadj : (activeGraph I A).Adj u v :=
            ⟨⟨s(u, v), heI⟩, hk, rfl⟩
          exact hedge u v hadj
    · rcases b with ⟨u, c, i⟩
      have hallowed := hlist u
      simp only [activeHardListInstance, activeList, Finset.mem_filter,
        Finset.mem_univ, true_and] at hallowed
      intro huc
      apply hallowed
      subst huc
      exact ⟨i, hk⟩
  · intro hactive
    constructor
    · intro u v hadj
      rcases hadj with ⟨e, heA, hvalue⟩
      have hsatisfied := hactive (Sum.inl e) heA
      dsimp only [PinningData.constraintSatisfied] at hsatisfied
      rw [hvalue] at hsatisfied
      exact hsatisfied
    · intro u
      simp only [activeHardListInstance, activeList, Finset.mem_filter,
        Finset.mem_univ, true_and]
      rintro ⟨i, hi⟩
      have hsatisfied := hactive
        (Sum.inr ⟨u, X u, i⟩ : PinningData.Constraint I) hi
      exact hsatisfied rfl

/-! ## The exact root-local interface consumed by the allocation proof -/

/-- Two active hard instances generated from adjacent configurations agree
away from their unique disagreement vertex.  The extra two fields record the
regular-colour incident-edge agreement and the fact that one-sided root list
deletions can involve only the two root colours. -/
structure RootLocalPair (FX FY : HardListInstance V C)
    (X Y : V → C) (v : V) (a b : C) : Prop where
  X_root : X v = a
  Y_root : Y v = b
  colours_ne : a ≠ b
  agree_off_root : ∀ u, u ≠ v → X u = Y u
  properX : FX.IsProper X
  properY : FY.IsProper Y
  offRoot_edge_iff : ∀ u w, u ≠ v → w ≠ v →
    (FX.graph.Adj u w ↔ FY.graph.Adj u w)
  offRoot_list_eq : ∀ u, u ≠ v → FX.list u = FY.list u
  regular_root_edge_iff : ∀ u c, u ≠ v → X u = c → c ≠ a → c ≠ b →
    (FX.graph.Adj v u ↔ FY.graph.Adj v u)
  root_list_regular_iff : ∀ c, c ≠ a → c ≠ b →
    (c ∈ FX.list v ↔ c ∈ FY.list v)

/-- For a regular colour, alternating adjacency agrees away from the root. -/
lemma RootLocalPair.alternatingAdj_iff_off_root
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c₁ c₂ : C}
    (h : RootLocalPair FX FY X Y v a b)
    {u w : V} (hu : u ≠ v) (hw : w ≠ v) :
    alternatingAdj FX.graph X c₁ c₂ u w ↔ alternatingAdj FY.graph Y c₁ c₂ u w := by
  unfold alternatingAdj
  rw [h.offRoot_edge_iff u w hu hw, h.agree_off_root u hu, h.agree_off_root w hw]

/-- Alternating adjacency in the graph with the root removed. -/
def offRootAlternatingAdj (F : HardListInstance V C) (X : V → C)
    (v : V) (c₁ c₂ : C) (u w : V) : Prop :=
  u ≠ v ∧ w ≠ v ∧ alternatingAdj F.graph X c₁ c₂ u w

/-- A two-colour component computed after deleting the root. -/
noncomputable def offRootComponent (F : HardListInstance V C) (X : V → C)
    (v : V) (c₁ c₂ : C) (u : V) : Finset V :=
  Finset.univ.filter fun w =>
    Relation.ReflTransGen (offRootAlternatingAdj F X v c₁ c₂) u w

/-- The two active instances have exactly the same two-colour components after
the root is deleted. -/
lemma RootLocalPair.offRootComponent_eq
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c₁ c₂ : C}
    (h : RootLocalPair FX FY X Y v a b) (u : V) :
    offRootComponent FX X v c₁ c₂ u = offRootComponent FY Y v c₁ c₂ u := by
  have hrel : offRootAlternatingAdj FX X v c₁ c₂ =
      offRootAlternatingAdj FY Y v c₁ c₂ := by
    funext w z
    apply propext
    unfold offRootAlternatingAdj
    constructor
    · rintro ⟨hw, hz, hstep⟩
      exact ⟨hw, hz, (h.alternatingAdj_iff_off_root hw hz).mp hstep⟩
    · rintro ⟨hw, hz, hstep⟩
      exact ⟨hw, hz, (h.alternatingAdj_iff_off_root hw hz).mpr hstep⟩
  unfold offRootComponent
  rw [hrel]

/-! ## Coupled activations from common Bernoulli bits -/

/-- If `B` records the common successful Bernoulli bits, the active set at a
colouring is obtained by retaining exactly the constraints eligible there. -/
noncomputable def activeSetFromBits (I : PinningData V C)
    (B : Finset (PinningData.Constraint I)) (X : V → C) :
    Finset (PinningData.Constraint I) := B ∩ I.eligibleSet X

@[simp]
lemma mem_activeSetFromBits (I : PinningData V C)
    (B : Finset (PinningData.Constraint I)) (X : V → C)
    (k : PinningData.Constraint I) :
    k ∈ activeSetFromBits I B X ↔ k ∈ B ∧ I.constraintSatisfied X k := by
  simp only [activeSetFromBits, mem_inter, PinningData.mem_eligibleSet]

lemma activeSetFromBits_compatible (I : PinningData V C)
    (B : Finset (PinningData.Constraint I)) (X : V → C) :
    I.ActiveCompatible X (activeSetFromBits I B X) := by
  intro k hk
  exact (mem_activeSetFromBits I B X k).mp hk |>.2

private lemma active_free_edge_satisfaction_iff
    (I : PinningData V C) (B : Finset (PinningData.Constraint I))
    (X Y : V → C) (u w : V) (hu : X u = Y u) (hw : X w = Y w)
    (e : PinningData.FreeEdge I) (hvalue : e.1 = s(u, w)) :
    (Sum.inl e : PinningData.Constraint I) ∈ activeSetFromBits I B X ↔
      (Sum.inl e : PinningData.Constraint I) ∈ activeSetFromBits I B Y := by
  simp only [mem_activeSetFromBits, and_congr_right_iff]
  intro _
  change Sym2.lift _ e.1 ↔ Sym2.lift _ e.1
  rw [hvalue]
  simp only [Sym2.lift_mk]
  rw [hu, hw]

private lemma active_boundary_satisfaction_iff
    (I : PinningData V C) (B : Finset (PinningData.Constraint I))
    (X Y : V → C) (u : V) (c : C) (hu : X u = Y u)
    (i : Fin (I.boundaryCount u c)) :
    (Sum.inr ⟨u, c, i⟩ : PinningData.Constraint I) ∈ activeSetFromBits I B X ↔
      (Sum.inr ⟨u, c, i⟩ : PinningData.Constraint I) ∈ activeSetFromBits I B Y := by
  simp only [mem_activeSetFromBits, PinningData.constraintSatisfied,
    and_congr_right_iff]
  intro _
  rw [hu]

/-- The common-bit construction produces exactly the root-local pair used by
the component proof.  This is the formal version of the paper's coupled-
activation root-locality lemma. -/
theorem rootLocalPair_activeSetFromBits
    (I : PinningData V C) (B : Finset (PinningData.Constraint I))
    (X Y : V → C) (v : V) (a b : C)
    (hXa : X v = a) (hYb : Y v = b) (hab : a ≠ b)
    (hagree : ∀ u, u ≠ v → X u = Y u) :
    RootLocalPair
      (activeHardListInstance I (activeSetFromBits I B X))
      (activeHardListInstance I (activeSetFromBits I B Y))
      X Y v a b := by
  refine
    { X_root := hXa
      Y_root := hYb
      colours_ne := hab
      agree_off_root := hagree
      properX := (activeHardListInstance_isProper_iff I _ X).mpr
        (activeSetFromBits_compatible I B X)
      properY := (activeHardListInstance_isProper_iff I _ Y).mpr
        (activeSetFromBits_compatible I B Y)
      offRoot_edge_iff := ?_
      offRoot_list_eq := ?_
      regular_root_edge_iff := ?_
      root_list_regular_iff := ?_ }
  · intro u w hu hw
    constructor
    · rintro ⟨e, he, hvalue⟩
      exact ⟨e,
        (active_free_edge_satisfaction_iff I B X Y u w
          (hagree u hu) (hagree w hw) e hvalue).mp he,
        hvalue⟩
    · rintro ⟨e, he, hvalue⟩
      exact ⟨e,
        (active_free_edge_satisfaction_iff I B X Y u w
          (hagree u hu) (hagree w hw) e hvalue).mpr he,
        hvalue⟩
  · intro u hu
    ext c
    simp only [activeHardListInstance, activeList, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · intro hX hcontra
      obtain ⟨i, hi⟩ := hcontra
      apply hX
      exact ⟨i, (active_boundary_satisfaction_iff I B X Y u c
        (hagree u hu) i).mpr hi⟩
    · intro hY hcontra
      obtain ⟨i, hi⟩ := hcontra
      apply hY
      exact ⟨i, (active_boundary_satisfaction_iff I B X Y u c
        (hagree u hu) i).mp hi⟩
  · intro u c hu huc hca hcb
    constructor
    · rintro ⟨e, he, hvalue⟩
      refine ⟨e, ?_, hvalue⟩
      rw [mem_activeSetFromBits] at he ⊢
      refine ⟨he.1, ?_⟩
      change Sym2.lift _ e.1
      rw [hvalue]
      simp only [Sym2.lift_mk]
      rw [hYb, ← hagree u hu, huc]
      exact hcb.symm
    · rintro ⟨e, he, hvalue⟩
      refine ⟨e, ?_, hvalue⟩
      rw [mem_activeSetFromBits] at he ⊢
      refine ⟨he.1, ?_⟩
      change Sym2.lift _ e.1
      rw [hvalue]
      simp only [Sym2.lift_mk]
      rw [hXa, huc]
      exact hca.symm
  · intro c hca hcb
    simp only [activeHardListInstance, activeList, Finset.mem_filter,
      Finset.mem_univ, true_and]
    have hXc : X v ≠ c := by simpa only [hXa, ne_eq] using hca.symm
    have hYc : Y v ≠ c := by simpa only [hYb, ne_eq] using hcb.symm
    simp only [mem_activeSetFromBits, PinningData.constraintSatisfied]
    constructor
    · rintro hnot ⟨i, hi, _⟩
      exact hnot ⟨i, hi, hXc⟩
    · rintro hnot ⟨i, hi, _⟩
      exact hnot ⟨i, hi, hYc⟩

/-! ## Hamming estimates for partial-coupling completion -/

end Vigoda
end PottsCI

end

/-! ### Transplanted module `ZeroFreeness.Coupling.CV.Arithmetic` (`ZeroFreeness/Coupling/CV/Arithmetic.lean`) -/

section

/-! Exact arithmetic for the Carlson--Vigoda profile in Appendix cv-1809.
All infinite-size estimates below are proved after an explicit zero-tail reduction.
These lemmas concern the stated profile and do not assume a coupling inequality. -/
namespace ZeroFreeness.Appendix.CV
noncomputable section

/-- Aggregate accepted-flip mass from the CV appendix. -/
def mass : ℕ → ℝ
  | 1 => 1
  | 2 => 81 / 250
  | 3 => 77 / 500
  | 4 => 11 / 125
  | 5 => 11 / 250
  | 6 => 11 / 1000
  | _ => 0

lemma mass_zero_of_seven_le (r : ℕ) (hr : 7 ≤ r) : mass r = 0 := by
  match r with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 => omega
  | _ + 7 => simp only [mass]

lemma mass_nonneg (r : ℕ) : 0 ≤ mass r := by
  by_cases h : r ≤ 6
  · interval_cases r <;> norm_num [mass]
  · rw [mass_zero_of_seven_le r (by omega)]

lemma mass_le_one (r : ℕ) : mass r ≤ 1 := by
  by_cases h : r ≤ 6
  · interval_cases r <;> norm_num [mass]
  · rw [mass_zero_of_seven_le r (by omega)]; norm_num

lemma mass_antitone {r s : ℕ} (hr : 1 ≤ r) (hrs : r ≤ s) : mass s ≤ mass r := by
  by_cases hs : s ≤ 6
  · interval_cases s <;> interval_cases r <;> norm_num [mass] at *
  · rw [mass_zero_of_seven_le s (by omega)]
    exact mass_nonneg r

lemma size_mass_le_one (r : ℕ) : (r : ℝ) * mass r ≤ 1 := by
  by_cases h : r ≤ 6
  · interval_cases r <;> norm_num [mass]
  · rw [mass_zero_of_seven_le r (by omega)]; norm_num

lemma sub_one_size_mass_le (r : ℕ) : ((r : ℝ) - 1) * mass r ≤ 81 / 250 := by
  by_cases h : r ≤ 6
  · interval_cases r <;> norm_num [mass]
  · rw [mass_zero_of_seven_le r (by omega)]; norm_num

lemma sub_two_size_mass_le (r : ℕ) : ((r : ℝ) - 2) * mass r ≤ 22 / 125 := by
  by_cases h : r ≤ 6
  · interval_cases r <;> norm_num [mass]
  · rw [mass_zero_of_seven_le r (by omega)]; norm_num

lemma root_colour_one_neighbour (r : ℕ) :
    (r : ℝ) * mass r - ((r + 1 : ℕ) : ℝ) * mass (r + 1) ≤ 44 / 125 := by
  by_cases h : r ≤ 6
  · interval_cases r <;> norm_num [mass]
  · rw [mass_zero_of_seven_le r (by omega),
      mass_zero_of_seven_le (r + 1) (by omega)]; norm_num

/-- The residual-mass rectangle includes infeasible and partially matched moves. -/
lemma pair_charge_le (r s : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s)
    {u w : ℝ} (hu : u ≤ mass r) (hw : w ≤ mass s) :
    r * u + s * w - min u w ≤ 1 + 81 / 250 := by
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hsR : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hru := (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg r)).trans (size_mass_le_one r)
  have hsw := (mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg s)).trans (size_mass_le_one s)
  have hru' := (mul_le_mul_of_nonneg_left hu (by linarith : 0 ≤ (r : ℝ) - 1)).trans
    (sub_one_size_mass_le r)
  have hsw' := (mul_le_mul_of_nonneg_left hw (by linarith : 0 ≤ (s : ℝ) - 1)).trans
    (sub_one_size_mass_le s)
  rcases le_total u w with h | h
  · rw [min_eq_left h]; linarith
  · rw [min_eq_right h]; linarith

def metricLower : ℝ := 1724 / 1809
def gap : ℝ := 59 / 226125
def bulk : ℝ := 1331 / 750
def low (gain loss : ℝ) : ℝ := max (2 - 81 / 250 + loss) (max (2 - 77 / 500 - gain) (226 / 125))

lemma high_multiplicity_arithmetic {k : ℝ} (hk : 3 ≤ k) :
    4 * (11 / 125) + k * (1 + 81 / 250) ≤ -1 + bulk * k := by
  unfold bulk
  linarith

/-- The excess is maximized at the balancing coefficients on the entire plane,
not just on the rectangle used by the paper. -/
theorem balancing_domination (H gain loss : ℝ) (k n₁₁ n₁₂ : ℕ)
    (hcount : n₁₁ + n₁₂ ≤ k) :
    H + loss * n₁₁ - gain * n₁₂ + 1 - k * low gain loss ≤
    H + (33 / 250) * n₁₁ - (19 / 500) * n₁₂ + 1 - k * (226 / 125) := by
  have ha : 2 - 81 / 250 + loss ≤ low gain loss := le_max_left _ _
  have hb : 2 - 77 / 500 - gain ≤ low gain loss :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hc : (226 / 125 : ℝ) ≤ low gain loss :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hn : (n₁₁ : ℝ) + n₁₂ ≤ k := by exact_mod_cast hcount
  have h₁ := mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg n₁₁)
  have h₂ := mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg n₁₂)
  have h₃ := mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hn)
  linarith

end
end ZeroFreeness.Appendix.CV

end

/-! ### Transplanted module `ZeroFreeness.Coupling.CV.Kernel` (`ZeroFreeness/Coupling/CV/Kernel.lean`) -/

section

/-! The actual CV hard and soft flip kernels. The profile changes the accepted
transition probabilities; detailed balance is proved again using the common
component involution, and soft stationarity follows from the active-fibre theorem. -/
namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda
attribute [local instance] Classical.propDecidable
variable {V C : Type*} [Fintype V] [Fintype C]

/-- Acceptance probability for a nontrivial proposal. -/
noncomputable def acceptanceProbability (F : HardListInstance V C)
    (X : V → C) (u : V) (c : C) : ℝ :=
  if flipAllowed F (flipSet F.graph X u c)
      (flipConfiguration X (flipSet F.graph X u c) (X u) c) then
    mass (flipSet F.graph X u c).card / (flipSet F.graph X u c).card
  else 0

omit [Fintype C] in
lemma acceptanceProbability_nonneg (F : HardListInstance V C)
    (X : V → C) (u : V) (c : C) : 0 ≤ acceptanceProbability F X u c := by
  unfold acceptanceProbability
  split
  · exact div_nonneg (mass_nonneg _) (Nat.cast_nonneg _)
  · exact le_rfl

lemma acceptanceProbability_le_one (F : HardListInstance V C)
    (X : V → C) (u : V) (c : C) : acceptanceProbability F X u c ≤ 1 := by
  unfold acceptanceProbability
  split
  · have hcard : (1 : ℝ) ≤ (flipSet F.graph X u c).card := by
      exact_mod_cast flipSet_card_pos (G := F.graph) (X := X) (u := u) (c := c)
    rw [div_le_one (by positivity)]
    exact (mass_le_one _).trans hcard
  · exact zero_le_one

/-- Outcome law for one proposal `(u,c)`. -/
noncomputable def proposalDistribution (F : HardListInstance V C)
    (X : V → C) (u : V) (c : C) : FinDist (V → C) :=
  if c = X u then FinDist.pure X
  else twoPoint (flipConfiguration X (flipSet F.graph X u c) (X u) c) X
    (acceptanceProbability F X u c)
    (acceptanceProbability_nonneg F X u c)
    (acceptanceProbability_le_one F X u c)

/-- One hard Carlson--Vigoda step. -/
noncomputable def hardStep [Nonempty V] [Nonempty C]
    (F : HardListInstance V C) (X : V → C) : FinDist (V → C) :=
  (FinDist.uniform (V × C)).bind fun p => proposalDistribution F X p.1 p.2

/-! ## Reversibility and stationarity of the hard transition -/

/-- A proposal with the wrong target colour at the proposal vertex cannot
move `X` to a distinct colouring `Y`. -/
lemma proposalDistribution_eq_zero {F : HardListInstance V C} {X Y : V → C}
    (hXY : X ≠ Y) (u : V) (c : C) (hc : c ≠ Y u) :
    (proposalDistribution F X u c).w Y = 0 := by
  unfold proposalDistribution
  split
  · simp only [FinDist.pure, Ne.symm hXY, ↓reduceIte]
  · rw [twoPoint_w]
    simp only [if_neg (show Y ≠ X from fun h => hXY h.symm), add_zero]
    rw [if_neg]
    intro hYflip
    apply hc
    have hroot := flipConfiguration_at_start
      (G := F.graph) (X := X) (u := u) (c := c)
    rw [← hYflip] at hroot
    exact hroot.symm

/-- The matched proposal from a proper colouring has the same transition
mass as its reverse proposal. -/
lemma proposalDistribution_reversible {F : HardListInstance V C} {X Y : V → C}
    (hX : F.IsProper X) (hY : F.IsProper Y) (hXY : X ≠ Y) (u : V) :
    (proposalDistribution F X u (Y u)).w Y =
      (proposalDistribution F Y u (X u)).w X := by
  by_cases hu : X u = Y u
  · unfold proposalDistribution
    rw [if_pos hu.symm, if_pos hu]
    simp only [FinDist.pure, Ne.symm hXY, ↓reduceIte, hXY]
  · have huY : Y u ≠ X u := fun h => hu h.symm
    unfold proposalDistribution
    rw [if_neg huY, if_neg hu, twoPoint_w, twoPoint_w]
    simp only [if_neg (show Y ≠ X from fun h => hXY h.symm),
      if_neg (show X ≠ Y from hXY), add_zero]
    by_cases hflip :
        Y = flipConfiguration X (flipSet F.graph X u (Y u)) (X u) (Y u)
    · obtain ⟨hset, hconf⟩ := flip_involutive hX (u := u) (c := Y u) huY
      rw [← hflip] at hset hconf
      unfold acceptanceProbability
      rw [hset, hconf, ← hflip]
      have hAllowedY : flipAllowed F (flipSet F.graph X u (Y u)) Y :=
        fun w _ => hY.2 w
      have hAllowedX : flipAllowed F (flipSet F.graph X u (Y u)) X :=
        fun w _ => hX.2 w
      simp only [↓reduceIte, hAllowedY, hAllowedX]
    · have hflip' :
          X ≠ flipConfiguration Y (flipSet F.graph Y u (X u)) (Y u) (X u) := by
        intro hflip'
        apply hflip
        obtain ⟨hset, hconf⟩ := flip_involutive hY (u := u) (c := X u) hu
        rw [← hflip'] at hset hconf
        rw [hset]
        exact hconf.symm
      simp only [hflip, ↓reduceIte, hflip']

lemma hardStep_w [Nonempty V] [Nonempty C]
    (F : HardListInstance V C) (X Y : V → C) :
    (hardStep F X).w Y = ∑ p : V × C,
      ((Fintype.card (V × C) : ℝ))⁻¹ *
        (proposalDistribution F X p.1 p.2).w Y := rfl

/-- Starting from a proper colouring, the hard transition stays in the
proper fibre. -/
lemma hardStep_support [Nonempty V] [Nonempty C]
    {F : HardListInstance V C} {X Y : V → C}
    (hX : F.IsProper X) (hY : ¬F.IsProper Y) : (hardStep F X).w Y = 0 := by
  rw [hardStep_w]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [mul_eq_zero]
  right
  obtain ⟨u, c⟩ := p
  have hXY : X ≠ Y := fun h => hY (h ▸ hX)
  unfold proposalDistribution
  split
  · simp only [FinDist.pure, Ne.symm hXY, ↓reduceIte]
  · rename_i hcx
    rw [twoPoint_w]
    simp only [if_neg (show Y ≠ X from fun h => hXY h.symm), add_zero]
    by_cases hYflip :
        Y = flipConfiguration X (flipSet F.graph X u c) (X u) c
    · rw [if_pos hYflip]
      unfold acceptanceProbability
      rw [if_neg]
      intro hAllowed
      exact hY (hYflip ▸ flip_preserves_proper hX hcx hAllowed)
    · rw [if_neg hYflip]

/-- Detailed balance of the hard Carlson--Vigoda transition on proper list-colourings.
-/
theorem hardStep_reversible [Nonempty V] [Nonempty C]
    {F : HardListInstance V C} {X Y : V → C}
    (hX : F.IsProper X) (hY : F.IsProper Y) :
    (hardStep F X).w Y = (hardStep F Y).w X := by
  rcases eq_or_ne X Y with rfl | hXY
  · rfl
  · rw [hardStep_w, hardStep_w, Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hleft :
        ∑ c : C, ((Fintype.card (V × C) : ℝ))⁻¹ *
            (proposalDistribution F X u c).w Y =
          ((Fintype.card (V × C) : ℝ))⁻¹ *
            (proposalDistribution F X u (Y u)).w Y := by
      refine Finset.sum_eq_single (Y u) (fun c _ hc => ?_)
        (fun h => absurd (Finset.mem_univ _) h)
      rw [proposalDistribution_eq_zero hXY u c hc, mul_zero]
    have hright :
        ∑ c : C, ((Fintype.card (V × C) : ℝ))⁻¹ *
            (proposalDistribution F Y u c).w X =
          ((Fintype.card (V × C) : ℝ))⁻¹ *
            (proposalDistribution F Y u (X u)).w X := by
      refine Finset.sum_eq_single (X u) (fun c _ hc => ?_)
        (fun h => absurd (Finset.mem_univ _) h)
      rw [proposalDistribution_eq_zero hXY.symm u c hc, mul_zero]
    rw [hleft, hright, proposalDistribution_reversible hX hY hXY u]

/-- The hard Carlson--Vigoda transition preserves the uniform hard-fibre law. -/
theorem hardStep_stationary [Nonempty V] [Nonempty C]
    (F : HardListInstance V C) (hne : ∃ X : V → C, F.IsProper X) :
    FinDist.IsStationary (hardStep F) (uniformProperFibre F hne) := by
  apply FinDist.ext
  funext Y
  simp only [FinDist.bind_w]
  by_cases hY : F.IsProper Y
  · have hterm : ∀ X : V → C,
        (uniformProperFibre F hne).w X * (hardStep F X).w Y =
          (uniformProperFibre F hne).w X * (hardStep F Y).w X := by
      intro X
      by_cases hX : F.IsProper X
      · rw [hardStep_reversible hX hY]
      · rw [uniformProperFibre_w, if_neg hX, zero_mul, zero_mul]
    rw [Finset.sum_congr rfl fun X _ => hterm X]
    have hsum :
        ∑ X : V → C, (uniformProperFibre F hne).w X * (hardStep F Y).w X =
          (((Finset.univ.filter fun Z : V → C => F.IsProper Z).card : ℝ))⁻¹ := by
      simp only [uniformProperFibre_w, ite_mul, zero_mul]
      rw [← Finset.sum_filter]
      rw [← Finset.mul_sum]
      have hfull :
          ∑ X ∈ Finset.univ.filter (fun Z : V → C => F.IsProper Z),
              (hardStep F Y).w X = ∑ X : V → C, (hardStep F Y).w X := by
        refine Finset.sum_subset (Finset.filter_subset _ _) ?_
        intro X _ hX
        apply hardStep_support hY
        intro hp
        exact hX (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)
      rw [hfull, FinDist.sum_one, mul_one]
    rw [hsum, uniformProperFibre_w, if_pos hY]
  · have hterm : ∀ X : V → C,
        (uniformProperFibre F hne).w X * (hardStep F X).w Y = 0 := by
      intro X
      by_cases hX : F.IsProper X
      · rw [hardStep_support hX hY, mul_zero]
      · rw [uniformProperFibre_w, if_neg hX, zero_mul]
    rw [Finset.sum_eq_zero fun X _ => hterm X,
      uniformProperFibre_w, if_neg hY]

/-- Package the concrete hard Carlson--Vigoda transition as the abstract hard-fibre
kernel consumed by `PinningData.softKernel`.  The sole bridge assumption says
that the supplied list instance represents exactly the inequalities selected
by the active set; there is no dynamical hypothesis left to prove. -/
noncomputable def hardFibreKernelOfListInstance [Nonempty V] [Nonempty C]
    (I : PinningData V C) (A : Finset (PinningData.Constraint I))
    (F : HardListInstance V C)
    (hrep : ∀ X : V → C, F.IsProper X ↔ I.ActiveCompatible X A) :
    PinningData.HardFibreKernel I A where
  kernel := hardStep F
  supported := by
    intro X Y hX hY
    apply hardStep_support ((hrep X).mpr hX)
    exact fun h => hY ((hrep Y).mp h)
  stationary := by
    intro hne
    have hproper : ∃ X : V → C, F.IsProper X := by
      obtain ⟨X, hX⟩ := hne
      exact ⟨X, (hrep X).mpr (Finset.mem_filter.mp hX).2⟩
    have hstat := hardStep_stationary F hproper
    have hfibres :
        I.uniformHardFibre A hne = uniformProperFibre F hproper := by
      apply FinDist.ext
      funext X
      rw [I.uniformHardFibre_w, uniformProperFibre_w]
      have hcard : (I.compatibleColorings A).card =
          (Finset.univ.filter fun Y : V → C => F.IsProper Y).card := by
        congr 1
        ext Y
        simp only [PinningData.compatibleColorings, Finset.mem_filter, Finset.mem_univ, true_and,
            hrep Y]
      rw [hcard]
      exact if_congr (hrep X).symm rfl rfl
    rw [hfibres]
    exact hstat

/-- Concrete CV transition on an active constraint fibre. -/
noncomputable def activeCVHardFibreKernel [Nonempty V] [Nonempty C]
    (I : PinningData V C) (A : Finset (PinningData.Constraint I)) :
    PinningData.HardFibreKernel I A :=
  hardFibreKernelOfListInstance I A (activeHardListInstance I A)
    (activeHardListInstance_isProper_iff I A)

/-- The soft CV kernel of Appendix cv-1809 at interior activities. -/
noncomputable def softCVKernel [Nonempty V] [Nonempty C]
    (I : PinningData V C) (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    (V → C) → FinDist (V → C) :=
  I.softKernel x hx0 hx1 fun A => activeCVHardFibreKernel I A

/-- Stationarity for the actual CV update, with no stationarity hypothesis. -/
theorem softCVKernel_stationary [Nonempty V] [Nonempty C]
    (I : PinningData V C) (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    FinDist.IsStationary (softCVKernel I x hx0 hx1)
      (I.gibbs x hx0.le (I.partition_pos_of_parameter_pos hx0)) :=
  I.softKernel_stationary x hx0 hx1 fun A => activeCVHardFibreKernel I A

end ZeroFreeness.Appendix.CV

end

/-! ### Transplanted module `ZeroFreeness.Coupling.Vigoda.HardFlipBoundary` (`ZeroFreeness/Coupling/Vigoda/HardFlipBoundary.lean`) -/

section

/-!
# One-colour list deletion for the concrete hard Vigoda kernel

All kernels in this module are the actual component-flip kernels.  A list
colour deletion can reject only the two-colour component containing its
vertex.  The proof below uses this geometry, rather than assuming a row
transport estimate.
-/

namespace PottsCI.Vigoda
open Finset
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]

/-- Delete one colour from one list, preserving the graph. -/
noncomputable def deleteListColour (F : HardListInstance V C) (r : V) (a : C) :
    HardListInstance V C where
  graph := F.graph
  list u := if u = r then (F.list u).erase a else F.list u

@[simp] lemma deleteListColour_graph (F : HardListInstance V C) (r : V) (a : C) :
    (deleteListColour F r a).graph = F.graph := rfl

lemma flipAllowed_deleteListColour_iff (F : HardListInstance V C) (r : V) (a : C)
    (S : Finset V) (Y : V → C) :
    flipAllowed (deleteListColour F r a) S Y ↔
      flipAllowed F S Y ∧ (r ∈ S → Y r ≠ a) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro u hu
      have hl := h u hu
      by_cases hur : u = r
      · subst u
        exact (Finset.mem_erase.mp (by simpa only [mem_erase, ne_eq, deleteListColour,
            ↓reduceIte] using hl)).2
      · simpa only [deleteListColour, hur, ↓reduceIte] using hl
    · intro hr
      have hl := h r hr
      exact (Finset.mem_erase.mp (by simpa only [mem_erase, ne_eq, deleteListColour,
          ↓reduceIte] using hl)).1
  · rintro ⟨h, ha⟩ u hu
    by_cases hur : u = r
    · subst u
      simpa only [deleteListColour, ↓reduceIte, mem_erase, ne_eq] using Finset.mem_erase.mpr ⟨ha hu,
          h r hu⟩
    · simpa only [deleteListColour, hur, ↓reduceIte] using h u hu

lemma alternating_reachable_reverse {G : SimpleGraph V} {X : V → C} {a b : C}
    {u v : V} (h : Relation.ReflTransGen (alternatingAdj G X a b) u v) :
    Relation.ReflTransGen (alternatingAdj G X a b) v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
      exact (Relation.ReflTransGen.single (alternatingAdj_symm hstep)).trans ih

lemma proposal_pair_of_changes_root {G : SimpleGraph V} {X : V → C}
    {u r : V} {c a : C} (hra : X r ≠ a)
    (hchange : flipConfiguration X (flipSet G X u c) (X u) c r = a) :
    (X u = X r ∧ c = a) ∨ (X u = a ∧ c = X r) := by
  have hr : r ∈ flipSet G X u c := by
    by_contra hn
    rw [flipConfiguration_of_not_mem hn] at hchange
    exact hra hchange
  rw [flipConfiguration_of_mem hr] at hchange
  by_cases h : X r = X u
  · rw [if_pos h] at hchange
    exact Or.inl ⟨h.symm, hchange⟩
  · rw [if_neg h] at hchange
    rcases colour_eq_of_mem_flipSet hr with h' | h'
    · exact (h h').elim
    · exact Or.inr ⟨hchange, h'.symm⟩

lemma flipSet_eq_of_changes_root {G : SimpleGraph V} {X : V → C}
    {u r : V} {c a : C} (hra : X r ≠ a)
    (hchange : flipConfiguration X (flipSet G X u c) (X u) c r = a) :
    flipSet G X u c = flipSet G X r a := by
  have hr : r ∈ flipSet G X u c := by
    by_contra hn
    rw [flipConfiguration_of_not_mem hn] at hchange
    exact hra hchange
  have hp := proposal_pair_of_changes_root hra hchange
  have hrel : alternatingAdj G X (X u) c = alternatingAdj G X (X r) a := by
    funext w z
    apply propext
    rcases hp with ⟨hu, hc⟩ | ⟨hu, hc⟩
    · rw [hu, hc]
    · rw [hu, hc]
      exact alternatingAdj_comm_colours
  have hur := mem_flipSet.mp hr
  rw [hrel] at hur
  ext w
  rw [mem_flipSet, mem_flipSet, hrel]
  exact ⟨fun h => (alternating_reachable_reverse hur).trans h, fun h => hur.trans h⟩

lemma affected_proposal_location {G : SimpleGraph V} {X : V → C}
    {u r : V} {c a : C} (hra : X r ≠ a)
    (hchange : flipConfiguration X (flipSet G X u c) (X u) c r = a) :
    u ∈ flipSet G X r a ∧ c = if X u = X r then a else X r := by
  refine ⟨?_, ?_⟩
  · rw [← flipSet_eq_of_changes_root hra hchange]
    exact self_mem_flipSet
  · rcases proposal_pair_of_changes_root hra hchange with ⟨hu, hc⟩ | ⟨hu, hc⟩
    · simp only [hc, hu, ↓reduceIte]
    · have hne : X u ≠ X r := by simpa only [hu, ne_eq] using Ne.symm hra
      simp only [hc, hne, ↓reduceIte]

lemma ham_flip_eq_card {G : SimpleGraph V} {X : V → C} {u : V} {c : C}
    (hc : c ≠ X u) :
    ham (flipConfiguration X (flipSet G X u c) (X u) c) X =
      ((flipSet G X u c).card : ℝ) := by
  unfold ham hamCard
  congr 1
  congr 1
  ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, flipConfiguration_ne_iff hc]

lemma product_pure_cost (mu : FinDist (V → C)) (X : V → C) :
    (FinDist.Coupling.prod mu (FinDist.pure X)).cost ham = ∑ Y, mu.w Y * ham Y X := by
  unfold FinDist.Coupling.cost FinDist.Coupling.prod
  simp only [FinDist.pure, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

lemma twoPoint_pure_cost (Y X : V → C) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (FinDist.Coupling.prod (twoPoint Y X p hp0 hp1) (FinDist.pure X)).cost ham =
      p * ham Y X := by
  rw [product_pure_cost]
  simp only [twoPoint_w, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, ham_self, mul_zero, add_zero]

/-- The affected component supplies exactly one colour label per vertex. -/
lemma sum_affected_proposals (S : Finset V) (f : V → C) (b : ℝ) :
    (∑ p : V × C, if p.1 ∈ S ∧ p.2 = f p.1 then b else 0) = (S.card : ℝ) * b := by
  rw [Fintype.sum_prod_type]
  have hinner : ∀ u : V,
      (∑ c : C, if u ∈ S ∧ c = f u then b else 0) = if u ∈ S then b else 0 := by
    intro u
    by_cases hu : u ∈ S
    · simp only [hu, true_and, sum_ite_eq', mem_univ, ↓reduceIte]
    · simp only [hu, false_and, ↓reduceIte, sum_const_zero]
  simp_rw [hinner]
  rw [← Finset.sum_filter]
  simp only [subset_univ, filter_mem_eq_of_subset, sum_const, nsmul_eq_mul]

end PottsCI.Vigoda

end

/-! ### Transplanted module `ZeroFreeness.Coupling.Vigoda.HardMoveMass` (`ZeroFreeness/Coupling/Vigoda/HardMoveMass.lean`) -/

section

/-! The exact mass of one feasible component move in the concrete hard kernel. -/

namespace PottsCI.Vigoda
open Finset
attribute [local instance] Classical.propDecidable
noncomputable section
variable {V C : Type*} [Fintype V] [Fintype C]

lemma flipConfiguration_swap_colours {X : V → C} {S : Finset V} {a b : C}
    (hab : a ≠ b) (hcol : ∀ w ∈ S, X w = a ∨ X w = b) :
    flipConfiguration X S a b = flipConfiguration X S b a := by
  funext w
  by_cases hw : w ∈ S
  · rw [flipConfiguration_of_mem hw, flipConfiguration_of_mem hw]
    rcases hcol w hw with ha | hb
    · simp only [ha, ↓reduceIte, hab]
    · simp only [hb, hab.symm, ↓reduceIte]
  · simp only [flipConfiguration_of_not_mem hw]

/-- Proposing the new colour at any vertex in a component describes the
same component move, regardless of which colour it initially carries. -/
lemma component_move_from_member (G : SimpleGraph V) (X : V → C) (u : V) (c : C)
    (hc : c ≠ X u) (v : V) (hv : v ∈ flipSet G X u c) :
    let Y := flipConfiguration X (flipSet G X u c) (X u) c
    flipSet G X v (Y v) = flipSet G X u c ∧
      flipConfiguration X (flipSet G X v (Y v)) (X v) (Y v) = Y := by
  dsimp only
  let Y := flipConfiguration X (flipSet G X u c) (X u) c
  change flipSet G X v (Y v) = flipSet G X u c ∧
    flipConfiguration X (flipSet G X v (Y v)) (X v) (Y v) = Y
  have hne : X v ≠ Y v := ((flipConfiguration_ne_iff hc v).mpr hv).symm
  have hset : flipSet G X v (Y v) = flipSet G X u c :=
    (flipSet_eq_of_changes_root hne (show Y v = Y v from rfl)).symm
  refine ⟨hset, ?_⟩
  rw [hset]
  rcases proposal_pair_of_changes_root hne (show Y v = Y v from rfl) with
    ⟨hu, hy⟩ | ⟨hu, hy⟩
  · rw [← hu, ← hy]
  · rw [← hu, ← hy]
    exact (flipConfiguration_swap_colours hc.symm
      (fun w hw => colour_eq_of_mem_flipSet hw)).symm

end
end PottsCI.Vigoda

end

/-! ### Transplanted module `ZeroFreeness.Coupling.CV.MoveMass` (`ZeroFreeness/Coupling/CV/MoveMass.lean`) -/

section

/-! The aggregate component mass and holding reserve of the actual CV kernel. -/
namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]

lemma proposal_mass_of_component_member (F : HardListInstance V C) (X : V → C)
    (u : V) (c : C) (hc : c ≠ X u)
    (ha : flipAllowed F (flipSet F.graph X u c)
      (flipConfiguration X (flipSet F.graph X u c) (X u) c))
    (v : V) (hv : v ∈ flipSet F.graph X u c) :
    let Y := flipConfiguration X (flipSet F.graph X u c) (X u) c
    (proposalDistribution F X v (Y v)).w Y =
      mass (flipSet F.graph X u c).card / (flipSet F.graph X u c).card := by
  let Y := flipConfiguration X (flipSet F.graph X u c) (X u) c
  change (proposalDistribution F X v (Y v)).w Y = _
  have hne : Y v ≠ X v := (flipConfiguration_ne_iff hc v).mpr hv
  have hYX : Y ≠ X := fun h => hne (congrFun h v)
  obtain ⟨hset, hconf⟩ := component_move_from_member F.graph X u c hc v hv
  change flipSet F.graph X v (Y v) = flipSet F.graph X u c at hset
  change flipConfiguration X (flipSet F.graph X v (Y v)) (X v) (Y v) = Y at hconf
  have hprob : acceptanceProbability F X v (Y v) =
      mass (flipSet F.graph X u c).card / (flipSet F.graph X u c).card := by
    unfold acceptanceProbability
    rw [hconf, hset, if_pos ha]
  unfold proposalDistribution
  rw [if_neg hne, twoPoint_w, hprob, hconf]
  simp only [↓reduceIte, hYX, add_zero]

/-- Exactly one colour proposal per vertex of a component produces this
move; hence its total transition mass is `p_s/(|V| q)`. -/
theorem hardStep_component_mass [Nonempty V] [Nonempty C]
    (F : HardListInstance V C) (X : V → C) (u : V) (c : C) (hc : c ≠ X u)
    (ha : flipAllowed F (flipSet F.graph X u c)
      (flipConfiguration X (flipSet F.graph X u c) (X u) c)) :
    (hardStep F X).w (flipConfiguration X (flipSet F.graph X u c) (X u) c) =
      mass (flipSet F.graph X u c).card /
        ((Fintype.card V : ℝ) * Fintype.card C) := by
  let S := flipSet F.graph X u c
  let Y := flipConfiguration X S (X u) c
  let mass := mass S.card / (S.card : ℝ)
  let k := (Fintype.card (V × C) : ℝ)⁻¹
  have hYX : Y ≠ X := by
    intro h
    have hn := (flipConfiguration_ne_iff (G := F.graph) hc u).mpr self_mem_flipSet
    exact hn (congrFun h u)
  have hinner (v : V) : (∑ d : C, k * (proposalDistribution F X v d).w Y) =
      if v ∈ S then k * mass else 0 := by
    rw [Finset.sum_eq_single (Y v)]
    · by_cases hv : v ∈ S
      · rw [if_pos hv, proposal_mass_of_component_member F X u c hc ha v hv]
      · have hyv : Y v = X v := flipConfiguration_of_not_mem hv
        rw [if_neg hv, hyv]
        simp only [proposalDistribution, ↓reduceIte, FinDist.pure, hYX, mul_zero]
    · intro d _ hd
      rw [proposalDistribution_eq_zero hYX.symm v d hd, mul_zero]
    · simp only [Finset.mem_univ, not_true_eq_false, mul_eq_zero, IsEmpty.forall_iff]
  change (hardStep F X).w Y = _
  rw [hardStep_w, Fintype.sum_prod_type]
  change (∑ v : V, ∑ d : C, k * (proposalDistribution F X v d).w Y) = _
  simp_rw [hinner]
  rw [← Finset.sum_filter]
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  have hs : (S.card : ℝ) ≠ 0 := by exact_mod_cast (flipSet_card_pos (G := F.graph)
    (X := X) (u := u) (c := c)).ne'
  dsimp [k, mass]
  rw [Fintype.card_prod, Nat.cast_mul]
  field_simp
  rfl

/-- The proposals that retain their current colour reserve holding mass
`1/q`; this pays for the root-colour moves paired with holding. -/
theorem hardStep_holding_mass [Nonempty V] [Nonempty C]
    (F : HardListInstance V C) (X : V → C) :
    1 / (Fintype.card C : ℝ) ≤ (hardStep F X).w X := by
  let k := (Fintype.card (V × C) : ℝ)⁻¹
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hsingle (u : V) : k ≤ ∑ c : C, k * (proposalDistribution F X u c).w X := by
    have h := Finset.single_le_sum (s := Finset.univ)
      (f := fun c => k * (proposalDistribution F X u c).w X)
      (fun c _ => mul_nonneg hk ((proposalDistribution F X u c).nonneg X))
      (Finset.mem_univ (X u))
    simpa only [proposalDistribution, FinDist.pure, ge_iff_le, ↓reduceIte, mul_one] using h
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun u _ => hsingle u)
  have hn : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := V)
  have hid : (∑ _u : V, k) = 1 / (Fintype.card C : ℝ) := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, k,
      Fintype.card_prod, Nat.cast_mul]
    field_simp
  rw [hid] at hsum
  rw [hardStep_w, Fintype.sum_prod_type]
  exact hsum

end
end ZeroFreeness.Appendix.CV

end

/-! ### Transplanted module `ZeroFreeness.Coupling.Foundations.PartialCoupling` (`ZeroFreeness/Coupling/Foundations/PartialCoupling.lean`) -/

section

/-! Completion of finite partial couplings. Adapted from the earlier project's
CarlsonVigoda/ComponentCoupling.lean; independent of the flip profile. -/

namespace ZeroFreeness
open Finset PottsCI
noncomputable section
variable {S T : Type*} [Fintype S] [Fintype T]

/-- A nonnegative partial matching whose row and column masses do not exceed
the desired marginals. -/
structure PartialCoupling (mu : FinDist S) (nu : FinDist T) where
  w : S -> T -> ℝ
  nonneg : forall x y, 0 <= w x y
  row_le : forall x, (∑ y, w x y) <= mu.w x
  col_le : forall y, (∑ x, w x y) <= nu.w y

namespace PartialCoupling

variable {mu : FinDist S} {nu : FinDist T}

def mass (kappa : PartialCoupling mu nu) : ℝ :=
  ∑ x, ∑ y, kappa.w x y

def leftResidual (kappa : PartialCoupling mu nu) (x : S) : ℝ :=
  mu.w x - ∑ y, kappa.w x y

def rightResidual (kappa : PartialCoupling mu nu) (y : T) : ℝ :=
  nu.w y - ∑ x, kappa.w x y

lemma leftResidual_nonneg (kappa : PartialCoupling mu nu) (x : S) :
    0 <= kappa.leftResidual x := by
  exact sub_nonneg.mpr (kappa.row_le x)

lemma rightResidual_nonneg (kappa : PartialCoupling mu nu) (y : T) :
    0 <= kappa.rightResidual y := by
  exact sub_nonneg.mpr (kappa.col_le y)

lemma sum_leftResidual (kappa : PartialCoupling mu nu) :
    (∑ x, kappa.leftResidual x) = 1 - kappa.mass := by
  simp only [leftResidual, sum_sub_distrib, mu.sum_one, mass]

lemma sum_rightResidual (kappa : PartialCoupling mu nu) :
    (∑ y, kappa.rightResidual y) = 1 - kappa.mass := by
  simp only [rightResidual, sum_sub_distrib, nu.sum_one, mass]
  rw [sum_comm]

lemma residualTotal_nonneg (kappa : PartialCoupling mu nu) :
    0 <= 1 - kappa.mass := by
  rw [← kappa.sum_leftResidual]
  exact sum_nonneg fun x _ => kappa.leftResidual_nonneg x

private lemma leftResidual_eq_zero_of_total (kappa : PartialCoupling mu nu)
    (hzero : 1 - kappa.mass = 0) (x : S) : kappa.leftResidual x = 0 := by
  apply le_antisymm
  · have hsum : (∑ z, kappa.leftResidual z) = 0 := by
      rw [kappa.sum_leftResidual, hzero]
    exact (sum_eq_zero_iff_of_nonneg
      (fun z _ => kappa.leftResidual_nonneg z)).mp hsum x (mem_univ x) |>.le
  · exact kappa.leftResidual_nonneg x

private lemma rightResidual_eq_zero_of_total (kappa : PartialCoupling mu nu)
    (hzero : 1 - kappa.mass = 0) (y : T) : kappa.rightResidual y = 0 := by
  apply le_antisymm
  · have hsum : (∑ z, kappa.rightResidual z) = 0 := by
      rw [kappa.sum_rightResidual, hzero]
    exact (sum_eq_zero_iff_of_nonneg
      (fun z _ => kappa.rightResidual_nonneg z)).mp hsum y (mem_univ y) |>.le
  · exact kappa.rightResidual_nonneg y

/-- Complete the unmatched residual mass by its normalized product.  The
formula also covers zero residual mass: then all residual coordinates vanish.
-/
def complete (kappa : PartialCoupling mu nu) : FinDist.Coupling mu nu where
  w := fun x y => kappa.w x y +
    kappa.leftResidual x * kappa.rightResidual y / (1 - kappa.mass)
  nonneg := fun x y => add_nonneg (kappa.nonneg x y)
    (div_nonneg (mul_nonneg (kappa.leftResidual_nonneg x)
      (kappa.rightResidual_nonneg y)) kappa.residualTotal_nonneg)
  sum_row := fun x => by
    rw [sum_add_distrib]
    by_cases hzero : 1 - kappa.mass = 0
    · have hx := kappa.leftResidual_eq_zero_of_total hzero x
      rw [hzero]
      simp only [div_zero]
      simp only [sum_const_zero, add_zero]
      simp only [leftResidual] at hx
      linarith
    · calc
        (∑ y, kappa.w x y) +
              (∑ y, kappa.leftResidual x * kappa.rightResidual y /
                (1 - kappa.mass))
            = (∑ y, kappa.w x y) + kappa.leftResidual x := by
                rw [← sum_div, ← mul_sum, kappa.sum_rightResidual,
                  mul_div_assoc, div_self hzero, mul_one]
        _ = mu.w x := by simp only [leftResidual]; ring
  sum_col := fun y => by
    rw [sum_add_distrib]
    by_cases hzero : 1 - kappa.mass = 0
    · have hy := kappa.rightResidual_eq_zero_of_total hzero y
      rw [hzero]
      simp only [div_zero]
      simp only [sum_const_zero, add_zero]
      simp only [rightResidual] at hy
      linarith
    · calc
        (∑ x, kappa.w x y) +
              (∑ x, kappa.leftResidual x * kappa.rightResidual y /
                (1 - kappa.mass))
            = (∑ x, kappa.w x y) + kappa.rightResidual y := by
                rw [← sum_div, ← sum_mul, kappa.sum_leftResidual]
                rw [mul_comm, mul_div_assoc, div_self hzero, mul_one]
        _ = nu.w y := by simp only [rightResidual]; ring

def cost (kappa : PartialCoupling mu nu) (d : S -> T -> ℝ) : ℝ :=
  ∑ x, ∑ y, kappa.w x y * d x y

/-- Completing residual masses preserves separate charges on each side.
This is the bound used when residual component moves are paired across
different colour groups. The cost itself may be a signed Hamming drift. -/
theorem complete_cost_le_separable (kappa : PartialCoupling mu nu)
    (d : S → T → ℝ) (a : S → ℝ) (b : T → ℝ)
    (hd : ∀ x y, d x y ≤ a x + b y) :
    kappa.complete.cost d ≤ kappa.cost d +
      (∑ x, kappa.leftResidual x * a x) +
      (∑ y, kappa.rightResidual y * b y) := by
  let R (x : S) (y : T) :=
    kappa.leftResidual x * kappa.rightResidual y / (1 - kappa.mass)
  have hR (x : S) (y : T) : 0 ≤ R x y :=
    div_nonneg (mul_nonneg (kappa.leftResidual_nonneg x)
      (kappa.rightResidual_nonneg y)) kappa.residualTotal_nonneg
  have hrow (x : S) : ∑ y, R x y = kappa.leftResidual x := by
    have h := kappa.complete.sum_row x
    change (∑ y, (kappa.w x y + R x y)) = mu.w x at h
    rw [sum_add_distrib] at h
    unfold leftResidual
    linarith
  have hcol (y : T) : ∑ x, R x y = kappa.rightResidual y := by
    have h := kappa.complete.sum_col y
    change (∑ x, (kappa.w x y + R x y)) = nu.w y at h
    rw [sum_add_distrib] at h
    unfold rightResidual
    linarith
  have ha : (∑ x, ∑ y, R x y * a x) = ∑ x, kappa.leftResidual x * a x := by
    simp_rw [← sum_mul, hrow]
  have hb : (∑ x, ∑ y, R x y * b y) = ∑ y, kappa.rightResidual y * b y := by
    rw [sum_comm]
    simp_rw [← sum_mul, hcol]
  have hbound : (∑ x, ∑ y, R x y * d x y) ≤
      (∑ x, kappa.leftResidual x * a x) + (∑ y, kappa.rightResidual y * b y) := by
    calc
      _ ≤ ∑ x, ∑ y, R x y * (a x + b y) :=
        sum_le_sum fun x _ => sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_left (hd x y) (hR x y)
      _ = _ := by simp_rw [mul_add, sum_add_distrib]; rw [ha, hb]
  have hsplit : kappa.complete.cost d = kappa.cost d + ∑ x, ∑ y, R x y * d x y := by
    simp only [FinDist.Coupling.cost, complete, PartialCoupling.cost, R, add_mul,
      sum_add_distrib]
  rw [hsplit]
  linarith

end PartialCoupling
end
end ZeroFreeness

end

/-! ### Transplanted module `ZeroFreeness.Coupling.Vigoda.VigodaArithmetic` (`ZeroFreeness/Coupling/Vigoda/VigodaArithmetic.lean`) -/

section

/-!
# Exact local arithmetic for the strict Vigoda coupling

This module proves local profile and charge inequalities from the actual
Vigoda profile. The two-neighbour certificate is checked by Lean's kernel
after a proved size truncation; it does not trust a Python run or add an assumption.
The graph-to-charge coupling construction is a separate theorem.
-/

namespace ZeroFreeness.VigodaArithmetic

open PottsCI.Vigoda

noncomputable section

/-! ## Kernel-checked two-neighbour arithmetic at scale 84 -/

end

end ZeroFreeness.VigodaArithmetic

end

/-! ### Transplanted module `ZeroFreeness.Coupling.Vigoda.VigodaChargeFormula` (`ZeroFreeness/Coupling/Vigoda/VigodaChargeFormula.lean`) -/

section

/-!
# Real-valued form of the Vigoda local charge certificate

This file identifies the integer certificate with the literal root and
residual-mass formulas in the main text. It also supplies the analytic bound
when two root neighbours share an off-root component.
-/

namespace ZeroFreeness.VigodaArithmetic

open PottsCI.Vigoda

noncomputable section

end

end ZeroFreeness.VigodaArithmetic

end

/-! ### Transplanted module `ZeroFreeness.Coupling.Vigoda.IncidenceMatching` (`ZeroFreeness/Coupling/Vigoda/IncidenceMatching.lean`) -/

section

/-!
# Incidence allocation for component couplings

Each incidence (an active neighbour of the disagreement vertex) belongs to
one component on each side. Dividing a component's residual mass by its
number of incidences gives a partial matching with no overdrawn row or column.
-/

namespace ZeroFreeness.IncidenceMatching

open scoped BigOperators
open PottsCI PottsCI.Vigoda ZeroFreeness.VigodaArithmetic

noncomputable section

variable {I A B : Type*} [Fintype I]
variable [DecidableEq A] [DecidableEq B]

end

end ZeroFreeness.IncidenceMatching

end

/-! ### Transplanted module `ZeroFreeness.Coupling.Vigoda.HardConditionalCoupling` (`ZeroFreeness/Coupling/Vigoda/HardConditionalCoupling.lean`) -/

section

/-! Actual partial couplings of the hard component-flip rows.  Common
root-preserving moves are matched through root replacement, with capacities
computed from the two genuine hard transition laws.
-/

namespace ZeroFreeness
open PottsCI PottsCI.Vigoda PottsCI.FinDist
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]

/-- Transport an output colouring to the other fixed root-colour fibre. -/
def replaceRoot (U : V → C) (v : V) (b : C) : V → C := Function.update U v b

@[simp] lemma replaceRoot_at_root (U : V → C) (v : V) (b : C) :
    replaceRoot U v b v = b := by simp only [replaceRoot, Function.update_self]

lemma replaceRoot_off_root (U : V → C) (v : V) (b : C) (w : V) (hw : w ≠ v) :
    replaceRoot U v b w = U w := by simp only [replaceRoot, ne_eq, hw, not_false_eq_true,
        Function.update_of_ne]

lemma replaceRoot_inverse (U : V → C) (v : V) (a b : C) (hU : U v = a) :
    replaceRoot (replaceRoot U v b) v a = U := by
  funext w
  by_cases hw : w = v
  · subst w
    simp only [replaceRoot_at_root, hU]
  · simp only [replaceRoot, ne_eq, hw, not_false_eq_true, Function.update_of_ne]

/-- Match every non-holding output in the original root fibre with the
output having exactly the same off-root colours in the other root fibre.
The minimum of the two actual row probabilities is always available. -/
def commonOffRootPartial (mu nu : FinDist (V → C)) (X Y : V → C) (v : V) :
    PartialCoupling mu nu where
  w U Z := if U v = X v ∧ U ≠ X ∧ Z = replaceRoot U v (Y v)
    then min (mu.w U) (nu.w Z) else 0
  nonneg U Z := by
    split_ifs
    · exact le_min (mu.nonneg U) (nu.nonneg Z)
    · exact le_rfl
  row_le U := by
    by_cases hU : U v = X v ∧ U ≠ X
    · have hterm (Z : V → C) :
          (if U v = X v ∧ U ≠ X ∧ Z = replaceRoot U v (Y v)
            then min (mu.w U) (nu.w Z) else 0) =
          if Z = replaceRoot U v (Y v) then min (mu.w U) (nu.w Z) else 0 := by
        exact if_congr ⟨And.right ∘ And.right, fun hz => ⟨hU.1, hU.2, hz⟩⟩ rfl rfl
      simp_rw [hterm]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, inf_le_left]
    · have hterm (Z : V → C) :
          ¬ (U v = X v ∧ U ≠ X ∧ Z = replaceRoot U v (Y v)) :=
        fun hz => hU ⟨hz.1, hz.2.1⟩
      simp only [if_neg (hterm _), Finset.sum_const_zero]
      exact mu.nonneg U
  col_le Z := by
    have hterm (U : V → C) :
        (if U v = X v ∧ U ≠ X ∧ Z = replaceRoot U v (Y v)
          then min (mu.w U) (nu.w Z) else 0) ≤
        if U = replaceRoot Z v (X v) then nu.w Z else 0 := by
      by_cases h : U v = X v ∧ U ≠ X ∧ Z = replaceRoot U v (Y v)
      · rw [if_pos h]
        have hi : U = replaceRoot Z v (X v) := by
          rw [h.2.2, replaceRoot_inverse U v (X v) (Y v) h.1]
        rw [if_pos hi]
        exact min_le_right _ _
      · rw [if_neg h]
        split_ifs
        · exact nu.nonneg Z
        · exact le_rfl
    exact (Finset.sum_le_sum fun U _ => hterm U).trans_eq (by simp only [Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte])

@[simp] lemma commonOffRootPartial_holding_row (mu nu : FinDist (V → C))
    (X Y : V → C) (v : V) (Z : V → C) :
    (commonOffRootPartial mu nu X Y v).w X Z = 0 := by
  simp only [commonOffRootPartial, ne_eq, not_true_eq_false, false_and, and_false, ↓reduceIte]

lemma commonOffRootPartial_changed_root_row (mu nu : FinDist (V → C))
    (X Y : V → C) (v : V) (U Z : V → C) (hU : U v ≠ X v) :
    (commonOffRootPartial mu nu X Y v).w U Z = 0 := by
  simp only [commonOffRootPartial, ne_eq, hU, false_and, ↓reduceIte]

lemma commonOffRootPartial_changed_root_col (mu nu : FinDist (V → C))
    (X Y : V → C) (v : V) (U Z : V → C) (hZ : Z v ≠ Y v) :
    (commonOffRootPartial mu nu X Y v).w U Z = 0 := by
  unfold commonOffRootPartial
  apply if_neg
  rintro ⟨_, _, h⟩
  exact hZ (by rw [h, replaceRoot_at_root])

/-- Equal available common-move rates are matched in full. -/
lemma commonOffRootPartial_full_match (mu nu : FinDist (V → C))
    (X Y : V → C) (v : V) (U : V → C) (hroot : U v = X v) (hmove : U ≠ X)
    (hmass : mu.w U = nu.w (replaceRoot U v (Y v))) :
    (commonOffRootPartial mu nu X Y v).w U (replaceRoot U v (Y v)) = mu.w U := by
  change (if U v = X v ∧ U ≠ X ∧ replaceRoot U v (Y v) = replaceRoot U v (Y v)
    then min (mu.w U) (nu.w (replaceRoot U v (Y v))) else 0) = mu.w U
  rw [if_pos ⟨hroot, hmove, rfl⟩, ← hmass, min_self]

lemma replaceRoot_eq_of_agree_off_root (X Y : V → C) (v : V)
    (hagree : ∀ w, w ≠ v → X w = Y w) : replaceRoot X v (Y v) = Y := by
  funext w
  by_cases hw : w = v
  · subst w
    simp only [replaceRoot_at_root]
  · rw [replaceRoot_off_root _ _ _ _ hw]
    exact hagree w hw

lemma common_component_replacement (X Y : V → C) (v : V)
    (hagree : ∀ w, w ≠ v → X w = Y w) (S : Finset V) (a b : C) (hv : v ∉ S) :
    replaceRoot (flipConfiguration X S a b) v (Y v) = flipConfiguration Y S a b := by
  funext w
  by_cases hw : w = v
  · subst w
    rw [replaceRoot_at_root, flipConfiguration_of_not_mem hv]
  · rw [replaceRoot_off_root _ _ _ _ hw]
    unfold flipConfiguration
    rw [hagree w hw]

namespace PartialCoupling
variable {S T : Type*} [Fintype S] [Fintype T]
variable {mu : FinDist S} {nu : FinDist T}

/-- Add a specified point mass when it fits the actual residual marginals. -/
def addPoint (kappa : PartialCoupling mu nu) (x : S) (y : T) (p : ℝ)
    (hp : 0 ≤ p) (hleft : p ≤ kappa.leftResidual x)
    (hright : p ≤ kappa.rightResidual y) : PartialCoupling mu nu where
  w u v := kappa.w u v + if u = x ∧ v = y then p else 0
  nonneg u v := add_nonneg (kappa.nonneg u v) (by split_ifs <;> positivity)
  row_le u := by
    rw [Finset.sum_add_distrib]
    by_cases hu : u = x
    · subst u
      simp only [true_and, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      dsimp only [leftResidual] at hleft
      linarith
    · simp only [hu, false_and, if_false, Finset.sum_const_zero, add_zero]
      exact kappa.row_le u
  col_le v := by
    rw [Finset.sum_add_distrib]
    by_cases hv : v = y
    · subst v
      simp only [and_true, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      dsimp only [rightResidual] at hright
      linarith
    · simp only [hv, and_false, if_false, Finset.sum_const_zero, add_zero]
      exact kappa.col_le v

/-- A capacity-safe point allocation, using exact residuals and a requested
upper cap.  It is a genuine partial coupling for every finite instance. -/
def matchPointAtMost (kappa : PartialCoupling mu nu) (x : S) (y : T) (cap : ℝ)
    (hcap : 0 ≤ cap) : PartialCoupling mu nu :=
  kappa.addPoint x y (min cap (min (kappa.leftResidual x) (kappa.rightResidual y)))
    (le_min hcap (le_min (kappa.leftResidual_nonneg x) (kappa.rightResidual_nonneg y)))
    ((min_le_right _ _).trans (min_le_left _ _))
    ((min_le_right _ _).trans (min_le_right _ _))

lemma matchPointAtMost_full (kappa : PartialCoupling mu nu) (x : S) (y : T) (cap : ℝ)
    (hcap : 0 ≤ cap) (hleft : cap ≤ kappa.leftResidual x)
    (hright : cap ≤ kappa.rightResidual y) (u : S) (v : T) :
    (kappa.matchPointAtMost x y cap hcap).w u v =
      kappa.w u v + if u = x ∧ v = y then cap else 0 := by
  dsimp only [matchPointAtMost, addPoint]
  rw [min_eq_left (le_min hleft hright)]

lemma matchPointAtMost_leftResidual_of_ne (kappa : PartialCoupling mu nu)
    (x : S) (y : T) (cap : ℝ) (hcap : 0 ≤ cap) (u : S) (hu : u ≠ x) :
    (kappa.matchPointAtMost x y cap hcap).leftResidual u = kappa.leftResidual u := by
  simp only [leftResidual, matchPointAtMost, addPoint, hu, false_and, ↓reduceIte, add_zero]

lemma matchPointAtMost_rightResidual_of_ne (kappa : PartialCoupling mu nu)
    (x : S) (y : T) (cap : ℝ) (hcap : 0 ≤ cap) (v : T) (hv : v ≠ y) :
    (kappa.matchPointAtMost x y cap hcap).rightResidual v = kappa.rightResidual v := by
  simp only [rightResidual, matchPointAtMost, addPoint, hv, and_false, ↓reduceIte, add_zero]

end PartialCoupling

end
end ZeroFreeness

end

/-! ### Transplanted module `ZeroFreeness.Coupling.CV.Coupling` (`ZeroFreeness/Coupling/CV/Coupling.lean`) -/

section

/-! Actual partial CV couplings. Root-preserving component moves are matched
with full aggregate mass, and regular root matches use exact residual capacities. -/
namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda PottsCI.FinDist
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]

def hardCommonOffRootPartial [Nonempty V] [Nonempty C]
    (FX FY : HardListInstance V C) (X Y : V → C) (v : V) :
    PartialCoupling (hardStep FX X) (hardStep FY Y) :=
  commonOffRootPartial (hardStep FX X) (hardStep FY Y) X Y v

/-- A feasible component that is off-root in both hard instances receives
its complete true transition mass in the common matching. -/
theorem hardCommonOffRoot_component_match [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (hpair : RootLocalPair FX FY X Y v a b) (u : V) (c : C) (hc : c ≠ X u)
    (hsets : flipSet FX.graph X u c = flipSet FY.graph Y u c)
    (hv : v ∉ flipSet FX.graph X u c)
    (ha : flipAllowed FX (flipSet FX.graph X u c)
      (flipConfiguration X (flipSet FX.graph X u c) (X u) c)) :
    (hardCommonOffRootPartial FX FY X Y v).w
      (flipConfiguration X (flipSet FX.graph X u c) (X u) c)
      (flipConfiguration Y (flipSet FY.graph Y u c) (Y u) c) =
        mass (flipSet FX.graph X u c).card /
          ((Fintype.card V : ℝ) * Fintype.card C) := by
  have huv : u ≠ v := by
    intro hu
    exact hv (hu ▸ self_mem_flipSet)
  have hxy := hpair.agree_off_root u huv
  have heq := common_component_replacement X Y v hpair.agree_off_root
    (flipSet FX.graph X u c) (X u) c hv
  have heq' : replaceRoot (flipConfiguration X (flipSet FX.graph X u c) (X u) c) v (Y v) =
      flipConfiguration Y (flipSet FY.graph Y u c) (Y u) c := by
    simpa only [hsets, hxy] using heq
  have hay : flipAllowed FY (flipSet FY.graph Y u c)
      (flipConfiguration Y (flipSet FY.graph Y u c) (Y u) c) := by
    intro w hw
    have hwX : w ∈ flipSet FX.graph X u c := hsets.symm ▸ hw
    have hwv : w ≠ v := fun h => hv (h ▸ hwX)
    rw [← hpair.offRoot_list_eq w hwv, ← heq', replaceRoot_off_root _ _ _ _ hwv]
    exact ha w hwX
  have hmx := hardStep_component_mass FX X u c hc ha
  have hmy := hardStep_component_mass FY Y u c (by simpa only [← hxy] using hc) hay
  have hm : (hardStep FX X).w (flipConfiguration X (flipSet FX.graph X u c) (X u) c) =
      (hardStep FY Y).w (replaceRoot
        (flipConfiguration X (flipSet FX.graph X u c) (X u) c) v (Y v)) := by
    rw [heq', hmx, hmy, hsets]
  rw [← hmx, ← heq']
  apply commonOffRootPartial_full_match
  · exact flipConfiguration_of_not_mem hv
  · intro h
    exact ((flipConfiguration_ne_iff hc u).mpr self_mem_flipSet) (congrFun h u)
  · exact hm

/-- A common-match row has zero mass when its root-replaced output is
infeasible for the other actual hard instance. -/
lemma hardCommonOffRoot_row_zero_of_improper [Nonempty V] [Nonempty C]
    (FX FY : HardListInstance V C) (X Y : V → C) (v : V)
    (hY : FY.IsProper Y) (U : V → C)
    (hbad : ¬ FY.IsProper (replaceRoot U v (Y v))) (Z : V → C) :
    (hardCommonOffRootPartial FX FY X Y v).w U Z = 0 := by
  change (if U v = X v ∧ U ≠ X ∧ Z = replaceRoot U v (Y v)
    then min ((hardStep FX X).w U) ((hardStep FY Y).w Z) else 0) = 0
  by_cases h : U v = X v ∧ U ≠ X ∧ Z = replaceRoot U v (Y v)
  · rw [if_pos h, h.2.2, hardStep_support hY hbad]
    exact min_eq_right ((hardStep FX X).nonneg U)
  · exact if_neg h

/-- The inverse root replacement detects columns which cannot be used by
any common off-root match. -/
lemma hardCommonOffRoot_col_zero_of_improper [Nonempty V] [Nonempty C]
    (FX FY : HardListInstance V C) (X Y : V → C) (v : V)
    (hX : FX.IsProper X) (Z : V → C)
    (hbad : ¬ FX.IsProper (replaceRoot Z v (X v))) (U : V → C) :
    (hardCommonOffRootPartial FX FY X Y v).w U Z = 0 := by
  change (if U v = X v ∧ U ≠ X ∧ Z = replaceRoot U v (Y v)
    then min ((hardStep FX X).w U) ((hardStep FY Y).w Z) else 0) = 0
  by_cases h : U v = X v ∧ U ≠ X ∧ Z = replaceRoot U v (Y v)
  · rw [if_pos h]
    have hinv : replaceRoot Z v (X v) = U := by
      rw [h.2.2, replaceRoot_inverse U v (X v) (Y v) h.1]
    have hbadU : ¬ FX.IsProper U := by simpa only [hinv] using hbad
    rw [hardStep_support hX hbadU]
    exact min_eq_left ((hardStep FY Y).nonneg Z)
  · exact if_neg h
/-- The two regular root-to-component allocations, taken from the actual
remaining hard-row capacities after matching common off-root moves.
The incidence allocation can subsequently be applied to this partial plan. -/
def regularRootPartial [Nonempty V] [Nonempty C]
    (FX FY : HardListInstance V C) (X Y : V → C) (v : V) (c : C) (u w : V) :
    PartialCoupling (hardStep FX X) (hardStep FY Y) :=
  let RX := flipConfiguration X (flipSet FX.graph X v c) (X v) c
  let SY := flipConfiguration Y (flipSet FY.graph Y v c) (Y v) c
  let CY := flipConfiguration Y (flipSet FY.graph Y u (X v)) (Y u) (X v)
  let DX := flipConfiguration X (flipSet FX.graph X w (Y v)) (X w) (Y v)
  let first := (hardCommonOffRootPartial FX FY X Y v).matchPointAtMost RX CY
    ((hardStep FX X).w RX) ((hardStep FX X).nonneg RX)
  first.matchPointAtMost DX SY ((hardStep FY Y).w SY) ((hardStep FY Y).nonneg SY)

end
end ZeroFreeness.Appendix.CV

end

/-! ### Transplanted module `ZeroFreeness.Coupling.Vigoda.RootComponentGeometry` (`ZeroFreeness/Coupling/Vigoda/RootComponentGeometry.lean`) -/

section

/-!
# Root components and their actual off-root pieces

The component family is an image of the active root neighbours, so repeated
neighbours of the same component do not create repeated component records.
All properties below follow from graph paths and the concrete flip sets.
-/

namespace ZeroFreeness.RootComponentGeometry

open Finset PottsCI PottsCI.Vigoda
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable

variable {V C : Type*} [Fintype V]

@[simp] lemma mem_offRootComponent {F : HardListInstance V C} {X : V → C}
    {v u w : V} {a c : C} :
    w ∈ offRootComponent F X v a c u ↔
      Relation.ReflTransGen (offRootAlternatingAdj F X v a c) u w := by
  simp only [offRootComponent, mem_filter, mem_univ, true_and]

lemma self_mem_offRootComponent (F : HardListInstance V C) (X : V → C)
    (v u : V) (a c : C) : u ∈ offRootComponent F X v a c u :=
  mem_offRootComponent.mpr .refl

lemma ne_root_of_mem_offRootComponent {F : HardListInstance V C} {X : V → C}
    {v u w : V} {a c : C} (hu : u ≠ v)
    (hw : w ∈ offRootComponent F X v a c u) : w ≠ v := by
  rw [mem_offRootComponent] at hw
  induction hw with
  | refl => exact hu
  | tail _ hstep _ => exact hstep.2.1

lemma offRoot_path_symm [Fintype C] {F : HardListInstance V C} {X : V → C}
    {v u w : V} {a c : C}
    (h : Relation.ReflTransGen (offRootAlternatingAdj F X v a c) u w) :
    Relation.ReflTransGen (offRootAlternatingAdj F X v a c) w u := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih =>
    exact ih.head ⟨hstep.2.1, hstep.1, alternatingAdj_symm hstep.2.2⟩

lemma offRootComponent_eq_of_mem [Fintype C] {F : HardListInstance V C} {X : V → C}
    {v u w : V} {a c : C} (hw : w ∈ offRootComponent F X v a c u) :
    offRootComponent F X v a c w = offRootComponent F X v a c u := by
  ext z
  simp only [mem_offRootComponent] at hw ⊢
  exact ⟨fun hz => hw.trans hz, fun hz => (offRoot_path_symm hw).trans hz⟩

lemma offRootComponent_disjoint_or_eq [Fintype C] (F : HardListInstance V C) (X : V → C)
    (v u w : V) (a c : C) :
    Disjoint (offRootComponent F X v a c u) (offRootComponent F X v a c w) ∨
      offRootComponent F X v a c u = offRootComponent F X v a c w := by
  by_cases h : Disjoint (offRootComponent F X v a c u) (offRootComponent F X v a c w)
  · exact Or.inl h
  · right
    obtain ⟨z, hzu, hzw⟩ := Finset.not_disjoint_iff.mp h
    exact (offRootComponent_eq_of_mem hzu).symm.trans (offRootComponent_eq_of_mem hzw)

def rootNeighbours (F : HardListInstance V C) (X : V → C) (v : V) (c : C) : Finset V :=
  univ.filter fun u => F.graph.Adj v u ∧ X u = c

@[simp] lemma mem_rootNeighbours {F : HardListInstance V C} {X : V → C}
    {v u : V} {c : C} : u ∈ rootNeighbours F X v c ↔ F.graph.Adj v u ∧ X u = c := by
  simp only [rootNeighbours, mem_filter, mem_univ, true_and]

lemma rootNeighbour_ne_root {F : HardListInstance V C} {X : V → C}
    {v u : V} {c : C} (hu : u ∈ rootNeighbours F X v c) : u ≠ v :=
  (mem_rootNeighbours.mp hu).1.ne.symm

/-- Delete the root and take each distinct component meeting a root neighbour. -/
def rootFamily (F : HardListInstance V C) (X : V → C) (v : V) (c : C) :
    Finset (Finset V) :=
  (rootNeighbours F X v c).image (offRootComponent F X v (X v) c)

theorem mem_root_flipSet_iff [Fintype C] {F : HardListInstance V C} {X : V → C}
    {v w : V} {c : C} (hc : c ≠ X v) :
    w ∈ flipSet F.graph X v c ↔ w = v ∨
      ∃ u ∈ rootNeighbours F X v c, w ∈ offRootComponent F X v (X v) c u := by
  constructor
  · intro hw
    rw [mem_flipSet] at hw
    induction hw with
    | refl => exact Or.inl rfl
    | @tail y z _ hstep ih =>
      by_cases hz : z = v
      · exact Or.inl hz
      · right
        by_cases hy : y = v
        · subst y
          have hzc : X z = c := by
            rcases hstep.2 with h | h
            · exact h.2
            · exact (hc h.1.symm).elim
          exact ⟨z, mem_rootNeighbours.mpr ⟨hstep.1, hzc⟩,
            self_mem_offRootComponent F X v z (X v) c⟩
        · rcases ih with hroot | ⟨u, hu, hpath⟩
          · exact (hy hroot).elim
          · exact ⟨u, hu, mem_offRootComponent.mpr
              ((mem_offRootComponent.mp hpath).tail ⟨hy, hz, hstep⟩)⟩
  · rintro (rfl | ⟨u, hu, hw⟩)
    · exact self_mem_flipSet
    · rw [mem_flipSet]
      have hpath : Relation.ReflTransGen (alternatingAdj F.graph X (X v) c) u w := by
        rw [mem_offRootComponent] at hw
        induction hw with
        | refl => exact .refl
        | tail _ hstep ih => exact ih.tail hstep.2.2
      exact hpath.head ⟨(mem_rootNeighbours.mp hu).1,
        Or.inl ⟨rfl, (mem_rootNeighbours.mp hu).2⟩⟩

/-- The full root component is the root plus the union of its distinct
off-root components; no component decomposition is assumed. -/
theorem root_flipSet_eq [Fintype C] (F : HardListInstance V C) (X : V → C)
    (v : V) (c : C) (hc : c ≠ X v) :
    flipSet F.graph X v c = insert v ((rootFamily F X v c).biUnion id) := by
  ext w
  simp only [mem_root_flipSet_iff hc, mem_insert, mem_biUnion, rootFamily, mem_image]
  constructor
  · rintro (h | ⟨u, hu, hw⟩)
    · exact Or.inl h
    · exact Or.inr ⟨_, ⟨u, hu, rfl⟩, hw⟩
  · rintro (h | ⟨S, ⟨u, hu, rfl⟩, hw⟩)
    · exact Or.inl h
    · exact Or.inr ⟨u, hu, hw⟩

lemma rootFamily_nonempty_component {F : HardListInstance V C} {X : V → C}
    {v : V} {c : C} {S : Finset V} (hS : S ∈ rootFamily F X v c) : S.Nonempty := by
  obtain ⟨u, _, rfl⟩ := mem_image.mp hS
  exact ⟨u, self_mem_offRootComponent F X v u (X v) c⟩

lemma rootFamily_avoids_root {F : HardListInstance V C} {X : V → C}
    {v : V} {c : C} {S : Finset V} (hS : S ∈ rootFamily F X v c) : v ∉ S := by
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hS
  intro hv
  exact ne_root_of_mem_offRootComponent (rootNeighbour_ne_root hu) hv rfl

lemma rootFamily_pairwise_disjoint [Fintype C] (F : HardListInstance V C) (X : V → C)
    (v : V) (c : C) : (rootFamily F X v c : Set (Finset V)).Pairwise Disjoint := by
  intro S hS T hT hne
  obtain ⟨u, _, rfl⟩ := mem_image.mp hS
  obtain ⟨w, _, rfl⟩ := mem_image.mp hT
  exact (offRootComponent_disjoint_or_eq F X v u w (X v) c).resolve_right hne

abbrev RootIncidence (F : HardListInstance V C) (X : V → C) (v : V) (c : C) :=
  {u : V // u ∈ rootNeighbours F X v c}

abbrev RootPiece (F : HardListInstance V C) (X : V → C) (v : V) (c : C) :=
  {S : Finset V // S ∈ rootFamily F X v c}

def componentOf (F : HardListInstance V C) (X : V → C) (v : V) (c : C)
    (u : RootIncidence F X v c) : RootPiece F X v c :=
  ⟨offRootComponent F X v (X v) c u, mem_image.mpr ⟨u, u.property, rfl⟩⟩

lemma componentOf_surjective (F : HardListInstance V C) (X : V → C) (v : V) (c : C) :
    Function.Surjective (componentOf F X v c) := by
  rintro ⟨S, hS⟩
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hS
  exact ⟨⟨u, hu⟩, rfl⟩

/-- Two distinct neighbours of the same root colour need an intermediate
vertex of the other colour if they lie in one alternating component. -/
theorem shared_component_card_ge_three {F : HardListInstance V C} {X : V → C}
    {v u w : V} {a c : C} (hac : a ≠ c) (hu : X u = c) (hw : X w = c)
    (huw : u ≠ w) (hmem : w ∈ offRootComponent F X v a c u) :
    3 ≤ (offRootComponent F X v a c u).card := by
  have hp := mem_offRootComponent.mp hmem
  obtain heq | ⟨z, huz, _⟩ := hp.cases_head
  · exact (huw heq).elim
  · have hza : X z = a := by
      rcases huz.2.2.2 with h | h
      · exact (hac (h.1.symm.trans hu)).elim
      · exact h.2
    have hzu : z ≠ u := fun h => hac (hza.symm.trans (h ▸ hu))
    have hzw : z ≠ w := fun h => hac (hza.symm.trans (h ▸ hw))
    have hzmem : z ∈ offRootComponent F X v a c u :=
      mem_offRootComponent.mpr (.single huz)
    have hsub : ({u, w, z} : Finset V) ⊆ offRootComponent F X v a c u := by
      intro t ht
      simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      · exact self_mem_offRootComponent F X v _ a c
      · exact hmem
      · exact hzmem
    have h := card_le_card hsub
    simpa only [ge_iff_le, mem_insert, huw, mem_singleton, Ne.symm hzu, or_self, not_false_eq_true,
        card_insert_of_notMem, Ne.symm hzw, card_singleton, Nat.reduceAdd] using h

theorem root_flipSet_card [Fintype C] (F : HardListInstance V C) (X : V → C)
    (v : V) (c : C) (hc : c ≠ X v) :
    (flipSet F.graph X v c).card = 1 + ∑ S ∈ rootFamily F X v c, S.card := by
  have hnot : v ∉ (rootFamily F X v c).biUnion id := by
    simp only [mem_biUnion]
    rintro ⟨S, hS, hv⟩
    exact rootFamily_avoids_root hS hv
  rw [root_flipSet_eq F X v c hc, card_insert_of_notMem hnot]
  change ((rootFamily F X v c).biUnion fun S => S).card + 1 = _
  rw [card_biUnion (rootFamily_pairwise_disjoint F X v c)]
  simp only [Nat.add_comm, Nat.add_left_cancel_iff]

lemma root_piece_subset_root [Fintype C] {F : HardListInstance V C} {X : V → C}
    {v : V} {c : C} (hc : c ≠ X v) {S : Finset V} (hS : S ∈ rootFamily F X v c) :
    S ⊆ flipSet F.graph X v c := by
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hS
  intro w hw
  exact (mem_root_flipSet_iff hc).mpr (Or.inr ⟨u, hu, hw⟩)

/-- Root feasibility is exactly root-list feasibility together with the
feasibility of every actual off-root piece. -/
theorem root_flipAllowed_iff [Fintype C] (F : HardListInstance V C) (X : V → C)
    (v : V) (c : C) (hc : c ≠ X v) :
    flipAllowed F (flipSet F.graph X v c)
      (flipConfiguration X (flipSet F.graph X v c) (X v) c) ↔
    c ∈ F.list v ∧ ∀ S ∈ rootFamily F X v c,
      flipAllowed F S (flipConfiguration X S (X v) c) := by
  constructor
  · intro h
    constructor
    · simpa only [flipConfiguration_at_start] using h v self_mem_flipSet
    · intro S hS w hw
      have hwroot := root_piece_subset_root hc hS hw
      simpa only [flipConfiguration_of_mem hwroot, flipConfiguration_of_mem hw] using h w hwroot
  · rintro ⟨hv, hp⟩ w hw
    rcases (mem_root_flipSet_iff hc).mp hw with rfl | ⟨u, hu, hwu⟩
    · simpa only [flipConfiguration_at_start] using hv
    · have hS : offRootComponent F X v (X v) c u ∈ rootFamily F X v c :=
        mem_image.mpr ⟨u, hu, rfl⟩
      simpa only [flipConfiguration_of_mem hw, flipConfiguration_of_mem hwu] using
        hp _ hS w hwu

/-- In the opposite colouring the root has neither component colour, so
deleting it does not change this actual component. -/
theorem offRootComponent_eq_flipSet_of_root_colour [Fintype C]
    (F : HardListInstance V C) (X : V → C) (v u : V) (a c : C)
    (hu : X u = c) (hva : X v ≠ a) (hvc : X v ≠ c) :
    offRootComponent F X v a c u = flipSet F.graph X u a := by
  have hrel : offRootAlternatingAdj F X v a c = alternatingAdj F.graph X c a := by
    funext w z
    apply propext
    constructor
    · intro h
      exact alternatingAdj_comm_colours.mp h.2.2
    · intro h
      have h' := alternatingAdj_comm_colours.mp h
      have hw : w ≠ v := by
        intro heq
        subst w
        rcases h'.2 with hh | hh
        · exact hva hh.1
        · exact hvc hh.1
      have hz : z ≠ v := by
        intro heq
        subst z
        rcases h'.2 with hh | hh
        · exact hvc hh.2
        · exact hva hh.2
      exact ⟨hw, hz, h'⟩
  ext w
  simp only [mem_offRootComponent, mem_flipSet, hu, hrel]

theorem _root_.PottsCI.Vigoda.RootLocalPair.rootNeighbours_eq [Fintype C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b) :
    rootNeighbours FX X v c = rootNeighbours FY Y v c := by
  ext u
  simp only [mem_rootNeighbours]
  constructor
  · rintro ⟨hu, hc⟩
    have huv : u ≠ v := hu.ne.symm
    exact ⟨(h.regular_root_edge_iff u c huv hc hca hcb).mp hu,
      (h.agree_off_root u huv).symm.trans hc⟩
  · rintro ⟨hu, hc⟩
    have huv : u ≠ v := hu.ne.symm
    have hXc := (h.agree_off_root u huv).trans hc
    exact ⟨(h.regular_root_edge_iff u c huv hXc hca hcb).mpr hu, hXc⟩

theorem _root_.PottsCI.Vigoda.RootLocalPair.offRootComponent_eq_opposite_flipSet [Fintype C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v u : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hcb : c ≠ b)
    (hu : u ∈ rootNeighbours FX X v c) :
    offRootComponent FX X v a c u = flipSet FY.graph Y u a := by
  rw [h.offRootComponent_eq]
  apply offRootComponent_eq_flipSet_of_root_colour
  · exact (h.agree_off_root u (rootNeighbour_ne_root hu)).symm.trans
      (mem_rootNeighbours.mp hu).2
  · rw [h.Y_root]
    exact h.colours_ne.symm
  · rw [h.Y_root]
    exact hcb.symm

theorem _root_.PottsCI.Vigoda.RootLocalPair.offRoot_flipAllowed_iff [Fintype C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v u : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b)
    (hu : u ∈ rootNeighbours FX X v c) :
    flipAllowed FX (offRootComponent FX X v a c u)
      (flipConfiguration X (offRootComponent FX X v a c u) a c) ↔
    flipAllowed FY (flipSet FY.graph Y u a)
      (flipConfiguration Y (flipSet FY.graph Y u a) (Y u) a) := by
  have hset := h.offRootComponent_eq_opposite_flipSet hcb hu
  have huc : Y u = c := (h.agree_off_root u (rootNeighbour_ne_root hu)).symm.trans
    (mem_rootNeighbours.mp hu).2
  have hpoint (w : V) (hw : w ∈ offRootComponent FX X v a c u) :
      flipConfiguration X (offRootComponent FX X v a c u) a c w =
        flipConfiguration Y (flipSet FY.graph Y u a) (Y u) a w := by
    have hw' : w ∈ flipSet FY.graph Y u a := hset ▸ hw
    have hwv := ne_root_of_mem_offRootComponent (rootNeighbour_ne_root hu) hw
    rw [flipConfiguration_of_mem hw, flipConfiguration_of_mem hw',
      h.agree_off_root w hwv, huc]
    rcases colour_eq_of_mem_flipSet hw' with hcol | hcol
    · rw [huc] at hcol
      simp only [hcol, hca, ↓reduceIte]
    · simp only [hcol, ↓reduceIte, hca.symm]
  constructor
  · intro hallowed w hw
    have hw' : w ∈ offRootComponent FX X v a c u := hset.symm ▸ hw
    have hwv := ne_root_of_mem_offRootComponent (rootNeighbour_ne_root hu) hw'
    rw [← h.offRoot_list_eq w hwv, ← hpoint w hw']
    exact hallowed w hw'
  · intro hallowed w hw
    have hwv := ne_root_of_mem_offRootComponent (rootNeighbour_ne_root hu) hw
    rw [h.offRoot_list_eq w hwv, hpoint w hw]
    exact hallowed w (hset ▸ hw)

/-- The root proposal's feasibility is determined by the root colour list
and the concrete opposite-side proposals meeting its root neighbours. -/
theorem _root_.PottsCI.Vigoda.RootLocalPair.root_flipAllowed_iff_opposite [Fintype C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b) :
    flipAllowed FX (flipSet FX.graph X v c)
      (flipConfiguration X (flipSet FX.graph X v c) (X v) c) ↔
    c ∈ FX.list v ∧ ∀ u ∈ rootNeighbours FX X v c,
      flipAllowed FY (flipSet FY.graph Y u a)
        (flipConfiguration Y (flipSet FY.graph Y u a) (Y u) a) := by
  rw [root_flipAllowed_iff FX X v c (by rwa [h.X_root])]
  apply and_congr_right
  intro _
  constructor
  · intro hallowed u hu
    have hS : offRootComponent FX X v (X v) c u ∈ rootFamily FX X v c :=
      mem_image.mpr ⟨u, hu, rfl⟩
    have hp := hallowed _ hS
    rw [h.X_root] at hp
    exact (h.offRoot_flipAllowed_iff hca hcb hu).mp hp
  · intro hallowed S hS
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hS
    rw [h.X_root]
    exact (h.offRoot_flipAllowed_iff hca hcb hu).mpr (hallowed u hu)

omit [Fintype V] in
/-- Swapping the two actual instances gives the symmetric colour family. -/
theorem _root_.PottsCI.Vigoda.RootLocalPair.symm
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) : RootLocalPair FY FX Y X v b a where
  X_root := h.Y_root
  Y_root := h.X_root
  colours_ne := h.colours_ne.symm
  agree_off_root u hu := (h.agree_off_root u hu).symm
  properX := h.properY
  properY := h.properX
  offRoot_edge_iff u w hu hw := (h.offRoot_edge_iff u w hu hw).symm
  offRoot_list_eq u hu := (h.offRoot_list_eq u hu).symm
  regular_root_edge_iff u c hu huc hcb hca :=
    (h.regular_root_edge_iff u c hu ((h.agree_off_root u hu).trans huc) hca hcb).symm
  root_list_regular_iff c hcb hca := (h.root_list_regular_iff c hca hcb).symm

/-- The two colour families use the very same active regular neighbours. -/
def rootIncidenceEquiv [Fintype C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b) :
    RootIncidence FX X v c ≃ RootIncidence FY Y v c :=
  Equiv.subtypeEquivRight fun u => by rw [h.rootNeighbours_eq hca hcb]

def oppositeComponentOf [Fintype C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b)
    (u : RootIncidence FX X v c) : RootPiece FY Y v c :=
  componentOf FY Y v c (rootIncidenceEquiv h hca hcb u)

lemma oppositeComponentOf_surjective [Fintype C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b) :
    Function.Surjective (oppositeComponentOf h hca hcb) :=
  (componentOf_surjective FY Y v c).comp (rootIncidenceEquiv h hca hcb).surjective

theorem root_flipSet_card_single_neighbour [Fintype C]
    (F : HardListInstance V C) (X : V → C) (v u : V) (c : C)
    (hc : c ≠ X v) (hN : rootNeighbours F X v c = {u}) :
    (flipSet F.graph X v c).card = 1 + (offRootComponent F X v (X v) c u).card := by
  rw [root_flipSet_card F X v c hc]
  simp only [rootFamily, hN, image_singleton, sum_singleton, Nat.add_left_cancel_iff]

theorem root_flipSet_card_two_neighbours [Fintype C]
    (F : HardListInstance V C) (X : V → C) (v u w : V) (c : C)
    (hc : c ≠ X v) (hN : rootNeighbours F X v c = {u, w})
    (hpieces : offRootComponent F X v (X v) c u ≠ offRootComponent F X v (X v) c w) :
    (flipSet F.graph X v c).card =
      1 + (offRootComponent F X v (X v) c u).card +
        (offRootComponent F X v (X v) c w).card := by
  rw [root_flipSet_card F X v c hc]
  simp only [rootFamily, hN, image_insert, image_singleton, mem_singleton, hpieces,
      not_false_eq_true, sum_insert, sum_singleton, Nat.add_assoc, Nat.add_left_cancel_iff]

end
end ZeroFreeness.RootComponentGeometry

end

/-! ### Transplanted module `ZeroFreeness.Coupling.Vigoda.HardRootAllocation` (`ZeroFreeness/Coupling/Vigoda/HardRootAllocation.lean`) -/

section

/-! Root-component allocations with capacities derived from actual graph
geometry, actual feasibility, and actual transition probabilities. -/
namespace ZeroFreeness
open PottsCI PottsCI.Vigoda PottsCI.FinDist
open RootComponentGeometry VigodaArithmetic
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]
local instance rootAllocationFunctionDecEq : DecidableEq (V → C) := Classical.decEq _

lemma regular_piece_no_root
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hcb : c ≠ b)
    (u : V) (hu : u ∈ rootNeighbours FX X v c) :
    v ∉ flipSet FY.graph Y u a := by
  rw [← h.offRootComponent_eq_opposite_flipSet hcb hu]
  intro hv
  exact ne_root_of_mem_offRootComponent (rootNeighbour_ne_root hu) hv rfl

end
end ZeroFreeness

end

/-! ### Transplanted module `ZeroFreeness.Coupling.Vigoda.HardMoveSeparation` (`ZeroFreeness/Coupling/Vigoda/HardMoveSeparation.lean`) -/

section

/-! Distinct colour groups occupy disjoint true non-holding move rows. -/
namespace ZeroFreeness
open PottsCI PottsCI.Vigoda PottsCI.FinDist
open RootComponentGeometry
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]

/-- The other colour in a nontrivial component move is recoverable from
its output when one of the two colours is fixed. -/
theorem component_move_colour_unique (G : SimpleGraph V) (X : V → C)
    (u w : V) (b c d : C) (huc : X u = c) (hwd : X w = d) (hcb : c ≠ b)
    (heq : flipConfiguration X (flipSet G X u b) (X u) b =
      flipConfiguration X (flipSet G X w b) (X w) b) : c = d := by
  have hchange : flipConfiguration X (flipSet G X w b) (X w) b u = b := by
    rw [← heq, flipConfiguration_at_start]
  have humem : u ∈ flipSet G X w b := by
    by_contra hu
    rw [flipConfiguration_of_not_mem hu, huc] at hchange
    exact hcb hchange
  rcases colour_eq_of_mem_flipSet humem with hc | hc
  · exact huc.symm.trans (hc.trans hwd)
  · exact (hcb (huc.symm.trans hc)).elim

/-- Actual rows belonging to one regular colour: its root move, or an
opposite-root-colour off-root move at one of its incidences. -/
def regularMoveRows (F : HardListInstance V C) (X : V → C) (v : V) (b c : C) :
    Finset (V → C) :=
  insert (flipConfiguration X (flipSet F.graph X v c) (X v) c)
    ((rootNeighbours F X v c).image
      (fun u => flipConfiguration X (flipSet F.graph X u b) (X u) b))

lemma mem_regularMoveRows (F : HardListInstance V C) (X : V → C) (v : V) (b c : C)
    (U : V → C) : U ∈ regularMoveRows F X v b c ↔
      U = flipConfiguration X (flipSet F.graph X v c) (X v) c ∨
      ∃ u ∈ rootNeighbours F X v c,
        U = flipConfiguration X (flipSet F.graph X u b) (X u) b := by
  simp only [regularMoveRows, Finset.mem_insert, Finset.mem_image]
  exact or_congr_right (by
    constructor
    · rintro ⟨u, hu, hU⟩
      exact ⟨u, hu, hU.symm⟩
    · rintro ⟨u, hu, hU⟩
      exact ⟨u, hu, hU.symm⟩)

/-- Regular colour groups have disjoint actual output rows; root colours
are read at the root, and off-root colours from their nontrivial move. -/
theorem regularMoveRows_disjoint
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c d : C}
    (h : RootLocalPair FX FY X Y v a b)
    (hca : c ≠ a) (hcb : c ≠ b) (hda : d ≠ a) (hdb : d ≠ b) (hcd : c ≠ d) :
    Disjoint (regularMoveRows FX X v b c) (regularMoveRows FX X v b d) := by
  apply Finset.disjoint_left.mpr
  intro U hUc hUd
  rcases (mem_regularMoveRows FX X v b c U).mp hUc with rfl | ⟨u, hu, rfl⟩
  · rcases (mem_regularMoveRows FX X v b d _).mp hUd with heq | ⟨w, hw, heq⟩
    · have hc := congrFun heq v
      simp only [flipConfiguration_at_start] at hc
      exact hcd hc
    · have hwY : w ∈ rootNeighbours FY Y v d := (h.rootNeighbours_eq hda hdb) ▸ hw
      have hnot := regular_piece_no_root h.symm hda w hwY
      have hc := congrFun heq v
      rw [flipConfiguration_at_start, flipConfiguration_of_not_mem hnot, h.X_root] at hc
      exact hca hc
  · rcases (mem_regularMoveRows FX X v b d _).mp hUd with heq | ⟨w, hw, heq⟩
    · have huY : u ∈ rootNeighbours FY Y v c := (h.rootNeighbours_eq hca hcb) ▸ hu
      have hnot := regular_piece_no_root h.symm hca u huY
      have hc := congrFun heq v
      rw [flipConfiguration_of_not_mem hnot, flipConfiguration_at_start, h.X_root] at hc
      exact hda hc.symm
    · exact hcd (component_move_colour_unique FX.graph X u w b c d
        (mem_rootNeighbours.mp hu).2 (mem_rootNeighbours.mp hw).2 hcb heq)

end
end ZeroFreeness

end

/-! ### Transplanted module `ZeroFreeness.Coupling.Vigoda.HardMoveClassification` (`ZeroFreeness/Coupling/Vigoda/HardMoveClassification.lean`) -/

section

/-! Classification of actual positive-mass component moves. -/

namespace ZeroFreeness
open PottsCI PottsCI.Vigoda RootComponentGeometry
attribute [local instance] Classical.propDecidable
noncomputable section
variable {V C : Type*} [Fintype V] [Fintype C]

/-- A component avoiding the root is precisely the component in the
root-deleted graph. This follows by checking every path prefix. -/
theorem flipSet_eq_offRootComponent_of_not_mem
    (F : HardListInstance V C) (X : V → C) (v u : V) (c : C)
    (hv : v ∉ flipSet F.graph X u c) :
    flipSet F.graph X u c = offRootComponent F X v (X u) c u := by
  have hu : u ≠ v := fun heq => hv (heq ▸ self_mem_flipSet)
  ext w
  simp only [mem_flipSet, mem_offRootComponent]
  constructor
  · intro hp
    induction hp with
    | refl => exact .refl
    | @tail y z hyz hstep ih =>
      have hy : y ≠ v := fun heq => hv (heq ▸ mem_flipSet.mpr hyz)
      have hz : z ≠ v := fun heq => hv (heq ▸ mem_flipSet.mpr (hyz.tail hstep))
      exact ih.tail ⟨hy, hz, hstep⟩
  · intro hp
    induction hp with
    | refl => exact .refl
    | tail _ hstep ih => exact ih.tail hstep.2.2

/-- A move off-root on both sides has identical component sets. -/
theorem common_component_sets
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) (u : V) (c : C)
    (hvX : v ∉ flipSet FX.graph X u c) (hvY : v ∉ flipSet FY.graph Y u c) :
    flipSet FX.graph X u c = flipSet FY.graph Y u c := by
  have hu : u ≠ v := fun heq => hvX (heq ▸ self_mem_flipSet)
  rw [flipSet_eq_offRootComponent_of_not_mem FX X v u c hvX,
    flipSet_eq_offRootComponent_of_not_mem FY Y v u c hvY,
    h.offRootComponent_eq, h.agree_off_root u hu]

lemma offRootComponent_swap_colours (F : HardListInstance V C) (X : V → C)
    (v u : V) (a b : C) :
    offRootComponent F X v a b u = offRootComponent F X v b a u := by
  have hr : offRootAlternatingAdj F X v a b = offRootAlternatingAdj F X v b a := by
    funext w z
    apply propext
    simp only [offRootAlternatingAdj, alternatingAdj_comm_colours (c₁ := a) (c₂ := b)]
  simp only [offRootComponent, hr]

/-- An off-root component affected by the other root can be represented
by an actual neighbour of that root, proposing the other root colour.
The statement includes the two root-colour groups. -/
theorem affected_component_from_neighbour
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) (u : V) (c : C) (hc : c ≠ X u)
    (hvX : v ∉ flipSet FX.graph X u c) (hvY : v ∈ flipSet FY.graph Y u c) :
    ∃ d w, d ≠ b ∧ w ∈ rootNeighbours FY Y v d ∧
      flipConfiguration X (flipSet FX.graph X u c) (X u) c =
        flipConfiguration X (flipSet FX.graph X w b) (X w) b ∧
      v ∉ flipSet FX.graph X w b := by
  have huv : u ≠ v := fun heq => hvX (heq ▸ self_mem_flipSet)
  have hxy := h.agree_off_root u huv
  have hcY : c ≠ Y u := by simpa only [← hxy] using hc
  let Z := flipConfiguration Y (flipSet FY.graph Y u c) (Y u) c
  let d := Z v
  have hdb : d ≠ b := by
    rw [← h.Y_root]
    exact (flipConfiguration_ne_iff hcY v).mpr hvY
  have hneY : Y v ≠ d := by rw [h.Y_root]; exact hdb.symm
  have hpair := proposal_pair_of_changes_root (G := FY.graph) hneY
    (show Z v = d from rfl)
  obtain ⟨hsetY, _⟩ := component_move_from_member FY.graph Y u c hcY v hvY
  have huRoot : u ∈ flipSet FY.graph Y v d := by
    rw [hsetY]
    exact self_mem_flipSet
  obtain ⟨w, hw, huw⟩ :=
    ((mem_root_flipSet_iff (by simpa only [h.Y_root] using hdb)).mp huRoot).resolve_left huv
  have hoff : offRootComponent FX X v (X u) c u =
      offRootComponent FY Y v (Y v) d u := by
    rw [h.offRootComponent_eq, hxy]
    rcases hpair with ⟨hu, hc'⟩ | ⟨hu, hc'⟩
    · rw [hu, hc', h.Y_root]
    · rw [hu, hc', h.Y_root]
      exact offRootComponent_swap_colours FY Y v u d b
  have hpiece : flipSet FX.graph X u c =
      offRootComponent FY Y v (Y v) d w := by
    rw [flipSet_eq_offRootComponent_of_not_mem FX X v u c hvX, hoff]
    exact offRootComponent_eq_of_mem huw
  have hwS : w ∈ flipSet FX.graph X u c := by
    rw [hpiece]
    exact self_mem_offRootComponent FY Y v w (Y v) d
  have hXw : X w = d := (h.agree_off_root w (rootNeighbour_ne_root hw)).trans
    (mem_rootNeighbours.mp hw).2
  have hmoveAtW : flipConfiguration X (flipSet FX.graph X u c) (X u) c w = b := by
    rw [flipConfiguration_of_mem hwS, hxy, hXw]
    rcases hpair with ⟨hu, hc'⟩ | ⟨hu, hc'⟩
    · rw [hu, hc']
      simp only [h.Y_root, hdb, ↓reduceIte]
    · rw [hu, hc']
      simp only [↓reduceIte, h.Y_root]
  obtain ⟨hsetX, hmoveX⟩ := component_move_from_member FX.graph X u c hc w hwS
  rw [hmoveAtW] at hsetX hmoveX
  exact ⟨d, w, hdb, hw, hmoveX.symm, hsetX.symm ▸ hvX⟩

end
end ZeroFreeness

end

/-! ### Transplanted module `ZeroFreeness.Coupling.CV.DiscountKernel` (`ZeroFreeness/Coupling/CV/DiscountKernel.lean`) -/

section

/-! True vertex recolouring probabilities and saturated common-move support
for the CV geometric-discount analysis. -/
namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda PottsCI.FinDist
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]

theorem hardStep_positive_move [Nonempty V] [Nonempty C]
    (F : HardListInstance V C) (X U : V → C) (hU : U ≠ X)
    (hp : 0 < (hardStep F X).w U) :
    ∃ u c, c ≠ X u ∧ flipAllowed F (flipSet F.graph X u c)
      (flipConfiguration X (flipSet F.graph X u c) (X u) c) ∧
      U = flipConfiguration X (flipSet F.graph X u c) (X u) c := by
  rw [hardStep_w] at hp
  have hex : ∃ p ∈ (Finset.univ : Finset (V × C)),
      0 < (Fintype.card (V × C) : ℝ)⁻¹ * (proposalDistribution F X p.1 p.2).w U := by
    by_contra hn
    push Not at hn
    have hle := Finset.sum_nonpos hn
    linarith
  obtain ⟨⟨u, c⟩, _, hterm⟩ := hex
  have hp' : 0 < (proposalDistribution F X u c).w U :=
    (mul_pos_iff_of_pos_left (by positivity)).mp hterm
  by_cases hc : c = X u
  · simp only [proposalDistribution, hc, ↓reduceIte, FinDist.pure, hU, lt_self_iff_false] at hp'
  · rw [proposalDistribution, if_neg hc, twoPoint_w] at hp'
    simp only [if_neg hU, add_zero] at hp'
    split_ifs at hp' with hout
    · refine ⟨u, c, hc, ?_, hout⟩
      by_contra ha
      simp only [acceptanceProbability, ha, ↓reduceIte, lt_self_iff_false] at hp'
    · exact (lt_irrefl _ hp').elim

/-- A positive transition changing a fixed vertex to a prescribed colour
has only one possible output: the component move rooted at that vertex. -/
theorem hardStep_positive_at [Nonempty V] [Nonempty C]
    (F : HardListInstance V C) (X U : V → C) (u : V) (c : C) (hc : c ≠ X u)
    (hu : U u = c) (hp : 0 < (hardStep F X).w U) :
    U = flipConfiguration X (flipSet F.graph X u c) (X u) c ∧
      flipAllowed F (flipSet F.graph X u c)
        (flipConfiguration X (flipSet F.graph X u c) (X u) c) := by
  have hne : U ≠ X := fun hh => hc (hu.symm.trans (congrFun hh u))
  obtain ⟨s, d, hd, ha, hU⟩ := hardStep_positive_move F X U hne hp
  have hs : u ∈ flipSet F.graph X s d := by
    apply (flipConfiguration_ne_iff hd u).mp
    rw [← hU, hu]
    exact hc
  obtain ⟨hset, hconf⟩ := component_move_from_member F.graph X s d hd u hs
  rw [← hU, hu] at hset hconf
  exact ⟨hconf.symm, by rw [hconf, hset]; exact hU ▸ ha⟩

def targetProbability [Nonempty V] [Nonempty C] (F : HardListInstance V C)
    (X : V → C) (u : V) (c : C) : ℝ := ∑ U, if U u = c then (hardStep F X).w U else 0

/-- The complete probability of recolouring a vertex into a distinct colour
is the full aggregate component mass, including the list-feasibility test. -/
theorem targetProbability_eq [Nonempty V] [Nonempty C]
    (F : HardListInstance V C) (X : V → C) (u : V) (c : C) (hc : c ≠ X u) :
    targetProbability F X u c =
      if flipAllowed F (flipSet F.graph X u c)
          (flipConfiguration X (flipSet F.graph X u c) (X u) c) then
        mass (flipSet F.graph X u c).card / ((Fintype.card V : ℝ) * Fintype.card C) else 0 := by
  let U₀ := flipConfiguration X (flipSet F.graph X u c) (X u) c
  unfold targetProbability
  rw [Finset.sum_eq_single U₀]
  · have hu : U₀ u = c := flipConfiguration_at_start
    rw [if_pos hu]
    by_cases ha : flipAllowed F (flipSet F.graph X u c) U₀
    · rw [if_pos ha]
      exact hardStep_component_mass F X u c hc ha
    · rw [if_neg ha]
      apply le_antisymm _ ((hardStep F X).nonneg U₀)
      apply le_of_not_gt
      intro hp
      exact ha (hardStep_positive_at F X U₀ u c hc hu hp).2
  · intro U _ hU
    by_cases hu : U u = c
    · rw [if_pos hu]
      apply le_antisymm _ ((hardStep F X).nonneg U)
      apply le_of_not_gt
      intro hp
      exact hU (hardStep_positive_at F X U u c hc hu hp).1
    · exact if_neg hu
  · simp only [Finset.mem_univ, not_true_eq_false, ite_eq_right_iff, IsEmpty.forall_iff]

lemma targetProbability_le [Nonempty V] [Nonempty C]
    (F : HardListInstance V C) (X : V → C) (u : V) (c : C) (hc : c ≠ X u) :
    targetProbability F X u c ≤ 1 / ((Fintype.card V : ℝ) * Fintype.card C) := by
  rw [targetProbability_eq F X u c hc]
  split_ifs
  · exact div_le_div_of_nonneg_right (mass_le_one _) (by positivity)
  · positivity

lemma targetProbability_le_mass_two [Nonempty V] [Nonempty C]
    (F : HardListInstance V C) (X : V → C) (u : V) (c : C) (hc : c ≠ X u)
    (hsize : 2 ≤ (flipSet F.graph X u c).card) :
    targetProbability F X u c ≤ (81 / 250) / ((Fintype.card V : ℝ) * Fintype.card C) := by
  rw [targetProbability_eq F X u c hc]
  split_ifs
  · apply div_le_div_of_nonneg_right _ (by positivity)
    exact (mass_antitone (by norm_num : 1 ≤ 2) hsize).trans_eq (by norm_num [mass])
  · positivity

/-- A coupling entry that exhausts its marginal row forces every other
positive entry in that row to use the same partner. -/
lemma coupling_saturated_row {S T : Type*} [Fintype S] [Fintype T]
    {μ : FinDist S} {ν : FinDist T} (γ : Coupling μ ν) (x : S) (y₀ y : T)
    (hfull : μ.w x ≤ γ.w x y₀) (hp : 0 < γ.w x y) : y = y₀ := by
  classical
  by_contra hne
  have hs := γ.sum_row x
  have htwo : γ.w x y₀ + γ.w x y ≤ μ.w x := by
    calc
      _ = ∑ z ∈ ({y₀, y} : Finset T), γ.w x z := by simp only [Finset.mem_singleton, Ne.symm hne,
          not_false_eq_true, Finset.sum_insert, Finset.sum_singleton]
      _ ≤ ∑ z, γ.w x z := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun z _ _ => γ.nonneg x z)
      _ = _ := hs
  linarith

end
end ZeroFreeness.Appendix.CV

end

/-! ### Transplanted module `ZeroFreeness.Coupling.CV.RootAllocation` (`ZeroFreeness/Coupling/CV/RootAllocation.lean`) -/

section

/-! Full root-to-component CV matches, with capacities proved from actual
component geometry and the CV profile's monotonicity. -/
namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda PottsCI.FinDist RootComponentGeometry
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]
local instance rootAllocationFunctionDecEq : DecidableEq (V → C) := Classical.decEq _
private lemma profile_antitone (r s : ℕ) (hr : 1 ≤ r) (hrs : r ≤ s) : mass s ≤ mass r :=
  mass_antitone hr hrs

lemma hardStep_blocked_component_mass [Nonempty V] [Nonempty C]
    (F : HardListInstance V C) (X : V → C) (hX : F.IsProper X) (u : V) (c : C)
    (ha : ¬ flipAllowed F (flipSet F.graph X u c)
      (flipConfiguration X (flipSet F.graph X u c) (X u) c)) :
    (hardStep F X).w (flipConfiguration X (flipSet F.graph X u c) (X u) c) = 0 := by
  apply hardStep_support hX
  intro hproper
  exact ha (fun w _ => hproper.2 w)

/-- Every opposite-side component has enough true row mass to receive the
entire feasible root-component move. Blocked root moves contribute zero. -/
theorem regular_root_mass_le_piece_mass [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b)
    (u : V) (hu : u ∈ rootNeighbours FX X v c) :
    (hardStep FX X).w (flipConfiguration X (flipSet FX.graph X v c) (X v) c) ≤
      (hardStep FY Y).w (flipConfiguration Y (flipSet FY.graph Y u a) (Y u) a) := by
  by_cases ha : flipAllowed FX (flipSet FX.graph X v c)
      (flipConfiguration X (flipSet FX.graph X v c) (X v) c)
  · have hb := ((h.root_flipAllowed_iff_opposite hca hcb).mp ha).2 u hu
    have hYu : Y u = c := (h.agree_off_root u (rootNeighbour_ne_root hu)).symm.trans
      (mem_rootNeighbours.mp hu).2
    rw [hardStep_component_mass FX X v c (by rwa [h.X_root]) ha,
      hardStep_component_mass FY Y u a (by rw [hYu]; exact hca.symm) hb]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply profile_antitone _ _ (by
      exact flipSet_card_pos (G := FY.graph) (X := Y) (u := u) (c := a))
    apply Finset.card_le_card
    rw [← h.offRootComponent_eq_opposite_flipSet hcb hu]
    apply root_piece_subset_root (by rwa [h.X_root])
    rw [← h.X_root]
    exact Finset.mem_image.mpr ⟨u, hu, rfl⟩
  · rw [hardStep_blocked_component_mass FX X h.properX v c ha]
    exact (hardStep FY Y).nonneg _

/-- The opposite off-root move recolours an actual root neighbour to the
original root colour. Restoring that root creates a monochromatic edge. -/
theorem regular_piece_inverse_improper
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b)
    (u : V) (hu : u ∈ rootNeighbours FX X v c) :
    ¬ FX.IsProper (replaceRoot
      (flipConfiguration Y (flipSet FY.graph Y u a) (Y u) a) v (X v)) := by
  intro hp
  apply hp.1 v u (mem_rootNeighbours.mp hu).1
  rw [replaceRoot_at_root,
    replaceRoot_off_root _ _ _ _ (rootNeighbour_ne_root hu), flipConfiguration_at_start,
    h.X_root]

lemma regular_root_common_leftResidual [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) :
    (hardCommonOffRootPartial FX FY X Y v).leftResidual
      (flipConfiguration X (flipSet FX.graph X v c) (X v) c) =
    (hardStep FX X).w (flipConfiguration X (flipSet FX.graph X v c) (X v) c) := by
  unfold PartialCoupling.leftResidual
  have hroot : (flipConfiguration X (flipSet FX.graph X v c) (X v) c) v ≠ X v := by
    rwa [flipConfiguration_at_start, h.X_root]
  simp only [hardCommonOffRootPartial,
    commonOffRootPartial_changed_root_row _ _ _ _ _ _ _ hroot,
    Finset.sum_const_zero, sub_zero]

lemma regular_piece_common_rightResidual [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b)
    (u : V) (hu : u ∈ rootNeighbours FX X v c) :
    (hardCommonOffRootPartial FX FY X Y v).rightResidual
      (flipConfiguration Y (flipSet FY.graph Y u a) (Y u) a) =
    (hardStep FY Y).w (flipConfiguration Y (flipSet FY.graph Y u a) (Y u) a) := by
  unfold PartialCoupling.rightResidual
  simp only [hardCommonOffRoot_col_zero_of_improper FX FY X Y v h.properX _
    (regular_piece_inverse_improper h u hu), Finset.sum_const_zero, sub_zero]

/-- The first regular root-to-piece allocation uses the full true root
probability; no capacity or desired-drift hypothesis is supplied. -/
theorem regular_first_match_full [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b)
    (u : V) (hu : u ∈ rootNeighbours FX X v c) (U Z : V → C) :
    let RX := flipConfiguration X (flipSet FX.graph X v c) (X v) c
    let CY := flipConfiguration Y (flipSet FY.graph Y u a) (Y u) a
    let mu := hardStep FX X
    ((hardCommonOffRootPartial FX FY X Y v).matchPointAtMost RX CY (mu.w RX)
      (mu.nonneg RX)).w U Z =
      (hardCommonOffRootPartial FX FY X Y v).w U Z +
        if U = RX ∧ Z = CY then mu.w RX else 0 := by
  dsimp only
  apply PartialCoupling.matchPointAtMost_full
  · rw [regular_root_common_leftResidual h hca]
  · rw [regular_piece_common_rightResidual h u hu]
    exact regular_root_mass_le_piece_mass h hca hcb u hu

lemma regular_piece_no_root
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hcb : c ≠ b)
    (u : V) (hu : u ∈ rootNeighbours FX X v c) :
    v ∉ flipSet FY.graph Y u a := by
  rw [← h.offRootComponent_eq_opposite_flipSet hcb hu]
  intro hv
  exact ne_root_of_mem_offRootComponent (rootNeighbour_ne_root hu) hv rfl

lemma regular_root_common_rightResidual [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hcb : c ≠ b) :
    (hardCommonOffRootPartial FX FY X Y v).rightResidual
      (flipConfiguration Y (flipSet FY.graph Y v c) (Y v) c) =
    (hardStep FY Y).w (flipConfiguration Y (flipSet FY.graph Y v c) (Y v) c) := by
  unfold PartialCoupling.rightResidual
  have hroot : (flipConfiguration Y (flipSet FY.graph Y v c) (Y v) c) v ≠ Y v := by
    rwa [flipConfiguration_at_start, h.Y_root]
  simp only [hardCommonOffRootPartial,
    commonOffRootPartial_changed_root_col _ _ _ _ _ _ _ hroot,
    Finset.sum_const_zero, sub_zero]

lemma regular_piece_common_leftResidual [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b)
    (w : V) (hw : w ∈ rootNeighbours FY Y v c) :
    (hardCommonOffRootPartial FX FY X Y v).leftResidual
      (flipConfiguration X (flipSet FX.graph X w b) (X w) b) =
    (hardStep FX X).w (flipConfiguration X (flipSet FX.graph X w b) (X w) b) := by
  unfold PartialCoupling.leftResidual
  simp only [hardCommonOffRoot_row_zero_of_improper FX FY X Y v h.properY _
    (regular_piece_inverse_improper h.symm w hw), Finset.sum_const_zero, sub_zero]

/-- Both root allocations fit in full and occupy distinct actual rows and
columns. This is the exact two-point part of the regular-colour plan. -/
theorem regularRootPartial_full [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b)
    (u w : V) (hu : u ∈ rootNeighbours FX X v c) (hw : w ∈ rootNeighbours FY Y v c)
    (U Z : V → C) :
    let RX := flipConfiguration X (flipSet FX.graph X v c) (X v) c
    let SY := flipConfiguration Y (flipSet FY.graph Y v c) (Y v) c
    let CY := flipConfiguration Y (flipSet FY.graph Y u a) (Y u) a
    let DX := flipConfiguration X (flipSet FX.graph X w b) (X w) b
    (regularRootPartial FX FY X Y v c u w).w U Z =
      (hardCommonOffRootPartial FX FY X Y v).w U Z +
        (if U = RX ∧ Z = CY then (hardStep FX X).w RX else 0) +
        (if U = DX ∧ Z = SY then (hardStep FY Y).w SY else 0) := by
  dsimp only
  let RX := flipConfiguration X (flipSet FX.graph X v c) (X v) c
  let SY := flipConfiguration Y (flipSet FY.graph Y v c) (Y v) c
  let CY := flipConfiguration Y (flipSet FY.graph Y u a) (Y u) a
  let DX := flipConfiguration X (flipSet FX.graph X w b) (X w) b
  let kappa := hardCommonOffRootPartial FX FY X Y v
  let first := kappa.matchPointAtMost RX CY ((hardStep FX X).w RX) ((hardStep FX X).nonneg RX)
  have hDX : DX v = X v := flipConfiguration_of_not_mem (regular_piece_no_root h.symm hca w hw)
  have hCY : CY v = Y v := flipConfiguration_of_not_mem (regular_piece_no_root h hcb u hu)
  have hRX : RX v = c := flipConfiguration_at_start
  have hSY : SY v = c := flipConfiguration_at_start
  have hrow : DX ≠ RX := by
    intro hh
    have hc := congrFun hh v
    rw [hDX, hRX, h.X_root] at hc
    exact hca hc.symm
  have hcol : SY ≠ CY := by
    intro hh
    have hc := congrFun hh v
    rw [hSY, hCY, h.Y_root] at hc
    exact hcb hc
  have hleft : (hardStep FY Y).w SY ≤ first.leftResidual DX := by
    rw [PartialCoupling.matchPointAtMost_leftResidual_of_ne _ _ _ _ _ _ hrow]
    rw [regular_piece_common_leftResidual h w hw]
    exact regular_root_mass_le_piece_mass h.symm hcb hca w hw
  have hright : (hardStep FY Y).w SY ≤ first.rightResidual SY := by
    rw [PartialCoupling.matchPointAtMost_rightResidual_of_ne _ _ _ _ _ _ hcol]
    rw [regular_root_common_rightResidual h hcb]
  have hsecond := PartialCoupling.matchPointAtMost_full first DX SY ((hardStep FY Y).w SY)
    ((hardStep FY Y).nonneg SY) hleft hright U Z
  have hfirst := regular_first_match_full h hca hcb u hu U Z
  have hCYdef : flipConfiguration Y (flipSet FY.graph Y u (X v)) (Y u) (X v) = CY := by
    dsimp only [CY]
    rw [h.X_root]
  have hDXdef : flipConfiguration X (flipSet FX.graph X w (Y v)) (X w) (Y v) = DX := by
    dsimp only [DX]
    rw [h.Y_root]
  have hplan : regularRootPartial FX FY X Y v c u w =
      first.matchPointAtMost DX SY ((hardStep FY Y).w SY) ((hardStep FY Y).nonneg SY) := by
    unfold regularRootPartial
    dsimp only
    rw [hCYdef, hDXdef]
  rw [hplan, hsecond, hfirst]

/-- Exact column residuals after both regular root allocations. -/
theorem regularRootPartial_rightResidual [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b)
    (u w : V) (hu : u ∈ rootNeighbours FX X v c) (hw : w ∈ rootNeighbours FY Y v c)
    (Z : V → C) :
    let RX := flipConfiguration X (flipSet FX.graph X v c) (X v) c
    let SY := flipConfiguration Y (flipSet FY.graph Y v c) (Y v) c
    let CY := flipConfiguration Y (flipSet FY.graph Y u a) (Y u) a
    (regularRootPartial FX FY X Y v c u w).rightResidual Z =
      (hardCommonOffRootPartial FX FY X Y v).rightResidual Z -
        (if Z = CY then (hardStep FX X).w RX else 0) -
        (if Z = SY then (hardStep FY Y).w SY else 0) := by
  dsimp only
  unfold PartialCoupling.rightResidual
  simp_rw [regularRootPartial_full h hca hcb u w hu hw]
  simp only [Finset.sum_add_distrib, ite_and, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

/-- Exact row residuals after both regular root allocations. -/
theorem regularRootPartial_leftResidual [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b)
    (u w : V) (hu : u ∈ rootNeighbours FX X v c) (hw : w ∈ rootNeighbours FY Y v c)
    (U : V → C) :
    let RX := flipConfiguration X (flipSet FX.graph X v c) (X v) c
    let SY := flipConfiguration Y (flipSet FY.graph Y v c) (Y v) c
    let DX := flipConfiguration X (flipSet FX.graph X w b) (X w) b
    (regularRootPartial FX FY X Y v c u w).leftResidual U =
      (hardCommonOffRootPartial FX FY X Y v).leftResidual U -
        (if U = RX then (hardStep FX X).w RX else 0) -
        (if U = DX then (hardStep FY Y).w SY else 0) := by
  dsimp only
  unfold PartialCoupling.leftResidual
  simp_rw [regularRootPartial_full h hca hcb u w hu hw]
  have hsum (R T : V → C) (p : ℝ) : (∑ Z, if U = R ∧ Z = T then p else 0) =
      if U = R then p else 0 := by
    by_cases hu : U = R <;> simp only [hu, true_and, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, false_and, Finset.sum_const_zero]
  simp only [Finset.sum_add_distrib, hsum]
  ring

end
end ZeroFreeness.Appendix.CV

end

/-! ### Transplanted module `ZeroFreeness.Coupling.Vigoda.HardMatchCost` (`ZeroFreeness/Coupling/Vigoda/HardMatchCost.lean`) -/

section

/-! Hamming costs of the actual prescribed component matches. -/

namespace PottsCI.Vigoda
open Finset
attribute [local instance] Classical.propDecidable
noncomputable section
variable {V C : Type*} [Fintype V]

/-- A root component matched with one of its off-root pieces disagrees
exactly on the other pieces and on the root itself. -/
theorem root_offRoot_match_ham {X Y : V → C} {v : V} {R S : Finset V} {a b c : C}
    (hXa : X v = a) (hYb : Y v = b) (hac : a ≠ c) (hbc : b ≠ c)
    (hagree : ∀ w, w ≠ v → X w = Y w) (hvR : v ∈ R) (hvS : v ∉ S)
    (hsub : S ⊆ R) (hcol : ∀ w ∈ R, X w = a ∨ X w = c) :
    ham (flipConfiguration X R a c) (flipConfiguration Y S a c) =
      (R.card : ℝ) - S.card := by
  have heq : (univ.filter fun w => flipConfiguration X R a c w ≠
      flipConfiguration Y S a c w) = R \ S := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
    by_cases hwv : w = v
    · subst w
      simp only [flipConfiguration, hvR, ↓reduceIte, hXa, hvS, hYb, ne_eq, hbc.symm,
          not_false_eq_true, and_self]
    · have ha := hagree w hwv
      by_cases hwS : w ∈ S
      · have hwR := hsub hwS
        simp only [flipConfiguration, hwR, ↓reduceIte, ha, hwS, ne_eq, not_true_eq_false, and_false]
      · by_cases hwR : w ∈ R
        · rcases hcol w hwR with hwa | hwc
          · have hy : Y w = a := ha.symm.trans hwa
            simp only [flipConfiguration, hwR, ↓reduceIte, hwa, hwS, hy, ne_eq, hac.symm,
                not_false_eq_true, and_self]
          · have hy : Y w = c := ha.symm.trans hwc
            simp only [flipConfiguration, hwR, ↓reduceIte, hwc, hac.symm, hwS, hy, ne_eq, hac,
                not_false_eq_true, and_self]
        · simp only [flipConfiguration, hwR, ↓reduceIte, ha, hwS, ne_eq, not_true_eq_false,
            not_false_eq_true, and_true]
  unfold ham hamCard
  rw [heq, Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub)]

omit [Fintype V] in
/-- In the one-neighbour root-colour case, matching the root move to the
whole off-root component coalesces the two configurations. -/
theorem root_offRoot_match_coalesces {X Y : V → C} {v : V} {S : Finset V} {a b : C}
    (hXa : X v = a) (hYb : Y v = b) (hagree : ∀ w, w ≠ v → X w = Y w)
    (hv : v ∉ S) :
    flipConfiguration X (insert v S) a b = flipConfiguration Y S a b := by
  funext w
  by_cases hw : w = v
  · subst w
    simp only [flipConfiguration, mem_insert, hv, or_false, ↓reduceIte, hXa, hYb]
  · simp only [flipConfiguration, mem_insert, hw, false_or, hagree w hw]

/-- A root-colour move paired with holding removes the root disagreement
and can create disagreements only on the other vertices of its component. -/
theorem root_holding_match_ham {X Y : V → C} {v : V} {S : Finset V} {a b : C}
    (hXa : X v = a) (hYb : Y v = b) (hab : a ≠ b)
    (hagree : ∀ w, w ≠ v → X w = Y w) (hv : v ∈ S)
    (hcol : ∀ w ∈ S, X w = a ∨ X w = b) :
    ham (flipConfiguration X S a b) Y = (S.card : ℝ) - 1 := by
  have heq : (univ.filter fun w => flipConfiguration X S a b w ≠ Y w) = S.erase v := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    by_cases hwv : w = v
    · subst w
      simp only [flipConfiguration, hv, ↓reduceIte, hXa, hYb, ne_eq, not_true_eq_false, and_true]
    · have ha := hagree w hwv
      by_cases hw : w ∈ S
      · rcases hcol w hw with hwa | hwb
        · simp only [flipConfiguration, hw, ↓reduceIte, hwa, ← ha, ne_eq, hab.symm,
            not_false_eq_true, hwv, and_self]
        · simp only [flipConfiguration, hw, ↓reduceIte, hwb, hab.symm, ← ha, ne_eq, hab,
            not_false_eq_true, hwv, and_self]
      · simp only [flipConfiguration, hw, ↓reduceIte, ha, ne_eq, not_true_eq_false, hwv,
          not_false_eq_true, and_false]
  unfold ham hamCard
  rw [heq, Finset.card_erase_of_mem hv,
    Nat.cast_sub (Finset.one_le_card.mpr ⟨v, hv⟩), Nat.cast_one]

/-- When two residual moves share an incidence, the union-support bound
saves at least one unit over their separate size charges. -/
theorem intersecting_moves_ham_drift_le {X Y X' Y' : V → C} {v : V} {S T : Finset V}
    (hagree : ∀ w, w ≠ v → X w = Y w)
    (hX : ∀ w, w ∉ S → X' w = X w) (hY : ∀ w, w ∉ T → Y' w = Y w)
    (hne : (S ∩ T).Nonempty) :
    ham X' Y' - 1 ≤ (S.card : ℝ) + T.card - 1 := by
  have hsub : (univ.filter fun w => X' w ≠ Y' w) ⊆ insert v (S ∪ T) := by
    intro w hw
    by_contra hn
    have hn' : w ≠ v ∧ w ∉ S ∧ w ∉ T := by simpa only [ne_eq, mem_insert, mem_union,
        not_or] using hn
    have hdis := (Finset.mem_filter.mp hw).2
    rw [hX w hn'.2.1, hY w hn'.2.2, hagree w hn'.1] at hdis
    exact hdis rfl
  have hc : hamCard X' Y' ≤ S.card + T.card := by
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_insert_le v (S ∪ T)
    have h3 := Finset.card_union_add_card_inter S T
    have h4 := Finset.card_pos.mpr hne
    unfold hamCard
    omega
  have hreal : ham X' Y' ≤ (S.card : ℝ) + T.card := by
    unfold ham
    exact_mod_cast hc
  linarith

end
end PottsCI.Vigoda

end

/-! ### Transplanted module `ZeroFreeness.Coupling.Vigoda.HardRootColours` (`ZeroFreeness/Coupling/Vigoda/HardRootColours.lean`) -/

section

/-! Actual allocations for the two root-colour groups. -/
namespace ZeroFreeness
open PottsCI PottsCI.Vigoda PottsCI.FinDist RootComponentGeometry
attribute [local instance] Classical.propDecidable
noncomputable section
variable {V C : Type*} [Fintype V] [Fintype C]
local instance hardRootColoursColouringDecEq : DecidableEq (V → C) := Classical.decEq _

/-- Exact Hamming drift for a root-colour move paired with holding. -/
theorem root_colour_holding_ham
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) :
    ham X (flipConfiguration Y (flipSet FY.graph Y v a) (Y v) a) - 1 =
      ((flipSet FY.graph Y v a).card : ℝ) - 2 := by
  rw [ham_comm X, h.Y_root,
    root_holding_match_ham h.Y_root h.X_root h.colours_ne.symm
      (fun w hw => (h.agree_off_root w hw).symm) self_mem_flipSet
      (fun w hw => by simpa only [h.Y_root] using colour_eq_of_mem_flipSet hw)]
  ring

/-- With one active root neighbour, an opposite component that stays
off-root is exactly the root component with the root removed. -/
theorem root_colour_single_piece
    {FX FY : HardListInstance V C} {X Y : V → C} {v u : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b)
    (hneigh : rootNeighbours FY Y v a = {u})
    (hv : v ∉ flipSet FX.graph X u b) :
    flipSet FY.graph Y v a = insert v (flipSet FX.graph X u b) := by
  have hu : u ∈ rootNeighbours FY Y v a := by rw [hneigh]; simp only [Finset.mem_singleton]
  have hXu : X u = a := (h.agree_off_root u (rootNeighbour_ne_root hu)).trans
    (mem_rootNeighbours.mp hu).2
  rw [root_flipSet_eq FY Y v a (by simpa only [h.Y_root] using h.colours_ne)]
  have hfamily : rootFamily FY Y v a = {offRootComponent FY Y v (Y v) a u} := by
    simp only [rootFamily, hneigh, Finset.image_singleton]
  rw [hfamily]
  congr 1
  rw [flipSet_eq_offRootComponent_of_not_mem FX X v u b hv,
    h.offRootComponent_eq, hXu, h.Y_root]
  simpa only [Finset.singleton_biUnion, id_eq] using offRootComponent_swap_colours FY Y v u b a

/-- The special one-neighbour root/piece match really coalesces. -/
theorem root_colour_single_coalesces
    {FX FY : HardListInstance V C} {X Y : V → C} {v u : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b)
    (hneigh : rootNeighbours FY Y v a = {u})
    (hv : v ∉ flipSet FX.graph X u b) :
    flipConfiguration X (flipSet FX.graph X u b) (X u) b =
      flipConfiguration Y (flipSet FY.graph Y v a) (Y v) a := by
  have hu : u ∈ rootNeighbours FY Y v a := by rw [hneigh]; simp only [Finset.mem_singleton]
  have hXu : X u = a := (h.agree_off_root u (rootNeighbour_ne_root hu)).trans
    (mem_rootNeighbours.mp hu).2
  rw [root_colour_single_piece h hneigh hv, hXu, h.Y_root]
  rw [root_offRoot_match_coalesces h.Y_root h.X_root
    (fun w hw => (h.agree_off_root w hw).symm) hv]
  exact flipConfiguration_swap_colours h.colours_ne
    (fun w hw => by simpa only [hXu] using colour_eq_of_mem_flipSet hw)

theorem root_colour_single_allowed_iff
    {FX FY : HardListInstance V C} {X Y : V → C} {v u : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b)
    (hneigh : rootNeighbours FY Y v a = {u})
    (hv : v ∉ flipSet FX.graph X u b) :
    flipAllowed FY (flipSet FY.graph Y v a)
      (flipConfiguration Y (flipSet FY.graph Y v a) (Y v) a) ↔
    a ∈ FY.list v ∧ flipAllowed FX (flipSet FX.graph X u b)
      (flipConfiguration X (flipSet FX.graph X u b) (X u) b) := by
  have hroot : flipConfiguration X (flipSet FX.graph X u b) (X u) b v = a := by
    rw [flipConfiguration_of_not_mem hv, h.X_root]
  rw [← root_colour_single_coalesces h hneigh hv, root_colour_single_piece h hneigh hv]
  constructor
  · intro ha
    refine ⟨by simpa only [hroot] using ha v (Finset.mem_insert_self _ _), ?_⟩
    intro w hw
    have hwv : w ≠ v := fun heq => hv (heq ▸ hw)
    rw [h.offRoot_list_eq w hwv]
    exact ha w (Finset.mem_insert_of_mem hw)
  · rintro ⟨hr, hs⟩ w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · rwa [hroot]
    · have hwv : w ≠ v := fun heq => hv (heq ▸ hw)
      rw [← h.offRoot_list_eq w hwv]
      exact hs w hw

def rootColourCanPair (FX FY : HardListInstance V C) (X Y : V → C) (v : V) : Prop :=
  ∃ u, rootNeighbours FY Y v (X v) = {u} ∧ v ∉ flipSet FX.graph X u (Y v)

def rootColourPartner (FX FY : HardListInstance V C) (X Y : V → C) (v : V) : V → C :=
  if hp : rootColourCanPair FX FY X Y v then
    let u := hp.choose
    flipConfiguration X (flipSet FX.graph X u (Y v)) (X u) (Y v)
  else X

omit [Fintype C] in
lemma rootColourPartner_of_single
    {FX FY : HardListInstance V C} {X Y : V → C} {v u : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b)
    (hn : rootNeighbours FY Y v a = {u}) (hv : v ∉ flipSet FX.graph X u b) :
    rootColourPartner FX FY X Y v =
      flipConfiguration X (flipSet FX.graph X u b) (X u) b := by
  have hp : rootColourCanPair FX FY X Y v :=
    ⟨u, by simpa only [h.X_root] using hn, by simpa only [h.Y_root] using hv⟩
  have hu : hp.choose = u := by
    have hc : rootNeighbours FY Y v a = {hp.choose} := by
      simpa only [h.X_root] using hp.choose_spec.1
    exact Finset.singleton_inj.mp (hc.symm.trans hn)
  unfold rootColourPartner
  rw [dif_pos hp]
  change flipConfiguration X (flipSet FX.graph X hp.choose (Y v)) (X hp.choose) (Y v) = _
  rw [hu, h.Y_root]

lemma rootColourPartner_root
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} :
    rootColourPartner FX FY X Y v v = X v := by
  unfold rootColourPartner
  split_ifs with hp
  · exact flipConfiguration_of_not_mem hp.choose_spec.2
  · rfl

end
end ZeroFreeness

end

/-! ### Transplanted module `ZeroFreeness.Coupling.CV.RootColours` (`ZeroFreeness/Coupling/CV/RootColours.lean`) -/

section

/-! Both root-colour allocations with their actual CV transition masses. -/
namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda PottsCI.FinDist RootComponentGeometry
attribute [local instance] Classical.propDecidable
noncomputable section
variable {V C : Type*} [Fintype V] [Fintype C]
local instance cvRootColoursColouringDecEq : DecidableEq (V → C) := Classical.decEq _

lemma hardStep_move_mass_le_inv_nq [Nonempty V] [Nonempty C]
    (F : HardListInstance V C) (X : V → C) (hX : F.IsProper X)
    (u : V) (c : C) (hc : c ≠ X u) :
    (hardStep F X).w (flipConfiguration X (flipSet F.graph X u c) (X u) c) ≤
      1 / ((Fintype.card V : ℝ) * Fintype.card C) := by
  by_cases ha : flipAllowed F (flipSet F.graph X u c)
      (flipConfiguration X (flipSet F.graph X u c) (X u) c)
  · rw [hardStep_component_mass F X u c hc ha]
    exact div_le_div_of_nonneg_right (mass_le_one _) (by positivity)
  · rw [hardStep_blocked_component_mass F X hX u c ha]
    positivity

/-- The reserved holding probability pays for a whole root-colour move. -/
theorem root_colour_holding_capacity [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) :
    (hardStep FY Y).w (flipConfiguration Y (flipSet FY.graph Y v a) (Y v) a) ≤
      (hardStep FX X).w X := by
  apply (hardStep_move_mass_le_inv_nq FY Y h.properY v a
    (by simpa only [h.Y_root] using h.colours_ne)).trans
  apply le_trans _ (hardStep_holding_mass FX X)
  apply one_div_le_one_div_of_le (by positivity)
  have hn : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast Fintype.card_pos (α := V)
  nlinarith [show 0 ≤ (Fintype.card C : ℝ) by positivity]

def rootColourHoldPartial [Nonempty V] [Nonempty C]
    (FX FY : HardListInstance V C) (X Y : V → C) (v : V) :
    PartialCoupling (hardStep FX X) (hardStep FY Y) :=
  let SY := flipConfiguration Y (flipSet FY.graph Y v (X v)) (Y v) (X v)
  (hardCommonOffRootPartial FX FY X Y v).matchPointAtMost X SY
    ((hardStep FY Y).w SY) ((hardStep FY Y).nonneg SY)

/-- A root-to-holding allocation uses the entire true root-move mass,
with no residual-capacity hypothesis. -/
theorem rootColourHoldPartial_full [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) (U Z : V → C) :
    let SY := flipConfiguration Y (flipSet FY.graph Y v (X v)) (Y v) (X v)
    (rootColourHoldPartial FX FY X Y v).w U Z =
      (hardCommonOffRootPartial FX FY X Y v).w U Z +
        if U = X ∧ Z = SY then (hardStep FY Y).w SY else 0 := by
  dsimp only [rootColourHoldPartial]
  apply PartialCoupling.matchPointAtMost_full
  · have hr : (hardCommonOffRootPartial FX FY X Y v).leftResidual X =
        (hardStep FX X).w X := by
      simp only [PartialCoupling.leftResidual, hardCommonOffRootPartial,
          commonOffRootPartial_holding_row, Finset.sum_const_zero, sub_zero]
    rw [hr, h.X_root]
    exact root_colour_holding_capacity h
  · rw [h.X_root, regular_root_common_rightResidual h h.colours_ne]

/-- The one-neighbour root/piece allocation has enough genuine component
mass on the opposite side. -/
theorem root_colour_single_capacity [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v u : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b)
    (hneigh : rootNeighbours FY Y v a = {u})
    (hv : v ∉ flipSet FX.graph X u b) :
    (hardStep FY Y).w (flipConfiguration Y (flipSet FY.graph Y v a) (Y v) a) ≤
      (hardStep FX X).w (flipConfiguration X (flipSet FX.graph X u b) (X u) b) := by
  have hu : u ∈ rootNeighbours FY Y v a := by rw [hneigh]; simp only [Finset.mem_singleton]
  have hXu : X u = a := (h.agree_off_root u (rootNeighbour_ne_root hu)).trans
    (mem_rootNeighbours.mp hu).2
  by_cases ha : flipAllowed FY (flipSet FY.graph Y v a)
      (flipConfiguration Y (flipSet FY.graph Y v a) (Y v) a)
  · have hb := ((root_colour_single_allowed_iff h hneigh hv).mp ha).2
    rw [hardStep_component_mass FY Y v a (by simpa only [h.Y_root] using h.colours_ne) ha,
      hardStep_component_mass FX X u b (by simpa only [hXu] using h.colours_ne.symm) hb]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mass_antitone flipSet_card_pos
    rw [root_colour_single_piece h hneigh hv]
    exact Finset.card_le_card (Finset.subset_insert _ _)
  · rw [hardStep_blocked_component_mass FY Y h.properY v a ha]
    exact (hardStep FX X).nonneg _

def rootColourPiecePartial [Nonempty V] [Nonempty C]
    (FX FY : HardListInstance V C) (X Y : V → C) (v u : V) :
    PartialCoupling (hardStep FX X) (hardStep FY Y) :=
  let SY := flipConfiguration Y (flipSet FY.graph Y v (X v)) (Y v) (X v)
  let CX := flipConfiguration X (flipSet FX.graph X u (Y v)) (X u) (Y v)
  (hardCommonOffRootPartial FX FY X Y v).matchPointAtMost CX SY
    ((hardStep FY Y).w SY) ((hardStep FY Y).nonneg SY)

theorem rootColourPiecePartial_full [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v u : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b)
    (hneigh : rootNeighbours FY Y v a = {u})
    (hv : v ∉ flipSet FX.graph X u b) (U Z : V → C) :
    let SY := flipConfiguration Y (flipSet FY.graph Y v (X v)) (Y v) (X v)
    let CX := flipConfiguration X (flipSet FX.graph X u (Y v)) (X u) (Y v)
    (rootColourPiecePartial FX FY X Y v u).w U Z =
      (hardCommonOffRootPartial FX FY X Y v).w U Z +
        if U = CX ∧ Z = SY then (hardStep FY Y).w SY else 0 := by
  dsimp only [rootColourPiecePartial]
  apply PartialCoupling.matchPointAtMost_full
  · rw [h.Y_root, h.X_root, regular_piece_common_leftResidual h u
      (by rw [hneigh]; simp only [Finset.mem_singleton])]
    simpa only [h.Y_root] using root_colour_single_capacity h hneigh hv
  · rw [h.X_root, regular_root_common_rightResidual h h.colours_ne]

def rootColourPartial [Nonempty V] [Nonempty C]
    (FX FY : HardListInstance V C) (X Y : V → C) (v : V) :
    PartialCoupling (hardStep FX X) (hardStep FY Y) :=
  let SY := flipConfiguration Y (flipSet FY.graph Y v (X v)) (Y v) (X v)
  (hardCommonOffRootPartial FX FY X Y v).matchPointAtMost
    (rootColourPartner FX FY X Y v) SY ((hardStep FY Y).w SY) ((hardStep FY Y).nonneg SY)

/-- The actual prescribed root-colour rule chooses coalescence in the
one-neighbour off-root case and holding in every other case. -/
theorem rootColourPartial_full [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) (U Z : V → C) :
    let SY := flipConfiguration Y (flipSet FY.graph Y v (X v)) (Y v) (X v)
    (rootColourPartial FX FY X Y v).w U Z =
      (hardCommonOffRootPartial FX FY X Y v).w U Z +
        if U = rootColourPartner FX FY X Y v ∧ Z = SY
          then (hardStep FY Y).w SY else 0 := by
  by_cases hp : rootColourCanPair FX FY X Y v
  · have hs := hp.choose_spec
    have hn : rootNeighbours FY Y v a = {hp.choose} := by
      simpa only [h.X_root] using hs.1
    have hv : v ∉ flipSet FX.graph X hp.choose b := by
      simpa only [h.Y_root] using hs.2
    simpa only [rootColourPartial, rootColourPartner, dif_pos hp, rootColourPiecePartial]
      using rootColourPiecePartial_full h hn hv U Z
  · simpa only [rootColourPartial, rootColourPartner, dif_neg hp, rootColourHoldPartial]
      using rootColourHoldPartial_full h U Z

end
end ZeroFreeness.Appendix.CV

end

/-! ### Transplanted module `ZeroFreeness.Coupling.CV.Canonical` (`ZeroFreeness/Coupling/CV/Canonical.lean`) -/

section

/-! Canonical first-incidence matching for the CV construction. A repeated
component is allocated only at its first incidence, and its entire residual
capacity remains there. This differs from uniform incidence splitting. -/
namespace ZeroFreeness.Appendix.CV.CanonicalMatching
open PottsCI PottsCI.FinDist
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {I A B : Type*} [Fintype I]
variable [DecidableEq A] [DecidableEq B]

def index (i : I) : ℕ := (Fintype.equivFin I i).val

lemma index_injective : Function.Injective (index (I := I)) :=
  Fin.val_injective.comp (Fintype.equivFin I).injective

/-- The first incidence carrying this component output. -/
def IsFirst (f : I → A) (i : I) : Prop := ∀ j, f j = f i → index i ≤ index j

lemma first_unique (f : I → A) {i j : I} (hi : IsFirst f i) (hj : IsFirst f j)
    (he : f i = f j) : i = j :=
  index_injective (le_antisymm (hi j he.symm) (hj i he))

lemma first_exists (f : I → A) (a : A) (ha : ∃ i, f i = a) :
    ∃ i, f i = a ∧ IsFirst f i := by
  classical
  let s := Finset.univ.filter fun i => f i = a
  have hs : s.Nonempty := by obtain ⟨i, hi⟩ := ha; exact ⟨i, by simp only [Finset.mem_filter,
      Finset.mem_univ, hi, and_self, s]⟩
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image s index hs
  have hia : f i = a := (Finset.mem_filter.mp hi).2
  refine ⟨i, hia, ?_⟩
  intro j hj
  exact hmin j (by simp only [Finset.mem_filter, Finset.mem_univ, hj, hia, and_self, s])

def share (f : I → A) (r : A → ℝ) (i : I) : ℝ := if IsFirst f i then r (f i) else 0

def atIncidence (f : I → A) (g : I → B) (r : A → ℝ) (s : B → ℝ) (i : I) : ℝ :=
  min (share f r i) (share g s i)

def matrix (f : I → A) (g : I → B) (r : A → ℝ) (s : B → ℝ) (a : A) (b : B) : ℝ :=
  ∑ i, if f i = a ∧ g i = b then atIncidence f g r s i else 0

lemma share_nonneg (f : I → A) (r : A → ℝ) (hr : ∀ a, 0 ≤ r a) (i : I) :
    0 ≤ share f r i := by
  unfold share
  split
  · exact hr _
  · rfl

lemma atIncidence_nonneg (f : I → A) (g : I → B) (r : A → ℝ) (s : B → ℝ)
    (hr : ∀ a, 0 ≤ r a) (hs : ∀ b, 0 ≤ s b) (i : I) :
    0 ≤ atIncidence f g r s i :=
  le_min (share_nonneg f r hr i) (share_nonneg g s hs i)

lemma matrix_nonneg (f : I → A) (g : I → B) (r : A → ℝ) (s : B → ℝ)
    (hr : ∀ a, 0 ≤ r a) (hs : ∀ b, 0 ≤ s b) (a : A) (b : B) :
    0 ≤ matrix f g r s a b := by
  apply Finset.sum_nonneg
  intro i _
  split_ifs
  · exact atIncidence_nonneg f g r s hr hs i
  · exact le_rfl

lemma matrix_row [Fintype B] (f : I → A) (g : I → B) (r : A → ℝ) (s : B → ℝ) (a : A) :
    (∑ b, matrix f g r s a b) = ∑ i, if f i = a then atIncidence f g r s i else 0 := by
  unfold matrix
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : f i = a <;> simp only [h, true_and, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      false_and, Finset.sum_const_zero]

lemma matrix_col [Fintype A] (f : I → A) (g : I → B) (r : A → ℝ) (s : B → ℝ) (b : B) :
    (∑ a, matrix f g r s a b) = ∑ i, if g i = b then atIncidence f g r s i else 0 := by
  unfold matrix
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : g i = b <;> simp only [h, and_true, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      and_false, Finset.sum_const_zero]

lemma sum_share_fibre (f : I → A) (r : A → ℝ) (a : A) :
    (∑ i, if f i = a then share f r i else 0) = if ∃ i, f i = a then r a else 0 := by
  by_cases ha : ∃ i, f i = a
  · obtain ⟨i, hi, hfirst⟩ := first_exists f a ha
    rw [if_pos ha, Finset.sum_eq_single i]
    · simp only [hi, ↓reduceIte, share, hfirst]
    · intro j _ hji
      by_cases hj : f j = a
      · have hnot : ¬ IsFirst f j := fun h => hji (first_unique f h hfirst (hj.trans hi.symm))
        simp only [hj, ↓reduceIte, share, hnot]
      · simp only [hj, ↓reduceIte]
    · simp only [Finset.mem_univ, not_true_eq_false, ite_eq_right_iff, IsEmpty.forall_iff]
  · have hnone (i : I) : f i ≠ a := fun h => ha ⟨i, h⟩
    simp only [hnone, ↓reduceIte, Finset.sum_const_zero, exists_false]

lemma sum_share_fibre_le (f : I → A) (r : A → ℝ) (hr : ∀ a, 0 ≤ r a) (a : A) :
    (∑ i, if f i = a then share f r i else 0) ≤ r a := by
  rw [sum_share_fibre]
  split
  · rfl
  · exact hr a

lemma matrix_row_le [Fintype B] (f : I → A) (g : I → B) (r : A → ℝ) (s : B → ℝ)
    (hr : ∀ a, 0 ≤ r a) (a : A) : (∑ b, matrix f g r s a b) ≤ r a := by
  rw [matrix_row]
  calc
    (∑ i, if f i = a then atIncidence f g r s i else 0) ≤
        ∑ i, if f i = a then share f r i else 0 := by
      apply Finset.sum_le_sum
      intro i _
      split_ifs
      · exact min_le_left _ _
      · exact le_rfl
    _ ≤ r a := sum_share_fibre_le f r hr a

lemma matrix_col_le [Fintype A] (f : I → A) (g : I → B) (r : A → ℝ) (s : B → ℝ)
    (hs : ∀ b, 0 ≤ s b) (b : B) : (∑ a, matrix f g r s a b) ≤ s b := by
  rw [matrix_col]
  calc
    (∑ i, if g i = b then atIncidence f g r s i else 0) ≤
        ∑ i, if g i = b then share g s i else 0 := by
      apply Finset.sum_le_sum
      intro i _
      split_ifs
      · exact min_le_right _ _
      · exact le_rfl
    _ ≤ s b := sum_share_fibre_le g s hs b

/-- A matrix entry may collect several incidences. Its cost is exactly the
sum of the costs of those incidences, so repeated component pairs are safe. -/
lemma matrix_weighted_sum [Fintype A] [Fintype B]
    (f : I → A) (g : I → B) (r : A → ℝ) (s : B → ℝ) (d : A → B → ℝ) :
    (∑ a, ∑ b, matrix f g r s a b * d a b) =
      ∑ i, atIncidence f g r s i * d (f i) (g i) := by
  simp_rw [matrix, Finset.sum_mul, ite_mul, zero_mul]
  conv_lhs =>
    arg 2
    ext a
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp only [ite_and]
  simp only [Finset.sum_ite_irrel, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      Finset.sum_const_zero]

lemma sum_share [Fintype A] (f : I → A) (hf : Function.Surjective f) (r : A → ℝ) :
    (∑ i, share f r i) = ∑ a, r a := by
  calc
    (∑ i, share f r i) = ∑ i, ∑ a,
        if f i = a then share f r i else 0 := by simp only [Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte]
    _ = ∑ a, ∑ i, if f i = a then share f r i else 0 := Finset.sum_comm
    _ = ∑ a, r a := by
      apply Finset.sum_congr rfl
      intro a _
      rw [sum_share_fibre, if_pos (hf a)]

lemma sum_weighted_share [Fintype A] (f : I → A) (hf : Function.Surjective f)
    (r w : A → ℝ) : (∑ i, w (f i) * share f r i) = ∑ a, w a * r a := by
  have h := sum_share f hf (fun a => w a * r a)
  simpa only [share, mul_ite, mul_zero] using h

/-- Exactly the canonical residual terms of the CV record, including one
copy of each distinct component and one saving per same-incidence match. -/
theorem charge_as_incidence_sum [Fintype A] [Fintype B] (f : I → A) (g : I → B)
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (r aSize : A → ℝ) (s bSize : B → ℝ) :
    (∑ a, aSize a * r a) + (∑ b, bSize b * s b) -
        (∑ i, atIncidence f g r s i) =
      ∑ i, (aSize (f i) * share f r i + bSize (g i) * share g s i -
        atIncidence f g r s i) := by
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
    sum_weighted_share f hf, sum_weighted_share g hg]

end
end ZeroFreeness.Appendix.CV.CanonicalMatching

end

/-! ### Transplanted module `ZeroFreeness.Coupling.Vigoda.HardRegularAllocation` (`ZeroFreeness/Coupling/Vigoda/HardRegularAllocation.lean`) -/

section

/-! Concrete regular-colour plans: full root matches followed by incidence
matching on the exact residual transition capacities. -/
namespace ZeroFreeness
open PottsCI PottsCI.Vigoda PottsCI.FinDist
open RootComponentGeometry
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]
local instance regularAllocationFunctionDecEq : DecidableEq (V → C) := Classical.decEq _

def regularIncidenceLeft (FX : HardListInstance V C) (X Y : V → C) (v : V) (c : C)
    (i : RootIncidence FX X v c) : V → C :=
  flipConfiguration X (flipSet FX.graph X i.val (Y v)) (X i.val) (Y v)

def regularIncidenceRight (FX FY : HardListInstance V C) (X Y : V → C) (v : V) (c : C)
    (i : RootIncidence FX X v c) : V → C :=
  flipConfiguration Y (flipSet FY.graph Y i.val (X v)) (Y i.val) (X v)

lemma regularIncidenceLeft_mem {FX FY : HardListInstance V C} {X Y : V → C}
    {v : V} {a b c : C} (h : RootLocalPair FX FY X Y v a b)
    (i : RootIncidence FX X v c) :
    regularIncidenceLeft FX X Y v c i ∈ regularMoveRows FX X v b c := by
  apply (mem_regularMoveRows FX X v b c _).mpr
  right
  refine ⟨i.val, i.property, ?_⟩
  simp only [regularIncidenceLeft, h.Y_root]

lemma regularIncidenceRight_mem {FX FY : HardListInstance V C} {X Y : V → C}
    {v : V} {a b c : C} (h : RootLocalPair FX FY X Y v a b)
    (hca : c ≠ a) (hcb : c ≠ b) (i : RootIncidence FX X v c) :
    regularIncidenceRight FX FY X Y v c i ∈ regularMoveRows FY Y v a c := by
  apply (mem_regularMoveRows FY Y v a c _).mpr
  right
  refine ⟨i.val, (h.rootNeighbours_eq hca hcb) ▸ i.property, ?_⟩
  simp only [regularIncidenceRight, h.X_root]

/-- The actual two incidence moves share the physical neighbour, and
therefore save at least one over the two separate component-size charges. -/
theorem regularIncidence_ham_drift_le
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (i : RootIncidence FX X v c) :
    ham (regularIncidenceLeft FX X Y v c i) (regularIncidenceRight FX FY X Y v c i) - 1 ≤
      ((flipSet FX.graph X i.val (Y v)).card : ℝ) +
        (flipSet FY.graph Y i.val (X v)).card - 1 := by
  apply intersecting_moves_ham_drift_le h.agree_off_root
    (fun w hw => flipConfiguration_of_not_mem hw)
    (fun w hw => flipConfiguration_of_not_mem hw)
  exact ⟨i.val, Finset.mem_inter.mpr ⟨self_mem_flipSet, self_mem_flipSet⟩⟩

end
end ZeroFreeness

end

/-! ### Transplanted module `ZeroFreeness.Coupling.Foundations.PartialCombining` (`ZeroFreeness/Coupling/Foundations/PartialCombining.lean`) -/

section

/-! Combine finite partial-coupling increments on disjoint row/column blocks. -/
namespace ZeroFreeness.PartialCoupling
open PottsCI
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
variable {S T K : Type*} [Fintype S] [Fintype T] [Fintype K]
variable {mu : FinDist S} {nu : FinDist T}

def combineDisjoint (base : PartialCoupling mu nu) (plans : K → PartialCoupling mu nu)
    (rows : K → Finset S) (cols : K → Finset T)
    (hge : ∀ k x y, base.w x y ≤ (plans k).w x y)
    (hrow : ∀ k x y, x ∉ rows k → (plans k).w x y = base.w x y)
    (hcol : ∀ k x y, y ∉ cols k → (plans k).w x y = base.w x y)
    (hrows : ∀ k l, k ≠ l → Disjoint (rows k) (rows l))
    (hcols : ∀ k l, k ≠ l → Disjoint (cols k) (cols l)) : PartialCoupling mu nu where
  w x y := base.w x y + ∑ k, ((plans k).w x y - base.w x y)
  nonneg x y := add_nonneg (base.nonneg x y)
    (Finset.sum_nonneg fun k _ => sub_nonneg.mpr (hge k x y))
  row_le x := by
    by_cases hex : ∃ k, x ∈ rows k
    · obtain ⟨k, hk⟩ := hex
      have heq (y : T) : base.w x y + ∑ l, ((plans l).w x y - base.w x y) = (plans k).w x y := by
        rw [Finset.sum_eq_single k]
        · ring
        · intro l _ hl
          have hxl : x ∉ rows l := fun hxl =>
            (Finset.disjoint_left.mp (hrows k l hl.symm)) hk hxl
          rw [hrow l x y hxl, sub_self]
        · simp only [Finset.mem_univ, not_true_eq_false, IsEmpty.forall_iff]
      simp_rw [heq]
      exact (plans k).row_le x
    · have heq (y : T) : base.w x y + ∑ k, ((plans k).w x y - base.w x y) = base.w x y := by
        have hz (k : K) : (plans k).w x y - base.w x y = 0 := by
          rw [hrow k x y (fun hx => hex ⟨k, hx⟩), sub_self]
        simp only [hz, Finset.sum_const_zero, add_zero]
      simp_rw [heq]
      exact base.row_le x
  col_le y := by
    by_cases hex : ∃ k, y ∈ cols k
    · obtain ⟨k, hk⟩ := hex
      have heq (x : S) : base.w x y + ∑ l, ((plans l).w x y - base.w x y) = (plans k).w x y := by
        rw [Finset.sum_eq_single k]
        · ring
        · intro l _ hl
          have hyl : y ∉ cols l := fun hyl =>
            (Finset.disjoint_left.mp (hcols k l hl.symm)) hk hyl
          rw [hcol l x y hyl, sub_self]
        · simp only [Finset.mem_univ, not_true_eq_false, IsEmpty.forall_iff]
      simp_rw [heq]
      exact (plans k).col_le y
    · have heq (x : S) : base.w x y + ∑ k, ((plans k).w x y - base.w x y) = base.w x y := by
        have hz (k : K) : (plans k).w x y - base.w x y = 0 := by
          rw [hcol k x y (fun hy => hex ⟨k, hy⟩), sub_self]
        simp only [hz, Finset.sum_const_zero, add_zero]
      simp_rw [heq]
      exact base.col_le y

end
end ZeroFreeness.PartialCoupling

end

/-! ### Transplanted module `ZeroFreeness.Coupling.Vigoda.RegularColourCharge` (`ZeroFreeness/Coupling/Vigoda/RegularColourCharge.lean`) -/

section

/-! Actual regular-colour charges from root-local graph components. -/
namespace ZeroFreeness.RegularColourCharge

open Finset PottsCI PottsCI.Vigoda RootComponentGeometry VigodaArithmetic
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

variable {V C : Type*} [Fintype V] [Fintype C]

def selectedRepresentative (F : HardListInstance V C) (X : V → C) (v : V) (c : C) : V :=
  if h : (rootNeighbours F X v c).Nonempty then
    Classical.choose ((rootNeighbours F X v c).exists_max_image
      (fun u => (offRootComponent F X v (X v) c u).card) h)
  else v

omit [Fintype C] in
lemma selectedRepresentative_mem (F : HardListInstance V C) (X : V → C) (v : V) (c : C)
    (hN : (rootNeighbours F X v c).Nonempty) :
    selectedRepresentative F X v c ∈ rootNeighbours F X v c := by
  simp only [selectedRepresentative, dif_pos hN]
  exact (Classical.choose_spec ((rootNeighbours F X v c).exists_max_image
    (fun u => (offRootComponent F X v (X v) c u).card) hN)).1

end
end ZeroFreeness.RegularColourCharge

end

/-! ### Transplanted module `ZeroFreeness.Coupling.Vigoda.HardGlobalRegular` (`ZeroFreeness/Coupling/Vigoda/HardGlobalRegular.lean`) -/

section

/-! A single global partial coupling containing all regular-colour plans.
Disjointness is proved for actual output rows and columns, so the finite sum
of increments respects both hard-kernel marginals.
-/
namespace ZeroFreeness
open PottsCI PottsCI.Vigoda PottsCI.FinDist
open RootComponentGeometry RegularColourCharge
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]
local instance globalRegularFunctionDecEq : DecidableEq (V → C) := Classical.decEq _

abbrev RegularColour (a b : C) := {c : C // c ≠ a ∧ c ≠ b}

end
end ZeroFreeness

end

/-! ### Transplanted module `ZeroFreeness.Coupling.Vigoda.HardGlobalCost` (`ZeroFreeness/Coupling/Vigoda/HardGlobalCost.lean`) -/

section

/-!
# Global cost accounting for the actual hard coupling

The completion charge includes the exact cost of the matched mass and
separate move-size charges on the two unmatched marginals. This charge is
affine in the partial matching matrix, so all local savings survive a
simultaneous global assembly and residual completion.
-/

namespace ZeroFreeness

open PottsCI PottsCI.FinDist PottsCI.Vigoda
open RootComponentGeometry RegularColourCharge
open scoped BigOperators
attribute [local instance] Classical.propDecidable

noncomputable section

namespace PartialCoupling

variable {S T K : Type*} [Fintype S] [Fintype T]
variable {μ : FinDist S} {ν : FinDist T}

/-- Marginal move charges plus the correction for mass already matched. -/
def completionCharge (κ : PartialCoupling μ ν) (d : S → T → ℝ)
    (a : S → ℝ) (b : T → ℝ) : ℝ :=
  (∑ x, μ.w x * a x) + (∑ y, ν.w y * b y) +
    κ.cost (fun x y => d x y - a x - b y)

/-- The charge is exactly matched cost plus the two residual-size sums. -/
theorem completionCharge_eq (κ : PartialCoupling μ ν) (d : S → T → ℝ)
    (a : S → ℝ) (b : T → ℝ) :
    κ.completionCharge d a b = κ.cost d +
      (∑ x, κ.leftResidual x * a x) + (∑ y, κ.rightResidual y * b y) := by
  have hleft : (∑ x, ∑ y, κ.w x y * a x) = ∑ x, (∑ y, κ.w x y) * a x := by
    simp_rw [Finset.sum_mul]
  have hright : (∑ x, ∑ y, κ.w x y * b y) = ∑ y, (∑ x, κ.w x y) * b y := by
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_mul]
  unfold completionCharge cost leftResidual rightResidual
  simp only [mul_sub, sub_mul, Finset.sum_sub_distrib]
  rw [hleft, hright]
  ring

/-- Product completion preserves every saving recorded in the charge. -/
theorem complete_cost_le_completionCharge (κ : PartialCoupling μ ν)
    (d : S → T → ℝ) (a : S → ℝ) (b : T → ℝ)
    (hd : ∀ x y, d x y ≤ a x + b y) :
    κ.complete.cost d ≤ κ.completionCharge d a b := by
  rw [completionCharge_eq]
  exact κ.complete_cost_le_separable d a b hd

/-- Cost is affine under any specified matrix increment. -/
theorem cost_eq_add_of_w_eq (κ κ' : PartialCoupling μ ν) (M : S → T → ℝ)
    (hw : ∀ x y, κ'.w x y = κ.w x y + M x y) (d : S → T → ℝ) :
    κ'.cost d = κ.cost d + ∑ x, ∑ y, M x y * d x y := by
  simp only [cost, hw, add_mul, Finset.sum_add_distrib]

/-- Adding one point has the exact signed gain dictated by that pair. -/
theorem charge_eq_add_point (κ κ' : PartialCoupling μ ν) (x : S) (y : T) (p : ℝ)
    (hw : ∀ u v, κ'.w u v = κ.w u v + if u = x ∧ v = y then p else 0)
    (d : S → T → ℝ) (a : S → ℝ) (b : T → ℝ) :
    κ'.completionCharge d a b = κ.completionCharge d a b + p * (d x y - a x - b y) := by
  unfold completionCharge
  rw [cost_eq_add_of_w_eq κ κ' _ hw]
  simp only [ite_mul, zero_mul, ite_and]
  simp only [Finset.sum_ite_irrel, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Finset.sum_const_zero]
  ring

/-- Any finite assembly of increments has exactly the sum of the local
charge increments. The existence and capacities of the assembled plan are
already part of its `PartialCoupling` type. -/
theorem charge_sum_increments [Fintype K]
    (base total : PartialCoupling μ ν) (plans : K → PartialCoupling μ ν)
    (hw : ∀ x y, total.w x y = base.w x y + ∑ k, ((plans k).w x y - base.w x y))
    (d : S → T → ℝ) (a : S → ℝ) (b : T → ℝ) :
    total.completionCharge d a b = base.completionCharge d a b +
      ∑ k, ((plans k).completionCharge d a b - base.completionCharge d a b) := by
  have hcost : total.cost (fun x y => d x y - a x - b y) =
      base.cost (fun x y => d x y - a x - b y) +
      ∑ k, ((plans k).cost (fun x y => d x y - a x - b y) -
        base.cost (fun x y => d x y - a x - b y)) := by
    rw [cost_eq_add_of_w_eq base total _ hw]
    congr 1
    simp only [Finset.sum_mul]
    conv_lhs =>
      arg 2
      ext x
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    simp only [sub_mul, Finset.sum_sub_distrib, cost]
  unfold completionCharge
  rw [hcost, ← add_assoc]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- A local matrix change can be accounted for using only its affected
rows and columns. Unchanged residuals outside these sets cancel exactly. -/
theorem charge_localize (base κ : PartialCoupling μ ν)
    (rows : Finset S) (cols : Finset T) (d : S → T → ℝ)
    (a : S → ℝ) (b : T → ℝ)
    (hl : ∀ x, x ∉ rows → κ.leftResidual x = base.leftResidual x)
    (hr : ∀ y, y ∉ cols → κ.rightResidual y = base.rightResidual y) :
    κ.completionCharge d a b - base.completionCharge d a b +
      ((∑ x ∈ rows, base.leftResidual x * a x) +
        ∑ y ∈ cols, base.rightResidual y * b y) =
      κ.cost d - base.cost d + (∑ x ∈ rows, κ.leftResidual x * a x) +
        ∑ y ∈ cols, κ.rightResidual y * b y := by
  have hleft : (∑ x, κ.leftResidual x * a x) - (∑ x, base.leftResidual x * a x) =
      (∑ x ∈ rows, κ.leftResidual x * a x) - ∑ x ∈ rows, base.leftResidual x * a x := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    symm
    apply Finset.sum_subset (Finset.subset_univ rows)
    intro x _ hx
    rw [hl x hx, sub_self]
  have hright : (∑ y, κ.rightResidual y * b y) - (∑ y, base.rightResidual y * b y) =
      (∑ y ∈ cols, κ.rightResidual y * b y) - ∑ y ∈ cols, base.rightResidual y * b y := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    symm
    apply Finset.sum_subset (Finset.subset_univ cols)
    intro y _ hy
    rw [hr y hy, sub_self]
  rw [completionCharge_eq, completionCharge_eq]
  linarith

end PartialCoupling

section Hamming

variable {V C : Type*} [Fintype V] [Fintype C]
local instance hardGlobalCostConfigDecEq : DecidableEq (V → C) := Classical.decEq _

/-- Signed one-step drift cost. -/
def hamDrift (U Z : V → C) : ℝ := ham U Z - 1

/-- The exact correction to separate move-size charges. -/
def hamDefect (X Y U Z : V → C) : ℝ := ham U Z - 1 - ham X U - ham Y Z

/-- The global completion charge of a partial matching of two hard rows. -/
def hamCompletionCharge {μ ν : FinDist (V → C)} (κ : PartialCoupling μ ν)
    (X Y : V → C) : ℝ :=
  κ.completionCharge hamDrift (ham X) (ham Y)

omit [Fintype C] in
/-- A root-local pair starts at Hamming distance exactly one. -/
theorem rootLocal_ham_one {FX FY : HardListInstance V C} {X Y : V → C}
    {v : V} {a b : C} (h : RootLocalPair FX FY X Y v a b) : ham X Y = 1 := by
  have heq : (Finset.univ.filter fun w => X w ≠ Y w) = {v} := by
    ext w
    by_cases hw : w = v
    · subst w
      simp only [ne_eq, Finset.mem_filter, Finset.mem_univ, h.X_root, h.Y_root, h.colours_ne,
          not_false_eq_true, and_self, Finset.mem_singleton]
    · simp only [ne_eq, Finset.mem_filter, Finset.mem_univ, h.agree_off_root w hw,
        not_true_eq_false, and_false, Finset.mem_singleton, hw]
  simp only [ham, hamCard, ne_eq, heq, Finset.card_singleton, Nat.cast_one]

omit [Fintype C] in
/-- Separate actual move sizes dominate every possible pair's Hamming drift. -/
theorem hamDrift_le_moves {X Y : V → C} (hXY : ham X Y = 1) (U Z : V → C) :
    hamDrift U Z ≤ ham X U + ham Y Z := by
  have h1 := ham_triangle U X Z
  have h2 := ham_triangle X Y Z
  rw [ham_comm U X] at h1
  rw [hXY] at h2
  unfold hamDrift
  linarith

/-- Averaging signed drift agrees exactly with subtracting one from cost. -/
theorem coupling_hamDrift_cost {μ ν : FinDist (V → C)} (γ : Coupling μ ν) :
    γ.cost hamDrift = γ.cost ham - 1 := by
  unfold Coupling.cost hamDrift
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib, γ.sum_row, μ.sum_one]

end Hamming

end

end ZeroFreeness

end

/-! ### Transplanted module `ZeroFreeness.Coupling.CV.CanonicalCoupling` (`ZeroFreeness/Coupling/CV/CanonicalCoupling.lean`) -/

section

/-! Canonical residual matching on the actual CV root-matched rows. Each
repeated component contributes its full residual at its first incidence;
completion preserves the resulting Hamming savings. -/
namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda PottsCI.FinDist RootComponentGeometry
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false

namespace CanonicalMatching
variable {I S T : Type*} [Fintype I] [Fintype S] [Fintype T]
variable {mu : FinDist S} {nu : FinDist T}

/-- Add canonical matches in the exact unused capacities of an existing plan. -/
def extend (κ : PartialCoupling mu nu) (f : I → S) (g : I → T) : PartialCoupling mu nu where
  w x y := κ.w x y + matrix f g κ.leftResidual κ.rightResidual x y
  nonneg x y := add_nonneg (κ.nonneg x y)
    (matrix_nonneg f g _ _ κ.leftResidual_nonneg κ.rightResidual_nonneg x y)
  row_le x := by
    rw [Finset.sum_add_distrib]
    have h := matrix_row_le f g κ.leftResidual κ.rightResidual κ.leftResidual_nonneg x
    change (∑ y, matrix f g κ.leftResidual κ.rightResidual x y) ≤ mu.w x - ∑ y, κ.w x y at h
    linarith
  col_le y := by
    rw [Finset.sum_add_distrib]
    have h := matrix_col_le f g κ.leftResidual κ.rightResidual κ.rightResidual_nonneg y
    change (∑ x, matrix f g κ.leftResidual κ.rightResidual x y) ≤ nu.w y - ∑ x, κ.w x y at h
    linarith

lemma extend_cost (κ : PartialCoupling mu nu) (f : I → S) (g : I → T) (d : S → T → ℝ) :
    (extend κ f g).cost d = κ.cost d +
      ∑ i, atIncidence f g κ.leftResidual κ.rightResidual i * d (f i) (g i) := by
  simp only [PartialCoupling.cost, extend, add_mul, Finset.sum_add_distrib]
  rw [matrix_weighted_sum]

end CanonicalMatching

variable {V C : Type*} [Fintype V] [Fintype C]
local instance cvCanonicalColouringDecidableEq : DecidableEq (V → C) := Classical.decEq _

/-- The CV residual rule following the two full regular root matches. -/
def canonicalRegularPartial [Nonempty V] [Nonempty C]
    (FX FY : HardListInstance V C) (X Y : V → C) (v : V) (c : C) (u w : V) :
    PartialCoupling (hardStep FX X) (hardStep FY Y) :=
  CanonicalMatching.extend (regularRootPartial FX FY X Y v c u w)
    (regularIncidenceLeft FX X Y v c) (regularIncidenceRight FX FY X Y v c)

end
end ZeroFreeness.Appendix.CV

end

/-! ### Transplanted module `ZeroFreeness.Coupling.CV.GlobalChoice` (`ZeroFreeness/Coupling/CV/GlobalChoice.lean`) -/

section

/-! Legal root-to-piece selectors for global CV coupling. These data contain
only graph-neighbour memberships, never a contraction or cost hypothesis. -/
namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda RootComponentGeometry
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]

structure GlobalChoice {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) where
  left : C → V
  right : C → V
  left_mem : ∀ c, (rootNeighbours FX X v c).Nonempty → left c ∈ rootNeighbours FX X v c
  right_mem : ∀ c, (rootNeighbours FY Y v c).Nonempty → right c ∈ rootNeighbours FY Y v c

/-- Existence of legal selectors is a consequence of finite graph maxima. -/
def defaultGlobalChoice {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) : GlobalChoice h where
  left := RegularColourCharge.selectedRepresentative FX X v
  right := RegularColourCharge.selectedRepresentative FY Y v
  left_mem := RegularColourCharge.selectedRepresentative_mem FX X v
  right_mem := RegularColourCharge.selectedRepresentative_mem FY Y v

end
end ZeroFreeness.Appendix.CV

end

/-! ### Transplanted module `ZeroFreeness.Coupling.CV.RegularSupport` (`ZeroFreeness/Coupling/CV/RegularSupport.lean`) -/

section

/-! Actual row/column support of canonical CV colour plans. -/
namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda PottsCI.FinDist RootComponentGeometry
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]
local instance cvRegularSupportDecEq : DecidableEq (V → C) := Classical.decEq _

lemma canonicalRegularPartial_ge_common [Nonempty V] [Nonempty C]
    (FX FY : HardListInstance V C) (X Y : V → C) (v : V) (c : C) (u w : V)
    (U Z : V → C) :
    (hardCommonOffRootPartial FX FY X Y v).w U Z ≤
      (canonicalRegularPartial FX FY X Y v c u w).w U Z := by
  have hpoint {mu nu : FinDist (V → C)} (k : PartialCoupling mu nu)
      (R S : V → C) (cap : ℝ) (hcap : 0 ≤ cap) :
      k.w U Z ≤ (k.matchPointAtMost R S cap hcap).w U Z := by
    change k.w U Z ≤ k.w U Z + if U = R ∧ Z = S then
      min cap (min (k.leftResidual R) (k.rightResidual S)) else 0
    apply le_add_of_nonneg_right
    split_ifs
    · exact le_min hcap (le_min (k.leftResidual_nonneg R) (k.rightResidual_nonneg S))
    · exact le_rfl
  apply (le_trans (hpoint _ _ _ _ _) (hpoint _ _ _ _ _)).trans
  change (regularRootPartial FX FY X Y v c u w).w U Z ≤
    (regularRootPartial FX FY X Y v c u w).w U Z + _
  apply le_add_of_nonneg_right
  exact CanonicalMatching.matrix_nonneg _ _ _ _
    (PartialCoupling.leftResidual_nonneg _) (PartialCoupling.rightResidual_nonneg _) U Z
  exact (hardStep FY Y).nonneg _

lemma regularRootPartial_eq_common_off_rows [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b)
    (u w : V) (hu : u ∈ rootNeighbours FX X v c) (hw : w ∈ rootNeighbours FY Y v c)
    (U Z : V → C) (hU : U ∉ regularMoveRows FX X v b c) :
    (regularRootPartial FX FY X Y v c u w).w U Z =
      (hardCommonOffRootPartial FX FY X Y v).w U Z := by
  have hr : U ≠ flipConfiguration X (flipSet FX.graph X v c) (X v) c := by
    intro hUeq
    exact hU ((mem_regularMoveRows FX X v b c U).mpr (Or.inl hUeq))
  have hd : U ≠ flipConfiguration X (flipSet FX.graph X w b) (X w) b := by
    intro hUeq
    have hwX : w ∈ rootNeighbours FX X v c := (h.rootNeighbours_eq hca hcb).symm ▸ hw
    exact hU ((mem_regularMoveRows FX X v b c U).mpr (Or.inr ⟨w, hwX, hUeq⟩))
  have heq := regularRootPartial_full h hca hcb u w hu hw U Z
  simpa only [hr, hd, false_and, if_false, add_zero] using heq

lemma regularRootPartial_eq_common_off_cols [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b)
    (u w : V) (hu : u ∈ rootNeighbours FX X v c) (hw : w ∈ rootNeighbours FY Y v c)
    (U Z : V → C) (hZ : Z ∉ regularMoveRows FY Y v a c) :
    (regularRootPartial FX FY X Y v c u w).w U Z =
      (hardCommonOffRootPartial FX FY X Y v).w U Z := by
  have hr : Z ≠ flipConfiguration Y (flipSet FY.graph Y v c) (Y v) c := by
    intro hZeq
    exact hZ ((mem_regularMoveRows FY Y v a c Z).mpr (Or.inl hZeq))
  have hc : Z ≠ flipConfiguration Y (flipSet FY.graph Y u a) (Y u) a := by
    intro hZeq
    have huY : u ∈ rootNeighbours FY Y v c := (h.rootNeighbours_eq hca hcb) ▸ hu
    exact hZ ((mem_regularMoveRows FY Y v a c Z).mpr (Or.inr ⟨u, huY, hZeq⟩))
  have heq := regularRootPartial_full h hca hcb u w hu hw U Z
  simpa only [hr, hc, and_false, if_false, add_zero] using heq

lemma canonicalRegularPartial_eq_common_off_rows [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b)
    (u w : V) (hu : u ∈ rootNeighbours FX X v c) (hw : w ∈ rootNeighbours FY Y v c)
    (U Z : V → C) (hU : U ∉ regularMoveRows FX X v b c) :
    (canonicalRegularPartial FX FY X Y v c u w).w U Z =
      (hardCommonOffRootPartial FX FY X Y v).w U Z := by
  change (regularRootPartial FX FY X Y v c u w).w U Z + _ = _
  rw [regularRootPartial_eq_common_off_rows h hca hcb u w hu hw U Z hU]
  apply add_eq_left.mpr
  apply Finset.sum_eq_zero
  intro i _
  apply if_neg
  rintro ⟨heq, _⟩
  exact hU (heq ▸ regularIncidenceLeft_mem h i)

lemma canonicalRegularPartial_eq_common_off_cols [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b)
    (u w : V) (hu : u ∈ rootNeighbours FX X v c) (hw : w ∈ rootNeighbours FY Y v c)
    (U Z : V → C) (hZ : Z ∉ regularMoveRows FY Y v a c) :
    (canonicalRegularPartial FX FY X Y v c u w).w U Z =
      (hardCommonOffRootPartial FX FY X Y v).w U Z := by
  change (regularRootPartial FX FY X Y v c u w).w U Z + _ = _
  rw [regularRootPartial_eq_common_off_cols h hca hcb u w hu hw U Z hZ]
  apply add_eq_left.mpr
  apply Finset.sum_eq_zero
  intro i _
  apply if_neg
  rintro ⟨_, heq⟩
  exact hZ (heq ▸ regularIncidenceRight_mem h hca hcb i)

end
end ZeroFreeness.Appendix.CV

end

/-! ### Transplanted module `ZeroFreeness.Coupling.CV.GlobalRegular` (`ZeroFreeness/Coupling/CV/GlobalRegular.lean`) -/

section

/-! A single global partial coupling containing all regular-colour plans.
Disjointness is proved for actual output rows and columns, so the finite sum
of increments respects both hard-kernel marginals.
-/
namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda PottsCI.FinDist
open RootComponentGeometry
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]
local instance cvGlobalRegularFunctionDecEq : DecidableEq (V → C) := Classical.decEq _

/-- The empty-neighbour colour group matches the two true root recolourings. -/
def singletonRegularPartial [Nonempty V] [Nonempty C]
    (FX FY : HardListInstance V C) (X Y : V → C) (v : V) (c : C) :
    PartialCoupling (hardStep FX X) (hardStep FY Y) :=
  let RX := flipConfiguration X (flipSet FX.graph X v c) (X v) c
  let SY := flipConfiguration Y (flipSet FY.graph Y v c) (Y v) c
  (hardCommonOffRootPartial FX FY X Y v).matchPointAtMost RX SY
    ((hardStep FX X).w RX) ((hardStep FX X).nonneg RX)

/-- A selected regular-colour plan, using any legal actual selectors. -/
def selectedRegularPartial [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) (choice : GlobalChoice h) (c : C) :
    PartialCoupling (hardStep FX X) (hardStep FY Y) :=
  if (rootNeighbours FX X v c).Nonempty then
    canonicalRegularPartial FX FY X Y v c (choice.left c) (choice.right c)
  else singletonRegularPartial FX FY X Y v c

lemma selectedRegularPartial_ge_common [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) (choice : GlobalChoice h) (c : C) (U Z : V → C) :
    (hardCommonOffRootPartial FX FY X Y v).w U Z ≤
      (selectedRegularPartial h choice c).w U Z := by
  unfold selectedRegularPartial
  split_ifs
  · exact canonicalRegularPartial_ge_common _ _ _ _ _ _ _ _ _ _
  · change _ ≤ _ + if _ then _ else _
    apply le_add_of_nonneg_right
    split_ifs
    · exact le_min ((hardStep FX X).nonneg _)
        (le_min (PartialCoupling.leftResidual_nonneg _ _) (PartialCoupling.rightResidual_nonneg _ _))
    · exact le_rfl

lemma selectedRegularPartial_eq_common_off_rows [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (choice : GlobalChoice h) (hca : c ≠ a) (hcb : c ≠ b)
    (U Z : V → C) (hU : U ∉ regularMoveRows FX X v b c) :
    (selectedRegularPartial h choice c).w U Z =
      (hardCommonOffRootPartial FX FY X Y v).w U Z := by
  unfold selectedRegularPartial
  split_ifs with hN
  · have hNY : (rootNeighbours FY Y v c).Nonempty := (h.rootNeighbours_eq hca hcb) ▸ hN
    exact canonicalRegularPartial_eq_common_off_rows h hca hcb _ _
      (choice.left_mem c hN) (choice.right_mem c hNY) U Z hU
  · have hne : U ≠ flipConfiguration X (flipSet FX.graph X v c) (X v) c := by
      intro heq
      exact hU ((mem_regularMoveRows FX X v b c U).mpr (Or.inl heq))
    simp only [singletonRegularPartial, PartialCoupling.matchPointAtMost, PartialCoupling.addPoint,
        hne, false_and, ↓reduceIte, add_zero]

lemma selectedRegularPartial_eq_common_off_cols [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (choice : GlobalChoice h) (hca : c ≠ a) (hcb : c ≠ b)
    (U Z : V → C) (hZ : Z ∉ regularMoveRows FY Y v a c) :
    (selectedRegularPartial h choice c).w U Z =
      (hardCommonOffRootPartial FX FY X Y v).w U Z := by
  unfold selectedRegularPartial
  split_ifs with hN
  · have hNY : (rootNeighbours FY Y v c).Nonempty := (h.rootNeighbours_eq hca hcb) ▸ hN
    exact canonicalRegularPartial_eq_common_off_cols h hca hcb _ _
      (choice.left_mem c hN) (choice.right_mem c hNY) U Z hZ
  · have hne : Z ≠ flipConfiguration Y (flipSet FY.graph Y v c) (Y v) c := by
      intro heq
      exact hZ ((mem_regularMoveRows FY Y v a c Z).mpr (Or.inl heq))
    simp only [singletonRegularPartial, PartialCoupling.matchPointAtMost, PartialCoupling.addPoint,
        hne, and_false, ↓reduceIte, add_zero]

/-- Simultaneously combine every regular-colour plan with the common move
matching. All capacities follow from actual row/column disjointness. -/
def globalRegularPartial [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) (choice : GlobalChoice h) :
    PartialCoupling (hardStep FX X) (hardStep FY Y) :=
  PartialCoupling.combineDisjoint (hardCommonOffRootPartial FX FY X Y v)
    (fun c : RegularColour a b => selectedRegularPartial h choice c.val)
    (fun c : RegularColour a b => regularMoveRows FX X v b c.val)
    (fun c : RegularColour a b => regularMoveRows FY Y v a c.val)
    (fun c => selectedRegularPartial_ge_common h choice c.val)
    (fun c => selectedRegularPartial_eq_common_off_rows h choice c.property.1 c.property.2)
    (fun c => selectedRegularPartial_eq_common_off_cols h choice c.property.1 c.property.2)
    (fun c d hcd => regularMoveRows_disjoint h c.property.1 c.property.2
      d.property.1 d.property.2 (fun heq => hcd (Subtype.ext heq)))
    (fun c d hcd => regularMoveRows_disjoint h.symm c.property.2 c.property.1
      d.property.2 d.property.1 (fun heq => hcd (Subtype.ext heq)))

lemma globalRegularPartial_w [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) (choice : GlobalChoice h) (U Z : V → C) :
    (globalRegularPartial h choice).w U Z = (hardCommonOffRootPartial FX FY X Y v).w U Z +
      ∑ c : RegularColour a b,
        ((selectedRegularPartial h choice c.val).w U Z -
          (hardCommonOffRootPartial FX FY X Y v).w U Z) := rfl

lemma globalRegularPartial_eq_selected_on_rows [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) (choice : GlobalChoice h) (c : RegularColour a b) (U Z : V → C)
    (hU : U ∈ regularMoveRows FX X v b c.val) :
    (globalRegularPartial h choice).w U Z = (selectedRegularPartial h choice c.val).w U Z := by
  rw [globalRegularPartial_w, Finset.sum_eq_single c]
  · ring
  · intro d _ hdc
    have hne : c.val ≠ d.val := fun hc => hdc (Subtype.ext hc.symm)
    have hUd : U ∉ regularMoveRows FX X v b d.val := fun hd =>
      (Finset.disjoint_left.mp (regularMoveRows_disjoint h c.property.1 c.property.2
        d.property.1 d.property.2 hne)) hU hd
    rw [selectedRegularPartial_eq_common_off_rows h choice d.property.1 d.property.2 U Z hUd, sub_self]
  · simp only [Finset.mem_univ, not_true_eq_false, ne_eq, IsEmpty.forall_iff]

end
end ZeroFreeness.Appendix.CV

end

/-! ### Transplanted module `ZeroFreeness.Coupling.Vigoda.HardRootColourSeparation` (`ZeroFreeness/Coupling/Vigoda/HardRootColourSeparation.lean`) -/

section

/-! Both prescribed root-colour plans and all regular-colour plans fit in
one actual partial coupling. The row/column separation is proved on their
concrete output colourings. -/
namespace ZeroFreeness
open PottsCI PottsCI.Vigoda PottsCI.FinDist RootComponentGeometry
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
variable {V C : Type*} [Fintype V] [Fintype C]
local instance : DecidableEq (V → C) := Classical.decEq _

def PartialCoupling.transpose {S T : Type*} [Fintype S] [Fintype T]
    {μ : FinDist S} {ν : FinDist T} (κ : PartialCoupling μ ν) : PartialCoupling ν μ where
  w y x := κ.w x y
  nonneg y x := κ.nonneg x y
  row_le := κ.col_le
  col_le := κ.row_le

lemma common_condition_reverse (X Y U Z : V → C) (v : V)
    (hagree : ∀ w, w ≠ v → X w = Y w)
    (hm : U v = X v ∧ U ≠ X ∧ Z = replaceRoot U v (Y v)) :
    Z v = Y v ∧ Z ≠ Y ∧ U = replaceRoot Z v (X v) := by
  have hinv : U = replaceRoot Z v (X v) := by
    rw [hm.2.2, replaceRoot_inverse U v (X v) (Y v) hm.1]
  refine ⟨by rw [hm.2.2, replaceRoot_at_root], ?_, hinv⟩
  intro hZY
  apply hm.2.1
  rw [hinv, hZY]
  exact replaceRoot_eq_of_agree_off_root Y X v (fun w hw => (hagree w hw).symm)

lemma rootColourPartner_not_regular
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b) :
    rootColourPartner FX FY X Y v ∉ regularMoveRows FX X v b c := by
  intro hm
  rcases (mem_regularMoveRows FX X v b c _).mp hm with heq | ⟨w, hw, heq⟩
  · have hr := congrFun heq v
    rw [rootColourPartner_root, flipConfiguration_at_start, h.X_root] at hr
    exact hca hr.symm
  · by_cases hp : rootColourCanPair FX FY X Y v
    · have hu := hp.choose_spec
      have hn : rootNeighbours FY Y v a = {hp.choose} := by simpa only [h.X_root] using hu.1
      have huN : hp.choose ∈ rootNeighbours FY Y v a := hn.symm ▸ Finset.mem_singleton_self _
      have hXu : X hp.choose = a := (h.agree_off_root _ (rootNeighbour_ne_root huN)).trans
        (mem_rootNeighbours.mp huN).2
      have heq' : flipConfiguration X (flipSet FX.graph X hp.choose b) (X hp.choose) b =
          flipConfiguration X (flipSet FX.graph X w b) (X w) b := by
        simpa only [rootColourPartner, dif_pos hp, h.Y_root] using heq
      exact hca (component_move_colour_unique FX.graph X hp.choose w b a c hXu
        (mem_rootNeighbours.mp hw).2 h.colours_ne heq').symm
    · have heq' : X = flipConfiguration X (flipSet FX.graph X w b) (X w) b := by
        simpa only [rootColourPartner, dif_neg hp] using heq
      have hc := congrFun heq' w
      rw [flipConfiguration_at_start, (mem_rootNeighbours.mp hw).2] at hc
      exact hcb hc

lemma oppositeRootMove_not_regular
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b) :
    flipConfiguration X (flipSet FX.graph X v b) (X v) b ∉ regularMoveRows FX X v b c := by
  intro hm
  rcases (mem_regularMoveRows FX X v b c _).mp hm with heq | ⟨w, hw, heq⟩
  · have hr := congrFun heq v
    simp only [flipConfiguration_at_start] at hr
    exact hcb hr.symm
  · have hwY : w ∈ rootNeighbours FY Y v c := (h.rootNeighbours_eq hca hcb) ▸ hw
    have hnot := regular_piece_no_root h.symm hca w hwY
    have hr := congrFun heq v
    rw [flipConfiguration_at_start, flipConfiguration_of_not_mem hnot, h.X_root] at hr
    exact h.colours_ne hr.symm

def allRegularRows (F : HardListInstance V C) (X : V → C) (v : V) (a b : C) : Finset (V → C) :=
  Finset.univ.biUnion fun c : RegularColour a b => regularMoveRows F X v b c.val

lemma rootColourPartner_not_allRegular
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) :
    rootColourPartner FX FY X Y v ∉ allRegularRows FX X v a b := by
  simp only [allRegularRows, Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists]
  intro c
  exact rootColourPartner_not_regular h c.property.1 c.property.2

lemma oppositeRootMove_not_allRegular
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) :
    flipConfiguration X (flipSet FX.graph X v b) (X v) b ∉ allRegularRows FX X v a b := by
  simp only [allRegularRows, Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists]
  intro c
  exact oppositeRootMove_not_regular h c.property.1 c.property.2

def fullColourRows {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (_h : RootLocalPair FX FY X Y v a b) : Fin 3 → Finset (V → C) :=
  ![allRegularRows FX X v a b, {rootColourPartner FX FY X Y v},
    {flipConfiguration X (flipSet FX.graph X v (Y v)) (X v) (Y v)}]

def fullColourCols {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (_h : RootLocalPair FX FY X Y v a b) : Fin 3 → Finset (V → C) :=
  ![allRegularRows FY Y v b a,
    {flipConfiguration Y (flipSet FY.graph Y v (X v)) (Y v) (X v)}, {rootColourPartner FY FX Y X v}]

lemma fullColourRows_disjoint {FX FY : HardListInstance V C} {X Y : V → C}
    {v : V} {a b : C} (h : RootLocalPair FX FY X Y v a b) (k l : Fin 3) (hkl : k ≠ l) :
    Disjoint (fullColourRows h k) (fullColourRows h l) := by
  have h0 := rootColourPartner_not_allRegular h
  have h1 := oppositeRootMove_not_allRegular h
  have h01 : rootColourPartner FX FY X Y v ≠
      flipConfiguration X (flipSet FX.graph X v b) (X v) b := by
    intro heq
    have hr := congrFun heq v
    rw [rootColourPartner_root, flipConfiguration_at_start, h.X_root] at hr
    exact h.colours_ne hr
  fin_cases k <;> fin_cases l <;> norm_num at hkl
  all_goals simp only [fullColourRows, h.Y_root, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero,
      Fin.mk_one, Matrix.cons_val_one, Finset.disjoint_singleton_right, h0, not_false_eq_true,
      Fin.reduceFinMk, Matrix.cons_val, h1, Finset.disjoint_singleton_left, Finset.mem_singleton,
      h01, Ne.symm h01]

lemma fullColourCols_disjoint {FX FY : HardListInstance V C} {X Y : V → C}
    {v : V} {a b : C} (h : RootLocalPair FX FY X Y v a b) (k l : Fin 3) (hkl : k ≠ l) :
    Disjoint (fullColourCols h k) (fullColourCols h l) := by
  have h0 := oppositeRootMove_not_allRegular h.symm
  have h1 := rootColourPartner_not_allRegular h.symm
  have h01 : flipConfiguration Y (flipSet FY.graph Y v a) (Y v) a ≠
      rootColourPartner FY FX Y X v := by
    intro heq
    have hr := congrFun heq v
    rw [flipConfiguration_at_start, rootColourPartner_root, h.Y_root] at hr
    exact h.colours_ne hr
  fin_cases k <;> fin_cases l <;> norm_num at hkl
  all_goals simp only [fullColourCols, h.X_root, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero,
      Fin.mk_one, Matrix.cons_val_one, Finset.disjoint_singleton_right, h0, not_false_eq_true,
      Fin.reduceFinMk, Matrix.cons_val, h1, Finset.disjoint_singleton_left, Finset.mem_singleton,
      h01, Ne.symm h01]

end
end ZeroFreeness

end

/-! ### Transplanted module `ZeroFreeness.Coupling.CV.GlobalCoupling` (`ZeroFreeness/Coupling/CV/GlobalCoupling.lean`) -/

section

/-! One actual CV coupling containing all regular-colour and both root-colour
plans. Full row/column capacities follow from disjoint concrete move outputs. -/
namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda PottsCI.FinDist RootComponentGeometry
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
variable {V C : Type*} [Fintype V] [Fintype C]
local instance cvGlobalCouplingColouringDecEq : DecidableEq (V → C) := Classical.decEq _

lemma hardCommonOffRoot_transpose_w [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) (U Z : V → C) :
    (hardCommonOffRootPartial FY FX Y X v).w Z U =
      (hardCommonOffRootPartial FX FY X Y v).w U Z := by
  have hi : (Z v = Y v ∧ Z ≠ Y ∧ U = replaceRoot Z v (X v)) ↔
      (U v = X v ∧ U ≠ X ∧ Z = replaceRoot U v (Y v)) :=
    ⟨common_condition_reverse Y X Z U v (fun w hw => (h.agree_off_root w hw).symm),
      common_condition_reverse X Y U Z v h.agree_off_root⟩
  simp only [hardCommonOffRootPartial, commonOffRootPartial, hi, min_comm]
  split_ifs <;> rfl

def reverseRootColourPartial [Nonempty V] [Nonempty C]
    (FX FY : HardListInstance V C) (X Y : V → C) (v : V) :
    PartialCoupling (hardStep FX X) (hardStep FY Y) :=
  (rootColourPartial FY FX Y X v).transpose

theorem reverseRootColourPartial_full [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) (U Z : V → C) :
    (reverseRootColourPartial FX FY X Y v).w U Z =
      (hardCommonOffRootPartial FX FY X Y v).w U Z +
        if U = flipConfiguration X (flipSet FX.graph X v (Y v)) (X v) (Y v) ∧
          Z = rootColourPartner FY FX Y X v
        then (hardStep FX X).w U else 0 := by
  change (rootColourPartial FY FX Y X v).w Z U = _
  rw [rootColourPartial_full h.symm, hardCommonOffRoot_transpose_w h]
  congr 1
  by_cases hc : U = flipConfiguration X (flipSet FX.graph X v (Y v)) (X v) (Y v) ∧
      Z = rootColourPartner FY FX Y X v
  · rw [if_pos hc, if_pos ⟨hc.2, hc.1⟩, hc.1]
  · rw [if_neg hc, if_neg (fun hh => hc ⟨hh.2, hh.1⟩)]

lemma globalRegularPartial_ge_common [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) (choice : GlobalChoice h) (U Z : V → C) :
    (hardCommonOffRootPartial FX FY X Y v).w U Z ≤ (globalRegularPartial h choice).w U Z := by
  change _ ≤ _ + ∑ c : RegularColour a b, _
  apply le_add_of_nonneg_right
  exact Finset.sum_nonneg fun c _ => sub_nonneg.mpr (selectedRegularPartial_ge_common h choice c U Z)

lemma globalRegularPartial_eq_common_off_allRows [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) (choice : GlobalChoice h) (U Z : V → C)
    (hU : U ∉ allRegularRows FX X v a b) :
    (globalRegularPartial h choice).w U Z = (hardCommonOffRootPartial FX FY X Y v).w U Z := by
  have hz (c : RegularColour a b) : (selectedRegularPartial h choice c).w U Z =
      (hardCommonOffRootPartial FX FY X Y v).w U Z :=
    selectedRegularPartial_eq_common_off_rows h choice c.property.1 c.property.2 U Z
      (fun hm => hU (Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, hm⟩))
  change _ + (∑ c : RegularColour a b, _) = _
  simp only [hz, sub_self, Finset.sum_const_zero, add_zero]

lemma globalRegularPartial_eq_common_off_allCols [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) (choice : GlobalChoice h) (U Z : V → C)
    (hZ : Z ∉ allRegularRows FY Y v b a) :
    (globalRegularPartial h choice).w U Z = (hardCommonOffRootPartial FX FY X Y v).w U Z := by
  have hz (c : RegularColour a b) : (selectedRegularPartial h choice c).w U Z =
      (hardCommonOffRootPartial FX FY X Y v).w U Z :=
    selectedRegularPartial_eq_common_off_cols h choice c.property.1 c.property.2 U Z
      (fun hm => hZ (Finset.mem_biUnion.mpr
        ⟨⟨c.val, c.property.2, c.property.1⟩, Finset.mem_univ _, hm⟩))
  change _ + (∑ c : RegularColour a b, _) = _
  simp only [hz, sub_self, Finset.sum_const_zero, add_zero]

def fullColourPlans [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) (choice : GlobalChoice h) : Fin 3 → PartialCoupling (hardStep FX X) (hardStep FY Y) :=
  ![globalRegularPartial h choice, rootColourPartial FX FY X Y v, reverseRootColourPartial FX FY X Y v]

lemma fullColourPlans_ge_common [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) (choice : GlobalChoice h) (k : Fin 3) (U Z : V → C) :
    (hardCommonOffRootPartial FX FY X Y v).w U Z ≤ (fullColourPlans h choice k).w U Z := by
  fin_cases k
  · exact globalRegularPartial_ge_common h choice U Z
  · change _ ≤ (rootColourPartial FX FY X Y v).w U Z
    rw [rootColourPartial_full h]
    apply le_add_of_nonneg_right
    split_ifs
    · exact (hardStep FY Y).nonneg _
    · exact le_rfl
  · change _ ≤ (reverseRootColourPartial FX FY X Y v).w U Z
    rw [reverseRootColourPartial_full h]
    apply le_add_of_nonneg_right
    split_ifs
    · exact (hardStep FX X).nonneg _
    · exact le_rfl

lemma fullColourPlans_eq_common_off_rows [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) (choice : GlobalChoice h) (k : Fin 3) (U Z : V → C)
    (hU : U ∉ fullColourRows h k) :
    (fullColourPlans h choice k).w U Z = (hardCommonOffRootPartial FX FY X Y v).w U Z := by
  fin_cases k
  · exact globalRegularPartial_eq_common_off_allRows h choice U Z hU
  · have hne : U ≠ rootColourPartner FX FY X Y v := by simpa only [ne_eq, fullColourRows,
      Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
      Finset.mem_singleton] using hU
    change (rootColourPartial FX FY X Y v).w U Z = _
    rw [rootColourPartial_full h]
    simp only [hne, false_and, ↓reduceIte, add_zero]
  · have hne : U ≠ flipConfiguration X (flipSet FX.graph X v (Y v)) (X v) (Y v) := by
      simpa only [ne_eq, fullColourRows, Fin.reduceFinMk, Matrix.cons_val,
          Finset.mem_singleton] using hU
    change (reverseRootColourPartial FX FY X Y v).w U Z = _
    rw [reverseRootColourPartial_full h]
    simp only [hne, false_and, ↓reduceIte, add_zero]

lemma fullColourPlans_eq_common_off_cols [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) (choice : GlobalChoice h) (k : Fin 3) (U Z : V → C)
    (hZ : Z ∉ fullColourCols h k) :
    (fullColourPlans h choice k).w U Z = (hardCommonOffRootPartial FX FY X Y v).w U Z := by
  fin_cases k
  · exact globalRegularPartial_eq_common_off_allCols h choice U Z hZ
  · have hne : Z ≠ flipConfiguration Y (flipSet FY.graph Y v (X v)) (Y v) (X v) := by
      simpa only [ne_eq, fullColourCols, Fin.mk_one, Fin.isValue, Matrix.cons_val_one,
          Matrix.cons_val_zero, Finset.mem_singleton] using hZ
    change (rootColourPartial FX FY X Y v).w U Z = _
    rw [rootColourPartial_full h]
    simp only [hne, and_false, ↓reduceIte, add_zero]
  · have hne : Z ≠ rootColourPartner FY FX Y X v := by simpa only [ne_eq, fullColourCols,
      Fin.reduceFinMk, Matrix.cons_val, Finset.mem_singleton] using hZ
    change (reverseRootColourPartial FX FY X Y v).w U Z = _
    rw [reverseRootColourPartial_full h]
    simp only [hne, and_false, ↓reduceIte, add_zero]

/-- All regular and both root-colour allocations coexist inside the actual
hard transition marginals. No capacity or support hypothesis is supplied. -/
def fullHardPartial [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) (choice : GlobalChoice h) : PartialCoupling (hardStep FX X) (hardStep FY Y) :=
  PartialCoupling.combineDisjoint (hardCommonOffRootPartial FX FY X Y v)
    (fullColourPlans h choice) (fullColourRows h) (fullColourCols h)
    (fullColourPlans_ge_common h choice) (fullColourPlans_eq_common_off_rows h choice)
    (fullColourPlans_eq_common_off_cols h choice) (fullColourRows_disjoint h) (fullColourCols_disjoint h)

def fullHardCoupling [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) (choice : GlobalChoice h) : Coupling (hardStep FX X) (hardStep FY Y) :=
  (fullHardPartial h choice).complete

theorem fullHardPartial_w [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) (choice : GlobalChoice h) (U Z : V → C) :
    (fullHardPartial h choice).w U Z = (globalRegularPartial h choice).w U Z +
      (if U = rootColourPartner FX FY X Y v ∧
          Z = flipConfiguration Y (flipSet FY.graph Y v (X v)) (Y v) (X v)
        then (hardStep FY Y).w Z else 0) +
      (if U = flipConfiguration X (flipSet FX.graph X v (Y v)) (X v) (Y v) ∧
          Z = rootColourPartner FY FX Y X v
        then (hardStep FX X).w U else 0) := by
  simp only [fullHardPartial, PartialCoupling.combineDisjoint]
  simp only [Fin.sum_univ_succ, fullColourPlans, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Fin.sum_univ_zero, add_zero]
  rw [rootColourPartial_full h, reverseRootColourPartial_full h]
  by_cases hz : Z = flipConfiguration Y (flipSet FY.graph Y v (X v)) (Y v) (X v)
  · rw [hz]
    ring
  · simp only [hz, and_false, if_false]
    ring

lemma globalRegularPartial_dominate_selected [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) (choice : GlobalChoice h)
    (c : RegularColour a b) (U Z : V → C) :
    (selectedRegularPartial h choice c).w U Z ≤ (globalRegularPartial h choice).w U Z := by
  by_cases hU : U ∈ regularMoveRows FX X v b c.val
  · rw [globalRegularPartial_eq_selected_on_rows h choice c U Z hU]
  · rw [selectedRegularPartial_eq_common_off_rows h choice c.property.1 c.property.2 U Z hU]
    exact globalRegularPartial_ge_common h choice U Z

lemma fullHardPartial_dominate_plan [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) (choice : GlobalChoice h) (k : Fin 3) (U Z : V → C) :
    (fullColourPlans h choice k).w U Z ≤ (fullHardPartial h choice).w U Z := by
  have hs := Finset.single_le_sum (s := Finset.univ)
    (f := fun j : Fin 3 => (fullColourPlans h choice j).w U Z -
      (hardCommonOffRootPartial FX FY X Y v).w U Z)
    (fun j _ => sub_nonneg.mpr (fullColourPlans_ge_common h choice j U Z)) (Finset.mem_univ k)
  change _ ≤ (hardCommonOffRootPartial FX FY X Y v).w U Z + _
  linarith

lemma fullHardCoupling_dominate_partial [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) (choice : GlobalChoice h) (U Z : V → C) :
    (fullHardPartial h choice).w U Z ≤ (fullHardCoupling h choice).w U Z := by
  change _ ≤ (fullHardPartial h choice).w U Z + _
  apply le_add_of_nonneg_right
  exact div_nonneg (mul_nonneg ((fullHardPartial h choice).leftResidual_nonneg U)
    ((fullHardPartial h choice).rightResidual_nonneg Z)) (fullHardPartial h choice).residualTotal_nonneg

theorem fullHardCoupling_dominate_common [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) (choice : GlobalChoice h) (U Z : V → C) :
    (hardCommonOffRootPartial FX FY X Y v).w U Z ≤ (fullHardCoupling h choice).w U Z :=
  (globalRegularPartial_ge_common h choice U Z).trans
    ((fullHardPartial_dominate_plan h choice 0 U Z).trans
      (fullHardCoupling_dominate_partial h choice U Z))

theorem fullHardCoupling_dominate_selected [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) (choice : GlobalChoice h)
    (c : RegularColour a b) (U Z : V → C) :
    (selectedRegularPartial h choice c).w U Z ≤ (fullHardCoupling h choice).w U Z :=
  (globalRegularPartial_dominate_selected h choice c U Z).trans
    ((fullHardPartial_dominate_plan h choice 0 U Z).trans
      (fullHardCoupling_dominate_partial h choice U Z))

theorem fullHardCoupling_dominate_canonical [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) (choice : GlobalChoice h)
    (c : RegularColour a b) (hN : (rootNeighbours FX X v c.val).Nonempty) (U Z : V → C) :
    (canonicalRegularPartial FX FY X Y v c (choice.left c) (choice.right c)).w U Z ≤
      (fullHardCoupling h choice).w U Z := by
  simpa only [selectedRegularPartial, if_pos hN] using
    fullHardCoupling_dominate_selected h choice c U Z

end
end ZeroFreeness.Appendix.CV

end

/-! ### Transplanted module `ZeroFreeness.Coupling.CV.DiscountSupport` (`ZeroFreeness/Coupling/CV/DiscountSupport.lean`) -/

section

/-! The actual CV coupling cannot create an off-root disagreement in a
non-target colour. Outside root recolouring, target events use only two
marginal transition rates. -/
namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda PottsCI.FinDist
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C] [Nonempty V] [Nonempty C]

lemma coupling_entry_le_left {S T : Type*} [Fintype S] [Fintype T]
    {μ : FinDist S} {ν : FinDist T} (γ : Coupling μ ν) (s : S) (t : T) :
    γ.w s t ≤ μ.w s := by
  rw [← γ.sum_row]
  exact Finset.single_le_sum (fun t _ => γ.nonneg s t) (Finset.mem_univ t)

def transposeCoupling {S T : Type*} [Fintype S] [Fintype T]
    {μ : FinDist S} {ν : FinDist T} (γ : Coupling μ ν) : Coupling ν μ where
  w t s := γ.w s t
  nonneg t s := γ.nonneg s t
  sum_row := γ.sum_col
  sum_col := γ.sum_row

/-- A root-preserving change whose new colour is not the opposite root
colour must use the fully synchronous common allocation. -/
theorem common_at_support
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b)
    (γ : Coupling (hardStep FX X) (hardStep FY Y))
    (hdom : ∀ U Z, (hardCommonOffRootPartial FX FY X Y v).w U Z ≤ γ.w U Z)
    (U Z : V → C) (hp : 0 < γ.w U Z) (hv : U v = X v)
    (u : V) (hu : u ≠ v) (hub : X u ≠ b)
    (hchange : U u ≠ X u) (htarget : U u ≠ b) : U u = Z u := by
  have hpU := hp.trans_le (coupling_entry_le_left γ U Z)
  obtain ⟨hout, ha⟩ := hardStep_positive_at FX X U u (U u) hchange rfl hpU
  have hvX : v ∉ flipSet FX.graph X u (U u) := by
    intro hm
    have hh := (flipConfiguration_ne_iff hchange v).mpr hm
    rw [← hout, hv] at hh
    exact hh rfl
  have hvY : v ∉ flipSet FY.graph Y u (U u) := by
    intro hm
    rcases colour_eq_of_mem_flipSet hm with hh | hh
    · exact hub ((h.agree_off_root u hu).trans (hh.symm.trans h.Y_root))
    · exact htarget (hh.symm.trans h.Y_root)
  have hsets := common_component_sets h u (U u) hvX hvY
  let Z₀ := flipConfiguration Y (flipSet FY.graph Y u (U u)) (Y u) (U u)
  have hm := hardCommonOffRoot_component_match h u (U u) hchange hsets hvX ha
  have hmass := hardStep_component_mass FX X u (U u) hchange ha
  rw [← hmass, ← hout] at hm
  have hfull : (hardStep FX X).w U ≤ γ.w U Z₀ := by rw [← hm]; exact hdom _ _
  have hz := coupling_saturated_row γ U Z₀ Z hfull hp
  rw [hz]
  exact flipConfiguration_at_start.symm

/-- All root-preserving losses of a regular endpoint are contained in
`X -> b` or `Y -> a`, even when the completion is a product coupling. -/
theorem root_fixed_badAt_implies_cross
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b)
    (γ : Coupling (hardStep FX X) (hardStep FY Y))
    (hdom : ∀ U Z, (hardCommonOffRootPartial FX FY X Y v).w U Z ≤ γ.w U Z)
    (U Z : V → C) (hp : 0 < γ.w U Z) (hvU : U v = X v) (hvZ : Z v = Y v)
    (u : V) (hu : u ≠ v) (hua : X u ≠ a) (hub : X u ≠ b)
    (hbad : ¬ (U u = Z u ∧ U u ≠ a ∧ U u ≠ b)) : U u = b ∨ Z u = a := by
  by_contra hn
  push Not at hn
  have hagree : U u = Z u := by
    by_cases hchange : U u = X u
    · by_cases hz : Z u = Y u
      · exact hchange.trans ((h.agree_off_root u hu).trans hz.symm)
      · have hdom' (Z U : V → C) :
            (hardCommonOffRootPartial FY FX Y X v).w Z U ≤ (transposeCoupling γ).w Z U := by
          rw [hardCommonOffRoot_transpose_w h]
          exact hdom U Z
        exact (common_at_support h.symm (transposeCoupling γ) hdom' Z U hp hvZ u hu
          (by simpa only [← h.agree_off_root u hu] using hua) hz hn.2).symm
    · exact common_at_support h γ hdom U Z hp hvU u hu hub hchange hn.1
  exact hbad ⟨hagree, fun ha => hn.2 (hagree.symm.trans ha), hn.1⟩

/-- The complete probability of losing regularity outside root recolouring
is bounded by two concrete vertex-target probabilities. -/
theorem root_fixed_badAt_mass_le
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b)
    (γ : Coupling (hardStep FX X) (hardStep FY Y))
    (hdom : ∀ U Z, (hardCommonOffRootPartial FX FY X Y v).w U Z ≤ γ.w U Z)
    (u : V) (hu : u ≠ v) (hua : X u ≠ a) (hub : X u ≠ b) :
    (∑ U, ∑ Z, if U v = X v ∧ Z v = Y v ∧
        ¬ (U u = Z u ∧ U u ≠ a ∧ U u ≠ b) then γ.w U Z else 0) ≤
      targetProbability FX X u b + targetProbability FY Y u a := by
  calc
    _ ≤ ∑ U, ∑ Z, ((if U u = b then γ.w U Z else 0) +
        (if Z u = a then γ.w U Z else 0)) := by
      apply Finset.sum_le_sum
      intro U _
      apply Finset.sum_le_sum
      intro Z _
      by_cases hp : 0 < γ.w U Z
      · by_cases hevent : U v = X v ∧ Z v = Y v ∧
            ¬ (U u = Z u ∧ U u ≠ a ∧ U u ≠ b)
        · rw [if_pos hevent]
          have hc := root_fixed_badAt_implies_cross h γ hdom U Z hp hevent.1
            hevent.2.1 u hu hua hub hevent.2.2
          rcases hc with hb | ha
          · rw [if_pos hb]; split_ifs <;> linarith
          · rw [if_pos ha]; split_ifs <;> linarith
        · rw [if_neg hevent]; split_ifs <;> linarith
      · have hz : γ.w U Z = 0 := le_antisymm (le_of_not_gt hp) (γ.nonneg U Z)
        simp only [ne_eq, not_and, Decidable.not_not, hz, ite_self, add_zero, Std.le_refl]
    _ = _ := by
      simp only [Finset.sum_add_distrib]
      congr 1
      · apply Finset.sum_congr rfl
        intro U _
        by_cases hu : U u = b <;> simp only [hu, ↓reduceIte, γ.sum_row, Finset.sum_const_zero]
      · rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro Z _
        by_cases hu : Z u = a <;> simp only [hu, ↓reduceIte, γ.sum_col, Finset.sum_const_zero]

/-- In particular, the actual completed CV coupling has at most `2/(nq)`
probability of a root-preserving target loss at a regular vertex. -/
theorem fullHardCoupling_root_fixed_badAt_le
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) (choice : GlobalChoice h)
    (u : V) (hu : u ≠ v) (hua : X u ≠ a) (hub : X u ≠ b) :
    (∑ U, ∑ Z, if U v = X v ∧ Z v = Y v ∧
        ¬ (U u = Z u ∧ U u ≠ a ∧ U u ≠ b) then (fullHardCoupling h choice).w U Z else 0) ≤
      2 / ((Fintype.card V : ℝ) * Fintype.card C) := by
  have hle := root_fixed_badAt_mass_le h (fullHardCoupling h choice)
    (fullHardCoupling_dominate_common h choice) u hu hua hub
  have hx := targetProbability_le FX X u b hub.symm
  have hy := targetProbability_le FY Y u a (by simpa only [← h.agree_off_root u hu] using hua.symm)
  simpa only [← add_div, one_add_one_eq_two] using hle.trans (add_le_add hx hy)

/-- A certified cross pair can be subtracted from the union of the two
marginal target events. This includes the singleton case at an active root edge. -/
theorem root_fixed_badAt_mass_le_with_cross
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b)
    (γ : Coupling (hardStep FX X) (hardStep FY Y))
    (hdom : ∀ U Z, (hardCommonOffRootPartial FX FY X Y v).w U Z ≤ γ.w U Z)
    (u : V) (hu : u ≠ v) (hua : X u ≠ a) (hub : X u ≠ b)
    (U₀ Z₀ : V → C) (hUb : U₀ u = b) (hZa : Z₀ u = a) :
    (∑ U, ∑ Z, if U v = X v ∧ Z v = Y v ∧
        ¬ (U u = Z u ∧ U u ≠ a ∧ U u ≠ b) then γ.w U Z else 0) ≤
      targetProbability FX X u b + targetProbability FY Y u a - γ.w U₀ Z₀ := by
  have hpoint (U Z : V → C) :
      (if U v = X v ∧ Z v = Y v ∧ ¬ (U u = Z u ∧ U u ≠ a ∧ U u ≠ b)
        then γ.w U Z else 0) + (if U = U₀ ∧ Z = Z₀ then γ.w U Z else 0) ≤
      (if U u = b then γ.w U Z else 0) + (if Z u = a then γ.w U Z else 0) := by
    have hn := γ.nonneg U Z
    by_cases hp : 0 < γ.w U Z
    · by_cases hmatch : U = U₀ ∧ Z = Z₀
      · obtain ⟨hU, hZ⟩ := hmatch
        subst U
        subst Z
        rw [if_pos hUb, if_pos hZa, if_pos (show U₀ = U₀ ∧ Z₀ = Z₀ from ⟨rfl, rfl⟩)]
        split_ifs <;> linarith
      · rw [if_neg hmatch, add_zero]
        by_cases hevent : U v = X v ∧ Z v = Y v ∧
            ¬ (U u = Z u ∧ U u ≠ a ∧ U u ≠ b)
        · rw [if_pos hevent]
          have hc := root_fixed_badAt_implies_cross h γ hdom U Z hp hevent.1
            hevent.2.1 u hu hua hub hevent.2.2
          rcases hc with hb | ha
          · rw [if_pos hb]; split_ifs <;> linarith
          · rw [if_pos ha]; split_ifs <;> linarith
        · rw [if_neg hevent]; split_ifs <;> linarith
    · have hz : γ.w U Z = 0 := le_antisymm (le_of_not_gt hp) hn
      simp only [ne_eq, not_and, Decidable.not_not, hz, ite_self, add_zero, Std.le_refl]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun U _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun Z _ => hpoint U Z))
  simp only [Finset.sum_add_distrib] at hsum
  have hm : (∑ U, ∑ Z, if U = U₀ ∧ Z = Z₀ then γ.w U Z else 0) = γ.w U₀ Z₀ := by
    classical
    rw [Finset.sum_eq_single U₀]
    · simp only [true_and, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    · intro U _ hU; simp only [hU, false_and, ↓reduceIte, Finset.sum_const_zero]
    · simp only [Finset.mem_univ, not_true_eq_false, true_and, Finset.sum_ite_eq', ↓reduceIte,
        IsEmpty.forall_iff]
  have hleft : (∑ U, ∑ Z, if U u = b then γ.w U Z else 0) = targetProbability FX X u b := by
    apply Finset.sum_congr rfl
    intro U _
    by_cases hu : U u = b <;> simp only [hu, ↓reduceIte, γ.sum_row, Finset.sum_const_zero]
  have hright : (∑ U, ∑ Z, if Z u = a then γ.w U Z else 0) = targetProbability FY Y u a := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro Z _
    by_cases hu : Z u = a <;> simp only [hu, ↓reduceIte, γ.sum_col, Finset.sum_const_zero]
  rw [hm, hleft, hright] at hsum
  linarith

end
end ZeroFreeness.Appendix.CV

end

/-! ### Transplanted module `ZeroFreeness.Coupling.CV.Metric` (`ZeroFreeness/Coupling/CV/Metric.lean`) -/

section

/-! The weighted configuration-space path metric used in the CV appendix.
This module proves the shortest-path construction and the adjacent geodesic
claim from edge bounds. It also proves path coupling for this metric. -/
namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.FinDist
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]

/-- A route changes exactly one coordinate at each step. -/
inductive Route : (V → C) → (V → C) → Type _
  | nil (X : V → C) : Route X X
  | cons {X Y Z : V → C} (adjacent : hamCard X Y = 1) (tail : Route Y Z) : Route X Z

namespace Route

def length {X Y : V → C} : Route X Y → ℕ
  | .nil _ => 0
  | .cons _ p => 1 + length p

def cost (ell : (V → C) → (V → C) → ℝ) {X Y : V → C} : Route X Y → ℝ
  | .nil _ => 0
  | .cons (Y := Z) _ p => ell X Z + cost ell p

def append {X Y Z : V → C} (p : Route X Y) (q : Route Y Z) : Route X Z :=
  match p with
  | .nil _ => q
  | .cons h p => .cons h (append p q)

lemma cost_append (ell : (V → C) → (V → C) → ℝ) {X Y Z : V → C}
    (p : Route X Y) (q : Route Y Z) : cost ell (append p q) = cost ell p + cost ell q := by
  induction p with
  | nil => simp only [append, cost, zero_add]
  | cons h p ih => simp only [append, cost, ih, add_assoc]

lemma ham_le_length {X Y : V → C} (p : Route X Y) : hamCard X Y ≤ length p := by
  induction p with
  | nil => simp only [hamCard_self, length, Std.le_refl]
  | @cons X Z Y h p ih =>
    have ht := hamCard_triangle X Z Y
    simp only [length]
    omega

lemma lower_length (ell : (V → C) → (V → C) → ℝ) {m : ℝ}
    (hlow : ∀ X Y, hamCard X Y = 1 → m ≤ ell X Y)
    {X Y : V → C} (p : Route X Y) : m * length p ≤ cost ell p := by
  induction p with
  | nil => simp only [length, CharP.cast_eq_zero, mul_zero, cost, Std.le_refl]
  | @cons X Z Y h p ih =>
    have he := hlow X Z h
    simp only [length, cost, Nat.cast_add, Nat.cast_one]
    linarith

lemma lower_hamming (ell : (V → C) → (V → C) → ℝ) {m : ℝ} (hm : 0 ≤ m)
    (hlow : ∀ X Y, hamCard X Y = 1 → m ≤ ell X Y)
    {X Y : V → C} (p : Route X Y) : m * ham X Y ≤ cost ell p := by
  have hcast : ham X Y ≤ (length p : ℝ) := by unfold ham; exact_mod_cast ham_le_length p
  exact (mul_le_mul_of_nonneg_left hcast hm).trans (lower_length ell hlow p)

lemma exists_cost_le_hamming (ell : (V → C) → (V → C) → ℝ)
    (hupper : ∀ X Y, hamCard X Y = 1 → ell X Y ≤ 1) (X Y : V → C) :
    ∃ p : Route X Y, cost ell p ≤ ham X Y := by
  suffices ∀ k : ℕ, ∀ X Y : V → C, hamCard X Y = k →
      ∃ p : Route X Y, cost ell p ≤ (k : ℝ) by exact this _ X Y rfl
  intro k
  induction k with
  | zero =>
    intro X Y h
    have := hamCard_eq_zero h
    subst Y
    exact ⟨.nil X, by simp only [cost, CharP.cast_eq_zero, Std.le_refl]⟩
  | succ k ih =>
    intro X Y h
    obtain ⟨Z, hxz, hzy⟩ := exists_intermediate h
    obtain ⟨p, hp⟩ := ih Z Y hzy
    refine ⟨.cons hxz p, ?_⟩
    have he := hupper X Z hxz
    simp only [cost, Nat.cast_add, Nat.cast_one]
    linarith

lemma nonempty (X Y : V → C) : Nonempty (Route X Y) := by
  obtain ⟨p, _⟩ := exists_cost_le_hamming (fun _ _ => 1) (by intros; rfl) X Y
  exact ⟨p⟩

end Route

/-- The infimum is over actual one-coordinate routes, including the empty route. -/
def pathMetric (ell : (V → C) → (V → C) → ℝ) (X Y : V → C) : ℝ :=
  sInf (Set.range (Route.cost ell : Route X Y → ℝ))

lemma routeCost_nonempty (ell : (V → C) → (V → C) → ℝ) (X Y : V → C) :
    (Set.range (Route.cost ell : Route X Y → ℝ)).Nonempty := by
  obtain ⟨p⟩ := Route.nonempty X Y
  exact ⟨_, ⟨p, rfl⟩⟩

lemma routeCost_bddBelow (ell : (V → C) → (V → C) → ℝ) {m : ℝ} (hm : 0 ≤ m)
    (hlow : ∀ X Y, hamCard X Y = 1 → m ≤ ell X Y) (X Y : V → C) :
    BddBelow (Set.range (Route.cost ell : Route X Y → ℝ)) := by
  refine ⟨m * ham X Y, ?_⟩
  rintro _ ⟨p, rfl⟩
  exact p.lower_hamming ell hm hlow

lemma pathMetric_le_cost (ell : (V → C) → (V → C) → ℝ) {m : ℝ} (hm : 0 ≤ m)
    (hlow : ∀ X Y, hamCard X Y = 1 → m ≤ ell X Y) {X Y : V → C} (p : Route X Y) :
    pathMetric ell X Y ≤ p.cost ell :=
  csInf_le (routeCost_bddBelow ell hm hlow X Y) ⟨p, rfl⟩

lemma pathMetric_comparison (ell : (V → C) → (V → C) → ℝ) {m : ℝ} (hm : 0 ≤ m)
    (hlow : ∀ X Y, hamCard X Y = 1 → m ≤ ell X Y)
    (hupper : ∀ X Y, hamCard X Y = 1 → ell X Y ≤ 1) (X Y : V → C) :
    m * ham X Y ≤ pathMetric ell X Y ∧ pathMetric ell X Y ≤ ham X Y := by
  constructor
  · apply le_csInf (routeCost_nonempty ell X Y)
    rintro _ ⟨p, rfl⟩
    exact p.lower_hamming ell hm hlow
  · obtain ⟨p, hp⟩ := Route.exists_cost_le_hamming ell hupper X Y
    exact (pathMetric_le_cost ell hm hlow p).trans hp

lemma pathMetric_nonneg (ell : (V → C) → (V → C) → ℝ) {m : ℝ} (hm : 0 ≤ m)
    (hlow : ∀ X Y, hamCard X Y = 1 → m ≤ ell X Y) (X Y : V → C) :
    0 ≤ pathMetric ell X Y := by
  apply le_csInf (routeCost_nonempty ell X Y)
  rintro _ ⟨p, rfl⟩
  exact (mul_nonneg hm (ham_nonneg X Y)).trans (p.lower_hamming ell hm hlow)

lemma pathMetric_self (ell : (V → C) → (V → C) → ℝ) {m : ℝ} (hm : 0 ≤ m)
    (hlow : ∀ X Y, hamCard X Y = 1 → m ≤ ell X Y) (X : V → C) :
    pathMetric ell X X = 0 :=
  le_antisymm (pathMetric_le_cost ell hm hlow (.nil X)) (pathMetric_nonneg ell hm hlow X X)

lemma pathMetric_triangle (ell : (V → C) → (V → C) → ℝ) {m : ℝ} (hm : 0 ≤ m)
    (hlow : ∀ X Y, hamCard X Y = 1 → m ≤ ell X Y) (X Y Z : V → C) :
    pathMetric ell X Z ≤ pathMetric ell X Y + pathMetric ell Y Z := by
  suffices pathMetric ell X Z - pathMetric ell Y Z ≤ pathMetric ell X Y by linarith
  apply le_csInf (routeCost_nonempty ell X Y)
  rintro _ ⟨p, rfl⟩
  suffices pathMetric ell X Z - p.cost ell ≤ pathMetric ell Y Z by linarith
  apply le_csInf (routeCost_nonempty ell Y Z)
  rintro _ ⟨q, rfl⟩
  have h := pathMetric_le_cost ell hm hlow (p.append q)
  rw [Route.cost_append] at h
  linarith

/-- If twice the edge lower bound exceeds one, every adjacent edge is a geodesic. -/
lemma pathMetric_adjacent (ell : (V → C) → (V → C) → ℝ) {m : ℝ}
    (hm : 0 ≤ m) (hm2 : 1 < 2 * m)
    (hlow : ∀ X Y, hamCard X Y = 1 → m ≤ ell X Y)
    (hupper : ∀ X Y, hamCard X Y = 1 → ell X Y ≤ 1)
    {X Y : V → C} (hxy : hamCard X Y = 1) : pathMetric ell X Y = ell X Y := by
  apply le_antisymm
  · simpa only [Route.cost, add_zero] using pathMetric_le_cost ell hm hlow (.cons hxy (.nil Y))
  · apply le_csInf (routeCost_nonempty ell X Y)
    rintro _ ⟨p, rfl⟩
    cases p with
    | nil => simp only [hamCard_self, zero_ne_one] at hxy
    | cons h p =>
      cases p with
      | nil => simp only [Route.cost, add_zero, Std.le_refl]
      | cons h' p =>
        have hc := (Route.cons h (Route.cons h' p)).lower_length ell hlow
        have hn : 0 ≤ (p.length : ℝ) := Nat.cast_nonneg _
        have he := hupper X Y hxy
        simp only [Route.length, Nat.cast_add, Nat.cast_one] at hc
        nlinarith

/-- Weighted path coupling: contraction on adjacent pairs propagates through
all actual routes and therefore through their infimum. -/
theorem pathMetric_W_contract [Fintype C]
    (ell : (V → C) → (V → C) → ℝ) {m c : ℝ} (hm : 0 ≤ m)
    (hlow : ∀ X Y, hamCard X Y = 1 → m ≤ ell X Y) (hc : 0 ≤ c)
    (K : (V → C) → FinDist (V → C))
    (hadj : ∀ X Y, hamCard X Y = 1 →
      W (pathMetric ell) (K X) (K Y) ≤ c * ell X Y) (X Y : V → C) :
    W (pathMetric ell) (K X) (K Y) ≤ c * pathMetric ell X Y := by
  have hnonneg := pathMetric_nonneg ell hm hlow
  have hzero := pathMetric_self ell hm hlow
  have htriangle := pathMetric_triangle ell hm hlow
  have hp {X Y : V → C} (p : Route X Y) :
      W (pathMetric ell) (K X) (K Y) ≤ c * p.cost ell := by
    induction p with
    | nil => simpa only [Route.cost, mul_zero] using (W_self hnonneg hzero (K _)).le
    | @cons X Z Y h p ih =>
      have ht := W_triangle hnonneg hnonneg hnonneg htriangle (K X) (K Z) (K Y)
      have he := hadj X Z h
      simp only [Route.cost]
      linarith
  rcases eq_or_lt_of_le hc with hc | hc
  · subst c
    obtain ⟨p⟩ := Route.nonempty X Y
    simpa only [zero_mul, ge_iff_le] using hp p
  · rw [mul_comm c]
    apply (div_le_iff₀ hc).mp
    apply le_csInf (routeCost_nonempty ell X Y)
    rintro _ ⟨p, rfl⟩
    exact (div_le_iff₀ hc).mpr (by linarith [hp p])

end
end ZeroFreeness.Appendix.CV

end

/-! ### Transplanted module `ZeroFreeness.Analysis.ComplexAverage` (`ZeroFreeness/Analysis/ComplexAverage.lean`) -/

section

/-!
# Finite complex averages

This file develops the finite weighted-average estimates used in the
complex-average argument in `main.tex`, lines 720–800. Probabilities are
represented by real, nonnegative weights whose finite sum is one.
-/

namespace ZeroFreeness

open scoped BigOperators

noncomputable section

variable {ι : Type*} [Fintype ι]

end

end ZeroFreeness

end

/-! ### Transplanted module `ZeroFreeness.Coupling.Foundations.FiniteCoupling` (`ZeroFreeness/Coupling/Foundations/FiniteCoupling.lean`) -/

section

/-!
# Finite coupling interfaces for the zero-free argument

The finite transport foundations are reused from `PottsCI.FinDist`. This file
connects their coupling matrices to expectations of real and complex
observables. It also records the averaging argument which selects a shell
of low expected disagreement cost.
-/

namespace ZeroFreeness

open scoped BigOperators
open PottsCI PottsCI.FinDist

noncomputable section

variable {S T : Type*} [Fintype S] [Fintype T]
variable {μ : FinDist S} {ν : FinDist T}

/-- Finite expectation of a real observable. -/
def expectReal (μ : FinDist S) (f : S → ℝ) : ℝ := ∑ x, μ.w x * f x

@[simp] theorem expectReal_const (μ : FinDist S) (c : ℝ) :
    expectReal μ (fun _ => c) = c := by
  simp only [expectReal, ← Finset.sum_mul, μ.sum_one, one_mul]

theorem expectReal_mono (μ : FinDist S) {f g : S → ℝ}
    (h : ∀ x, f x ≤ g x) : expectReal μ f ≤ expectReal μ g :=
  Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (μ.nonneg x)

theorem cost_le_cost (π : Coupling μ ν) {d e : S → T → ℝ}
    (h : ∀ x y, d x y ≤ e x y) : π.cost d ≤ π.cost e :=
  Finset.sum_le_sum fun x _ =>
    Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h x y) (π.nonneg x y)

theorem cost_mul_left (π : Coupling μ ν) (L : ℝ) (d : S → T → ℝ) :
    π.cost (fun x y => L * d x y) = L * π.cost d := by
  simp only [Coupling.cost, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ring

/-- A pushforward through a deterministic map, built from the existing
finite kernel operation. -/
def mapLaw (μ : FinDist S) (f : S → T) : FinDist T := by
  classical
  exact μ.bind (fun x => FinDist.pure (f x))

section HammingShells

variable {V C ι : Type*} [Fintype V]
variable [DecidableEq C] [DecidableEq ι]

end HammingShells

end

end ZeroFreeness

end

/-! ### Transplanted module `ZeroFreeness.Coupling.Foundations.CommonCoins` (`ZeroFreeness/Coupling/Foundations/CommonCoins.lean`) -/

section

/-! Independent finite coins and their deterministic common-noise couplings. -/

namespace ZeroFreeness

attribute [local instance] Classical.propDecidable

open PottsCI PottsCI.FinDist
open scoped BigOperators
noncomputable section

variable {K A B : Type*} [Fintype K] [DecidableEq K] [Fintype A] [Fintype B]

/-- The exact product law of finitely many finite probability distributions. -/
def productLaw (p : K → FinDist A) : FinDist (K → A) where
  w ω := ∏ k, (p k).w (ω k)
  nonneg ω := Finset.prod_nonneg fun k _ => (p k).nonneg (ω k)
  sum_one := by
    rw [← Fintype.prod_sum]
    simp only [FinDist.sum_one, Finset.prod_const_one]

/-- Pushforward commutes with coordinatewise maps of independent variables. -/
theorem map_productLaw (p : K → FinDist A) (f : K → A → B) :
    mapLaw (productLaw p) (fun ω k => f k (ω k)) =
      productLaw (fun k => mapLaw (p k) (f k)) := by
  classical
  apply FinDist.ext
  funext y
  dsimp only [mapLaw, FinDist.bind, FinDist.pure, productLaw]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro ω _
  simp only [mul_ite, mul_one, mul_zero, Fintype.prod_ite_zero, funext_iff]

/-- A Bernoulli law, including parameters zero and one. -/
def bernoulliLaw (t : ℝ) (ht : t ∈ Set.Icc 0 1) : FinDist Bool where
  w b := if b then t else 1 - t
  nonneg b := by
    cases b
    · exact sub_nonneg.mpr ht.2
    · exact ht.1
  sum_one := by simp only [Fintype.univ_bool, Finset.mem_singleton, Bool.true_eq_false,
      not_false_eq_true, Finset.sum_insert, ↓reduceIte, Finset.sum_singleton, Bool.false_eq_true,
      add_sub_cancel]

/-- Every physical constraint receives an independent common coin. -/
def commonCoinLaw (t : ℝ) (ht : t ∈ Set.Icc 0 1) : FinDist (K → Bool) :=
  productLaw (fun _ => bernoulliLaw t ht)

theorem expectReal_mapLaw (p : FinDist A) (f : A → B) (g : B → ℝ) :
    expectReal (mapLaw p f) g = expectReal p (fun a => g (f a)) := by
  classical
  simp only [expectReal, mapLaw, FinDist.bind_w, FinDist.pure]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]

theorem mapLaw_comp {D : Type*} [Fintype D] (p : FinDist A) (f : A → B) (g : B → D) :
    mapLaw (mapLaw p f) g = mapLaw p (fun a => g (f a)) := by
  apply FinDist.ext
  funext d
  simp only [mapLaw, FinDist.bind_w, FinDist.pure]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_eq_single (f a)]
  · simp only [↓reduceIte, mul_one, mul_ite, mul_zero]
  · intro b _ hb
    simp only [hb, ↓reduceIte, mul_zero, mul_ite, mul_one, ite_self]
  · simp only [Finset.mem_univ, not_true_eq_false, ↓reduceIte, mul_one, mul_ite, mul_zero,
      ite_eq_right_iff, IsEmpty.forall_iff]

theorem mapLaw_bind {D : Type*} [Fintype D] (p : FinDist A)
    (f : A → B) (kernel : B → FinDist D) :
    (mapLaw p f).bind kernel = p.bind (fun a => kernel (f a)) := by
  apply FinDist.ext
  funext d
  exact expectReal_mapLaw p f (fun b => (kernel b).w d)

theorem expectReal_productLaw (p : K → FinDist A) (f : K → A → ℝ) :
    expectReal (productLaw p) (fun ω => ∏ k, f k (ω k)) =
      ∏ k, expectReal (p k) (f k) := by
  simp only [expectReal, productLaw, ← Finset.prod_mul_distrib, Fintype.prod_sum]

theorem expectReal_product_coordinate (p : K → FinDist A) (k : K) (f : A → ℝ) :
    expectReal (productLaw p) (fun ω => f (ω k)) = expectReal (p k) f := by
  have h := expectReal_productLaw p (fun i a => if i = k then f a else 1)
  simpa only [expectReal, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte, mul_ite, mul_one,
      Finset.sum_ite_irrel, sum_one] using h

theorem mapLaw_equiv_w (p : FinDist A) (e : A ≃ B) (b : B) :
    (mapLaw p e).w b = p.w (e.symm b) := by
  simp only [mapLaw, FinDist.bind_w, FinDist.pure]
  have he (a : A) : b = e a ↔ a = e.symm b := by
    constructor
    · intro h
      exact (e.symm_apply_apply a).symm.trans (congrArg e.symm h.symm)
    · intro h
      simp only [h, Equiv.apply_symm_apply]
  simp_rw [he, mul_ite, mul_one, mul_zero]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Bit vectors and successful-coin subsets describe the same finite space. -/
def bitsEquivFinset : (K → Bool) ≃ Finset K where
  toFun ω := Finset.univ.filter (fun k => ω k = true)
  invFun s k := decide (k ∈ s)
  left_inv ω := by
    funext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.decide_eq_true]
  right_inv s := by ext k; simp only [decide_eq_true_eq, Finset.subset_univ,
      Finset.filter_mem_eq_of_subset]

end
end ZeroFreeness

end

/-! ### Transplanted module `ZeroFreeness.Coupling.Vigoda.ActivationLaw` (`ZeroFreeness/Coupling/Vigoda/ActivationLaw.lean`) -/

section

/-! The common independent coins have exactly the soft kernel's activation
marginals; root-local compatibility is inherited from the concrete model. -/

namespace ZeroFreeness

open PottsCI PottsCI.FinDist PottsCI.Vigoda
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
set_option maxHeartbeats 1200000

variable {V C : Type*} [Fintype V] [Fintype C]

def activatedBits (I : PinningData V C) (X : V → C)
    (ω : I.Constraint → Bool) (k : I.Constraint) : Bool :=
  ω k && decide (I.constraintSatisfied X k)

def activatedSet (I : PinningData V C) (X : V → C)
    (ω : I.Constraint → Bool) : Finset I.Constraint :=
  bitsEquivFinset (activatedBits I X ω)

@[simp] theorem mem_activatedSet (I : PinningData V C) (X : V → C)
    (ω : I.Constraint → Bool) (k : I.Constraint) :
    k ∈ activatedSet I X ω ↔ ω k = true ∧ I.constraintSatisfied X k := by
  simp only [activatedSet, bitsEquivFinset, Equiv.coe_fn_mk, activatedBits, Bool.and_eq_true,
    decide_eq_true_eq, Finset.mem_filter, Finset.mem_univ, true_and]

theorem activatedSet_eq_fromBits (I : PinningData V C) (X : V → C)
    (ω : I.Constraint → Bool) :
    activatedSet I X ω = activeSetFromBits I (bitsEquivFinset ω) X := by
  ext k
  simp only [mem_activatedSet, bitsEquivFinset, Equiv.coe_fn_mk, mem_activeSetFromBits,
    Finset.mem_filter, Finset.mem_univ, true_and]

omit [Fintype C] in
/-- Each coordinate's acceptance law is its joint constraint factor divided
by the original spin factor. Unsatisfied constraints are never activated. -/
theorem activation_coordinate_weight (I : PinningData V C) (X : V → C)
    (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) (A : Finset I.Constraint) (k : I.Constraint) :
    (mapLaw (bernoulliLaw (1 - x) ⟨by linarith, by linarith⟩)
      (fun b => b && decide (I.constraintSatisfied X k))).w (decide (k ∈ A)) =
      (if k ∈ A then I.activationFactor x X k else x) / I.constraintFactor x X k := by
  by_cases hs : I.constraintSatisfied X k <;> by_cases ha : k ∈ A <;>
    simp [mapLaw, FinDist.bind_w, FinDist.pure, bernoulliLaw,
      PinningData.activationFactor, PinningData.constraintFactor, hs, ha, hx0.ne']

/-- The deterministic active-set map of independent common coins has the
exact conditional law used in the concrete soft Vigoda transition. -/
theorem activatedSet_law (I : PinningData V C) (X : V → C)
    (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    mapLaw (commonCoinLaw (K := I.Constraint) (1 - x) ⟨by linarith, by linarith⟩)
      (activatedSet I X) = I.activeLawGivenSpin x hx0 hx1 X := by
  let ht : 1 - x ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  let p := commonCoinLaw (K := I.Constraint) (1 - x) ht
  let f : I.Constraint → Bool → Bool :=
    fun k b => b && decide (I.constraintSatisfied X k)
  have hm : mapLaw p (fun ω k => f k (ω k)) =
      productLaw (fun k => mapLaw (bernoulliLaw (1 - x) ht) (f k)) :=
    map_productLaw (fun _ : I.Constraint => bernoulliLaw (1 - x) ht) f
  have hcomp : mapLaw p (activatedSet I X) =
      mapLaw (productLaw (fun k => mapLaw (bernoulliLaw (1 - x) ht) (f k)))
        bitsEquivFinset := by
    calc
      _ = mapLaw (mapLaw p (fun ω k => f k (ω k))) bitsEquivFinset :=
        (mapLaw_comp p (fun ω k => f k (ω k)) bitsEquivFinset).symm
      _ = _ := congrArg (fun law : FinDist (I.Constraint → Bool) =>
          mapLaw law bitsEquivFinset) hm
  change mapLaw p (activatedSet I X) = _
  rw [hcomp]
  apply FinDist.ext
  funext A
  rw [mapLaw_equiv_w]
  change (∏ k : I.Constraint,
    (mapLaw (bernoulliLaw (1 - x) ht)
      (fun b => b && decide (I.constraintSatisfied X k))).w (decide (k ∈ A))) = _
  simp_rw [activation_coordinate_weight I X x hx0 hx1 A]
  rw [Finset.prod_div_distrib, ← I.weight_eq_constraintProduct]
  have hn : (∏ k : I.Constraint, if k ∈ A then I.activationFactor x X k else x) =
      I.activeSetWeight x X A := by
    simp only [Finset.prod_ite, Finset.subset_univ, Finset.filter_mem_eq_of_subset,
      Finset.filter_not, Finset.prod_const, PinningData.activeSetWeight]
  rw [hn, I.activeSetWeight_eq_jointActiveWeight]
  rfl

theorem activatedSet_rootLocal (I : PinningData V C) (X Y : V → C)
    (ω : I.Constraint → Bool) (v : V) (a b : C)
    (hXa : X v = a) (hYb : Y v = b) (hab : a ≠ b)
    (hagree : ∀ u, u ≠ v → X u = Y u) :
    RootLocalPair (activeHardListInstance I (activatedSet I X ω))
      (activeHardListInstance I (activatedSet I Y ω)) X Y v a b := by
  rw [activatedSet_eq_fromBits, activatedSet_eq_fromBits]
  exact rootLocalPair_activeSetFromBits I _ X Y v a b hXa hYb hab hagree

end
end ZeroFreeness

end

/-! ### Transplanted module `ZeroFreeness.Coupling.Vigoda.ActivationAverage` (`ZeroFreeness/Coupling/Vigoda/ActivationAverage.lean`) -/

section

/-! Expected active degrees and the passage from the conditional hard
estimate to the concrete soft-row contraction. -/

namespace ZeroFreeness
open PottsCI PottsCI.FinDist PottsCI.Vigoda
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section

theorem expectReal_sum {S J : Type*} [Fintype S] [Fintype J]
    (p : FinDist S) (f : J → S → ℝ) :
    expectReal p (fun s => ∑ j, f j s) = ∑ j, expectReal p (f j) := by
  simp only [expectReal, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem expectReal_sub {S : Type*} [Fintype S] (p : FinDist S) (f g : S → ℝ) :
    expectReal p (fun s => f s - g s) = expectReal p f - expectReal p g := by
  simp only [expectReal, mul_sub, Finset.sum_sub_distrib]

theorem expectReal_add {S : Type*} [Fintype S] (p : FinDist S) (f g : S → ℝ) :
    expectReal p (fun s => f s + g s) = expectReal p f + expectReal p g := by
  simp only [expectReal, mul_add, Finset.sum_add_distrib]

theorem expectReal_mul_const {S : Type*} [Fintype S] (p : FinDist S)
    (f : S → ℝ) (c : ℝ) : expectReal p (fun s => c * f s) = c * expectReal p f := by
  unfold expectReal
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  ring

variable {V C : Type*} [Fintype V] [Fintype C]

/-- The physical free-edge constraint corresponding to a root neighbour. -/
def rootFreeConstraint (I : PinningData V C) (v : V) (u : I.graph.neighborSet v) :
    I.Constraint := Sum.inl ⟨s(v, u.1), by
      rw [SimpleGraph.mem_edgeFinset]
      exact u.2⟩

end
end ZeroFreeness

end

/-! ### Transplanted module `ZeroFreeness.Coupling.Vigoda.Endgame` (`ZeroFreeness/Coupling/Vigoda/Endgame.lean`) -/

section

/-!
# The child--middle endgame for the near-Vigoda coupling estimate

This file formalizes only the algebraic endgame of the near-Vigoda argument.
In particular, `hcomponentA` and `hcomponentB` below are explicit hypotheses:
they are the one-step component-coupling estimates for adjacent configurations.
No component coupling, and hence no near-Vigoda parameter region by itself, is
proved in this file.

From those local inputs, path coupling gives contraction for arbitrary starting
laws.  Stationary comparison then bounds each child law against the common
middle law, and the triangle inequality bounds the two child laws.
-/

namespace PottsCI
namespace Vigoda

open FinDist

variable {V : Type*} {C : Type*}
variable [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]

/-! ## The near-Vigoda constants -/

end Vigoda
end PottsCI

end

/-! ### Transplanted module `ZeroFreeness.Coupling.Foundations.EndpointContinuity` (`ZeroFreeness/Coupling/Foundations/EndpointContinuity.lean`) -/

section

/-!
# Endpoint continuity on finite state spaces

This file isolates the finite-state limiting argument used when a positive-
temperature coupling estimate is sent to the hard endpoint.  A family of
nonnegative, unnormalised weights that converges pointwise and whose limiting
partition sum is positive has normalized laws converging pointwise and in
`ℓ¹`.  For every bounded nonnegative transport cost, the corresponding
optimal transport cost then converges to zero.

All statements are formulated for an arbitrary filter.  Taking the filter to
be `𝓝 t₀` gives continuity at a real endpoint; taking a one-sided neighbourhood
filter gives the corresponding one-sided limit.
-/

namespace PottsCI

open Finset Filter Topology

variable {S : Type*} [Fintype S]

namespace FinDist

/-- The `ℓ¹` distance between the mass functions of two finite
distributions. -/
def l1Distance (μ ν : FinDist S) : ℝ := ∑ x, |μ.w x - ν.w x|

@[simp]
lemma l1Distance_self (μ : FinDist S) : l1Distance μ μ = 0 := by
  simp only [l1Distance, sub_self, abs_zero, sum_const_zero]

lemma l1Distance_comm (μ ν : FinDist S) : l1Distance μ ν = l1Distance ν μ := by
  unfold l1Distance
  refine Finset.sum_congr rfl fun x _ => ?_
  exact abs_sub_comm _ _

section FilterLimits

variable {α : Type*} {l : Filter α}

/-- On a finite state space, pointwise convergence of probability masses
implies convergence in `ℓ¹`. -/
theorem tendsto_l1Distance_of_pointwise (μ : α → FinDist S) (μ₀ : FinDist S)
    (hμ : ∀ x, Tendsto (fun a => (μ a).w x) l (𝓝 (μ₀.w x))) :
    Tendsto (fun a => l1Distance (μ a) μ₀) l (𝓝 0) := by
  have hpoint : ∀ x : S,
      Tendsto (fun a => |(μ a).w x - μ₀.w x|) l (𝓝 0) := by
    intro x
    have hconst : Tendsto (fun _ : α => μ₀.w x) l (𝓝 (μ₀.w x)) :=
      tendsto_const_nhds
    simpa only [sub_self, abs_zero] using ((hμ x).sub hconst).abs
  have hsum := tendsto_finsetSum (Finset.univ : Finset S) fun x _ => hpoint x
  simpa only [l1Distance, sum_const_zero] using hsum

/-- The left-handed version of `tendsto_l1Distance_of_pointwise`. -/
theorem tendsto_l1Distance_of_pointwise_left (μ : α → FinDist S) (μ₀ : FinDist S)
    (hμ : ∀ x, Tendsto (fun a => (μ a).w x) l (𝓝 (μ₀.w x))) :
    Tendsto (fun a => l1Distance μ₀ (μ a)) l (𝓝 0) := by
  have hright := tendsto_l1Distance_of_pointwise μ μ₀ hμ
  have heq : (fun a => l1Distance μ₀ (μ a)) =
      (fun a => l1Distance (μ a) μ₀) := by
    funext a
    exact l1Distance_comm _ _
  rw [heq]
  exact hright

/-- Pointwise convergence of finite probability masses implies convergence in
every Wasserstein cost that is nonnegative, zero on the diagonal, and
uniformly bounded. -/
theorem tendsto_W_of_pointwise [DecidableEq S] {d : S → S → ℝ} {B : ℝ}
    (hd : ∀ x y, 0 ≤ d x y) (hd0 : ∀ x, d x x = 0)
    (hB : ∀ x y, d x y ≤ B) (μ : α → FinDist S) (μ₀ : FinDist S)
    (hμ : ∀ x, Tendsto (fun a => (μ a).w x) l (𝓝 (μ₀.w x))) :
    Tendsto (fun a => W d (μ a) μ₀) l (𝓝 0) := by
  have hl1 := tendsto_l1Distance_of_pointwise μ μ₀ hμ
  have hu : Tendsto (fun a => B * l1Distance (μ a) μ₀ / 2) l (𝓝 0) := by
    simpa only [mul_zero, zero_div] using (hl1.const_mul B).div_const 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hu ?_ ?_
  · exact Filter.Eventually.of_forall fun a => W_nonneg hd
  · exact Filter.Eventually.of_forall fun a =>
      W_le_half_l1 hd hd0 hB (μ a) μ₀

/-- The left-handed counterpart of `tendsto_W_of_pointwise`: the endpoint law
may occur in the first marginal of the transport cost. -/
theorem tendsto_W_left_of_pointwise [DecidableEq S] {d : S → S → ℝ} {B : ℝ}
    (hd : ∀ x y, 0 ≤ d x y) (hd0 : ∀ x, d x x = 0)
    (hB : ∀ x y, d x y ≤ B) (μ : α → FinDist S) (μ₀ : FinDist S)
    (hμ : ∀ x, Tendsto (fun a => (μ a).w x) l (𝓝 (μ₀.w x))) :
    Tendsto (fun a => W d μ₀ (μ a)) l (𝓝 0) := by
  have hl1 := tendsto_l1Distance_of_pointwise_left μ μ₀ hμ
  have hu : Tendsto (fun a => B * l1Distance μ₀ (μ a) / 2) l (𝓝 0) := by
    simpa only [mul_zero, zero_div] using (hl1.const_mul B).div_const 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hu ?_ ?_
  · exact Filter.Eventually.of_forall fun a => W_nonneg hd
  · exact Filter.Eventually.of_forall fun a =>
      W_le_half_l1 hd hd0 hB μ₀ (μ a)

/-- A uniform finite-temperature transport bound survives a finite-state
endpoint limit.  This is the final closure step used for coupling
independence at a hard endpoint. -/
theorem W_le_of_pointwise_limits [DecidableEq S] [l.NeBot]
    {d : S → S → ℝ} {B C : ℝ}
    (hd : ∀ x y, 0 ≤ d x y) (hd0 : ∀ x, d x x = 0)
    (htri : ∀ x y z, d x z ≤ d x y + d y z)
    (hB : ∀ x y, d x y ≤ B)
    (μ ν : α → FinDist S) (μ₀ ν₀ : FinDist S)
    (hμ : ∀ x, Tendsto (fun a => (μ a).w x) l (𝓝 (μ₀.w x)))
    (hν : ∀ x, Tendsto (fun a => (ν a).w x) l (𝓝 (ν₀.w x)))
    (hC : ∀ᶠ a in l, W d (μ a) (ν a) ≤ C) :
    W d μ₀ ν₀ ≤ C := by
  have hleft := tendsto_W_left_of_pointwise hd hd0 hB μ μ₀ hμ
  have hright := tendsto_W_of_pointwise hd hd0 hB ν ν₀ hν
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hleftSmall : ∀ᶠ a in l, W d μ₀ (μ a) < ε / 2 :=
    (tendsto_order.mp hleft).2 (ε / 2) (half_pos hε)
  have hrightSmall : ∀ᶠ a in l, W d (ν a) ν₀ < ε / 2 :=
    (tendsto_order.mp hright).2 (ε / 2) (half_pos hε)
  have hfinal : ∀ᶠ a in l, W d μ₀ ν₀ ≤ C + ε := by
    filter_upwards [hleftSmall, hC, hrightSmall] with a hLa hCa hRa
    have hfirst := W_triangle hd hd hd htri μ₀ (μ a) ν₀
    have hsecond := W_triangle hd hd hd htri (μ a) (ν a) ν₀
    linarith
  exact (Filter.Eventually.exists hfinal).choose_spec

end FilterLimits

/-! The following wrappers spell out the most common application: a real
parameter tends to an endpoint `t₀`. -/

end FinDist

end PottsCI

end

/-! ### Transplanted module `ZeroFreeness.Potts.Model.Real.Endpoint` (`ZeroFreeness/Potts/Model/Real/Endpoint.lean`) -/

section

/-!
# The hard endpoint of the finite Potts model

The antiferromagnetic Potts weights are nonnegative only on the half-line
`[0, ∞)`.  Accordingly, this file treats the temperature parameter as an
element of the subtype `Set.Ici (0 : ℝ)`, rather than asserting a false
two-sided probabilistic continuation through the hard endpoint.

For a pinned finite instance satisfying the elementary hard-feasibility
assumptions, we prove that its unnormalised weights, partition function, and
normalised Gibbs law converge as `x →0` inside this subtype.  The final
theorem packages the usual endpoint-closure step for a uniform
finite-temperature Wasserstein bound.
-/

namespace PottsCI

open Finset Filter Topology

attribute [local instance] Classical.propDecidable

variable {V : Type*} {C : Type*}
variable [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]

namespace PinningData

/-- The physically relevant, nonnegative Potts parameters. -/
abbrev NonnegativeParameter : Type := Set.Ici (0 : ℝ)

/-- The hard endpoint, regarded as a point of the nonnegative half-line. -/
def hardParameter : NonnegativeParameter := ⟨0, by simp⟩

@[simp]
lemma coe_hardParameter : (hardParameter : ℝ) = 0 := rfl

variable (I : PinningData V C)

/-- The Potts weight family on its nonnegative parameter domain. -/
noncomputable def nonnegativeWeight (x : NonnegativeParameter) (σ : V → C) : ℝ :=
  I.weight (x : ℝ) σ

/-- The pinned partition function on its nonnegative parameter domain. -/
noncomputable def nonnegativePartition (x : NonnegativeParameter) : ℝ :=
  I.partition (x : ℝ)

/-- The normalized Gibbs family on `[0, ∞)`.  Hard feasibility is included
in the arguments so that positivity at `x = 0` is explicit. -/
noncomputable def nonnegativeGibbs [Nonempty C] {Δ : ℕ}
    (hdegree : I.DegreeBound Δ) (hcolours : Δ + 2 ≤ Fintype.card C)
    (x : NonnegativeParameter) : FinDist (V → C) :=
  I.gibbs (x : ℝ) x.property (I.partition_pos x.property hdegree hcolours)

/-- The normalized hard-colouring law. -/
noncomputable def hardGibbs [Nonempty C] {Δ : ℕ}
    (hdegree : I.DegreeBound Δ) (hcolours : Δ + 2 ≤ Fintype.card C) :
    FinDist (V → C) :=
  I.gibbs 0 le_rfl (I.partition_zero_pos hdegree hcolours)

/-! ## Continuity of the concrete Potts weights -/

omit [DecidableEq V] [Fintype C] in
lemma continuous_weight (σ : V → C) : Continuous (fun x : ℝ => I.weight x σ) := by
  unfold weight
  apply Continuous.mul
  · continuity
  · apply continuous_finsetProd
    intro e _
    induction e using Sym2.ind with
    | _ u v =>
      change Continuous (fun x : ℝ => if σ u = σ v then x else 1)
      split <;> continuity

lemma continuous_partition : Continuous I.partition := by
  unfold partition
  apply continuous_finsetSum
  intro σ _
  exact I.continuous_weight σ

omit [DecidableEq V] [Fintype C] in
/-- Every concrete Potts weight converges to its hard value along the
nonnegative half-line. -/
theorem tendsto_nonnegativeWeight_hard (σ : V → C) :
    Tendsto (fun x : NonnegativeParameter => I.nonnegativeWeight x σ)
      (nhds hardParameter) (nhds (I.weight 0 σ)) := by
  exact (I.continuous_weight σ).continuousAt.comp
    continuous_subtype_val.continuousAt

/-- The partition function converges to the hard partition function along the
nonnegative half-line. -/
theorem tendsto_nonnegativePartition_hard :
    Tendsto I.nonnegativePartition (nhds hardParameter) (nhds (I.partition 0)) := by
  exact I.continuous_partition.continuousAt.comp continuous_subtype_val.continuousAt

/-! ## Convergence of the normalized law -/

@[simp]
lemma nonnegativeGibbs_apply [Nonempty C] {Δ : ℕ}
    (hdegree : I.DegreeBound Δ) (hcolours : Δ + 2 ≤ Fintype.card C)
    (x : NonnegativeParameter) (σ : V → C) :
    (I.nonnegativeGibbs hdegree hcolours x).w σ =
      I.nonnegativeWeight x σ / I.nonnegativePartition x := rfl

@[simp]
lemma hardGibbs_apply [Nonempty C] {Δ : ℕ}
    (hdegree : I.DegreeBound Δ) (hcolours : Δ + 2 ≤ Fintype.card C)
    (σ : V → C) :
    (I.hardGibbs hdegree hcolours).w σ = I.weight 0 σ / I.partition 0 := rfl

/-- Pointwise convergence of every probability mass to the hard Gibbs law. -/
theorem tendsto_nonnegativeGibbs_apply [Nonempty C] {Δ : ℕ}
    (hdegree : I.DegreeBound Δ) (hcolours : Δ + 2 ≤ Fintype.card C)
    (σ : V → C) :
    Tendsto (fun x : NonnegativeParameter => (I.nonnegativeGibbs hdegree hcolours x).w σ)
      (nhds hardParameter) (nhds ((I.hardGibbs hdegree hcolours).w σ)) := by
  have hweight := I.tendsto_nonnegativeWeight_hard σ
  have hpartition := I.tendsto_nonnegativePartition_hard
  convert hweight.div hpartition (I.partition_zero_pos hdegree hcolours).ne' using 1 <;> rfl

/-! ## Closing a finite-temperature transport estimate at `x = 0` -/

/-- A uniform transport estimate at positive Potts parameters passes to the
hard endpoint.  The explicit net `x` makes this statement independent of a
particular notation for one-sided real filters: its values lie in `[0, ∞)`,
converge to `0`, and are eventually in the physical interval `(0, 1]`.

This is the concrete Potts wrapper used when a positive-temperature coupling
bound is proved first and the normalized hard children are obtained by finite-
state closure. -/
theorem hard_W_le_of_positive_parameter_bound [Nonempty C]
    (J : PinningData V C) {Δ : ℕ}
    (hdegreeI : I.DegreeBound Δ) (hdegreeJ : J.DegreeBound Δ)
    (hcolours : Δ + 2 ≤ Fintype.card C)
    {A : Type*} {l : Filter A} [l.NeBot]
    (x : A → NonnegativeParameter)
    (hx : Tendsto x l (nhds hardParameter))
    (hxpos : ∀ᶠ a in l, 0 < (x a : ℝ))
    (hxunit : ∀ᶠ a in l, (x a : ℝ) ≤ 1)
    {d : (V → C) → (V → C) → ℝ} {B K : ℝ}
    (hd : ∀ σ τ, 0 ≤ d σ τ) (hd0 : ∀ σ, d σ σ = 0)
    (htri : ∀ σ τ υ, d σ υ ≤ d σ τ + d τ υ)
    (hB : ∀ σ τ, d σ τ ≤ B)
    (hsoft : ∀ y : NonnegativeParameter, 0 < (y : ℝ) → (y : ℝ) ≤ 1 →
      FinDist.W d (I.nonnegativeGibbs hdegreeI hcolours y)
        (J.nonnegativeGibbs hdegreeJ hcolours y) ≤ K) :
    FinDist.W d (I.hardGibbs hdegreeI hcolours)
      (J.hardGibbs hdegreeJ hcolours) ≤ K := by
  apply FinDist.W_le_of_pointwise_limits (l := l) hd hd0 htri hB
    (fun a => I.nonnegativeGibbs hdegreeI hcolours (x a))
    (fun a => J.nonnegativeGibbs hdegreeJ hcolours (x a))
    (I.hardGibbs hdegreeI hcolours) (J.hardGibbs hdegreeJ hcolours)
  · intro σ
    exact (I.tendsto_nonnegativeGibbs_apply hdegreeI hcolours σ).comp hx
  · intro σ
    exact (J.tendsto_nonnegativeGibbs_apply hdegreeJ hcolours σ).comp hx
  · filter_upwards [hxpos, hxunit] with a hapos haunit
    exact hsoft (x a) hapos haunit

end PinningData

end PottsCI

end

/-! ### Transplanted module `ZeroFreeness.Potts.Model.Real.Pinning` (`ZeroFreeness/Potts/Model/Real/Pinning.lean`) -/

section

/-!
# Partial colourings and their induced Potts instances

This file gives the phrase "pin a set of vertices" a literal finite meaning.
A partial colouring consists of a finite domain together with a colour on the
subtype of vertices belonging to that domain.  Its unpinned vertices form the
complementary subtype.  Restricting a graph to those vertices and counting the
colours on adjacent pinned vertices produces `PinningData` from
`PottsCI.Potts.Model`.
-/

namespace PottsCI

open Finset

attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false

variable {V : Type*} {C : Type*}
variable [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]

/-- A colouring of an explicitly specified finite set of vertices.  In
particular, `colour` has no irrelevant values outside `domain`. -/
structure PartialColouring (V C : Type*) [DecidableEq V] where
  domain : Finset V
  colour : domain → C

namespace PartialColouring

variable (tau : PartialColouring V C)

/-- The set of vertices not fixed by the partial colouring. -/
def freeSet : Set V := {v | v ∉ tau.domain}

/-- The type of vertices not fixed by the partial colouring. -/
abbrev FreeVertex := tau.freeSet

/-- The graph induced by the vertices outside the pinning domain. -/
def freeGraph (G : SimpleGraph V) : SimpleGraph tau.FreeVertex :=
  G.induce tau.freeSet

/-- Pinned neighbours of `u`, regarded as vertices of the domain subtype. -/
noncomputable def pinnedNeighbours (G : SimpleGraph V) (u : tau.FreeVertex) : Finset tau.domain :=
  Finset.univ.filter fun v ↦ G.Adj u.1 v.1

/-- The number of pinned neighbours of `u` carrying colour `c`. -/
noncomputable def boundaryCount (G : SimpleGraph V) (u : tau.FreeVertex) (c : C) : ℕ :=
  (tau.pinnedNeighbours G u).filter (fun v ↦ tau.colour v = c) |>.card

/-- The `PinningData` canonically induced by a graph and a partial colouring. -/
noncomputable def toPinningData (G : SimpleGraph V) : PinningData tau.FreeVertex C where
  graph := tau.freeGraph G
  boundaryCount := tau.boundaryCount G

@[simp]
lemma toPinningData_graph (G : SimpleGraph V) :
    (tau.toPinningData G).graph = tau.freeGraph G := rfl

@[simp]
lemma toPinningData_boundaryCount (G : SimpleGraph V) (u : tau.FreeVertex) (c : C) :
    (tau.toPinningData G).boundaryCount u c = tau.boundaryCount G u c := rfl

lemma sum_boundaryCount (G : SimpleGraph V) (u : tau.FreeVertex) :
    ∑ c, tau.boundaryCount G u c = (tau.pinnedNeighbours G u).card := by
  unfold boundaryCount
  simpa using
    (Finset.sum_card_fiberwise_eq_card_filter (tau.pinnedNeighbours G u)
      (Finset.univ : Finset C) tau.colour)

lemma map_pinnedNeighbours (G : SimpleGraph V) (u : tau.FreeVertex) :
    (tau.pinnedNeighbours G u).map (Function.Embedding.subtype _) =
      (G.neighborFinset u.1).filter (fun v ↦ v ∈ tau.domain) := by
  ext v
  simp only [pinnedNeighbours, univ_eq_attach, mem_map, mem_filter, mem_attach, true_and,
      Function.Embedding.subtype_apply, Subtype.exists, exists_and_left, exists_prop,
      exists_eq_right_right, SimpleGraph.mem_neighborFinset]

lemma card_pinnedNeighbours (G : SimpleGraph V) (u : tau.FreeVertex) :
    (tau.pinnedNeighbours G u).card =
      ((G.neighborFinset u.1).filter (fun v ↦ v ∈ tau.domain)).card := by
  rw [← tau.map_pinnedNeighbours G u, Finset.card_map]

lemma free_degree_eq_card_filter (G : SimpleGraph V) (u : tau.FreeVertex) :
    (tau.freeGraph G).degree u =
      ((G.neighborFinset u.1).filter (fun v ↦ v ∉ tau.domain)).card := by
  change ((tau.freeGraph G).neighborFinset u).card = _
  apply Finset.card_bij (fun v _ ↦ v.1)
  · intro v hv
    refine Finset.mem_filter.mpr ⟨?_, v.2⟩
    rw [SimpleGraph.mem_neighborFinset] at hv ⊢
    exact hv
  · intro v _ w _ heq
    exact Subtype.ext heq
  · intro v hv
    refine ⟨⟨v, (Finset.mem_filter.mp hv).2⟩, ?_, rfl⟩
    rw [SimpleGraph.mem_neighborFinset]
    exact (G.mem_neighborFinset u.1 v).mp (Finset.mem_filter.mp hv).1

/-- Every original neighbour of a free vertex contributes exactly once:
either as a free edge or as one boundary occurrence. -/
lemma constraintDegree_eq_degree (G : SimpleGraph V) (u : tau.FreeVertex) :
    (tau.toPinningData G).constraintDegree u = G.degree u.1 := by
  rw [PinningData.constraintDegree]
  change (tau.freeGraph G).degree u + ∑ c, tau.boundaryCount G u c = G.degree u.1
  rw [tau.sum_boundaryCount G u,
    tau.card_pinnedNeighbours G u, tau.free_degree_eq_card_filter G u,
    ← SimpleGraph.card_neighborFinset_eq_degree]
  simpa only [SimpleGraph.card_neighborFinset_eq_degree,
      Decidable.not_not] using (Finset.card_filter_add_card_filter_not
    (s := G.neighborFinset u.1) (p := fun v ↦ v ∉ tau.domain))

/-! ## The free child weight -/

/-! ## Comparison with the Potts weight on the original graph -/

end PartialColouring

end PottsCI

end

/-! ### Transplanted module `ZeroFreeness.Potts.Model.PottsModel` (`ZeroFreeness/Potts/Model/PottsModel.lean`) -/

section

/-!
# Complex normalized pinned Potts polynomials

The finite graph and arbitrary partial-colouring semantics are those of
`PottsCI.Potts.Pinning`.  In particular no properness hypothesis is imposed on
the pinned domain, and normalization is defined by omitting pinned-only
conflicts, never by division by the activity.  This file adds genuine complex
polynomials and strengthens the inherited hard-feasibility bound to `q ≥ Δ+1`.
-/

namespace ZeroFreeness.Potts

open Finset PottsCI

attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false

variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]

end ZeroFreeness.Potts

end

/-! ### Transplanted module `ZeroFreeness.Coupling.Vigoda.CouplingIndependence` (`ZeroFreeness/Coupling/Vigoda/CouplingIndependence.lean`) -/

section

/-!
# The stationary-comparison endgame for Potts coupling independence

The analytic and probabilistic implication from adjacent-state contraction
and boundary perturbation estimates to coupling independence is proved here.
The one-step contraction and boundary estimates are explicit hypotheses;
they must be supplied by the concrete Vigoda coupling construction.
-/

namespace ZeroFreeness

open scoped BigOperators
open PottsCI PottsCI.FinDist

attribute [local instance] Classical.propDecidable

noncomputable section

variable {V C : Type*} [Fintype V] [Fintype C]

/-- Empty remaining vertex sets require no transition-kernel construction. -/
theorem W_ham_eq_zero_of_isEmpty [IsEmpty V] (μ ν : FinDist (V → C)) :
    W ham μ ν = 0 := by
  apply le_antisymm
  · exact W_le_bound ham_nonneg (fun σ τ => by simp only [ham, hamCard, ne_eq, Finset.univ_eq_empty,
      Finset.filter_empty, Finset.card_empty, CharP.cast_eq_zero, Std.le_refl])
  · exact W_nonneg ham_nonneg

/-- At activity one all pinned Potts instances on the same free set have the
same Gibbs law. -/
theorem gibbs_one_eq [Nonempty C] (I J : PinningData V C)
    (hI : 0 < I.partition 1) (hJ : 0 < J.partition 1) :
    I.gibbs 1 (by norm_num) hI = J.gibbs 1 (by norm_num) hJ := by
  have hweight (K : PinningData V C) (σ : V → C) : K.weight 1 σ = 1 := by
    unfold PinningData.weight
    simp only [one_pow, Finset.prod_const_one, one_mul]
    apply Finset.prod_eq_one
    intro e he
    induction e using Sym2.ind with
    | _ u v => simp only [PinningData.edgeFactor_mk, ite_self]
  have hpartition (K : PinningData V C) :
      K.partition 1 = Fintype.card (V → C) := by
    simp only [PinningData.partition, hweight, Finset.sum_const, Finset.card_univ, Fintype.card_pi,
        Finset.prod_const, nsmul_eq_mul, Nat.cast_pow, mul_one]
  apply FinDist.ext
  funext σ
  simp only [PinningData.gibbs, hweight, hpartition, Fintype.card_pi, Finset.prod_const,
      Finset.card_univ, Nat.cast_pow, one_div]

theorem W_ham_gibbs_one [Nonempty C] (I J : PinningData V C)
    (hI : 0 < I.partition 1) (hJ : 0 < J.partition 1) :
    W ham (I.gibbs 1 (by norm_num) hI) (J.gibbs 1 (by norm_num) hJ) = 0 := by
  rw [gibbs_one_eq I J hI hJ]
  exact W_self ham_nonneg ham_self _

open Filter Topology

/-- A concrete sequence of positive physical activities tending to zero. -/
def hardApproach (n : ℕ) : PinningData.NonnegativeParameter :=
  ⟨1 / ((n : ℝ) + 1), by change 0 ≤ 1 / ((n : ℝ) + 1); positivity⟩

theorem hardApproach_pos (n : ℕ) : 0 < (hardApproach n : ℝ) := by
  change 0 < 1 / ((n : ℝ) + 1)
  positivity

theorem hardApproach_le_one (n : ℕ) : (hardApproach n : ℝ) ≤ 1 := by
  change 1 / ((n : ℝ) + 1) ≤ 1
  apply (div_le_one (by positivity : 0 < (n : ℝ) + 1)).2
  linarith [Nat.cast_nonneg (α := ℝ) n]

theorem tendsto_hardApproach :
    Tendsto hardApproach atTop (nhds PinningData.hardParameter) := by
  apply tendsto_subtype_rng.2
  exact tendsto_one_div_add_atTop_nhds_zero_nat

end

end ZeroFreeness

end

/-! ### Transplanted module `ZeroFreeness.Coupling.Vigoda.HardCouplingInput` (`ZeroFreeness/Coupling/Vigoda/HardCouplingInput.lean`) -/

section

/-!
# The conditional hard-coupling estimate

The proposition below concerns the concrete hard flip kernels obtained
from the same activation coins. From it, all activation averaging and
soft adjacent-state contraction are already theorems.
-/

namespace ZeroFreeness

open scoped BigOperators
open PottsCI PottsCI.FinDist PottsCI.Vigoda
attribute [local instance] Classical.propDecidable

noncomputable section

variable {V C : Type*} [Fintype V] [Fintype C] [Nonempty V] [Nonempty C]

omit [Fintype C] [Nonempty V] [Nonempty C] in
/-- The unique disagreement vertex needed by the hard local estimate is
extracted from Hamming adjacency, rather than imposed as another assumption. -/
theorem exists_unique_disagreement {X Y : V → C} (hXY : hamCard X Y = 1) :
    ∃ v, X v ≠ Y v ∧ ∀ u, u ≠ v → X u = Y u := by
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hXY
  have hvXY : X v ≠ Y v := by
    have hm : v ∈ Finset.univ.filter (fun u => X u ≠ Y u) := by rw [hv]; simp only [Finset.mem_singleton]
    exact (Finset.mem_filter.mp hm).2
  refine ⟨v, hvXY, ?_⟩
  intro u huv
  by_contra hneq
  have hm : u ∈ Finset.univ.filter (fun u => X u ≠ Y u) := by simp only [ne_eq, Finset.mem_filter,
      Finset.mem_univ, hneq, not_false_eq_true, and_self]
  rw [hv] at hm
  exact huv (Finset.mem_singleton.mp hm)

end

end ZeroFreeness

end

/-! ### Transplanted module `ZeroFreeness.Coupling.CV.Geometry` (`ZeroFreeness/Coupling/CV/Geometry.lean`) -/

section

/-! The actual geometric CV score and its metric comparison. The blocker count
uses each free edge once and retains every labelled boundary occurrence. -/
namespace ZeroFreeness.Appendix.CV
open PottsCI
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
local instance (priority := 2000) cVGeometryDecidableEq (α : Type*) : DecidableEq α := Classical.decEq α
variable {V C : Type*} [Fintype V] [Fintype C]

/-- Union blockers of the two endpoint configurations, excluding the incidence edge. -/
def blockerCount (I : PinningData V C) (X Y : V → C) (v w : V) : ℕ :=
  ((I.graph.neighborFinset w).filter fun s => s ≠ v ∧
    (X s = X v ∨ X s = Y v ∨ Y s = X v ∨ Y s = Y v)).card +
    ∑ c ∈ (Finset.univ.filter fun c => c = X v ∨ c = Y v), I.boundaryCount w c

/-- The summand belonging to one output disagreement. -/
def vertexScore (I : PinningData V C) (x : ℝ) (X Y : V → C) (v : V) : ℝ :=
  ∑ w ∈ I.graph.neighborFinset v,
    if X w = Y w ∧ X w ≠ X v ∧ X w ≠ Y v then
      (1 - x) * x ^ blockerCount I X Y v w else 0

/-- The appendix's output-score double sum. -/
def outputScore (I : PinningData V C) (x : ℝ) (X Y : V → C) : ℝ :=
  ∑ v, if X v ≠ Y v then vertexScore I x X Y v else 0

/-- The direct one-coordinate edge length. Values at nonadjacent pairs are
irrelevant to the shortest-path construction. -/
def edgeLength (I : PinningData V C) (x : ℝ) (X Y : V → C) : ℝ :=
  1 - (17 / (200 * Fintype.card C)) * outputScore I x X Y

def geometricMetric (I : PinningData V C) (x : ℝ) : (V → C) → (V → C) → ℝ :=
  pathMetric (edgeLength I x)

lemma vertexScore_nonneg (I : PinningData V C) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (X Y : V → C) (v : V) : 0 ≤ vertexScore I x X Y v := by
  apply Finset.sum_nonneg
  intro w _
  split
  · exact mul_nonneg (sub_nonneg.mpr hx.2) (pow_nonneg hx.1 _)
  · rfl

lemma outputScore_nonneg (I : PinningData V C) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (X Y : V → C) : 0 ≤ outputScore I x X Y := by
  apply Finset.sum_nonneg
  intro v _
  split
  · exact vertexScore_nonneg I hx X Y v
  · rfl

lemma vertexScore_le_degree (I : PinningData V C) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (X Y : V → C) (v : V) : vertexScore I x X Y v ≤ I.graph.degree v := by
  calc
    vertexScore I x X Y v ≤ ∑ _w ∈ I.graph.neighborFinset v, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro w _
      split
      · have hp : x ^ blockerCount I X Y v w ≤ 1 := pow_le_one₀ hx.1 hx.2
        calc
          (1 - x) * x ^ blockerCount I X Y v w ≤ (1 - x) * 1 :=
            mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr hx.2)
          _ ≤ 1 := by linarith [hx.1]
      · norm_num
    _ = I.graph.degree v := by simp only [Finset.sum_const,
        SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul, mul_one]

lemma outputScore_adjacent (I : PinningData V C) (x : ℝ) {X Y : V → C}
    {v : V} (hv : X v ≠ Y v) (hother : ∀ w, w ≠ v → X w = Y w) :
    outputScore I x X Y = vertexScore I x X Y v := by
  unfold outputScore
  rw [Finset.sum_eq_single v]
  · simp only [ne_eq, hv, not_false_eq_true, ↓reduceIte]
  · intro w _ hw; simp only [hother w hw, ne_eq, not_true_eq_false, ↓reduceIte]
  · simp only [Finset.mem_univ, not_true_eq_false, ne_eq, ite_not, ite_eq_left_iff,
      IsEmpty.forall_iff]

lemma edgeLength_bounds (I : PinningData V C) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    {Δ : ℕ} (hΔ : 0 < Δ) (hdegree : ∀ v, I.graph.degree v ≤ Δ)
    (hq : (1809 / 1000 : ℝ) * Δ ≤ Fintype.card C)
    (X Y : V → C) (hxy : hamCard X Y = 1) :
    metricLower ≤ edgeLength I x X Y ∧ edgeLength I x X Y ≤ 1 := by
  obtain ⟨v, hv, hother⟩ := ZeroFreeness.exists_unique_disagreement hxy
  have hq0 : (0 : ℝ) < Fintype.card C := by
    have : (0 : ℝ) < Δ := by exact_mod_cast hΔ
    linarith
  have hS0 := outputScore_nonneg I hx X Y
  have hS1 : outputScore I x X Y ≤ Δ := by
    rw [outputScore_adjacent I x hv hother]
    exact (vertexScore_le_degree I hx X Y v).trans (by exact_mod_cast hdegree v)
  have hw0 : (0 : ℝ) ≤ 17 / (200 * Fintype.card C) := by positivity
  have hsmall : (17 / (200 * (Fintype.card C : ℝ))) * Δ ≤ 85 / 1809 := by
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity : 0 < 200 * (Fintype.card C : ℝ))).mpr
    linarith
  have hS := mul_le_mul_of_nonneg_left hS1 hw0
  have hN := mul_nonneg hw0 hS0
  unfold edgeLength metricLower
  constructor <;> linarith

/-- Lemma cv-metric for the actual graph, lists, and activity-dependent scores. -/
theorem geometricMetric_comparison (I : PinningData V C) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) {Δ : ℕ} (hΔ : 0 < Δ)
    (hdegree : ∀ v, I.graph.degree v ≤ Δ)
    (hq : (1809 / 1000 : ℝ) * Δ ≤ Fintype.card C) (X Y : V → C) :
    metricLower * ham X Y ≤ geometricMetric I x X Y ∧ geometricMetric I x X Y ≤ ham X Y := by
  exact pathMetric_comparison _ (by norm_num [metricLower])
    (fun X Y h => (edgeLength_bounds I hx hΔ hdegree hq X Y h).1)
    (fun X Y h => (edgeLength_bounds I hx hΔ hdegree hq X Y h).2) X Y

theorem geometricMetric_adjacent (I : PinningData V C) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) {Δ : ℕ} (hΔ : 0 < Δ)
    (hdegree : ∀ v, I.graph.degree v ≤ Δ)
    (hq : (1809 / 1000 : ℝ) * Δ ≤ Fintype.card C) {X Y : V → C}
    (hxy : hamCard X Y = 1) : geometricMetric I x X Y = edgeLength I x X Y := by
  exact pathMetric_adjacent _ (by norm_num [metricLower]) (by norm_num [metricLower])
    (fun X Y h => (edgeLength_bounds I hx hΔ hdegree hq X Y h).1)
    (fun X Y h => (edgeLength_bounds I hx hΔ hdegree hq X Y h).2) hxy

/-- Every coordinate of an intermediate state is taken from an endpoint. -/
def Between (Z X Y : V → C) : Prop := ∀ s, Z s = X s ∨ Z s = Y s

lemma blockerCount_mono (I : PinningData V C) {X Y A B : V → C} {v w : V}
    (ha : A v = X v) (hb : B v = Y v) (hA : Between A X Y) (hB : Between B X Y) :
    blockerCount I A B v w ≤ blockerCount I X Y v w := by
  unfold blockerCount
  rw [ha, hb]
  apply Nat.add_le_add_right
  apply Finset.card_le_card
  intro s hs
  obtain ⟨hsn, hsv, hst⟩ := Finset.mem_filter.mp hs
  apply Finset.mem_filter.mpr
  refine ⟨hsn, hsv, ?_⟩
  rcases hA s with hA | hA <;> rcases hB s with hB | hB <;> simp only [hA, hB] at hst <;>
    rcases hst with h | h | h | h <;>
    first | exact Or.inl h | exact Or.inr (Or.inl h) | exact Or.inr (Or.inr (Or.inl h)) |
      exact Or.inr (Or.inr (Or.inr h))

lemma vertexScore_mono (I : PinningData V C) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    {X Y A B : V → C} {v : V}
    (ha : A v = X v) (hb : B v = Y v) (hA : Between A X Y) (hB : Between B X Y) :
    vertexScore I x X Y v ≤ vertexScore I x A B v := by
  unfold vertexScore
  apply Finset.sum_le_sum
  intro w _
  by_cases hcommon : X w = Y w ∧ X w ≠ X v ∧ X w ≠ Y v
  · have haw : A w = X w := (hA w).elim id (fun h => h.trans hcommon.1.symm)
    have hbw : B w = X w := (hB w).elim id (fun h => h.trans hcommon.1.symm)
    rw [if_pos hcommon, if_pos (by simpa only [haw, hbw, ha, ne_eq, hb, true_and] using hcommon.2)]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hx.1 hx.2 (blockerCount_mono I ha hb hA hB))
      (sub_nonneg.mpr hx.2)
  · rw [if_neg hcommon]
    split
    · exact mul_nonneg (sub_nonneg.mpr hx.2) (pow_nonneg hx.1 _)
    · rfl

/-- The union-blocker score can only increase when an endpoint path is split
at a configuration whose coordinates come from the two endpoints. -/
theorem outputScore_split (I : PinningData V C) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    {X Y Z : V → C} (hZ : Between Z X Y) :
    outputScore I x X Y ≤ outputScore I x X Z + outputScore I x Z Y := by
  unfold outputScore
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro v _
  have hX : Between X X Y := fun _ => Or.inl rfl
  have hY : Between Y X Y := fun _ => Or.inr rfl
  by_cases hxy : X v = Y v
  · have hzv : Z v = X v := (hZ v).elim id (fun h => h.trans hxy.symm)
    simp only [hxy, ne_eq, not_true_eq_false, ↓reduceIte, hzv, add_zero, Std.le_refl]
  · rcases hZ v with hzv | hzv
    · simp only [if_pos hxy, hzv, ne_eq, not_true_eq_false, if_false, zero_add]
      exact vertexScore_mono I hx hzv rfl hZ hY
    · simp only [if_pos hxy, hzv, ne_eq, not_true_eq_false, if_false, add_zero]
      exact vertexScore_mono I hx rfl hzv hX hZ

lemma exists_intermediate_between {X Y : V → C} {k : ℕ} (h : hamCard X Y = k + 1) :
    ∃ Z : V → C, hamCard X Z = 1 ∧ hamCard Z Y = k ∧ Between Z X Y := by
  have hne : (Finset.univ.filter fun u => X u ≠ Y u).Nonempty := by
    rw [← Finset.card_pos, ← hamCard, h]
    exact Nat.succ_pos k
  obtain ⟨u, hu⟩ := hne
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
  refine ⟨Function.update X u (Y u), ?_, ?_, ?_⟩
  · have hs : (Finset.univ.filter fun v => X v ≠ Function.update X u (Y u) v) = {u} := by
      ext v
      rcases eq_or_ne v u with rfl | hv
      · simp only [ne_eq, Finset.mem_filter, Finset.mem_univ, Function.update_self, hu,
          not_false_eq_true, and_self, Finset.mem_singleton]
      · simp only [ne_eq, Finset.mem_filter, Finset.mem_univ, hv, not_false_eq_true,
          Function.update_of_ne, not_true_eq_false, and_false, Finset.mem_singleton]
    rw [hamCard, hs, Finset.card_singleton]
  · have hs : (Finset.univ.filter fun v => Function.update X u (Y u) v ≠ Y v) =
        (Finset.univ.filter fun v => X v ≠ Y v).erase u := by
      ext v
      rcases eq_or_ne v u with rfl | hv
      · simp only [ne_eq, Finset.mem_filter, Finset.mem_univ, Function.update_self,
          not_true_eq_false, and_false, Finset.mem_erase, true_and, false_and]
      · simp only [ne_eq, Finset.mem_filter, Finset.mem_univ, hv, not_false_eq_true,
          Function.update_of_ne, true_and, Finset.mem_erase]
    rw [hamCard, hs, Finset.card_erase_of_mem (by simpa only [ne_eq, Finset.mem_filter,
        Finset.mem_univ, true_and] using hu), ← hamCard, h]
    simp only [add_tsub_cancel_right]
  · intro v
    by_cases hv : v = u
    · subst v; exact Or.inr (by simp only [Function.update_self])
    · exact Or.inl (Function.update_of_ne hv _ _)

lemma outputScore_self (I : PinningData V C) (x : ℝ) (X : V → C) : outputScore I x X X = 0 := by
  simp only [outputScore, ne_eq, not_true_eq_false, ↓reduceIte, Finset.sum_const_zero]

/-- The coordinate-changing path retains every endpoint-common union-blocker
credit. This is the actual path bound of Lemma cv-path. -/
theorem geometricMetric_path_upper (I : PinningData V C) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) {Δ : ℕ} (hΔ : 0 < Δ)
    (hdegree : ∀ v, I.graph.degree v ≤ Δ)
    (hq : (1809 / 1000 : ℝ) * Δ ≤ Fintype.card C) (X Y : V → C) :
    geometricMetric I x X Y ≤ ham X Y -
      (17 / (200 * Fintype.card C)) * outputScore I x X Y := by
  have hw : (0 : ℝ) ≤ 17 / (200 * Fintype.card C) := by positivity
  have hlow := fun X Y h => (edgeLength_bounds I hx hΔ hdegree hq X Y h).1
  have hex : ∀ k : ℕ, ∀ X Y : V → C, hamCard X Y = k →
      ∃ p : Route X Y, p.cost (edgeLength I x) ≤ (k : ℝ) -
        (17 / (200 * Fintype.card C)) * outputScore I x X Y := by
    intro k
    induction k with
    | zero =>
      intro X Y h
      have he := hamCard_eq_zero h
      subst Y
      exact ⟨.nil X, by simp only [Route.cost, CharP.cast_eq_zero, outputScore_self, mul_zero,
          sub_self, Std.le_refl]⟩
    | succ k ih =>
      intro X Y h
      obtain ⟨Z, hxz, hzy, hz⟩ := exists_intermediate_between h
      obtain ⟨p, hp⟩ := ih Z Y hzy
      refine ⟨.cons hxz p, ?_⟩
      have hscore := mul_le_mul_of_nonneg_left (outputScore_split I hx hz) hw
      simp only [Route.cost, edgeLength, Nat.cast_add, Nat.cast_one]
      linarith
  obtain ⟨p, hp⟩ := hex _ X Y rfl
  exact (pathMetric_le_cost _ (by norm_num [metricLower]) hlow p).trans hp

end
end ZeroFreeness.Appendix.CV

end

/-! ### Transplanted module `ZeroFreeness.Coupling.Vigoda.ActiveDegree` (`ZeroFreeness/Coupling/Vigoda/ActiveDegree.lean`) -/

section

/-! The union active degree at an adjacent pair is its actual common-coin count. -/

namespace ZeroFreeness
open PottsCI PottsCI.Vigoda
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
variable {V C : Type*} [Fintype V] [Fintype C]

omit [Fintype C] in
theorem activeGraph_le_original (I : PinningData V C) (A : Finset I.Constraint) :
    activeGraph I A ≤ I.graph := by
  intro u v h
  obtain ⟨e, _, he⟩ := h
  have hg := e.property
  rw [he, SimpleGraph.mem_edgeFinset] at hg
  exact hg

omit [Fintype C] in
theorem activeGraph_root_adj_iff (I : PinningData V C) (A : Finset I.Constraint)
    (v : V) (u : I.graph.neighborSet v) :
    (activeGraph I A).Adj v u.1 ↔ rootFreeConstraint I v u ∈ A := by
  constructor
  · rintro ⟨e, heA, heval⟩
    have heq : (Sum.inl e : I.Constraint) = rootFreeConstraint I v u :=
      congrArg Sum.inl (Subtype.ext heval)
    exact heq ▸ heA
  · intro h
    exact ⟨⟨s(v, u.1), by rw [SimpleGraph.mem_edgeFinset]; exact u.property⟩, h, rfl⟩

end
end ZeroFreeness

end

/-! ### Transplanted module `ZeroFreeness.Coupling.Vigoda.HardRegularRates` (`ZeroFreeness/Coupling/Vigoda/HardRegularRates.lean`) -/

section

/-! The rates in the scalar colour charges are the probabilities of the
actual root and opposite-side component moves, after scaling by |V||C|. -/
namespace ZeroFreeness
open PottsCI PottsCI.Vigoda PottsCI.FinDist
open RootComponentGeometry RegularColourCharge
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]
local instance regularRatesFunctionDecEq : DecidableEq (V → C) := Classical.decEq _

/-- Actual off-root outputs coincide exactly when their off-root pieces do.
This identifies incidence multiplicities with their state-level capacities. -/
lemma opposite_output_eq_iff_piece_eq
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b)
    (u w : V) (hu : u ∈ rootNeighbours FX X v c) (hw : w ∈ rootNeighbours FX X v c) :
    flipConfiguration Y (flipSet FY.graph Y u a) (Y u) a =
      flipConfiguration Y (flipSet FY.graph Y w a) (Y w) a ↔
    offRootComponent FX X v a c u = offRootComponent FX X v a c w := by
  have huc : Y u = c := (h.agree_off_root u (rootNeighbour_ne_root hu)).symm.trans
    (mem_rootNeighbours.mp hu).2
  have hwc : Y w = c := (h.agree_off_root w (rootNeighbour_ne_root hw)).symm.trans
    (mem_rootNeighbours.mp hw).2
  rw [h.offRootComponent_eq_opposite_flipSet hcb hu,
    h.offRootComponent_eq_opposite_flipSet hcb hw]
  constructor
  · intro heq
    ext z
    rw [← flipConfiguration_ne_iff (by rw [huc]; exact hca.symm),
      ← flipConfiguration_ne_iff (by rw [hwc]; exact hca.symm), heq]
  · intro hset
    rw [hset, huc, hwc]

end
end ZeroFreeness

end

/-! ### Transplanted module `ZeroFreeness.Coupling.Vigoda.HardSingletonRegular` (`ZeroFreeness/Coupling/Vigoda/HardSingletonRegular.lean`) -/

section

/-! The zero-neighbour regular-colour plan is a full, coalescing singleton
match with exactly the negative charge in the scalar certificate. -/
namespace ZeroFreeness
open PottsCI PottsCI.Vigoda PottsCI.FinDist
open RootComponentGeometry RegularColourCharge
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]
local instance singletonRegularFunctionDecEq : DecidableEq (V → C) := Classical.decEq _

lemma root_flipSet_singleton_of_no_neighbours (F : HardListInstance V C) (X : V → C)
    (v : V) (c : C) (hc : c ≠ X v) (hN : rootNeighbours F X v c = ∅) :
    flipSet F.graph X v c = {v} := by
  rw [root_flipSet_eq F X v c hc]
  simp only [rootFamily, hN, Finset.image_empty, Finset.biUnion_empty, insert_empty_eq]

lemma singleton_regular_coalesces
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b)
    (hN : rootNeighbours FX X v c = ∅) :
    flipConfiguration X (flipSet FX.graph X v c) (X v) c =
      flipConfiguration Y (flipSet FY.graph Y v c) (Y v) c := by
  have hNY : rootNeighbours FY Y v c = ∅ := (h.rootNeighbours_eq hca hcb).symm.trans hN
  rw [root_flipSet_singleton_of_no_neighbours FX X v c (by rwa [h.X_root]) hN,
    root_flipSet_singleton_of_no_neighbours FY Y v c (by rwa [h.Y_root]) hNY]
  funext w
  by_cases hw : w = v
  · subst w
    simp only [flipConfiguration, Finset.mem_singleton, ↓reduceIte]
  · simp only [flipConfiguration, Finset.mem_singleton, hw, ↓reduceIte, h.agree_off_root w hw]

end
end ZeroFreeness

end

/-! ### Transplanted module `ZeroFreeness.Coupling.CV.DiscountFresh` (`ZeroFreeness/Coupling/CV/DiscountFresh.lean`) -/

section

/-! Fresh colours in the full pinned graph produce feasible synchronous
singleton moves for every actual active-constraint outcome. -/
namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda PottsCI.FinDist RootComponentGeometry
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]

def freshColours (I : PinningData V C) (X : V → C) (s : V) (a b : C) : Finset C :=
  Finset.univ \ (({a, b} ∪ (I.graph.neighborFinset s).image X) ∪
    (Finset.univ.filter fun c => 0 < I.boundaryCount s c))

lemma mem_freshColours (I : PinningData V C) (X : V → C) (s : V) (a b c : C) :
    c ∈ freshColours I X s a b ↔ c ≠ a ∧ c ≠ b ∧
      (∀ t, I.graph.Adj s t → X t ≠ c) ∧ I.boundaryCount s c = 0 := by
  simp only [freshColours, Finset.mem_sdiff, Finset.mem_univ, true_and,
    Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
    Finset.mem_filter, SimpleGraph.mem_neighborFinset]
  constructor
  · intro hn
    refine ⟨fun hh => hn (Or.inl (Or.inl (Or.inl hh))),
      fun hh => hn (Or.inl (Or.inl (Or.inr hh))), ?_, ?_⟩
    · intro t ht heq; exact hn (Or.inl (Or.inr ⟨t, ht, heq⟩))
    · exact Nat.eq_zero_of_not_pos (fun hh => hn (Or.inr hh))
  · rintro ⟨ha, hb, hn, hz⟩ hh
    rcases hh with (hh | ⟨t, ht, heq⟩) | hp
    · exact hh.elim ha hb
    · exact hn t ht heq
    · omega

/-- At least `q-Δ-2` colours remain, with repeated pinned colours counted
by their original boundary multiplicities. -/
theorem freshColours_card (I : PinningData V C) (X : V → C) (s : V) (a b : C)
    {Δ : ℕ} (hdegree : I.graph.degree s + ∑ c, I.boundaryCount s c ≤ Δ) :
    Fintype.card C ≤ (freshColours I X s a b).card + Δ + 2 := by
  classical
  let B := Finset.univ.filter fun c => 0 < I.boundaryCount s c
  have hB : B.card ≤ ∑ c, I.boundaryCount s c := by
    calc
      B.card = ∑ _c ∈ B, 1 := by simp only [Finset.sum_const, smul_eq_mul, mul_one]
      _ ≤ ∑ c ∈ B, I.boundaryCount s c := Finset.sum_le_sum fun c hc => by
        exact (Finset.mem_filter.mp hc).2
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by simp only [Finset.mem_univ,
          zero_le, implies_true, imp_self])
  let D := ({a, b} ∪ (I.graph.neighborFinset s).image X) ∪ B
  have hD : D.card ≤ Δ + 2 := by
    have h1 := Finset.card_union_le ({a, b} : Finset C) ((I.graph.neighborFinset s).image X)
    have h2 := Finset.card_union_le ({a, b} ∪ (I.graph.neighborFinset s).image X) B
    have hi := Finset.card_image_le (s := I.graph.neighborFinset s) (f := X)
    have hp : ({a, b} : Finset C).card ≤ 2 := by by_cases hh : a = b <;> simp only [hh,
        Finset.mem_singleton, Finset.insert_eq_of_mem, Finset.card_singleton, Nat.one_le_ofNat,
        not_false_eq_true, Finset.card_insert_of_notMem, Nat.reduceAdd, Std.le_refl]
    have hg : (I.graph.neighborFinset s).card = I.graph.degree s := by simp only [SimpleGraph.card_neighborFinset_eq_degree]
    change ((_ ∪ _) ∪ B).card ≤ _
    omega
  have hid := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ D)
  change (Finset.univ \ D).card + D.card = Finset.univ.card at hid
  change Fintype.card C ≤ (Finset.univ \ D).card + Δ + 2
  simpa only [Finset.card_univ] using hid.symm.trans_le (by omega)

lemma active_fresh_singleton (I : PinningData V C) (X : V → C)
    (ω : I.Constraint → Bool) (s : V) (a b c : C)
    (hs : X s = a ∨ X s = b) (hc : c ∈ freshColours I X s a b) :
    flipSet (activeHardListInstance I (activatedSet I X ω)).graph X s c = {s} ∧
      flipAllowed (activeHardListInstance I (activatedSet I X ω)) {s}
        (Function.update X s c) := by
  obtain ⟨hca, hcb, hn, hz⟩ := (mem_freshColours I X s a b c).mp hc
  have hcs : c ≠ X s := by
    rcases hs with hs | hs
    · simpa only [hs] using hca
    · simpa only [hs] using hcb
  constructor
  · apply root_flipSet_singleton_of_no_neighbours _ X s c hcs
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro t ht
    obtain ⟨ht, htc⟩ := mem_rootNeighbours.mp ht
    exact hn t (activeGraph_le_original I _ ht) htc
  · intro t ht
    have heq : t = s := Finset.mem_singleton.mp ht
    subst t
    simp only [Function.update_self, activeHardListInstance, activeList,
      Finset.mem_filter, Finset.mem_univ, true_and]
    rintro ⟨i, _⟩
    have hi := i.isLt
    omega

lemma flipConfiguration_singleton (X : V → C) (s : V) (c : C) :
    flipConfiguration X {s} (X s) c = Function.update X s c := by
  classical
  funext t
  by_cases ht : t = s
  · subst t; simp only [flipConfiguration, Finset.mem_singleton, ↓reduceIte, Function.update_self]
  · simp only [flipConfiguration, Finset.mem_singleton, ht, ↓reduceIte, ne_eq, not_false_eq_true,
      Function.update_of_ne]

/-- A fresh blocker recolouring appears in the actual completed coupling
with the full singleton probability in every active outcome. -/
theorem fullHardCoupling_fresh_entry [Nonempty V] [Nonempty C]
    (I : PinningData V C) (X Y : V → C) (ω : I.Constraint → Bool)
    (v : V) (a b : C) (hXa : X v = a) (hYb : Y v = b) (hab : a ≠ b)
    (hagree : ∀ t, t ≠ v → X t = Y t)
    (choice : GlobalChoice (activatedSet_rootLocal I X Y ω v a b hXa hYb hab hagree))
    (s : V) (hsv : s ≠ v) (hs : X s = a ∨ X s = b) (c : C)
    (hc : c ∈ freshColours I X s a b) :
    (fullHardCoupling (activatedSet_rootLocal I X Y ω v a b hXa hYb hab hagree) choice).w
      (Function.update X s c) (Function.update Y s c) =
        1 / ((Fintype.card V : ℝ) * Fintype.card C) := by
  have hcdata := (mem_freshColours I X s a b c).mp hc
  have hcY : c ∈ freshColours I Y s a b := by
    apply (mem_freshColours I Y s a b c).mpr
    refine ⟨hcdata.1, hcdata.2.1, ?_, hcdata.2.2.2⟩
    intro t ht
    by_cases htv : t = v
    · subst t; rw [hYb]; exact hcdata.2.1.symm
    · rw [← hagree t htv]; exact hcdata.2.2.1 t ht
  have hx := active_fresh_singleton I X ω s a b c hs hc
  have hy := active_fresh_singleton I Y ω s a b c (by rwa [← hagree s hsv]) hcY
  let h := activatedSet_rootLocal I X Y ω v a b hXa hYb hab hagree
  have hcs : c ≠ X s := by rcases hs with hs | hs <;> simp_all
  have ha : flipAllowed (activeHardListInstance I (activatedSet I X ω))
      (flipSet (activeHardListInstance I (activatedSet I X ω)).graph X s c)
      (flipConfiguration X (flipSet (activeHardListInstance I (activatedSet I X ω)).graph X s c)
        (X s) c) := by rw [hx.1, flipConfiguration_singleton]; exact hx.2
  have hm := hardCommonOffRoot_component_match h s c hcs (hx.1.trans hy.1.symm)
    (by rw [hx.1]; simpa only [Finset.mem_singleton] using hsv.symm) ha
  rw [hx.1, hy.1, flipConfiguration_singleton, flipConfiguration_singleton] at hm
  have hmass := hardStep_component_mass (activeHardListInstance I (activatedSet I X ω)) X s c hcs ha
  rw [hx.1, flipConfiguration_singleton] at hmass
  simp only [Finset.card_singleton, mass] at hm hmass
  apply le_antisymm
  · exact (coupling_entry_le_left _ _ _).trans_eq hmass
  · rw [← hm]
    exact fullHardCoupling_dominate_common h choice _ _

end
end ZeroFreeness.Appendix.CV

end

/-! ### Transplanted module `ZeroFreeness.Coupling.CV.Rates` (`ZeroFreeness/Coupling/CV/Rates.lean`) -/

section

/-! Exact CV rates for actual component moves and residuals. The selected
representatives are explicit parameters, so a later joint maximum choice can
enforce the common-maximum tie rule without changing the transition kernel. -/
namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda PottsCI.FinDist RootComponentGeometry
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]
local instance cvRatesColouringDecEq : DecidableEq (V → C) := Classical.decEq _

def pieceRate (F : HardListInstance V C) (X : V → C) (v : V) (c : C) (S : Finset V) : ℝ :=
  if flipAllowed F S (flipConfiguration X S (X v) c) then mass S.card else 0

def rootRate (F : HardListInstance V C) (X : V → C) (v : V) (c : C) : ℝ :=
  if flipAllowed F (flipSet F.graph X v c)
    (flipConfiguration X (flipSet F.graph X v c) (X v) c)
  then mass (flipSet F.graph X v c).card else 0

def componentResidual (F : HardListInstance V C) (X : V → C) (v : V) (c : C)
    (u : V) (S : Finset V) : ℝ :=
  pieceRate F X v c S -
    if S = offRootComponent F X v (X v) c u then rootRate F X v c else 0

def rootCharge (F : HardListInstance V C) (X : V → C) (v : V) (c : C) (u : V) : ℝ :=
  ((flipSet F.graph X v c).card - (offRootComponent F X v (X v) c u).card - 1 : ℝ) *
    rootRate F X v c

lemma pieceRate_le_mass (F : HardListInstance V C) (X : V → C) (v : V) (c : C) (S : Finset V) :
    pieceRate F X v c S ≤ mass S.card := by
  unfold pieceRate
  split_ifs
  · exact le_rfl
  · exact mass_nonneg _

lemma rootRate_nonneg (F : HardListInstance V C) (X : V → C) (v : V) (c : C) :
    0 ≤ rootRate F X v c := by
  unfold rootRate
  split_ifs
  · exact mass_nonneg _
  · exact le_rfl

lemma componentResidual_le_mass (F : HardListInstance V C) (X : V → C) (v : V) (c : C)
    (u : V) (S : Finset V) : componentResidual F X v c u S ≤ mass S.card := by
  have hr := rootRate_nonneg F X v c
  have hp := pieceRate_le_mass F X v c S
  unfold componentResidual
  split_ifs <;> linarith

lemma rootRate_zero_of_unavailable (F : HardListInstance V C) (X : V → C) (v : V) (c : C)
    (hc : c ∉ F.list v) : rootRate F X v c = 0 := by
  unfold rootRate
  rw [if_neg]
  intro hallowed
  apply hc
  simpa only [flipConfiguration_at_start] using hallowed v self_mem_flipSet

lemma hardStep_rootRate [Nonempty V] [Nonempty C]
    (F : HardListInstance V C) (X : V → C) (hX : F.IsProper X) (v : V) (c : C)
    (hc : c ≠ X v) :
    (hardStep F X).w (flipConfiguration X (flipSet F.graph X v c) (X v) c) =
      rootRate F X v c / ((Fintype.card V : ℝ) * Fintype.card C) := by
  unfold rootRate
  split_ifs with ha
  · exact hardStep_component_mass F X v c hc ha
  · rw [hardStep_blocked_component_mass F X hX v c ha, zero_div]

lemma hardStep_opposite_pieceRate [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b)
    (u : V) (hu : u ∈ rootNeighbours FX X v c) :
    (hardStep FY Y).w (flipConfiguration Y (flipSet FY.graph Y u a) (Y u) a) =
      pieceRate FX X v c (offRootComponent FX X v a c u) /
        ((Fintype.card V : ℝ) * Fintype.card C) := by
  have hYu : Y u = c := (h.agree_off_root u (rootNeighbour_ne_root hu)).symm.trans
    (mem_rootNeighbours.mp hu).2
  unfold pieceRate
  rw [h.X_root]
  split_ifs with ha
  · have hay := (h.offRoot_flipAllowed_iff hca hcb hu).mp ha
    rw [hardStep_component_mass FY Y u a (by rw [hYu]; exact hca.symm) hay,
      h.offRootComponent_eq_opposite_flipSet hcb hu]
  · have hay : ¬ flipAllowed FY (flipSet FY.graph Y u a)
        (flipConfiguration Y (flipSet FY.graph Y u a) (Y u) a) :=
      fun hh => ha ((h.offRoot_flipAllowed_iff hca hcb hu).mpr hh)
    rw [hardStep_blocked_component_mass FY Y h.properY u a hay, zero_div]

theorem rootPartial_rightResidual [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b)
    (uStar wStar : V) (huStar : uStar ∈ rootNeighbours FX X v c)
    (hwStar : wStar ∈ rootNeighbours FY Y v c)
    (u : V) (hu : u ∈ rootNeighbours FX X v c) :
    (regularRootPartial FX FY X Y v c uStar wStar).rightResidual
      (flipConfiguration Y (flipSet FY.graph Y u a) (Y u) a) =
    componentResidual FX X v c uStar (offRootComponent FX X v a c u) /
      ((Fintype.card V : ℝ) * Fintype.card C) := by
  rw [regularRootPartial_rightResidual h hca hcb _ _ huStar hwStar,
    regular_piece_common_rightResidual h u hu]
  have hnotroot : flipConfiguration Y (flipSet FY.graph Y u a) (Y u) a ≠
      flipConfiguration Y (flipSet FY.graph Y v c) (Y v) c := by
    intro heq
    have hc := congrFun heq v
    rw [flipConfiguration_of_not_mem (regular_piece_no_root h hcb u hu),
      flipConfiguration_at_start, h.Y_root] at hc
    exact hcb hc.symm
  rw [if_neg hnotroot, sub_zero]
  have heq := opposite_output_eq_iff_piece_eq h hca hcb u uStar hu huStar
  simp only [heq]
  rw [hardStep_opposite_pieceRate h hca hcb u hu,
    hardStep_rootRate FX X h.properX v c (by rwa [h.X_root])]
  unfold componentResidual
  rw [h.X_root]
  split_ifs <;> simp only [sub_div, sub_zero]

theorem rootPartial_leftResidual [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b)
    (uStar wStar : V) (huStar : uStar ∈ rootNeighbours FX X v c)
    (hwStar : wStar ∈ rootNeighbours FY Y v c)
    (u : V) (hu : u ∈ rootNeighbours FY Y v c) :
    (regularRootPartial FX FY X Y v c uStar wStar).leftResidual
      (flipConfiguration X (flipSet FX.graph X u b) (X u) b) =
    componentResidual FY Y v c wStar (offRootComponent FY Y v b c u) /
      ((Fintype.card V : ℝ) * Fintype.card C) := by
  rw [regularRootPartial_leftResidual h hca hcb _ _ huStar hwStar,
    regular_piece_common_leftResidual h u hu]
  have hnotroot : flipConfiguration X (flipSet FX.graph X u b) (X u) b ≠
      flipConfiguration X (flipSet FX.graph X v c) (X v) c := by
    intro heq
    have hc := congrFun heq v
    rw [flipConfiguration_of_not_mem (regular_piece_no_root h.symm hca u hu),
      flipConfiguration_at_start, h.X_root] at hc
    exact hca hc.symm
  rw [if_neg hnotroot, sub_zero]
  have heq := opposite_output_eq_iff_piece_eq h.symm hcb hca u wStar hu hwStar
  simp only [heq]
  rw [hardStep_opposite_pieceRate h.symm hcb hca u hu,
    hardStep_rootRate FY Y h.properY v c (by rwa [h.Y_root])]
  unfold componentResidual
  rw [h.Y_root]
  split_ifs <;> simp only [sub_div, sub_zero]

end
end ZeroFreeness.Appendix.CV

end

/-! ### Transplanted module `ZeroFreeness.Coupling.CV.IncidenceRates` (`ZeroFreeness/Coupling/CV/IncidenceRates.lean`) -/

section

/-! Exact scaling of canonical incidence allocations from actual CV kernel
rows to component residuals. The first-incidence predicates agree because
actual off-root outputs identify precisely the same component fibres. -/
namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda PottsCI.FinDist RootComponentGeometry
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]
local instance cvIncidenceRatesColouringDecEq : DecidableEq (V → C) := Classical.decEq _

lemma regularIncidenceRight_first
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b)
    (i : RootIncidence FX X v c) :
    CanonicalMatching.IsFirst (regularIncidenceRight FX FY X Y v c) i ↔
      CanonicalMatching.IsFirst (componentOf FX X v c) i := by
  unfold CanonicalMatching.IsFirst
  apply forall_congr'
  intro j
  have heq := opposite_output_eq_iff_piece_eq h hca hcb j.val i.val j.property i.property
  have heq' : regularIncidenceRight FX FY X Y v c j = regularIncidenceRight FX FY X Y v c i ↔
      componentOf FX X v c j = componentOf FX X v c i := by
    simpa only [regularIncidenceRight, h.X_root, componentOf, Subtype.mk.injEq] using heq
  rw [heq']

lemma regularIncidenceLeft_first
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b)
    (i : RootIncidence FX X v c) :
    CanonicalMatching.IsFirst (regularIncidenceLeft FX X Y v c) i ↔
      CanonicalMatching.IsFirst (oppositeComponentOf h hca hcb) i := by
  unfold CanonicalMatching.IsFirst
  apply forall_congr'
  intro j
  have hj : j.val ∈ rootNeighbours FY Y v c := (h.rootNeighbours_eq hca hcb) ▸ j.property
  have hi : i.val ∈ rootNeighbours FY Y v c := (h.rootNeighbours_eq hca hcb) ▸ i.property
  have heq := opposite_output_eq_iff_piece_eq h.symm hcb hca j.val i.val hj hi
  have heq' : regularIncidenceLeft FX X Y v c j = regularIncidenceLeft FX X Y v c i ↔
      oppositeComponentOf h hca hcb j = oppositeComponentOf h hca hcb i := by
    simpa only [regularIncidenceLeft, h.Y_root, oppositeComponentOf, componentOf,
        rootIncidenceEquiv, Equiv.subtypeEquivRight_apply_coe, Subtype.mk.injEq] using heq
  rw [heq']

lemma regularIncidenceRight_residual [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b)
    (uStar wStar : V) (huStar : uStar ∈ rootNeighbours FX X v c)
    (hwStar : wStar ∈ rootNeighbours FY Y v c)
    (i : RootIncidence FX X v c) :
    (regularRootPartial FX FY X Y v c uStar wStar).rightResidual
      (regularIncidenceRight FX FY X Y v c i) =
      componentResidual FX X v c uStar (componentOf FX X v c i).val /
        ((Fintype.card V : ℝ) * Fintype.card C) := by
  have hr := rootPartial_rightResidual h hca hcb uStar wStar huStar hwStar i.val i.property
  simpa only [regularIncidenceRight, componentOf, h.X_root] using hr

lemma regularIncidenceLeft_residual [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b)
    (uStar wStar : V) (huStar : uStar ∈ rootNeighbours FX X v c)
    (hwStar : wStar ∈ rootNeighbours FY Y v c)
    (i : RootIncidence FX X v c) :
    (regularRootPartial FX FY X Y v c uStar wStar).leftResidual
      (regularIncidenceLeft FX X Y v c i) =
      componentResidual FY Y v c wStar (oppositeComponentOf h hca hcb i).val /
        ((Fintype.card V : ℝ) * Fintype.card C) := by
  have hi : i.val ∈ rootNeighbours FY Y v c := (h.rootNeighbours_eq hca hcb) ▸ i.property
  have hr := rootPartial_leftResidual h hca hcb uStar wStar huStar hwStar i.val hi
  simpa only [regularIncidenceLeft, oppositeComponentOf, rootIncidenceEquiv,
    componentOf, Equiv.subtypeEquivRight_apply_coe, h.Y_root] using hr

lemma regularIncidenceRight_share [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b)
    (uStar wStar : V) (huStar : uStar ∈ rootNeighbours FX X v c)
    (hwStar : wStar ∈ rootNeighbours FY Y v c)
    (i : RootIncidence FX X v c) :
    CanonicalMatching.share (regularIncidenceRight FX FY X Y v c)
      (regularRootPartial FX FY X Y v c uStar wStar).rightResidual i =
    CanonicalMatching.share (componentOf FX X v c)
      (fun S => componentResidual FX X v c uStar S.val) i /
        ((Fintype.card V : ℝ) * Fintype.card C) := by
  unfold CanonicalMatching.share
  rw [regularIncidenceRight_first h hca hcb i,
    regularIncidenceRight_residual h hca hcb uStar wStar huStar hwStar i]
  split_ifs <;> simp only [zero_div]

lemma regularIncidenceLeft_share [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b)
    (uStar wStar : V) (huStar : uStar ∈ rootNeighbours FX X v c)
    (hwStar : wStar ∈ rootNeighbours FY Y v c)
    (i : RootIncidence FX X v c) :
    CanonicalMatching.share (regularIncidenceLeft FX X Y v c)
      (regularRootPartial FX FY X Y v c uStar wStar).leftResidual i =
    CanonicalMatching.share (oppositeComponentOf h hca hcb)
      (fun S => componentResidual FY Y v c wStar S.val) i /
        ((Fintype.card V : ℝ) * Fintype.card C) := by
  unfold CanonicalMatching.share
  rw [regularIncidenceLeft_first h hca hcb i,
    regularIncidenceLeft_residual h hca hcb uStar wStar huStar hwStar i]
  split_ifs <;> simp only [zero_div]

/-- The matching probability at every physical incidence is exactly the
canonical scalar residual minimum, with the proposal normalization. -/
theorem regularIncidence_atIncidence [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b)
    (uStar wStar : V) (huStar : uStar ∈ rootNeighbours FX X v c)
    (hwStar : wStar ∈ rootNeighbours FY Y v c)
    (i : RootIncidence FX X v c) :
    CanonicalMatching.atIncidence
      (regularIncidenceLeft FX X Y v c) (regularIncidenceRight FX FY X Y v c)
      (regularRootPartial FX FY X Y v c uStar wStar).leftResidual
      (regularRootPartial FX FY X Y v c uStar wStar).rightResidual i =
    CanonicalMatching.atIncidence (componentOf FX X v c) (oppositeComponentOf h hca hcb)
      (fun S => componentResidual FX X v c uStar S.val)
      (fun S => componentResidual FY Y v c wStar S.val) i /
        ((Fintype.card V : ℝ) * Fintype.card C) := by
  unfold CanonicalMatching.atIncidence
  rw [regularIncidenceLeft_share h hca hcb uStar wStar huStar hwStar i,
    regularIncidenceRight_share h hca hcb uStar wStar huStar hwStar i,
    min_div_div_right (by positivity), min_comm]

end
end ZeroFreeness.Appendix.CV

end

/-! ### Transplanted module `ZeroFreeness.Coupling.CV.DiscountSingleton` (`ZeroFreeness/Coupling/CV/DiscountSingleton.lean`) -/

section

/-! The actual canonical matching retains enough singleton mass to pay
for ordered-incidence output discounts. -/
namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda PottsCI.FinDist RootComponentGeometry
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]
local instance cvDiscountSingletonColouringDecEq : DecidableEq (V → C) := Classical.decEq _

lemma rootRate_le_mass_two_of_neighbour (F : HardListInstance V C) (X : V → C)
    (v u : V) (c : C) (hc : c ≠ X v) (hu : u ∈ rootNeighbours F X v c) :
    rootRate F X v c ≤ 81 / 250 := by
  classical
  have huv := rootNeighbour_ne_root hu
  have hum : u ∈ flipSet F.graph X v c := (mem_root_flipSet_iff hc).mpr
    (Or.inr ⟨u, hu, self_mem_offRootComponent F X v u (X v) c⟩)
  have hs : ({v, u} : Finset V) ⊆ flipSet F.graph X v c := by
    intro s hs
    rcases (show s = v ∨ s = u by simpa only [Finset.mem_insert,
        Finset.mem_singleton] using hs) with rfl | rfl
    · exact self_mem_flipSet
    · exact hum
  have hcard : 2 ≤ (flipSet F.graph X v c).card := by
    have hh := Finset.card_le_card hs
    simpa only [ge_iff_le, Finset.mem_singleton, huv.symm, not_false_eq_true,
        Finset.card_insert_of_notMem, Finset.card_singleton, Nat.reduceAdd] using hh
  unfold rootRate
  split
  · exact (mass_antitone (by norm_num : 1 ≤ 2) hcard).trans_eq (by norm_num [mass])
  · norm_num

lemma singleton_componentResidual_lower
    {FX FY : HardListInstance V C} {X Y : V → C} {v u : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b)
    (hu : u ∈ rootNeighbours FX X v c) (uStar : V)
    (hsize : flipSet FY.graph Y u a = {u})
    (ha : flipAllowed FY (flipSet FY.graph Y u a)
      (flipConfiguration Y (flipSet FY.graph Y u a) (Y u) a)) :
    1 - 81 / 250 ≤ componentResidual FX X v c uStar (offRootComponent FX X v a c u) := by
  have hpiece := (h.offRoot_flipAllowed_iff hca hcb hu).mpr ha
  have hset := (h.offRootComponent_eq_opposite_flipSet hcb hu).trans hsize
  have hr := rootRate_le_mass_two_of_neighbour FX X v u c (by rwa [h.X_root]) hu
  have hp : pieceRate FX X v c (offRootComponent FX X v a c u) = 1 := by
    unfold pieceRate
    rw [h.X_root, if_pos hpiece, hset]
    simp only [mass, Finset.card_singleton]
  unfold componentResidual
  rw [hp]
  split <;> linarith

lemma regularIncidenceLeft_first_singleton
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hcb : c ≠ b)
    (i : RootIncidence FX X v c) (hi : flipSet FX.graph X i.val b = {i.val}) :
    CanonicalMatching.IsFirst (regularIncidenceLeft FX X Y v c) i := by
  intro j hj
  have houtput : regularIncidenceLeft FX X Y v c i = Function.update X i.val b := by
    simp only [regularIncidenceLeft, h.Y_root, hi, flipConfiguration_singleton]
  have heq : j = i := by
    apply Subtype.ext
    by_contra hn
    have hjAt : regularIncidenceLeft FX X Y v c j j.val = b := by
      simp only [regularIncidenceLeft, flipConfiguration_at_start, h.Y_root]
    rw [hj, houtput, Function.update_of_ne hn] at hjAt
    exact hcb ((mem_rootNeighbours.mp j.property).2.symm.trans hjAt)
  subst j
  rfl

lemma regularIncidenceRight_first_singleton
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a)
    (i : RootIncidence FX X v c) (hi : flipSet FY.graph Y i.val a = {i.val}) :
    CanonicalMatching.IsFirst (regularIncidenceRight FX FY X Y v c) i := by
  intro j hj
  have houtput : regularIncidenceRight FX FY X Y v c i = Function.update Y i.val a := by
    simp only [regularIncidenceRight, h.X_root, hi, flipConfiguration_singleton]
  have heq : j = i := by
    apply Subtype.ext
    by_contra hn
    have hjAt : regularIncidenceRight FX FY X Y v c j j.val = a := by
      simp only [regularIncidenceRight, flipConfiguration_at_start, h.X_root]
    rw [hj, houtput, Function.update_of_ne hn] at hjAt
    have hYj : Y j.val = c := (h.agree_off_root j.val (rootNeighbour_ne_root j.property)).symm.trans
      (mem_rootNeighbours.mp j.property).2
    exact hca (hYj.symm.trans hjAt)
  subst j
  rfl

/-- After all root and common allocations, the singleton cross pair is
present with mass at least `(1-P₂)/(nq)` in the final coupling. -/
theorem fullHardCoupling_singleton_cross_lower [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v u : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (choice : GlobalChoice h)
    (hca : c ≠ a) (hcb : c ≠ b) (hu : u ∈ rootNeighbours FX X v c)
    (hsizeX : flipSet FX.graph X u b = {u})
    (hsizeY : flipSet FY.graph Y u a = {u})
    (haX : flipAllowed FX (flipSet FX.graph X u b)
      (flipConfiguration X (flipSet FX.graph X u b) (X u) b))
    (haY : flipAllowed FY (flipSet FY.graph Y u a)
      (flipConfiguration Y (flipSet FY.graph Y u a) (Y u) a)) :
    (1 - 81 / 250) / ((Fintype.card V : ℝ) * Fintype.card C) ≤
      (fullHardCoupling h choice).w (Function.update X u b) (Function.update Y u a) := by
  let i : RootIncidence FX X v c := ⟨u, hu⟩
  let κ := regularRootPartial FX FY X Y v c (choice.left c) (choice.right c)
  let f := regularIncidenceLeft FX X Y v c
  let g := regularIncidenceRight FX FY X Y v c
  have hN : (rootNeighbours FX X v c).Nonempty := ⟨u, hu⟩
  have hNY : (rootNeighbours FY Y v c).Nonempty := (h.rootNeighbours_eq hca hcb) ▸ hN
  have huY : u ∈ rootNeighbours FY Y v c := (h.rootNeighbours_eq hca hcb) ▸ hu
  have hf : f i = Function.update X u b := by
    simp only [f, regularIncidenceLeft, i, h.Y_root, hsizeX, flipConfiguration_singleton]
  have hg : g i = Function.update Y u a := by
    simp only [g, regularIncidenceRight, i, h.X_root, hsizeY, flipConfiguration_singleton]
  have hl : (1 - 81 / 250) / ((Fintype.card V : ℝ) * Fintype.card C) ≤ κ.leftResidual (f i) := by
    have hh := rootPartial_leftResidual h hca hcb (choice.left c) (choice.right c)
      (choice.left_mem c hN) (choice.right_mem c hNY) u huY
    change _ ≤ (regularRootPartial FX FY X Y v c (choice.left c) (choice.right c)).leftResidual _
    simp only [f, regularIncidenceLeft, i, h.Y_root]
    rw [hh]
    exact div_le_div_of_nonneg_right
      (singleton_componentResidual_lower h.symm hcb hca huY _ hsizeX haX) (by positivity)
  have hr : (1 - 81 / 250) / ((Fintype.card V : ℝ) * Fintype.card C) ≤ κ.rightResidual (g i) := by
    have hh := rootPartial_rightResidual h hca hcb (choice.left c) (choice.right c)
      (choice.left_mem c hN) (choice.right_mem c hNY) u hu
    change _ ≤ (regularRootPartial FX FY X Y v c (choice.left c) (choice.right c)).rightResidual _
    simp only [g, regularIncidenceRight, i, h.X_root]
    rw [hh]
    exact div_le_div_of_nonneg_right
      (singleton_componentResidual_lower h hca hcb hu _ hsizeY haY) (by positivity)
  have hfirstL := regularIncidenceLeft_first_singleton h hcb i hsizeX
  have hfirstR := regularIncidenceRight_first_singleton h hca i hsizeY
  have hmin : (1 - 81 / 250) / ((Fintype.card V : ℝ) * Fintype.card C) ≤
      CanonicalMatching.atIncidence f g κ.leftResidual κ.rightResidual i := by
    unfold CanonicalMatching.atIncidence CanonicalMatching.share
    rw [if_pos hfirstL, if_pos hfirstR]
    exact le_min hl hr
  have hm : CanonicalMatching.atIncidence f g κ.leftResidual κ.rightResidual i ≤
      CanonicalMatching.matrix f g κ.leftResidual κ.rightResidual (f i) (g i) := by
    have hh := Finset.single_le_sum (s := Finset.univ)
      (f := fun j => if f j = f i ∧ g j = g i then
        CanonicalMatching.atIncidence f g κ.leftResidual κ.rightResidual j else 0)
      (fun j _ => by
        split_ifs
        · exact CanonicalMatching.atIncidence_nonneg f g _ _
            κ.leftResidual_nonneg κ.rightResidual_nonneg j
        · rfl) (Finset.mem_univ i)
    simpa only [CanonicalMatching.matrix, and_self, if_true] using hh
  have hmatrix : CanonicalMatching.matrix f g κ.leftResidual κ.rightResidual (f i) (g i) ≤
      (canonicalRegularPartial FX FY X Y v c (choice.left c) (choice.right c)).w (f i) (g i) := by
    change _ ≤ κ.w (f i) (g i) + _
    exact le_add_of_nonneg_left (κ.nonneg (f i) (g i))
  have hall := fullHardCoupling_dominate_canonical h choice ⟨c, hca, hcb⟩ hN (f i) (g i)
  simpa only [hf, hg] using hmin.trans (hm.trans (hmatrix.trans hall))

end
end ZeroFreeness.Appendix.CV

end

/-! ### Transplanted module `ZeroFreeness.Coupling.CV.DiscountBlocked` (`ZeroFreeness/Coupling/CV/DiscountBlocked.lean`) -/

section

/-! A surviving active target blocker improves the target-loss probability
from `2/(nq)` to `(1+P₂)/(nq)`, including a blocker at the disagreement root. -/
namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda PottsCI.FinDist RootComponentGeometry
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C] [Nonempty V] [Nonempty C]

def rootFixedBadMass {FX FY : HardListInstance V C} {X Y : V → C}
    (γ : Coupling (hardStep FX X) (hardStep FY Y)) (v u : V) (a b : C) : ℝ :=
  ∑ U, ∑ Z, if U v = X v ∧ Z v = Y v ∧
    ¬ (U u = Z u ∧ U u ≠ a ∧ U u ≠ b) then γ.w U Z else 0

lemma targetProbability_eq_zero_of_not_list (F : HardListInstance V C)
    (X : V → C) (u : V) (c : C) (hc : c ≠ X u) (hlist : c ∉ F.list u) :
    targetProbability F X u c = 0 := by
  rw [targetProbability_eq F X u c hc, if_neg]
  intro ha
  apply hlist
  simpa only [flipConfiguration_at_start] using ha u self_mem_flipSet

lemma flipSet_card_ge_two_of_adj (F : HardListInstance V C) (X : V → C)
    (u w : V) (c : C) (huw : F.graph.Adj u w) (hw : X w = c) :
    2 ≤ (flipSet F.graph X u c).card := by
  classical
  have hmem : w ∈ flipSet F.graph X u c := mem_flipSet.mpr
    (Relation.ReflTransGen.single ⟨huw, Or.inl ⟨rfl, hw⟩⟩)
  have hsub : ({u, w} : Finset V) ⊆ flipSet F.graph X u c := by
    intro t ht
    rcases (show t = u ∨ t = w by simpa only [Finset.mem_insert,
        Finset.mem_singleton] using ht) with rfl | rfl
    · exact self_mem_flipSet
    · exact hmem
  simpa only [ge_iff_le, Finset.mem_singleton, huw.ne, not_false_eq_true,
      Finset.card_insert_of_notMem, Finset.card_singleton,
      Nat.reduceAdd] using Finset.card_le_card hsub

lemma flipSet_eq_singleton_of_card_le_one (F : HardListInstance V C) (X : V → C)
    (u : V) (c : C) (hc : (flipSet F.graph X u c).card ≤ 1) :
    flipSet F.graph X u c = {u} := by
  have heq : (flipSet F.graph X u c).card = 1 :=
    le_antisymm hc (flipSet_card_pos (G := F.graph) (X := X) (u := u) (c := c))
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp heq
  have hum : u ∈ flipSet F.graph X u c := self_mem_flipSet
  rw [hw, Finset.mem_singleton] at hum
  simpa only [hum] using hw

/-- An active root edge also improves the loss bound: when both opposite
target moves are singletons their actual intersection supplies the saving. -/
theorem fullHardCoupling_rootNeighbour_badMass_le
    {FX FY : HardListInstance V C} {X Y : V → C} {v u : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (choice : GlobalChoice h)
    (hca : c ≠ a) (hcb : c ≠ b) (hu : u ∈ rootNeighbours FX X v c) :
    rootFixedBadMass (fullHardCoupling h choice) v u a b ≤
      (1 + 81 / 250) / ((Fintype.card V : ℝ) * Fintype.card C) := by
  have huv := rootNeighbour_ne_root hu
  have hXu := (mem_rootNeighbours.mp hu).2
  have hua : X u ≠ a := by rwa [hXu]
  have hub : X u ≠ b := by rwa [hXu]
  have haY : a ≠ Y u := by rw [← h.agree_off_root u huv]; exact hua.symm
  have hpX := targetProbability_le FX X u b hub.symm
  have hpY := targetProbability_le FY Y u a haY
  have hb := root_fixed_badAt_mass_le h (fullHardCoupling h choice)
    (fullHardCoupling_dominate_common h choice) u huv hua hub
  change rootFixedBadMass _ v u a b ≤ _ at hb
  by_cases hsX : 2 ≤ (flipSet FX.graph X u b).card
  · have hx := targetProbability_le_mass_two FX X u b hub.symm hsX
    exact hb.trans ((add_le_add hx hpY).trans_eq (by ring))
  by_cases hsY : 2 ≤ (flipSet FY.graph Y u a).card
  · have hy := targetProbability_le_mass_two FY Y u a haY hsY
    exact hb.trans ((add_le_add hpX hy).trans_eq (by ring))
  have hsizeX := flipSet_eq_singleton_of_card_le_one FX X u b (by omega)
  have hsizeY := flipSet_eq_singleton_of_card_le_one FY Y u a (by omega)
  by_cases halX : flipAllowed FX (flipSet FX.graph X u b)
      (flipConfiguration X (flipSet FX.graph X u b) (X u) b)
  · by_cases halY : flipAllowed FY (flipSet FY.graph Y u a)
        (flipConfiguration Y (flipSet FY.graph Y u a) (Y u) a)
    · have hcredit := fullHardCoupling_singleton_cross_lower h choice hca hcb hu hsizeX hsizeY halX halY
      have hb' := root_fixed_badAt_mass_le_with_cross h (fullHardCoupling h choice)
        (fullHardCoupling_dominate_common h choice) u huv hua hub
        (Function.update X u b) (Function.update Y u a) (by simp only [Function.update_self]) (by simp only [Function.update_self])
      exact hb'.trans ((sub_le_sub (add_le_add hpX hpY) hcredit).trans_eq (by ring))
    · have hz : targetProbability FY Y u a = 0 := by rw [targetProbability_eq FY Y u a haY, if_neg halY]
      rw [hz, add_zero] at hb
      exact hb.trans (hpX.trans (div_le_div_of_nonneg_right (by norm_num) (by positivity)))
  · have hz : targetProbability FX X u b = 0 := by rw [targetProbability_eq FX X u b hub.symm, if_neg halX]
    rw [hz, zero_add] at hb
    exact hb.trans (hpY.trans (div_le_div_of_nonneg_right (by norm_num) (by positivity)))

/-- Any active collected target constraint gives the improved rate. The
free-neighbour condition is symmetric in the two hard instances. -/
theorem fullHardCoupling_active_blocker_badMass_le
    {FX FY : HardListInstance V C} {X Y : V → C} {v u : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) (choice : GlobalChoice h)
    (huv : u ≠ v) (hua : X u ≠ a) (hub : X u ≠ b)
    (hblock : a ∉ FY.list u ∨ b ∉ FX.list u ∨
      ∃ w, (FX.graph ⊔ FY.graph).Adj u w ∧ (X w = a ∨ X w = b ∨ Y w = a ∨ Y w = b)) :
    rootFixedBadMass (fullHardCoupling h choice) v u a b ≤
      (1 + 81 / 250) / ((Fintype.card V : ℝ) * Fintype.card C) := by
  have haY : a ≠ Y u := by rw [← h.agree_off_root u huv]; exact hua.symm
  have hpX := targetProbability_le FX X u b hub.symm
  have hpY := targetProbability_le FY Y u a haY
  have hb := root_fixed_badAt_mass_le h (fullHardCoupling h choice)
    (fullHardCoupling_dominate_common h choice) u huv hua hub
  change rootFixedBadMass _ v u a b ≤ _ at hb
  rcases hblock with hbad | hbad | ⟨w, hadj, hwt⟩
  · rw [targetProbability_eq_zero_of_not_list FY Y u a haY hbad, add_zero] at hb
    exact hb.trans (hpX.trans (div_le_div_of_nonneg_right (by norm_num) (by positivity)))
  · rw [targetProbability_eq_zero_of_not_list FX X u b hub.symm hbad, zero_add] at hb
    exact hb.trans (hpY.trans (div_le_div_of_nonneg_right (by norm_num) (by positivity)))
  · by_cases hwv : w = v
    · subst w
      have hed : FX.graph.Adj v u := by
        rcases hadj with hadj | hadj
        · exact hadj.symm
        · exact (h.regular_root_edge_iff u (X u) huv rfl hua hub).mpr hadj.symm
      exact fullHardCoupling_rootNeighbour_badMass_le h choice hua hub (mem_rootNeighbours.mpr ⟨hed, rfl⟩)
    · have hadjX : FX.graph.Adj u w := hadj.elim id ((h.offRoot_edge_iff u w huv hwv).mpr)
      have hadjY : FY.graph.Adj u w := (h.offRoot_edge_iff u w huv hwv).mp hadjX
      have hxy := h.agree_off_root w hwv
      have hcol : X w = a ∨ X w = b := by rw [← hxy] at hwt; tauto
      rcases hcol with hwa | hwb
      · have hy := targetProbability_le_mass_two FY Y u a haY
          (flipSet_card_ge_two_of_adj FY Y u w a hadjY (hxy.symm.trans hwa))
        exact hb.trans ((add_le_add hpX hy).trans_eq (by ring))
      · have hx := targetProbability_le_mass_two FX X u b hub.symm
          (flipSet_card_ge_two_of_adj FX X u w b hadjX hwb)
        exact hb.trans ((add_le_add hx hpY).trans_eq (by ring))

end
end ZeroFreeness.Appendix.CV

end

/-! ### Transplanted module `ZeroFreeness.Coupling.CV.DiscountPointwise` (`ZeroFreeness/Coupling/CV/DiscountPointwise.lean`) -/

section

/-! Deterministic union-blocker accounting for the geometric metric.
A common singleton change to a fresh colour removes each of its old
blocker incidences exactly once. -/
namespace ZeroFreeness.Appendix.CV
open PottsCI
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]

def freeBlockers (I : PinningData V C) (X Y : V → C) (v u : V) : Finset V :=
  (I.graph.neighborFinset u).filter fun s => s ≠ v ∧
    (X s = X v ∨ X s = Y v ∨ Y s = X v ∨ Y s = Y v)

def incidenceDiscount (I : PinningData V C) (x : ℝ) (X Y : V → C) (v u : V) : ℝ :=
  if X u = Y u ∧ X u ≠ X v ∧ X u ≠ Y v then
    (1 - x) * x ^ blockerCount I X Y v u else 0

lemma incidenceDiscount_nonneg (I : PinningData V C) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (X Y : V → C) (v u : V) :
    0 ≤ incidenceDiscount I x X Y v u := by
  unfold incidenceDiscount
  split
  · exact mul_nonneg (sub_nonneg.mpr hx.2) (pow_nonneg hx.1 _)
  · rfl

lemma freeBlockers_update_fresh (I : PinningData V C) (X Y : V → C) (v u s : V) (c : C)
    (hsv : s ≠ v) (hca : c ≠ X v) (hcb : c ≠ Y v) :
    freeBlockers I (Function.update X s c) (Function.update Y s c) v u =
      (freeBlockers I X Y v u).erase s := by
  classical
  ext t
  by_cases hts : t = s
  · subst t
    simp only [freeBlockers, ne_eq, Function.update_of_ne hsv.symm, Finset.mem_filter,
        SimpleGraph.mem_neighborFinset, Function.update_self, hca, hcb, or_self, and_false,
        Finset.mem_erase, not_true_eq_false, false_and]
  · simp only [freeBlockers, ne_eq, Function.update_of_ne hsv.symm, Finset.mem_filter,
      SimpleGraph.mem_neighborFinset, hts, not_false_eq_true, Function.update_of_ne,
      Finset.mem_erase, true_and]

lemma blockerCount_update_fresh (I : PinningData V C) (X Y : V → C) (v u s : V) (c : C)
    (hsv : s ≠ v) (hca : c ≠ X v) (hcb : c ≠ Y v)
    (hst : X s = X v ∨ X s = Y v) :
    blockerCount I (Function.update X s c) (Function.update Y s c) v u +
      (if I.graph.Adj u s then 1 else 0) = blockerCount I X Y v u := by
  classical
  have hs := freeBlockers_update_fresh I X Y v u s c hsv hca hcb
  change (freeBlockers I (Function.update X s c) (Function.update Y s c) v u).card +
    (∑ d ∈ Finset.univ.filter (fun d => d = Function.update X s c v ∨ d = Function.update Y s c v),
      I.boundaryCount u d) + _ = _
  rw [hs, Function.update_of_ne hsv.symm, Function.update_of_ne hsv.symm]
  by_cases hadj : I.graph.Adj u s
  · have hm : s ∈ freeBlockers I X Y v u := by
      simp only [freeBlockers, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
      exact ⟨hadj, hsv, hst.elim Or.inl (fun hh => Or.inr (Or.inl hh))⟩
    rw [Finset.card_erase_of_mem hm, if_pos hadj]
    have hc := Finset.card_pos.mpr ⟨s, hm⟩
    change (freeBlockers I X Y v u).card - 1 + _ + 1 = (freeBlockers I X Y v u).card + _
    omega
  · have hm : s ∉ freeBlockers I X Y v u := by
      simp only [freeBlockers, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
      exact fun hh => hadj hh.1
    rw [Finset.erase_eq_of_notMem hm, if_neg hadj, add_zero]
    rfl

/-- The exact increment for one pre-existing regular incidence. -/
lemma incidenceDiscount_update_fresh (I : PinningData V C) (x : ℝ) (X Y : V → C)
    (v u s : V) (c : C) (hsv : s ≠ v) (hca : c ≠ X v) (hcb : c ≠ Y v)
    (hst : X s = X v ∨ X s = Y v)
    (hu : X u = Y u ∧ X u ≠ X v ∧ X u ≠ Y v) :
    incidenceDiscount I x (Function.update X s c) (Function.update Y s c) v u =
      incidenceDiscount I x X Y v u +
        if I.graph.Adj u s then (1 - x)^2 * x^(blockerCount I X Y v u - 1) else 0 := by
  have hus : u ≠ s := by
    intro hh
    subst u
    exact hst.elim hu.2.1 hu.2.2
  have hreg : Function.update X s c u = Function.update Y s c u ∧
      Function.update X s c u ≠ Function.update X s c v ∧
      Function.update X s c u ≠ Function.update Y s c v := by
    simpa only [Function.update_of_ne hus, Function.update_of_ne hsv.symm] using hu
  unfold incidenceDiscount
  rw [if_pos hu, if_pos hreg]
  have hb := blockerCount_update_fresh I X Y v u s c hsv hca hcb hst
  by_cases hadj : I.graph.Adj u s
  · rw [if_pos hadj] at hb ⊢
    have hm : blockerCount I X Y v u - 1 =
        blockerCount I (Function.update X s c) (Function.update Y s c) v u := by omega
    rw [hm, ← hb, pow_succ]
    ring
  · rw [if_neg hadj] at hb ⊢
    rw [add_zero] at hb
    rw [hb, add_zero]

/-- The fresh gain is indexed by physical blocker incidences, so a single
flip may legitimately increase several different summands. -/
def freshScoreGain (I : PinningData V C) (x : ℝ) (X Y : V → C) (v s : V) : ℝ :=
  ∑ u ∈ I.graph.neighborFinset v,
    if (X u = Y u ∧ X u ≠ X v ∧ X u ≠ Y v) ∧ I.graph.Adj u s then
      (1 - x)^2 * x^(blockerCount I X Y v u - 1) else 0

lemma freshScoreGain_nonneg (I : PinningData V C) {x : ℝ}
    (hx : 0 ≤ x) (X Y : V → C) (v s : V) : 0 ≤ freshScoreGain I x X Y v s := by
  apply Finset.sum_nonneg
  intro u _
  split
  · exact mul_nonneg (sq_nonneg _) (pow_nonneg hx _)
  · rfl

/-- The root's full output score retains its input score and all fresh
incidence increments, on each singleton output separately. -/
theorem vertexScore_update_fresh_ge (I : PinningData V C) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (X Y : V → C) (v s : V) (c : C)
    (hsv : s ≠ v) (hca : c ≠ X v) (hcb : c ≠ Y v)
    (hst : X s = X v ∨ X s = Y v) :
    vertexScore I x X Y v + freshScoreGain I x X Y v s ≤
      vertexScore I x (Function.update X s c) (Function.update Y s c) v := by
  change (∑ u ∈ I.graph.neighborFinset v, incidenceDiscount I x X Y v u) + _ ≤
    ∑ u ∈ I.graph.neighborFinset v,
      incidenceDiscount I x (Function.update X s c) (Function.update Y s c) v u
  unfold freshScoreGain
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro u _
  by_cases hu : X u = Y u ∧ X u ≠ X v ∧ X u ≠ Y v
  · rw [incidenceDiscount_update_fresh I x X Y v u s c hsv hca hcb hst hu]
    by_cases hadj : I.graph.Adj u s
    · rw [if_pos ⟨hu, hadj⟩, if_pos hadj]
    · rw [if_neg (fun hh => hadj hh.2), if_neg hadj]
  · simp only [incidenceDiscount, hu, false_and, if_false, zero_add]
    exact incidenceDiscount_nonneg I hx _ _ v u

end
end ZeroFreeness.Appendix.CV

end

/-! ### Transplanted module `ZeroFreeness.Potts.Model.BoundaryData` (`ZeroFreeness/Potts/Model/BoundaryData.lean`) -/

section

namespace ZeroFreeness.Potts

open PottsCI

attribute [local instance] Classical.propDecidable

noncomputable section

variable {V C : Type*}

/-- Add one labelled occurrence of a pinned colour at a free vertex. -/
def addBoundary (I : PinningData V C) (u : V) (c : C) : PinningData V C where
  graph := I.graph
  boundaryCount := fun v b => I.boundaryCount v b + if v = u ∧ b = c then 1 else 0

/-- Add one boundary occurrence of colour `c` at each vertex in `S`. -/
def addBoundarySet (I : PinningData V C) (S : Finset V) (c : C) : PinningData V C where
  graph := I.graph
  boundaryCount := fun v b => I.boundaryCount v b + if v ∈ S ∧ b = c then 1 else 0

@[simp] theorem addBoundary_graph (I : PinningData V C) (u : V) (c : C) :
    (addBoundary I u c).graph = I.graph := rfl

@[simp] theorem addBoundary_count (I : PinningData V C) (u v : V) (c b : C) :
    (addBoundary I u c).boundaryCount v b =
      I.boundaryCount v b + if v = u ∧ b = c then 1 else 0 := rfl

@[simp] theorem addBoundarySet_empty (I : PinningData V C) (c : C) :
    addBoundarySet I ∅ c = I := by
  cases I
  simp only [addBoundarySet, Finset.notMem_empty, false_and, ↓reduceIte, add_zero]

/-- Inductively enumerate the added vertices without duplicating occurrences. -/
theorem addBoundarySet_insert (I : PinningData V C) (S : Finset V) (u : V) (c : C)
    (hu : u ∉ S) :
    addBoundarySet I (insert u S) c = addBoundary (addBoundarySet I S c) u c := by
  unfold addBoundarySet addBoundary
  congr 1
  funext v b
  by_cases hvc : b = c <;> by_cases hvu : v = u <;> by_cases hvs : v ∈ S
  all_goals simp_all

end

end ZeroFreeness.Potts

end

/-! ### Transplanted module `ZeroFreeness.Coupling.Vigoda.BoundaryActivation` (`ZeroFreeness/Coupling/Vigoda/BoundaryActivation.lean`) -/

section

/-! Exact labelled-constraint geometry for one added boundary occurrence. -/

namespace ZeroFreeness.Potts
open PottsCI PottsCI.Vigoda
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]

def boundaryIndexEmbedding (I : PinningData V C) (r : V) (a : C) (u : V) (c : C) :
    Fin (I.boundaryCount u c) ↪ Fin ((addBoundary I r a).boundaryCount u c) :=
  Fin.castLEEmb (by simp only [addBoundary_count]; omega)

/-- Old labelled constraints retain their exact identity after adding one
new occurrence, including repeated boundary colours. -/
def boundaryConstraintEmbedding (I : PinningData V C) (r : V) (a : C) :
    I.Constraint ↪ (addBoundary I r a).Constraint :=
  Function.Embedding.sumMap (Function.Embedding.refl _)
    (Function.Embedding.sigmaMap (Function.Embedding.refl V) fun u =>
      Function.Embedding.sigmaMap (Function.Embedding.refl C) fun c =>
        boundaryIndexEmbedding I r a u c)

def freshBoundaryConstraint (I : PinningData V C) (r : V) (a : C) :
    (addBoundary I r a).Constraint :=
  Sum.inr ⟨r, a, ⟨I.boundaryCount r a, by simp only [addBoundary_count, and_self, ↓reduceIte,
      lt_add_iff_pos_right, Order.lt_one_iff]⟩⟩

@[simp] lemma boundaryConstraintEmbedding_edge (I : PinningData V C) (r : V) (a : C)
    (e : I.FreeEdge) : boundaryConstraintEmbedding I r a (Sum.inl e) = Sum.inl e := rfl

@[simp] lemma boundaryConstraintEmbedding_boundary (I : PinningData V C) (r : V) (a : C)
    (u : V) (c : C) (i : Fin (I.boundaryCount u c)) :
    boundaryConstraintEmbedding I r a (Sum.inr ⟨u, c, i⟩) =
      Sum.inr ⟨u, c, boundaryIndexEmbedding I r a u c i⟩ := rfl

@[simp] lemma constraintSatisfied_boundaryEmbedding (I : PinningData V C) (r : V) (a : C)
    (X : V → C) (k : I.Constraint) :
    (addBoundary I r a).constraintSatisfied X (boundaryConstraintEmbedding I r a k) ↔
      I.constraintSatisfied X k := by
  cases k <;> rfl

@[simp] lemma constraintSatisfied_freshBoundary (I : PinningData V C) (r : V) (a : C)
    (X : V → C) :
    (addBoundary I r a).constraintSatisfied X (freshBoundaryConstraint I r a) ↔ X r ≠ a :=
  Iff.rfl

/-- Every boundary coin in the enlarged instance is either an old labelled
coin or the unique newly added one. -/
lemma boundaryCoin_exists (I : PinningData V C) (r : V) (a : C)
    (ω : (addBoundary I r a).Constraint → Bool) (u : V) (c : C) :
    (∃ i : Fin ((addBoundary I r a).boundaryCount u c), ω (Sum.inr ⟨u, c, i⟩) = true) ↔
      (∃ i : Fin (I.boundaryCount u c),
        ω (boundaryConstraintEmbedding I r a (Sum.inr ⟨u, c, i⟩)) = true) ∨
      (u = r ∧ c = a ∧ ω (freshBoundaryConstraint I r a) = true) := by
  constructor
  · rintro ⟨i, hi⟩
    by_cases hold : i.val < I.boundaryCount u c
    · left
      refine ⟨⟨i.val, hold⟩, ?_⟩
      convert hi using 1
      rfl
    · right
      have hlt := i.isLt
      change i.val < I.boundaryCount u c + (if u = r ∧ c = a then 1 else 0) at hlt
      have hur : u = r ∧ c = a := by
        by_contra h
        rw [if_neg h] at hlt
        omega
      rcases hur with ⟨rfl, rfl⟩
      refine ⟨rfl, rfl, ?_⟩
      have hval : i.val = I.boundaryCount u c := by simp only [and_self, if_true] at hlt; omega
      have heq : i = ⟨I.boundaryCount u c, by simp only [addBoundary_count, and_self, ↓reduceIte,
          lt_add_iff_pos_right, Order.lt_one_iff]⟩ := Fin.ext hval
      simpa only [heq, freshBoundaryConstraint] using hi
  · rintro (⟨i, hi⟩ | ⟨rfl, rfl, hi⟩)
    · exact ⟨boundaryIndexEmbedding I r a u c i, hi⟩
    · exact ⟨⟨I.boundaryCount u c, by simp only [addBoundary_count, and_self, ↓reduceIte,
        lt_add_iff_pos_right, Order.lt_one_iff]⟩, hi⟩

/-- Adding a boundary occurrence cannot alter the active free graph. -/
lemma activeGraph_addBoundary (I : PinningData V C) (r : V) (a : C)
    (X : V → C) (ω : (addBoundary I r a).Constraint → Bool) :
    activeGraph (addBoundary I r a) (activatedSet (addBoundary I r a) X ω) =
      activeGraph I (activatedSet I X (fun k => ω (boundaryConstraintEmbedding I r a k))) := by
  apply SimpleGraph.ext
  funext u v
  simp only [activeGraph, mem_activatedSet]
  rfl

lemma mem_activeList_activated (I : PinningData V C) (X : V → C)
    (ω : I.Constraint → Bool) (u : V) (c : C) :
    c ∈ activeList I (activatedSet I X ω) u ↔
      ¬ ((∃ i : Fin (I.boundaryCount u c), ω (Sum.inr ⟨u, c, i⟩) = true) ∧ X u ≠ c) := by
  simp only [activeList, Finset.mem_filter, Finset.mem_univ, true_and,
    mem_activatedSet, PinningData.constraintSatisfied, exists_and_right]

/-- The new labelled occurrence either does nothing, or deletes exactly
its colour from exactly its vertex's active list. -/
lemma activeList_addBoundary (I : PinningData V C) (r : V) (a : C)
    (X : V → C) (ω : (addBoundary I r a).Constraint → Bool) (u : V) :
    activeList (addBoundary I r a) (activatedSet (addBoundary I r a) X ω) u =
      if ω (freshBoundaryConstraint I r a) = true ∧ X r ≠ a ∧ u = r then
        (activeList I (activatedSet I X
          (fun k => ω (boundaryConstraintEmbedding I r a k))) u).erase a
      else activeList I (activatedSet I X
          (fun k => ω (boundaryConstraintEmbedding I r a k))) u := by
  ext c
  rw [mem_activeList_activated, boundaryCoin_exists]
  by_cases hf : ω (freshBoundaryConstraint I r a) = true
  · by_cases hx : X r ≠ a
    · by_cases hu : u = r
      · subst u
        rw [if_pos ⟨hf, hx, rfl⟩, Finset.mem_erase, mem_activeList_activated]
        by_cases hc : c = a
        · subst c
          simp only [boundaryConstraintEmbedding_boundary, addBoundary_count, true_and, and_self,
              hf, or_true, ne_eq, hx, not_false_eq_true, not_true_eq_false, and_true, not_exists,
              Bool.not_eq_true, false_and]
        · simp only [boundaryConstraintEmbedding_boundary, addBoundary_count, true_and, hc,
            and_false, false_and, or_false, ne_eq, not_and, Decidable.not_not, forall_exists_index,
            not_false_eq_true]
      · rw [if_neg (by tauto), mem_activeList_activated]
        simp only [boundaryConstraintEmbedding_boundary, addBoundary_count, hu, false_and, or_false,
            ne_eq, not_and, Decidable.not_not, forall_exists_index]
    · rw [if_neg (by tauto), mem_activeList_activated]
      by_cases hu : u = r
      · subst u
        by_cases hc : c = a
        · subst c
          simp only [boundaryConstraintEmbedding_boundary, addBoundary_count, true_and, and_self,
              hx, and_false, not_false_eq_true]
        · simp only [boundaryConstraintEmbedding_boundary, addBoundary_count, true_and, hc,
            and_false, false_and, or_false, ne_eq, not_and, Decidable.not_not, forall_exists_index]
      · simp only [boundaryConstraintEmbedding_boundary, addBoundary_count, hu, false_and, or_false,
          ne_eq, not_and, Decidable.not_not, forall_exists_index]
  · rw [if_neg (by tauto), mem_activeList_activated]
    simp only [boundaryConstraintEmbedding_boundary, addBoundary_count, hf, Bool.false_eq_true,
        and_false, or_false, ne_eq, not_and, Decidable.not_not, forall_exists_index]

/-- Exact active hard-instance identity under the shared old coins and one
new independent boundary coin. -/
lemma activeHardListInstance_addBoundary (I : PinningData V C) (r : V) (a : C)
    (X : V → C) (ω : (addBoundary I r a).Constraint → Bool) :
    activeHardListInstance (addBoundary I r a) (activatedSet (addBoundary I r a) X ω) =
      if ω (freshBoundaryConstraint I r a) = true ∧ X r ≠ a then
        deleteListColour (activeHardListInstance I (activatedSet I X
          (fun k => ω (boundaryConstraintEmbedding I r a k)))) r a
      else activeHardListInstance I (activatedSet I X
          (fun k => ω (boundaryConstraintEmbedding I r a k))) := by
  by_cases h : ω (freshBoundaryConstraint I r a) = true ∧ X r ≠ a
  · rw [if_pos h]
    unfold activeHardListInstance deleteListColour
    congr 1
    · exact activeGraph_addBoundary I r a X ω
    · funext u
      rw [activeList_addBoundary]
      simp only [h.1, true_and]
      exact if_congr ⟨And.right, fun hu => ⟨h.2, hu⟩⟩ rfl rfl
  · rw [if_neg h]
    unfold activeHardListInstance
    congr 1
    · exact activeGraph_addBoundary I r a X ω
    · funext u
      rw [activeList_addBoundary]
      rw [if_neg (fun hh => h ⟨hh.1, hh.2.1⟩)]

end
end ZeroFreeness.Potts

end

/-! ### Transplanted module `ZeroFreeness.Coupling.CV.DiscountConstraints` (`ZeroFreeness/Coupling/CV/DiscountConstraints.lean`) -/

section

/-! Physical target-constraint sets. Each free edge occurs once; each pinned
occurrence keeps its label. Distinct regular vertices have disjoint sets. -/
namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda PottsCI.FinDist
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]

def targetAt (X Y : V → C) (v w : V) : Prop :=
  X w = X v ∨ X w = Y v ∨ Y w = X v ∨ Y w = Y v

def regularAt (X Y : V → C) (v u : V) : Prop :=
  X u = Y u ∧ X u ≠ X v ∧ X u ≠ Y v

lemma regularAt_not_targetAt {X Y : V → C} {v u : V} (hu : regularAt X Y v u) :
    ¬ targetAt X Y v u := by
  rintro (hh | hh | hh | hh)
  · exact hu.2.1 hh
  · exact hu.2.2 hh
  · exact hu.2.1 (hu.1.trans hh)
  · exact hu.2.2 (hu.1.trans hh)

def constraintTargets (I : PinningData V C) (X Y : V → C) (v u : V) : I.Constraint → Prop
  | .inl e => ∃ w, e.val = s(u, w) ∧ targetAt X Y v w
  | .inr i => i.1 = u ∧ (i.2.1 = X v ∨ i.2.1 = Y v)

def targetConstraints (I : PinningData V C) (X Y : V → C) (v u : V) : Finset I.Constraint :=
  Finset.univ.filter (constraintTargets I X Y v u)

@[simp] lemma mem_targetConstraints (I : PinningData V C) (X Y : V → C)
    (v u : V) (k : I.Constraint) : k ∈ targetConstraints I X Y v u ↔ constraintTargets I X Y v u k := by
  simp only [targetConstraints, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The disjoint index set giving every target occurrence exactly once. -/
abbrev TargetConstraintIndex (I : PinningData V C) (X Y : V → C) (v u : V) :=
  {w : V // I.graph.Adj u w ∧ targetAt X Y v w} ⊕
    {i : I.BoundaryOccurrence // i.1 = u ∧ (i.2.1 = X v ∨ i.2.1 = Y v)}

def targetConstraintIndexMap (I : PinningData V C) (X Y : V → C) (v u : V) :
    TargetConstraintIndex I X Y v u → {k : I.Constraint // k ∈ targetConstraints I X Y v u}
  | .inl w => ⟨.inl ⟨s(u, w.val), by rw [SimpleGraph.mem_edgeFinset]; exact w.property.1⟩,
      (mem_targetConstraints I X Y v u _).mpr ⟨w.val, rfl, w.property.2⟩⟩
  | .inr i => ⟨.inr i.val, (mem_targetConstraints I X Y v u _).mpr i.property⟩

lemma targetConstraintIndexMap_bijective (I : PinningData V C) (X Y : V → C) (v u : V) :
    Function.Bijective (targetConstraintIndexMap I X Y v u) := by
  constructor
  · intro i j heq
    cases i with
    | inl w =>
      cases j with
      | inl t =>
        apply congrArg Sum.inl
        apply Subtype.ext
        have he : s(u, w.val) = s(u, t.val) := by
          exact congrArg Subtype.val (Sum.inl.inj (congrArg Subtype.val heq))
        rcases Sym2.eq_iff.mp he with ⟨_, hh⟩ | ⟨hut, hwu⟩
        · exact hh
        · exact hwu.trans hut
      | inr t => simp only [targetConstraintIndexMap, Subtype.mk.injEq, reduceCtorEq] at heq
    | inr i =>
      cases j with
      | inl t => simp only [targetConstraintIndexMap, Subtype.mk.injEq, reduceCtorEq] at heq
      | inr j =>
        exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj (congrArg Subtype.val heq)))
  · intro k
    obtain ⟨k, hk⟩ := k
    rw [mem_targetConstraints] at hk
    cases k with
    | inl e =>
      obtain ⟨w, he, hw⟩ := hk
      have hadj : I.graph.Adj u w := by
        have hh := e.property
        rw [he, SimpleGraph.mem_edgeFinset] at hh
        exact hh
      refine ⟨.inl ⟨w, hadj, hw⟩, ?_⟩
      apply Subtype.ext
      exact congrArg Sum.inl (Subtype.ext he.symm)
    | inr i => exact ⟨.inr ⟨i, hk⟩, rfl⟩

/-- Exact physical factor count, including target multiplicities on the boundary. -/
theorem targetConstraints_card (I : PinningData V C) (X Y : V → C) (v u : V) :
    (targetConstraints I X Y v u).card =
      ((I.graph.neighborFinset u).filter (targetAt X Y v)).card +
        ∑ c ∈ Finset.univ.filter (fun c => c = X v ∨ c = Y v), I.boundaryCount u c := by
  classical
  have hc := Fintype.card_congr (Equiv.ofBijective _ (targetConstraintIndexMap_bijective I X Y v u))
  rw [Fintype.card_coe] at hc
  change Fintype.card (_ ⊕ _) = _ at hc
  rw [Fintype.card_sum] at hc
  rw [← hc]
  congr 1
  · simp only [Fintype.card_subtype]
    congr 1
    ext w
    simp [SimpleGraph.mem_neighborFinset]
  · rw [Fintype.card_subtype, Finset.card_eq_sum_ones]
    rw [Finset.sum_filter, Fintype.sum_sigma]
    rw [Finset.sum_eq_single u]
    · rw [Fintype.sum_sigma, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro c _
      by_cases hc : c = X v ∨ c = Y v <;> simp [hc]
    · intro w _ hwu
      rw [Fintype.sum_sigma]
      simp [hwu]
    · simp

lemma targetConstraints_root_edge_mem (I : PinningData V C) (X Y : V → C)
    (v : V) (u : I.graph.neighborSet v) :
    rootFreeConstraint I v u ∈ targetConstraints I X Y v u.val := by
  rw [mem_targetConstraints]
  refine ⟨v, Sym2.eq_swap, ?_⟩
  exact Or.inl rfl

/-- Removing the root edge leaves precisely the blocker exponent of the
input incidence; no free edge is duplicated. -/
theorem targetConstraints_erase_root_card (I : PinningData V C) (X Y : V → C)
    (v : V) (u : I.graph.neighborSet v) :
    ((targetConstraints I X Y v u.val).erase (rootFreeConstraint I v u)).card =
      blockerCount I X Y v u.val := by
  classical
  have hm := targetConstraints_root_edge_mem I X Y v u
  rw [Finset.card_erase_of_mem hm, targetConstraints_card]
  let B := (I.graph.neighborFinset u.val).filter (targetAt X Y v)
  have hvB : v ∈ B := by
    apply Finset.mem_filter.mpr
    exact ⟨by simpa only [SimpleGraph.mem_neighborFinset] using u.property.symm, Or.inl rfl⟩
  have he : B.erase v = freeBlockers I X Y v u.val := by
    ext w
    simp only [B, freeBlockers, Finset.mem_erase, Finset.mem_filter]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h2, h1, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h2, h1, h3⟩⟩
  have hc := Finset.card_erase_of_mem hvB
  rw [he] at hc
  have hpos := Finset.card_pos.mpr ⟨v, hvB⟩
  change B.card + _ - 1 = (freeBlockers I X Y v u.val).card + _
  omega

/-- At a regular vertex, every collected target constraint is eligible in
both marginal configurations. -/
lemma targetConstraints_satisfied (I : PinningData V C) (X Y : V → C) (v u : V)
    (hu : regularAt X Y v u) (hagree : ∀ w, w ≠ v → X w = Y w)
    (k : I.Constraint) (hk : k ∈ targetConstraints I X Y v u) :
    I.constraintSatisfied X k ∧ I.constraintSatisfied Y k := by
  rw [mem_targetConstraints] at hk
  cases k with
  | inl e =>
    obtain ⟨w, he, hw⟩ := hk
    have hxw : X w = X v ∨ X w = Y v := by
      by_cases hwv : w = v
      · subst w; exact Or.inl rfl
      · unfold targetAt at hw
        rw [← hagree w hwv] at hw
        tauto
    have hyw : Y w = X v ∨ Y w = Y v := by
      by_cases hwv : w = v
      · subst w; exact Or.inr rfl
      · rw [← hagree w hwv]; exact hxw
    change Sym2.lift _ e.val ∧ Sym2.lift _ e.val
    rw [he]
    change X u ≠ X w ∧ Y u ≠ Y w
    constructor
    · intro hh; exact hxw.elim (fun h => hu.2.1 (hh.trans h)) (fun h => hu.2.2 (hh.trans h))
    · intro hh; exact hyw.elim (fun h => hu.2.1 (hu.1.trans (hh.trans h)))
        (fun h => hu.2.2 (hu.1.trans (hh.trans h)))
  | inr i =>
    obtain ⟨w, c, j⟩ := i
    obtain ⟨rfl, hc⟩ := hk
    change X w ≠ c ∧ Y w ≠ c
    constructor
    · intro hh; exact hc.elim (fun h => hu.2.1 (hh.trans h)) (fun h => hu.2.2 (hh.trans h))
    · intro hh; exact hc.elim (fun h => hu.2.1 (hu.1.trans (hh.trans h)))
        (fun h => hu.2.2 (hu.1.trans (hh.trans h)))

/-- An active bit in the physical collected set is an actual blocker in
one of the two target transitions, or an active edge to the root. -/
theorem active_targetConstraint_is_blocker (I : PinningData V C) (X Y : V → C)
    (ω : I.Constraint → Bool) (v u : V) (hu : regularAt X Y v u)
    (hagree : ∀ w, w ≠ v → X w = Y w)
    (k : I.Constraint) (hk : k ∈ targetConstraints I X Y v u) (hcoin : ω k = true) :
    X v ∉ (activeHardListInstance I (activatedSet I Y ω)).list u ∨
    Y v ∉ (activeHardListInstance I (activatedSet I X ω)).list u ∨
    ∃ w, ((activeHardListInstance I (activatedSet I X ω)).graph ⊔
      (activeHardListInstance I (activatedSet I Y ω)).graph).Adj u w ∧
      (X w = X v ∨ X w = Y v ∨ Y w = X v ∨ Y w = Y v) := by
  have hs := targetConstraints_satisfied I X Y v u hu hagree k hk
  rw [mem_targetConstraints] at hk
  cases k with
  | inl e =>
    obtain ⟨w, he, hw⟩ := hk
    exact Or.inr (Or.inr ⟨w, Or.inl ⟨e, (mem_activatedSet I X ω _).mpr ⟨hcoin, hs.1⟩, he⟩, hw⟩)
  | inr i =>
    obtain ⟨w, c, j⟩ := i
    obtain ⟨rfl, hc⟩ := hk
    have hx : c ∉ (activeHardListInstance I (activatedSet I X ω)).list w := by
      rw [activeHardListInstance, Potts.mem_activeList_activated]
      push Not
      exact ⟨⟨j, hcoin⟩, hs.1⟩
    have hy : c ∉ (activeHardListInstance I (activatedSet I Y ω)).list w := by
      rw [activeHardListInstance, Potts.mem_activeList_activated]
      push Not
      exact ⟨⟨j, hcoin⟩, hs.2⟩
    rcases hc with hc | hc
    · exact Or.inl (hc ▸ hy)
    · exact Or.inr (Or.inl (hc ▸ hx))

end
end ZeroFreeness.Appendix.CV

end

/-! ### Transplanted module `ZeroFreeness.Coupling.Foundations.CoinRestriction` (`ZeroFreeness/Coupling/Foundations/CoinRestriction.lean`) -/

section

/-! Restricting independent common coins to any injected subset of labels. -/

namespace ZeroFreeness
open PottsCI PottsCI.FinDist
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section

variable {K L A : Type*} [Fintype K] [Fintype L]
  [DecidableEq K] [DecidableEq L] [Fintype A]

theorem expectReal_product_embedding (p : L → FinDist A) (e : K ↪ L)
    (f : K → A → ℝ) :
    expectReal (productLaw p) (fun ω => ∏ k, f k (ω (e k))) =
      ∏ k, expectReal (p (e k)) (f k) := by
  let g (l : L) (a : A) : ℝ := ∏ k : K, if e k = l then f k a else 1
  have hprod (ω : L → A) : (∏ l : L, g l (ω l)) = ∏ k : K, f k (ω (e k)) := by
    unfold g
    rw [Finset.prod_comm]
    apply Finset.prod_congr rfl
    intro k _
    simp only [Finset.prod_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hcoord (l : L) : expectReal (p l) (g l) =
      ∏ k : K, if e k = l then expectReal (p l) (f k) else 1 := by
    by_cases hl : ∃ k : K, e k = l
    · obtain ⟨k, rfl⟩ := hl
      have he (j : K) : e j = e k ↔ j = k := e.injective.eq_iff
      simp only [he, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte, g]
    · have he (k : K) : e k ≠ l := fun h => hl ⟨k, h⟩
      simp only [he, ↓reduceIte, Finset.prod_const_one, expectReal_const, g]
  have h := expectReal_productLaw p g
  simp_rw [hprod, hcoord] at h
  rw [Finset.prod_comm] at h
  simpa only [Finset.prod_ite_eq, Finset.mem_univ, ↓reduceIte] using h

/-- A coordinate restriction of a product law is exactly the corresponding
product of marginals, even when the complement is empty. -/
theorem map_productLaw_embedding (p : L → FinDist A) (e : K ↪ L) :
    mapLaw (productLaw p) (fun ω k => ω (e k)) = productLaw (fun k => p (e k)) := by
  apply FinDist.ext
  funext x
  have h := expectReal_product_embedding p e (fun k a => if x k = a then (1 : ℝ) else 0)
  have he (ω : L → A) : (∏ k : K, if x k = ω (e k) then (1 : ℝ) else 0) =
      if x = (fun k => ω (e k)) then (1 : ℝ) else 0 := by
    simp only [Fintype.prod_boole, funext_iff]
  simp_rw [he] at h
  simpa only [mapLaw, productLaw, FinDist.pure, bind_w, mul_ite, mul_one, mul_zero, expectReal,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] using h

/-- Public common-coin restriction interface used when adding a labelled
boundary constraint. -/
theorem map_commonCoinLaw_embedding (e : K ↪ L) (t : ℝ) (ht : t ∈ Set.Icc 0 1) :
    mapLaw (commonCoinLaw (K := L) t ht) (fun ω k => ω (e k)) =
      commonCoinLaw (K := K) t ht :=
  map_productLaw_embedding (fun _ : L => bernoulliLaw t ht) e

end
end ZeroFreeness

end

/-! ### Transplanted module `ZeroFreeness.Coupling.CV.Coins` (`ZeroFreeness/Coupling/CV/Coins.lean`) -/

section

/-! Exact probabilities and independence of finite labelled common-coin
patterns, including the endpoint activation parameters. -/
namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.FinDist
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {K : Type*} [Fintype K] [DecidableEq K]

def coinPattern (A B : Finset K) (ω : K → Bool) : Prop :=
  (∀ k ∈ A, ω k = true) ∧ ∀ k ∈ B, ω k = false

def coinPatternProbability (t : ℝ) (ht : t ∈ Set.Icc 0 1) (A B : Finset K) : ℝ :=
  expectReal (commonCoinLaw t ht) (fun ω => if coinPattern A B ω then 1 else 0)

lemma prod_membership_const (S : Finset K) (z : ℝ) :
    (∏ k : K, if k ∈ S then z else 1) = z ^ S.card := by
  rw [Finset.prod_ite]
  simp

theorem coinPatternProbability_eq (t : ℝ) (ht : t ∈ Set.Icc 0 1)
    (A B : Finset K) (hAB : Disjoint A B) :
    coinPatternProbability t ht A B = t ^ A.card * (1 - t) ^ B.card := by
  let f (k : K) (b : Bool) : ℝ :=
    if (k ∈ A → b = true) ∧ (k ∈ B → b = false) then 1 else 0
  have he (ω : K → Bool) : (∏ k, f k (ω k)) =
      if coinPattern A B ω then 1 else 0 := by
    simp only [Fintype.prod_boole, forall_and, coinPattern, f]
    split_ifs with hh
    · exact (if_pos hh).symm
    · exact (if_neg hh).symm
  have hc (k : K) : expectReal (bernoulliLaw t ht) (f k) =
      (if k ∈ A then t else 1) * (if k ∈ B then 1 - t else 1) := by
    by_cases ha : k ∈ A
    · have hb : k ∉ B := Finset.disjoint_left.mp hAB ha
      simp only [expectReal, Fintype.univ_bool, bernoulliLaw, ha, forall_const, hb,
          IsEmpty.forall_iff, and_true, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
          Finset.mem_insert, Finset.mem_singleton, Bool.true_eq_false, or_false, ↓reduceIte, f]
    · by_cases hb : k ∈ B <;> simp only [expectReal, Fintype.univ_bool, bernoulliLaw, ha,
        IsEmpty.forall_iff, hb, forall_const, true_and, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_insert, Bool.false_eq_true, Finset.mem_singleton, or_true,
        ↓reduceIte, one_mul, f, and_self, Bool.true_eq_false, not_false_eq_true, Finset.sum_insert,
        Finset.sum_singleton, add_sub_cancel]
  have hp := expectReal_productLaw (fun _ : K => bernoulliLaw t ht) f
  simp_rw [he, hc] at hp
  rw [Finset.prod_mul_distrib, prod_membership_const, prod_membership_const] at hp
  exact hp

theorem coinPatternProbability_eq_inactive (x : ℝ) (hx : x ∈ Set.Icc 0 1)
    (A B : Finset K) (hAB : Disjoint A B) :
    coinPatternProbability (1 - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩ A B =
      (1 - x) ^ A.card * x ^ B.card := by
  simpa only [sub_sub_cancel] using coinPatternProbability_eq (1 - x)
    ⟨by linarith [hx.2], by linarith [hx.1]⟩ A B hAB

lemma coinPattern_and_false (A B D : Finset K) (ω : K → Bool) :
    coinPattern A B ω ∧ (∀ k ∈ D, ω k = false) ↔ coinPattern A (B ∪ D) ω := by
  simp only [coinPattern, Finset.mem_union, or_imp, forall_and]
  tauto

/-- A finite true/false pattern is independent of all-false constraints on
a disjoint set. -/
theorem coinPattern_and_false_expect (t : ℝ) (ht : t ∈ Set.Icc 0 1)
    (A B D : Finset K) (hAB : Disjoint A B) (hD : Disjoint (A ∪ B) D) :
    expectReal (commonCoinLaw t ht)
      (fun ω => if coinPattern A B ω ∧ (∀ k ∈ D, ω k = false) then 1 else 0) =
      coinPatternProbability t ht A B * (1 - t) ^ D.card := by
  have hAD : Disjoint A D := (Finset.disjoint_union_left.mp hD).1
  have hBD : Disjoint B D := (Finset.disjoint_union_left.mp hD).2
  simp only [coinPattern_and_false]
  change coinPatternProbability t ht A (B ∪ D) = _
  rw [coinPatternProbability_eq t ht A (B ∪ D) (Finset.disjoint_union_right.mpr ⟨hAB, hAD⟩),
    coinPatternProbability_eq t ht A B hAB, Finset.card_union_of_disjoint hBD, pow_add]
  ring

end
end ZeroFreeness.Appendix.CV

end

/-! ### Transplanted module `ZeroFreeness.Coupling.CV.DiscountActivation` (`ZeroFreeness/Coupling/CV/DiscountActivation.lean`) -/

section

/-! Safe physical activation events give the actual feasible singleton
cross moves used by the ordered-incidence discount. -/
namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda PottsCI.FinDist RootComponentGeometry
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]

def safeActivation (I : PinningData V C) (X Y : V → C) (v : V)
    (u : I.graph.neighborSet v) (ω : I.Constraint → Bool) : Prop :=
  ω (rootFreeConstraint I v u) = true ∧
    ∀ k ∈ (targetConstraints I X Y v u.val).erase (rootFreeConstraint I v u), ω k = false

lemma safeActivation_pattern (I : PinningData V C) (X Y : V → C) (v : V)
    (u : I.graph.neighborSet v) (ω : I.Constraint → Bool) :
    safeActivation I X Y v u ω ↔
      coinPattern {rootFreeConstraint I v u}
        ((targetConstraints I X Y v u.val).erase (rootFreeConstraint I v u)) ω := by
  simp only [safeActivation, Finset.mem_erase, ne_eq, mem_targetConstraints, and_imp, Sum.forall,
    Subtype.forall, SimpleGraph.mem_edgeFinset, coinPattern, Finset.mem_singleton, forall_eq]

/-- The safe-event probability is exactly the deterministic geometric score. -/
theorem safeActivation_probability (I : PinningData V C) (X Y : V → C) (v : V)
    (u : I.graph.neighborSet v) (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    expectReal (commonCoinLaw (K := I.Constraint) (1 - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩)
      (fun ω => if safeActivation I X Y v u ω then (1 : ℝ) else 0) =
      (1 - x) * x^(blockerCount I X Y v u.val) := by
  simp_rw [safeActivation_pattern]
  have hdis : Disjoint ({rootFreeConstraint I v u} : Finset I.Constraint)
      ((targetConstraints I X Y v u.val).erase (rootFreeConstraint I v u)) := by simp only [Finset.disjoint_singleton_left,
          Finset.mem_erase, ne_eq, not_true_eq_false, mem_targetConstraints, false_and,
          not_false_eq_true]
  have hh := coinPatternProbability_eq_inactive x hx _ _ hdis
  change expectReal _ _ = _ at hh
  simpa only [Finset.card_singleton, pow_one, targetConstraints_erase_root_card] using hh

lemma rootFreeConstraint_edge_ne (I : PinningData V C) (v : V) (u : I.graph.neighborSet v)
    (e : I.FreeEdge) (w : V) (he : e.val = s(u.val, w)) (hwv : w ≠ v) :
    (Sum.inl e : I.Constraint) ≠ rootFreeConstraint I v u := by
  intro hh
  have heq : s(u.val, w) = s(v, u.val) := by
    exact he.symm.trans (congrArg Subtype.val (Sum.inl.inj hh))
  rcases Sym2.eq_iff.mp heq with ⟨huv, _⟩ | ⟨_, hwv'⟩
  · exact u.property.ne huv.symm
  · exact hwv hwv'

lemma safeActivation_no_other_target_edge (I : PinningData V C) (X Y : V → C) (v : V)
    (u : I.graph.neighborSet v) (ω : I.Constraint → Bool)
    (hsafe : safeActivation I X Y v u ω) (w : V) (hwv : w ≠ v)
    (htarget : targetAt X Y v w) :
    ¬ (activeGraph I (activatedSet I X ω)).Adj u.val w ∧
      ¬ (activeGraph I (activatedSet I Y ω)).Adj u.val w := by
  have hno (Q : V → C) : ¬ (activeGraph I (activatedSet I Q ω)).Adj u.val w := by
    rintro ⟨e, heA, he⟩
    have heT : (Sum.inl e : I.Constraint) ∈ targetConstraints I X Y v u.val :=
      (mem_targetConstraints I X Y v u.val _).mpr ⟨w, he, htarget⟩
    have heE := Finset.mem_erase.mpr ⟨rootFreeConstraint_edge_ne I v u e w he hwv, heT⟩
    have hz := hsafe.2 _ heE
    have hp := (mem_activatedSet I Q ω _).mp heA
    rw [hz] at hp
    exact Bool.noConfusion hp.1
  exact ⟨hno X, hno Y⟩

lemma safeActivation_target_list (I : PinningData V C) (X Y : V → C) (v : V)
    (u : I.graph.neighborSet v) (ω : I.Constraint → Bool)
    (hsafe : safeActivation I X Y v u ω) (c : C) (hc : c = X v ∨ c = Y v)
    (Q : V → C) : c ∈ activeList I (activatedSet I Q ω) u.val := by
  rw [Potts.mem_activeList_activated]
  rintro ⟨⟨i, hi⟩, _⟩
  have hm : (Sum.inr ⟨u.val, c, i⟩ : I.Constraint) ∈
      (targetConstraints I X Y v u.val).erase (rootFreeConstraint I v u) := by
    apply Finset.mem_erase.mpr
    exact ⟨by simp only [rootFreeConstraint, ne_eq, reduceCtorEq, not_false_eq_true],
        (mem_targetConstraints I X Y v u.val _).mpr ⟨rfl, hc⟩⟩
  rw [hsafe.2 _ hm] at hi
  exact Bool.noConfusion hi

/-- Safe activations realize the graph/list hypotheses of the singleton
matching theorem; these properties are consequences of the actual bits. -/
theorem safeActivation_singletons (I : PinningData V C) (X Y : V → C) (v : V)
    (u : I.graph.neighborSet v) (ω : I.Constraint → Bool)
    (hroot : X v ≠ Y v) (hu : regularAt X Y v u.val)
    (hagree : ∀ w, w ≠ v → X w = Y w) (hsafe : safeActivation I X Y v u ω) :
    u.val ∈ rootNeighbours (activeHardListInstance I (activatedSet I X ω)) X v (X u.val) ∧
    flipSet (activeHardListInstance I (activatedSet I X ω)).graph X u.val (Y v) = {u.val} ∧
    flipSet (activeHardListInstance I (activatedSet I Y ω)).graph Y u.val (X v) = {u.val} ∧
    flipAllowed (activeHardListInstance I (activatedSet I X ω)) {u.val} (Function.update X u.val (Y v)) ∧
    flipAllowed (activeHardListInstance I (activatedSet I Y ω)) {u.val} (Function.update Y u.val (X v)) := by
  have heT := targetConstraints_root_edge_mem I X Y v u
  have heSat := targetConstraints_satisfied I X Y v u.val hu hagree _ heT
  have hneX : Y v ≠ X u.val := hu.2.2.symm
  have hneY : X v ≠ Y u.val := by rw [← hu.1]; exact hu.2.1.symm
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply mem_rootNeighbours.mpr
    refine ⟨?_, rfl⟩
    rw [activeHardListInstance, activeGraph_root_adj_iff]
    exact (mem_activatedSet I X ω _).mpr ⟨hsafe.1, heSat.1⟩
  · apply root_flipSet_singleton_of_no_neighbours (activeHardListInstance I (activatedSet I X ω)) X u.val (Y v) hneX
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro w hw
    obtain ⟨hed, hcol⟩ := mem_rootNeighbours.mp hw
    have hwv : w ≠ v := by intro hh; subst w; exact hroot hcol
    exact (safeActivation_no_other_target_edge I X Y v u ω hsafe w hwv (Or.inr (Or.inl hcol))).1 hed
  · apply root_flipSet_singleton_of_no_neighbours (activeHardListInstance I (activatedSet I Y ω)) Y u.val (X v) hneY
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro w hw
    obtain ⟨hed, hcol⟩ := mem_rootNeighbours.mp hw
    have hwv : w ≠ v := by intro hh; subst w; exact hroot hcol.symm
    exact (safeActivation_no_other_target_edge I X Y v u ω hsafe w hwv (Or.inr (Or.inr (Or.inl hcol)))).2 hed
  · intro w hw
    have hw := Finset.mem_singleton.mp hw
    subst w
    simpa only [activeHardListInstance, Function.update_self] using
      safeActivation_target_list I X Y v u ω hsafe (Y v) (Or.inr rfl) X
  · intro w hw
    have hw := Finset.mem_singleton.mp hw
    subst w
    simpa only [activeHardListInstance, Function.update_self] using
      safeActivation_target_list I X Y v u ω hsafe (X v) (Or.inl rfl) Y

/-- The output cross-pair mass is certified on the physical safe event. -/
theorem fullHardCoupling_safe_cross_lower [Nonempty V] [Nonempty C]
    (I : PinningData V C) (X Y : V → C) (v : V) (u : I.graph.neighborSet v)
    (ω : I.Constraint → Bool) (hroot : X v ≠ Y v)
    (hu : regularAt X Y v u.val) (hagree : ∀ w, w ≠ v → X w = Y w)
    (choice : GlobalChoice (activatedSet_rootLocal I X Y ω v (X v) (Y v) rfl rfl hroot hagree))
    (hsafe : safeActivation I X Y v u ω) :
    (1 - 81 / 250) / ((Fintype.card V : ℝ) * Fintype.card C) ≤
      (fullHardCoupling (activatedSet_rootLocal I X Y ω v (X v) (Y v) rfl rfl hroot hagree) choice).w
        (Function.update X u.val (Y v)) (Function.update Y u.val (X v)) := by
  obtain ⟨hmem, hx, hy, hax, hay⟩ := safeActivation_singletons I X Y v u ω hroot hu hagree hsafe
  apply fullHardCoupling_singleton_cross_lower _ choice hu.2.1 hu.2.2 hmem hx hy
  · rw [hx, flipConfiguration_singleton]; exact hax
  · rw [hy, flipConfiguration_singleton]; exact hay

end
end ZeroFreeness.Appendix.CV

end

/-! ### Transplanted module `ZeroFreeness.Coupling.CV.DiscountLoss` (`ZeroFreeness/Coupling/CV/DiscountLoss.lean`) -/

section

/-! Pointwise loss accounting for the input root discount. Root, endpoint,
and newly created neighbour blockers are charged separately. -/
namespace ZeroFreeness.Appendix.CV
open PottsCI
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]

def rootFixed (X Y U Z : V → C) (v : V) : Prop := U v = X v ∧ Z v = Y v

def badAt (X Y U Z : V → C) (v u : V) : Prop :=
  ¬ (U u = Z u ∧ U u ≠ X v ∧ U u ≠ Y v)

def regularOtherNeighbours (I : PinningData V C) (X Y : V → C) (v u : V) : Finset V :=
  (I.graph.neighborFinset u).filter fun w => w ≠ v ∧
    X w = Y w ∧ X w ≠ X v ∧ X w ≠ Y v

def newTargetCount (I : PinningData V C) (X Y U Z : V → C) (v u : V) : ℕ :=
  ((regularOtherNeighbours I X Y v u).filter fun w => badAt X Y U Z v w).card

lemma blockerCount_le_add_newTargetCount (I : PinningData V C) (X Y U Z : V → C)
    (v u : V) (hfixed : rootFixed X Y U Z v)
    (hagree : ∀ w, w ≠ v → X w = Y w) :
    blockerCount I U Z v u ≤ blockerCount I X Y v u + newTargetCount I X Y U Z v u := by
  classical
  have hsub : freeBlockers I U Z v u ⊆ freeBlockers I X Y v u ∪
      ((regularOtherNeighbours I X Y v u).filter fun w => badAt X Y U Z v w) := by
    intro w hw
    obtain ⟨hadj, hwv, htarget⟩ := Finset.mem_filter.mp hw
    by_cases hold : w ∈ freeBlockers I X Y v u
    · exact Finset.mem_union_left _ hold
    · apply Finset.mem_union_right
      apply Finset.mem_filter.mpr
      have hXw : X w ≠ X v ∧ X w ≠ Y v := by
        constructor
        · intro hh; exact hold (Finset.mem_filter.mpr ⟨hadj, hwv, Or.inl hh⟩)
        · intro hh; exact hold (Finset.mem_filter.mpr ⟨hadj, hwv, Or.inr (Or.inl hh)⟩)
      refine ⟨Finset.mem_filter.mpr ⟨hadj, hwv, hagree w hwv, hXw⟩, ?_⟩
      intro hgood
      rw [hfixed.1, hfixed.2] at htarget
      rcases htarget with ht | ht | ht | ht
      · exact hgood.2.1 ht
      · exact hgood.2.2 ht
      · exact hgood.2.1 (hgood.1.trans ht)
      · exact hgood.2.2 (hgood.1.trans ht)
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  unfold blockerCount
  change (freeBlockers I U Z v u).card + _ ≤ (freeBlockers I X Y v u).card + _ + _
  rw [hfixed.1, hfixed.2]
  unfold newTargetCount
  omega

lemma power_decrease_le (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) (old new added : ℕ)
    (hcount : new ≤ old + added) :
    (1 - x) * x^old - (1 - x) * x^new ≤
      ((1 - x) * x^old) * (1 - x) * added := by
  have hp : x^(old + added) ≤ x^new := pow_le_pow_of_le_one hx.1 hx.2 hcount
  have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ x - 1 by linarith [hx.1]) added
  simp only [add_sub_cancel] at hb
  have hm := mul_le_mul_of_nonneg_left hb
    (mul_nonneg (sub_nonneg.mpr hx.2) (pow_nonneg hx.1 old))
  have hm' := mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr hx.2)
  rw [pow_add] at hm'
  linarith

/-- Conservative loss charged to one original root-neighbour discount. -/
def discountLoss (I : PinningData V C) (x : ℝ) (X Y U Z : V → C) (v u : V) : ℝ :=
  (if rootFixed X Y U Z v then 0 else incidenceDiscount I x X Y v u) +
    (if rootFixed X Y U Z v ∧ badAt X Y U Z v u then incidenceDiscount I x X Y v u else 0) +
    (if rootFixed X Y U Z v then
      incidenceDiscount I x X Y v u * (1 - x) * newTargetCount I X Y U Z v u else 0)

/-- If the root remains a disagreement, its output incidence retains the
input incidence after the explicit target-loss charges. -/
theorem incidenceDiscount_loss_le (I : PinningData V C) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (X Y U Z : V → C) (v u : V)
    (hagree : ∀ w, w ≠ v → X w = Y w) :
    incidenceDiscount I x X Y v u - discountLoss I x X Y U Z v u ≤
      if rootFixed X Y U Z v then incidenceDiscount I x U Z v u else 0 := by
  have hs := incidenceDiscount_nonneg I hx X Y v u
  have ht : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
  by_cases hf : rootFixed X Y U Z v
  · rw [if_pos hf]
    by_cases hb : badAt X Y U Z v u
    · have hout := incidenceDiscount_nonneg I hx U Z v u
      simp only [discountLoss, hf, hb, and_self, if_true, zero_add]
      have hn : 0 ≤ incidenceDiscount I x X Y v u * (1 - x) * newTargetCount I X Y U Z v u := by
        positivity
      linarith
    · have hgood := not_not.mp hb
      have hout : U u = Z u ∧ U u ≠ U v ∧ U u ≠ Z v := by
        simpa only [hf.1, hf.2] using hgood
      by_cases hi : X u = Y u ∧ X u ≠ X v ∧ X u ≠ Y v
      · simp only [discountLoss, if_pos hf, and_iff_right hf, if_neg hb, add_zero, zero_add]
        simp only [incidenceDiscount, if_pos hi, if_pos hout]
        have hp := power_decrease_le x hx (blockerCount I X Y v u)
          (blockerCount I U Z v u) (newTargetCount I X Y U Z v u)
          (blockerCount_le_add_newTargetCount I X Y U Z v u hf hagree)
        linarith
      · have hh : incidenceDiscount I x X Y v u = 0 := if_neg hi
        simp only [discountLoss, hh, zero_mul, ite_self, add_zero, sub_zero]
        exact incidenceDiscount_nonneg I hx U Z v u
  · simp only [discountLoss, hf, ↓reduceIte, false_and, add_zero, sub_self, Std.le_refl]

/-- Summing the root-incidence charges is a true pointwise bound for the
root portion of the full output-score double sum. -/
theorem root_score_loss_le (I : PinningData V C) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (X Y U Z : V → C) (v : V)
    (hagree : ∀ w, w ≠ v → X w = Y w) :
    vertexScore I x X Y v - (∑ u ∈ I.graph.neighborFinset v, discountLoss I x X Y U Z v u) ≤
      if rootFixed X Y U Z v then vertexScore I x U Z v else 0 := by
  change (∑ u ∈ I.graph.neighborFinset v, incidenceDiscount I x X Y v u) - _ ≤ _
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ u ∈ I.graph.neighborFinset v,
      if rootFixed X Y U Z v then incidenceDiscount I x U Z v u else 0 :=
        Finset.sum_le_sum fun u _ => incidenceDiscount_loss_le I hx X Y U Z v u hagree
    _ = _ := by by_cases hf : rootFixed X Y U Z v <;> simp only [hf, ↓reduceIte, incidenceDiscount,
        ne_eq, vertexScore, Finset.sum_const_zero]

end
end ZeroFreeness.Appendix.CV

end

/-! ### Transplanted module `ZeroFreeness.Coupling.CV.DiscountCredit` (`ZeroFreeness/Coupling/CV/DiscountCredit.lean`) -/

section

/-! Ordered-incidence credits occupy different first coordinates of the
actual output-score double sum. They are disjoint from every retained root score. -/
namespace ZeroFreeness.Appendix.CV
open PottsCI
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]

lemma blockerCount_cross (I : PinningData V C) (X Y : V → C) (v u w : V)
    (hu : regularAt X Y v u) :
    blockerCount I (Function.update X u (Y v)) (Function.update Y u (X v)) u w =
      (targetConstraints I X Y v w).card := by
  classical
  rw [targetConstraints_card]
  unfold blockerCount
  simp only [Function.update_self]
  congr 1
  · congr 1
    ext t
    by_cases htu : t = u
    · subst t
      simp only [Finset.mem_filter, ne_eq, not_true_eq_false, false_and, and_false]
      exact ⟨False.elim, fun hh => regularAt_not_targetAt hu hh.2⟩
    · simp only [Finset.mem_filter, Function.update_of_ne htu, targetAt]
      tauto
  · apply Finset.sum_congr
    · ext c; simp only [Finset.mem_filter]; tauto
    · intro c _; rfl

lemma incidenceDiscount_cross (I : PinningData V C) (x : ℝ) (X Y : V → C) (v u w : V)
    (hu : regularAt X Y v u) (hw : regularAt X Y v w) (hwu : w ≠ u) :
    incidenceDiscount I x (Function.update X u (Y v)) (Function.update Y u (X v)) u w =
      (1 - x) * x^(targetConstraints I X Y v w).card := by
  have hgood : Function.update X u (Y v) w = Function.update Y u (X v) w ∧
      Function.update X u (Y v) w ≠ Function.update X u (Y v) u ∧
      Function.update X u (Y v) w ≠ Function.update Y u (X v) u := by
    simp only [Function.update_of_ne hwu, Function.update_self]
    exact ⟨hw.1, hw.2.2, hw.2.1⟩
  unfold incidenceDiscount
  rw [if_pos hgood, blockerCount_cross I X Y v u w hu]

def crossCreditAt (I : PinningData V C) (x : ℝ) (X Y : V → C) (v u : V) (U Z : V → C) : ℝ :=
  if regularAt X Y v u ∧ I.graph.Adj v u ∧
      U = Function.update X u (Y v) ∧ Z = Function.update Y u (X v) then
    ∑ w ∈ regularOtherNeighbours I X Y v u, (1 - x) * x^(targetConstraints I X Y v w).card
  else 0

def crossCredit (I : PinningData V C) (x : ℝ) (X Y : V → C) (v : V) (U Z : V → C) : ℝ :=
  ∑ u, crossCreditAt I x X Y v u U Z

/-- One ordered-incidence credit is a subset of the actual score terms
whose disagreement is its first vertex. -/
theorem crossCreditAt_le_output_vertex (I : PinningData V C) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (X Y : V → C) (v u : V) (U Z : V → C)
    (hroot : X v ≠ Y v) :
    crossCreditAt I x X Y v u U Z ≤
      if u ≠ v ∧ U u ≠ Z u then vertexScore I x U Z u else 0 := by
  unfold crossCreditAt
  split_ifs with hm hout
  · obtain ⟨hu, _, rfl, rfl⟩ := hm
    calc
      _ = ∑ w ∈ regularOtherNeighbours I X Y v u,
          incidenceDiscount I x (Function.update X u (Y v)) (Function.update Y u (X v)) u w := by
        apply Finset.sum_congr rfl
        intro w hw
        obtain ⟨hadj, _, hw⟩ := Finset.mem_filter.mp hw
        symm
        exact incidenceDiscount_cross I x X Y v u w hu hw
          (show w ≠ u from (show I.graph.Adj u w by simpa only [SimpleGraph.mem_neighborFinset] using hadj).ne.symm)
      _ ≤ ∑ w ∈ I.graph.neighborFinset u,
          incidenceDiscount I x (Function.update X u (Y v)) (Function.update Y u (X v)) u w :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun w _ _ =>
          incidenceDiscount_nonneg I hx _ _ u w)
      _ = _ := rfl
  · obtain ⟨_, hadj, rfl, rfl⟩ := hm
    exact (hout ⟨hadj.ne.symm, by simpa only [Function.update_self] using hroot.symm⟩).elim
  · exact vertexScore_nonneg I hx U Z u
  · rfl

lemma outputScore_split_root (I : PinningData V C) (x : ℝ) (U Z : V → C) (v : V) :
    outputScore I x U Z = (if U v ≠ Z v then vertexScore I x U Z v else 0) +
      ∑ u, if u ≠ v ∧ U u ≠ Z u then vertexScore I x U Z u else 0 := by
  classical
  have hpoint (u : V) :
      (if U u ≠ Z u then vertexScore I x U Z u else 0) =
      (if u = v then (if U v ≠ Z v then vertexScore I x U Z v else 0) else 0) +
      (if u ≠ v ∧ U u ≠ Z u then vertexScore I x U Z u else 0) := by
    by_cases hu : u = v
    · subst u; simp only [ne_eq, ite_not, ↓reduceIte, not_true_eq_false, false_and, add_zero]
    · simp only [ne_eq, ite_not, hu, ↓reduceIte, not_false_eq_true, true_and, zero_add]
  unfold outputScore
  calc
    _ = ∑ u, ((if u = v then (if U v ≠ Z v then vertexScore I x U Z v else 0) else 0) +
        (if u ≠ v ∧ U u ≠ Z u then vertexScore I x U Z u else 0)) :=
      Finset.sum_congr rfl fun u _ => hpoint u
    _ = _ := by rw [Finset.sum_add_distrib]; simp only [ne_eq, ite_not, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]

/-- All cross credits and the retained root score use disjoint entries of
`outputScore`, on every output pair. -/
theorem retained_root_add_crossCredit_le_outputScore (I : PinningData V C) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (X Y U Z : V → C) (v : V)
    (hroot : X v ≠ Y v) :
    (if rootFixed X Y U Z v then vertexScore I x U Z v else 0) + crossCredit I x X Y v U Z ≤
      outputScore I x U Z := by
  rw [outputScore_split_root I x U Z v]
  apply add_le_add
  · by_cases hf : rootFixed X Y U Z v
    · have hne : U v ≠ Z v := by rw [hf.1, hf.2]; exact hroot
      rw [if_pos hf, if_pos hne]
    · rw [if_neg hf]
      split_ifs
      · exact vertexScore_nonneg I hx U Z v
      · rfl
  · exact Finset.sum_le_sum fun u _ => crossCreditAt_le_output_vertex I hx X Y v u U Z hroot

end
end ZeroFreeness.Appendix.CV

end

/-! ### Transplanted module `ZeroFreeness.Coupling.CV.DiscountAverage` (`ZeroFreeness/Coupling/CV/DiscountAverage.lean`) -/

section

/-! Actual activation averages for the ordered-incidence balance. The
safe event alone certifies a singleton cross pair, giving a stronger
credit than the additional-inactivity event in the printed argument. -/
namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda PottsCI.FinDist
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]

abbrev AdjacentChoices (I : PinningData V C) (X Y : V → C) (v : V)
    (hroot : X v ≠ Y v) (hagree : ∀ w, w ≠ v → X w = Y w) :=
  ∀ ω : I.Constraint → Bool,
    GlobalChoice (activatedSet_rootLocal I X Y ω v (X v) (Y v) rfl rfl hroot hagree)

def activityCoins (I : PinningData V C) (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    FinDist (I.Constraint → Bool) :=
  commonCoinLaw (1 - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩

def allTargetsInactive (I : PinningData V C) (X Y : V → C) (v u : V)
    (ω : I.Constraint → Bool) : Prop := ∀ k ∈ targetConstraints I X Y v u, ω k = false

def adjacentHardCoupling [Nonempty V] [Nonempty C]
    (I : PinningData V C) (X Y : V → C) (v : V) (hroot : X v ≠ Y v)
    (hagree : ∀ w, w ≠ v → X w = Y w) (choice : AdjacentChoices I X Y v hroot hagree)
    (ω : I.Constraint → Bool) :
    Coupling (hardStep (activeHardListInstance I (activatedSet I X ω)) X)
      (hardStep (activeHardListInstance I (activatedSet I Y ω)) Y) :=
  fullHardCoupling (activatedSet_rootLocal I X Y ω v (X v) (Y v) rfl rfl hroot hagree) (choice ω)

def averagedCost [Nonempty V] [Nonempty C]
    (I : PinningData V C) (X Y : V → C) (v : V) (hroot : X v ≠ Y v)
    (hagree : ∀ w, w ≠ v → X w = Y w) (choice : AdjacentChoices I X Y v hroot hagree)
    (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) (f : (V → C) → (V → C) → ℝ) : ℝ :=
  expectReal (activityCoins I x hx) fun ω => (adjacentHardCoupling I X Y v hroot hagree choice ω).cost f

lemma allTargetsInactive_probability (I : PinningData V C) (X Y : V → C) (v u : V)
    (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    expectReal (activityCoins I x hx) (fun ω => if allTargetsInactive I X Y v u ω then 1 else 0) =
      x^(targetConstraints I X Y v u).card := by
  have hh := coinPatternProbability_eq_inactive x hx (∅ : Finset I.Constraint)
    (targetConstraints I X Y v u) (by simp only [Finset.disjoint_empty_left])
  simpa only [activityCoins, allTargetsInactive, mem_targetConstraints, Sum.forall, Subtype.forall,
    SimpleGraph.mem_edgeFinset, coinPatternProbability, coinPattern, Finset.notMem_empty,
    IsEmpty.forall_iff, implies_true, true_and, Finset.card_empty, pow_zero, one_mul] using hh

/-- The averaged target-loss rate includes exactly the probability that
all physical target blockers are inactive. -/
theorem adjacentHard_badMass_average [Nonempty V] [Nonempty C]
    (I : PinningData V C) (X Y : V → C) (v : V) (hroot : X v ≠ Y v)
    (hagree : ∀ w, w ≠ v → X w = Y w) (choice : AdjacentChoices I X Y v hroot hagree)
    (u : V) (hu : regularAt X Y v u) (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    expectReal (activityCoins I x hx) (fun ω =>
      rootFixedBadMass (adjacentHardCoupling I X Y v hroot hagree choice ω) v u (X v) (Y v)) ≤
    (1 + 81 / 250) / ((Fintype.card V : ℝ) * Fintype.card C) +
      ((1 - 81 / 250) / ((Fintype.card V : ℝ) * Fintype.card C)) *
        x^(targetConstraints I X Y v u).card := by
  have huv : u ≠ v := by intro hh; subst u; exact hu.2.1 rfl
  have hpoint (ω : I.Constraint → Bool) :
      rootFixedBadMass (adjacentHardCoupling I X Y v hroot hagree choice ω) v u (X v) (Y v) ≤
      (1 + 81 / 250) / ((Fintype.card V : ℝ) * Fintype.card C) +
        ((1 - 81 / 250) / ((Fintype.card V : ℝ) * Fintype.card C)) *
          (if allTargetsInactive I X Y v u ω then 1 else 0) := by
    let h := activatedSet_rootLocal I X Y ω v (X v) (Y v) rfl rfl hroot hagree
    by_cases hinactive : allTargetsInactive I X Y v u ω
    · have hh := fullHardCoupling_root_fixed_badAt_le h (choice ω) u huv hu.2.1 hu.2.2
      change rootFixedBadMass (adjacentHardCoupling I X Y v hroot hagree choice ω) v u (X v) (Y v) ≤ _ at hh
      rw [if_pos hinactive]
      exact hh.trans_eq (by ring)
    · have he : ∃ k ∈ targetConstraints I X Y v u, ω k = true := by
        unfold allTargetsInactive at hinactive
        push Not at hinactive
        obtain ⟨k, hk, hn⟩ := hinactive
        exact ⟨k, hk, by simpa only [ne_eq, Bool.not_eq_false] using hn⟩
      obtain ⟨k, hk, hcoin⟩ := he
      have hh := fullHardCoupling_active_blocker_badMass_le h (choice ω) huv hu.2.1 hu.2.2
        (active_targetConstraint_is_blocker I X Y ω v u hu hagree k hk hcoin)
      rw [if_neg hinactive, mul_zero, add_zero]
      exact hh
  have hh := expectReal_mono (activityCoins I x hx) hpoint
  rw [expectReal_add, expectReal_const, expectReal_mul_const, allTargetsInactive_probability] at hh
  exact hh

/-- The safe event alone supplies the cross-pair mass, without requiring
any extra inactivity at the neighbour receiving the output credit. -/
theorem adjacentHard_cross_average_lower [Nonempty V] [Nonempty C]
    (I : PinningData V C) (X Y : V → C) (v : V) (hroot : X v ≠ Y v)
    (hagree : ∀ w, w ≠ v → X w = Y w) (choice : AdjacentChoices I X Y v hroot hagree)
    (u : I.graph.neighborSet v) (hu : regularAt X Y v u.val)
    (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ((1 - 81 / 250) / ((Fintype.card V : ℝ) * Fintype.card C)) *
      ((1 - x) * x^(blockerCount I X Y v u.val)) ≤
    expectReal (activityCoins I x hx) (fun ω =>
      (adjacentHardCoupling I X Y v hroot hagree choice ω).w
        (Function.update X u.val (Y v)) (Function.update Y u.val (X v))) := by
  have hpoint (ω : I.Constraint → Bool) :
      ((1 - 81 / 250) / ((Fintype.card V : ℝ) * Fintype.card C)) *
        (if safeActivation I X Y v u ω then (1 : ℝ) else 0) ≤
      (adjacentHardCoupling I X Y v hroot hagree choice ω).w
        (Function.update X u.val (Y v)) (Function.update Y u.val (X v)) := by
    by_cases hs : safeActivation I X Y v u ω
    · rw [if_pos hs, mul_one]
      exact fullHardCoupling_safe_cross_lower I X Y v u ω hroot hu hagree (choice ω) hs
    · rw [if_neg hs, mul_zero]
      exact (adjacentHardCoupling I X Y v hroot hagree choice ω).nonneg _ _
  have hh := expectReal_mono (activityCoins I x hx) hpoint
  rw [expectReal_mul_const] at hh
  have hp := safeActivation_probability I X Y v u x hx
  change expectReal (activityCoins I x hx) _ = _ at hp
  rw [hp] at hh
  exact hh

/-- Ordered-incidence input loss minus its actual output credit is bounded
by `(1+P₂)s_u/(nq)`. The stronger safe-only credit cancels the entire extra
inactivity term in the target-loss rate. -/
theorem ordered_incidence_average_le [Nonempty V] [Nonempty C]
    (I : PinningData V C) (X Y : V → C) (v : V) (hroot : X v ≠ Y v)
    (hagree : ∀ w, w ≠ v → X w = Y w) (choice : AdjacentChoices I X Y v hroot hagree)
    (u : I.graph.neighborSet v) (hu : regularAt X Y v u.val)
    (w : V) (hw : regularAt X Y v w) (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    expectReal (activityCoins I x hx) (fun ω =>
      ((1 - x) * x^(blockerCount I X Y v u.val)) * (1 - x) *
        rootFixedBadMass (adjacentHardCoupling I X Y v hroot hagree choice ω) v w (X v) (Y v) -
      ((1 - x) * x^(targetConstraints I X Y v w).card) *
        (adjacentHardCoupling I X Y v hroot hagree choice ω).w
          (Function.update X u.val (Y v)) (Function.update Y u.val (X v))) ≤
      (1 + 81 / 250) * ((1 - x) * x^(blockerCount I X Y v u.val)) /
        ((Fintype.card V : ℝ) * Fintype.card C) := by
  have ht : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
  have hs : 0 ≤ (1 - x) * x^(blockerCount I X Y v u.val) := mul_nonneg ht (pow_nonneg hx.1 _)
  have hwgt : 0 ≤ (1 - x) * x^(targetConstraints I X Y v w).card := mul_nonneg ht (pow_nonneg hx.1 _)
  have hl := mul_le_mul_of_nonneg_left (adjacentHard_badMass_average I X Y v hroot hagree choice w hw x hx)
    (mul_nonneg hs ht)
  have hr := mul_le_mul_of_nonneg_left (adjacentHard_cross_average_lower I X Y v hroot hagree choice u hu x hx) hwgt
  rw [expectReal_sub, expectReal_mul_const, expectReal_mul_const]
  have heq :
      (((1 - x) * x^(blockerCount I X Y v u.val)) * (1 - x)) *
        ((1 + 81 / 250) / ((Fintype.card V : ℝ) * Fintype.card C) +
          ((1 - 81 / 250) / ((Fintype.card V : ℝ) * Fintype.card C)) * x^(targetConstraints I X Y v w).card) -
      ((1 - x) * x^(targetConstraints I X Y v w).card) *
        (((1 - 81 / 250) / ((Fintype.card V : ℝ) * Fintype.card C)) *
          ((1 - x) * x^(blockerCount I X Y v u.val))) =
      ((1 + 81 / 250) * ((1 - x) * x^(blockerCount I X Y v u.val)) /
        ((Fintype.card V : ℝ) * Fintype.card C)) * (1 - x) := by ring
  exact ((sub_le_sub hl hr).trans_eq heq).trans
    (mul_le_of_le_one_right (by positivity) (by linarith [hx.1]))

end
end ZeroFreeness.Appendix.CV

end

/-! ### Transplanted module `ZeroFreeness.Coupling.CV.DiscountFreshAccount` (`ZeroFreeness/Coupling/CV/DiscountFreshAccount.lean`) -/

section

/-! Pointwise and expected fresh-colour gains, accounted once per actual
singleton output and once per physical metric incidence. -/
namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda PottsCI.FinDist
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]
local instance cvFreshAccountConfigDecEq : DecidableEq (V → C) := Classical.decEq _

def eligibleFreshVertices (X Y : V → C) (v : V) : Finset V :=
  Finset.univ.filter fun s => s ≠ v ∧ (X s = X v ∨ X s = Y v)

def freshGainCost (I : PinningData V C) (x : ℝ) (X Y : V → C) (v : V) (U Z : V → C) : ℝ :=
  ∑ s ∈ eligibleFreshVertices X Y v, ∑ c ∈ freshColours I X s (X v) (Y v),
    if U = Function.update X s c ∧ Z = Function.update Y s c then freshScoreGain I x X Y v s else 0

lemma fresh_colour_ne_old (I : PinningData V C) (X Y : V → C) (v s : V) (c : C)
    (hs : s ∈ eligibleFreshVertices X Y v) (hc : c ∈ freshColours I X s (X v) (Y v)) : c ≠ X s := by
  have hs := (Finset.mem_filter.mp hs).2.2
  have hc := (mem_freshColours I X s (X v) (Y v) c).mp hc
  rcases hs with hs | hs
  · simpa only [hs] using hc.1
  · simpa only [hs] using hc.2.1

lemma update_change_unique (X : V → C) {s t : V} {c d : C}
    (hc : c ≠ X s) (_hd : d ≠ X t) (he : Function.update X s c = Function.update X t d) :
    s = t ∧ c = d := by
  classical
  have hst : s = t := by
    by_contra hst
    have hh := congrFun he s
    rw [Function.update_self, Function.update_of_ne hst] at hh
    exact hc hh
  subst t
  exact ⟨rfl, by simpa only [Function.update_self] using congrFun he s⟩

lemma freshGainCost_at_fresh (I : PinningData V C) (x : ℝ) (X Y : V → C) (v s : V) (c : C)
    (hs : s ∈ eligibleFreshVertices X Y v) (hc : c ∈ freshColours I X s (X v) (Y v)) :
    freshGainCost I x X Y v (Function.update X s c) (Function.update Y s c) =
      freshScoreGain I x X Y v s := by
  classical
  have hcs := fresh_colour_ne_old I X Y v s c hs hc
  unfold freshGainCost
  rw [Finset.sum_eq_single s]
  · rw [Finset.sum_eq_single c]
    · simp only [and_self, ↓reduceIte]
    · intro d hd hdc
      rw [if_neg]
      intro hm
      exact hdc (update_change_unique X (fresh_colour_ne_old I X Y v s d hs hd) hcs hm.1.symm).2
    · exact fun hh => (hh hc).elim
  · intro t ht hts
    apply Finset.sum_eq_zero
    intro d hd
    rw [if_neg]
    intro hm
    exact hts (update_change_unique X (fresh_colour_ne_old I X Y v t d ht hd) hcs hm.1.symm).1
  · exact fun hh => (hh hs).elim

lemma newTargetCount_fresh_eq_zero (I : PinningData V C) (X Y : V → C) (v s u : V) (c : C)
    (hst : X s = X v ∨ X s = Y v) :
    newTargetCount I X Y (Function.update X s c) (Function.update Y s c) v u = 0 := by
  classical
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro w hw
  obtain ⟨hwreg, hbad⟩ := Finset.mem_filter.mp hw
  obtain ⟨_, _, hreg⟩ := Finset.mem_filter.mp hwreg
  have hws : w ≠ s := by intro hh; subst w; exact hst.elim hreg.2.1 hreg.2.2
  apply hbad
  simpa only [Function.update_of_ne hws] using hreg

lemma discountLoss_fresh_eq_zero (I : PinningData V C) (x : ℝ) (X Y : V → C)
    (v s u : V) (c : C) (hsv : s ≠ v) (hst : X s = X v ∨ X s = Y v) :
    discountLoss I x X Y (Function.update X s c) (Function.update Y s c) v u = 0 := by
  have hf : rootFixed X Y (Function.update X s c) (Function.update Y s c) v := by
    exact ⟨Function.update_of_ne hsv.symm _ _, Function.update_of_ne hsv.symm _ _⟩
  rw [discountLoss, if_pos hf, newTargetCount_fresh_eq_zero I X Y v s u c hst]
  simp only [Nat.cast_zero, mul_zero, ite_self, add_zero, zero_add]
  by_cases hreg : regularAt X Y v u
  · have hus : u ≠ s := by intro hh; subst u; exact hst.elim hreg.2.1 hreg.2.2
    have hnb : ¬ badAt X Y (Function.update X s c) (Function.update Y s c) v u := by
      intro hh
      apply hh
      simpa only [regularAt, Function.update_of_ne hus] using hreg
    exact if_neg (fun hh => hnb hh.2)
  · have hz : incidenceDiscount I x X Y v u = 0 := if_neg hreg
    simp only [hz, ite_self]

/-- Fresh gains can be added to the pointwise loss bound without reusing
a root score: every nonzero fresh term identifies one unique output. -/
theorem root_loss_add_freshGain_le (I : PinningData V C) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (X Y U Z : V → C) (v : V)
    (hagree : ∀ w, w ≠ v → X w = Y w) :
    vertexScore I x X Y v - (∑ u ∈ I.graph.neighborFinset v, discountLoss I x X Y U Z v u) +
      freshGainCost I x X Y v U Z ≤
      if rootFixed X Y U Z v then vertexScore I x U Z v else 0 := by
  by_cases he : ∃ s ∈ eligibleFreshVertices X Y v,
      ∃ c ∈ freshColours I X s (X v) (Y v),
        U = Function.update X s c ∧ Z = Function.update Y s c
  · obtain ⟨s, hs, c, hc, rfl, rfl⟩ := he
    obtain ⟨hsv, hst⟩ := (Finset.mem_filter.mp hs).2
    have hcdata := (mem_freshColours I X s (X v) (Y v) c).mp hc
    rw [freshGainCost_at_fresh I x X Y v s c hs hc]
    have hf : rootFixed X Y (Function.update X s c) (Function.update Y s c) v := by
      exact ⟨Function.update_of_ne hsv.symm _ _, Function.update_of_ne hsv.symm _ _⟩
    rw [if_pos hf]
    simp only [discountLoss_fresh_eq_zero I x X Y v s _ c hsv hst, Finset.sum_const_zero, sub_zero]
    exact vertexScore_update_fresh_ge I hx X Y v s c hsv hcdata.1 hcdata.2.1 hst
  · have hz : freshGainCost I x X Y v U Z = 0 := by
      apply Finset.sum_eq_zero
      intro s hs
      apply Finset.sum_eq_zero
      intro c hc
      exact if_neg (fun hh => he ⟨s, hs, c, hc, hh⟩)
    rw [hz, add_zero]
    exact root_score_loss_le I hx X Y U Z v hagree

lemma coupling_cost_finset_sum {S T J : Type*} [Fintype S] [Fintype T]
    {μ : FinDist S} {ν : FinDist T} (γ : Coupling μ ν) (A : Finset J)
    (f : J → S → T → ℝ) : γ.cost (fun s t => ∑ j ∈ A, f j s t) = ∑ j ∈ A, γ.cost (f j) := by
  unfold Coupling.cost
  simp only [Finset.mul_sum]
  calc
    _ = ∑ s, ∑ j ∈ A, ∑ t, γ.w s t * f j s t :=
      Finset.sum_congr rfl fun s _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

lemma coupling_cost_point {S T : Type*} [Fintype S] [Fintype T]
    {μ : FinDist S} {ν : FinDist T} (γ : Coupling μ ν) (s₀ : S) (t₀ : T) (c : ℝ) :
    γ.cost (fun s t => if s = s₀ ∧ t = t₀ then c else 0) = γ.w s₀ t₀ * c := by
  classical
  simp only [Coupling.cost, mul_ite, mul_zero]
  rw [Finset.sum_eq_single s₀]
  · simp only [true_and, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  · intro s _ hs; simp only [hs, false_and, ↓reduceIte, Finset.sum_const_zero]
  · simp only [Finset.mem_univ, not_true_eq_false, true_and, Finset.sum_ite_eq', ↓reduceIte,
      mul_eq_zero, IsEmpty.forall_iff]

/-- Exact gain expectation under the actual hard coupling for each fixed
activation, including all repeated physical gain incidences. -/
theorem adjacentHard_freshGain_cost [Nonempty V] [Nonempty C]
    (I : PinningData V C) (X Y : V → C) (v : V) (hroot : X v ≠ Y v)
    (hagree : ∀ w, w ≠ v → X w = Y w) (choice : AdjacentChoices I X Y v hroot hagree)
    (ω : I.Constraint → Bool) (x : ℝ) :
    (adjacentHardCoupling I X Y v hroot hagree choice ω).cost (freshGainCost I x X Y v) =
      (∑ s ∈ eligibleFreshVertices X Y v,
        (freshColours I X s (X v) (Y v)).card * freshScoreGain I x X Y v s) /
          ((Fintype.card V : ℝ) * Fintype.card C) := by
  unfold freshGainCost
  rw [coupling_cost_finset_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro s hs
  rw [coupling_cost_finset_sum]
  obtain ⟨hsv, hst⟩ := (Finset.mem_filter.mp hs).2
  have hentry (c : C) (hc : c ∈ freshColours I X s (X v) (Y v)) :
      (adjacentHardCoupling I X Y v hroot hagree choice ω).w
        (Function.update X s c) (Function.update Y s c) =
      1 / ((Fintype.card V : ℝ) * Fintype.card C) :=
    fullHardCoupling_fresh_entry I X Y ω v (X v) (Y v) rfl rfl hroot hagree (choice ω) s hsv hst c hc
  calc
    _ = ∑ _c ∈ freshColours I X s (X v) (Y v),
        (1 / ((Fintype.card V : ℝ) * Fintype.card C)) * freshScoreGain I x X Y v s := by
      apply Finset.sum_congr rfl
      intro c hc
      rw [coupling_cost_point, hentry c hc]
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; ring

/-- Sum of unique-blocker probabilities, with the zero-blocker case
vanishing automatically through the factor `freeBlockers.card`. -/
def singleBlockerTotal (I : PinningData V C) (x : ℝ) (X Y : V → C) (v : V) : ℝ :=
  ∑ u ∈ I.graph.neighborFinset v, if regularAt X Y v u then
    (freeBlockers I X Y v u).card * (1 - x)^2 * x^(blockerCount I X Y v u - 1) else 0

lemma sum_freshScoreGain_eq_singleBlockerTotal (I : PinningData V C) (x : ℝ)
    (X Y : V → C) (v : V) (hagree : ∀ w, w ≠ v → X w = Y w) :
    (∑ s ∈ eligibleFreshVertices X Y v, freshScoreGain I x X Y v s) =
      singleBlockerTotal I x X Y v := by
  classical
  unfold freshScoreGain singleBlockerTotal
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  by_cases hu : regularAt X Y v u
  · rw [if_pos hu]
    have hif (s : V) : ((X u = Y u ∧ X u ≠ X v ∧ X u ≠ Y v) ∧ I.graph.Adj u s) ↔ I.graph.Adj u s :=
      ⟨And.right, fun hh => ⟨hu, hh⟩⟩
    simp_rw [hif]
    rw [← Finset.sum_filter]
    have hset : (eligibleFreshVertices X Y v).filter (I.graph.Adj u) = freeBlockers I X Y v u := by
      ext s
      simp only [eligibleFreshVertices, freeBlockers, Finset.mem_filter, Finset.mem_univ, true_and,
        SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨⟨hsv, hst⟩, hadj⟩
        exact ⟨hadj, hsv, hst.elim Or.inl (fun hh => Or.inr (Or.inl hh))⟩
      · rintro ⟨hadj, hsv, hst⟩
        rw [← hagree s hsv] at hst
        exact ⟨⟨hsv, by tauto⟩, hadj⟩
    rw [hset]
    simp only [Finset.sum_const, nsmul_eq_mul]
    ring
  · have hif (s : V) : ¬ ((X u = Y u ∧ X u ≠ X v ∧ X u ≠ Y v) ∧ I.graph.Adj u s) := fun hh => hu hh.1
    simp only [if_neg hu, if_neg (hif _), Finset.sum_const_zero]

/-- The fresh-colour contribution has the exact coefficient `q-Δ-2`
against the physical unique-blocker total. -/
theorem adjacentHard_freshGain_lower [Nonempty V] [Nonempty C]
    (I : PinningData V C) (X Y : V → C) (v : V) (hroot : X v ≠ Y v)
    (hagree : ∀ w, w ≠ v → X w = Y w) (choice : AdjacentChoices I X Y v hroot hagree)
    (ω : I.Constraint → Bool) (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (Δ : ℕ) (hdegree : ∀ s, I.graph.degree s + ∑ c, I.boundaryCount s c ≤ Δ) :
    (((Fintype.card C : ℝ) - Δ - 2) * singleBlockerTotal I x X Y v) /
      ((Fintype.card V : ℝ) * Fintype.card C) ≤
      (adjacentHardCoupling I X Y v hroot hagree choice ω).cost (freshGainCost I x X Y v) := by
  rw [adjacentHard_freshGain_cost, ← sum_freshScoreGain_eq_singleBlockerTotal I x X Y v hagree,
    Finset.mul_sum]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro s _
  have hc := freshColours_card I X s (X v) (Y v) (hdegree s)
  have hcR : (Fintype.card C : ℝ) ≤ (freshColours I X s (X v) (Y v)).card + Δ + 2 := by exact_mod_cast hc
  apply mul_le_mul_of_nonneg_right (by linarith) (freshScoreGain_nonneg I hx.1 X Y v s)

end
end ZeroFreeness.Appendix.CV

end

/-! ### Transplanted module `ZeroFreeness.Coupling.CV.Averaging` (`ZeroFreeness/Coupling/CV/Averaging.lean`) -/

section

/-! Infinite-multiplicity and degree-budget arithmetic in the CV averaging
step. Unlike a finite regression scan, these proofs quantify every multiplicity. -/
namespace ZeroFreeness.Appendix.CV
noncomputable section

lemma singleton_binomial_weight_le_one {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    ((k + 1 : ℕ) : ℝ) * (1 - x) * x ^ k ≤ 1 := by
  have hs := Finset.single_le_sum (s := Finset.range (k + 1 + 1))
    (f := fun j => x ^ j * (1 - x) ^ (k + 1 - j) * ((k + 1).choose j : ℝ))
    (fun j _ => mul_nonneg (mul_nonneg (pow_nonneg hx.1 _) (pow_nonneg (sub_nonneg.mpr hx.2) _))
      (Nat.cast_nonneg _)) (show k ∈ Finset.range (k + 1 + 1) by simp only [Finset.mem_range,
          Order.lt_add_one_iff, le_add_iff_nonneg_right, zero_le])
  rw [← add_pow] at hs
  simpa only [Nat.cast_add, Nat.cast_one, mul_comm, ge_iff_le, add_tsub_cancel_left, pow_one,
      Nat.choose_succ_self_right, mul_left_comm, add_sub_cancel, one_pow] using hs

/-- The probability factor used for every physical multiplicity at least three. -/
theorem high_multiplicity_probability_bound {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) {m : ℕ} (hm : 3 ≤ m) :
    (1 - x) * x ^ (m - 3) * (1 + ((m - 2 : ℕ) : ℝ) * (1 - x)) ≤ 2 := by
  have ht0 : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
  have ht1 : 1 - x ≤ 1 := by linarith [hx.1]
  have hp0 : 0 ≤ x ^ (m - 3) := pow_nonneg hx.1 _
  have hp1 : x ^ (m - 3) ≤ 1 := pow_le_one₀ hx.1 hx.2
  have ha := mul_le_mul ht1 hp1 hp0 (by norm_num : (0 : ℝ) ≤ 1)
  have hb := singleton_binomial_weight_le_one hx (m - 3)
  have he : m - 3 + 1 = m - 2 := by omega
  rw [he] at hb
  have hb0 : 0 ≤ ((m - 2 : ℕ) : ℝ) * (1 - x) * x ^ (m - 3) := by positivity
  have hb' := mul_le_mul ht1 hb hb0 (by norm_num : (0 : ℝ) ≤ 1)
  linarith

/-- The high physical-multiplicity averaged rate never exceeds the bulk rate. -/
theorem averaged_high_rate {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    {m : ℕ} (hm : 3 ≤ m) :
    bulk * (1 - x) + ((919 / 500) - bulk) * (1 - x) * x ^ (m - 2) *
      (1 + ((m - 2 : ℕ) : ℝ) * (1 - x)) ≤ bulk := by
  have h := high_multiplicity_probability_bound hx hm
  have he : m - 2 = (m - 3) + 1 := by omega
  have hpow : x ^ (m - 2) = x ^ (m - 3) * x := by rw [he, pow_succ]
  rw [hpow]
  have h' := mul_le_mul_of_nonneg_left h hx.1
  unfold bulk at *
  linarith [hx.1]

end
end ZeroFreeness.Appendix.CV

end

/-! ### Transplanted module `ZeroFreeness.Coupling.CV.Binomial` (`ZeroFreeness/Coupling/CV/Binomial.lean`) -/

section

/-! Exact active-multiplicity probabilities for arbitrary finite sets of
physical root-edge labels, independent of root-list boundary labels. -/
namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.FinDist
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {K : Type*} [Fintype K] [DecidableEq K]

def coinSuccessSet (A : Finset K) (ω : K → Bool) : Finset K := A.filter fun k => ω k = true

def coinCount (A : Finset K) (ω : K → Bool) : ℕ := (coinSuccessSet A ω).card

lemma coinPattern_iff_successSet (A S : Finset K) (hS : S ⊆ A) (ω : K → Bool) :
    coinPattern S (A \ S) ω ↔ coinSuccessSet A ω = S := by
  constructor
  · intro hp
    ext k
    constructor
    · intro hk
      obtain ⟨hka, hkt⟩ := Finset.mem_filter.mp hk
      by_contra hks
      have hkf := hp.2 k (Finset.mem_sdiff.mpr ⟨hka, hks⟩)
      rw [hkt] at hkf
      contradiction
    · intro hk
      exact Finset.mem_filter.mpr ⟨hS hk, hp.1 k hk⟩
  · intro he
    constructor
    · intro k hk
      have hf : k ∈ coinSuccessSet A ω := he.symm ▸ hk
      exact (Finset.mem_filter.mp hf).2
    · intro k hk
      obtain ⟨hka, hks⟩ := Finset.mem_sdiff.mp hk
      have hn : ω k ≠ true := by
        intro ht
        have hf : k ∈ coinSuccessSet A ω := Finset.mem_filter.mpr ⟨hka, ht⟩
        exact hks (he ▸ hf)
      exact Bool.eq_false_iff.mpr hn

lemma coinCount_event_partition (A D : Finset K) (j : ℕ) (ω : K → Bool) :
    (if coinCount A ω = j ∧ (∀ k ∈ D, ω k = false) then (1 : ℝ) else 0) =
      ∑ S ∈ A.powersetCard j,
        if coinPattern S (A \ S) ω ∧ (∀ k ∈ D, ω k = false) then 1 else 0 := by
  classical
  by_cases hj : coinCount A ω = j
  · have hmem : coinSuccessSet A ω ∈ A.powersetCard j :=
      Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, hj⟩
    rw [Finset.sum_eq_single_of_mem (coinSuccessSet A ω) hmem]
    · have hs : coinSuccessSet A ω ⊆ A := Finset.filter_subset _ _
      rw [coinPattern_iff_successSet A (coinSuccessSet A ω) hs ω]
      simp only [hj, true_and]
    · intro S hS hne
      have hs := Finset.mem_powersetCard.mp hS
      rw [coinPattern_iff_successSet A S hs.1 ω]
      exact if_neg (fun hh => hne hh.1.symm)
  · rw [if_neg (fun hh => hj hh.1)]
    symm
    apply Finset.sum_eq_zero
    intro S hS
    obtain ⟨hs, hcard⟩ := Finset.mem_powersetCard.mp hS
    rw [coinPattern_iff_successSet A S hs ω]
    apply if_neg
    intro hh
    apply hj
    unfold coinCount
    rw [hh.1, hcard]

lemma expectReal_finset_sum {S J : Type*} [Fintype S] (p : FinDist S)
    (A : Finset J) (f : J → S → ℝ) :
    expectReal p (fun s => ∑ j ∈ A, f j s) = ∑ j ∈ A, expectReal p (f j) := by
  simp only [expectReal, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- The joint binomial law and disjoint list-survival event, derived from
the actual finite product coins rather than assumed as a distribution. -/
theorem coinCount_joint_probability (t : ℝ) (ht : t ∈ Set.Icc 0 1)
    (A D : Finset K) (hAD : Disjoint A D) (j : ℕ) :
    expectReal (commonCoinLaw t ht)
      (fun ω => if coinCount A ω = j ∧ (∀ k ∈ D, ω k = false) then 1 else 0) =
      (A.card.choose j : ℝ) * t ^ j * (1 - t) ^ (A.card - j) * (1 - t) ^ D.card := by
  simp_rw [coinCount_event_partition]
  rw [expectReal_finset_sum]
  have he (S : Finset K) (hS : S ∈ A.powersetCard j) :
      expectReal (commonCoinLaw t ht)
        (fun ω => if coinPattern S (A \ S) ω ∧ (∀ k ∈ D, ω k = false) then 1 else 0) =
        t ^ j * (1 - t) ^ (A.card - j) * (1 - t) ^ D.card := by
    obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hS
    have hdis : Disjoint S (A \ S) := Finset.disjoint_left.mpr
      (fun k hk hks => (Finset.mem_sdiff.mp hks).2 hk)
    have hUD : Disjoint (S ∪ (A \ S)) D := by
      rw [Finset.union_sdiff_of_subset hsub]
      exact hAD
    rw [coinPattern_and_false_expect t ht S (A \ S) D hdis hUD,
      coinPatternProbability_eq t ht S (A \ S) hdis,
      Finset.card_sdiff_of_subset hsub, hcard]
  rw [Finset.sum_congr rfl (fun S hS => he S hS)]
  simp only [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
  ring

lemma coinCount_as_sum (A : Finset K) (ω : K → Bool) :
    (coinCount A ω : ℝ) = ∑ k ∈ A, if ω k = true then 1 else 0 := by
  exact Finset.natCast_card_filter _ _

theorem coinCount_joint_mean (t : ℝ) (ht : t ∈ Set.Icc 0 1)
    (A D : Finset K) (hAD : Disjoint A D) :
    expectReal (commonCoinLaw t ht)
      (fun ω => if (∀ k ∈ D, ω k = false) then (coinCount A ω : ℝ) else 0) =
      (A.card : ℝ) * t * (1 - t) ^ D.card := by
  have he (ω : K → Bool) :
      (if (∀ k ∈ D, ω k = false) then (coinCount A ω : ℝ) else 0) =
        ∑ k ∈ A, if ω k = true ∧ (∀ j ∈ D, ω j = false) then 1 else 0 := by
    have hi (P : Prop) [Decidable P] :
        (if P then (coinCount A ω : ℝ) else 0) =
          ∑ k ∈ A, if ω k = true ∧ P then 1 else 0 := by
      by_cases hp : P
      · simp only [hp, if_true, and_true, coinCount_as_sum]
      · simp only [hp, if_false, and_false, Finset.sum_const_zero]
    exact hi (∀ k ∈ D, ω k = false)
  simp_rw [he]
  rw [expectReal_finset_sum]
  have heach (k : K) (hk : k ∈ A) :
      expectReal (commonCoinLaw t ht)
        (fun ω => if ω k = true ∧ (∀ j ∈ D, ω j = false) then 1 else 0) =
        t * (1 - t) ^ D.card := by
    have hd : Disjoint ({k} : Finset K) D := by
      simpa only [Finset.disjoint_singleton_left] using (Finset.disjoint_left.mp hAD hk : k ∉ D)
    have hp := coinPatternProbability_eq t ht {k} D hd
    simpa only [coinPatternProbability, coinPattern, Finset.mem_singleton,
      forall_eq, Finset.card_singleton, pow_one] using hp
  rw [Finset.sum_congr rfl (fun k hk => heach k hk)]
  simp only [Finset.sum_const, nsmul_eq_mul]
  ring

theorem coinCount_mean (t : ℝ) (ht : t ∈ Set.Icc 0 1) (A : Finset K) :
    expectReal (commonCoinLaw t ht) (fun ω => (coinCount A ω : ℝ)) = (A.card : ℝ) * t := by
  simpa only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, ↓reduceIte, Finset.card_empty,
      pow_zero, mul_one] using coinCount_joint_mean t ht A ∅ (Finset.disjoint_empty_right _)

theorem coin_all_false_probability (t : ℝ) (ht : t ∈ Set.Icc 0 1) (D : Finset K) :
    expectReal (commonCoinLaw t ht)
      (fun ω => if ∀ k ∈ D, ω k = false then (1 : ℝ) else 0) = (1 - t) ^ D.card := by
  have hp := coinPatternProbability_eq t ht ∅ D (by simp only [Finset.disjoint_empty_left])
  simpa only [coinPatternProbability, coinPattern, Finset.notMem_empty, IsEmpty.forall_iff,
    implies_true, true_and, Finset.card_empty, pow_zero, one_mul] using hp

theorem coinCount_not_false_joint_mean (t : ℝ) (ht : t ∈ Set.Icc 0 1)
    (A D : Finset K) (hAD : Disjoint A D) :
    expectReal (commonCoinLaw t ht)
      (fun ω => if ¬(∀ k ∈ D, ω k = false) then (coinCount A ω : ℝ) else 0) =
      (A.card : ℝ) * t * (1 - (1 - t) ^ D.card) := by
  have hi (P : Prop) [Decidable P] (r : ℝ) :
      (if ¬P then r else 0) = r - (if P then r else 0) := by
    by_cases hp : P <;> simp only [hp, not_true_eq_false, ↓reduceIte, sub_self, not_false_eq_true,
        sub_zero]
  simp_rw [hi]
  rw [expectReal_sub, coinCount_mean, coinCount_joint_mean t ht A D hAD]
  ring

theorem coinCount_low_joint_mean (t : ℝ) (ht : t ∈ Set.Icc 0 1)
    (A D : Finset K) (hAD : Disjoint A D) (hA : 2 ≤ A.card) :
    expectReal (commonCoinLaw t ht)
      (fun ω => if coinCount A ω ≤ 2 ∧ (∀ k ∈ D, ω k = false)
        then (coinCount A ω : ℝ) else 0) =
      (A.card : ℝ) * t * (1 - t) ^ (A.card - 2) *
        (1 + ((A.card - 2 : ℕ) : ℝ) * t) * (1 - t) ^ D.card := by
  have he (ω : K → Bool) :
      (if coinCount A ω ≤ 2 ∧ (∀ k ∈ D, ω k = false) then (coinCount A ω : ℝ) else 0) =
        (if coinCount A ω = 1 ∧ (∀ k ∈ D, ω k = false) then 1 else 0) +
          2 * (if coinCount A ω = 2 ∧ (∀ k ∈ D, ω k = false) then 1 else 0) := by
    have hi (n : ℕ) (P : Prop) [Decidable P] :
        (if n ≤ 2 ∧ P then (n : ℝ) else 0) =
          (if n = 1 ∧ P then 1 else 0) + 2 * (if n = 2 ∧ P then 1 else 0) := by
      by_cases hp : P
      · simp only [hp, and_true]
        by_cases hn : n ≤ 2
        · interval_cases n <;> norm_num
        · have h1 : n ≠ 1 := by omega
          have h2 : n ≠ 2 := by omega
          simp only [if_neg hn, if_neg h1, if_neg h2, mul_zero, add_zero]
      · simp only [hp, and_false, if_false, mul_zero, add_zero]
    exact hi (coinCount A ω) (∀ k ∈ D, ω k = false)
  simp_rw [he]
  rw [expectReal_add, expectReal_mul_const, coinCount_joint_probability t ht A D hAD 1,
    coinCount_joint_probability t ht A D hAD 2]
  simp only [Nat.choose_one_right, pow_one]
  rw [Nat.cast_choose_two]
  have hm1 : A.card - 1 = A.card - 2 + 1 := by omega
  have hm2 : ((A.card - 2 : ℕ) : ℝ) = (A.card : ℝ) - 2 := by
    exact Nat.cast_sub hA
  rw [hm1, pow_succ, hm2]
  ring

theorem coinCount_low_mean_inactive (x : ℝ) (hx : x ∈ Set.Icc 0 1)
    (A : Finset K) (hA : 2 ≤ A.card) :
    expectReal (commonCoinLaw (1 - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩)
      (fun ω => if coinCount A ω ≤ 2 then (coinCount A ω : ℝ) else 0) =
      (A.card : ℝ) * (1 - x) * x ^ (A.card - 2) *
        (1 + ((A.card - 2 : ℕ) : ℝ) * (1 - x)) := by
  have hp := coinCount_low_joint_mean (1 - x)
    ⟨by linarith [hx.2], by linarith [hx.1]⟩ A ∅ (Finset.disjoint_empty_right _) hA
  simpa only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, and_true,
    Finset.card_empty, pow_zero, mul_one, sub_sub_cancel] using hp

end
end ZeroFreeness.Appendix.CV

end

/-! ### Transplanted module `ZeroFreeness.Coupling.CV.SingletonRegular` (`ZeroFreeness/Coupling/CV/SingletonRegular.lean`) -/

section

/-! Actual full CV singleton matches for colours absent at the root neighbours. -/
namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda PottsCI.FinDist RootComponentGeometry
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]
local instance cvSingletonRegularDecEq : DecidableEq (V → C) := Classical.decEq _

lemma rootRate_of_no_neighbours (F : HardListInstance V C) (X : V → C)
    (v : V) (c : C) (hc : c ≠ X v) (hN : rootNeighbours F X v c = ∅) :
    rootRate F X v c = if c ∈ F.list v then 1 else 0 := by
  have hallowed := root_flipAllowed_iff F X v c hc
  simp only [rootFamily, hN, Finset.image_empty, Finset.notMem_empty, IsEmpty.forall_iff,
      implies_true, and_true] at hallowed
  unfold rootRate
  simp only [hallowed]
  rw [root_flipSet_singleton_of_no_neighbours F X v c hc hN, Finset.card_singleton]
  rfl

/-- The two actual singleton root moves have identical true transition rates. -/
lemma singleton_regular_mass [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b)
    (hN : rootNeighbours FX X v c = ∅) :
    (hardStep FX X).w (flipConfiguration X (flipSet FX.graph X v c) (X v) c) =
      (if c ∈ FX.list v then 1 else 0) / ((Fintype.card V : ℝ) * Fintype.card C) ∧
    (hardStep FY Y).w (flipConfiguration Y (flipSet FY.graph Y v c) (Y v) c) =
      (if c ∈ FX.list v then 1 else 0) / ((Fintype.card V : ℝ) * Fintype.card C) := by
  have hNY : rootNeighbours FY Y v c = ∅ := (h.rootNeighbours_eq hca hcb).symm.trans hN
  constructor
  · rw [hardStep_rootRate FX X h.properX v c (by rwa [h.X_root]),
      rootRate_of_no_neighbours FX X v c (by rwa [h.X_root]) hN]
  · rw [hardStep_rootRate FY Y h.properY v c (by rwa [h.Y_root]),
      rootRate_of_no_neighbours FY Y v c (by rwa [h.Y_root]) hNY]
    congr 1
    exact if_congr (h.root_list_regular_iff c hca hcb).symm rfl rfl

/-- The selected plan for a zero-neighbour regular colour matches the full
singleton mass; it does not leave a capacity inequality as an input. -/
theorem singletonRegularPartial_full [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (choice : GlobalChoice h) (hca : c ≠ a) (hcb : c ≠ b)
    (hN : rootNeighbours FX X v c = ∅) (U Z : V → C) :
    let RX := flipConfiguration X (flipSet FX.graph X v c) (X v) c
    let SY := flipConfiguration Y (flipSet FY.graph Y v c) (Y v) c
    (selectedRegularPartial h choice c).w U Z =
      (hardCommonOffRootPartial FX FY X Y v).w U Z +
        if U = RX ∧ Z = SY then
          (if c ∈ FX.list v then 1 else 0) / ((Fintype.card V : ℝ) * Fintype.card C) else 0 := by
  dsimp only
  unfold selectedRegularPartial
  rw [if_neg (by simp only [hN, Finset.not_nonempty_empty, not_false_eq_true])]
  have hm := singleton_regular_mass h hca hcb hN
  have hfull := PartialCoupling.matchPointAtMost_full
    (hardCommonOffRootPartial FX FY X Y v)
    (flipConfiguration X (flipSet FX.graph X v c) (X v) c)
    (flipConfiguration Y (flipSet FY.graph Y v c) (Y v) c)
    ((hardStep FX X).w (flipConfiguration X (flipSet FX.graph X v c) (X v) c))
    ((hardStep FX X).nonneg _)
    (by rw [regular_root_common_leftResidual h hca])
    (by rw [regular_root_common_rightResidual h hcb, hm.1, hm.2]) U Z
  change (singletonRegularPartial FX FY X Y v c).w U Z = _
  change (singletonRegularPartial FX FY X Y v c).w U Z = _ at hfull
  rw [hfull, hm.1]

end
end ZeroFreeness.Appendix.CV

end

/-! ### Transplanted module `ZeroFreeness.Coupling.CV.RootEvent` (`ZeroFreeness/Coupling/CV/RootEvent.lean`) -/

section

/-! The true root-recolouring event of the completed CV coupling, including
the saving from low-multiplicity available colours. -/
namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda PottsCI.FinDist RootComponentGeometry
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]
local instance cvRootEventDecEq : DecidableEq (V → C) := Classical.decEq _

def rootEventMass {μ ν : FinDist (V → C)} (γ : Coupling μ ν)
    (X Y : V → C) (v : V) : ℝ :=
  ∑ U, ∑ Z, if U v ≠ X v ∨ Z v ≠ Y v then γ.w U Z else 0

def rootBothMass {μ ν : FinDist (V → C)} (γ : Coupling μ ν)
    (X Y : V → C) (v : V) : ℝ :=
  ∑ U, ∑ Z, if U v ≠ X v ∧ Z v ≠ Y v then γ.w U Z else 0

def rootJointMass {μ ν : FinDist (V → C)} (γ : Coupling μ ν)
    (v : V) (c : C) : ℝ :=
  ∑ U, ∑ Z, if U v = c ∧ Z v = c then γ.w U Z else 0

lemma rootJointMass_nonneg {μ ν : FinDist (V → C)} (γ : Coupling μ ν)
    (v : V) (c : C) : 0 ≤ rootJointMass γ v c := by
  apply Finset.sum_nonneg
  intro U _
  apply Finset.sum_nonneg
  intro Z _
  split_ifs <;> simp_all [γ.nonneg]

lemma rootEventMass_union {μ ν : FinDist (V → C)} (γ : Coupling μ ν)
    (X Y : V → C) (v : V) :
    rootEventMass γ X Y v =
      (∑ U, if U v ≠ X v then μ.w U else 0) +
      (∑ Z, if Z v ≠ Y v then ν.w Z else 0) - rootBothMass γ X Y v := by
  have hx : (∑ U, if U v ≠ X v then μ.w U else 0) =
      ∑ U, ∑ Z, if U v ≠ X v then γ.w U Z else 0 := by
    apply Finset.sum_congr rfl
    intro U _
    split_ifs <;> simp only [γ.sum_row, Finset.sum_const_zero]
  have hy : (∑ Z, if Z v ≠ Y v then ν.w Z else 0) =
      ∑ U, ∑ Z, if Z v ≠ Y v then γ.w U Z else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro Z _
    split_ifs <;> simp only [γ.sum_col, Finset.sum_const_zero]
  rw [hx, hy]
  simp only [rootEventMass, rootBothMass, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro U _
  apply Finset.sum_congr rfl
  intro Z _
  by_cases hu : U v = X v <;> by_cases hz : Z v = Y v <;> simp only [hu, ne_eq, not_true_eq_false,
      hz, or_self, ↓reduceIte, add_zero, and_self, sub_self, not_false_eq_true, or_true, zero_add,
      and_true, sub_zero, or_false, and_false, add_sub_cancel_right]

lemma sum_regular_rootJointMass_le {μ ν : FinDist (V → C)} (γ : Coupling μ ν)
    (X Y : V → C) (v : V) :
    (∑ c, if c ≠ X v ∧ c ≠ Y v then rootJointMass γ v c else 0) ≤
      rootBothMass γ X Y v := by
  have hi (p : Prop) [Decidable p] (f : (V → C) → ℝ) :
      (if p then ∑ U, f U else 0) = ∑ U, if p then f U else 0 := by
    split_ifs <;> simp only [Finset.sum_const_zero]
  simp only [rootJointMass, hi]
  unfold rootBothMass
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro U _
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro Z _
  rw [Finset.sum_eq_single (U v)]
  · by_cases hUZ : U v = Z v
    · rw [← hUZ]
      simp only [ne_eq, and_self, ↓reduceIte, Std.le_refl]
    · have hZU := Ne.symm hUZ
      simp only [hZU, and_false, if_false, ite_self]
      split_ifs
      · exact γ.nonneg U Z
      · exact le_rfl
  · intro c _ hc
    simp only [ne_eq, show U v ≠ c from Ne.symm hc, false_and, ↓reduceIte, ite_self]
  · simp only [Finset.mem_univ, not_true_eq_false, ne_eq, true_and, ite_eq_right_iff, and_imp,
      IsEmpty.forall_iff]

lemma rootJointMass_ge_point {μ ν : FinDist (V → C)} (γ : Coupling μ ν)
    (v : V) (c : C) (U Z : V → C) (hu : U v = c) (hz : Z v = c) :
    γ.w U Z ≤ rootJointMass γ v c := by
  calc
    _ = if U v = c ∧ Z v = c then γ.w U Z else 0 := by simp only [hu, hz, and_self, ↓reduceIte]
    _ ≤ ∑ W, if U v = c ∧ W v = c then γ.w U W else 0 := by
      apply Finset.single_le_sum _ (Finset.mem_univ Z)
      intro W _
      split_ifs <;> simp_all [γ.nonneg]
    _ ≤ _ := by
      unfold rootJointMass
      apply Finset.single_le_sum _ (Finset.mem_univ U)
      intro T _
      apply Finset.sum_nonneg
      intro W _
      split_ifs <;> simp_all [γ.nonneg]

lemma rootChangedMass_eq_rates [Nonempty V] [Nonempty C]
    (F : HardListInstance V C) (X : V → C) (v : V) :
    (∑ U, if U v ≠ X v then (hardStep F X).w U else 0) =
      (∑ c, if c ≠ X v then rootRate F X v c else 0) /
        ((Fintype.card V : ℝ) * Fintype.card C) := by
  have ht (c : C) (hc : c ≠ X v) :
      targetProbability F X v c = rootRate F X v c /
        ((Fintype.card V : ℝ) * Fintype.card C) := by
    rw [targetProbability_eq F X v c hc]
    unfold rootRate
    split_ifs <;> simp only [zero_div]
  calc
    _ = ∑ c, if c ≠ X v then targetProbability F X v c else 0 := by
      have hi (p : Prop) [Decidable p] (f : (V → C) → ℝ) :
          (if p then ∑ U, f U else 0) = ∑ U, if p then f U else 0 := by
        split_ifs <;> simp only [Finset.sum_const_zero]
      simp only [targetProbability, hi]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro U _
      rw [Finset.sum_eq_single (U v)]
      · simp only [ne_eq, ite_not, ↓reduceIte]
      · intro c _ hc
        simp only [ne_eq, show U v ≠ c from Ne.symm hc, ↓reduceIte, ite_self]
      · simp only [Finset.mem_univ, not_true_eq_false, ne_eq, ↓reduceIte, ite_not, ite_eq_left_iff,
          IsEmpty.forall_iff]
    _ = _ := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro c _
      by_cases hc : c ≠ X v
      · simp only [if_pos hc, ht c hc]
      · simp only [hc, ↓reduceIte, zero_div]

def rootSingletonRebate (F : HardListInstance V C) (X : V → C)
    (v : V) (a b c : C) : ℝ :=
  if c ≠ a ∧ c ≠ b ∧ rootNeighbours F X v c = ∅ then
    if c ∈ F.list v then 1 else 0 else 0

lemma fullHardCoupling_rootJointMass_ge [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (choice : GlobalChoice h) :
    rootSingletonRebate FX X v a b c / ((Fintype.card V : ℝ) * Fintype.card C) ≤
      if c ≠ a ∧ c ≠ b then rootJointMass (fullHardCoupling h choice) v c else 0 := by
  unfold rootSingletonRebate
  by_cases hc : c ≠ a ∧ c ≠ b
  · rw [if_pos hc]
    by_cases hN : rootNeighbours FX X v c = ∅
    · rw [if_pos ⟨hc.1, hc.2, hN⟩]
      let U := flipConfiguration X (flipSet FX.graph X v c) (X v) c
      let Z := flipConfiguration Y (flipSet FY.graph Y v c) (Y v) c
      have hs := singletonRegularPartial_full h choice hc.1 hc.2 hN U Z
      dsimp only at hs
      simp only [show U = flipConfiguration X (flipSet FX.graph X v c) (X v) c from rfl,
        show Z = flipConfiguration Y (flipSet FY.graph Y v c) (Y v) c from rfl,
        and_self, if_true] at hs
      have hp := fullHardCoupling_dominate_selected h choice ⟨c, hc⟩ U Z
      have hn := (hardCommonOffRootPartial FX FY X Y v).nonneg U Z
      have hj := rootJointMass_ge_point (fullHardCoupling h choice) v c U Z
        (show U v = c from flipConfiguration_at_start)
        (show Z v = c from flipConfiguration_at_start)
      change (selectedRegularPartial h choice c).w U Z ≤ _ at hp
      linarith
    · rw [if_neg (by tauto), zero_div]
      exact rootJointMass_nonneg _ _ _
  · simp [hc, show ¬ (c ≠ a ∧ c ≠ b ∧ rootNeighbours FX X v c = ∅) from by tauto]

def rootEventCharge (FX FY : HardListInstance V C) (X Y : V → C)
    (v : V) (a b c : C) : ℝ :=
  (if c ≠ a then rootRate FX X v c else 0) +
    (if c ≠ b then rootRate FY Y v c else 0) - rootSingletonRebate FX X v a b c

theorem fullHardCoupling_rootEvent_charge_le [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) (choice : GlobalChoice h) :
    ((Fintype.card V : ℝ) * Fintype.card C) *
        rootEventMass (fullHardCoupling h choice) X Y v ≤
      ∑ c, rootEventCharge FX FY X Y v a b c := by
  have hreb := Finset.sum_le_sum (s := (Finset.univ : Finset C))
    (fun c _ => fullHardCoupling_rootJointMass_ge (c := c) h choice)
  have hboth := sum_regular_rootJointMass_le (fullHardCoupling h choice) X Y v
  rw [h.X_root, h.Y_root] at hboth
  have hb := hreb.trans hboth
  rw [← Finset.sum_div] at hb
  have he := rootEventMass_union (fullHardCoupling h choice) X Y v
  rw [rootChangedMass_eq_rates, rootChangedMass_eq_rates] at he
  simp only [h.X_root, h.Y_root] at he
  have hd : 0 < ((Fintype.card V : ℝ) * Fintype.card C) := by positivity
  have he' : rootEventMass (fullHardCoupling h choice) X Y v ≤
      (∑ c, rootEventCharge FX FY X Y v a b c) /
        ((Fintype.card V : ℝ) * Fintype.card C) := by
    simp only [rootEventCharge, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      sub_div, add_div]
    linarith
  simpa only [mul_comm] using (le_div_iff₀ hd).mp he'

lemma rootFlip_card_ge_neighbours (F : HardListInstance V C) (X : V → C)
    (v : V) (c : C) (hc : c ≠ X v) :
    (rootNeighbours F X v c).card + 1 ≤ (flipSet F.graph X v c).card := by
  classical
  have hs : insert v (rootNeighbours F X v c) ⊆ flipSet F.graph X v c := by
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact mem_flipSet.mpr .refl
    · exact (mem_root_flipSet_iff hc).mpr
        (Or.inr ⟨u, hu, self_mem_offRootComponent F X v u (X v) c⟩)
  have hv : v ∉ rootNeighbours F X v c := by simp only [mem_rootNeighbours, SimpleGraph.irrefl,
      false_and, not_false_eq_true]
  simpa only [Finset.card_insert_of_notMem hv] using Finset.card_le_card hs

lemma rootRate_le_neighbour_profile (F : HardListInstance V C) (X : V → C)
    (v : V) (c : C) (hc : c ≠ X v) :
    rootRate F X v c ≤ mass ((rootNeighbours F X v c).card + 1) := by
  unfold rootRate
  split_ifs
  · exact mass_antitone (by omega) (rootFlip_card_ge_neighbours F X v c hc)
  · exact mass_nonneg _

lemma rootRate_le_one (F : HardListInstance V C) (X : V → C) (v : V) (c : C) :
    rootRate F X v c ≤ 1 := by
  unfold rootRate
  split_ifs
  · exact mass_le_one _
  · norm_num

lemma rootEventCharge_regular_zero
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b)
    (hN : rootNeighbours FX X v c = ∅) :
    rootEventCharge FX FY X Y v a b c = if c ∈ FX.list v then 1 else 0 := by
  have hNY : rootNeighbours FY Y v c = ∅ := (h.rootNeighbours_eq hca hcb).symm.trans hN
  unfold rootEventCharge rootSingletonRebate
  rw [if_pos hca, if_pos hcb, if_pos ⟨hca, hcb, hN⟩,
    rootRate_of_no_neighbours FX X v c (by rwa [h.X_root]) hN,
    rootRate_of_no_neighbours FY Y v c (by rwa [h.Y_root]) hNY]
  simp only [← h.root_list_regular_iff c hca hcb]
  ring

lemma rootEventCharge_regular_nonzero_le
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b)
    (hN : rootNeighbours FX X v c ≠ ∅) :
    rootEventCharge FX FY X Y v a b c ≤
      2 * mass ((rootNeighbours FX X v c).card + 1) := by
  have hx := rootRate_le_neighbour_profile FX X v c (by rwa [h.X_root])
  have hy := rootRate_le_neighbour_profile FY Y v c (by rwa [h.Y_root])
  rw [← h.rootNeighbours_eq hca hcb] at hy
  simp only [rootEventCharge, rootSingletonRebate, if_pos hca, if_pos hcb,
    hN, and_false, if_false, sub_zero]
  linarith

lemma rootEventCharge_le_one
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) :
    rootEventCharge FX FY X Y v a b c ≤ 1 := by
  by_cases hca : c = a
  · subst c
    simp only [rootEventCharge, rootSingletonRebate, ne_eq, not_true_eq_false,
      false_and, if_false, zero_add, sub_zero]
    split_ifs
    · norm_num
    · exact rootRate_le_one FY Y v a
  by_cases hcb : c = b
  · subst c
    simp only [rootEventCharge, rootSingletonRebate, ne_eq, not_true_eq_false,
      and_false, false_and, if_false, add_zero, sub_zero]
    simpa only [if_pos hca] using rootRate_le_one FX X v b
  by_cases hN : rootNeighbours FX X v c = ∅
  · rw [rootEventCharge_regular_zero h hca hcb hN]
    split_ifs <;> norm_num
  · have hp := rootEventCharge_regular_nonzero_le h hca hcb hN
    have hn : 0 < (rootNeighbours FX X v c).card := Finset.card_pos.mpr
      (Finset.nonempty_iff_ne_empty.mpr hN)
    have hm := mass_antitone (by norm_num : 1 ≤ 2)
      (by omega : 2 ≤ (rootNeighbours FX X v c).card + 1)
    change mass ((rootNeighbours FX X v c).card + 1) ≤ 81 / 250 at hm
    linarith

lemma rootEventCharge_low_le
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b)
    (hk : (rootNeighbours FX X v c).card ≤ 2) :
    rootEventCharge FX FY X Y v a b c ≤
      1 - (81 / 250) * (if c ∈ FX.list v then ((rootNeighbours FX X v c).card : ℝ) else 0) := by
  by_cases hav : c ∈ FX.list v
  · rw [if_pos hav]
    by_cases hN : rootNeighbours FX X v c = ∅
    · rw [rootEventCharge_regular_zero h hca hcb hN]
      simp only [hav, ↓reduceIte, hN, Finset.card_empty, CharP.cast_eq_zero, mul_zero, sub_zero,
          Std.le_refl]
    · have hp := rootEventCharge_regular_nonzero_le h hca hcb hN
      have hn : 0 < (rootNeighbours FX X v c).card := Finset.card_pos.mpr
        (Finset.nonempty_iff_ne_empty.mpr hN)
      interval_cases he : (rootNeighbours FX X v c).card <;> norm_num [mass] at hp ⊢ <;>
        linarith
  · simp only [if_neg hav, mul_zero, sub_zero]
    exact rootEventCharge_le_one h

/-- The actual completed coupling pays at most one root event per colour,
with the required P₂ rebate for any set of regular colours of multiplicity
at most two. The set may be chosen from the original physical graph. -/
theorem fullHardCoupling_rootEvent_le [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) (choice : GlobalChoice h) (L : Finset C)
    (hL : ∀ c ∈ L, c ≠ a ∧ c ≠ b ∧ (rootNeighbours FX X v c).card ≤ 2) :
    ((Fintype.card V : ℝ) * Fintype.card C) *
        rootEventMass (fullHardCoupling h choice) X Y v ≤
      Fintype.card C - (81 / 250) *
        ∑ c ∈ L, if c ∈ FX.list v then ((rootNeighbours FX X v c).card : ℝ) else 0 := by
  apply (fullHardCoupling_rootEvent_charge_le h choice).trans
  classical
  have hs : (∑ c, rootEventCharge FX FY X Y v a b c) ≤
      ∑ c, (1 - (81 / 250) *
        (if c ∈ L then if c ∈ FX.list v then ((rootNeighbours FX X v c).card : ℝ) else 0 else 0)) := by
    apply Finset.sum_le_sum
    intro c _
    by_cases hc : c ∈ L
    · rw [if_pos hc]
      exact rootEventCharge_low_le h (hL c hc).1 (hL c hc).2.1 (hL c hc).2.2
    · simp only [if_neg hc, mul_zero, sub_zero]
      exact rootEventCharge_le_one h
  apply hs.trans_eq
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, ← Finset.mul_sum]
  congr 2
  simp only [Finset.sum_ite_mem, Finset.univ_inter]

end
end ZeroFreeness.Appendix.CV

end

/-! ### Transplanted module `ZeroFreeness.Coupling.CV.ColourActivation` (`ZeroFreeness/Coupling/CV/ColourActivation.lean`) -/

section

/-! Physical root-edge and boundary-constraint labels for one colour,
with exact bridges to the actual activated graph and list. -/
namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda PottsCI.FinDist RootComponentGeometry
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]

def physicalColourIncidences (I : PinningData V C) (X : V → C) (v : V) (c : C) :
    Finset (I.graph.neighborSet v) := Finset.univ.filter fun u => X u.val = c

def rootColourEdges (I : PinningData V C) (X : V → C) (v : V) (c : C) : Finset I.Constraint :=
  (physicalColourIncidences I X v c).image (rootFreeConstraint I v)

def rootColourBoundarySet (I : PinningData V C) (v : V) (c : C) : Finset I.Constraint :=
  Finset.univ.image fun i : Fin (I.boundaryCount v c) => (Sum.inr ⟨v, c, i⟩ : I.Constraint)

lemma rootFreeConstraint_injective (I : PinningData V C) (v : V) :
    Function.Injective (rootFreeConstraint I v) := by
  intro u w he
  apply Subtype.ext
  have hh : s(v, u.val) = s(v, w.val) := congrArg Subtype.val (Sum.inl.inj he)
  rcases Sym2.eq_iff.mp hh with ⟨_, hh⟩ | ⟨hvw, huv⟩
  · exact hh
  · exact huv.trans hvw

lemma rootColourEdges_card (I : PinningData V C) (X : V → C) (v : V) (c : C) :
    (rootColourEdges I X v c).card = (physicalColourIncidences I X v c).card :=
  Finset.card_image_of_injective _ (rootFreeConstraint_injective I v)

lemma rootColourBoundarySet_card (I : PinningData V C) (v : V) (c : C) :
    (rootColourBoundarySet I v c).card = I.boundaryCount v c := by
  unfold rootColourBoundarySet
  rw [Finset.card_image_of_injective]
  · simp only [Finset.card_univ, Fintype.card_fin]
  · intro i j he
    simpa only [Sigma.mk.inj_iff, heq_eq_eq, true_and] using Sum.inr.inj he

lemma rootColourBoundarySet_false_iff (I : PinningData V C) (v : V) (c : C)
    (ω : I.Constraint → Bool) :
    (∀ k ∈ rootColourBoundarySet I v c, ω k = false) ↔
      ∀ i : Fin (I.boundaryCount v c), ω (Sum.inr ⟨v, c, i⟩) = false := by
  simp only [rootColourBoundarySet, Finset.mem_image, Finset.mem_univ, true_and,
      forall_exists_index, forall_apply_eq_imp_iff]

theorem root_available_iff_boundary_false (I : PinningData V C) (X : V → C)
    (v : V) (c : C) (hc : c ≠ X v) (ω : I.Constraint → Bool) :
    c ∈ (activeHardListInstance I (activatedSet I X ω)).list v ↔
      ∀ k ∈ rootColourBoundarySet I v c, ω k = false := by
  rw [activeHardListInstance, Potts.mem_activeList_activated,
    rootColourBoundarySet_false_iff]
  constructor
  · intro hn i
    exact Bool.eq_false_iff.mpr (fun hi => hn ⟨⟨i, hi⟩, hc.symm⟩)
  · intro hi ⟨⟨i, hh⟩, _⟩
    rw [hi i] at hh
    contradiction

lemma rootColourEdges_boundary_disjoint (I : PinningData V C) (X : V → C)
    (v : V) (c d : C) : Disjoint (rootColourEdges I X v c) (rootColourBoundarySet I v d) := by
  apply Finset.disjoint_left.mpr
  intro k hk hd
  obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hk
  obtain ⟨i, _, he⟩ := Finset.mem_image.mp hd
  simp only [rootFreeConstraint, reduceCtorEq] at he

theorem activeRootIncidence_iff_coin (I : PinningData V C) (X : V → C)
    (v : V) (c : C) (hc : c ≠ X v) (ω : I.Constraint → Bool)
    (u : I.graph.neighborSet v) :
    u.val ∈ rootNeighbours (activeHardListInstance I (activatedSet I X ω)) X v c ↔
      X u.val = c ∧ ω (rootFreeConstraint I v u) = true := by
  rw [mem_rootNeighbours, activeHardListInstance, activeGraph_root_adj_iff, mem_activatedSet]
  change (ω (rootFreeConstraint I v u) = true ∧ X v ≠ X u.val) ∧ X u.val = c ↔ _
  constructor
  · intro hh
    exact ⟨hh.2, hh.1.1⟩
  · intro hh
    exact ⟨⟨hh.2, fun he => hc (hh.1.symm.trans he.symm)⟩, hh.1⟩

/-- The random active multiplicity is exactly the number of successful
coins on the physical root edges of that colour. -/
theorem activeRootNeighbours_card_eq_coinCount (I : PinningData V C) (X : V → C)
    (v : V) (c : C) (hc : c ≠ X v) (ω : I.Constraint → Bool) :
    (rootNeighbours (activeHardListInstance I (activatedSet I X ω)) X v c).card =
      coinCount (rootColourEdges I X v c) ω := by
  let F := activeHardListInstance I (activatedSet I X ω)
  let e : RootIncidence F X v c ≃
      {u : I.graph.neighborSet v // X u.val = c ∧ ω (rootFreeConstraint I v u) = true} :=
    { toFun := fun u => ⟨⟨u.val, activeGraph_le_original I _ (mem_rootNeighbours.mp u.property).1⟩,
        (activeRootIncidence_iff_coin I X v c hc ω _).mp u.property⟩
      invFun := fun u => ⟨u.val.val, (activeRootIncidence_iff_coin I X v c hc ω u.val).mpr u.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have he := Fintype.card_congr e
  rw [Fintype.card_coe, Fintype.card_subtype] at he
  change (rootNeighbours _ X v c).card = _ at he
  rw [he]
  unfold coinCount coinSuccessSet rootColourEdges
  rw [Finset.filter_image, Finset.card_image_of_injective _ (rootFreeConstraint_injective I v)]
  congr 1
  ext u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, physicalColourIncidences]

theorem activeRootNeighbours_card_le_physical (I : PinningData V C) (X : V → C)
    (v : V) (c : C) (hc : c ≠ X v) (ω : I.Constraint → Bool) :
    (rootNeighbours (activeHardListInstance I (activatedSet I X ω)) X v c).card ≤
      (physicalColourIncidences I X v c).card := by
  rw [activeRootNeighbours_card_eq_coinCount I X v c hc ω]
  exact (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (rootColourEdges_card I X v c)

theorem expected_root_available (I : PinningData V C) (X : V → C) (v : V) (c : C)
    (hc : c ≠ X v) (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    expectReal (commonCoinLaw (K := I.Constraint) (1 - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩)
      (fun ω => if c ∈ (activeHardListInstance I (activatedSet I X ω)).list v then (1 : ℝ) else 0) =
      x ^ I.boundaryCount v c := by
  simp_rw [root_available_iff_boundary_false I X v c hc]
  have hp := coin_all_false_probability (1 - x)
    ⟨by linarith [hx.2], by linarith [hx.1]⟩ (rootColourBoundarySet I v c)
  simpa only [sub_sub_cancel, rootColourBoundarySet_card] using hp

/-- Availability and active multiplicity use disjoint actual labels. -/
theorem expected_available_rootMultiplicity (I : PinningData V C) (X : V → C)
    (v : V) (c : C) (hc : c ≠ X v) (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    expectReal (commonCoinLaw (K := I.Constraint) (1 - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩)
      (fun ω => if c ∈ (activeHardListInstance I (activatedSet I X ω)).list v then
        ((rootNeighbours (activeHardListInstance I (activatedSet I X ω)) X v c).card : ℝ) else 0) =
      (physicalColourIncidences I X v c).card * (1 - x) * x ^ I.boundaryCount v c := by
  simp_rw [root_available_iff_boundary_false I X v c hc,
    activeRootNeighbours_card_eq_coinCount I X v c hc]
  have hp := coinCount_joint_mean (1 - x)
    ⟨by linarith [hx.2], by linarith [hx.1]⟩
    (rootColourEdges I X v c) (rootColourBoundarySet I v c) (rootColourEdges_boundary_disjoint I X v c c)
  simpa only [sub_sub_cancel, rootColourEdges_card, rootColourBoundarySet_card] using hp

theorem expected_rootMultiplicity (I : PinningData V C) (X : V → C)
    (v : V) (c : C) (hc : c ≠ X v) (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    expectReal (commonCoinLaw (K := I.Constraint) (1 - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩)
      (fun ω => ((rootNeighbours (activeHardListInstance I (activatedSet I X ω)) X v c).card : ℝ)) =
      (physicalColourIncidences I X v c).card * (1 - x) := by
  simp_rw [activeRootNeighbours_card_eq_coinCount I X v c hc]
  simpa only [rootColourEdges_card] using coinCount_mean (1 - x)
    ⟨by linarith [hx.2], by linarith [hx.1]⟩ (rootColourEdges I X v c)

/-- Averaging the actual root event gives exactly the physical low-colour
rebate used in the geometric coefficient. -/
theorem expected_active_rootEvent_le [Nonempty V] [Nonempty C]
    (I : PinningData V C) (X Y : V → C) (v : V)
    (hroot : X v ≠ Y v) (hagree : ∀ u, u ≠ v → X u = Y u)
    (choice : ∀ ω : I.Constraint → Bool,
      GlobalChoice (activatedSet_rootLocal I X Y ω v (X v) (Y v) rfl rfl hroot hagree))
    (L : Finset C)
    (hL : ∀ c ∈ L, c ≠ X v ∧ c ≠ Y v ∧ (physicalColourIncidences I X v c).card ≤ 2)
    (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ((Fintype.card V : ℝ) * Fintype.card C) *
      expectReal (commonCoinLaw (K := I.Constraint) (1 - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩)
        (fun ω => rootEventMass
          (fullHardCoupling (activatedSet_rootLocal I X Y ω v (X v) (Y v) rfl rfl hroot hagree)
            (choice ω)) X Y v) ≤
      Fintype.card C - (81 / 250) * (1 - x) *
        ∑ c ∈ L, (physicalColourIncidences I X v c).card * x ^ I.boundaryCount v c := by
  let ht : 1 - x ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hp := expectReal_mono (commonCoinLaw (K := I.Constraint) (1 - x) ht)
    (fun ω => fullHardCoupling_rootEvent_le
      (activatedSet_rootLocal I X Y ω v (X v) (Y v) rfl rfl hroot hagree) (choice ω) L
      (fun c hc => ⟨(hL c hc).1, (hL c hc).2.1,
        (activeRootNeighbours_card_le_physical I X v c (hL c hc).1 ω).trans (hL c hc).2.2⟩))
  rw [expectReal_mul_const, expectReal_sub, expectReal_const,
    expectReal_mul_const, expectReal_finset_sum] at hp
  have he := Finset.sum_congr rfl (fun c hc =>
    expected_available_rootMultiplicity I X v c (hL c hc).1 x hx)
  rw [he] at hp
  convert hp using 1
  rw [Finset.mul_sum, Finset.mul_sum]
  refine congrArg (HSub.hSub _) (Finset.sum_congr rfl fun c _ => ?_)
  ring

end
end ZeroFreeness.Appendix.CV

end

/-! ### Transplanted module `ZeroFreeness.Coupling.CV.DiscountTotal` (`ZeroFreeness/Coupling/CV/DiscountTotal.lean`) -/

section

/-! Summation of the actual geometric discount accounting. -/
namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda PottsCI.FinDist
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {V C : Type*} [Fintype V] [Fintype C]
local instance cvDiscountTotalConfigDecEq : DecidableEq (V → C) := Classical.decEq _

lemma coupling_cost_add {S T : Type*} [Fintype S] [Fintype T]
    {μ : FinDist S} {ν : FinDist T} (γ : Coupling μ ν) (f g : S → T → ℝ) :
    γ.cost (fun s t => f s t + g s t) = γ.cost f + γ.cost g := by
  simp only [Coupling.cost, mul_add, Finset.sum_add_distrib]

lemma coupling_cost_sub {S T : Type*} [Fintype S] [Fintype T]
    {μ : FinDist S} {ν : FinDist T} (γ : Coupling μ ν) (f g : S → T → ℝ) :
    γ.cost (fun s t => f s t - g s t) = γ.cost f - γ.cost g := by
  simp only [Coupling.cost, mul_sub, Finset.sum_sub_distrib]

lemma coupling_cost_const {S T : Type*} [Fintype S] [Fintype T]
    {μ : FinDist S} {ν : FinDist T} (γ : Coupling μ ν) (c : ℝ) :
    γ.cost (fun _ _ => c) = c := by
  simp only [Coupling.cost, ← Finset.sum_mul, γ.total_mass, one_mul]

lemma coupling_cost_indicator {S T : Type*} [Fintype S] [Fintype T]
    {μ : FinDist S} {ν : FinDist T} (γ : Coupling μ ν) (P : S → T → Prop)
    [∀ s t, Decidable (P s t)] (c : ℝ) :
    γ.cost (fun s t => if P s t then c else 0) =
      c * ∑ s, ∑ t, if P s t then γ.w s t else 0 := by
  simp only [Coupling.cost, Finset.mul_sum, mul_ite, mul_zero]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro t _
  split_ifs <;> ring

lemma newTargetCount_sum (I : PinningData V C) (X Y U Z : V → C) (v u : V) :
    (newTargetCount I X Y U Z v u : ℝ) =
      ∑ w ∈ regularOtherNeighbours I X Y v u, if badAt X Y U Z v w then 1 else 0 := by
  classical
  simp only [newTargetCount, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

lemma discountLoss_cost [Nonempty V] [Nonempty C]
    (I : PinningData V C) (x : ℝ) (X Y : V → C) (v u : V)
    {FX FY : HardListInstance V C} (γ : Coupling (hardStep FX X) (hardStep FY Y)) :
    γ.cost (fun U Z => discountLoss I x X Y U Z v u) =
      incidenceDiscount I x X Y v u * rootEventMass γ X Y v +
      incidenceDiscount I x X Y v u * rootFixedBadMass γ v u (X v) (Y v) +
      ∑ w ∈ regularOtherNeighbours I X Y v u,
        (incidenceDiscount I x X Y v u * (1 - x)) * rootFixedBadMass γ v w (X v) (Y v) := by
  have he (U Z : V → C) : discountLoss I x X Y U Z v u =
      (if U v ≠ X v ∨ Z v ≠ Y v then incidenceDiscount I x X Y v u else 0) +
      (if rootFixed X Y U Z v ∧ badAt X Y U Z v u then incidenceDiscount I x X Y v u else 0) +
      ∑ w ∈ regularOtherNeighbours I X Y v u,
        if rootFixed X Y U Z v ∧ badAt X Y U Z v w then
          incidenceDiscount I x X Y v u * (1 - x) else 0 := by
    rw [discountLoss, newTargetCount_sum]
    by_cases hf : rootFixed X Y U Z v
    · have hn : ¬ (U v ≠ X v ∨ Z v ≠ Y v) := by simp only [rootFixed] at hf; tauto
      simp only [hf, hn, if_true, if_false, true_and, Finset.mul_sum, mul_ite, mul_one, mul_zero]
    · have hn : U v ≠ X v ∨ Z v ≠ Y v := by simp only [rootFixed] at hf; tauto
      simp only [hf, hn, if_true, if_false, false_and, Finset.sum_const_zero]
  simp_rw [he]
  rw [coupling_cost_add, coupling_cost_add, coupling_cost_finset_sum,
    coupling_cost_indicator, coupling_cost_indicator]
  congr 1
  · simp only [rootEventMass, rootFixedBadMass, rootFixed, badAt, and_assoc]
  · apply Finset.sum_congr rfl
    intro w _
    rw [coupling_cost_indicator]
    simp only [rootFixedBadMass, rootFixed, badAt, and_assoc]

lemma crossCreditAt_cost [Nonempty V] [Nonempty C]
    (I : PinningData V C) (x : ℝ) (X Y : V → C) (v u : V)
    {FX FY : HardListInstance V C} (γ : Coupling (hardStep FX X) (hardStep FY Y))
    (hu : regularAt X Y v u) (hadj : I.graph.Adj v u) :
    γ.cost (crossCreditAt I x X Y v u) =
      ∑ w ∈ regularOtherNeighbours I X Y v u,
        ((1 - x) * x^(targetConstraints I X Y v w).card) *
          γ.w (Function.update X u (Y v)) (Function.update Y u (X v)) := by
  change γ.cost (fun U Z => crossCreditAt I x X Y v u U Z) = _
  simp only [crossCreditAt, hu, hadj, true_and]
  rw [coupling_cost_point, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  ring

lemma crossCredit_eq_neighbor_sum (I : PinningData V C) (x : ℝ)
    (X Y U Z : V → C) (v : V) :
    crossCredit I x X Y v U Z =
      ∑ u ∈ I.graph.neighborFinset v, crossCreditAt I x X Y v u U Z := by
  classical
  unfold crossCredit
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro u _ hu
  have hn : ¬ I.graph.Adj v u := by simpa only [SimpleGraph.mem_neighborFinset] using hu
  simp only [crossCreditAt, hn, false_and, and_false, if_false]

lemma total_discount_pointwise (I : PinningData V C) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (X Y U Z : V → C) (v : V)
    (hroot : X v ≠ Y v) (hagree : ∀ w, w ≠ v → X w = Y w) :
    vertexScore I x X Y v -
      (∑ u ∈ I.graph.neighborFinset v,
        (discountLoss I x X Y U Z v u - crossCreditAt I x X Y v u U Z)) +
      freshGainCost I x X Y v U Z ≤ outputScore I x U Z := by
  have h₁ := root_loss_add_freshGain_le I hx X Y U Z v hagree
  have h₂ := retained_root_add_crossCredit_le_outputScore I hx X Y U Z v hroot
  rw [crossCredit_eq_neighbor_sum I x X Y U Z v] at h₂
  rw [Finset.sum_sub_distrib]
  linarith

lemma net_cost_average_eq [Nonempty V] [Nonempty C]
    (I : PinningData V C) (X Y : V → C) (v : V) (hroot : X v ≠ Y v)
    (hagree : ∀ w, w ≠ v → X w = Y w) (choice : AdjacentChoices I X Y v hroot hagree)
    (u : I.graph.neighborSet v) (hu : regularAt X Y v u.val)
    (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    averagedCost I X Y v hroot hagree choice x hx (fun U Z =>
      discountLoss I x X Y U Z v u.val - crossCreditAt I x X Y v u.val U Z) =
      incidenceDiscount I x X Y v u.val *
        expectReal (activityCoins I x hx) (fun ω =>
          rootEventMass (adjacentHardCoupling I X Y v hroot hagree choice ω) X Y v) +
      incidenceDiscount I x X Y v u.val *
        expectReal (activityCoins I x hx) (fun ω =>
          rootFixedBadMass (adjacentHardCoupling I X Y v hroot hagree choice ω) v u.val (X v) (Y v)) +
      ∑ w ∈ regularOtherNeighbours I X Y v u.val,
        expectReal (activityCoins I x hx) (fun ω =>
          (incidenceDiscount I x X Y v u.val * (1 - x)) *
            rootFixedBadMass (adjacentHardCoupling I X Y v hroot hagree choice ω) v w (X v) (Y v) -
          ((1 - x) * x^(targetConstraints I X Y v w).card) *
            (adjacentHardCoupling I X Y v hroot hagree choice ω).w
              (Function.update X u.val (Y v)) (Function.update Y u.val (X v))) := by
  have hadj : I.graph.Adj v u.val := u.property
  unfold averagedCost
  simp only [coupling_cost_sub, discountLoss_cost, crossCreditAt_cost I x X Y v u.val _ hu hadj,
    expectReal_sub, expectReal_add, expectReal_mul_const, expectReal_finset_sum,
    Finset.sum_sub_distrib]
  ring

lemma adjacentHard_badMass_average_two [Nonempty V] [Nonempty C]
    (I : PinningData V C) (X Y : V → C) (v : V) (hroot : X v ≠ Y v)
    (hagree : ∀ w, w ≠ v → X w = Y w) (choice : AdjacentChoices I X Y v hroot hagree)
    (u : V) (hu : regularAt X Y v u) (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    expectReal (activityCoins I x hx) (fun ω =>
      rootFixedBadMass (adjacentHardCoupling I X Y v hroot hagree choice ω) v u (X v) (Y v)) ≤
      2 / ((Fintype.card V : ℝ) * Fintype.card C) := by
  have huv : u ≠ v := by intro hh; subst u; exact hu.2.1 rfl
  have hp := expectReal_mono (activityCoins I x hx) (fun ω =>
    fullHardCoupling_root_fixed_badAt_le
      (activatedSet_rootLocal I X Y ω v (X v) (Y v) rfl rfl hroot hagree)
      (choice ω) u huv hu.2.1 hu.2.2)
  simpa only [expectReal_const, rootFixedBadMass, adjacentHardCoupling] using hp

/-- The true per-incidence net loss, with every neighbour credit already
subtracted, has the claimed geometric coefficient. -/
theorem net_cost_average_le [Nonempty V] [Nonempty C]
    (I : PinningData V C) (X Y : V → C) (v : V) (hroot : X v ≠ Y v)
    (hagree : ∀ w, w ≠ v → X w = Y w) (choice : AdjacentChoices I X Y v hroot hagree)
    (u : I.graph.neighborSet v) (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (Δ : ℕ) (hdegree : I.graph.degree u.val ≤ Δ) (R : ℝ)
    (hR : expectReal (activityCoins I x hx) (fun ω =>
      rootEventMass (adjacentHardCoupling I X Y v hroot hagree choice ω) X Y v) ≤
        R / ((Fintype.card V : ℝ) * Fintype.card C)) :
    averagedCost I X Y v hroot hagree choice x hx (fun U Z =>
      discountLoss I x X Y U Z v u.val - crossCreditAt I x X Y v u.val U Z) ≤
      (R + 2 + (1 + 81 / 250) * Δ) * incidenceDiscount I x X Y v u.val /
        ((Fintype.card V : ℝ) * Fintype.card C) := by
  by_cases hu : regularAt X Y v u.val
  · rw [net_cost_average_eq I X Y v hroot hagree choice u hu x hx]
    have hs := incidenceDiscount_nonneg I hx X Y v u.val
    have hr := mul_le_mul_of_nonneg_left hR hs
    have hb := mul_le_mul_of_nonneg_left
      (adjacentHard_badMass_average_two I X Y v hroot hagree choice u.val hu x hx) hs
    have he := Finset.sum_le_sum (s := regularOtherNeighbours I X Y v u.val) (fun w hw =>
      ordered_incidence_average_le I X Y v hroot hagree choice u hu w
        ((Finset.mem_filter.mp hw).2.2) x hx)
    change (∑ w ∈ regularOtherNeighbours I X Y v u.val, _) ≤ _ at he
    have hid : incidenceDiscount I x X Y v u.val = (1 - x) * x^(blockerCount I X Y v u.val) :=
      if_pos hu
    rw [← hid] at he
    have hc : (regularOtherNeighbours I X Y v u.val).card ≤ Δ :=
      (Finset.card_filter_le _ _).trans (by simpa only [SimpleGraph.card_neighborFinset_eq_degree] using hdegree)
    have hcR : ((regularOtherNeighbours I X Y v u.val).card : ℝ) ≤ Δ := by exact_mod_cast hc
    simp only [Finset.sum_const, nsmul_eq_mul] at he
    have he' := he.trans (mul_le_mul_of_nonneg_right hcR
      (by have := hs; positivity))
    calc
      _ ≤ incidenceDiscount I x X Y v u.val *
            (R / ((Fintype.card V : ℝ) * Fintype.card C)) +
          incidenceDiscount I x X Y v u.val *
            (2 / ((Fintype.card V : ℝ) * Fintype.card C)) +
          (Δ : ℝ) * ((1 + 81 / 250) * incidenceDiscount I x X Y v u.val /
            ((Fintype.card V : ℝ) * Fintype.card C)) := add_le_add (add_le_add hr hb) he'
      _ = _ := by ring
  · have hz : incidenceDiscount I x X Y v u.val = 0 := if_neg hu
    have hn (U Z : V → C) : crossCreditAt I x X Y v u.val U Z = 0 := by
      simp only [crossCreditAt, hu, false_and, if_false]
    simp only [averagedCost, discountLoss, hz, hn, zero_mul, ite_self, add_zero, sub_zero,
      coupling_cost_const, expectReal_const, mul_zero, zero_div, le_refl]

theorem expected_discount_decrease_of_root_bound [Nonempty V] [Nonempty C]
    (I : PinningData V C) (X Y : V → C) (v : V) (hroot : X v ≠ Y v)
    (hagree : ∀ w, w ≠ v → X w = Y w) (choice : AdjacentChoices I X Y v hroot hagree)
    (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) (Δ : ℕ)
    (hdegree : ∀ u, I.graph.degree u + ∑ c, I.boundaryCount u c ≤ Δ) (R : ℝ)
    (hR : expectReal (activityCoins I x hx) (fun ω =>
      rootEventMass (adjacentHardCoupling I X Y v hroot hagree choice ω) X Y v) ≤
        R / ((Fintype.card V : ℝ) * Fintype.card C)) :
    vertexScore I x X Y v - averagedCost I X Y v hroot hagree choice x hx (outputScore I x) ≤
      ((R + 2 + (1 + 81 / 250) * Δ) * vertexScore I x X Y v -
        ((Fintype.card C : ℝ) - Δ - 2) * singleBlockerTotal I x X Y v) /
          ((Fintype.card V : ℝ) * Fintype.card C) := by
  have hp := expectReal_mono (activityCoins I x hx) (fun ω =>
    cost_le_cost (adjacentHardCoupling I X Y v hroot hagree choice ω)
      (fun U Z => total_discount_pointwise I hx X Y U Z v hroot hagree))
  simp only [coupling_cost_add, coupling_cost_sub, coupling_cost_const, coupling_cost_finset_sum,
    expectReal_add, expectReal_sub, expectReal_const, expectReal_finset_sum] at hp
  have hn : (∑ u ∈ I.graph.neighborFinset v,
      averagedCost I X Y v hroot hagree choice x hx (fun U Z =>
        discountLoss I x X Y U Z v u - crossCreditAt I x X Y v u U Z)) ≤
      ∑ u ∈ I.graph.neighborFinset v,
        (R + 2 + (1 + 81 / 250) * Δ) * incidenceDiscount I x X Y v u /
          ((Fintype.card V : ℝ) * Fintype.card C) := by
    apply Finset.sum_le_sum
    intro u hu
    exact net_cost_average_le I X Y v hroot hagree choice ⟨u,
        by simpa only [SimpleGraph.mem_neighborSet, SimpleGraph.mem_neighborFinset] using hu⟩ x hx Δ
      (by change I.graph.degree u ≤ Δ; exact (Nat.le_add_right _ _).trans (hdegree u)) R hR
  have he : (∑ u ∈ I.graph.neighborFinset v,
      (R + 2 + (1 + 81 / 250) * Δ) * incidenceDiscount I x X Y v u /
        ((Fintype.card V : ℝ) * Fintype.card C)) =
      (R + 2 + (1 + 81 / 250) * Δ) * vertexScore I x X Y v /
        ((Fintype.card V : ℝ) * Fintype.card C) := by
    rw [← Finset.sum_div, ← Finset.mul_sum]
    rfl
  rw [he] at hn
  simp only [averagedCost, coupling_cost_sub, expectReal_sub] at hn
  have hf := expectReal_mono (activityCoins I x hx) (fun ω =>
    adjacentHard_freshGain_lower I X Y v hroot hagree choice ω x hx Δ hdegree)
  rw [expectReal_const] at hf
  change (((Fintype.card C : ℝ) - Δ - 2) * singleBlockerTotal I x X Y v) /
      ((Fintype.card V : ℝ) * Fintype.card C) ≤
    averagedCost I X Y v hroot hagree choice x hx (freshGainCost I x X Y v) at hf
  rw [sub_div]
  simp only [averagedCost] at hf ⊢
  linarith

/-- Full geometric discount drift of the actual completed coupling,
averaged over the actual common activation law. Every coefficient is
derived from the graph, colours and physical boundary occurrences. -/
theorem expected_discount_decrease_le [Nonempty V] [Nonempty C]
    (I : PinningData V C) (X Y : V → C) (v : V) (hroot : X v ≠ Y v)
    (hagree : ∀ w, w ≠ v → X w = Y w) (choice : AdjacentChoices I X Y v hroot hagree)
    (L : Finset C)
    (hL : ∀ c ∈ L, c ≠ X v ∧ c ≠ Y v ∧ (physicalColourIncidences I X v c).card ≤ 2)
    (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) (Δ : ℕ)
    (hdegree : ∀ u, I.graph.degree u + ∑ c, I.boundaryCount u c ≤ Δ) :
    vertexScore I x X Y v - averagedCost I X Y v hroot hagree choice x hx (outputScore I x) ≤
      (((Fintype.card C : ℝ) - (81 / 250) * (1 - x) *
          (∑ c ∈ L, (physicalColourIncidences I X v c).card * x ^ I.boundaryCount v c) +
          2 + (1 + 81 / 250) * Δ) * vertexScore I x X Y v -
        ((Fintype.card C : ℝ) - Δ - 2) * singleBlockerTotal I x X Y v) /
          ((Fintype.card V : ℝ) * Fintype.card C) := by
  apply expected_discount_decrease_of_root_bound I X Y v hroot hagree choice x hx Δ hdegree
  have hp := expected_active_rootEvent_le I X Y v hroot hagree choice L hL x hx
  apply (le_div_iff₀ (by positivity : 0 < (Fintype.card V : ℝ) * Fintype.card C)).mpr
  simpa only [mul_comm, activityCoins, adjacentHardCoupling] using hp

end
end ZeroFreeness.Appendix.CV

end

/-! ### Transplanted module `ZeroFreeness.Coupling.Vigoda.SoftFlipBoundary` (`ZeroFreeness/Coupling/Vigoda/SoftFlipBoundary.lean`) -/

section

/-! Single-occurrence boundary sensitivity for the actual soft Vigoda kernel.
The common random coins are restricted along the exact labelled-constraint
embedding.  Only the new coin can change a hard row, and its mean is `1-x`.
-/

namespace ZeroFreeness.Potts
open PottsCI PottsCI.Vigoda PottsCI.FinDist
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]

private def reverseHamCoupling {mu nu : FinDist (V → C)} (gamma : Coupling mu nu) :
    Coupling nu mu where
  w Y X := gamma.w X Y
  nonneg Y X := gamma.nonneg X Y
  sum_row := gamma.sum_col
  sum_col := gamma.sum_row

private lemma reverseHamCoupling_cost {mu nu : FinDist (V → C)} (gamma : Coupling mu nu) :
    (reverseHamCoupling gamma).cost ham = gamma.cost ham := by
  unfold Coupling.cost reverseHamCoupling
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro X _
  apply Finset.sum_congr rfl
  intro Y _
  rw [ham_comm Y X]

lemma W_ham_comm (mu nu : FinDist (V → C)) : W ham mu nu = W ham nu mu := by
  apply le_antisymm
  · apply le_W
    intro gamma
    exact (W_le_cost ham_nonneg (reverseHamCoupling gamma)).trans_eq
      (reverseHamCoupling_cost gamma)
  · apply le_W
    intro gamma
    exact (W_le_cost ham_nonneg (reverseHamCoupling gamma)).trans_eq
      (reverseHamCoupling_cost gamma)

end
end ZeroFreeness.Potts

end

/-! ### Transplanted module `ZeroFreeness.Potts.Model.RootChildren` (`ZeroFreeness/Potts/Model/RootChildren.lean`) -/

section

/-!
# The actual root children and their common middle instance

After a free root is pinned, both child laws live on one common subtype.
The middle instance removes the root without adding its boundary colour.
The difference consists of one labelled boundary occurrence for each
remaining neighbour of the root.
-/

namespace ZeroFreeness.Potts

open scoped BigOperators
open PottsCI Finset

attribute [local instance] Classical.propDecidable

noncomputable section

variable {V C : Type*} [Fintype V] [Fintype C]

end

end ZeroFreeness.Potts

end

/-! ### Transplanted module `ZeroFreeness.Coupling.CV.Boundary` (`ZeroFreeness/Coupling/CV/Boundary.lean`) -/

section

/-! Boundary sensitivity of the actual CV kernels, using the labelled constraint
embedding and concrete component geometry. No row-discrepancy bound is assumed. -/
namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda PottsCI.FinDist ZeroFreeness.Potts
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]

lemma proposalDistribution_delete_eq_of_root_ne (F : HardListInstance V C)
    (X : V → C) (r : V) (a : C) (u : V) (c : C)
    (hroot : flipConfiguration X (flipSet F.graph X u c) (X u) c r ≠ a) :
    proposalDistribution (deleteListColour F r a) X u c = proposalDistribution F X u c := by
  unfold proposalDistribution
  split
  · rfl
  · congr 1
    unfold acceptanceProbability
    simp only [deleteListColour_graph, flipAllowed_deleteListColour_iff]
    have hi : (r ∈ flipSet F.graph X u c →
        flipConfiguration X (flipSet F.graph X u c) (X u) c r ≠ a) := fun _ => hroot
    exact if_congr ⟨And.left, fun h => ⟨h, hi⟩⟩ rfl rfl

lemma proposalDistribution_delete_eq_pure_of_root_eq (F : HardListInstance V C)
    (X : V → C) (r : V) (a : C) (u : V) (c : C) (hra : X r ≠ a)
    (hroot : flipConfiguration X (flipSet F.graph X u c) (X u) c r = a) :
    proposalDistribution (deleteListColour F r a) X u c = FinDist.pure X := by
  unfold proposalDistribution
  split
  · rfl
  · have hr : r ∈ flipSet F.graph X u c := by
      by_contra hn
      rw [flipConfiguration_of_not_mem hn] at hroot
      exact hra hroot
    have hbad : ¬ flipAllowed (deleteListColour F r a) (flipSet F.graph X u c)
        (flipConfiguration X (flipSet F.graph X u c) (X u) c) := by
      intro h
      exact ((flipAllowed_deleteListColour_iff F r a _ _).mp h).2 hr hroot
    have hp : acceptanceProbability (deleteListColour F r a) X u c = 0 := by
      unfold acceptanceProbability
      exact if_neg hbad
    apply FinDist.ext
    funext Y
    rw [twoPoint_w, hp]
    simp only [deleteListColour_graph, sub_zero, FinDist.pure, add_eq_right]
    exact ite_self 0

lemma proposal_W_pure_le (F : HardListInstance V C) (X : V → C) (u : V) (c : C) :
    FinDist.W ham (proposalDistribution F X u c) (FinDist.pure X) ≤
      mass (flipSet F.graph X u c).card := by
  unfold proposalDistribution
  split
  · rw [FinDist.W_self ham_nonneg ham_self]
    exact mass_nonneg _
  · rename_i hc
    apply (FinDist.W_le_cost ham_nonneg
      (FinDist.Coupling.prod _ (FinDist.pure X))).trans
    rw [twoPoint_pure_cost, ham_flip_eq_card hc]
    unfold acceptanceProbability
    split
    · have hs : ((flipSet F.graph X u c).card : ℝ) ≠ 0 := by
        exact_mod_cast (flipSet_card_pos (G := F.graph) (X := X) (u := u) (c := c)).ne'
      rw [div_mul_cancel₀ _ hs]
    · simpa only [zero_mul] using mass_nonneg (flipSet F.graph X u c).card

/-- A concrete proposal can differ after deleting one list colour only at
one colour label for a vertex in the affected component. -/
lemma proposal_delete_W_bound (F : HardListInstance V C) (X : V → C)
    (r : V) (a : C) (hra : X r ≠ a) (u : V) (c : C) :
    FinDist.W ham (proposalDistribution F X u c)
        (proposalDistribution (deleteListColour F r a) X u c) ≤
      if u ∈ flipSet F.graph X r a ∧ c = (if X u = X r then a else X r)
      then mass (flipSet F.graph X r a).card else 0 := by
  by_cases hchange : flipConfiguration X (flipSet F.graph X u c) (X u) c r = a
  · rw [proposalDistribution_delete_eq_pure_of_root_eq F X r a u c hra hchange]
    rw [if_pos (affected_proposal_location hra hchange)]
    have hbound := proposal_W_pure_le F X u c
    rw [flipSet_eq_of_changes_root hra hchange] at hbound
    exact hbound
  · rw [proposalDistribution_delete_eq_of_root_ne F X r a u c hchange]
    rw [FinDist.W_self ham_nonneg ham_self]
    by_cases hloc : u ∈ flipSet F.graph X r a ∧ c = (if X u = X r then a else X r)
    · rw [if_pos hloc]
      exact mass_nonneg _
    · rw [if_neg hloc]

/-- The actual hard component-flip kernel has one-list-colour sensitivity
at most `1 / (|V| |C|)`.  The input need only avoid the deleted colour. -/
theorem hardStep_deleteListColour_W_le [Nonempty V] [Nonempty C]
    (F : HardListInstance V C) (X : V → C) (r : V) (a : C) (hra : X r ≠ a) :
    FinDist.W ham (hardStep F X) (hardStep (deleteListColour F r a) X) ≤
      1 / ((Fintype.card V : ℝ) * (Fintype.card C : ℝ)) := by
  unfold hardStep
  apply (FinDist.W_bind_diag ham_nonneg (FinDist.uniform (V × C)) _ _).trans
  let S := flipSet F.graph X r a
  let k : ℝ := (Fintype.card (V × C) : ℝ)⁻¹
  have hk : 0 ≤ k := by dsimp [k]; positivity
  calc
    _ ≤ ∑ p : V × C, k * (if p.1 ∈ S ∧ p.2 = (if X p.1 = X r then a else X r)
        then mass S.card else 0) := by
      apply Finset.sum_le_sum
      intro p _
      exact mul_le_mul_of_nonneg_left (proposal_delete_W_bound F X r a hra p.1 p.2) hk
    _ = (S.card : ℝ) * (k * mass S.card) := by
      simp_rw [mul_ite, mul_zero]
      exact sum_affected_proposals S (fun u => if X u = X r then a else X r) _
    _ = k * ((S.card : ℝ) * mass S.card) := by ring
    _ ≤ k * 1 := mul_le_mul_of_nonneg_left (size_mass_le_one S.card) hk
    _ = 1 / ((Fintype.card V : ℝ) * (Fintype.card C : ℝ)) := by
      simp only [Fintype.card_prod, Nat.cast_mul, mul_inv_rev, mul_one, one_div, k]

lemma softCVKernel_eq_coin_mixture [Nonempty V] [Nonempty C]
    (I : PinningData V C) (X : V → C) (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    softCVKernel I x hx0 hx1 X =
      (commonCoinLaw (K := I.Constraint) (1 - x) ⟨by linarith, by linarith⟩).bind
        (fun ω => hardStep (activeHardListInstance I (activatedSet I X ω)) X) := by
  change (I.activeLawGivenSpin x hx0 hx1 X).bind
    (fun A => hardStep (activeHardListInstance I A) X) = _
  rw [← activatedSet_law I X x hx0 hx1]
  exact mapLaw_bind _ _ _

lemma activated_hardStep_addBoundary_W_le [Nonempty V] [Nonempty C]
    (I : PinningData V C) (r : V) (a : C) (X : V → C)
    (ω : (addBoundary I r a).Constraint → Bool) :
    W ham
      (hardStep (activeHardListInstance I (activatedSet I X
        (fun k => ω (boundaryConstraintEmbedding I r a k)))) X)
      (hardStep (activeHardListInstance (addBoundary I r a)
        (activatedSet (addBoundary I r a) X ω)) X) ≤
      if ω (freshBoundaryConstraint I r a) = true then
        1 / ((Fintype.card V : ℝ) * (Fintype.card C : ℝ)) else 0 := by
  rw [activeHardListInstance_addBoundary]
  by_cases h : ω (freshBoundaryConstraint I r a) = true ∧ X r ≠ a
  · rw [if_pos h, if_pos h.1]
    exact hardStep_deleteListColour_W_le _ X r a h.2
  · rw [if_neg h, W_self ham_nonneg ham_self]
    by_cases hf : ω (freshBoundaryConstraint I r a) = true
    · rw [if_pos hf]
      positivity
    · rw [if_neg hf]

/-- Adding one actual boundary-count occurrence changes each soft row by
at most `(1-x)/(|V||C|)` in Hamming Wasserstein distance. -/
theorem softCVKernel_addBoundary_W_le [Nonempty V] [Nonempty C]
    (I : PinningData V C) (r : V) (a : C) (X : V → C)
    (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    W ham (softCVKernel I x hx0 hx1 X)
      (softCVKernel (addBoundary I r a) x hx0 hx1 X) ≤
        (1 - x) / ((Fintype.card V : ℝ) * (Fintype.card C : ℝ)) := by
  let ht : 1 - x ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  let p := commonCoinLaw (K := (addBoundary I r a).Constraint) (1 - x) ht
  let restrict := fun (ω : (addBoundary I r a).Constraint → Bool) (k : I.Constraint) =>
    ω (boundaryConstraintEmbedding I r a k)
  have hold : (commonCoinLaw (K := I.Constraint) (1 - x) ht).bind
      (fun ω => hardStep (activeHardListInstance I (activatedSet I X ω)) X) =
      p.bind (fun ω => hardStep (activeHardListInstance I (activatedSet I X (restrict ω))) X) := by
    rw [← map_commonCoinLaw_embedding (boundaryConstraintEmbedding I r a) (1 - x) ht]
    exact mapLaw_bind _ _ _
  rw [softCVKernel_eq_coin_mixture, softCVKernel_eq_coin_mixture]
  rw [hold]
  apply (W_bind_diag ham_nonneg p _ _).trans
  calc
    _ ≤ ∑ ω, p.w ω * (if ω (freshBoundaryConstraint I r a) = true then
          1 / ((Fintype.card V : ℝ) * (Fintype.card C : ℝ)) else 0) := by
      apply Finset.sum_le_sum
      intro ω _
      exact mul_le_mul_of_nonneg_left
        (activated_hardStep_addBoundary_W_le I r a X ω) (p.nonneg ω)
    _ = (1 - x) / ((Fintype.card V : ℝ) * (Fintype.card C : ℝ)) := by
      have h := expectReal_product_coordinate
        (fun _ : (addBoundary I r a).Constraint => bernoulliLaw (1 - x) ht)
        (freshBoundaryConstraint I r a)
        (fun b : Bool => if b = true then
          1 / ((Fintype.card V : ℝ) * (Fintype.card C : ℝ)) else 0)
      simpa only [commonCoinLaw, bernoulliLaw, sub_sub_cancel, div_eq_mul_inv, mul_inv_rev, one_mul,
          mul_ite, mul_zero, expectReal, Fintype.univ_bool, ite_mul, Finset.sum_ite_eq',
          Finset.mem_insert, Finset.mem_singleton, Bool.true_eq_false, or_false, ↓reduceIte,
          p] using h

/-- The same concrete boundary sensitivity in the child-to-middle direction. -/
theorem softCVKernel_addBoundary_W_le_reverse [Nonempty V] [Nonempty C]
    (I : PinningData V C) (r : V) (a : C) (X : V → C)
    (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    W ham (softCVKernel (addBoundary I r a) x hx0 hx1 X)
      (softCVKernel I x hx0 hx1 X) ≤
        (1 - x) / ((Fintype.card V : ℝ) * (Fintype.card C : ℝ)) := by
  rw [W_ham_comm]
  exact softCVKernel_addBoundary_W_le I r a X x hx0 hx1

local instance (priority := 2000) cVBoundaryDecidableEq (α : Type*) : DecidableEq α := Classical.decEq α

/-- Adding the same pinned colour at every vertex of a finite set changes
each actual soft row by at most one single-occurrence budget per vertex. -/
theorem softCVKernel_addBoundarySet_W_le [Nonempty V] [Nonempty C]
    (I : PinningData V C) (S : Finset V) (a : C) (X : V → C)
    (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    W ham (softCVKernel (addBoundarySet I S a) x hx0 hx1 X)
      (softCVKernel I x hx0 hx1 X) ≤
        (1 - x) * S.card / ((Fintype.card V : ℝ) * Fintype.card C) := by
  induction S using Finset.induction_on with
  | empty => simp only [addBoundarySet_empty, W_self ham_nonneg ham_self, Finset.card_empty,
      CharP.cast_eq_zero, mul_zero, zero_div, Std.le_refl]
  | @insert u S hu ih =>
    rw [addBoundarySet_insert I S u a hu]
    calc
      _ ≤ W ham
          (softCVKernel (addBoundary (addBoundarySet I S a) u a) x hx0 hx1 X)
          (softCVKernel (addBoundarySet I S a) x hx0 hx1 X) +
          W ham (softCVKernel (addBoundarySet I S a) x hx0 hx1 X)
            (softCVKernel I x hx0 hx1 X) :=
        W_triangle ham_nonneg ham_nonneg ham_nonneg ham_triangle _ _ _
      _ ≤ (1 - x) / ((Fintype.card V : ℝ) * Fintype.card C) +
          (1 - x) * S.card / ((Fintype.card V : ℝ) * Fintype.card C) :=
        add_le_add (softCVKernel_addBoundary_W_le_reverse
          (addBoundarySet I S a) u a X x hx0 hx1) ih
      _ = _ := by rw [Finset.card_insert_of_notMem hu, Nat.cast_add, Nat.cast_one]; ring

end
end ZeroFreeness.Appendix.CV

end

/-! ### Transplanted module `ZeroFreeness.Coupling.Foundations.TwoMetric` (`ZeroFreeness/Coupling/Foundations/TwoMetric.lean`) -/

section

/-!
# Comparing transport costs in two metrics

This file records the two-metric form of stationary comparison used when a
Markov kernel contracts a geometric metric `d'`, while the desired conclusion
is stated in a smaller metric `d`.
-/

namespace PottsCI

open Finset

variable {S : Type*} [Fintype S]

namespace FinDist

/-- If `d'` dominates the nonnegative multiple `lambda * d` pointwise, then
the corresponding optimal transport costs satisfy the same domination. -/
theorem mul_W_le_W_of_mul_le {d d' : S → S → ℝ} {mu nu : FinDist S}
    {lambda : ℝ} (hlambda : 0 ≤ lambda) (hd : ∀ x y, 0 ≤ d x y)
    (hdom : ∀ x y, lambda * d x y ≤ d' x y) :
    lambda * W d mu nu ≤ W d' mu nu := by
  apply le_W
  intro gamma
  calc
    lambda * W d mu nu ≤ lambda * gamma.cost d :=
      mul_le_mul_of_nonneg_left (W_le_cost hd gamma) hlambda
    _ ≤ gamma.cost d' := by
      unfold Coupling.cost
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro x _
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro y _
      calc
        lambda * (gamma.w x y * d x y) = gamma.w x y * (lambda * d x y) := by ring
        _ ≤ gamma.w x y * d' x y :=
          mul_le_mul_of_nonneg_left (hdom x y) (gamma.nonneg x y)

/-- Two-metric stationary comparison.  The kernel `P` contracts in `d'`, its
rowwise discrepancy from `Q` is at most `D` in `d'`, and `d'` dominates the
positive multiple `lambda * d`.  The stationary laws are therefore close in
the target metric `d`.

The strict assumption `0 < lambda` is essential for the final division. -/
theorem stationary_comparison_two_metric [DecidableEq S]
    {d d' : S → S → ℝ}
    (hd : ∀ x y, 0 ≤ d x y) (hd' : ∀ x y, 0 ≤ d' x y)
    (htri' : ∀ x y z, d' x z ≤ d' x y + d' y z)
    (P Q : S → FinDist S) (piP piQ : FinDist S)
    (hpiP : IsStationary P piP) (hpiQ : IsStationary Q piQ)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hcontr : ∀ alpha beta : FinDist S,
      W d' (alpha.bind P) (beta.bind P) ≤ c * W d' alpha beta)
    {D lambda : ℝ} (hlambda : 0 < lambda)
    (hdom : ∀ x y, lambda * d x y ≤ d' x y)
    (hD : ∀ x, W d' (P x) (Q x) ≤ D) :
    W d piP piQ ≤ D / (lambda * (1 - c)) := by
  have hmetric : lambda * W d piP piQ ≤ W d' piP piQ :=
    mul_W_le_W_of_mul_le hlambda.le hd hdom
  have hstationary : W d' piP piQ ≤ D / (1 - c) :=
    stationary_comparison hd' htri' P Q piP piQ hpiP hpiQ hc0 hc1 hcontr hD
  have hlambda_bound : lambda * W d piP piQ ≤ D / (1 - c) :=
    hmetric.trans hstationary
  have h1c : (0 : ℝ) < 1 - c := by linarith
  rw [le_div_iff₀ (mul_pos hlambda h1c)]
  apply (le_div_iff₀ h1c).mp at hlambda_bound
  linarith

end FinDist

end PottsCI

end

/-! ### Transplanted module `ZeroFreeness.Coupling.CV.SoftEndgame` (`ZeroFreeness/Coupling/CV/SoftEndgame.lean`) -/

section

/-! Actual common-coin averaging, weighted path coupling and two-metric
stationary comparison for the CV kernel. The adjacent estimate is isolated
here and discharged by the geometric-drift module in the final CI theorem. -/
namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.FinDist ZeroFreeness.Potts
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
variable {V C : Type*} [Fintype V] [Fintype C]
local instance cvSoftEndgameConfigDecEq : DecidableEq (V → C) := Classical.decEq _

def contractionFactor (V C : Type*) [Fintype V] [Fintype C] (Δ : ℕ) : ℝ :=
  1 - gap * Δ / ((Fintype.card V : ℝ) * Fintype.card C)

lemma contractionFactor_mem [Nonempty V] [Nonempty C] {Δ : ℕ} (hΔ : 0 < Δ)
    (hq : (1809 / 1000 : ℝ) * Δ ≤ Fintype.card C) :
    contractionFactor V C Δ ∈ Set.Ico (0 : ℝ) 1 := by
  have hn : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast Fintype.card_pos (α := V)
  have hd : (0 : ℝ) < Δ := Nat.cast_pos.mpr hΔ
  have hq0 : (0 : ℝ) < Fintype.card C := Nat.cast_pos.mpr Fintype.card_pos
  have hD : 0 < (Fintype.card V : ℝ) * Fintype.card C := by positivity
  have hDΔ : (Δ : ℝ) ≤ (Fintype.card V : ℝ) * Fintype.card C := by nlinarith
  have hg : 0 < gap ∧ gap ≤ 1 := by norm_num [gap]
  have hp : 0 < gap * Δ / ((Fintype.card V : ℝ) * Fintype.card C) :=
    div_pos (mul_pos hg.1 hd) hD
  have hp1 : gap * Δ / ((Fintype.card V : ℝ) * Fintype.card C) ≤ 1 := by
    apply (div_le_one hD).mpr
    exact (mul_le_of_le_one_left hd.le hg.2).trans hDΔ
  exact ⟨by dsimp [contractionFactor]; linarith, by dsimp [contractionFactor]; linarith⟩

lemma geometricMetric_nonneg (I : PinningData V C) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) {Δ : ℕ} (hΔ : 0 < Δ)
    (hd : ∀ v, I.graph.degree v ≤ Δ)
    (hq : (1809 / 1000 : ℝ) * Δ ≤ Fintype.card C) (X Y : V → C) :
    0 ≤ geometricMetric I x X Y :=
  (mul_nonneg (by norm_num [metricLower]) (ham_nonneg X Y)).trans
    (geometricMetric_comparison I hx hΔ hd hq X Y).1

lemma geometricMetric_triangle (I : PinningData V C) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) {Δ : ℕ} (hΔ : 0 < Δ)
    (hd : ∀ v, I.graph.degree v ≤ Δ)
    (hq : (1809 / 1000 : ℝ) * Δ ≤ Fintype.card C) (X Y Z : V → C) :
    geometricMetric I x X Z ≤ geometricMetric I x X Y + geometricMetric I x Y Z :=
  pathMetric_triangle _ (by norm_num [metricLower])
    (fun X Y h => (edgeLength_bounds I hx hΔ hd hq X Y h).1) X Y Z

lemma W_geometric_le_hamming (I : PinningData V C) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) {Δ : ℕ} (hΔ : 0 < Δ)
    (hd : ∀ v, I.graph.degree v ≤ Δ)
    (hq : (1809 / 1000 : ℝ) * Δ ≤ Fintype.card C) (μ ν : FinDist (V → C)) :
    W (geometricMetric I x) μ ν ≤ W ham μ ν := by
  apply le_W
  intro γ
  exact (W_le_cost (geometricMetric_nonneg I hx hΔ hd hq) γ).trans
    (cost_le_cost γ (fun X Y => (geometricMetric_comparison I hx hΔ hd hq X Y).2))

/-- The explicit completed hard couplings form a coupling of the two
actual soft rows after averaging the shared Bernoulli variables. -/
theorem soft_W_le_averagedCost [Nonempty V] [Nonempty C]
    (I : PinningData V C) (X Y : V → C) (v : V) (hroot : X v ≠ Y v)
    (hagree : ∀ w, w ≠ v → X w = Y w) (choice : AdjacentChoices I X Y v hroot hagree)
    (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1)
    (d : (V → C) → (V → C) → ℝ) (hd : ∀ X Y, 0 ≤ d X Y) :
    W d (softCVKernel I x hx0 hx1 X) (softCVKernel I x hx0 hx1 Y) ≤
      averagedCost I X Y v hroot hagree choice x ⟨hx0.le, hx1.le⟩ d := by
  rw [softCVKernel_eq_coin_mixture, softCVKernel_eq_coin_mixture]
  apply (W_bind_diag hd _ _ _).trans
  apply Finset.sum_le_sum
  intro ω _
  exact mul_le_mul_of_nonneg_left
    (W_le_cost hd (adjacentHardCoupling I X Y v hroot hagree choice ω))
    ((activityCoins I x ⟨hx0.le, hx1.le⟩).nonneg ω)

def AdjacentSoftContraction [Nonempty V] [Nonempty C]
    (I : PinningData V C) (Δ : ℕ) (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) : Prop :=
  ∀ X Y : V → C, hamCard X Y = 1 →
    W (geometricMetric I x) (softCVKernel I x hx0 hx1 X) (softCVKernel I x hx0 hx1 Y) ≤
      contractionFactor V C Δ * edgeLength I x X Y

theorem soft_rows_contract_of_adjacent [Nonempty V] [Nonempty C]
    (I : PinningData V C) {Δ : ℕ} (hΔ : 0 < Δ)
    (hd : ∀ v, I.graph.degree v ≤ Δ)
    (hq : (1809 / 1000 : ℝ) * Δ ≤ Fintype.card C)
    (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1)
    (hadj : AdjacentSoftContraction I Δ x hx0 hx1) (X Y : V → C) :
    W (geometricMetric I x) (softCVKernel I x hx0 hx1 X) (softCVKernel I x hx0 hx1 Y) ≤
      contractionFactor V C Δ * geometricMetric I x X Y :=
  pathMetric_W_contract _ (by norm_num [metricLower])
    (fun X Y h => (edgeLength_bounds I ⟨hx0.le, hx1.le⟩ hΔ hd hq X Y h).1)
    (contractionFactor_mem hΔ hq).1 _ hadj X Y

theorem soft_laws_contract_of_adjacent [Nonempty V] [Nonempty C]
    (I : PinningData V C) {Δ : ℕ} (hΔ : 0 < Δ)
    (hd : ∀ v, I.graph.degree v ≤ Δ)
    (hq : (1809 / 1000 : ℝ) * Δ ≤ Fintype.card C)
    (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1)
    (hadj : AdjacentSoftContraction I Δ x hx0 hx1) (μ ν : FinDist (V → C)) :
    W (geometricMetric I x) (μ.bind (softCVKernel I x hx0 hx1)) (ν.bind (softCVKernel I x hx0 hx1)) ≤
      contractionFactor V C Δ * W (geometricMetric I x) μ ν :=
  W_bind_contract (geometricMetric_nonneg I ⟨hx0.le, hx1.le⟩ hΔ hd hq)
    (geometricMetric_nonneg I ⟨hx0.le, hx1.le⟩ hΔ hd hq)
    (contractionFactor_mem hΔ hq).1 _
    (soft_rows_contract_of_adjacent I hΔ hd hq x hx0 hx1 hadj) μ ν

/-- Comparing one root child with the middle law costs at most
`(1-x)/(metricLower*gap)`; the state-space size and degree cancel. -/
theorem gibbs_comparison_of_adjacent [Nonempty V] [Nonempty C]
    (I J : PinningData V C) {Δ : ℕ} (hΔ : 0 < Δ)
    (hd : ∀ v, I.graph.degree v ≤ Δ)
    (hq : (1809 / 1000 : ℝ) * Δ ≤ Fintype.card C)
    (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1)
    (hadj : AdjacentSoftContraction I Δ x hx0 hx1)
    (hperturb : ∀ X, W ham (softCVKernel I x hx0 hx1 X) (softCVKernel J x hx0 hx1 X) ≤
      (1 - x) * Δ / ((Fintype.card V : ℝ) * Fintype.card C)) :
    W ham (I.gibbs x hx0.le (I.partition_pos_of_parameter_pos hx0))
      (J.gibbs x hx0.le (J.partition_pos_of_parameter_pos hx0)) ≤
      (1 - x) / (metricLower * gap) := by
  have hcomp := stationary_comparison_two_metric ham_nonneg
    (geometricMetric_nonneg I ⟨hx0.le, hx1.le⟩ hΔ hd hq)
    (geometricMetric_triangle I ⟨hx0.le, hx1.le⟩ hΔ hd hq)
    (softCVKernel I x hx0 hx1) (softCVKernel J x hx0 hx1)
    (I.gibbs x hx0.le (I.partition_pos_of_parameter_pos hx0))
    (J.gibbs x hx0.le (J.partition_pos_of_parameter_pos hx0))
    (softCVKernel_stationary I x hx0 hx1) (softCVKernel_stationary J x hx0 hx1)
    (contractionFactor_mem hΔ hq).1 (contractionFactor_mem hΔ hq).2
    (soft_laws_contract_of_adjacent I hΔ hd hq x hx0 hx1 hadj)
    (by norm_num [metricLower] : 0 < metricLower)
    (fun X Y => (geometricMetric_comparison I ⟨hx0.le, hx1.le⟩ hΔ hd hq X Y).1)
    (fun X => (W_geometric_le_hamming I ⟨hx0.le, hx1.le⟩ hΔ hd hq _ _).trans (hperturb X))
  apply hcomp.trans_eq
  have hd0 : (Δ : ℝ) ≠ 0 := (Nat.cast_pos.mpr hΔ).ne'
  have hn0 : (Fintype.card V : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  have hq0 : (Fintype.card C : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  dsimp [contractionFactor]
  simp only [sub_sub_cancel]
  field_simp [hd0, hn0, hq0]

end
end ZeroFreeness.Appendix.CV

end

/-! ### Transplanted module `ZeroFreeness.Coupling.CV.ComponentCharge` (`ZeroFreeness/Coupling/CV/ComponentCharge.lean`) -/

section

/-! Canonical graph-component charges for the CV profile. All capacity,
positivity, and profile hypotheses are derived from the graph and lists. -/
namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda PottsCI.FinDist RootComponentGeometry
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]

def canonicalOffRootCharge {FX FY : HardListInstance V C} {X Y : V → C}
    {v : V} {a b c : C} (h : RootLocalPair FX FY X Y v a b)
    (hca : c ≠ a) (hcb : c ≠ b) (u w : V) : ℝ :=
  (∑ S : RootPiece FX X v c, (S.val.card : ℝ) * componentResidual FX X v c u S) +
  (∑ S : RootPiece FY Y v c, (S.val.card : ℝ) * componentResidual FY Y v c w S) -
  ∑ i, CanonicalMatching.atIncidence (componentOf FX X v c) (oppositeComponentOf h hca hcb)
    (fun S => componentResidual FX X v c u S) (fun S => componentResidual FY Y v c w S) i

def canonicalColourCharge {FX FY : HardListInstance V C} {X Y : V → C}
    {v : V} {a b c : C} (h : RootLocalPair FX FY X Y v a b)
    (hca : c ≠ a) (hcb : c ≠ b) (u w : V) : ℝ :=
  if (rootNeighbours FX X v c).Nonempty then
    rootCharge FX X v c u + rootCharge FY Y v c w + canonicalOffRootCharge h hca hcb u w
  else -(if c ∈ FX.list v then 1 else 0)

lemma canonical_component_share_le (F : HardListInstance V C) (X : V → C) (v : V)
    (c : C) (u : V) (i : RootIncidence F X v c) :
    CanonicalMatching.share (componentOf F X v c)
      (fun S => componentResidual F X v c u S) i ≤ mass (componentOf F X v c i).val.card := by
  unfold CanonicalMatching.share
  split_ifs
  · exact componentResidual_le_mass F X v c u _
  · exact mass_nonneg _

lemma canonical_opposite_share_le {FX FY : HardListInstance V C} {X Y : V → C}
    {v : V} {a b c : C} (h : RootLocalPair FX FY X Y v a b)
    (hca : c ≠ a) (hcb : c ≠ b) (w : V) (i : RootIncidence FX X v c) :
    CanonicalMatching.share (oppositeComponentOf h hca hcb)
      (fun S => componentResidual FY Y v c w S) i ≤ mass (oppositeComponentOf h hca hcb i).val.card := by
  unfold CanonicalMatching.share
  split_ifs
  · exact componentResidual_le_mass FY Y v c w _
  · exact mass_nonneg _

/-- Every physical incidence costs at most 1.324, including repeated and
blocked components; the canonical sharing identity counts each component once. -/
theorem canonicalOffRootCharge_le {FX FY : HardListInstance V C} {X Y : V → C}
    {v : V} {a b c : C} (h : RootLocalPair FX FY X Y v a b)
    (hca : c ≠ a) (hcb : c ≠ b) (u w : V) :
    canonicalOffRootCharge h hca hcb u w ≤
      (1 + 81 / 250 : ℝ) * (rootNeighbours FX X v c).card := by
  unfold canonicalOffRootCharge
  rw [CanonicalMatching.charge_as_incidence_sum _ _ (componentOf_surjective FX X v c)
    (oppositeComponentOf_surjective h hca hcb)]
  calc
    _ ≤ ∑ _i : RootIncidence FX X v c, (1 + 81 / 250 : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      exact pair_charge_le _ _
        (Finset.card_pos.mpr (rootFamily_nonempty_component (componentOf FX X v c i).property))
        (Finset.card_pos.mpr (rootFamily_nonempty_component (oppositeComponentOf h hca hcb i).property))
        (canonical_component_share_le FX X v c u i) (canonical_opposite_share_le h hca hcb w i)
    _ = _ := by simp only [RootIncidence, Finset.univ_eq_attach, Finset.sum_const, Finset.card_attach, smul_add, nsmul_eq_mul, mul_comm, one_mul]; ring

lemma rootCharge_le (F : HardListInstance V C) (X : V → C) (v : V) (c : C)
    (u : V) (hu : u ∈ rootNeighbours F X v c) : rootCharge F X v c u ≤ 22 / 125 := by
  have hS : offRootComponent F X v (X v) c u ∈ rootFamily F X v c :=
    Finset.mem_image.mpr ⟨u, hu, rfl⟩
  have hpos : 1 ≤ (offRootComponent F X v (X v) c u).card :=
    Finset.card_pos.mpr (rootFamily_nonempty_component hS)
  have hposR : (1 : ℝ) ≤ (offRootComponent F X v (X v) c u).card := by exact_mod_cast hpos
  unfold rootCharge rootRate
  split_ifs
  · have hp := mass_nonneg (flipSet F.graph X v c).card
    have hb := sub_two_size_mass_le (flipSet F.graph X v c).card
    nlinarith
  · norm_num

theorem canonicalColourCharge_le_of_unavailable {FX FY : HardListInstance V C} {X Y : V → C}
    {v : V} {a b c : C} (h : RootLocalPair FX FY X Y v a b)
    (hca : c ≠ a) (hcb : c ≠ b) (u w : V) (hc : c ∉ FX.list v) :
    canonicalColourCharge h hca hcb u w ≤
      (1 + 81 / 250 : ℝ) * (rootNeighbours FX X v c).card := by
  have hcY : c ∉ FY.list v := fun hcY => hc ((h.root_list_regular_iff c hca hcb).mpr hcY)
  unfold canonicalColourCharge
  split_ifs
  · simpa only [rootCharge, rootRate_zero_of_unavailable FX X v c hc, mul_zero,
      rootRate_zero_of_unavailable FY Y v c hcY, add_zero, zero_add,
      ge_iff_le] using canonicalOffRootCharge_le h hca hcb u w
  · simp only [neg_zero, ge_iff_le]
    positivity

end
end ZeroFreeness.Appendix.CV

end

/-! ### Transplanted module `ZeroFreeness.Coupling.CV.Certificate` (`ZeroFreeness/Coupling/CV/Certificate.lean`) -/

section

/-! Kernel-checked finite certificate for the low-multiplicity CV record.
The 21 branch states encode exactly the allowed size/availability/feasibility
patterns, including the repeated-component marker and the zero-rate tail.
The numerical proof uses `decide`, not native evaluation or external certificates. -/
namespace ZeroFreeness.Appendix.CV

/-- The CV mass in integer units of one thousandth. -/
def scaledMass : ℕ → ℤ
  | 1 => 1000
  | 2 => 324
  | 3 => 154
  | 4 => 88
  | 5 => 44
  | 6 => 11
  | _ => 0

lemma scaledMass_eq (r : ℕ) : (scaledMass r : ℝ) = 1000 * mass r := by
  by_cases h : r ≤ 6
  · interval_cases r <;> norm_num [scaledMass, mass]
  · have hr : 7 ≤ r := by omega
    rw [mass_zero_of_seven_le r hr]
    match r with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 => omega
    | _ + 7 => simp only [scaledMass, Int.cast_zero, mul_zero]

abbrev Branch := Fin 21

def branchSize (b : Branch) : ℕ :=
  if b.val = 0 then 0 else if b.val ≤ 2 then 1 else 2 + (b.val - 3) / 3

def available (b : Branch) : Bool :=
  if b.val = 0 then false else if b.val ≤ 2 then b.val == 2 else (b.val - 3) % 3 != 0

def feasible (b : Branch) : Bool :=
  if b.val = 0 then false else if b.val ≤ 2 then b.val == 2 else (b.val - 3) % 3 == 2

def atomMass (b : Branch) : ℤ := if feasible b then scaledMass (branchSize b) else 0

def rootOK (b : Branch) : Bool := branchSize b == 0 || feasible b

def safe11 (a b : Branch) : ℕ :=
  if branchSize a == 1 && branchSize b == 1 && available a && available b then 1 else 0

def safe12 (a b : Branch) : ℕ :=
  if ((branchSize a == 1 && branchSize b == 2) ||
      (branchSize a == 2 && branchSize b == 1)) && available a && available b then 1 else 0

set_option maxRecDepth 100000 in
/-- Every allowed truncated size/availability/feasibility record is encoded. -/
lemma branch_encoding_complete (s : Fin 8) (a f : Bool)
    (hf : f = true → a = true)
    (hzero : s.val = 0 → a = false ∧ f = false)
    (hone : s.val = 1 → f = a) :
    ∃ b : Branch, branchSize b = s.val ∧ available b = a ∧ feasible b = f := by
  revert s a f hf hzero hone
  decide +kernel

lemma safe_count_budget (a b : Branch) : safe11 a b + safe12 a b ≤ 1 := by
  revert a b; decide

def oneCharge (a b : Branch) : ℤ :=
  let ar := atomMass a - if feasible a then scaledMass (1 + branchSize a) else 0
  let br := atomMass b - if feasible b then scaledMass (1 + branchSize b) else 0
  branchSize a * ar + branchSize b * br - min ar br

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- All 400 positive one-incidence records at the balancing point. -/
theorem one_certificate (a b : Branch) (ha : branchSize a > 0) (hb : branchSize b > 0) :
    oneCharge a b + 132 * (safe11 a b : ℤ) - 38 * (safe12 a b : ℤ) ≤ 808 := by
  revert a b ha hb
  decide +kernel

/-- A largest-component choice is synchronized whenever maxima intersect. -/
def permitted (a₀ a₁ b₀ b₁ : Branch) (i j : Bool) : Bool :=
  let amax := if i then branchSize a₀ ≤ branchSize a₁ else branchSize a₁ ≤ branchSize a₀
  let bmax := if j then branchSize b₀ ≤ branchSize b₁ else branchSize b₁ ≤ branchSize b₀
  let common := (branchSize a₁ ≤ branchSize a₀ && branchSize b₁ ≤ branchSize b₀) ||
    (branchSize a₀ ≤ branchSize a₁ && branchSize b₀ ≤ branchSize b₁)
  amax && bmax && (!common || i == j)

structure Family where
  rootCost : ℤ
  residual₀ : ℤ
  residual₁ : ℤ

def family (a₀ a₁ : Branch) (i : Bool) : Family :=
  let r := 1 + branchSize a₀ + branchSize a₁
  let p := if rootOK a₀ && rootOK a₁ then scaledMass r else 0
  { rootCost := (if i then branchSize a₀ else branchSize a₁) * p
    residual₀ := atomMass a₀ - if i then 0 else p
    residual₁ := atomMass a₁ - if i then p else 0 }

def twoCharge (a₀ a₁ b₀ b₁ : Branch) (i j : Bool) : ℤ :=
  let a := family a₀ a₁ i
  let b := family b₀ b₁ j
  a.rootCost + b.rootCost + branchSize a₀ * a.residual₀ + branchSize a₁ * a.residual₁ +
    branchSize b₀ * b.residual₀ + branchSize b₁ * b.residual₁ -
    min a.residual₀ b.residual₀ - min a.residual₁ b.residual₁

/-- Safety class of a branch: `1` for an available singleton, `2` for an
available pair, `0` otherwise. The safe-count corrections only see these classes. -/
def safeClass (b : Branch) : ℕ :=
  if available b then (if branchSize b = 1 then 1 else if branchSize b = 2 then 2 else 0) else 0

def safeClass11 (x y : ℕ) : ℕ := if x = 1 ∧ y = 1 then 1 else 0

def safeClass12 (x y : ℕ) : ℕ := if (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1) then 1 else 0

lemma safeClass_lt (b : Branch) : safeClass b < 3 := by
  revert b
  decide

set_option maxRecDepth 100000 in
lemma safe_eq_safeClass (a b : Branch) :
    safe11 a b = safeClass11 (safeClass a) (safeClass b) ∧
      safe12 a b = safeClass12 (safeClass a) (safeClass b) := by
  revert a b
  decide +kernel

/-- The safe-count correction of a two-incidence record, from the safety classes
`(s, t)` of the first side and `(s', t')` of the second side. -/
def safeCorrection (s t s' t' : ℕ) : ℤ :=
  132 * ((safeClass11 s s' + safeClass11 t t' : ℕ) : ℤ) -
    38 * ((safeClass12 s s' + safeClass12 t t' : ℕ) : ℤ)

/-- Everything the two-incidence certificate needs to know about one side
`(a₀, a₁, i)`: its total size charge, its two residual masses, the safety
classes of its two branches, the size comparisons and the chosen maximum. -/
structure SideRecord where
  charge : ℤ
  res₀ : ℤ
  res₁ : ℤ
  safe₀ : ℕ
  safe₁ : ℕ
  ge : Bool
  le : Bool
  pick : Bool

def sideRecord (a₀ a₁ : Branch) (i : Bool) : SideRecord :=
  let f := family a₀ a₁ i
  { charge := f.rootCost + branchSize a₀ * f.residual₀ + branchSize a₁ * f.residual₁
    res₀ := f.residual₀
    res₁ := f.residual₁
    safe₀ := safeClass a₀
    safe₁ := safeClass a₁
    ge := decide (branchSize a₁ ≤ branchSize a₀)
    le := decide (branchSize a₀ ≤ branchSize a₁)
    pick := i }

/-- The chosen component is a largest one. -/
def SideRecord.maxOK (A : SideRecord) : Bool := if A.pick then A.le else A.ge

/-- `permitted`, as a function of the size comparisons and picks of the two sides. -/
def permittedKey (g l p g' l' p' : Bool) : Bool :=
  (if p then l else g) && (if p' then l' else g') && (!((g && g') || (l && l')) || p == p')

def SideRecord.permitted (A B : SideRecord) : Bool :=
  permittedKey A.ge A.le A.pick B.ge B.le B.pick

/-- The corrected two-incidence charge, read off the two side records. -/
def SideRecord.value (A B : SideRecord) : ℤ :=
  A.charge + B.charge - min A.res₀ B.res₀ - min A.res₁ B.res₁ +
    safeCorrection A.safe₀ A.safe₁ B.safe₀ B.safe₁

lemma permitted_eq_sideRecord (a₀ a₁ b₀ b₁ : Branch) (i j : Bool) :
    permitted a₀ a₁ b₀ b₁ i j = (sideRecord a₀ a₁ i).permitted (sideRecord b₀ b₁ j) := by
  cases i <;> cases j <;> rfl

/-- Upper bounds, over all side records with the key `(ge, le, pick, safe₀, safe₁)`, for
`charge - res₀ - res₁`, `charge - res₀`, `charge - res₁` and `charge` (keys that never
occur get `-10000`). -/
def sideBound : Bool → Bool → Bool → ℕ → ℕ → ℤ × ℤ × ℤ × ℤ
  | false, true, true, 0, 0 => (572, 660, 726, 814)
  | false, true, true, 0, 1 => (0, 676, 0, 676)
  | false, true, true, 0, 2 => (324, 648, 324, 648)
  | false, true, true, 1, 0 => (264, 374, 1264, 1374)
  | false, true, true, 1, 2 => (324, 560, 1324, 1560)
  | false, true, true, 2, 0 => (632, 775, 956, 1099)
  | true, false, false, 0, 0 => (572, 726, 660, 814)
  | true, false, false, 0, 1 => (264, 1264, 374, 1374)
  | true, false, false, 0, 2 => (632, 956, 775, 1099)
  | true, false, false, 1, 0 => (0, 0, 676, 676)
  | true, false, false, 2, 0 => (324, 324, 648, 648)
  | true, false, false, 2, 1 => (324, 1324, 560, 1560)
  | true, true, false, 0, 0 => (616, 770, 770, 924)
  | true, true, false, 0, 1 => (0, 1000, 0, 1000)
  | true, true, false, 0, 2 => (324, 648, 324, 648)
  | true, true, false, 1, 0 => (0, 0, 1000, 1000)
  | true, true, false, 1, 1 => (154, 1154, 1000, 2000)
  | true, true, false, 2, 0 => (324, 324, 648, 648)
  | true, true, false, 2, 2 => (692, 1016, 972, 1296)
  | true, true, true, 0, 0 => (616, 770, 770, 924)
  | true, true, true, 0, 1 => (0, 1000, 0, 1000)
  | true, true, true, 0, 2 => (324, 648, 324, 648)
  | true, true, true, 1, 0 => (0, 0, 1000, 1000)
  | true, true, true, 1, 1 => (154, 1000, 1154, 2000)
  | true, true, true, 2, 0 => (324, 324, 648, 648)
  | true, true, true, 2, 2 => (692, 972, 1016, 1296)
  | _, _, _, _, _ => (-10000, -10000, -10000, -10000)

/-- The four linear forms of a side record lie below the bounds of its key. -/
def SideRecord.boundedB (R : SideRecord) : Bool :=
  decide (R.charge - R.res₀ - R.res₁ ≤ (sideBound R.ge R.le R.pick R.safe₀ R.safe₁).1) &&
    decide (R.charge - R.res₀ ≤ (sideBound R.ge R.le R.pick R.safe₀ R.safe₁).2.1) &&
    decide (R.charge - R.res₁ ≤ (sideBound R.ge R.le R.pick R.safe₀ R.safe₁).2.2.1) &&
    decide (R.charge ≤ (sideBound R.ge R.le R.pick R.safe₀ R.safe₁).2.2.2)

/-- The four sums of key bounds that control a pair of side records. -/
def pairOKKey (g l p : Bool) (s t : ℕ) (g' l' p' : Bool) (s' t' : ℕ) : Bool :=
  decide ((sideBound g l p s t).1 + (sideBound g' l' p' s' t').2.2.2 +
      safeCorrection s t s' t' ≤ 2616) &&
    decide ((sideBound g l p s t).2.1 + (sideBound g' l' p' s' t').2.2.1 +
      safeCorrection s t s' t' ≤ 2616) &&
    decide ((sideBound g l p s t).2.2.1 + (sideBound g' l' p' s' t').2.1 +
      safeCorrection s t s' t' ≤ 2616) &&
    decide ((sideBound g l p s t).2.2.2 + (sideBound g' l' p' s' t').1 +
      safeCorrection s t s' t' ≤ 2616)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Every nonempty side with a largest pick is bounded by its key
(21^2 * 2 cases, checked by Lean's kernel). -/
lemma sideRecord_bounded (a₀ a₁ : Branch) (i : Bool) (h0 : 0 < branchSize a₀ + branchSize a₁)
    (hmax : (sideRecord a₀ a₁ i).maxOK = true) : (sideRecord a₀ a₁ i).boundedB = true := by
  revert a₀ a₁ i
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- All permitted pairs of keys (checked by Lean's kernel). -/
lemma sideKey_pairs : ∀ g l p g' l' p' : Bool, permittedKey g l p g' l' p' = true →
    ∀ s < 3, ∀ t < 3, ∀ s' < 3, ∀ t' < 3, pairOKKey g l p s t g' l' p' s' t' = true := by
  decide +kernel

/-- The corrected charge is the largest of the four sums
`(K - r₀ - r₁) + K'`, `(K - r₀) + (K' - r₁')`, `(K - r₁) + (K' - r₀')`, `K + (K' - r₀' - r₁')`
(plus the safe-count correction), so the key bounds control it. -/
lemma SideRecord.value_le_of_bounds (A B : SideRecord) (hA : A.boundedB = true)
    (hB : B.boundedB = true)
    (hk : pairOKKey A.ge A.le A.pick A.safe₀ A.safe₁ B.ge B.le B.pick B.safe₀ B.safe₁ = true) :
    A.value B ≤ 2616 := by
  simp only [pairOKKey, Bool.and_eq_true, decide_eq_true_eq] at hk
  simp only [SideRecord.boundedB, Bool.and_eq_true, decide_eq_true_eq] at hA hB
  unfold SideRecord.value
  omega

/-- All 193600 nonempty two-incidence records, including every permitted tie.
The kernel checks the 882 sides against the bounds of their keys and all
permitted pairs of keys; no native evaluator is trusted. -/
theorem two_certificate (a₀ a₁ b₀ b₁ : Branch) (i j : Bool)
    (ha : 0 < branchSize a₀ + branchSize a₁)
    (hb : 0 < branchSize b₀ + branchSize b₁)
    (hp : permitted a₀ a₁ b₀ b₁ i j = true) :
    twoCharge a₀ a₁ b₀ b₁ i j +
      132 * ((safe11 a₀ b₀ + safe11 a₁ b₁ : ℕ) : ℤ) -
      38 * ((safe12 a₀ b₀ + safe12 a₁ b₁ : ℕ) : ℤ) ≤ 2616 := by
  rw [permitted_eq_sideRecord] at hp
  have hp' := hp
  simp only [SideRecord.permitted, permittedKey, Bool.and_eq_true] at hp'
  have hk := sideKey_pairs (sideRecord a₀ a₁ i).ge (sideRecord a₀ a₁ i).le
    (sideRecord a₀ a₁ i).pick (sideRecord b₀ b₁ j).ge (sideRecord b₀ b₁ j).le
    (sideRecord b₀ b₁ j).pick hp _ (safeClass_lt a₀) _ (safeClass_lt a₁)
    _ (safeClass_lt b₀) _ (safeClass_lt b₁)
  have h := SideRecord.value_le_of_bounds _ _ (sideRecord_bounded a₀ a₁ i ha hp'.1.1)
    (sideRecord_bounded b₀ b₁ j hb hp'.1.2) hk
  obtain ⟨h11a, h12a⟩ := safe_eq_safeClass a₀ b₀
  obtain ⟨h11b, h12b⟩ := safe_eq_safeClass a₁ b₁
  rw [h11a, h12a, h11b, h12b]
  simp only [SideRecord.value, safeCorrection, sideRecord] at h
  simp only [twoCharge]
  linarith

noncomputable section
/-- Appendix finite estimate for all real coefficient pairs (hence the stated box). -/
theorem one_corrected (a b : Branch) (ha : branchSize a > 0) (hb : branchSize b > 0)
    (gain loss : ℝ) :
    (oneCharge a b : ℝ) / 1000 + loss * safe11 a b - gain * safe12 a b ≤
      -1 + low gain loss := by
  have hc : (oneCharge a b : ℝ) + 132 * safe11 a b - 38 * safe12 a b ≤ 808 := by
    exact_mod_cast one_certificate a b ha hb
  have hm := balancing_domination ((oneCharge a b : ℝ) / 1000) gain loss 1
    (safe11 a b) (safe12 a b) (safe_count_budget a b)
  norm_num at hm
  linarith

theorem two_corrected (a₀ a₁ b₀ b₁ : Branch) (i j : Bool)
    (ha : 0 < branchSize a₀ + branchSize a₁)
    (hb : 0 < branchSize b₀ + branchSize b₁)
    (hp : permitted a₀ a₁ b₀ b₁ i j = true) (gain loss : ℝ) :
    (twoCharge a₀ a₁ b₀ b₁ i j : ℝ) / 1000 +
      loss * (safe11 a₀ b₀ + safe11 a₁ b₁) -
      gain * (safe12 a₀ b₀ + safe12 a₁ b₁) ≤ -1 + 2 * low gain loss := by
  have hc : (twoCharge a₀ a₁ b₀ b₁ i j : ℝ) +
      132 * (safe11 a₀ b₀ + safe11 a₁ b₁) -
      38 * (safe12 a₀ b₀ + safe12 a₁ b₁) ≤ 2616 := by
    exact_mod_cast two_certificate a₀ a₁ b₀ b₁ i j ha hb hp
  have hm := balancing_domination ((twoCharge a₀ a₁ b₀ b₁ i j : ℝ) / 1000) gain loss 2
    (safe11 a₀ b₀ + safe11 a₁ b₁) (safe12 a₀ b₀ + safe12 a₁ b₁)
    (by have := safe_count_budget a₀ b₀; have := safe_count_budget a₁ b₁; omega)
  push_cast at hm
  norm_num at hm
  linarith

end
end ZeroFreeness.Appendix.CV

end

/-! ### Transplanted module `ZeroFreeness.Coupling.CV.Record` (`ZeroFreeness/Coupling/CV/Record.lean`) -/

section

/-! Identification of the integer certificate with the appendix's real CV
record formula, including root masses and global residuals. -/
namespace ZeroFreeness.Appendix.CV
noncomputable section

def realAtom (b : Branch) : ℝ := if feasible b then mass (branchSize b) else 0

def oneResidual (b : Branch) : ℝ :=
  realAtom b - if feasible b then mass (1 + branchSize b) else 0

/-- The one-incidence formula in unscaled transition-mass units. -/
def recordOne (a b : Branch) : ℝ :=
  branchSize a * oneResidual a + branchSize b * oneResidual b - min (oneResidual a) (oneResidual b)

lemma realAtom_scaled (b : Branch) : (atomMass b : ℝ) = 1000 * realAtom b := by
  unfold atomMass realAtom
  split <;> simp only [scaledMass_eq, Int.cast_zero, mul_zero]

lemma oneResidual_scaled (b : Branch) :
    (atomMass b : ℝ) - (if feasible b then (scaledMass (1 + branchSize b) : ℝ) else 0) =
      1000 * oneResidual b := by
  unfold oneResidual
  rw [realAtom_scaled]
  split <;> simp only [scaledMass_eq, mul_sub, sub_zero]

lemma one_record_scaled (a b : Branch) : (oneCharge a b : ℝ) = 1000 * recordOne a b := by
  unfold oneCharge recordOne
  push_cast
  rw [oneResidual_scaled, oneResidual_scaled]
  rw [← mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1000)]
  ring

structure RealFamily where
  rootCost : ℝ
  residual₀ : ℝ
  residual₁ : ℝ

def realFamily (a₀ a₁ : Branch) (i : Bool) : RealFamily :=
  let r := 1 + branchSize a₀ + branchSize a₁
  let p := if rootOK a₀ && rootOK a₁ then mass r else 0
  { rootCost := (if i then branchSize a₀ else branchSize a₁) * p
    residual₀ := realAtom a₀ - if i then 0 else p
    residual₁ := realAtom a₁ - if i then p else 0 }

lemma family_scaled (a₀ a₁ : Branch) (i : Bool) :
    ((family a₀ a₁ i).rootCost : ℝ) = 1000 * (realFamily a₀ a₁ i).rootCost ∧
    ((family a₀ a₁ i).residual₀ : ℝ) = 1000 * (realFamily a₀ a₁ i).residual₀ ∧
    ((family a₀ a₁ i).residual₁ : ℝ) = 1000 * (realFamily a₀ a₁ i).residual₁ := by
  cases i <;> by_cases h : (rootOK a₀ && rootOK a₁) = true <;>
    simp only [family, Bool.false_eq_true, ↓reduceIte, h, sub_zero, Int.cast_mul, Int.cast_natCast, scaledMass_eq, realFamily, Int.cast_sub, realAtom_scaled, and_true, mul_zero, Int.cast_zero, and_self, true_and] <;> ring_nf <;> simp only [and_self]

/-- The exact real root/off-root and residual-match charge in equation cv-charge. -/
def recordTwo (a₀ a₁ b₀ b₁ : Branch) (i j : Bool) : ℝ :=
  let a := realFamily a₀ a₁ i
  let b := realFamily b₀ b₁ j
  a.rootCost + b.rootCost + branchSize a₀ * a.residual₀ + branchSize a₁ * a.residual₁ +
    branchSize b₀ * b.residual₀ + branchSize b₁ * b.residual₁ -
    min a.residual₀ b.residual₀ - min a.residual₁ b.residual₁

lemma two_record_scaled (a₀ a₁ b₀ b₁ : Branch) (i j : Bool) :
    (twoCharge a₀ a₁ b₀ b₁ i j : ℝ) = 1000 * recordTwo a₀ a₁ b₀ b₁ i j := by
  obtain ⟨ha, ha₀, ha₁⟩ := family_scaled a₀ a₁ i
  obtain ⟨hb, hb₀, hb₁⟩ := family_scaled b₀ b₁ j
  unfold twoCharge recordTwo
  push_cast
  rw [ha, hb, ha₀, ha₁, hb₀, hb₁]
  rw [← mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1000),
    ← mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1000)]
  ring

/-- The low-multiplicity inequality for the actual unscaled one-index formula. -/
theorem recordOne_corrected (a b : Branch) (ha : 0 < branchSize a) (hb : 0 < branchSize b)
    (gain loss : ℝ) : recordOne a b + loss * safe11 a b - gain * safe12 a b ≤
      -1 + low gain loss := by
  have h := one_corrected a b ha hb gain loss
  rw [one_record_scaled] at h
  linarith

/-- The low-multiplicity inequality for the actual unscaled two-index formula,
with no gain/loss assumptions and every permitted maximum-component tie. -/
theorem recordTwo_corrected (a₀ a₁ b₀ b₁ : Branch) (i j : Bool)
    (ha : 0 < branchSize a₀ + branchSize a₁)
    (hb : 0 < branchSize b₀ + branchSize b₁)
    (hp : permitted a₀ a₁ b₀ b₁ i j = true) (gain loss : ℝ) :
    recordTwo a₀ a₁ b₀ b₁ i j +
      loss * (safe11 a₀ b₀ + safe11 a₁ b₁) -
      gain * (safe12 a₀ b₀ + safe12 a₁ b₁) ≤ -1 + 2 * low gain loss := by
  have h := two_corrected a₀ a₁ b₀ b₁ i j ha hb hp gain loss
  rw [two_record_scaled] at h
  linarith

end
end ZeroFreeness.Appendix.CV

end

/-! ### Transplanted module `ZeroFreeness.Coupling.CV.Truncation` (`ZeroFreeness/Coupling/CV/Truncation.lean`) -/

section

/-! The unbounded-to-finite reduction of CV record charges. Zero-rate branches
retain their size-charge and residual matching data after capping at seven. -/
namespace ZeroFreeness.Appendix.CV
noncomputable section

lemma mass_cap (r : ℕ) : mass (min r 7) = mass r := by
  by_cases hr : r ≤ 7
  · rw [Nat.min_eq_left hr]
  · rw [Nat.min_eq_right (by omega), mass_zero_of_seven_le r (by omega)]
    norm_num [mass]

/-- A whole family record includes costs as well as residual rates; preserving
only transition masses would not by itself preserve the coupling charge. -/
structure UnboundedFamily where
  rootCost : ℝ
  residual₀ : ℝ
  residual₁ : ℝ
  cost₀ : ℝ
  cost₁ : ℝ

def unboundedFamily (r s : ℕ) (f g i : Bool) : UnboundedFamily :=
  let p := if (r == 0 || f) && (s == 0 || g) then mass (1 + r + s) else 0
  let u := (if f then mass r else 0) - if i then 0 else p
  let w := (if g then mass s else 0) - if i then p else 0
  { rootCost := (if i then r else s) * p
    residual₀ := u
    residual₁ := w
    cost₀ := r * u
    cost₁ := s * w }

/-- For any root-match index, capping at seven preserves the entire family. -/
theorem unboundedFamily_cap (r s : ℕ) (f g i : Bool) :
    unboundedFamily (min r 7) (min s 7) f g i = unboundedFamily r s f g i := by
  by_cases hr : r ≤ 7 <;> by_cases hs : s ≤ 7
  · rw [Nat.min_eq_left hr, Nat.min_eq_left hs]
  · have hs7 : 7 ≤ s := by omega
    have hp : mass (1 + r + s) = 0 := mass_zero_of_seven_le _ (by omega)
    have hp' : mass (1 + r + 7) = 0 := mass_zero_of_seven_le _ (by omega)
    simp only [Nat.min_eq_left hr, Nat.min_eq_right hs7, unboundedFamily,
      hp, hp', mass_zero_of_seven_le s hs7, show mass 7 = 0 from rfl]
    simp only [Nat.cast_ite, Nat.cast_ofNat, Nat.reduceBEq, Bool.false_or, Bool.and_eq_true,
        Bool.or_eq_true, beq_iff_eq, ite_self, mul_zero, sub_zero, sub_self, mul_ite]
  · have hr7 : 7 ≤ r := by omega
    have hp : mass (1 + r + s) = 0 := mass_zero_of_seven_le _ (by omega)
    have hp' : mass (1 + 7 + s) = 0 := mass_zero_of_seven_le _ (by omega)
    simp only [Nat.min_eq_right hr7, Nat.min_eq_left hs, unboundedFamily,
      hp, hp', mass_zero_of_seven_le r hr7, show mass 7 = 0 from rfl]
    simp only [Nat.cast_ite, Nat.cast_ofNat, Nat.reduceBEq, Bool.false_or, Bool.and_eq_true,
        Bool.or_eq_true, beq_iff_eq, ite_self, mul_zero, sub_self, sub_zero, mul_ite]
  · have hr7 : 7 ≤ r := by omega
    have hs7 : 7 ≤ s := by omega
    have hp : mass (1 + r + s) = 0 := mass_zero_of_seven_le _ (by omega)
    simp only [Nat.min_eq_right hr7, Nat.min_eq_right hs7, unboundedFamily,
      hp, mass_zero_of_seven_le r hr7, mass_zero_of_seven_le s hs7,
      show mass 7 = 0 from rfl, show mass (1 + 7 + 7) = 0 from rfl]
    simp only [ite_self, Nat.cast_ofNat, Nat.reduceBEq, Bool.false_or, Bool.and_eq_true, mul_zero,
        sub_self, Nat.cast_ite, Bool.or_eq_true, beq_iff_eq]

end
end ZeroFreeness.Appendix.CV

end

/-! ### Transplanted module `ZeroFreeness.Coupling.CV.BranchEncoding` (`ZeroFreeness/Coupling/CV/BranchEncoding.lean`) -/

section

/-! The 21-state certificate alphabet encodes actual list-feasible graph
components. Availability and feasibility flags are obtained from the lists,
including the forced equality for singleton components. -/
namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda PottsCI.FinDist RootComponentGeometry
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]

lemma offRoot_flip_at_incidence (F : HardListInstance V C) (X : V → C) (v : V) (c : C)
    (hc : c ≠ X v) (u : V) (hu : u ∈ rootNeighbours F X v c) :
    flipConfiguration X (offRootComponent F X v (X v) c u) (X v) c u = X v := by
  rw [flipConfiguration_of_mem (self_mem_offRootComponent F X v u (X v) c),
    (mem_rootNeighbours.mp hu).2, if_neg hc]

lemma component_encoding_exists (F : HardListInstance V C) (X : V → C) (v : V) (c : C)
    (hc : c ≠ X v) (u : V) (hu : u ∈ rootNeighbours F X v c) :
    ∃ b : Branch,
      branchSize b = min (offRootComponent F X v (X v) c u).card 7 ∧
      available b = decide (X v ∈ F.list u) ∧
      feasible b = decide (flipAllowed F (offRootComponent F X v (X v) c u)
        (flipConfiguration X (offRootComponent F X v (X v) c u) (X v) c)) := by
  let S := offRootComponent F X v (X v) c u
  have huS : u ∈ S := self_mem_offRootComponent F X v u (X v) c
  have hpos : 0 < S.card := Finset.card_pos.mpr ⟨u, huS⟩
  have hat : flipConfiguration X S (X v) c u = X v := offRoot_flip_at_incidence F X v c hc u hu
  apply branch_encoding_complete ⟨min S.card 7, by omega⟩
  · simp only [decide_eq_true_eq]
    intro hf
    have hf' := hf u huS
    change flipConfiguration X S (X v) c u ∈ F.list u at hf'
    rwa [hat] at hf'
  · intro hz
    dsimp only at hz
    omega
  · intro hone
    have hcard : S.card ≤ 1 := by dsimp only at hone; omega
    apply Bool.decide_congr
    constructor
    · intro hf
      have hf' := hf u huS
      change flipConfiguration X S (X v) c u ∈ F.list u at hf'
      rwa [hat] at hf'
    · intro ha w hw
      have hwu := Finset.card_le_one.mp hcard w hw u huS
      subst w
      change flipConfiguration X S (X v) c u ∈ F.list u
      rwa [hat]

/-- The branch record of an actual nonempty off-root component. -/
def componentBranch (F : HardListInstance V C) (X : V → C) (v : V) (c : C)
    (hc : c ≠ X v) (u : V) (hu : u ∈ rootNeighbours F X v c) : Branch :=
  Classical.choose (component_encoding_exists F X v c hc u hu)

lemma componentBranch_spec (F : HardListInstance V C) (X : V → C) (v : V) (c : C)
    (hc : c ≠ X v) (u : V) (hu : u ∈ rootNeighbours F X v c) :
    branchSize (componentBranch F X v c hc u hu) = min (offRootComponent F X v (X v) c u).card 7 ∧
      available (componentBranch F X v c hc u hu) = decide (X v ∈ F.list u) ∧
      feasible (componentBranch F X v c hc u hu) = decide
        (flipAllowed F (offRootComponent F X v (X v) c u)
          (flipConfiguration X (offRootComponent F X v (X v) c u) (X v) c)) :=
  Classical.choose_spec (component_encoding_exists F X v c hc u hu)

lemma componentBranch_pos (F : HardListInstance V C) (X : V → C) (v : V) (c : C)
    (hc : c ≠ X v) (u : V) (hu : u ∈ rootNeighbours F X v c) :
    0 < branchSize (componentBranch F X v c hc u hu) := by
  rw [(componentBranch_spec F X v c hc u hu).1]
  have hpos := Finset.card_pos.mpr ⟨u, self_mem_offRootComponent F X v u (X v) c⟩
  omega

lemma componentBranch_atom (F : HardListInstance V C) (X : V → C) (v : V) (c : C)
    (hc : c ≠ X v) (u : V) (hu : u ∈ rootNeighbours F X v c) :
    realAtom (componentBranch F X v c hc u hu) =
      pieceRate F X v c (offRootComponent F X v (X v) c u) := by
  obtain ⟨hs, _, hf⟩ := componentBranch_spec F X v c hc u hu
  simp only [realAtom, hs, hf, decide_eq_true_eq, mass_cap, pieceRate]

lemma mass_one_add_cap (r : ℕ) : mass (1 + min r 7) = mass (1 + r) := by
  by_cases hr : r ≤ 7
  · rw [Nat.min_eq_left hr]
  · rw [Nat.min_eq_right (by omega), mass_zero_of_seven_le (1 + r) (by omega)]
    norm_num [mass]

lemma componentBranch_oneResidual (F : HardListInstance V C) (X : V → C) (v : V) (c : C)
    (hc : c ≠ X v) (hav : c ∈ F.list v) (u : V) (hN : rootNeighbours F X v c = {u}) :
    oneResidual (componentBranch F X v c hc u (by simp only [hN, Finset.mem_singleton])) =
      componentResidual F X v c u (offRootComponent F X v (X v) c u) := by
  have hu : u ∈ rootNeighbours F X v c := by simp only [hN, Finset.mem_singleton]
  obtain ⟨hs, _, hf⟩ := componentBranch_spec F X v c hc u hu
  have hroot : flipAllowed F (flipSet F.graph X v c)
      (flipConfiguration X (flipSet F.graph X v c) (X v) c) ↔
      flipAllowed F (offRootComponent F X v (X v) c u)
        (flipConfiguration X (offRootComponent F X v (X v) c u) (X v) c) := by
    rw [root_flipAllowed_iff F X v c hc]
    simp only [hav, rootFamily, hN, Finset.image_singleton, Finset.mem_singleton, forall_eq,
        true_and]
  unfold oneResidual componentResidual
  rw [if_pos rfl, componentBranch_atom]
  simp only [hf, decide_eq_true_eq, hs, mass_one_add_cap, rootRate, hroot,
    root_flipSet_card_single_neighbour F X v u c hc hN]

lemma componentBranch_oneResidual_cost (F : HardListInstance V C) (X : V → C) (v : V) (c : C)
    (hc : c ≠ X v) (hav : c ∈ F.list v) (u : V) (hN : rootNeighbours F X v c = {u}) :
    branchSize (componentBranch F X v c hc u (by simp only [hN, Finset.mem_singleton])) *
      oneResidual (componentBranch F X v c hc u (by simp only [hN, Finset.mem_singleton])) =
    (offRootComponent F X v (X v) c u).card *
      componentResidual F X v c u (offRootComponent F X v (X v) c u) := by
  rw [componentBranch_oneResidual F X v c hc hav u hN,
    (componentBranch_spec F X v c hc u (by simp only [hN, Finset.mem_singleton])).1]
  by_cases hr : (offRootComponent F X v (X v) c u).card ≤ 7
  · rw [Nat.min_eq_left hr]
  · have htail : 7 ≤ (offRootComponent F X v (X v) c u).card := by omega
    have hzero : componentResidual F X v c u (offRootComponent F X v (X v) c u) = 0 := by
      unfold componentResidual pieceRate rootRate
      rw [root_flipSet_card_single_neighbour F X v u c hc hN]
      simp only [mass_zero_of_seven_le _ htail, ite_self, ↓reduceIte,
          mass_zero_of_seven_le (1 + (offRootComponent F X v (X v) c u).card) (by omega), sub_self]
    simp only [Nat.cast_min, Nat.cast_ofNat, hzero, mul_zero]

end
end ZeroFreeness.Appendix.CV

end

/-! ### Transplanted module `ZeroFreeness.Coupling.CV.TwoFamily` (`ZeroFreeness/Coupling/CV/TwoFamily.lean`) -/

section

/-! Exact two-incidence family records from actual graph components. The
second occurrence of a repeated component is a zero marker. Truncation
preserves the root cost, both residuals, and both size-weighted costs. -/
namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda PottsCI.FinDist RootComponentGeometry
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]

def fullFamily (a₀ a₁ : Branch) (i : Bool) : UnboundedFamily :=
  { rootCost := (realFamily a₀ a₁ i).rootCost
    residual₀ := (realFamily a₀ a₁ i).residual₀
    residual₁ := (realFamily a₀ a₁ i).residual₁
    cost₀ := branchSize a₀ * (realFamily a₀ a₁ i).residual₀
    cost₁ := branchSize a₁ * (realFamily a₀ a₁ i).residual₁ }

lemma fullFamily_eq_unboundedFamily (a₀ a₁ : Branch) (i : Bool) :
    fullFamily a₀ a₁ i = unboundedFamily (branchSize a₀) (branchSize a₁)
      (feasible a₀) (feasible a₁) i := by
  rfl

def secondComponentBranch (F : HardListInstance V C) (X : V → C) (v : V) (c : C)
    (hc : c ≠ X v) (u w : V) (hw : w ∈ rootNeighbours F X v c) : Branch :=
  if offRootComponent F X v (X v) c u = offRootComponent F X v (X v) c w
  then 0 else componentBranch F X v c hc w hw

def componentFamily (F : HardListInstance V C) (X : V → C) (v : V) (c : C)
    (u w : V) (i : Bool) : UnboundedFamily :=
  let S := offRootComponent F X v (X v) c u
  let T := offRootComponent F X v (X v) c w
  unboundedFamily S.card (if S = T then 0 else T.card)
    (decide (flipAllowed F S (flipConfiguration X S (X v) c)))
    (if S = T then false else decide (flipAllowed F T (flipConfiguration X T (X v) c))) i

/-- The finite family retains all actual costs, even when a component is
larger than seven or meets both root neighbours. -/
theorem fullFamily_eq_componentFamily (F : HardListInstance V C) (X : V → C) (v : V) (c : C)
    (hc : c ≠ X v) (u w : V) (hu : u ∈ rootNeighbours F X v c)
    (hw : w ∈ rootNeighbours F X v c) (i : Bool) :
    fullFamily (componentBranch F X v c hc u hu) (secondComponentBranch F X v c hc u w hw) i =
      componentFamily F X v c u w i := by
  obtain ⟨hs, _, hf⟩ := componentBranch_spec F X v c hc u hu
  obtain ⟨ht, _, hg⟩ := componentBranch_spec F X v c hc w hw
  rw [fullFamily_eq_unboundedFamily]
  unfold secondComponentBranch componentFamily
  split_ifs with heq
  · simp only [hs, hf, heq, if_true, show branchSize (0 : Branch) = 0 from rfl,
      show feasible (0 : Branch) = false from rfl]
    simpa only [heq, zero_le, inf_of_le_left] using unboundedFamily_cap
      (offRootComponent F X v (X v) c u).card 0
      (decide (flipAllowed F (offRootComponent F X v (X v) c u)
        (flipConfiguration X (offRootComponent F X v (X v) c u) (X v) c))) false i
  · simp only [hs, ht, hf, hg, heq, if_false]
    exact unboundedFamily_cap _ _ _ _ _

/-- Root matching at the Boolean index has exactly this family record. The
only excluded choice is the second copy of one repeated component. -/
theorem componentFamily_eq_actual (F : HardListInstance V C) (X : V → C) (v : V) (c : C)
    (hc : c ≠ X v) (hav : c ∈ F.list v) (u w : V)
    (hN : rootNeighbours F X v c = {u, w}) (i : Bool)
    (hi : i = true → offRootComponent F X v (X v) c u ≠ offRootComponent F X v (X v) c w) :
    componentFamily F X v c u w i =
      { rootCost := rootCharge F X v c (if i then w else u)
        residual₀ := componentResidual F X v c (if i then w else u)
          (offRootComponent F X v (X v) c u)
        residual₁ := if offRootComponent F X v (X v) c u = offRootComponent F X v (X v) c w
          then 0 else componentResidual F X v c (if i then w else u)
            (offRootComponent F X v (X v) c w)
        cost₀ := (offRootComponent F X v (X v) c u).card *
          componentResidual F X v c (if i then w else u) (offRootComponent F X v (X v) c u)
        cost₁ := if offRootComponent F X v (X v) c u = offRootComponent F X v (X v) c w
          then 0 else (offRootComponent F X v (X v) c w).card *
            componentResidual F X v c (if i then w else u) (offRootComponent F X v (X v) c w) } := by
  let S := offRootComponent F X v (X v) c u
  let T := offRootComponent F X v (X v) c w
  have hSne : offRootComponent F X v (X v) c u ≠ ∅ :=
    Finset.nonempty_iff_ne_empty.mp ⟨u, self_mem_offRootComponent F X v u (X v) c⟩
  have hTne : offRootComponent F X v (X v) c w ≠ ∅ :=
    Finset.nonempty_iff_ne_empty.mp ⟨w, self_mem_offRootComponent F X v w (X v) c⟩
  have hroot : flipAllowed F (flipSet F.graph X v c)
      (flipConfiguration X (flipSet F.graph X v c) (X v) c) ↔
      flipAllowed F S (flipConfiguration X S (X v) c) ∧
        flipAllowed F T (flipConfiguration X T (X v) c) := by
    rw [root_flipAllowed_iff F X v c hc]
    simp only [hav, rootFamily, hN, Finset.image_insert, Finset.image_singleton, Finset.mem_insert,
        Finset.mem_singleton, forall_eq_or_imp, forall_eq, true_and, S, T]
  have hS : (rootFamily F X v c) = {S, T} := by simp only [rootFamily, hN, Finset.image_insert,
      Finset.image_singleton, S, T]
  by_cases hST : S = T
  · have hi0 : i = false := by
      cases i
      · rfl
      · exact (hi rfl hST).elim
    subst i
    have hsize : (flipSet F.graph X v c).card = 1 + S.card := by
      rw [root_flipSet_card F X v c hc, hS]
      simp only [hST, Finset.insert_eq_of_mem (Finset.mem_singleton_self _), Finset.sum_singleton]
    simp only [componentFamily, unboundedFamily, Bool.false_eq_true, ↓reduceIte, ← hST,
        CharP.cast_eq_zero, BEq.rfl, Bool.or_false, Bool.and_true, Bool.or_eq_true, beq_iff_eq,
        Finset.card_eq_zero, hSne, decide_eq_true_eq, false_or, add_zero, mul_ite, zero_mul,
        mul_zero, ite_self, sub_self, rootCharge, hsize, Nat.cast_add, Nat.cast_one,
        add_sub_cancel_right, rootRate, hroot, and_self, componentResidual, pieceRate, S, T]
  · have hsize : (flipSet F.graph X v c).card = 1 + S.card + T.card :=
      root_flipSet_card_two_neighbours F X v u w c hc hN hST
    have hne : offRootComponent F X v (X v) c u ≠ offRootComponent F X v (X v) c w := hST
    cases i <;> simp only [componentFamily, unboundedFamily, Bool.false_eq_true, ↓reduceIte, hne,
        Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Finset.card_eq_zero, hSne, decide_eq_true_eq,
        false_or, hTne, mul_ite, mul_zero, sub_zero, rootCharge, hsize, Nat.cast_add, Nat.cast_one,
        rootRate, hroot, componentResidual, pieceRate, Ne.symm hne, UnboundedFamily.mk.injEq,
        and_self, and_true, S, T, add_sub_cancel_right, add_sub_cancel_left]
    ring_nf

end
end ZeroFreeness.Appendix.CV

end

/-! ### Transplanted module `ZeroFreeness.Coupling.CV.MaxChoice` (`ZeroFreeness/Coupling/CV/MaxChoice.lean`) -/

section

/-! Existence and validity of synchronized maximum-component indices for
the two-incidence certificate. No permitted-choice assumption is postulated. -/
namespace ZeroFreeness.Appendix.CV
attribute [local instance] Classical.propDecidable
noncomputable section

lemma permitted_exists (a₀ a₁ b₀ b₁ : Branch) :
    ∃ i j : Bool, permitted a₀ a₁ b₀ b₁ i j = true := by
  by_cases hc₀ : branchSize a₁ ≤ branchSize a₀ ∧ branchSize b₁ ≤ branchSize b₀
  · exact ⟨false, false, by simp only [permitted, Bool.false_eq_true, ↓reduceIte, hc₀.1,
      decide_true, hc₀.2, Bool.and_self, Bool.true_or, Bool.not_true, BEq.rfl, Bool.or_true]⟩
  by_cases hc₁ : branchSize a₀ ≤ branchSize a₁ ∧ branchSize b₀ ≤ branchSize b₁
  · exact ⟨true, true, by simp only [permitted, ↓reduceIte, hc₁.1, decide_true, hc₁.2,
      Bool.and_self, Bool.or_true, Bool.not_true, BEq.rfl]⟩
  by_cases ha : branchSize a₀ ≤ branchSize a₁
  · have hb : branchSize b₁ ≤ branchSize b₀ := by omega
    have han : ¬ branchSize a₁ ≤ branchSize a₀ := by omega
    have hbn : ¬ branchSize b₀ ≤ branchSize b₁ := by omega
    exact ⟨true, false, by simp only [permitted, ↓reduceIte, ha, decide_true, Bool.false_eq_true,
        hb, Bool.and_self, han, decide_false, Bool.and_true, hbn, Bool.and_false, Bool.or_self,
        Bool.not_false, beq_false, Bool.not_true, Bool.or_false]⟩
  · have hb : branchSize b₀ ≤ branchSize b₁ := by omega
    have ha' : branchSize a₁ ≤ branchSize a₀ := by omega
    have hbn : ¬ branchSize b₁ ≤ branchSize b₀ := by omega
    exact ⟨false, true, by simp only [permitted, Bool.false_eq_true, ↓reduceIte, ha', decide_true,
        hb, Bool.and_self, hbn, decide_false, Bool.and_false, ha, Bool.and_true, Bool.or_self,
        Bool.not_false, beq_true, Bool.or_false]⟩

lemma permitted_left_max {a₀ a₁ b₀ b₁ : Branch} {i j : Bool}
    (hp : permitted a₀ a₁ b₀ b₁ i j = true) :
    if i then branchSize a₀ ≤ branchSize a₁ else branchSize a₁ ≤ branchSize a₀ := by
  cases i <;> cases j <;> simp only [permitted, Bool.false_eq_true, if_false, if_true,
    Bool.and_eq_true, decide_eq_true_eq] at hp ⊢ <;> exact hp.1.1

lemma permitted_right_max {a₀ a₁ b₀ b₁ : Branch} {i j : Bool}
    (hp : permitted a₀ a₁ b₀ b₁ i j = true) :
    if j then branchSize b₀ ≤ branchSize b₁ else branchSize b₁ ≤ branchSize b₀ := by
  cases i <;> cases j <;> simp only [permitted, Bool.false_eq_true, if_false, if_true,
    Bool.and_eq_true, decide_eq_true_eq] at hp ⊢ <;> exact hp.1.2

/-- A zero repeated-component marker cannot be selected over a positive first branch. -/
lemma permitted_left_not_zero {a₀ a₁ b₀ b₁ : Branch} {i j : Bool}
    (hp : permitted a₀ a₁ b₀ b₁ i j = true) (hpos : 0 < branchSize a₀) :
    i = true → branchSize a₁ ≠ 0 := by
  intro hi hz
  have hm := permitted_left_max hp
  simp only [hi, if_true] at hm
  omega

lemma permitted_right_not_zero {a₀ a₁ b₀ b₁ : Branch} {i j : Bool}
    (hp : permitted a₀ a₁ b₀ b₁ i j = true) (hpos : 0 < branchSize b₀) :
    j = true → branchSize b₁ ≠ 0 := by
  intro hj hz
  have hm := permitted_right_max hp
  simp only [hj, if_true] at hm
  omega

end
end ZeroFreeness.Appendix.CV

end

/-! ### Transplanted module `ZeroFreeness.Coupling.CV.TwoIncidence` (`ZeroFreeness/Coupling/CV/TwoIncidence.lean`) -/

section

/-! Two-incidence canonical sums, with no assumptions on component equality.
The second copy of a repeated component has exactly zero residual allocation. -/
namespace ZeroFreeness.Appendix.CV.CanonicalMatching
open PottsCI PottsCI.FinDist
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {I A B : Type*} [Fintype I]

lemma sum_two {D : Type*} [AddCommMonoid D] (i₀ i₁ : I)
    (hne : i₀ ≠ i₁) (hall : ∀ i, i = i₀ ∨ i = i₁) (f : I → D) :
    (∑ i, f i) = f i₀ + f i₁ := by
  classical
  have hu : (Finset.univ : Finset I) = {i₀, i₁} := by
    ext i
    simpa only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff] using hall i
  rw [hu, Finset.sum_pair hne]

lemma first_two_left (f : I → A) (i₀ i₁ : I) (hall : ∀ i, i = i₀ ∨ i = i₁)
    (horder : index i₀ ≤ index i₁) : IsFirst f i₀ := by
  intro j _
  rcases hall j with rfl | rfl
  · exact le_rfl
  · exact horder

lemma first_two_right (f : I → A) (i₀ i₁ : I) (hall : ∀ i, i = i₀ ∨ i = i₁)
    (horder : index i₀ < index i₁) : IsFirst f i₁ ↔ f i₀ ≠ f i₁ := by
  constructor
  · intro hfirst heq
    exact (not_le_of_gt horder) (hfirst i₀ heq)
  · intro hne j hj
    rcases hall j with rfl | rfl
    · exact (hne hj).elim
    · exact le_rfl

lemma share_two_left (f : I → A) (r : A → ℝ) (i₀ i₁ : I) (hall : ∀ i, i = i₀ ∨ i = i₁)
    (horder : index i₀ ≤ index i₁) : share f r i₀ = r (f i₀) := by
  exact if_pos (first_two_left f i₀ i₁ hall horder)

lemma share_two_right (f : I → A) (r : A → ℝ) (i₀ i₁ : I) (hall : ∀ i, i = i₀ ∨ i = i₁)
    (horder : index i₀ < index i₁) : share f r i₁ = if f i₀ = f i₁ then 0 else r (f i₁) := by
  unfold share
  rw [first_two_right f i₀ i₁ hall horder]
  by_cases heq : f i₀ = f i₁ <;> simp only [heq, ne_eq, not_true_eq_false, ↓reduceIte,
      not_false_eq_true]

theorem charge_two [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (f : I → A) (g : I → B) (hf : Function.Surjective f) (hg : Function.Surjective g)
    (r aSize : A → ℝ) (s bSize : B → ℝ) (i₀ i₁ : I)
    (hall : ∀ i, i = i₀ ∨ i = i₁) (horder : index i₀ < index i₁) :
    (∑ a, aSize a * r a) + (∑ b, bSize b * s b) - ∑ i, atIncidence f g r s i =
      aSize (f i₀) * r (f i₀) +
      (if f i₀ = f i₁ then 0 else aSize (f i₁) * r (f i₁)) +
      bSize (g i₀) * s (g i₀) +
      (if g i₀ = g i₁ then 0 else bSize (g i₁) * s (g i₁)) -
      min (r (f i₀)) (s (g i₀)) -
      min (if f i₀ = f i₁ then 0 else r (f i₁)) (if g i₀ = g i₁ then 0 else s (g i₁)) := by
  rw [charge_as_incidence_sum f g hf hg]
  rw [sum_two i₀ i₁ (by intro heq; rw [heq] at horder; exact lt_irrefl _ horder) hall]
  simp only [atIncidence, share_two_left f r i₀ i₁ hall horder.le,
    share_two_left g s i₀ i₁ hall horder.le, share_two_right f r i₀ i₁ hall horder,
    share_two_right g s i₀ i₁ hall horder, mul_ite, mul_zero]
  ring_nf

end
end ZeroFreeness.Appendix.CV.CanonicalMatching

end

/-! ### Transplanted module `ZeroFreeness.Coupling.CV.ActualOne` (`ZeroFreeness/Coupling/CV/ActualOne.lean`) -/

section

/-! The low-multiplicity certificate applied to actual one-neighbour graph
records, with the safety counts read directly from component sizes and lists. -/
namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda PottsCI.FinDist RootComponentGeometry
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]

def componentSafe11 (FX FY : HardListInstance V C) (X Y : V → C) (v u : V) (c : C) : ℕ :=
  if (offRootComponent FX X v (X v) c u).card = 1 ∧
    (offRootComponent FY Y v (Y v) c u).card = 1 ∧
    X v ∈ FX.list u ∧ Y v ∈ FY.list u then 1 else 0

def componentSafe12 (FX FY : HardListInstance V C) (X Y : V → C) (v u : V) (c : C) : ℕ :=
  if (((offRootComponent FX X v (X v) c u).card = 1 ∧
      (offRootComponent FY Y v (Y v) c u).card = 2) ∨
    ((offRootComponent FX X v (X v) c u).card = 2 ∧
      (offRootComponent FY Y v (Y v) c u).card = 1)) ∧
    X v ∈ FX.list u ∧ Y v ∈ FY.list u then 1 else 0

lemma componentBranch_safe11 (FX FY : HardListInstance V C) (X Y : V → C) (v u : V) (c : C)
    (hcX : c ≠ X v) (hcY : c ≠ Y v)
    (huX : u ∈ rootNeighbours FX X v c) (huY : u ∈ rootNeighbours FY Y v c) :
    safe11 (componentBranch FX X v c hcX u huX) (componentBranch FY Y v c hcY u huY) =
      componentSafe11 FX FY X Y v u c := by
  have hcap (r : ℕ) : min r 7 = 1 ↔ r = 1 := by omega
  obtain ⟨hsX, haX, _⟩ := componentBranch_spec FX X v c hcX u huX
  obtain ⟨hsY, haY, _⟩ := componentBranch_spec FY Y v c hcY u huY
  simp only [safe11, hsX, hsY, haX, haY, Bool.and_eq_true, beq_iff_eq, hcap, decide_eq_true_eq,
      and_assoc, componentSafe11]

lemma componentBranch_safe12 (FX FY : HardListInstance V C) (X Y : V → C) (v u : V) (c : C)
    (hcX : c ≠ X v) (hcY : c ≠ Y v)
    (huX : u ∈ rootNeighbours FX X v c) (huY : u ∈ rootNeighbours FY Y v c) :
    safe12 (componentBranch FX X v c hcX u huX) (componentBranch FY Y v c hcY u huY) =
      componentSafe12 FX FY X Y v u c := by
  have hcap1 (r : ℕ) : min r 7 = 1 ↔ r = 1 := by omega
  have hcap2 (r : ℕ) : min r 7 = 2 ↔ r = 2 := by omega
  obtain ⟨hsX, haX, _⟩ := componentBranch_spec FX X v c hcX u huX
  obtain ⟨hsY, haY, _⟩ := componentBranch_spec FY Y v c hcY u huY
  simp only [safe12, hsX, hsY, haX, haY, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, hcap1,
      hcap2, decide_eq_true_eq, and_assoc, componentSafe12]

lemma rootCharge_zero_single_neighbour (F : HardListInstance V C) (X : V → C)
    (v u : V) (c : C) (hc : c ≠ X v) (hN : rootNeighbours F X v c = {u}) :
    rootCharge F X v c u = 0 := by
  unfold rootCharge
  rw [root_flipSet_card_single_neighbour F X v u c hc hN]
  push_cast
  ring

lemma canonicalOffRootCharge_single_neighbour {FX FY : HardListInstance V C} {X Y : V → C}
    {v : V} {a b c : C} (h : RootLocalPair FX FY X Y v a b)
    (hca : c ≠ a) (hcb : c ≠ b) (u : V) (hN : rootNeighbours FX X v c = {u}) :
    canonicalOffRootCharge h hca hcb u u =
      (offRootComponent FX X v (X v) c u).card *
        componentResidual FX X v c u (offRootComponent FX X v (X v) c u) +
      (offRootComponent FY Y v (Y v) c u).card *
        componentResidual FY Y v c u (offRootComponent FY Y v (Y v) c u) -
      min (componentResidual FX X v c u (offRootComponent FX X v (X v) c u))
        (componentResidual FY Y v c u (offRootComponent FY Y v (Y v) c u)) := by
  let iu : RootIncidence FX X v c := ⟨u, by simp only [hN, Finset.mem_singleton]⟩
  have hall (i : RootIncidence FX X v c) : i = iu := by
    exact Subtype.ext (show i.val = u from by simpa only [hN,
        Finset.mem_singleton] using i.property)
  have hfirstX : CanonicalMatching.IsFirst (componentOf FX X v c) iu := by
    intro j _
    rw [hall j]
  have hfirstY : CanonicalMatching.IsFirst (oppositeComponentOf h hca hcb) iu := by
    intro j _
    rw [hall j]
  unfold canonicalOffRootCharge
  rw [CanonicalMatching.charge_as_incidence_sum _ _ (componentOf_surjective FX X v c)
    (oppositeComponentOf_surjective h hca hcb)]
  rw [Finset.sum_eq_single iu]
  · simp only [CanonicalMatching.atIncidence, CanonicalMatching.share,
      if_pos hfirstX, if_pos hfirstY]
    rfl
  · intro i _ hi
    exact (hi (hall i)).elim
  · simp only [Finset.univ_eq_attach, Finset.mem_attach, not_true_eq_false, IsEmpty.forall_iff]

theorem canonicalColourCharge_eq_recordOne {FX FY : HardListInstance V C} {X Y : V → C}
    {v : V} {a b c : C} (h : RootLocalPair FX FY X Y v a b)
    (hca : c ≠ a) (hcb : c ≠ b) (hav : c ∈ FX.list v) (u : V)
    (hNX : rootNeighbours FX X v c = {u}) :
    canonicalColourCharge h hca hcb u u =
      recordOne (componentBranch FX X v c (by rwa [h.X_root]) u (by simp only [hNX,
          Finset.mem_singleton]))
        (componentBranch FY Y v c (by rwa [h.Y_root]) u
          (by rw [← h.rootNeighbours_eq hca hcb, hNX]; simp only [Finset.mem_singleton])) := by
  have hNY : rootNeighbours FY Y v c = {u} := by rwa [← h.rootNeighbours_eq hca hcb]
  have hcX : c ≠ X v := by rwa [h.X_root]
  have hcY : c ≠ Y v := by rwa [h.Y_root]
  have havY := (h.root_list_regular_iff c hca hcb).mp hav
  rw [canonicalColourCharge, if_pos (by rw [hNX]; exact Finset.singleton_nonempty _),
    rootCharge_zero_single_neighbour FX X v u c hcX hNX,
    rootCharge_zero_single_neighbour FY Y v u c hcY hNY, zero_add, zero_add,
    canonicalOffRootCharge_single_neighbour h hca hcb u hNX]
  unfold recordOne
  rw [componentBranch_oneResidual_cost FX X v c hcX hav u hNX,
    componentBranch_oneResidual_cost FY Y v c hcY havY u hNY,
    componentBranch_oneResidual FX X v c hcX hav u hNX,
    componentBranch_oneResidual FY Y v c hcY havY u hNY]

/-- The finite certificate now bounds the actual canonical graph charge for
one active root neighbour, with no abstract record or charge hypothesis. -/
theorem canonicalColourCharge_one_corrected {FX FY : HardListInstance V C} {X Y : V → C}
    {v : V} {a b c : C} (h : RootLocalPair FX FY X Y v a b)
    (hca : c ≠ a) (hcb : c ≠ b) (hav : c ∈ FX.list v) (u : V)
    (hNX : rootNeighbours FX X v c = {u}) (gain loss : ℝ) :
    canonicalColourCharge h hca hcb u u + loss * componentSafe11 FX FY X Y v u c -
      gain * componentSafe12 FX FY X Y v u c ≤ -1 + low gain loss := by
  have hcX : c ≠ X v := by rwa [h.X_root]
  have hcY : c ≠ Y v := by rwa [h.Y_root]
  have huX : u ∈ rootNeighbours FX X v c := by simp only [hNX, Finset.mem_singleton]
  have huY : u ∈ rootNeighbours FY Y v c := by rw [← h.rootNeighbours_eq hca hcb]; exact huX
  have hb := recordOne_corrected (componentBranch FX X v c hcX u huX)
    (componentBranch FY Y v c hcY u huY) (componentBranch_pos FX X v c hcX u huX)
    (componentBranch_pos FY Y v c hcY u huY) gain loss
  rw [componentBranch_safe11, componentBranch_safe12] at hb
  rw [canonicalColourCharge_eq_recordOne h hca hcb hav u hNX]
  exact hb

end
end ZeroFreeness.Appendix.CV

end

/-! ### Transplanted module `ZeroFreeness.Coupling.CV.ActualTwo` (`ZeroFreeness/Coupling/CV/ActualTwo.lean`) -/

section

/-! The two-incidence certificate applied to actual canonical graph records,
including repeated-component markers and synchronized maximum choices. -/
namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda PottsCI.FinDist RootComponentGeometry
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]

structure TwoGraphRecord where
  a₀ : Branch
  a₁ : Branch
  b₀ : Branch
  b₁ : Branch

def twoGraphRecord {FX FY : HardListInstance V C} {X Y : V → C}
    {v : V} {a b c : C} (h : RootLocalPair FX FY X Y v a b)
    (hca : c ≠ a) (hcb : c ≠ b) (iu iw : RootIncidence FX X v c) : TwoGraphRecord :=
  { a₀ := componentBranch FX X v c (by rwa [h.X_root]) iu.val iu.property
    a₁ := secondComponentBranch FX X v c (by rwa [h.X_root]) iu.val iw.val iw.property
    b₀ := componentBranch FY Y v c (by rwa [h.Y_root]) iu.val
      ((h.rootNeighbours_eq hca hcb) ▸ iu.property)
    b₁ := secondComponentBranch FY Y v c (by rwa [h.Y_root]) iu.val iw.val
      ((h.rootNeighbours_eq hca hcb) ▸ iw.property) }

lemma twoGraphRecord_pos {FX FY : HardListInstance V C} {X Y : V → C}
    {v : V} {a b c : C} (h : RootLocalPair FX FY X Y v a b)
    (hca : c ≠ a) (hcb : c ≠ b) (iu iw : RootIncidence FX X v c) :
    0 < branchSize (twoGraphRecord h hca hcb iu iw).a₀ ∧
      0 < branchSize (twoGraphRecord h hca hcb iu iw).b₀ :=
  ⟨componentBranch_pos FX X v c (by rwa [h.X_root]) iu.val iu.property,
    componentBranch_pos FY Y v c (by rwa [h.Y_root]) iu.val ((h.rootNeighbours_eq hca hcb) ▸ iu.property)⟩

lemma twoGraphRecord_choice_valid {FX FY : HardListInstance V C} {X Y : V → C}
    {v : V} {a b c : C} (h : RootLocalPair FX FY X Y v a b)
    (hca : c ≠ a) (hcb : c ≠ b) (iu iw : RootIncidence FX X v c) (i j : Bool)
    (hp : let R := twoGraphRecord h hca hcb iu iw; permitted R.a₀ R.a₁ R.b₀ R.b₁ i j = true) :
    (i = true → offRootComponent FX X v (X v) c iu.val ≠ offRootComponent FX X v (X v) c iw.val) ∧
    (j = true → offRootComponent FY Y v (Y v) c iu.val ≠ offRootComponent FY Y v (Y v) c iw.val) := by
  have hpos := twoGraphRecord_pos h hca hcb iu iw
  constructor
  · intro hi heq
    have hz : branchSize (twoGraphRecord h hca hcb iu iw).a₁ = 0 := by
      simp only [branchSize, twoGraphRecord, secondComponentBranch, heq, ↓reduceIte, Fin.isValue,
          Fin.coe_ofNat_eq_mod, Nat.zero_mod]
    exact permitted_left_not_zero hp hpos.1 hi hz
  · intro hj heq
    have hz : branchSize (twoGraphRecord h hca hcb iu iw).b₁ = 0 := by
      simp only [branchSize, twoGraphRecord, secondComponentBranch, Fin.isValue, heq, ↓reduceIte,
          Fin.coe_ofNat_eq_mod, Nat.zero_mod]
    exact permitted_right_not_zero hp hpos.2 hj hz

lemma canonicalOffRootCharge_two_neighbours {FX FY : HardListInstance V C} {X Y : V → C}
    {v : V} {a b c : C} (h : RootLocalPair FX FY X Y v a b)
    (hca : c ≠ a) (hcb : c ≠ b) (iu iw : RootIncidence FX X v c)
    (hN : rootNeighbours FX X v c = {iu.val, iw.val})
    (horder : CanonicalMatching.index iu < CanonicalMatching.index iw) (uStar wStar : V) :
    canonicalOffRootCharge h hca hcb uStar wStar =
      let A₀ := offRootComponent FX X v (X v) c iu.val
      let A₁ := offRootComponent FX X v (X v) c iw.val
      let B₀ := offRootComponent FY Y v (Y v) c iu.val
      let B₁ := offRootComponent FY Y v (Y v) c iw.val
      let r := componentResidual FX X v c uStar
      let s := componentResidual FY Y v c wStar
      A₀.card * r A₀ + (if A₀ = A₁ then 0 else A₁.card * r A₁) +
      B₀.card * s B₀ + (if B₀ = B₁ then 0 else B₁.card * s B₁) -
      min (r A₀) (s B₀) - min (if A₀ = A₁ then 0 else r A₁) (if B₀ = B₁ then 0 else s B₁) := by
  have hall (i : RootIncidence FX X v c) : i = iu ∨ i = iw := by
    have hm : i.val = iu.val ∨ i.val = iw.val := by simpa only [SetLike.coe_eq_coe, hN,
        Finset.mem_insert, Finset.mem_singleton] using i.property
    exact hm.imp (fun hi => Subtype.ext hi) (fun hi => Subtype.ext hi)
  have hs := CanonicalMatching.charge_two (componentOf FX X v c) (oppositeComponentOf h hca hcb)
    (componentOf_surjective FX X v c) (oppositeComponentOf_surjective h hca hcb)
    (fun S => componentResidual FX X v c uStar S) (fun S => (S.val.card : ℝ))
    (fun S => componentResidual FY Y v c wStar S) (fun S => (S.val.card : ℝ))
    iu iw hall horder
  have hfa : componentOf FX X v c iu = componentOf FX X v c iw ↔
      offRootComponent FX X v (X v) c iu.val = offRootComponent FX X v (X v) c iw.val :=
    Subtype.ext_iff
  have hfb : oppositeComponentOf h hca hcb iu = oppositeComponentOf h hca hcb iw ↔
      offRootComponent FY Y v (Y v) c iu.val = offRootComponent FY Y v (Y v) c iw.val :=
    Subtype.ext_iff
  simp only [hfa, hfb] at hs
  simpa only [canonicalOffRootCharge, Finset.univ_eq_attach, componentOf, oppositeComponentOf,
    rootIncidenceEquiv, Equiv.subtypeEquivRight_apply_coe] using hs

lemma recordTwo_fullFamily (a₀ a₁ b₀ b₁ : Branch) (i j : Bool) :
    recordTwo a₀ a₁ b₀ b₁ i j =
      let A := fullFamily a₀ a₁ i
      let B := fullFamily b₀ b₁ j
      A.rootCost + B.rootCost + A.cost₀ + A.cost₁ + B.cost₀ + B.cost₁ -
        min A.residual₀ B.residual₀ - min A.residual₁ B.residual₁ := by
  rfl

/-- Exact graph-to-record identity for the two-neighbour canonical charge. -/
theorem canonicalColourCharge_eq_recordTwo {FX FY : HardListInstance V C} {X Y : V → C}
    {v : V} {a b c : C} (h : RootLocalPair FX FY X Y v a b)
    (hca : c ≠ a) (hcb : c ≠ b) (hav : c ∈ FX.list v) (iu iw : RootIncidence FX X v c)
    (hN : rootNeighbours FX X v c = {iu.val, iw.val})
    (horder : CanonicalMatching.index iu < CanonicalMatching.index iw) (i j : Bool)
    (hp : let R := twoGraphRecord h hca hcb iu iw; permitted R.a₀ R.a₁ R.b₀ R.b₁ i j = true) :
    canonicalColourCharge h hca hcb (if i then iw.val else iu.val) (if j then iw.val else iu.val) =
      let R := twoGraphRecord h hca hcb iu iw
      recordTwo R.a₀ R.a₁ R.b₀ R.b₁ i j := by
  have hNY : rootNeighbours FY Y v c = {iu.val, iw.val} := by rwa [← h.rootNeighbours_eq hca hcb]
  have hcX : c ≠ X v := by rwa [h.X_root]
  have hcY : c ≠ Y v := by rwa [h.Y_root]
  have havY := (h.root_list_regular_iff c hca hcb).mp hav
  obtain ⟨hi, hj⟩ := twoGraphRecord_choice_valid h hca hcb iu iw i j hp
  change _ = recordTwo _ _ _ _ _ _
  rw [recordTwo_fullFamily]
  dsimp only [twoGraphRecord]
  rw [fullFamily_eq_componentFamily, fullFamily_eq_componentFamily,
    componentFamily_eq_actual FX X v c hcX hav iu.val iw.val hN i hi,
    componentFamily_eq_actual FY Y v c hcY havY iu.val iw.val hNY j hj]
  dsimp only
  rw [canonicalColourCharge, if_pos ⟨iu.val, iu.property⟩,
    canonicalOffRootCharge_two_neighbours h hca hcb iu iw hN horder]
  dsimp only
  ring

lemma shared_second_card_ge_three (F : HardListInstance V C) (X : V → C) (v : V) (c : C)
    (hc : c ≠ X v) (u w : V) (hu : u ∈ rootNeighbours F X v c)
    (hw : w ∈ rootNeighbours F X v c) (huw : u ≠ w)
    (heq : offRootComponent F X v (X v) c u = offRootComponent F X v (X v) c w) :
    3 ≤ (offRootComponent F X v (X v) c w).card := by
  rw [← heq]
  apply shared_component_card_ge_three hc.symm (mem_rootNeighbours.mp hu).2
    (mem_rootNeighbours.mp hw).2 huw
  rw [heq]
  exact self_mem_offRootComponent F X v w (X v) c

lemma twoGraphRecord_safe_first {FX FY : HardListInstance V C} {X Y : V → C}
    {v : V} {a b c : C} (h : RootLocalPair FX FY X Y v a b)
    (hca : c ≠ a) (hcb : c ≠ b) (iu iw : RootIncidence FX X v c) :
    let R := twoGraphRecord h hca hcb iu iw
    safe11 R.a₀ R.b₀ = componentSafe11 FX FY X Y v iu.val c ∧
      safe12 R.a₀ R.b₀ = componentSafe12 FX FY X Y v iu.val c := by
  exact ⟨componentBranch_safe11 FX FY X Y v iu.val c (by rwa [h.X_root]) (by rwa [h.Y_root]) iu.property
      ((h.rootNeighbours_eq hca hcb) ▸ iu.property),
    componentBranch_safe12 FX FY X Y v iu.val c (by rwa [h.X_root]) (by rwa [h.Y_root]) iu.property
      ((h.rootNeighbours_eq hca hcb) ▸ iu.property)⟩

lemma twoGraphRecord_safe_second {FX FY : HardListInstance V C} {X Y : V → C}
    {v : V} {a b c : C} (h : RootLocalPair FX FY X Y v a b)
    (hca : c ≠ a) (hcb : c ≠ b) (iu iw : RootIncidence FX X v c) (huw : iu.val ≠ iw.val) :
    let R := twoGraphRecord h hca hcb iu iw
    safe11 R.a₁ R.b₁ = componentSafe11 FX FY X Y v iw.val c ∧
      safe12 R.a₁ R.b₁ = componentSafe12 FX FY X Y v iw.val c := by
  have hcX : c ≠ X v := by rwa [h.X_root]
  have hcY : c ≠ Y v := by rwa [h.Y_root]
  have huY : iu.val ∈ rootNeighbours FY Y v c := (h.rootNeighbours_eq hca hcb) ▸ iu.property
  have hwY : iw.val ∈ rootNeighbours FY Y v c := (h.rootNeighbours_eq hca hcb) ▸ iw.property
  by_cases hX : offRootComponent FX X v (X v) c iu.val = offRootComponent FX X v (X v) c iw.val
  · have hsize := shared_second_card_ge_three FX X v c hcX iu.val iw.val iu.property iw.property huw hX
    have hs1 : (offRootComponent FX X v (X v) c iw.val).card ≠ 1 := by omega
    have hs2 : (offRootComponent FX X v (X v) c iw.val).card ≠ 2 := by omega
    simp only [safe11, branchSize, twoGraphRecord, secondComponentBranch, hX, ↓reduceIte,
        Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.reduceBEq, Fin.val_eq_zero_iff,
        ite_eq_left_iff, Bool.false_and, Bool.false_eq_true, componentSafe11, hs1, false_and,
        safe12, Bool.or_self, componentSafe12, hs2, or_self, and_self]
  · by_cases hY : offRootComponent FY Y v (Y v) c iu.val = offRootComponent FY Y v (Y v) c iw.val
    · have hsize := shared_second_card_ge_three FY Y v c hcY iu.val iw.val huY hwY huw hY
      have hs1 : (offRootComponent FY Y v (Y v) c iw.val).card ≠ 1 := by omega
      have hs2 : (offRootComponent FY Y v (Y v) c iw.val).card ≠ 2 := by omega
      simp only [safe11, branchSize, twoGraphRecord, secondComponentBranch, Fin.isValue, hY,
          ↓reduceIte, Fin.val_eq_zero_iff, ite_eq_left_iff, Fin.coe_ofNat_eq_mod, Nat.zero_mod,
          Nat.reduceBEq, Bool.and_false, Bool.false_and, Bool.false_eq_true, componentSafe11, hs1,
          false_and, and_false, safe12, Bool.or_self, componentSafe12, hs2, or_self, and_self]
    · simp only [twoGraphRecord, secondComponentBranch, if_neg hX, if_neg hY]
      exact ⟨componentBranch_safe11 FX FY X Y v iw.val c hcX hcY iw.property hwY,
        componentBranch_safe12 FX FY X Y v iw.val c hcX hcY iw.property hwY⟩

/-- The corrected bound for a physical two-incidence record. Shared components
cannot be singletons or pairs, so the zero-marker convention preserves the
actual safety counts at both neighbouring vertices. -/
theorem canonicalColourCharge_two_corrected {FX FY : HardListInstance V C} {X Y : V → C}
    {v : V} {a b c : C} (h : RootLocalPair FX FY X Y v a b)
    (hca : c ≠ a) (hcb : c ≠ b) (hav : c ∈ FX.list v) (iu iw : RootIncidence FX X v c)
    (hN : rootNeighbours FX X v c = {iu.val, iw.val})
    (horder : CanonicalMatching.index iu < CanonicalMatching.index iw) (i j : Bool)
    (hp : let R := twoGraphRecord h hca hcb iu iw; permitted R.a₀ R.a₁ R.b₀ R.b₁ i j = true)
    (gain loss : ℝ) :
    canonicalColourCharge h hca hcb (if i then iw.val else iu.val) (if j then iw.val else iu.val) +
      loss * (componentSafe11 FX FY X Y v iu.val c + componentSafe11 FX FY X Y v iw.val c) -
      gain * (componentSafe12 FX FY X Y v iu.val c + componentSafe12 FX FY X Y v iw.val c) ≤
      -1 + 2 * low gain loss := by
  have huw : iu.val ≠ iw.val := by
    intro heq
    have hi : iu = iw := Subtype.ext heq
    rw [hi] at horder
    exact lt_irrefl _ horder
  let R := twoGraphRecord h hca hcb iu iw
  have hpos := twoGraphRecord_pos h hca hcb iu iw
  have hs0 := twoGraphRecord_safe_first h hca hcb iu iw
  have hs1 := twoGraphRecord_safe_second h hca hcb iu iw huw
  have hbound := recordTwo_corrected R.a₀ R.a₁ R.b₀ R.b₁ i j
    (by dsimp [R]; omega) (by dsimp [R]; omega) hp gain loss
  rw [canonicalColourCharge_eq_recordTwo h hca hcb hav iu iw hN horder i j hp]
  simpa only [R, hs0.1, hs0.2, hs1.1, hs1.2] using hbound

lemma ordered_two_incidence_exists (F : HardListInstance V C) (X : V → C) (v : V) (c : C)
    (hm : (rootNeighbours F X v c).card = 2) :
    ∃ iu iw : RootIncidence F X v c, rootNeighbours F X v c = {iu.val, iw.val} ∧
      CanonicalMatching.index iu < CanonicalMatching.index iw := by
  obtain ⟨u, w, huw, hN⟩ := Finset.card_eq_two.mp hm
  let iu : RootIncidence F X v c := ⟨u, by simp only [hN, Finset.mem_insert, Finset.mem_singleton,
      true_or]⟩
  let iw : RootIncidence F X v c := ⟨w, by simp only [hN, Finset.mem_insert, Finset.mem_singleton,
      or_true]⟩
  have hidx : CanonicalMatching.index iu ≠ CanonicalMatching.index iw := by
    intro hi
    exact huw (congrArg Subtype.val (CanonicalMatching.index_injective hi))
  rcases lt_or_gt_of_ne hidx with hlt | hlt
  · exact ⟨iu, iw, hN, hlt⟩
  · exact ⟨iw, iu, hN.trans (Finset.pair_comm u w), hlt⟩

/-- Legal actual representatives satisfying the corrected bound exist for
every two-neighbour colour. Synchronization is constructed, not assumed,
and the same representatives work for every real coefficient pair. -/
theorem exists_two_corrected_selectors {FX FY : HardListInstance V C} {X Y : V → C}
    {v : V} {a b c : C} (h : RootLocalPair FX FY X Y v a b)
    (hca : c ≠ a) (hcb : c ≠ b) (hav : c ∈ FX.list v)
    (hm : (rootNeighbours FX X v c).card = 2) :
    ∃ u w : V, u ∈ rootNeighbours FX X v c ∧ w ∈ rootNeighbours FY Y v c ∧
      ∀ gain loss : ℝ,
        canonicalColourCharge h hca hcb u w +
          loss * (∑ i : RootIncidence FX X v c, componentSafe11 FX FY X Y v i.val c) -
          gain * (∑ i : RootIncidence FX X v c, componentSafe12 FX FY X Y v i.val c) ≤
          -1 + 2 * low gain loss := by
  obtain ⟨iu, iw, hN, horder⟩ := ordered_two_incidence_exists FX X v c hm
  let R := twoGraphRecord h hca hcb iu iw
  obtain ⟨i, j, hp⟩ := permitted_exists R.a₀ R.a₁ R.b₀ R.b₁
  refine ⟨if i then iw.val else iu.val, if j then iw.val else iu.val, ?_, ?_, ?_⟩
  · cases i <;> first | exact iu.property | exact iw.property
  · rw [← h.rootNeighbours_eq hca hcb]
    cases j <;> first | exact iu.property | exact iw.property
  · have hall (k : RootIncidence FX X v c) : k = iu ∨ k = iw := by
      have hk : k.val = iu.val ∨ k.val = iw.val := by simpa only [SetLike.coe_eq_coe, hN,
          Finset.mem_insert, Finset.mem_singleton] using k.property
      exact hk.imp (fun hk => Subtype.ext hk) (fun hk => Subtype.ext hk)
    have hne : iu ≠ iw := by intro heq; rw [heq] at horder; exact lt_irrefl _ horder
    intro gain loss
    rw [CanonicalMatching.sum_two iu iw hne hall, CanonicalMatching.sum_two iu iw hne hall]
    simpa only [Nat.cast_add] using
      canonicalColourCharge_two_corrected h hca hcb hav iu iw hN horder i j hp gain loss

end
end ZeroFreeness.Appendix.CV

end

/-! ### Transplanted module `ZeroFreeness.Coupling.CV.SelectedChoice` (`ZeroFreeness/Coupling/CV/SelectedChoice.lean`) -/

section

/-! A concrete global choice satisfying all low-multiplicity certificates.
The same selected representatives work for every gain/loss pair. -/
namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda RootComponentGeometry
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]

def twoSelectorLeft {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b) (hav : c ∈ FX.list v)
    (hm : (rootNeighbours FX X v c).card = 2) : V :=
  Classical.choose (exists_two_corrected_selectors h hca hcb hav hm)

def twoSelectorRight {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b) (hav : c ∈ FX.list v)
    (hm : (rootNeighbours FX X v c).card = 2) : V :=
  Classical.choose (Classical.choose_spec (exists_two_corrected_selectors h hca hcb hav hm))

lemma twoSelector_spec {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b) (hav : c ∈ FX.list v)
    (hm : (rootNeighbours FX X v c).card = 2) :
    twoSelectorLeft h hca hcb hav hm ∈ rootNeighbours FX X v c ∧
      twoSelectorRight h hca hcb hav hm ∈ rootNeighbours FY Y v c ∧
      ∀ gain loss : ℝ,
        canonicalColourCharge h hca hcb (twoSelectorLeft h hca hcb hav hm)
          (twoSelectorRight h hca hcb hav hm) +
          loss * (∑ i : RootIncidence FX X v c, componentSafe11 FX FY X Y v i.val c) -
          gain * (∑ i : RootIncidence FX X v c, componentSafe12 FX FY X Y v i.val c) ≤
          -1 + 2 * low gain loss :=
  Classical.choose_spec (Classical.choose_spec (exists_two_corrected_selectors h hca hcb hav hm))

/-- For an available two-incidence regular colour choose its synchronized
certificate indices; use actual largest-component representatives elsewhere. -/
def optimizedChoice {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) : GlobalChoice h where
  left c := if hc : c ≠ a ∧ c ≠ b ∧ c ∈ FX.list v ∧ (rootNeighbours FX X v c).card = 2 then
    twoSelectorLeft h hc.1 hc.2.1 hc.2.2.1 hc.2.2.2 else (defaultGlobalChoice h).left c
  right c := if hc : c ≠ a ∧ c ≠ b ∧ c ∈ FX.list v ∧ (rootNeighbours FX X v c).card = 2 then
    twoSelectorRight h hc.1 hc.2.1 hc.2.2.1 hc.2.2.2 else (defaultGlobalChoice h).right c
  left_mem c hN := by
    split_ifs with hc
    · exact (twoSelector_spec h hc.1 hc.2.1 hc.2.2.1 hc.2.2.2).1
    · exact (defaultGlobalChoice h).left_mem c hN
  right_mem c hN := by
    split_ifs with hc
    · exact (twoSelector_spec h hc.1 hc.2.1 hc.2.2.1 hc.2.2.2).2.1
    · exact (defaultGlobalChoice h).right_mem c hN

theorem optimizedChoice_two_corrected {FX FY : HardListInstance V C} {X Y : V → C}
    {v : V} {a b c : C} (h : RootLocalPair FX FY X Y v a b)
    (hca : c ≠ a) (hcb : c ≠ b) (hav : c ∈ FX.list v)
    (hm : (rootNeighbours FX X v c).card = 2) (gain loss : ℝ) :
    canonicalColourCharge h hca hcb ((optimizedChoice h).left c) ((optimizedChoice h).right c) +
      loss * (∑ i : RootIncidence FX X v c, componentSafe11 FX FY X Y v i.val c) -
      gain * (∑ i : RootIncidence FX X v c, componentSafe12 FX FY X Y v i.val c) ≤
      -1 + 2 * low gain loss := by
  have hc : c ≠ a ∧ c ≠ b ∧ c ∈ FX.list v ∧ (rootNeighbours FX X v c).card = 2 :=
    ⟨hca, hcb, hav, hm⟩
  simpa only [optimizedChoice, dif_pos hc] using (twoSelector_spec h hca hcb hav hm).2.2 gain loss

theorem choice_one_corrected {FX FY : HardListInstance V C} {X Y : V → C}
    {v : V} {a b c : C} (h : RootLocalPair FX FY X Y v a b) (choice : GlobalChoice h)
    (hca : c ≠ a) (hcb : c ≠ b) (hav : c ∈ FX.list v)
    (hm : (rootNeighbours FX X v c).card = 1) (gain loss : ℝ) :
    canonicalColourCharge h hca hcb (choice.left c) (choice.right c) +
      loss * (∑ i : RootIncidence FX X v c, componentSafe11 FX FY X Y v i.val c) -
      gain * (∑ i : RootIncidence FX X v c, componentSafe12 FX FY X Y v i.val c) ≤
      -1 + low gain loss := by
  obtain ⟨u, hN⟩ := Finset.card_eq_one.mp hm
  have hNY : rootNeighbours FY Y v c = {u} := by rwa [← h.rootNeighbours_eq hca hcb]
  have hl : choice.left c = u := by
    have hh := choice.left_mem c (by rw [hN]; exact Finset.singleton_nonempty _)
    simpa only [hN, Finset.mem_singleton] using hh
  have hr : choice.right c = u := by
    have hh := choice.right_mem c (by rw [hNY]; exact Finset.singleton_nonempty _)
    simpa only [hNY, Finset.mem_singleton] using hh
  have hsum (f : V → ℕ) : (∑ i : RootIncidence FX X v c, f i.val) = f u := by
    have heach (i : RootIncidence FX X v c) : i.val = u := by simpa only [hN,
        Finset.mem_singleton] using i.property
    simp only [heach, Finset.sum_const, Finset.card_univ, Fintype.card_coe, hm, one_nsmul]
  rw [hl, hr, hsum (fun u => componentSafe11 FX FY X Y v u c),
    hsum (fun u => componentSafe12 FX FY X Y v u c)]
  exact canonicalColourCharge_one_corrected h hca hcb hav u hN gain loss

end
end ZeroFreeness.Appendix.CV

end

/-! ### Transplanted module `ZeroFreeness.Coupling.Vigoda.HardIncidenceRates` (`ZeroFreeness/Coupling/Vigoda/HardIncidenceRates.lean`) -/

section

/-! Exact equality between state-level incidence allocations and the
component-indexed residual masses used in the scalar charge certificate. -/
namespace ZeroFreeness
open PottsCI PottsCI.Vigoda PottsCI.FinDist
open RootComponentGeometry RegularColourCharge
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]
local instance incidenceRatesFunctionDecEq : DecidableEq (V → C) := Classical.decEq _

end
end ZeroFreeness

end

/-! ### Transplanted module `ZeroFreeness.Coupling.Vigoda.HardPieceSums` (`ZeroFreeness/Coupling/Vigoda/HardPieceSums.lean`) -/

section

/-! Exact weighted sums on the actual image of incidence moves, without
counting a component twice when it meets several root neighbours. -/
namespace ZeroFreeness
open PottsCI PottsCI.Vigoda PottsCI.FinDist
open RootComponentGeometry RegularColourCharge
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]
local instance pieceSumsFunctionDecEq : DecidableEq (V → C) := Classical.decEq _

lemma regularIncidenceRight_ham
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b)
    (i : RootIncidence FX X v c) :
    ham Y (regularIncidenceRight FX FY X Y v c i) =
      ((componentOf FX X v c i).val.card : ℝ) := by
  have hic : Y i.val = c := (h.agree_off_root i.val (rootNeighbour_ne_root i.property)).symm.trans
    (mem_rootNeighbours.mp i.property).2
  unfold regularIncidenceRight
  rw [h.X_root, ham_comm, ham_flip_eq_card (by rw [hic]; exact hca.symm)]
  have hs := h.offRootComponent_eq_opposite_flipSet hcb i.property
  simpa only [componentOf, h.X_root] using congrArg (fun S : Finset V => (S.card : ℝ)) hs.symm

lemma regularIncidenceLeft_ham
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b)
    (i : RootIncidence FX X v c) :
    ham X (regularIncidenceLeft FX X Y v c i) =
      ((oppositeComponentOf h hca hcb i).val.card : ℝ) := by
  have hi : i.val ∈ rootNeighbours FY Y v c := (h.rootNeighbours_eq hca hcb) ▸ i.property
  have hic : X i.val = c := (mem_rootNeighbours.mp i.property).2
  unfold regularIncidenceLeft
  rw [h.Y_root, ham_comm, ham_flip_eq_card (by rw [hic]; exact hcb.symm)]
  have hs := h.symm.offRootComponent_eq_opposite_flipSet hca hi
  simpa only [oppositeComponentOf, rootIncidenceEquiv, componentOf,
    Equiv.subtypeEquivRight_apply_coe, h.Y_root] using congrArg (fun S : Finset V => (S.card : ℝ)) hs.symm

end
end ZeroFreeness

end

/-! ### Transplanted module `ZeroFreeness.Coupling.CV.PieceSums` (`ZeroFreeness/Coupling/CV/PieceSums.lean`) -/

section

/-! Exact canonical weighted residual sums on distinct actual output moves. -/
namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda PottsCI.FinDist RootComponentGeometry
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]
local instance cvPieceSumsDecEq : DecidableEq (V → C) := Classical.decEq _

lemma sum_weighted_share_image {J S : Type*} [Fintype J] [Fintype S]
    (f : J → S) (r a : S → ℝ) :
    (∑ i, a (f i) * CanonicalMatching.share f r i) =
      ∑ s ∈ Finset.univ.image f, a s * r s := by
  have hterm (i : J) : a (f i) * CanonicalMatching.share f r i =
      ∑ s ∈ Finset.univ.image f,
        if f i = s then a s * CanonicalMatching.share f r i else 0 := by
    rw [Finset.sum_eq_single (f i)]
    · simp only [↓reduceIte]
    · intro s _ hs
      rw [if_neg (Ne.symm hs)]
    · intro hi
      exact (hi (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)).elim
  simp_rw [hterm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s hs
  have hfactor (i : J) :
      (if f i = s then a s * CanonicalMatching.share f r i else 0) =
      a s * (if f i = s then CanonicalMatching.share f r i else 0) := by
    split_ifs <;> simp only [mul_zero]
  simp_rw [hfactor]
  rw [← Finset.mul_sum, CanonicalMatching.sum_share_fibre]
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hs
  rw [if_pos ⟨i, hi⟩]

abbrev selectedRootPlan [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) (choice : GlobalChoice h) (c : C) :=
  regularRootPartial FX FY X Y v c (choice.left c) (choice.right c)

lemma selectedIncidenceRight_share [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (choice : GlobalChoice h) (hca : c ≠ a) (hcb : c ≠ b)
    (i : RootIncidence FX X v c) :
    CanonicalMatching.share (regularIncidenceRight FX FY X Y v c)
      (selectedRootPlan h choice c).rightResidual i =
    CanonicalMatching.share (componentOf FX X v c)
      (fun S => componentResidual FX X v c (choice.left c) S.val) i /
        ((Fintype.card V : ℝ) * Fintype.card C) :=
  regularIncidenceRight_share h hca hcb (choice.left c) (choice.right c)
    (choice.left_mem c ⟨i.val, i.property⟩)
    (choice.right_mem c ((h.rootNeighbours_eq hca hcb) ▸ ⟨i.val, i.property⟩)) i

lemma selectedIncidenceLeft_share [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (choice : GlobalChoice h) (hca : c ≠ a) (hcb : c ≠ b)
    (i : RootIncidence FX X v c) :
    CanonicalMatching.share (regularIncidenceLeft FX X Y v c)
      (selectedRootPlan h choice c).leftResidual i =
    CanonicalMatching.share (oppositeComponentOf h hca hcb)
      (fun S => componentResidual FY Y v c (choice.right c) S.val) i /
        ((Fintype.card V : ℝ) * Fintype.card C) :=
  regularIncidenceLeft_share h hca hcb (choice.left c) (choice.right c)
    (choice.left_mem c ⟨i.val, i.property⟩)
    (choice.right_mem c ((h.rootNeighbours_eq hca hcb) ▸ ⟨i.val, i.property⟩)) i

lemma selectedIncidence_atIncidence [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (choice : GlobalChoice h) (hca : c ≠ a) (hcb : c ≠ b)
    (i : RootIncidence FX X v c) :
    CanonicalMatching.atIncidence (regularIncidenceLeft FX X Y v c) (regularIncidenceRight FX FY X Y v c)
      (selectedRootPlan h choice c).leftResidual (selectedRootPlan h choice c).rightResidual i =
    CanonicalMatching.atIncidence (componentOf FX X v c) (oppositeComponentOf h hca hcb)
      (fun S => componentResidual FX X v c (choice.left c) S.val)
      (fun S => componentResidual FY Y v c (choice.right c) S.val) i /
        ((Fintype.card V : ℝ) * Fintype.card C) :=
  regularIncidence_atIncidence h hca hcb (choice.left c) (choice.right c)
    (choice.left_mem c ⟨i.val, i.property⟩)
    (choice.right_mem c ((h.rootNeighbours_eq hca hcb) ▸ ⟨i.val, i.property⟩)) i

/-- Distinct actual Y outputs recover the scalar root-piece size sum. -/
theorem regularIncidenceRight_weightedResidual_sum [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (choice : GlobalChoice h) (hca : c ≠ a) (hcb : c ≠ b) :
    (∑ Z ∈ Finset.univ.image (regularIncidenceRight FX FY X Y v c),
      ham Y Z * (selectedRootPlan h choice c).rightResidual Z) =
    (∑ S : RootPiece FX X v c, (S.val.card : ℝ) * componentResidual FX X v c (choice.left c) S.val) /
      ((Fintype.card V : ℝ) * Fintype.card C) := by
  rw [← sum_weighted_share_image]
  simp_rw [regularIncidenceRight_ham h hca hcb, selectedIncidenceRight_share h choice hca hcb,
    ← mul_div_assoc]
  rw [← Finset.sum_div]
  congr 1
  exact CanonicalMatching.sum_weighted_share (componentOf FX X v c)
    (componentOf_surjective FX X v c) (fun S => componentResidual FX X v c (choice.left c) S.val)
    (fun S => (S.val.card : ℝ))

/-- The analogous distinct-state sum for X-side off-root outputs. -/
theorem regularIncidenceLeft_weightedResidual_sum [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (choice : GlobalChoice h) (hca : c ≠ a) (hcb : c ≠ b) :
    (∑ U ∈ Finset.univ.image (regularIncidenceLeft FX X Y v c),
      ham X U * (selectedRootPlan h choice c).leftResidual U) =
    (∑ S : RootPiece FY Y v c, (S.val.card : ℝ) * componentResidual FY Y v c (choice.right c) S.val) /
      ((Fintype.card V : ℝ) * Fintype.card C) := by
  rw [← sum_weighted_share_image]
  simp_rw [regularIncidenceLeft_ham h hca hcb, selectedIncidenceLeft_share h choice hca hcb,
    ← mul_div_assoc]
  rw [← Finset.sum_div]
  congr 1
  exact CanonicalMatching.sum_weighted_share (oppositeComponentOf h hca hcb)
    (oppositeComponentOf_surjective h hca hcb) (fun S => componentResidual FY Y v c (choice.right c) S.val)
    (fun S => (S.val.card : ℝ))

end
end ZeroFreeness.Appendix.CV

end

/-! ### Transplanted module `ZeroFreeness.Coupling.Vigoda.HardBaselineData` (`ZeroFreeness/Coupling/Vigoda/HardBaselineData.lean`) -/

section

/-! Residual move-size charges on the actual regular colour blocks. -/
namespace ZeroFreeness
open PottsCI PottsCI.Vigoda
attribute [local instance] Classical.propDecidable
noncomputable section
variable {V C : Type*} [Fintype V] [Fintype C] [Nonempty V] [Nonempty C]
local instance baselineDataConfigDecEq : DecidableEq (V → C) := Classical.decEq _

end
end ZeroFreeness

end

/-! ### Transplanted module `ZeroFreeness.Coupling.Vigoda.HardRegularCost` (`ZeroFreeness/Coupling/Vigoda/HardRegularCost.lean`) -/

section

/-! Exact root-match costs and actual incidence savings for regular colours. -/
namespace ZeroFreeness

open PottsCI PottsCI.FinDist PottsCI.Vigoda RootComponentGeometry RegularColourCharge
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section

variable {V C : Type*} [Fintype V] [Fintype C]
local instance hardRegularCostConfigDecEq : DecidableEq (V → C) := Classical.decEq _
set_option linter.unusedSectionVars false

lemma ham_replaceRoot_eq_one (U : V → C) (v : V) (b : C) (h : U v ≠ b) :
    ham U (replaceRoot U v b) = 1 := by
  have heq : (Finset.univ.filter fun w => U w ≠ replaceRoot U v b w) = {v} := by
    ext w
    by_cases hw : w = v
    · subst w
      simp only [ne_eq, Finset.mem_filter, Finset.mem_univ, replaceRoot_at_root, h,
          not_false_eq_true, and_self, Finset.mem_singleton]
    · simp only [ne_eq, Finset.mem_filter, Finset.mem_univ, replaceRoot_off_root U v b w hw,
        not_true_eq_false, and_false, Finset.mem_singleton, hw]
  simp only [ham, hamCard, ne_eq, heq, Finset.card_singleton, Nat.cast_one]

/-- The exact signed drift of the first actual regular root/piece match. -/
theorem regular_root_match_drift
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b)
    (u : V) (hu : u ∈ rootNeighbours FX X v c) :
    hamDrift
      (flipConfiguration X (flipSet FX.graph X v c) (X v) c)
      (flipConfiguration Y (flipSet FY.graph Y u a) (Y u) a) =
      ((flipSet FX.graph X v c).card : ℝ) -
        (offRootComponent FX X v a c u).card - 1 := by
  have hYu : Y u = c := (h.agree_off_root u (rootNeighbour_ne_root hu)).symm.trans
    (mem_rootNeighbours.mp hu).2
  have hswap : flipConfiguration Y (flipSet FY.graph Y u a) (Y u) a =
      flipConfiguration Y (flipSet FY.graph Y u a) a c := by
    rw [hYu]
    apply flipConfiguration_swap_colours hca
    intro w hw
    simpa only [hYu] using colour_eq_of_mem_flipSet hw
  have hsub : flipSet FY.graph Y u a ⊆ flipSet FX.graph X v c := by
    rw [← h.offRootComponent_eq_opposite_flipSet hcb hu]
    apply root_piece_subset_root (by rwa [h.X_root])
    rw [← h.X_root]
    exact Finset.mem_image.mpr ⟨u, hu, rfl⟩
  have hham := root_offRoot_match_ham h.X_root h.Y_root hca.symm hcb.symm
    h.agree_off_root (self_mem_flipSet (G := FX.graph) (X := X) (u := v) (c := c))
    (regular_piece_no_root h hcb u hu) hsub
    (fun w hw => by simpa only [h.X_root] using colour_eq_of_mem_flipSet hw)
  unfold hamDrift
  rw [hswap, h.X_root, hham, ← h.offRootComponent_eq_opposite_flipSet hcb hu]

/-- Every actual incidence match saves at least one against separate moves. -/
theorem regularIncidence_defect_le
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b)
    (i : RootIncidence FX X v c) :
    hamDefect X Y (regularIncidenceLeft FX X Y v c i)
      (regularIncidenceRight FX FY X Y v c i) ≤ -1 := by
  have hXu : X i.val = c := (mem_rootNeighbours.mp i.property).2
  have hYu : Y i.val = c := (h.agree_off_root i.val (rootNeighbour_ne_root i.property)).symm.trans hXu
  have hL : ham X (regularIncidenceLeft FX X Y v c i) =
      ((flipSet FX.graph X i.val (Y v)).card : ℝ) := by
    rw [ham_comm]
    exact ham_flip_eq_card (by rw [h.Y_root, hXu]; exact hcb.symm)
  have hR : ham Y (regularIncidenceRight FX FY X Y v c i) =
      ((flipSet FY.graph Y i.val (X v)).card : ℝ) := by
    rw [ham_comm]
    exact ham_flip_eq_card (by rw [h.X_root, hYu]; exact hca.symm)
  have hb := regularIncidence_ham_drift_le h i
  unfold hamDefect
  rw [hL, hR]
  linarith

lemma regularMoveRows_eq_incidenceLeft
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) :
    regularMoveRows FX X v b c = insert
      (flipConfiguration X (flipSet FX.graph X v c) (X v) c)
      (Finset.univ.image (regularIncidenceLeft FX X Y v c)) := by
  ext U
  simp only [regularMoveRows, Finset.mem_insert, Finset.mem_image,
    Finset.mem_univ, true_and, regularIncidenceLeft, h.Y_root]
  constructor
  · rintro (hU | ⟨u, hu, heq⟩)
    · exact Or.inl hU
    · exact Or.inr ⟨⟨u, hu⟩, heq⟩
  · rintro (hU | ⟨i, heq⟩)
    · exact Or.inl hU
    · exact Or.inr ⟨i.val, i.property, heq⟩

lemma regularMoveRows_eq_incidenceRight
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b) :
    regularMoveRows FY Y v a c = insert
      (flipConfiguration Y (flipSet FY.graph Y v c) (Y v) c)
      (Finset.univ.image (regularIncidenceRight FX FY X Y v c)) := by
  ext Z
  simp only [regularMoveRows, Finset.mem_insert, Finset.mem_image,
    Finset.mem_univ, true_and, regularIncidenceRight, h.X_root]
  constructor
  · rintro (hZ | ⟨u, hu, heq⟩)
    · exact Or.inl hZ
    · exact Or.inr ⟨⟨u, (h.rootNeighbours_eq hca hcb).symm ▸ hu⟩, heq⟩
  · rintro (hZ | ⟨i, heq⟩)
    · exact Or.inl hZ
    · exact Or.inr ⟨i.val, (h.rootNeighbours_eq hca hcb) ▸ i.property, heq⟩

end
end ZeroFreeness

end

/-! ### Transplanted module `ZeroFreeness.Coupling.CV.RegularCost` (`ZeroFreeness/Coupling/CV/RegularCost.lean`) -/

section

/-! Local charge accounting of every actual CV colour plan, preserving the
canonical residual savings in the global coupling's completion charge. -/
namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda PottsCI.FinDist RootComponentGeometry
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]
local instance cvRegularCostDecEq : DecidableEq (V → C) := Classical.decEq _

namespace CanonicalMatching
lemma charge_extend {I S T : Type*} [Fintype I] [Fintype S] [Fintype T]
    {mu : FinDist S} {nu : FinDist T} (κ : PartialCoupling mu nu) (f : I → S) (g : I → T)
    (d : S → T → ℝ) (a : S → ℝ) (b : T → ℝ) :
    (extend κ f g).completionCharge d a b = κ.completionCharge d a b +
      ∑ i, atIncidence f g κ.leftResidual κ.rightResidual i * (d (f i) (g i) - a (f i) - b (g i)) := by
  unfold PartialCoupling.completionCharge
  rw [extend_cost]
  ring
end CanonicalMatching

def regularBaseline [Nonempty V] [Nonempty C]
    (FX FY : HardListInstance V C) (X Y : V → C) (v : V) (c : C) : ℝ :=
  (∑ U ∈ regularMoveRows FX X v (Y v) c,
    (hardCommonOffRootPartial FX FY X Y v).leftResidual U * ham X U) +
  ∑ Z ∈ regularMoveRows FY Y v (X v) c,
    (hardCommonOffRootPartial FX FY X Y v).rightResidual Z * ham Y Z

/-- The common plan carries zero signed drift, including all common moves. -/
theorem hardCommon_cost_hamDrift [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) :
    (hardCommonOffRootPartial FX FY X Y v).cost hamDrift = 0 := by
  unfold PartialCoupling.cost hardCommonOffRootPartial commonOffRootPartial
  apply Finset.sum_eq_zero
  intro U _
  apply Finset.sum_eq_zero
  intro Z _
  dsimp only
  split_ifs with hp
  · have hne : U v ≠ Y v := by rw [hp.1, h.X_root, h.Y_root]; exact h.colours_ne
    rw [hp.2.2]
    unfold hamDrift
    rw [ham_replaceRoot_eq_one U v (Y v) hne, sub_self, mul_zero]
  · exact zero_mul _

/-- All incidence savings in the scalar certificate survive in the true
state-level partial plan, with the exact proposal normalization. -/
theorem regularColour_incidence_charge_le [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (choice : GlobalChoice h) (hca : c ≠ a) (hcb : c ≠ b) :
    hamCompletionCharge (canonicalRegularPartial FX FY X Y v c
      (choice.left c) (choice.right c)) X Y ≤
    hamCompletionCharge (selectedRootPlan h choice c) X Y -
      (∑ i, CanonicalMatching.atIncidence (componentOf FX X v c) (oppositeComponentOf h hca hcb)
        (fun S => componentResidual FX X v c (choice.left c) S.val) (fun S => componentResidual FY Y v c (choice.right c) S.val) i) /
        ((Fintype.card V : ℝ) * Fintype.card C) := by
  have hcharge := CanonicalMatching.charge_extend
    (selectedRootPlan h choice c) (regularIncidenceLeft FX X Y v c)
    (regularIncidenceRight FX FY X Y v c) hamDrift (ham X) (ham Y)
  change hamCompletionCharge (CanonicalMatching.extend (selectedRootPlan h choice c)
    (regularIncidenceLeft FX X Y v c) (regularIncidenceRight FX FY X Y v c)) X Y ≤ _
  unfold hamCompletionCharge
  rw [hcharge]
  have hsum : (∑ i, CanonicalMatching.atIncidence
      (regularIncidenceLeft FX X Y v c) (regularIncidenceRight FX FY X Y v c)
      (selectedRootPlan h choice c).leftResidual (selectedRootPlan h choice c).rightResidual i *
      hamDefect X Y (regularIncidenceLeft FX X Y v c i) (regularIncidenceRight FX FY X Y v c i)) ≤
    - (∑ i, CanonicalMatching.atIncidence
      (regularIncidenceLeft FX X Y v c) (regularIncidenceRight FX FY X Y v c)
      (selectedRootPlan h choice c).leftResidual (selectedRootPlan h choice c).rightResidual i) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro i _
    have hn := CanonicalMatching.atIncidence_nonneg
      (regularIncidenceLeft FX X Y v c) (regularIncidenceRight FX FY X Y v c)
      (selectedRootPlan h choice c).leftResidual (selectedRootPlan h choice c).rightResidual
      (PartialCoupling.leftResidual_nonneg _) (PartialCoupling.rightResidual_nonneg _) i
    simpa only [mul_neg_one] using mul_le_mul_of_nonneg_left
      (regularIncidence_defect_le h hca hcb i) hn
  simp_rw [selectedIncidence_atIncidence h choice hca hcb] at hsum
  rw [← Finset.sum_div] at hsum
  change _ + (∑ i, _ * hamDefect X Y _ _) ≤ _
  simp_rw [selectedIncidence_atIncidence h choice hca hcb]
  linarith

/-- The two selected root/piece matches realize precisely the two scalar
root charges, including their true proposal normalization. -/
theorem selectedRootPlan_cost [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (choice : GlobalChoice h) (hca : c ≠ a) (hcb : c ≠ b)
    (hN : (rootNeighbours FX X v c).Nonempty) :
    (selectedRootPlan h choice c).cost hamDrift =
      (rootCharge FX X v c (choice.left c) + rootCharge FY Y v c (choice.right c)) /
        ((Fintype.card V : ℝ) * Fintype.card C) := by
  have hNY : (rootNeighbours FY Y v c).Nonempty := (h.rootNeighbours_eq hca hcb) ▸ hN
  have hu := choice.left_mem c hN
  have hw := choice.right_mem c hNY
  have hcost := PartialCoupling.cost_eq_add_of_w_eq
    (hardCommonOffRootPartial FX FY X Y v) (selectedRootPlan h choice c)
    _ (fun U Z => by simpa only [add_assoc] using regularRootPartial_full h hca hcb _ _ hu hw U Z)
    hamDrift
  rw [hardCommon_cost_hamDrift h, zero_add] at hcost
  simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, ite_and] at hcost
  simp only [Finset.sum_ite_irrel, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Finset.sum_const_zero] at hcost
  rw [hcost, regular_root_match_drift h hca hcb _ hu]
  have hsym := regular_root_match_drift h.symm hcb hca _ hw
  rw [hamDrift, ham_comm] at hsym
  change hamDrift _ _ = _ at hsym
  rw [hsym, hardStep_rootRate FX X h.properX v c (by rwa [h.X_root]),
    hardStep_rootRate FY Y h.properY v c (by rwa [h.Y_root])]
  simp only [rootCharge, h.X_root, h.Y_root]
  ring

lemma selectedRootPlan_root_leftResidual [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (choice : GlobalChoice h) (hca : c ≠ a) (hcb : c ≠ b)
    (hN : (rootNeighbours FX X v c).Nonempty) :
    (selectedRootPlan h choice c).leftResidual
      (flipConfiguration X (flipSet FX.graph X v c) (X v) c) = 0 := by
  have hNY : (rootNeighbours FY Y v c).Nonempty := (h.rootNeighbours_eq hca hcb) ▸ hN
  have hu := choice.left_mem c hN
  have hw := choice.right_mem c hNY
  have hne : flipConfiguration X (flipSet FX.graph X v c) (X v) c ≠
      flipConfiguration X (flipSet FX.graph X (choice.right c) b)
        (X (choice.right c)) b := by
    intro heq
    have hv := congrFun heq v
    rw [flipConfiguration_at_start,
      flipConfiguration_of_not_mem (regular_piece_no_root h.symm hca _ hw), h.X_root] at hv
    exact hca hv
  rw [regularRootPartial_leftResidual h hca hcb _ _ hu hw,
    regular_root_common_leftResidual h hca, if_pos rfl, if_neg hne]
  ring

lemma selectedRootPlan_root_rightResidual [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (choice : GlobalChoice h) (hca : c ≠ a) (hcb : c ≠ b)
    (hN : (rootNeighbours FX X v c).Nonempty) :
    (selectedRootPlan h choice c).rightResidual
      (flipConfiguration Y (flipSet FY.graph Y v c) (Y v) c) = 0 := by
  have hNY : (rootNeighbours FY Y v c).Nonempty := (h.rootNeighbours_eq hca hcb) ▸ hN
  have hu := choice.left_mem c hN
  have hw := choice.right_mem c hNY
  have hne : flipConfiguration Y (flipSet FY.graph Y v c) (Y v) c ≠
      flipConfiguration Y (flipSet FY.graph Y (choice.left c) a)
        (Y (choice.left c)) a := by
    intro heq
    have hv := congrFun heq v
    rw [flipConfiguration_at_start,
      flipConfiguration_of_not_mem (regular_piece_no_root h hcb _ hu), h.Y_root] at hv
    exact hcb hv
  rw [regularRootPartial_rightResidual h hca hcb _ _ hu hw,
    regular_root_common_rightResidual h hcb, if_neg hne, if_pos rfl]
  ring

theorem selectedRootPlan_rows_sum [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (choice : GlobalChoice h) (hca : c ≠ a) (hcb : c ≠ b)
    (hN : (rootNeighbours FX X v c).Nonempty) :
    (∑ U ∈ regularMoveRows FX X v b c,
      (selectedRootPlan h choice c).leftResidual U * ham X U) =
    (∑ S : RootPiece FY Y v c, (S.val.card : ℝ) * componentResidual FY Y v c (choice.right c) S.val) /
      ((Fintype.card V : ℝ) * Fintype.card C) := by
  rw [regularMoveRows_eq_incidenceLeft h]
  have hz := selectedRootPlan_root_leftResidual h choice hca hcb hN
  by_cases hm : flipConfiguration X (flipSet FX.graph X v c) (X v) c ∈
      Finset.univ.image (regularIncidenceLeft FX X Y v c)
  · rw [Finset.insert_eq_of_mem hm]
    simpa only [mul_comm] using regularIncidenceLeft_weightedResidual_sum h choice hca hcb
  · rw [Finset.sum_insert hm, hz, zero_mul, zero_add]
    simpa only [mul_comm] using regularIncidenceLeft_weightedResidual_sum h choice hca hcb

theorem selectedRootPlan_cols_sum [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (choice : GlobalChoice h) (hca : c ≠ a) (hcb : c ≠ b)
    (hN : (rootNeighbours FX X v c).Nonempty) :
    (∑ Z ∈ regularMoveRows FY Y v a c,
      (selectedRootPlan h choice c).rightResidual Z * ham Y Z) =
    (∑ S : RootPiece FX X v c, (S.val.card : ℝ) * componentResidual FX X v c (choice.left c) S.val) /
      ((Fintype.card V : ℝ) * Fintype.card C) := by
  rw [regularMoveRows_eq_incidenceRight h hca hcb]
  have hz := selectedRootPlan_root_rightResidual h choice hca hcb hN
  by_cases hm : flipConfiguration Y (flipSet FY.graph Y v c) (Y v) c ∈
      Finset.univ.image (regularIncidenceRight FX FY X Y v c)
  · rw [Finset.insert_eq_of_mem hm]
    simpa only [mul_comm] using regularIncidenceRight_weightedResidual_sum h choice hca hcb
  · rw [Finset.sum_insert hm, hz, zero_mul, zero_add]
    simpa only [mul_comm] using regularIncidenceRight_weightedResidual_sum h choice hca hcb

/-- The selected root plan's charge increment plus its affected baseline
is exactly the scalar root charges and remaining piece-size charges. -/
theorem selectedRootPlan_local_charge [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (choice : GlobalChoice h) (hca : c ≠ a) (hcb : c ≠ b)
    (hN : (rootNeighbours FX X v c).Nonempty) :
    hamCompletionCharge (selectedRootPlan h choice c) X Y -
      hamCompletionCharge (hardCommonOffRootPartial FX FY X Y v) X Y +
      ((∑ U ∈ regularMoveRows FX X v b c,
        (hardCommonOffRootPartial FX FY X Y v).leftResidual U * ham X U) +
      ∑ Z ∈ regularMoveRows FY Y v a c,
        (hardCommonOffRootPartial FX FY X Y v).rightResidual Z * ham Y Z) =
      (rootCharge FX X v c (choice.left c) + rootCharge FY Y v c (choice.right c) +
        (∑ S : RootPiece FX X v c, (S.val.card : ℝ) * componentResidual FX X v c (choice.left c) S.val) +
        ∑ S : RootPiece FY Y v c, (S.val.card : ℝ) * componentResidual FY Y v c (choice.right c) S.val) /
        ((Fintype.card V : ℝ) * Fintype.card C) := by
  have hNY : (rootNeighbours FY Y v c).Nonempty := (h.rootNeighbours_eq hca hcb) ▸ hN
  have hu := choice.left_mem c hN
  have hw := choice.right_mem c hNY
  have heq := PartialCoupling.charge_localize
    (hardCommonOffRootPartial FX FY X Y v) (selectedRootPlan h choice c)
    (regularMoveRows FX X v b c) (regularMoveRows FY Y v a c) hamDrift (ham X) (ham Y)
    (fun U hU => by
      unfold PartialCoupling.leftResidual
      simp_rw [regularRootPartial_eq_common_off_rows h hca hcb _ _ hu hw U _ hU])
    (fun Z hZ => by
      unfold PartialCoupling.rightResidual
      simp_rw [regularRootPartial_eq_common_off_cols h hca hcb _ _ hu hw _ Z hZ])
  unfold hamCompletionCharge
  rw [heq, hardCommon_cost_hamDrift h, sub_zero, selectedRootPlan_cost h choice hca hcb hN,
    selectedRootPlan_rows_sum h choice hca hcb hN, selectedRootPlan_cols_sum h choice hca hcb hN]
  ring

/-- The complete nonempty regular group has at most the paper's exact
per-colour charge, with no supplied capacity or drift hypothesis. -/
theorem regularColour_local_charge_le [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (choice : GlobalChoice h) (hca : c ≠ a) (hcb : c ≠ b)
    (hN : (rootNeighbours FX X v c).Nonempty) :
    hamCompletionCharge (selectedRegularPartial h choice c) X Y -
      hamCompletionCharge (hardCommonOffRootPartial FX FY X Y v) X Y +
      ((∑ U ∈ regularMoveRows FX X v b c,
        (hardCommonOffRootPartial FX FY X Y v).leftResidual U * ham X U) +
      ∑ Z ∈ regularMoveRows FY Y v a c,
        (hardCommonOffRootPartial FX FY X Y v).rightResidual Z * ham Y Z) ≤
      canonicalColourCharge h hca hcb (choice.left c) (choice.right c) / ((Fintype.card V : ℝ) * Fintype.card C) := by
  have hb := selectedRootPlan_local_charge h choice hca hcb hN
  have hs := regularColour_incidence_charge_le h choice hca hcb
  rw [selectedRegularPartial, if_pos hN]
  simp only [canonicalColourCharge, if_pos hN, canonicalOffRootCharge, add_div, sub_div]
  simp only [add_div] at hb
  linarith

/-- A colour absent at the neighbours gives the exact negative singleton
charge after its two separate root-move charges are cancelled. -/
theorem singletonColour_local_charge [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (choice : GlobalChoice h) (hca : c ≠ a) (hcb : c ≠ b)
    (hN : rootNeighbours FX X v c = ∅) :
    hamCompletionCharge (selectedRegularPartial h choice c) X Y -
      hamCompletionCharge (hardCommonOffRootPartial FX FY X Y v) X Y +
      ((∑ U ∈ regularMoveRows FX X v b c,
        (hardCommonOffRootPartial FX FY X Y v).leftResidual U * ham X U) +
      ∑ Z ∈ regularMoveRows FY Y v a c,
        (hardCommonOffRootPartial FX FY X Y v).rightResidual Z * ham Y Z) =
      canonicalColourCharge h hca hcb (choice.left c) (choice.right c) / ((Fintype.card V : ℝ) * Fintype.card C) := by
  have hNY : rootNeighbours FY Y v c = ∅ := (h.rootNeighbours_eq hca hcb).symm.trans hN
  have hL : ham X (flipConfiguration X (flipSet FX.graph X v c) (X v) c) = 1 := by
    rw [ham_comm, ham_flip_eq_card (by rwa [h.X_root]),
      root_flipSet_singleton_of_no_neighbours FX X v c (by rwa [h.X_root]) hN]
    simp only [Finset.card_singleton, Nat.cast_one]
  have hR : ham Y (flipConfiguration Y (flipSet FY.graph Y v c) (Y v) c) = 1 := by
    rw [ham_comm, ham_flip_eq_card (by rwa [h.Y_root]),
      root_flipSet_singleton_of_no_neighbours FY Y v c (by rwa [h.Y_root]) hNY]
    simp only [Finset.card_singleton, Nat.cast_one]
  have hd : hamDrift (flipConfiguration X (flipSet FX.graph X v c) (X v) c)
      (flipConfiguration Y (flipSet FY.graph Y v c) (Y v) c) = -1 := by
    rw [hamDrift, singleton_regular_coalesces h hca hcb hN, ham_self]
    norm_num
  have hc := PartialCoupling.charge_eq_add_point
    (hardCommonOffRootPartial FX FY X Y v) (selectedRegularPartial h choice c)
    _ _ _ (singletonRegularPartial_full h choice hca hcb hN) hamDrift (ham X) (ham Y)
  rw [hd, hL, hR] at hc
  have hm := singleton_regular_mass h hca hcb hN
  simp only [regularMoveRows, hN, hNY, Finset.image_empty, Finset.insert_empty,
    Finset.sum_singleton, regular_root_common_leftResidual h hca,
    regular_root_common_rightResidual h hcb, hL, hR, hm.1, hm.2, mul_one]
  unfold hamCompletionCharge
  rw [hc]
  simp only [canonicalColourCharge, hN, Finset.not_nonempty_empty, if_false, neg_div]
  ring

/-- Every actual selected regular-colour plan satisfies the scalar charge
bound, including colours with no incident neighbour. -/
theorem selectedRegular_local_charge_le [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (choice : GlobalChoice h) (hca : c ≠ a) (hcb : c ≠ b) :
    hamCompletionCharge (selectedRegularPartial h choice c) X Y -
      hamCompletionCharge (hardCommonOffRootPartial FX FY X Y v) X Y +
      ((∑ U ∈ regularMoveRows FX X v b c,
        (hardCommonOffRootPartial FX FY X Y v).leftResidual U * ham X U) +
      ∑ Z ∈ regularMoveRows FY Y v a c,
        (hardCommonOffRootPartial FX FY X Y v).rightResidual Z * ham Y Z) ≤
      canonicalColourCharge h hca hcb (choice.left c) (choice.right c) / ((Fintype.card V : ℝ) * Fintype.card C) := by
  by_cases hN : (rootNeighbours FX X v c).Nonempty
  · exact regularColour_local_charge_le h choice hca hcb hN
  · exact (singletonColour_local_charge h choice hca hcb (Finset.not_nonempty_iff_eq_empty.mp hN)).le

theorem selectedRegular_charge_baseline_le [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (choice : GlobalChoice h) (hca : c ≠ a) (hcb : c ≠ b) :
    hamCompletionCharge (selectedRegularPartial h choice c) X Y -
      hamCompletionCharge (hardCommonOffRootPartial FX FY X Y v) X Y +
      regularBaseline FX FY X Y v c ≤
      canonicalColourCharge h hca hcb (choice.left c) (choice.right c) / ((Fintype.card V : ℝ) * Fintype.card C) := by
  simpa only [regularBaseline, h.X_root, h.Y_root] using
    selectedRegular_local_charge_le h choice hca hcb

end
end ZeroFreeness.Appendix.CV

end

/-! ### Transplanted module `ZeroFreeness.Coupling.Vigoda.RootColourCharge` (`ZeroFreeness/Coupling/Vigoda/RootColourCharge.lean`) -/

section

/-! Root-colour charges computed from the actual hard transition laws. -/
namespace ZeroFreeness
open PottsCI PottsCI.Vigoda PottsCI.FinDist RootComponentGeometry
attribute [local instance] Classical.propDecidable
noncomputable section
variable {V C : Type*} [Fintype V] [Fintype C] [Nonempty V] [Nonempty C]
local instance rootColourChargeColouringDecEq : DecidableEq (V → C) := Classical.decEq _

/-- Distinct affected off-root outputs in the first root-colour group. -/
def rootColourOffRows (FX FY : HardListInstance V C) (X Y : V → C) (v : V) :
    Finset (V → C) :=
  ((rootNeighbours FY Y v (X v)).image
    (fun u => flipConfiguration X (flipSet FX.graph X u (Y v)) (X u) (Y v))).filter
      (fun U => U v = X v)

omit [Fintype C] [Nonempty V] [Nonempty C] in
lemma rootColourPartner_of_card_ne_one
    (FX FY : HardListInstance V C) (X Y : V → C) (v : V)
    (hn : (rootNeighbours FY Y v (X v)).card ≠ 1) :
    rootColourPartner FX FY X Y v = X := by
  apply dif_neg
  intro hp
  apply hn
  have hc := congrArg Finset.card hp.choose_spec.1
  exact hc.trans (Finset.card_singleton _)

omit [Nonempty V] [Nonempty C] in
lemma rootColourOffRows_single
    {FX FY : HardListInstance V C} {X Y : V → C} {v u : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b)
    (hn : rootNeighbours FY Y v a = {u}) (hv : v ∉ flipSet FX.graph X u b) :
    rootColourOffRows FX FY X Y v =
      {flipConfiguration X (flipSet FX.graph X u b) (X u) b} := by
  have hp : flipConfiguration X (flipSet FX.graph X u b) (X u) b v = X v :=
    flipConfiguration_of_not_mem hv
  simp only [rootColourOffRows, h.X_root, hn, h.Y_root, Finset.image_singleton,
    Finset.filter_singleton, show flipConfiguration X (flipSet FX.graph X u b) (X u) b v = a
      from hp.trans h.X_root, if_true]

omit [Nonempty V] [Nonempty C] in
lemma rootColourOffRows_single_shared
    {FX FY : HardListInstance V C} {X Y : V → C} {v u : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b)
    (hn : rootNeighbours FY Y v a = {u}) (hv : v ∈ flipSet FX.graph X u b) :
    rootColourOffRows FX FY X Y v = ∅ := by
  have hu : u ∈ rootNeighbours FY Y v a := by rw [hn]; simp only [Finset.mem_singleton]
  have hXu : X u = a := (h.agree_off_root u (rootNeighbour_ne_root hu)).trans
    (mem_rootNeighbours.mp hu).2
  have hp : flipConfiguration X (flipSet FX.graph X u b) (X u) b v ≠ a := by
    rw [← h.X_root]
    exact (flipConfiguration_ne_iff (by simpa only [hXu] using h.colours_ne.symm) v).mpr hv
  simp only [rootColourOffRows, h.X_root, hn, h.Y_root, Finset.image_singleton,
    Finset.filter_singleton, if_neg hp]

omit [Fintype C] [Nonempty V] [Nonempty C] in
lemma rootColourPartner_single_shared
    {FX FY : HardListInstance V C} {X Y : V → C} {v u : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b)
    (hn : rootNeighbours FY Y v a = {u}) (hv : v ∈ flipSet FX.graph X u b) :
    rootColourPartner FX FY X Y v = X := by
  apply dif_neg
  rintro ⟨w, hw, hnot⟩
  have hw' : rootNeighbours FY Y v a = {w} := by simpa only [h.X_root] using hw
  have huw : u = w := Finset.singleton_inj.mp (hn.symm.trans hw')
  apply hnot
  simpa only [← huw, h.Y_root] using hv

end
end ZeroFreeness

end

/-! ### Transplanted module `ZeroFreeness.Coupling.CV.RootColourCharge` (`ZeroFreeness/Coupling/CV/RootColourCharge.lean`) -/

section

/-! Root-colour charges and profile bounds for the actual CV transitions. -/
namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda PottsCI.FinDist RootComponentGeometry
attribute [local instance] Classical.propDecidable
noncomputable section
variable {V C : Type*} [Fintype V] [Fintype C] [Nonempty V] [Nonempty C]
local instance cvRootColourChargeDecEq : DecidableEq (V → C) := Classical.decEq _

def scaledMoveMass (F : HardListInstance V C) (X : V → C) (u : V) (c : C) : ℝ :=
  ((Fintype.card V : ℝ) * Fintype.card C) *
    (hardStep F X).w (flipConfiguration X (flipSet F.graph X u c) (X u) c)

lemma scaledMoveMass_of_allowed (F : HardListInstance V C) (X : V → C)
    (u : V) (c : C) (hc : c ≠ X u)
    (ha : flipAllowed F (flipSet F.graph X u c)
      (flipConfiguration X (flipSet F.graph X u c) (X u) c)) :
    scaledMoveMass F X u c = mass (flipSet F.graph X u c).card := by
  unfold scaledMoveMass
  rw [hardStep_component_mass F X u c hc ha]
  field_simp

lemma scaledMoveMass_of_blocked (F : HardListInstance V C) (X : V → C)
    (hX : F.IsProper X) (u : V) (c : C)
    (ha : ¬ flipAllowed F (flipSet F.graph X u c)
      (flipConfiguration X (flipSet F.graph X u c) (X u) c)) :
    scaledMoveMass F X u c = 0 := by
  simp only [scaledMoveMass, hardStep_blocked_component_mass F X hX u c ha, mul_zero]

lemma scaledMoveMass_size_bound (F : HardListInstance V C) (X : V → C)
    (hX : F.IsProper X) (u : V) (c : C) (hc : c ≠ X u) :
    ((flipSet F.graph X u c).card : ℝ) * scaledMoveMass F X u c ≤ 1 := by
  by_cases ha : flipAllowed F (flipSet F.graph X u c)
      (flipConfiguration X (flipSet F.graph X u c) (X u) c)
  · rw [scaledMoveMass_of_allowed F X u c hc ha]
    exact size_mass_le_one _
  · rw [scaledMoveMass_of_blocked F X hX u c ha]
    norm_num

lemma root_colour_holding_charge_le
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) :
    (ham X (flipConfiguration Y (flipSet FY.graph Y v a) (Y v) a) - 1) *
      scaledMoveMass FY Y v a ≤ 22 / 125 := by
  rw [root_colour_holding_ham h]
  by_cases ha : flipAllowed FY (flipSet FY.graph Y v a)
      (flipConfiguration Y (flipSet FY.graph Y v a) (Y v) a)
  · rw [scaledMoveMass_of_allowed FY Y v a
      (by simpa only [h.Y_root] using h.colours_ne) ha]
    exact sub_two_size_mass_le _
  · rw [scaledMoveMass_of_blocked FY Y h.properY v a ha]
    norm_num

/-- Exact-profile charge for the special coalescing root/piece match.
Both feasibility bits are obtained from the real list tests. -/
theorem root_colour_single_charge_le
    {FX FY : HardListInstance V C} {X Y : V → C} {v u : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b)
    (hn : rootNeighbours FY Y v a = {u}) (hv : v ∉ flipSet FX.graph X u b)
    (hl : a ∈ FY.list v) :
    ((flipSet FX.graph X u b).card : ℝ) * scaledMoveMass FX X u b -
      (((flipSet FX.graph X u b).card : ℝ) + 1) * scaledMoveMass FY Y v a ≤ 44 / 125 := by
  have hu : u ∈ rootNeighbours FY Y v a := by rw [hn]; simp only [Finset.mem_singleton]
  have hXu : X u = a := (h.agree_off_root u (rootNeighbour_ne_root hu)).trans
    (mem_rootNeighbours.mp hu).2
  have hcard : (flipSet FY.graph Y v a).card = (flipSet FX.graph X u b).card + 1 := by
    rw [root_colour_single_piece h hn hv, Finset.card_insert_of_notMem hv]
  by_cases ha : flipAllowed FX (flipSet FX.graph X u b)
      (flipConfiguration X (flipSet FX.graph X u b) (X u) b)
  · have hb := (root_colour_single_allowed_iff h hn hv).mpr ⟨hl, ha⟩
    rw [scaledMoveMass_of_allowed FX X u b (by simpa only [hXu] using h.colours_ne.symm) ha,
      scaledMoveMass_of_allowed FY Y v a (by simpa only [h.Y_root] using h.colours_ne) hb,
      hcard]
    simpa only [Nat.cast_add, Nat.cast_one] using
      root_colour_one_neighbour (flipSet FX.graph X u b).card
  · have hb : ¬ flipAllowed FY (flipSet FY.graph Y v a)
        (flipConfiguration Y (flipSet FY.graph Y v a) (Y v) a) :=
      fun hh => ha ((root_colour_single_allowed_iff h hn hv).mp hh).2
    rw [scaledMoveMass_of_blocked FX X h.properX u b ha,
      scaledMoveMass_of_blocked FY Y h.properY v a hb]
    norm_num

def rootColourOffCharge (FX FY : HardListInstance V C) (X Y : V → C) (v : V) : ℝ :=
  ∑ U ∈ rootColourOffRows FX FY X Y v,
    ham X U * (((Fintype.card V : ℝ) * Fintype.card C) * (hardStep FX X).w U)

/-- Size charges on the unmatched off-root moves, plus the actual root
match drift, minus the consumed partner's size charge. -/
def rootColourCharge (FX FY : HardListInstance V C) (X Y : V → C) (v : V) : ℝ :=
  let SY := flipConfiguration Y (flipSet FY.graph Y v (X v)) (Y v) (X v)
  let P := rootColourPartner FX FY X Y v
  rootColourOffCharge FX FY X Y v +
    (ham P SY - 1 - ham X P) * scaledMoveMass FY Y v (X v)

lemma rootColourOffCharge_le_degree
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) :
    rootColourOffCharge FX FY X Y v ≤ (rootNeighbours FY Y v a).card := by
  have hterm (U : V → C) (hU : U ∈ rootColourOffRows FX FY X Y v) :
      ham X U * (((Fintype.card V : ℝ) * Fintype.card C) * (hardStep FX X).w U) ≤ 1 := by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hU).1
    have huv : u ≠ v := rootNeighbour_ne_root hu
    have hXu : X u = a := (h.agree_off_root u huv).trans
      ((mem_rootNeighbours.mp hu).2.trans h.X_root)
    have hc : Y v ≠ X u := by rw [h.Y_root, hXu]; exact h.colours_ne.symm
    rw [ham_comm X, ham_flip_eq_card hc]
    exact scaledMoveMass_size_bound FX X h.properX u (Y v) hc
  calc
    rootColourOffCharge FX FY X Y v ≤ ∑ _U ∈ rootColourOffRows FX FY X Y v, (1 : ℝ) :=
      Finset.sum_le_sum (fun U hU => hterm U hU)
    _ = (rootColourOffRows FX FY X Y v).card := by simp only [Finset.sum_const, nsmul_eq_mul,
        mul_one]
    _ ≤ (rootNeighbours FY Y v a).card := by
      apply Nat.cast_le.mpr
      exact (Finset.card_filter_le _ _).trans (by
        simpa only [h.X_root] using Finset.card_image_le
          (s := rootNeighbours FY Y v (X v))
          (f := fun u => flipConfiguration X (flipSet FX.graph X u (Y v)) (X u) (Y v)))

lemma rootColourCharge_single_le
    {FX FY : HardListInstance V C} {X Y : V → C} {v u : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b)
    (hn : rootNeighbours FY Y v a = {u}) (hv : v ∉ flipSet FX.graph X u b)
    (hl : a ∈ FY.list v) : rootColourCharge FX FY X Y v ≤ 44 / 125 := by
  have hu : u ∈ rootNeighbours FY Y v a := by rw [hn]; simp only [Finset.mem_singleton]
  have hXu : X u = a := (h.agree_off_root u (rootNeighbour_ne_root hu)).trans
    (mem_rootNeighbours.mp hu).2
  have hc : b ≠ X u := by rw [hXu]; exact h.colours_ne.symm
  simp only [rootColourCharge, rootColourOffCharge, rootColourOffRows_single h hn hv,
    Finset.sum_singleton, rootColourPartner_of_single h hn hv, h.X_root]
  rw [← root_colour_single_coalesces h hn hv, ham_self, ham_comm X, ham_flip_eq_card hc]
  change (↑(flipSet FX.graph X u b).card) * scaledMoveMass FX X u b +
      (0 - 1 - ↑(flipSet FX.graph X u b).card) * scaledMoveMass FY Y v a ≤ _
  have hb := root_colour_single_charge_le h hn hv hl
  linarith

lemma rootColourCharge_single_shared_le
    {FX FY : HardListInstance V C} {X Y : V → C} {v u : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b)
    (hn : rootNeighbours FY Y v a = {u}) (hv : v ∈ flipSet FX.graph X u b) :
    rootColourCharge FX FY X Y v ≤ 22 / 125 := by
  simpa only [rootColourCharge, rootColourOffCharge, rootColourOffRows_single_shared h hn hv,
    Finset.sum_empty, rootColourPartner_single_shared h hn hv, h.X_root, ham_self,
    sub_zero, zero_add] using root_colour_holding_charge_le h

lemma rootColourCharge_zero_neighbours
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b)
    (hn : rootNeighbours FY Y v a = ∅) (hl : a ∈ FY.list v) :
    rootColourCharge FX FY X Y v = -1 := by
  have hset : flipSet FY.graph Y v a = {v} := by
    rw [root_flipSet_eq FY Y v a (by simpa only [h.Y_root] using h.colours_ne)]
    simp only [rootFamily, hn, Finset.image_empty, Finset.biUnion_empty, Finset.insert_empty]
  have hout : flipConfiguration Y (flipSet FY.graph Y v a) (Y v) a = X := by
    funext w
    by_cases hw : w = v
    · subst w
      rw [flipConfiguration_at_start, h.X_root]
    · have hnw : w ∉ flipSet FY.graph Y v a := by simpa only [hset, Finset.mem_singleton] using hw
      rw [flipConfiguration_of_not_mem hnw]
      exact (h.agree_off_root w hw).symm
  have ha : flipAllowed FY (flipSet FY.graph Y v a)
      (flipConfiguration Y (flipSet FY.graph Y v a) (Y v) a) := by
    intro w hw
    have hwv : w = v := by simpa only [hset, Finset.mem_singleton] using hw
    subst w
    rwa [flipConfiguration_at_start]
  have hrate : scaledMoveMass FY Y v a = 1 := by
    rw [scaledMoveMass_of_allowed FY Y v a
      (by simpa only [h.Y_root] using h.colours_ne) ha, hset, Finset.card_singleton]
    rfl
  have hpart : rootColourPartner FX FY X Y v = X :=
    rootColourPartner_of_card_ne_one FX FY X Y v (by simp only [h.X_root, hn, Finset.card_empty]; omega)
  simp only [rootColourCharge, rootColourOffCharge, rootColourOffRows, h.X_root, hn,
    Finset.image_empty, Finset.filter_empty, Finset.sum_empty, hpart, hout, hrate, ham_self]
  norm_num

theorem rootColourCharge_le
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) :
    rootColourCharge FX FY X Y v ≤
      bulk * (rootNeighbours FY Y v a).card - (if a ∈ FY.list v then 1 else 0) := by
  unfold bulk
  by_cases hl : a ∈ FY.list v
  · rw [if_pos hl]
    by_cases hzero : (rootNeighbours FY Y v a).card = 0
    · have hn := Finset.card_eq_zero.mp hzero
      rw [rootColourCharge_zero_neighbours h hn hl, hzero]
      norm_num
    · by_cases hone : (rootNeighbours FY Y v a).card = 1
      · obtain ⟨u, hn⟩ := Finset.card_eq_one.mp hone
        rw [hone]
        by_cases hv : v ∈ flipSet FX.graph X u b
        · have hb := rootColourCharge_single_shared_le h hn hv
          norm_num
          linarith
        · have hb := rootColourCharge_single_le h hn hv hl
          norm_num
          linarith
      · have hpart : rootColourPartner FX FY X Y v = X :=
          rootColourPartner_of_card_ne_one FX FY X Y v (by simpa only [h.X_root] using hone)
        have hb := root_colour_holding_charge_le h
        have hoff := rootColourOffCharge_le_degree h
        have hn : (2 : ℝ) ≤ (rootNeighbours FY Y v a).card := by exact_mod_cast (show 2 ≤ (rootNeighbours FY Y v a).card by omega)
        simp only [rootColourCharge, hpart, ham_self, sub_zero, h.X_root]
        linarith
  · rw [if_neg hl, sub_zero]
    have ha : ¬ flipAllowed FY (flipSet FY.graph Y v a)
        (flipConfiguration Y (flipSet FY.graph Y v a) (Y v) a) := by
      intro ha
      have hv := ha v self_mem_flipSet
      rw [flipConfiguration_at_start] at hv
      exact hl hv
    simp only [rootColourCharge, h.X_root,
      scaledMoveMass_of_blocked FY Y h.properY v a ha, mul_zero, add_zero]
    have hoff := rootColourOffCharge_le_degree h
    have hn : 0 ≤ ((rootNeighbours FY Y v a).card : ℝ) := by positivity
    linarith

end
end ZeroFreeness.Appendix.CV

end

/-! ### Transplanted module `ZeroFreeness.Coupling.CV.RootCost` (`ZeroFreeness/Coupling/CV/RootCost.lean`) -/

section

/-! Exact signed cost accounting for the two actual root-colour matches. -/
namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.FinDist PottsCI.Vigoda
attribute [local instance] Classical.propDecidable
noncomputable section
variable {V C : Type*} [Fintype V] [Fintype C] [Nonempty V] [Nonempty C]
local instance cvRootCostConfigDecEq : DecidableEq (V → C) := Classical.decEq _

def rootBaseline (FX FY : HardListInstance V C) (X Y : V → C) (v : V) : ℝ :=
  let SY := flipConfiguration Y (flipSet FY.graph Y v (X v)) (Y v) (X v)
  rootColourOffCharge FX FY X Y v / ((Fintype.card V : ℝ) * Fintype.card C) +
    ham Y SY * (hardStep FY Y).w SY

def rootPointCorrection (FX FY : HardListInstance V C) (X Y : V → C) (v : V) : ℝ :=
  let SY := flipConfiguration Y (flipSet FY.graph Y v (X v)) (Y v) (X v)
  (hardStep FY Y).w SY * hamDefect X Y (rootColourPartner FX FY X Y v) SY

/-- Baseline size charges plus the exact prescribed match correction
are precisely the root-colour charge in probability units. -/
theorem rootBaseline_add_correction (FX FY : HardListInstance V C)
    (X Y : V → C) (v : V) :
    rootBaseline FX FY X Y v + rootPointCorrection FX FY X Y v =
      rootColourCharge FX FY X Y v / ((Fintype.card V : ℝ) * Fintype.card C) := by
  have hN : ((Fintype.card V : ℝ) * Fintype.card C) ≠ 0 := by positivity
  unfold rootBaseline rootPointCorrection rootColourCharge scaledMoveMass hamDefect
  field_simp
  ring

/-- The full constructed matrix adds exactly two root-colour corrections
to the already assembled regular-colour completion charge. -/
theorem fullHard_charge_eq
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) (choice : GlobalChoice h) :
    hamCompletionCharge (fullHardPartial h choice) X Y =
      hamCompletionCharge (globalRegularPartial h choice) X Y +
        rootPointCorrection FX FY X Y v + rootPointCorrection FY FX Y X v := by
  have hc : (fullHardPartial h choice).cost (hamDefect X Y) =
      (globalRegularPartial h choice).cost (hamDefect X Y) +
        rootPointCorrection FX FY X Y v + rootPointCorrection FY FX Y X v := by
    simp only [PartialCoupling.cost, fullHardPartial_w h choice, add_mul, Finset.sum_add_distrib]
    simp only [ite_mul, zero_mul, ite_and]
    simp only [Finset.sum_ite_irrel, Finset.sum_const_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    dsimp only [rootPointCorrection]
    congr 1
    unfold hamDefect
    rw [ham_comm
      (flipConfiguration X (flipSet FX.graph X v (Y v)) (X v) (Y v))]
    ring
  change _ + _ + (fullHardPartial h choice).cost (hamDefect X Y) = _
  rw [hc]
  unfold hamCompletionCharge PartialCoupling.completionCharge
  change _ + _ + ((globalRegularPartial h choice).cost (hamDefect X Y) + _ + _) =
    _ + _ + (globalRegularPartial h choice).cost (hamDefect X Y) + _ + _
  ring

theorem globalRegular_charge_eq
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) (choice : GlobalChoice h) :
    hamCompletionCharge (globalRegularPartial h choice) X Y =
      hamCompletionCharge (hardCommonOffRootPartial FX FY X Y v) X Y +
      ∑ c : RegularColour a b,
        (hamCompletionCharge (selectedRegularPartial h choice c.val) X Y -
          hamCompletionCharge (hardCommonOffRootPartial FX FY X Y v) X Y) := by
  apply PartialCoupling.charge_sum_increments
  intro U Z
  rfl

end
end ZeroFreeness.Appendix.CV

end

/-! ### Transplanted module `ZeroFreeness.Coupling.CV.MoveClassification` (`ZeroFreeness/Coupling/CV/MoveClassification.lean`) -/

section

/-! Exhaustion of positive actual CV common-plan residuals by the concrete
regular and root-colour move groups. -/
namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda RootComponentGeometry
attribute [local instance] Classical.propDecidable
noncomputable section
variable {V C : Type*} [Fintype V] [Fintype C]

/-- Every positive-mass move either changes the root, is fully common,
or is an off-root move whose counterpart contains the root. -/
theorem hardStep_move_root_trichotomy [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) (U : V → C)
    (hU : U ≠ X) (hp : 0 < (hardStep FX X).w U) :
    (∃ c, c ≠ a ∧ U = flipConfiguration X (flipSet FX.graph X v c) (X v) c) ∨
    (∃ u c, c ≠ X u ∧
      flipAllowed FX (flipSet FX.graph X u c)
        (flipConfiguration X (flipSet FX.graph X u c) (X u) c) ∧
      U = flipConfiguration X (flipSet FX.graph X u c) (X u) c ∧
      v ∉ flipSet FX.graph X u c ∧
      (flipSet FX.graph X u c = flipSet FY.graph Y u c ∨
        v ∈ flipSet FY.graph Y u c)) := by
  obtain ⟨u, c, hc, ha, hout⟩ := hardStep_positive_move FX X U hU hp
  by_cases hvX : v ∈ flipSet FX.graph X u c
  · left
    obtain ⟨_, heq⟩ := component_move_from_member FX.graph X u c hc v hvX
    refine ⟨U v, ?_, ?_⟩
    · rw [hout, ← h.X_root]
      exact (flipConfiguration_ne_iff hc v).mpr hvX
    · rw [hout]
      exact heq.symm
  · right
    refine ⟨u, c, hc, ha, hout, hvX, ?_⟩
    by_cases hvY : v ∈ flipSet FY.graph Y u c
    · exact Or.inr hvY
    · exact Or.inl (common_component_sets h u c hvX hvY)

/-- After the common allocation, every positive residual non-holding
row belongs to a root move or to an actual affected-neighbour group.
There is no support-exhaustion assumption in this result. -/
theorem hardCommon_residual_exhaustion [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) (U : V → C) (hU : U ≠ X)
    (hp : 0 < (hardCommonOffRootPartial FX FY X Y v).leftResidual U) :
    (∃ c, c ≠ a ∧ U = flipConfiguration X (flipSet FX.graph X v c) (X v) c) ∨
    (∃ c u, c ≠ b ∧ u ∈ rootNeighbours FY Y v c ∧
      U = flipConfiguration X (flipSet FX.graph X u b) (X u) b ∧
      v ∉ flipSet FX.graph X u b) := by
  let k := hardCommonOffRootPartial FX FY X Y v
  have hpU : 0 < (hardStep FX X).w U := by
    have hn : 0 ≤ ∑ Z, k.w U Z := Finset.sum_nonneg (fun Z _ => k.nonneg U Z)
    change 0 < (hardStep FX X).w U - ∑ Z, k.w U Z at hp
    linarith
  rcases hardStep_move_root_trichotomy h U hU hpU with hroot | ⟨u, c, hc, ha, hout, hv, hm⟩
  · exact Or.inl hroot
  · rcases hm with hcommon | haffected
    · exfalso
      have hfull := hardCommonOffRoot_component_match h u c hc hcommon hv ha
      have hmass := hardStep_component_mass FX X u c hc ha
      rw [← hmass, ← hout] at hfull
      have hle := Finset.single_le_sum (s := Finset.univ)
        (f := fun Z => k.w U Z) (fun Z _ => k.nonneg U Z)
        (Finset.mem_univ (flipConfiguration Y (flipSet FY.graph Y u c) (Y u) c))
      change k.w U _ = (hardStep FX X).w U at hfull
      rw [hfull] at hle
      change 0 < (hardStep FX X).w U - ∑ Z, k.w U Z at hp
      linarith
    · obtain ⟨d, w, hdb, hw, heq, hvw⟩ :=
        affected_component_from_neighbour h u c hc hv haffected
      exact Or.inr ⟨d, w, hdb, hw, hout.trans heq, hvw⟩

end
end ZeroFreeness.Appendix.CV

end

/-! ### Transplanted module `ZeroFreeness.Coupling.CV.BaselinePartition` (`ZeroFreeness/Coupling/CV/BaselinePartition.lean`) -/

section

/-! The true residual support is partitioned by colour. Consequently
the common matching's entire completion charge is the sum of the local
baseline charges, with zero holding contribution. -/
namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda PottsCI.FinDist RootComponentGeometry
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C] [Nonempty V] [Nonempty C]
local instance cvBaselinePartitionConfigDecEq : DecidableEq (V → C) := Classical.decEq _

def baselineRootRows (FX FY : HardListInstance V C) (X Y : V → C) (v : V) :
    Finset (V → C) :=
  insert (flipConfiguration X (flipSet FX.graph X v (Y v)) (X v) (Y v))
    (rootColourOffRows FX FY X Y v)

lemma rootColourOffRows_not_regular
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (_hcb : c ≠ b)
    {U : V → C} (hU : U ∈ rootColourOffRows FX FY X Y v) :
    U ∉ regularMoveRows FX X v b c := by
  have hr := (Finset.mem_filter.mp hU).2
  obtain ⟨u, hu, hmove⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hU).1
  have hXu : X u = a := (h.agree_off_root u (rootNeighbour_ne_root hu)).trans
    ((mem_rootNeighbours.mp hu).2.trans h.X_root)
  intro hm
  rcases (mem_regularMoveRows FX X v b c U).mp hm with heq | ⟨w, hw, heq⟩
  · have he := congrFun heq v
    rw [flipConfiguration_at_start, hr, h.X_root] at he
    exact hca he.symm
  · have heq' : flipConfiguration X (flipSet FX.graph X u b) (X u) b =
        flipConfiguration X (flipSet FX.graph X w b) (X w) b := by
      simpa only [h.Y_root] using hmove.trans heq
    exact hca (component_move_colour_unique FX.graph X u w b a c hXu
      (mem_rootNeighbours.mp hw).2 h.colours_ne heq').symm

lemma baselineRootRows_disjoint_regular
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b) :
    Disjoint (baselineRootRows FX FY X Y v) (regularMoveRows FX X v b c) := by
  apply Finset.disjoint_left.mpr
  intro U hU hreg
  rcases Finset.mem_insert.mp hU with rfl | hoff
  · exact oppositeRootMove_not_regular h hca hcb (by simpa only [h.Y_root] using hreg)
  · exact rootColourOffRows_not_regular h hca hcb hoff hreg

lemma baselineRootRows_disjoint_allRegular
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) :
    Disjoint (baselineRootRows FX FY X Y v) (allRegularRows FX X v a b) := by
  apply Finset.disjoint_left.mpr
  intro U hU hreg
  obtain ⟨c, _, hc⟩ := Finset.mem_biUnion.mp hreg
  exact Finset.disjoint_left.mp
    (baselineRootRows_disjoint_regular h c.property.1 c.property.2) hU hc

/-- Every nonzero residual move-size term belongs to exactly one colour
block. This is derived from the concrete transition support. -/
theorem common_left_baseline_support
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) (U : V → C)
    (hU : U ∉ baselineRootRows FX FY X Y v ∪ allRegularRows FX X v a b) :
    (hardCommonOffRootPartial FX FY X Y v).leftResidual U * ham X U = 0 := by
  by_cases heq : U = X
  · simp only [heq, ham_self, mul_zero]
  by_cases hz : (hardCommonOffRootPartial FX FY X Y v).leftResidual U = 0
  · rw [hz, zero_mul]
  have hp := lt_of_le_of_ne
    ((hardCommonOffRootPartial FX FY X Y v).leftResidual_nonneg U) (Ne.symm hz)
  exfalso
  apply hU
  rcases hardCommon_residual_exhaustion h U heq hp with
    ⟨c, hca, hout⟩ | ⟨c, u, hcb, hu, hout, hv⟩
  · by_cases hcb : c = b
    · apply Finset.mem_union_left
      apply Finset.mem_insert.mpr
      left
      simpa only [h.Y_root, hcb] using hout
    · apply Finset.mem_union_right
      exact Finset.mem_biUnion.mpr ⟨⟨c, hca, hcb⟩, Finset.mem_univ _,
        (mem_regularMoveRows FX X v b c U).mpr (Or.inl hout)⟩
  · by_cases hca : c = a
    · apply Finset.mem_union_left
      apply Finset.mem_insert.mpr
      right
      apply Finset.mem_filter.mpr
      constructor
      · apply Finset.mem_image.mpr
        refine ⟨u, ?_, ?_⟩
        · simpa only [h.X_root, hca] using hu
        · simpa only [h.Y_root] using hout.symm
      · rw [hout, flipConfiguration_of_not_mem hv]
    · apply Finset.mem_union_right
      have huX : u ∈ rootNeighbours FX X v c := (h.rootNeighbours_eq hca hcb).symm ▸ hu
      exact Finset.mem_biUnion.mpr ⟨⟨c, hca, hcb⟩, Finset.mem_univ _,
        (mem_regularMoveRows FX X v b c U).mpr (Or.inr ⟨u, huX, hout⟩)⟩

lemma rootColourOffRows_common_leftResidual
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) {U : V → C}
    (hU : U ∈ rootColourOffRows FX FY X Y v) :
    (hardCommonOffRootPartial FX FY X Y v).leftResidual U = (hardStep FX X).w U := by
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hU).1
  have hbad := regular_piece_inverse_improper h.symm u hu
  rw [h.Y_root]
  unfold PartialCoupling.leftResidual
  simp only [hardCommonOffRoot_row_zero_of_improper FX FY X Y v h.properY _ hbad,
    Finset.sum_const_zero, sub_zero]

lemma rootMove_not_rootColourOffRows
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) :
    flipConfiguration X (flipSet FX.graph X v (Y v)) (X v) (Y v) ∉
      rootColourOffRows FX FY X Y v := by
  intro hm
  have he := (Finset.mem_filter.mp hm).2
  rw [flipConfiguration_at_start, h.X_root, h.Y_root] at he
  exact h.colours_ne he.symm

lemma baselineRootRows_sum
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) :
    (∑ U ∈ baselineRootRows FX FY X Y v,
      (hardCommonOffRootPartial FX FY X Y v).leftResidual U * ham X U) =
      rootColourOffCharge FX FY X Y v / ((Fintype.card V : ℝ) * Fintype.card C) +
        ham X (flipConfiguration X (flipSet FX.graph X v (Y v)) (X v) (Y v)) *
          (hardStep FX X).w (flipConfiguration X (flipSet FX.graph X v (Y v)) (X v) (Y v)) := by
  rw [baselineRootRows, Finset.sum_insert (rootMove_not_rootColourOffRows h)]
  have hr := regular_root_common_leftResidual h (c := Y v)
    (by rw [h.Y_root]; exact h.colours_ne.symm)
  rw [hr]
  have hs : (∑ U ∈ rootColourOffRows FX FY X Y v,
      (hardCommonOffRootPartial FX FY X Y v).leftResidual U * ham X U) =
      rootColourOffCharge FX FY X Y v / ((Fintype.card V : ℝ) * Fintype.card C) := by
    rw [rootColourOffCharge, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro U hU
    rw [rootColourOffRows_common_leftResidual h hU]
    have hN : ((Fintype.card V : ℝ) * Fintype.card C) ≠ 0 := by positivity
    field_simp
  rw [hs]
  ring

theorem common_left_baseline_partition
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) :
    (∑ U, (hardCommonOffRootPartial FX FY X Y v).leftResidual U * ham X U) =
      (∑ c : RegularColour a b, ∑ U ∈ regularMoveRows FX X v b c.val,
        (hardCommonOffRootPartial FX FY X Y v).leftResidual U * ham X U) +
      rootColourOffCharge FX FY X Y v / ((Fintype.card V : ℝ) * Fintype.card C) +
        ham X (flipConfiguration X (flipSet FX.graph X v (Y v)) (X v) (Y v)) *
          (hardStep FX X).w (flipConfiguration X (flipSet FX.graph X v (Y v)) (X v) (Y v)) := by
  have hs : (∑ U, (hardCommonOffRootPartial FX FY X Y v).leftResidual U * ham X U) =
      ∑ U ∈ baselineRootRows FX FY X Y v ∪ allRegularRows FX X v a b,
        (hardCommonOffRootPartial FX FY X Y v).leftResidual U * ham X U := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro U _ hU
    exact common_left_baseline_support h U hU
  rw [hs, Finset.sum_union (baselineRootRows_disjoint_allRegular h), baselineRootRows_sum h]
  have hdis : (↑(Finset.univ : Finset (RegularColour a b)) : Set (RegularColour a b)).PairwiseDisjoint
      (fun c => regularMoveRows FX X v b c.val) := by
    intro c _ d _ hcd
    exact regularMoveRows_disjoint h c.property.1 c.property.2 d.property.1 d.property.2
      (fun he => hcd (Subtype.ext he))
  rw [allRegularRows, Finset.sum_biUnion hdis]
  ring

lemma common_rightResidual_eq_swapped_left
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) (Z : V → C) :
    (hardCommonOffRootPartial FX FY X Y v).rightResidual Z =
      (hardCommonOffRootPartial FY FX Y X v).leftResidual Z := by
  unfold PartialCoupling.rightResidual PartialCoupling.leftResidual
  simp only [hardCommonOffRoot_transpose_w h]

lemma sum_regularColour_swap (a b : C) (f : C → ℝ) :
    (∑ c : RegularColour b a, f c.val) = ∑ c : RegularColour a b, f c.val := by
  let e : RegularColour b a ≃ RegularColour a b :=
    { toFun := fun c => ⟨c.val, c.property.2, c.property.1⟩
      invFun := fun c => ⟨c.val, c.property.2, c.property.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

theorem common_right_baseline_partition
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) :
    (∑ Z, (hardCommonOffRootPartial FX FY X Y v).rightResidual Z * ham Y Z) =
      (∑ c : RegularColour a b, ∑ Z ∈ regularMoveRows FY Y v a c.val,
        (hardCommonOffRootPartial FX FY X Y v).rightResidual Z * ham Y Z) +
      rootColourOffCharge FY FX Y X v / ((Fintype.card V : ℝ) * Fintype.card C) +
        ham Y (flipConfiguration Y (flipSet FY.graph Y v (X v)) (Y v) (X v)) *
          (hardStep FY Y).w (flipConfiguration Y (flipSet FY.graph Y v (X v)) (Y v) (X v)) := by
  simp only [common_rightResidual_eq_swapped_left h]
  rw [common_left_baseline_partition h.symm]
  congr 2
  exact sum_regularColour_swap a b (fun c => ∑ Z ∈ regularMoveRows FY Y v a c,
    (hardCommonOffRootPartial FY FX Y X v).leftResidual Z * ham Y Z)

/-- Every pair in the common matching still differs at exactly the root,
so this part of the actual coupling has zero signed drift cost. -/
theorem hardCommonOffRoot_cost_hamDrift
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) :
    (hardCommonOffRootPartial FX FY X Y v).cost hamDrift = 0 := by
  have hz (U Z : V → C) :
      (hardCommonOffRootPartial FX FY X Y v).w U Z * hamDrift U Z = 0 := by
    by_cases hm : U v = X v ∧ U ≠ X ∧ Z = replaceRoot U v (Y v)
    · have heq : (Finset.univ.filter fun w => U w ≠ replaceRoot U v (Y v) w) = {v} := by
        ext w
        by_cases hw : w = v
        · subst w
          simp only [h.Y_root, ne_eq, Finset.mem_filter, Finset.mem_univ, hm.1, h.X_root,
              replaceRoot_at_root, h.colours_ne, not_false_eq_true, and_self, Finset.mem_singleton]
        · simp only [ne_eq, Finset.mem_filter, Finset.mem_univ, replaceRoot_off_root _ _ _ _ hw,
            not_true_eq_false, and_false, Finset.mem_singleton, hw]
      have hd : ham U Z = 1 := by
        rw [hm.2.2]
        simp only [ham, hamCard, ne_eq, heq, Finset.card_singleton, Nat.cast_one]
      simp only [hamDrift, hd, sub_self, mul_zero]
    · have hw : (hardCommonOffRootPartial FX FY X Y v).w U Z = 0 := if_neg hm
      rw [hw, zero_mul]
  simp only [PartialCoupling.cost, hz, Finset.sum_const_zero]

/-- Complete baseline accounting for the concrete hard transition rows.
The common component matches have zero drift; all remaining move-size
charges are exactly the regular blocks and the two root-colour baselines. -/
theorem common_hamCompletionCharge_partition
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) :
    hamCompletionCharge (hardCommonOffRootPartial FX FY X Y v) X Y =
      (∑ c : RegularColour a b, regularBaseline FX FY X Y v c.val) +
        rootBaseline FX FY X Y v + rootBaseline FY FX Y X v := by
  rw [hamCompletionCharge, PartialCoupling.completionCharge_eq,
    hardCommonOffRoot_cost_hamDrift h, zero_add,
    common_left_baseline_partition h, common_right_baseline_partition h]
  simp only [regularBaseline, rootBaseline, h.X_root, h.Y_root, Finset.sum_add_distrib]
  ring

end
end ZeroFreeness.Appendix.CV

end

/-! ### Transplanted module `ZeroFreeness.Coupling.CV.CouplingCharge` (`ZeroFreeness/Coupling/CV/CouplingCharge.lean`) -/

section

/-! Hamming drift of the actual full CV coupling, bounded by the derived
sum of its concrete graph-component charges. -/
namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda PottsCI.FinDist RootComponentGeometry
attribute [local instance] Classical.propDecidable
noncomputable section
variable {V C : Type*} [Fintype V] [Fintype C] [Nonempty V] [Nonempty C]
local instance cvCouplingChargeDecEq : DecidableEq (V → C) := Classical.decEq _

def hardColourCharge {FX FY : HardListInstance V C} {X Y : V → C}
    {v : V} {a b : C} (h : RootLocalPair FX FY X Y v a b) (choice : GlobalChoice h) (c : C) : ℝ :=
  if hca : c = a then rootColourCharge FX FY X Y v
  else if hcb : c = b then rootColourCharge FY FX Y X v
  else canonicalColourCharge h hca hcb (choice.left c) (choice.right c)

theorem sum_hardColourCharge_eq
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) (choice : GlobalChoice h) :
    ∑ c : C, hardColourCharge h choice c =
      rootColourCharge FX FY X Y v + rootColourCharge FY FX Y X v +
        ∑ c : {c : C // c ≠ a ∧ c ≠ b},
          canonicalColourCharge h c.property.1 c.property.2 (choice.left c.val) (choice.right c.val) := by
  have heach (c : C) : hardColourCharge h choice c =
      (if c = a then rootColourCharge FX FY X Y v else 0) +
      (if c = b then rootColourCharge FY FX Y X v else 0) +
      (if c ≠ a ∧ c ≠ b then hardColourCharge h choice c else 0) := by
    by_cases hca : c = a
    · subst c
      simp only [hardColourCharge, ↓reduceDIte, ↓reduceIte, h.colours_ne, add_zero, ne_eq,
          not_true_eq_false, not_false_eq_true, and_true]
    · by_cases hcb : c = b
      · subst c
        simp only [hardColourCharge, hca, ↓reduceDIte, ↓reduceIte, zero_add, ne_eq,
            not_false_eq_true, not_true_eq_false, and_false, add_zero]
      · simp only [hca, ↓reduceIte, hcb, add_zero, ne_eq, not_false_eq_true, and_self, zero_add]
  have hreg : (∑ c : {c : C // c ≠ a ∧ c ≠ b},
        canonicalColourCharge h c.property.1 c.property.2 (choice.left c.val) (choice.right c.val)) =
      ∑ c : C, if c ≠ a ∧ c ≠ b then hardColourCharge h choice c else 0 := by
    calc
      _ = ∑ c : {c : C // c ≠ a ∧ c ≠ b}, hardColourCharge h choice c.val := by
        apply Finset.sum_congr rfl
        intro c _
        simp only [hardColourCharge, dif_neg c.property.1, dif_neg c.property.2]
      _ = ∑ c ∈ Finset.univ.filter (fun c => c ≠ a ∧ c ≠ b), hardColourCharge h choice c :=
        (Finset.sum_subtype _ (by simp only [ne_eq, Finset.mem_filter, Finset.mem_univ, true_and,
            implies_true]) _).symm
      _ = _ := by rw [Finset.sum_filter]
  rw [Finset.sum_congr rfl (fun c _ => heach c)]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [hreg]
/-- The actual full partial plan's completion charge is at most the sum
of the established per-colour charges in probability units. -/
theorem fullHard_charge_le
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) (choice : GlobalChoice h) :
    hamCompletionCharge (fullHardPartial h choice) X Y ≤
      (∑ c : C, hardColourCharge h choice c) / ((Fintype.card V : ℝ) * Fintype.card C) := by
  have hs := Finset.sum_le_sum (s := Finset.univ)
    (fun (c : RegularColour a b) _ => selectedRegular_charge_baseline_le h choice c.property.1 c.property.2)
  rw [Finset.sum_add_distrib] at hs
  have hb := common_hamCompletionCharge_partition h
  have hrX := rootBaseline_add_correction FX FY X Y v
  have hrY := rootBaseline_add_correction FY FX Y X v
  rw [fullHard_charge_eq, globalRegular_charge_eq, sum_hardColourCharge_eq,
    add_div, add_div, Finset.sum_div]
  linarith

theorem fullHardCoupling_cost_charge_le
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) (choice : GlobalChoice h) :
    ((Fintype.card V : ℝ) * Fintype.card C) * ((fullHardCoupling h choice).cost ham - 1) ≤
      ∑ c : C, hardColourCharge h choice c := by
  have hcomplete := (fullHardPartial h choice).complete_cost_le_completionCharge hamDrift
    (ham X) (ham Y) (hamDrift_le_moves (rootLocal_ham_one h))
  rw [coupling_hamDrift_cost] at hcomplete
  have hb := hcomplete.trans (fullHard_charge_le h choice)
  have hN : 0 < (Fintype.card V : ℝ) * Fintype.card C := by positivity
  simpa only [fullHardCoupling, mul_comm] using (le_div_iff₀ hN).mp hb

end
end ZeroFreeness.Appendix.CV

end

/-! ### Transplanted module `ZeroFreeness.Coupling.CV.Scalar` (`ZeroFreeness/Coupling/CV/Scalar.lean`) -/

section

/-! The continuous numerical closure in the CV appendix, with its exact gap.
The proof works throughout the unbounded half-plane, not on a sampled grid. -/
namespace ZeroFreeness.Appendix.CV
noncomputable section

def gammaGain (ρ Δ : ℝ) : ℝ := 17 / (200 * ρ) * (ρ - 1 - 2 / Δ)
def gammaLoss (ρ Δ θ φ : ℝ) : ℝ :=
  17 / (200 * ρ) * (ρ - (81 / 250) * θ * φ + 1 + 81 / 250 + 2 / Δ)

lemma coefficient_form {ρ Δ θ φ : ℝ} (hρ : 0 < ρ) :
    gammaGain ρ Δ = 17 / 200 - (17 / (200 * ρ)) * (1 + 2 / Δ) ∧
    gammaLoss ρ Δ θ φ =
      17 / 200 + (17 / (200 * ρ)) * (1 + 81 / 250 + 2 / Δ - (81 / 250) * (θ * φ)) := by
  unfold gammaGain gammaLoss
  constructor <;> field_simp <;> ring

lemma parameter_bounds {ρ Δ : ℝ} (hρ : 1809 / 1000 ≤ ρ) (hΔ : 125 ≤ Δ) :
    0 < ρ ∧ 0 < Δ ∧ 0 ≤ 2 / Δ ∧ 2 / Δ ≤ 2 / 125 ∧
    0 ≤ 17 / (200 * ρ) ∧ 17 / (200 * ρ) ≤ 85 / 1809 := by
  have hr : 0 < ρ := by linarith
  have hd : 0 < Δ := by linarith
  refine ⟨hr, hd, by positivity, ?_, by positivity, ?_⟩
  · apply (div_le_iff₀ hd).mpr
    linarith
  · apply (div_le_iff₀ (by positivity : 0 < 200 * ρ)).mpr
    linarith

lemma geometric_coefficients_box {ρ Δ θ φ : ℝ}
    (hρ : 1809 / 1000 ≤ ρ) (hΔ : 125 ≤ Δ)
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (hφ : φ ∈ Set.Icc (0 : ℝ) 1) :
    13481 / 361800 ≤ gammaGain ρ Δ ∧ gammaGain ρ Δ < 17 / 200 ∧
    0 ≤ gammaLoss ρ Δ θ φ ∧ gammaLoss ρ Δ θ φ ≤ 799 / 5400 := by
  obtain ⟨hr, hd, ht0, ht1, he0, he1⟩ := parameter_bounds hρ hΔ
  obtain ⟨hgf, hlf⟩ := coefficient_form (Δ := Δ) (θ := θ) (φ := φ) hr
  have hy0 : 0 ≤ θ * φ := mul_nonneg hθ.1 hφ.1
  have hy1 : θ * φ ≤ 1 := (mul_le_mul_of_nonneg_right hθ.2 hφ.1).trans (by simpa only [one_mul] using hφ.2)
  have hprod := mul_le_mul he1 (show 1 + 2 / Δ ≤ (127 / 125 : ℝ) by linarith only [ht1])
    (by linarith only [ht0] : 0 ≤ 1 + 2 / Δ) (by norm_num : (0 : ℝ) ≤ 85 / 1809)
  have hep : 0 < 17 / (200 * ρ) := by positivity
  have hpos := mul_pos hep (show 0 < 1 + 2 / Δ by linarith only [ht0])
  have hbr0 : 0 ≤ 1 + 81 / 250 + 2 / Δ - (81 / 250) * (θ * φ) := by linarith only [ht0, hy1]
  have hbr1 : 1 + 81 / 250 + 2 / Δ - (81 / 250) * (θ * φ) ≤ (67 / 50 : ℝ) := by
    linarith only [ht1, hy0]
  have hlprod := mul_le_mul he1 hbr1 hbr0 (by norm_num : (0 : ℝ) ≤ 85 / 1809)
  have hlpos := mul_nonneg he0 hbr0
  constructor
  · linarith only [hgf, hprod]
  constructor
  · linarith only [hgf, hpos]
  constructor
  · linarith only [hlf, hlpos]
  · linarith only [hlf, hlprod]

/-- A division-free form of the three-branch scalar certificate. -/
theorem scalar_box {ρ t e θ φ : ℝ}
    (hρ : 1809 / 1000 ≤ ρ) (ht0 : 0 ≤ t) (ht1 : t ≤ 2 / 125)
    (_he0 : 0 ≤ e) (he1 : e ≤ 85 / 1809)
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (hφ : φ ∈ Set.Icc (0 : ℝ) 1) :
    -ρ + bulk * (1 - φ) + θ * φ *
      low (17 / 200 - e * (1 + t))
        (17 / 200 + e * (1 + 81 / 250 + t - (81 / 250) * (θ * φ))) ≤ -gap := by
  let y := θ * φ
  have hy0 : 0 ≤ y := mul_nonneg hθ.1 hφ.1
  have hyp : y ≤ φ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hθ.2 hφ.1
  have hy1 : y ≤ 1 := hyp.trans hφ.2
  have hb0 : 0 ≤ 1 + 81 / 250 + t - (81 / 250) * y := by linarith only [ht0, hy1]
  have hb1 : 1 + 81 / 250 + t - (81 / 250) * y ≤ 67 / 50 - (81 / 250) * y := by
    linarith only [ht1]
  have hp := mul_le_mul he1 hb1 hb0 (by norm_num : (0 : ℝ) ≤ 85 / 1809)
  have hprod := mul_le_mul he1 (show 1 + t ≤ (127 / 125 : ℝ) by linarith only [ht1])
    (by linarith only [ht0] : 0 ≤ 1 + t) (by norm_num : (0 : ℝ) ≤ 85 / 1809)
  have hp' := mul_le_mul_of_nonneg_left hp hy0
  have hprod' := mul_le_mul_of_nonneg_left hprod hy0
  have hs := sq_nonneg (y - 1)
  have h₁ : -ρ + bulk * (1 - φ) + y *
      (2 - 81 / 250 + (17 / 200 + e * (1 + 81 / 250 + t - (81 / 250) * y))) ≤ -gap := by
    unfold bulk gap
    linarith only [hp', hs, hyp, hρ, hφ.2, hy0, hy1]
  have h₂ : -ρ + bulk * (1 - φ) + y *
      (2 - 77 / 500 - (17 / 200 - e * (1 + t))) ≤ -gap := by
    unfold bulk gap
    linarith only [hprod', hyp, hρ, hφ.2, hy0, hy1]
  have h₃ : -ρ + bulk * (1 - φ) + y * (226 / 125) ≤ -gap := by
    unfold bulk gap
    linarith only [hyp, hρ, hφ.2, hy0]
  change -ρ + bulk * (1 - φ) + y * low _ _ ≤ -gap
  unfold low
  rw [mul_max_of_nonneg _ _ hy0, mul_max_of_nonneg _ _ hy0]
  exact add_le_of_le_sub_left (max_le (by linarith only [h₁])
    (max_le (by linarith only [h₂]) (by linarith only [h₃])))

/-- Lemma cv-scalar for every real admissible parameter, including both endpoints
of the activation interval. -/
theorem scalar_closure {ρ Δ θ φ : ℝ}
    (hρ : 1809 / 1000 ≤ ρ) (hΔ : 125 ≤ Δ)
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (hφ : φ ∈ Set.Icc (0 : ℝ) 1) :
    -ρ + bulk * (1 - φ) + θ * φ * low (gammaGain ρ Δ) (gammaLoss ρ Δ θ φ) ≤ -gap := by
  obtain ⟨hr, _, ht0, ht1, he0, he1⟩ := parameter_bounds hρ hΔ
  obtain ⟨hg, hl⟩ := coefficient_form (Δ := Δ) (θ := θ) (φ := φ) hr
  rw [hg, hl]
  exact scalar_box hρ ht0 ht1 he0 he1 hθ hφ

/-! ### The critical line

On the line `q = 11Δ/6` of the main theorem the colour ratio exceeds 1.809,
and the same closure holds, with the same gap, for every degree `Δ ≥ 6`. -/

lemma critical_parameter_bounds {ρ Δ : ℝ} (hρ : 11 / 6 ≤ ρ) (hΔ : 6 ≤ Δ) :
    0 < ρ ∧ 0 < Δ ∧ 0 ≤ 2 / Δ ∧ 2 / Δ ≤ 1 / 3 ∧
    0 ≤ 17 / (200 * ρ) ∧ 17 / (200 * ρ) ≤ 51 / 1100 := by
  have hr : 0 < ρ := by linarith
  have hd : 0 < Δ := by linarith
  refine ⟨hr, hd, by positivity, ?_, by positivity, ?_⟩
  · apply (div_le_iff₀ hd).mpr; linarith
  · apply (div_le_iff₀ (by positivity : 0 < 200 * ρ)).mpr; linarith

lemma critical_coefficients_box {ρ Δ θ φ : ℝ}
    (hρ : 11 / 6 ≤ ρ) (hΔ : 6 ≤ Δ)
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (hφ : φ ∈ Set.Icc (0 : ℝ) 1) :
    51 / 2200 ≤ gammaGain ρ Δ ∧ 0 ≤ gammaLoss ρ Δ θ φ ∧ gammaLoss ρ Δ θ φ ≤ 81 / 500 := by
  obtain ⟨hr, hd, ht0, ht1, he0, he1⟩ := critical_parameter_bounds hρ hΔ
  have hy0 : 0 ≤ θ * φ := mul_nonneg hθ.1 hφ.1
  have hy1 : θ * φ ≤ 1 := (mul_le_mul_of_nonneg_right hθ.2 hφ.1).trans (by simpa only [one_mul] using hφ.2)
  refine ⟨?_, ?_, ?_⟩
  · rw [(coefficient_form (Δ := Δ) (θ := θ) (φ := φ) hr).1]
    have := mul_le_mul he1 (show 1 + 2 / Δ ≤ (4 / 3 : ℝ) by linarith) (by linarith) (by norm_num)
    linarith
  · unfold gammaLoss
    have hb : 0 ≤ ρ - (81 / 250) * θ * φ + 1 + 81 / 250 + 2 / Δ := by
      linarith only [hr, ht0, hy1]
    positivity
  · rw [(coefficient_form (Δ := Δ) (θ := θ) (φ := φ) hr).2]
    have hb0 : 0 ≤ 1 + 81 / 250 + 2 / Δ - (81 / 250) * (θ * φ) := by linarith only [ht0, hy1]
    have hb1 : 1 + 81 / 250 + 2 / Δ - (81 / 250) * (θ * φ) ≤ (1243 / 750 : ℝ) := by
      linarith only [ht1, hy0]
    have := mul_le_mul he1 hb1 hb0 (by norm_num)
    linarith

/-- The division-free three-branch closure on the critical line. -/
theorem critical_scalar_box {ρ t e θ φ : ℝ}
    (hρ : 11 / 6 ≤ ρ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 3)
    (_he0 : 0 ≤ e) (he1 : e ≤ 51 / 1100)
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (hφ : φ ∈ Set.Icc (0 : ℝ) 1) :
    -ρ + bulk * (1 - φ) + θ * φ *
      low (17 / 200 - e * (1 + t))
        (17 / 200 + e * (1 + 81 / 250 + t - (81 / 250) * (θ * φ))) ≤ -gap := by
  let y := θ * φ
  have hy0 : 0 ≤ y := mul_nonneg hθ.1 hφ.1
  have hyp : y ≤ φ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hθ.2 hφ.1
  have hy1 : y ≤ 1 := hyp.trans hφ.2
  have hb0 : 0 ≤ 1 + 81 / 250 + t - (81 / 250) * y := by linarith only [ht0, hy1]
  have hb1 : 1 + 81 / 250 + t - (81 / 250) * y ≤ 499 / 300 - (81 / 250) * y := by
    linarith only [ht1]
  have hp := mul_le_mul he1 hb1 hb0 (by norm_num : (0 : ℝ) ≤ 51 / 1100)
  have hprod := mul_le_mul he1 (show 1 + t ≤ (4 / 3 : ℝ) by linarith only [ht1])
    (by linarith only [ht0] : 0 ≤ 1 + t) (by norm_num : (0 : ℝ) ≤ 51 / 1100)
  have hp' := mul_le_mul_of_nonneg_left hp hy0
  have hprod' := mul_le_mul_of_nonneg_left hprod hy0
  have hs := sq_nonneg (y - 1)
  have h₁ : -ρ + bulk * (1 - φ) + y *
      (2 - 81 / 250 + (17 / 200 + e * (1 + 81 / 250 + t - (81 / 250) * y))) ≤ -gap := by
    unfold bulk gap
    linarith only [hp', hs, hyp, hρ, hφ.2, hy0, hy1]
  have h₂ : -ρ + bulk * (1 - φ) + y *
      (2 - 77 / 500 - (17 / 200 - e * (1 + t))) ≤ -gap := by
    unfold bulk gap
    linarith only [hprod', hyp, hρ, hφ.2, hy0, hy1]
  have h₃ : -ρ + bulk * (1 - φ) + y * (226 / 125) ≤ -gap := by
    unfold bulk gap
    linarith only [hyp, hρ, hφ.2, hy0]
  change -ρ + bulk * (1 - φ) + y * low _ _ ≤ -gap
  unfold low
  rw [mul_max_of_nonneg _ _ hy0, mul_max_of_nonneg _ _ hy0]
  exact add_le_of_le_sub_left (max_le (by linarith only [h₁])
    (max_le (by linarith only [h₂]) (by linarith only [h₃])))

theorem critical_scalar_closure {ρ Δ θ φ : ℝ}
    (hρ : 11 / 6 ≤ ρ) (hΔ : 6 ≤ Δ)
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (hφ : φ ∈ Set.Icc (0 : ℝ) 1) :
    -ρ + bulk * (1 - φ) + θ * φ * low (gammaGain ρ Δ) (gammaLoss ρ Δ θ φ) ≤ -gap := by
  obtain ⟨hr, _, ht0, ht1, he0, he1⟩ := critical_parameter_bounds hρ hΔ
  obtain ⟨hg, hl⟩ := coefficient_form (Δ := Δ) (θ := θ) (φ := φ) hr
  rw [hg, hl]
  exact critical_scalar_box hρ ht0 ht1 he0 he1 hθ hφ

/-! ### The two regimes of the CV contraction -/

/-- The published regime `Δ ≥ 125, q ≥ 1.809Δ`, or the critical line
`q ≥ 11Δ/6` with `Δ ≥ 6`. -/
def Regime (Δ : ℕ) (q : ℝ) : Prop :=
  (125 ≤ Δ ∧ (1809 / 1000 : ℝ) * Δ ≤ q) ∨ (6 ≤ Δ ∧ (11 / 6 : ℝ) * Δ ≤ q)

lemma Regime.degree_pos {Δ : ℕ} {q : ℝ} (h : Regime Δ q) : 0 < Δ := by
  rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> omega

lemma Regime.colours {Δ : ℕ} {q : ℝ} (h : Regime Δ q) : (1809 / 1000 : ℝ) * Δ ≤ q := by
  rcases h with ⟨_, h⟩ | ⟨_, h⟩
  · exact h
  · have : (0 : ℝ) ≤ Δ := Nat.cast_nonneg _
    linarith

lemma Regime.slack {Δ : ℕ} {q : ℝ} (h : Regime Δ q) : (Δ : ℝ) + 2 ≤ q := by
  rcases h with ⟨hΔ, hq⟩ | ⟨hΔ, hq⟩
  · have : (125 : ℝ) ≤ Δ := by exact_mod_cast hΔ
    linarith
  · have : (6 : ℝ) ≤ Δ := by exact_mod_cast hΔ
    linarith

/-- The coefficient ranges used by the charge envelope, in both regimes. -/
lemma Regime.coefficients {Δ : ℕ} {q θ φ : ℝ} (h : Regime Δ q)
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (hφ : φ ∈ Set.Icc (0 : ℝ) 1) :
    51 / 2200 ≤ gammaGain (q / Δ) Δ ∧ 0 ≤ gammaLoss (q / Δ) Δ θ φ ∧
      gammaLoss (q / Δ) Δ θ φ ≤ 81 / 500 := by
  have hd : (0 : ℝ) < Δ := by exact_mod_cast h.degree_pos
  rcases h with ⟨hΔ, hq⟩ | ⟨hΔ, hq⟩
  · have hr : 1809 / 1000 ≤ q / Δ := (le_div_iff₀ hd).mpr hq
    have hΔ' : (125 : ℝ) ≤ Δ := by exact_mod_cast hΔ
    obtain ⟨hg, _, hl0, hl⟩ := geometric_coefficients_box hr hΔ' hθ hφ
    exact ⟨by linarith, hl0, by linarith⟩
  · have hr : 11 / 6 ≤ q / Δ := (le_div_iff₀ hd).mpr hq
    have hΔ' : (6 : ℝ) ≤ Δ := by exact_mod_cast hΔ
    exact critical_coefficients_box hr hΔ' hθ hφ

/-- Lemma cv-scalar in both regimes, with the same gap. -/
theorem Regime.scalar_closure {Δ : ℕ} {q θ φ : ℝ} (h : Regime Δ q)
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (hφ : φ ∈ Set.Icc (0 : ℝ) 1) :
    -(q / Δ) + bulk * (1 - φ) + θ * φ *
      low (gammaGain (q / Δ) Δ) (gammaLoss (q / Δ) Δ θ φ) ≤ -gap := by
  have hd : (0 : ℝ) < Δ := by exact_mod_cast h.degree_pos
  rcases h with ⟨hΔ, hq⟩ | ⟨hΔ, hq⟩
  · have hΔ' : (125 : ℝ) ≤ Δ := by exact_mod_cast hΔ
    exact ZeroFreeness.Appendix.CV.scalar_closure ((le_div_iff₀ hd).mpr hq) hΔ' hθ hφ
  · have hΔ' : (6 : ℝ) ≤ Δ := by exact_mod_cast hΔ
    exact critical_scalar_closure ((le_div_iff₀ hd).mpr hq) hΔ' hθ hφ

end
end ZeroFreeness.Appendix.CV

end

/-! ### Transplanted module `ZeroFreeness.Coupling.CV.CorrectedCharge` (`ZeroFreeness/Coupling/CV/CorrectedCharge.lean`) -/

section

/-! All multiplicities of the actual corrected colour charge. The N₁₁
loss is absorbed at singleton incidences before summation. -/
namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda PottsCI.FinDist RootComponentGeometry
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]

def safety11Count (FX FY : HardListInstance V C) (X Y : V → C) (v : V) (c : C) : ℕ :=
  ∑ i : RootIncidence FX X v c, componentSafe11 FX FY X Y v i.val c

def safety12Count (FX FY : HardListInstance V C) (X Y : V → C) (v : V) (c : C) : ℕ :=
  ∑ i : RootIncidence FX X v c, componentSafe12 FX FY X Y v i.val c

lemma componentSafety_sum_le_one (FX FY : HardListInstance V C) (X Y : V → C)
    (v u : V) (c : C) :
    componentSafe11 FX FY X Y v u c + componentSafe12 FX FY X Y v u c ≤ 1 := by
  unfold componentSafe11 componentSafe12
  split_ifs <;> omega

lemma safetyCounts_le (FX FY : HardListInstance V C) (X Y : V → C) (v : V) (c : C) :
    safety11Count FX FY X Y v c + safety12Count FX FY X Y v c ≤
      (rootNeighbours FX X v c).card := by
  unfold safety11Count safety12Count
  rw [← Finset.sum_add_distrib]
  have hs := Finset.sum_le_sum (s := Finset.univ)
    (fun (i : RootIncidence FX X v c) _ => componentSafety_sum_le_one FX FY X Y v i.val c)
  simpa only [RootIncidence, Finset.univ_eq_attach, ge_iff_le, Finset.sum_const, Finset.card_attach,
      smul_eq_mul, mul_one] using hs

lemma pair_charge_singleton_corrected {r s : ℕ} {p q loss : ℝ}
    (hr : 1 ≤ r) (hs : 1 ≤ s) (hp : p ≤ mass r) (hq : q ≤ mass s)
    (hloss : loss ≤ 81 / 250) (e : ℕ) (he : e ≤ 1)
    (heq : e = 1 → r = 1 ∧ s = 1) :
    (r : ℝ) * p + (s : ℝ) * q - min p q + loss * e ≤ 1 + 81 / 250 := by
  interval_cases e
  · simpa only [CharP.cast_eq_zero, mul_zero, add_zero,
      tsub_le_iff_right] using pair_charge_le r s hr hs hp hq
  · obtain ⟨rfl, rfl⟩ := heq rfl
    change p ≤ 1 at hp
    change q ≤ 1 at hq
    simp only [Nat.cast_one, one_mul, mul_one]
    rcases le_total p q with hh | hh
    · rw [min_eq_left hh]
      linarith
    · rw [min_eq_right hh]
      linarith

theorem canonicalOffRootCharge_corrected_le
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b)
    (u w : V) {loss : ℝ} (hloss : loss ≤ 81 / 250) :
    canonicalOffRootCharge h hca hcb u w + loss * safety11Count FX FY X Y v c ≤
      (1 + 81 / 250 : ℝ) * (rootNeighbours FX X v c).card := by
  unfold canonicalOffRootCharge
  rw [CanonicalMatching.charge_as_incidence_sum _ _ (componentOf_surjective FX X v c)
    (oppositeComponentOf_surjective h hca hcb)]
  simp only [safety11Count, Nat.cast_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  calc
    _ ≤ ∑ _i : RootIncidence FX X v c, (1 + 81 / 250 : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      apply pair_charge_singleton_corrected
        (Finset.card_pos.mpr (rootFamily_nonempty_component (componentOf FX X v c i).property))
        (Finset.card_pos.mpr (rootFamily_nonempty_component (oppositeComponentOf h hca hcb i).property))
        (canonical_component_share_le FX X v c u i) (canonical_opposite_share_le h hca hcb w i)
        hloss
      · exact (Nat.le_add_right _ _).trans (componentSafety_sum_le_one FX FY X Y v i.val c)
      · intro he
        unfold componentSafe11 at he
        split_ifs at he with hh
        · exact ⟨hh.1, hh.2.1⟩
    _ = _ := by simp only [RootIncidence, Finset.univ_eq_attach, Finset.sum_const, Finset.card_attach, smul_add, nsmul_eq_mul, mul_comm, one_mul]; ring

theorem canonicalColourCharge_high_corrected
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (choice : GlobalChoice h)
    (hca : c ≠ a) (hcb : c ≠ b) (hm : 3 ≤ (rootNeighbours FX X v c).card)
    {gain loss : ℝ} (hgain : 0 ≤ gain) (hloss : loss ≤ 81 / 250) :
    canonicalColourCharge h hca hcb (choice.left c) (choice.right c) +
      loss * safety11Count FX FY X Y v c - gain * safety12Count FX FY X Y v c ≤
      -1 + bulk * (rootNeighbours FX X v c).card := by
  have hN : (rootNeighbours FX X v c).Nonempty := Finset.card_pos.mp (by omega)
  have hNY : (rootNeighbours FY Y v c).Nonempty := by rwa [← h.rootNeighbours_eq hca hcb]
  rw [canonicalColourCharge, if_pos hN]
  have hX := rootCharge_le FX X v c (choice.left c) (choice.left_mem c hN)
  have hY := rootCharge_le FY Y v c (choice.right c) (choice.right_mem c hNY)
  have hO := canonicalOffRootCharge_corrected_le h hca hcb (choice.left c) (choice.right c) hloss
  have hnum := high_multiplicity_arithmetic (by exact_mod_cast hm : (3 : ℝ) ≤
    (rootNeighbours FX X v c).card)
  have hg := mul_nonneg hgain (Nat.cast_nonneg (safety12Count FX FY X Y v c))
  linarith

def correctedRegularCharge {FX FY : HardListInstance V C} {X Y : V → C}
    {v : V} {a b : C} (h : RootLocalPair FX FY X Y v a b)
    (choice : GlobalChoice h) (c : C) (hca : c ≠ a) (hcb : c ≠ b) (gain loss : ℝ) : ℝ :=
  canonicalColourCharge h hca hcb (choice.left c) (choice.right c) +
    loss * (if c ∈ FX.list v then (safety11Count FX FY X Y v c : ℝ)
      else ((rootNeighbours FX X v c).card : ℝ)) -
    gain * (if c ∈ FX.list v then (safety12Count FX FY X Y v c : ℝ) else 0)

lemma correctedRegularCharge_unavailable_le
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (choice : GlobalChoice h)
    (hca : c ≠ a) (hcb : c ≠ b) (hav : c ∉ FX.list v) (gain : ℝ)
    {loss : ℝ} (hloss : loss ≤ 81 / 500) :
    correctedRegularCharge h choice c hca hcb gain loss ≤
      (743 / 500 : ℝ) * (rootNeighbours FX X v c).card := by
  have hb := canonicalColourCharge_le_of_unavailable h hca hcb (choice.left c) (choice.right c) hav
  have hl := mul_le_mul_of_nonneg_right hloss
    (Nat.cast_nonneg (rootNeighbours FX X v c).card : (0 : ℝ) ≤ _)
  simp only [correctedRegularCharge, if_neg hav, mul_zero, sub_zero]
  linarith

lemma correctedRegularCharge_available_low_le
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b)
    (hca : c ≠ a) (hcb : c ≠ b) (hav : c ∈ FX.list v)
    (hm : (rootNeighbours FX X v c).card ≤ 2) (gain loss : ℝ) :
    correctedRegularCharge h (optimizedChoice h) c hca hcb gain loss ≤
      -1 + low gain loss * (rootNeighbours FX X v c).card := by
  simp only [correctedRegularCharge, if_pos hav]
  interval_cases he : (rootNeighbours FX X v c).card
  · have he' : rootNeighbours FX X v c = ∅ := Finset.card_eq_zero.mp he
    have h11 : safety11Count FX FY X Y v c = 0 := by
      have hn := safetyCounts_le FX FY X Y v c
      omega
    have h12 : safety12Count FX FY X Y v c = 0 := by
      have hn := safetyCounts_le FX FY X Y v c
      omega
    simp only [canonicalColourCharge, he', Finset.not_nonempty_empty, ↓reduceIte, hav, h11,
        CharP.cast_eq_zero, mul_zero, add_zero, h12, sub_zero, Std.le_refl]
  · simpa only [safety11Count, safety12Count, Nat.cast_one, mul_one] using
      choice_one_corrected h (optimizedChoice h) hca hcb hav he gain loss
  · simpa only [safety11Count, safety12Count, Nat.cast_ofNat, mul_comm] using
      optimizedChoice_two_corrected h hca hcb hav he gain loss

lemma correctedRegularCharge_available_high_le
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (choice : GlobalChoice h)
    (hca : c ≠ a) (hcb : c ≠ b) (hav : c ∈ FX.list v)
    (hm : 3 ≤ (rootNeighbours FX X v c).card)
    {gain loss : ℝ} (hgain : 0 ≤ gain) (hloss : loss ≤ 81 / 250) :
    correctedRegularCharge h choice c hca hcb gain loss ≤
      -1 + bulk * (rootNeighbours FX X v c).card := by
  simpa only [correctedRegularCharge, if_pos hav] using
    canonicalColourCharge_high_corrected h choice hca hcb hm hgain hloss

lemma low_le_uniform {gain loss : ℝ} (hgain : 51 / 2200 ≤ gain)
    (hloss : loss ≤ 81 / 500) : low gain loss ≤ 919 / 500 := by
  unfold low
  apply max_le
  · linarith
  · apply max_le <;> linarith

end
end ZeroFreeness.Appendix.CV

end

/-! ### Transplanted module `ZeroFreeness.Coupling.CV.ActivationEnvelope` (`ZeroFreeness/Coupling/CV/ActivationEnvelope.lean`) -/

section

/-! Concrete per-colour activation averages of the corrected CV charge.
Physical low multiplicities retain their availability weight; high
multiplicities are bounded by the bulk budget using the exact coin law. -/
namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda PottsCI.FinDist RootComponentGeometry
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {K : Type*} [Fintype K] [DecidableEq K]

def coinColourEnvelope (A D : Finset K) (rate : ℝ) (ω : K → Bool) : ℝ :=
  if (∀ k ∈ D, ω k = false) then
    -1 + (if coinCount A ω ≤ 2 then rate else bulk) * coinCount A ω
  else (743 / 500) * coinCount A ω

lemma coinColourEnvelope_low_eq (A D : Finset K) (hA : A.card ≤ 2) (rate : ℝ) (ω : K → Bool) :
    coinColourEnvelope A D rate ω =
      -(if (∀ k ∈ D, ω k = false) then (1 : ℝ) else 0) +
        rate * (if (∀ k ∈ D, ω k = false) then (coinCount A ω : ℝ) else 0) +
        (743 / 500) * (if ¬(∀ k ∈ D, ω k = false) then (coinCount A ω : ℝ) else 0) := by
  have hk : coinCount A ω ≤ 2 := (Finset.card_le_card (Finset.filter_subset _ _)).trans hA
  unfold coinColourEnvelope
  rw [if_pos hk]
  have he (P : Prop) [Decidable P] (n : ℝ) :
      (if P then -1 + rate * n else (743 / 500) * n) =
        -(if P then (1 : ℝ) else 0) + rate * (if P then n else 0) +
          (743 / 500) * (if ¬P then n else 0) := by
    by_cases hp : P <;> simp only [hp, ↓reduceIte, not_true_eq_false, mul_zero, add_zero, neg_zero,
        not_false_eq_true, zero_add]
  exact he (∀ k ∈ D, ω k = false) _

theorem coinColourEnvelope_low_expect (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (A D : Finset K) (hAD : Disjoint A D) (hA : A.card ≤ 2) (rate : ℝ) :
    expectReal (commonCoinLaw (1 - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩)
      (coinColourEnvelope A D rate) ≤
      -x ^ D.card + (1 - x) * rate * A.card * x ^ D.card +
        bulk * ((A.card : ℝ) - A.card * x ^ D.card) := by
  let ht : 1 - x ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  change expectReal (commonCoinLaw (1 - x) ht) (fun ω => coinColourEnvelope A D rate ω) ≤ _
  have he (ω : K → Bool) := coinColourEnvelope_low_eq A D hA rate ω
  simp_rw [he]
  rw [expectReal_add, expectReal_add]
  have hneg : expectReal (commonCoinLaw (1 - x) ht)
      (fun ω => -(if ∀ k ∈ D, ω k = false then (1 : ℝ) else 0)) = -x ^ D.card := by
    have hn : expectReal (commonCoinLaw (1 - x) ht)
        (fun ω => -(if ∀ k ∈ D, ω k = false then (1 : ℝ) else 0)) =
        -expectReal (commonCoinLaw (1 - x) ht)
          (fun ω => if ∀ k ∈ D, ω k = false then (1 : ℝ) else 0) := by
      simp only [expectReal, mul_neg, Finset.sum_neg_distrib]
    rw [hn, coin_all_false_probability]
    simp only [sub_sub_cancel]
  rw [hneg, expectReal_mul_const, expectReal_mul_const,
    coinCount_joint_mean (1 - x) ht A D hAD,
    coinCount_not_false_joint_mean (1 - x) ht A D hAD]
  simp only [sub_sub_cancel]
  have hp0 : 0 ≤ x ^ D.card := pow_nonneg hx.1 _
  have hp1 : x ^ D.card ≤ 1 := pow_le_one₀ hx.1 hx.2
  have hm0 : 0 ≤ (A.card : ℝ) := Nat.cast_nonneg _
  have hh : (743 / 500 : ℝ) * (1 - x) ≤ bulk := by
    norm_num [bulk]
    linarith [hx.1]
  have hh' := mul_le_mul_of_nonneg_right hh (mul_nonneg hm0 (sub_nonneg.mpr hp1))
  linarith

lemma coinColourEnvelope_high_le (A D : Finset K) {rate : ℝ}
    (hrate : rate ≤ 919 / 500) (ω : K → Bool) :
    coinColourEnvelope A D rate ω ≤
      -(if (∀ k ∈ D, ω k = false) then (1 : ℝ) else 0) +
        bulk * coinCount A ω + ((919 / 500) - bulk) *
          (if coinCount A ω ≤ 2 then (coinCount A ω : ℝ) else 0) := by
  have hm : 0 ≤ (coinCount A ω : ℝ) := Nat.cast_nonneg _
  have he (P : Prop) [Decidable P] (n : ℕ) :
      (if P then -1 + (if n ≤ 2 then rate else bulk) * n else (743 / 500) * n) ≤
        -(if P then (1 : ℝ) else 0) + bulk * n +
          ((919 / 500) - bulk) * (if n ≤ 2 then (n : ℝ) else 0) := by
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
    have hh := mul_le_mul_of_nonneg_right hrate hn
    by_cases hp : P <;> by_cases hlow : n ≤ 2 <;>
      simp only [hp, hlow, if_true, if_false, neg_zero, zero_add, mul_zero, add_zero] <;>
      unfold bulk at * <;> linarith
  exact he (∀ k ∈ D, ω k = false) (coinCount A ω)

/-- Every physical multiplicity at least three has the bulk expected
positive charge after its actual availability baseline is separated. -/
theorem coinColourEnvelope_high_expect (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (A D : Finset K) (hA : 3 ≤ A.card) {rate : ℝ} (hrate : rate ≤ 919 / 500) :
    expectReal (commonCoinLaw (1 - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩)
      (coinColourEnvelope A D rate) ≤ -x ^ D.card + bulk * A.card := by
  let ht : 1 - x ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  change expectReal (commonCoinLaw (1 - x) ht) _ ≤ _
  have he := expectReal_mono (commonCoinLaw (1 - x) ht) (coinColourEnvelope_high_le A D hrate)
  rw [expectReal_add, expectReal_add] at he
  have hneg : expectReal (commonCoinLaw (1 - x) ht)
      (fun ω => -(if ∀ k ∈ D, ω k = false then (1 : ℝ) else 0)) = -x ^ D.card := by
    have hn : expectReal (commonCoinLaw (1 - x) ht)
        (fun ω => -(if ∀ k ∈ D, ω k = false then (1 : ℝ) else 0)) =
        -expectReal (commonCoinLaw (1 - x) ht)
          (fun ω => if ∀ k ∈ D, ω k = false then (1 : ℝ) else 0) := by
      simp only [expectReal, mul_neg, Finset.sum_neg_distrib]
    rw [hn, coin_all_false_probability]
    simp only [sub_sub_cancel]
  rw [hneg, expectReal_mul_const, expectReal_mul_const, coinCount_mean,
    coinCount_low_mean_inactive x hx A (by omega)] at he
  have hh := mul_le_mul_of_nonneg_left (averaged_high_rate hx hA) (Nat.cast_nonneg A.card : (0 : ℝ) ≤ _)
  linarith

variable {V C : Type*} [Fintype V] [Fintype C]

def activeRegularCharge (I : PinningData V C) (X Y : V → C) (v : V)
    (hroot : X v ≠ Y v) (hagree : ∀ u, u ≠ v → X u = Y u)
    (c : C) (hca : c ≠ X v) (hcb : c ≠ Y v) (gain loss : ℝ) (ω : I.Constraint → Bool) : ℝ :=
  let h := activatedSet_rootLocal I X Y ω v (X v) (Y v) rfl rfl hroot hagree
  correctedRegularCharge h (optimizedChoice h) c hca hcb gain loss

theorem activeRegularCharge_le_coinEnvelope (I : PinningData V C) (X Y : V → C) (v : V)
    (hroot : X v ≠ Y v) (hagree : ∀ u, u ≠ v → X u = Y u)
    (c : C) (hca : c ≠ X v) (hcb : c ≠ Y v)
    {gain loss : ℝ} (hgain : 0 ≤ gain) (hloss : loss ≤ 81 / 500) (ω : I.Constraint → Bool) :
    activeRegularCharge I X Y v hroot hagree c hca hcb gain loss ω ≤
      coinColourEnvelope (rootColourEdges I X v c) (rootColourBoundarySet I v c) (low gain loss) ω := by
  let h := activatedSet_rootLocal I X Y ω v (X v) (Y v) rfl rfl hroot hagree
  change correctedRegularCharge h (optimizedChoice h) c hca hcb gain loss ≤ _
  unfold coinColourEnvelope
  simp only [← root_available_iff_boundary_false I X v c hca ω,
    ← activeRootNeighbours_card_eq_coinCount I X v c hca ω]
  by_cases hav : c ∈ (activeHardListInstance I (activatedSet I X ω)).list v
  · rw [if_pos hav]
    by_cases hk : (rootNeighbours (activeHardListInstance I (activatedSet I X ω)) X v c).card ≤ 2
    · rw [if_pos hk]
      exact correctedRegularCharge_available_low_le h hca hcb hav hk gain loss
    · rw [if_neg hk]
      exact correctedRegularCharge_available_high_le h (optimizedChoice h) hca hcb hav
        (by omega) hgain (by linarith)
  · rw [if_neg hav]
    exact correctedRegularCharge_unavailable_le h (optimizedChoice h) hca hcb hav gain hloss

theorem expected_activeRegularCharge_low (I : PinningData V C) (X Y : V → C) (v : V)
    (hroot : X v ≠ Y v) (hagree : ∀ u, u ≠ v → X u = Y u)
    (c : C) (hca : c ≠ X v) (hcb : c ≠ Y v)
    (hm : (physicalColourIncidences I X v c).card ≤ 2)
    (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1)
    {gain loss : ℝ} (hgain : 0 ≤ gain) (hloss : loss ≤ 81 / 500) :
    expectReal (commonCoinLaw (K := I.Constraint) (1 - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩)
      (activeRegularCharge I X Y v hroot hagree c hca hcb gain loss) ≤
      -x ^ I.boundaryCount v c +
        (1 - x) * low gain loss * (physicalColourIncidences I X v c).card * x ^ I.boundaryCount v c +
        bulk * ((physicalColourIncidences I X v c).card -
          (physicalColourIncidences I X v c).card * x ^ I.boundaryCount v c) := by
  have hp := expectReal_mono
    (commonCoinLaw (K := I.Constraint) (1 - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩)
    (activeRegularCharge_le_coinEnvelope I X Y v hroot hagree c hca hcb hgain hloss)
  have he := coinColourEnvelope_low_expect x hx (rootColourEdges I X v c) (rootColourBoundarySet I v c)
    (rootColourEdges_boundary_disjoint I X v c c) (by simpa only [rootColourEdges_card] using hm) (low gain loss)
  exact hp.trans (by simpa only [rootColourEdges_card, rootColourBoundarySet_card] using he)

theorem expected_activeRegularCharge_high (I : PinningData V C) (X Y : V → C) (v : V)
    (hroot : X v ≠ Y v) (hagree : ∀ u, u ≠ v → X u = Y u)
    (c : C) (hca : c ≠ X v) (hcb : c ≠ Y v)
    (hm : 3 ≤ (physicalColourIncidences I X v c).card)
    (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1)
    {gain loss : ℝ} (hgain : 51 / 2200 ≤ gain) (hloss : loss ≤ 81 / 500) :
    expectReal (commonCoinLaw (K := I.Constraint) (1 - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩)
      (activeRegularCharge I X Y v hroot hagree c hca hcb gain loss) ≤
      -x ^ I.boundaryCount v c + bulk * (physicalColourIncidences I X v c).card := by
  have hp := expectReal_mono
    (commonCoinLaw (K := I.Constraint) (1 - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩)
    (activeRegularCharge_le_coinEnvelope I X Y v hroot hagree c hca hcb (by linarith : 0 ≤ gain) hloss)
  have he := coinColourEnvelope_high_expect x hx (rootColourEdges I X v c) (rootColourBoundarySet I v c)
    (by simpa only [rootColourEdges_card] using hm) (low_le_uniform hgain hloss)
  exact hp.trans (by simpa only [rootColourEdges_card, rootColourBoundarySet_card] using he)

lemma physicalColourIncidences_eq_of_agree (I : PinningData V C) (X Y : V → C) (v : V)
    (hagree : ∀ u, u ≠ v → X u = Y u) (c : C) :
    physicalColourIncidences I X v c = physicalColourIncidences I Y v c := by
  ext u
  simp only [physicalColourIncidences, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hagree u.val u.property.ne.symm]

theorem expected_activeRootColourCharge [Nonempty V] [Nonempty C]
    (I : PinningData V C) (X Y : V → C) (v : V)
    (hroot : X v ≠ Y v) (hagree : ∀ u, u ≠ v → X u = Y u)
    (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    expectReal (commonCoinLaw (K := I.Constraint) (1 - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩)
      (fun ω => rootColourCharge (activeHardListInstance I (activatedSet I X ω))
        (activeHardListInstance I (activatedSet I Y ω)) X Y v) ≤
      -x ^ I.boundaryCount v (X v) + bulk * (physicalColourIncidences I X v (X v)).card := by
  let ht : 1 - x ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hp := expectReal_mono (commonCoinLaw (K := I.Constraint) (1 - x) ht)
    (fun ω => rootColourCharge_le (activatedSet_rootLocal I X Y ω v (X v) (Y v) rfl rfl hroot hagree))
  rw [expectReal_sub, expectReal_mul_const, expected_rootMultiplicity I Y v (X v) hroot x hx,
    expected_root_available I Y v (X v) hroot x hx,
    ← physicalColourIncidences_eq_of_agree I X Y v hagree] at hp
  have hm : (0 : ℝ) ≤ (physicalColourIncidences I X v (X v)).card := Nat.cast_nonneg _
  have hb : 0 ≤ bulk := by norm_num [bulk]
  have hh := mul_nonneg (mul_nonneg hb hm) hx.1
  linarith

end
end ZeroFreeness.Appendix.CV

end

/-! ### Transplanted module `ZeroFreeness.Coupling.CV.GlobalEnvelope` (`ZeroFreeness/Coupling/CV/GlobalEnvelope.lean`) -/

section

/-! Summing the actual corrected colour charges and paying for missing
baselines with the physical boundary-degree budget. -/
namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda PottsCI.FinDist RootComponentGeometry
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]

def colourLossCount {FX FY : HardListInstance V C} {X Y : V → C}
    {v : V} {a b : C} (_h : RootLocalPair FX FY X Y v a b) (c : C) : ℝ :=
  if c ≠ a ∧ c ≠ b then
    if c ∈ FX.list v then (safety11Count FX FY X Y v c : ℝ)
    else ((rootNeighbours FX X v c).card : ℝ) else 0

def colourGainCount {FX FY : HardListInstance V C} {X Y : V → C}
    {v : V} {a b : C} (_h : RootLocalPair FX FY X Y v a b) (c : C) : ℝ :=
  if c ≠ a ∧ c ≠ b ∧ c ∈ FX.list v then (safety12Count FX FY X Y v c : ℝ) else 0

def correctedHardColourCharge [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) (choice : GlobalChoice h) (gain loss : ℝ) (c : C) : ℝ :=
  hardColourCharge h choice c + loss * colourLossCount h c - gain * colourGainCount h c

lemma correctedHardColourCharge_regular [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (choice : GlobalChoice h)
    (hca : c ≠ a) (hcb : c ≠ b) (gain loss : ℝ) :
    correctedHardColourCharge h choice gain loss c = correctedRegularCharge h choice c hca hcb gain loss := by
  unfold correctedHardColourCharge hardColourCharge correctedRegularCharge colourLossCount colourGainCount
  by_cases hav : c ∈ FX.list v <;> simp only [hca, ↓reduceDIte, hcb, ne_eq, not_false_eq_true,
      and_self, ↓reduceIte, hav, and_false, mul_zero, sub_zero]

lemma correctedHardColourCharge_root_left [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) (choice : GlobalChoice h) (gain loss : ℝ) :
    correctedHardColourCharge h choice gain loss a = rootColourCharge FX FY X Y v := by
  simp only [correctedHardColourCharge, hardColourCharge, ↓reduceDIte, colourLossCount, ne_eq,
      not_true_eq_false, false_and, ↓reduceIte, mul_zero, add_zero, colourGainCount, sub_zero]

lemma correctedHardColourCharge_root_right [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) (choice : GlobalChoice h) (gain loss : ℝ) :
    correctedHardColourCharge h choice gain loss b = rootColourCharge FY FX Y X v := by
  simp only [correctedHardColourCharge, hardColourCharge, h.colours_ne.symm, ↓reduceDIte,
      colourLossCount, ne_eq, not_false_eq_true, not_true_eq_false, and_false, ↓reduceIte, mul_zero,
      add_zero, colourGainCount, false_and, sub_zero]

lemma sum_correctedHardColourCharge [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) (choice : GlobalChoice h) (gain loss : ℝ) :
    (∑ c, correctedHardColourCharge h choice gain loss c) =
      (∑ c, hardColourCharge h choice c) + loss * (∑ c, colourLossCount h c) -
        gain * (∑ c, colourGainCount h c) := by
  simp only [correctedHardColourCharge, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.mul_sum]

def physicalLowColours (I : PinningData V C) (X Y : V → C) (v : V) : Finset C :=
  Finset.univ.filter fun c => c ≠ X v ∧ c ≠ Y v ∧ (physicalColourIncidences I X v c).card ≤ 2

def lowAvailabilityMass (I : PinningData V C) (X Y : V → C) (v : V) (x : ℝ) : ℝ :=
  ∑ c ∈ physicalLowColours I X Y v,
    (physicalColourIncidences I X v c).card * x ^ I.boundaryCount v c

lemma sum_physicalColourIncidences (I : PinningData V C) (X : V → C) (v : V) :
    (∑ c : C, ((physicalColourIncidences I X v c).card : ℝ)) = I.graph.degree v := by
  simp only [physicalColourIncidences, Finset.natCast_card_filter]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one, SimpleGraph.card_neighborSet_eq_degree]

lemma lowAvailabilityMass_nonneg (I : PinningData V C) (X Y : V → C) (v : V)
    {x : ℝ} (hx : 0 ≤ x) : 0 ≤ lowAvailabilityMass I X Y v x := by
  apply Finset.sum_nonneg
  intro c _
  exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx _)

lemma lowAvailabilityMass_le_degree (I : PinningData V C) (X Y : V → C) (v : V)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : lowAvailabilityMass I X Y v x ≤ I.graph.degree v := by
  calc
    _ ≤ ∑ c ∈ physicalLowColours I X Y v, ((physicalColourIncidences I X v c).card : ℝ) := by
      apply Finset.sum_le_sum
      intro c _
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (pow_le_one₀ hx.1 hx.2)
        (Nat.cast_nonneg (physicalColourIncidences I X v c).card : (0 : ℝ) ≤ _)
    _ ≤ ∑ c : C, ((physicalColourIncidences I X v c).card : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun c _ _ => Nat.cast_nonneg _)
    _ = _ := sum_physicalColourIncidences I X v

lemma availability_baseline_budget (I : PinningData V C) (v : V)
    {x : ℝ} (hx : 0 ≤ x) :
    (Fintype.card C : ℝ) - ∑ c : C, (I.boundaryCount v c : ℝ) ≤
      ∑ c : C, x ^ I.boundaryCount v c := by
  have he (c : C) : 1 - (I.boundaryCount v c : ℝ) ≤ x ^ I.boundaryCount v c := by
    by_cases hc : I.boundaryCount v c = 0
    · simp only [hc, CharP.cast_eq_zero, sub_zero, pow_zero, Std.le_refl]
    · have hb : (1 : ℝ) ≤ I.boundaryCount v c := by exact_mod_cast (show 1 ≤ I.boundaryCount v c by omega)
      have hp := pow_nonneg hx (I.boundaryCount v c)
      linarith
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun c _ => he c)
  simpa only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one] using hs

theorem expected_correctedHardColourCharge_le [Nonempty V] [Nonempty C]
    (I : PinningData V C) (X Y : V → C) (v : V)
    (hroot : X v ≠ Y v) (hagree : ∀ u, u ≠ v → X u = Y u)
    (c : C) (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1)
    {gain loss : ℝ} (hgain : 51 / 2200 ≤ gain) (hloss : loss ≤ 81 / 500) :
    expectReal (commonCoinLaw (K := I.Constraint) (1 - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩)
      (fun ω => let h := activatedSet_rootLocal I X Y ω v (X v) (Y v) rfl rfl hroot hagree
        correctedHardColourCharge h (optimizedChoice h) gain loss c) ≤
      -x ^ I.boundaryCount v c + bulk * (physicalColourIncidences I X v c).card +
        ((1 - x) * low gain loss - bulk) *
          (if c ∈ physicalLowColours I X Y v then
            (physicalColourIncidences I X v c).card * x ^ I.boundaryCount v c else 0) := by
  let ht : 1 - x ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  change expectReal (commonCoinLaw (1 - x) ht) _ ≤ _
  by_cases hca : c = X v
  · subst c
    simp only [correctedHardColourCharge_root_left]
    have hn : X v ∉ physicalLowColours I X Y v := by simp only [physicalLowColours, ne_eq,
        Finset.mem_filter, Finset.mem_univ, not_true_eq_false, false_and, and_false,
        not_false_eq_true]
    rw [if_neg hn, mul_zero, add_zero]
    exact expected_activeRootColourCharge I X Y v hroot hagree x hx
  by_cases hcb : c = Y v
  · subst c
    simp only [correctedHardColourCharge_root_right]
    have hn : Y v ∉ physicalLowColours I X Y v := by simp only [physicalLowColours, ne_eq,
        Finset.mem_filter, Finset.mem_univ, not_true_eq_false, false_and, and_false,
        not_false_eq_true]
    rw [if_neg hn, mul_zero, add_zero]
    have hp := expected_activeRootColourCharge I Y X v hroot.symm (fun u hu => (hagree u hu).symm) x hx
    simpa only [← physicalColourIncidences_eq_of_agree I X Y v hagree] using hp
  simp only [correctedHardColourCharge_regular _ _ hca hcb]
  change expectReal (commonCoinLaw (1 - x) ht)
    (activeRegularCharge I X Y v hroot hagree c hca hcb gain loss) ≤ _
  by_cases hm : (physicalColourIncidences I X v c).card ≤ 2
  · have hc : c ∈ physicalLowColours I X Y v := by simp only [physicalLowColours, ne_eq,
      Finset.mem_filter, Finset.mem_univ, hca, not_false_eq_true, hcb, hm, and_self]
    rw [if_pos hc]
    have hp := expected_activeRegularCharge_low I X Y v hroot hagree c hca hcb hm x hx (by linarith : 0 ≤ gain) hloss
    linarith
  · have hc : c ∉ physicalLowColours I X Y v := by simp only [physicalLowColours, ne_eq,
      Finset.mem_filter, Finset.mem_univ, hm, and_false, not_false_eq_true]
    rw [if_neg hc, mul_zero, add_zero]
    exact expected_activeRegularCharge_high I X Y v hroot hagree c hca hcb (by omega) x hx hgain hloss

/-- The full corrected colour sum of the actual activated CV coupling
satisfies the appendix's degree envelope, with no assumed drift bound. -/
theorem expected_correctedHardCharge_envelope [Nonempty V] [Nonempty C]
    (I : PinningData V C) (X Y : V → C) (v : V)
    (hroot : X v ≠ Y v) (hagree : ∀ u, u ≠ v → X u = Y u)
    (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) {Δ : ℕ} (hdegree : I.DegreeBound Δ)
    {gain loss : ℝ} (hgain : 51 / 2200 ≤ gain) (hloss : loss ≤ 81 / 500) :
    expectReal (commonCoinLaw (K := I.Constraint) (1 - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩)
      (fun ω => let h := activatedSet_rootLocal I X Y ω v (X v) (Y v) rfl rfl hroot hagree
        ∑ c, correctedHardColourCharge h (optimizedChoice h) gain loss c) ≤
      -(Fintype.card C : ℝ) + (1 - x) * low gain loss * lowAvailabilityMass I X Y v x +
        bulk * ((Δ : ℝ) - lowAvailabilityMass I X Y v x) := by
  let ht : 1 - x ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hs := Finset.sum_le_sum (s := Finset.univ)
    (fun c _ => expected_correctedHardColourCharge_le I X Y v hroot hagree c x hx hgain hloss)
  rw [← expectReal_sum] at hs
  simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum,
    sum_physicalColourIncidences] at hs
  have hlo : (∑ c, if c ∈ physicalLowColours I X Y v then
      (physicalColourIncidences I X v c).card * x ^ I.boundaryCount v c else 0) =
      lowAvailabilityMass I X Y v x := by simp only [Finset.sum_ite_mem, Finset.univ_inter,
          lowAvailabilityMass]
  rw [hlo] at hs
  have hb := availability_baseline_budget I v hx.1
  have hd : (I.graph.degree v : ℝ) + ∑ c : C, (I.boundaryCount v c : ℝ) ≤ Δ := by
    exact_mod_cast hdegree v
  have hB : 0 ≤ ∑ c : C, (I.boundaryCount v c : ℝ) := by positivity
  have hb1 : 1 ≤ bulk := by norm_num [bulk]
  have hb0 : 0 ≤ bulk := by norm_num [bulk]
  have hh := mul_le_mul_of_nonneg_left hd hb0
  have hh' := mul_le_mul_of_nonneg_right hb1 hB
  linarith

end
end ZeroFreeness.Appendix.CV

end

/-! ### Transplanted module `ZeroFreeness.Coupling.CV.SafetyActivation` (`ZeroFreeness/Coupling/CV/SafetyActivation.lean`) -/

section

/-! The actual N₁₁/N₁₂ counts are tied to physical activation events.
This file converts the deterministic metric resources into the corrected
colour charges used in the global envelope. -/
namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda PottsCI.FinDist RootComponentGeometry
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {V C : Type*} [Fintype V] [Fintype C]

lemma activeRootIncidence_sum (I : PinningData V C) (X : V → C) (v : V)
    (c : C) (hc : c ≠ X v) (ω : I.Constraint → Bool) (f : V → ℝ) :
    (∑ i : RootIncidence (activeHardListInstance I (activatedSet I X ω)) X v c, f i.val) =
      ∑ u : I.graph.neighborSet v,
        if X u.val = c ∧ ω (rootFreeConstraint I v u) = true then f u.val else 0 := by
  let F := activeHardListInstance I (activatedSet I X ω)
  let e : RootIncidence F X v c ≃
      {u : I.graph.neighborSet v // X u.val = c ∧ ω (rootFreeConstraint I v u) = true} :=
    { toFun := fun u => ⟨⟨u.val, activeGraph_le_original I _ (mem_rootNeighbours.mp u.property).1⟩,
        (activeRootIncidence_iff_coin I X v c hc ω _).mp u.property⟩
      invFun := fun u => ⟨u.val.val, (activeRootIncidence_iff_coin I X v c hc ω u.val).mpr u.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  calc
    _ = ∑ u : {u : I.graph.neighborSet v // X u.val = c ∧ ω (rootFreeConstraint I v u) = true},
        f u.val.val := Fintype.sum_equiv e _ _ (fun _ => rfl)
    _ = _ := by
      rw [← Finset.sum_subtype (Finset.univ.filter (fun u : I.graph.neighborSet v =>
        X u.val = c ∧ ω (rootFreeConstraint I v u) = true)) (by simp only [Finset.mem_filter,
            Finset.mem_univ, true_and, implies_true]) (fun u => f u.val)]
      rw [Finset.sum_filter]

lemma active_regular_incidence_partition (I : PinningData V C) (X Y : V → C) (v : V)
    (hagree : ∀ u, u ≠ v → X u = Y u) (ω : I.Constraint → Bool) (f : C → V → ℝ) :
    (∑ c, if c ≠ X v ∧ c ≠ Y v then
      ∑ i : RootIncidence (activeHardListInstance I (activatedSet I X ω)) X v c, f c i.val else 0) =
      ∑ u : I.graph.neighborSet v,
        if regularAt X Y v u.val ∧ ω (rootFreeConstraint I v u) = true then f (X u.val) u.val else 0 := by
  have he (c : C) :
      (if c ≠ X v ∧ c ≠ Y v then
        ∑ i : RootIncidence (activeHardListInstance I (activatedSet I X ω)) X v c, f c i.val else 0) =
        ∑ u : I.graph.neighborSet v,
          if c ≠ X v ∧ c ≠ Y v ∧ X u.val = c ∧ ω (rootFreeConstraint I v u) = true then f c u.val else 0 := by
    by_cases hc : c ≠ X v ∧ c ≠ Y v
    · rw [if_pos hc, activeRootIncidence_sum I X v c hc.1 ω]
      apply Finset.sum_congr rfl
      intro u _
      have hh : (c ≠ X v ∧ c ≠ Y v ∧ X u.val = c ∧ ω (rootFreeConstraint I v u) = true) ↔
          (X u.val = c ∧ ω (rootFreeConstraint I v u) = true) := by tauto
      exact (if_congr hh rfl rfl).symm
    · rw [if_neg hc]
      symm
      apply Finset.sum_eq_zero
      intro u _
      exact if_neg (fun hh => hc ⟨hh.1, hh.2.1⟩)
  rw [Finset.sum_congr rfl (fun c _ => he c), Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.sum_eq_single (X u.val)]
  · simp only [regularAt, hagree u.val u.property.ne.symm, true_and]
    simp only [and_assoc]
  · intro c _ hc
    exact if_neg (fun hh => hc hh.2.2.1.symm)
  · simp only [Finset.mem_univ, not_true_eq_false, ne_eq, true_and, ite_eq_right_iff, and_imp,
      IsEmpty.forall_iff]

def activatedLossAt (I : PinningData V C) (X Y : V → C) (v : V)
    (ω : I.Constraint → Bool) (u : I.graph.neighborSet v) : ℝ :=
  if regularAt X Y v u.val ∧ ω (rootFreeConstraint I v u) = true then
    if X u.val ∈ (activeHardListInstance I (activatedSet I X ω)).list v then
      (componentSafe11 (activeHardListInstance I (activatedSet I X ω))
        (activeHardListInstance I (activatedSet I Y ω)) X Y v u.val (X u.val) : ℝ) else 1
  else 0

def activatedGainAt (I : PinningData V C) (X Y : V → C) (v : V)
    (ω : I.Constraint → Bool) (u : I.graph.neighborSet v) : ℝ :=
  if regularAt X Y v u.val ∧ ω (rootFreeConstraint I v u) = true then
    if X u.val ∈ (activeHardListInstance I (activatedSet I X ω)).list v then
      (componentSafe12 (activeHardListInstance I (activatedSet I X ω))
        (activeHardListInstance I (activatedSet I Y ω)) X Y v u.val (X u.val) : ℝ) else 0
  else 0

lemma sum_colourLossCount_eq (I : PinningData V C) (X Y : V → C) (v : V)
    (hroot : X v ≠ Y v) (hagree : ∀ u, u ≠ v → X u = Y u) (ω : I.Constraint → Bool) :
    (∑ c, colourLossCount (activatedSet_rootLocal I X Y ω v (X v) (Y v) rfl rfl hroot hagree) c) =
      ∑ u : I.graph.neighborSet v, activatedLossAt I X Y v ω u := by
  let FX := activeHardListInstance I (activatedSet I X ω)
  let FY := activeHardListInstance I (activatedSet I Y ω)
  have he (c : C) :
      colourLossCount (activatedSet_rootLocal I X Y ω v (X v) (Y v) rfl rfl hroot hagree) c =
        if c ≠ X v ∧ c ≠ Y v then ∑ i : RootIncidence FX X v c,
          (if c ∈ FX.list v then (componentSafe11 FX FY X Y v i.val c : ℝ) else 1) else 0 := by
    change (if c ≠ X v ∧ c ≠ Y v then if c ∈ FX.list v then
      (safety11Count FX FY X Y v c : ℝ) else ((rootNeighbours FX X v c).card : ℝ) else 0) = _
    by_cases hc : c ≠ X v ∧ c ≠ Y v
    · simp only [if_pos hc]
      by_cases hav : c ∈ FX.list v
      · simp only [hav, if_true, safety11Count, Nat.cast_sum]
      · simp only [hav, if_false, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, mul_one, Fintype.card_coe]
    · simp only [if_neg hc]
  rw [Finset.sum_congr rfl (fun c _ => he c)]
  simpa only [activatedLossAt, FX, FY] using active_regular_incidence_partition I X Y v hagree ω
    (fun c u => if c ∈ FX.list v then (componentSafe11 FX FY X Y v u c : ℝ) else 1)

lemma sum_colourGainCount_eq (I : PinningData V C) (X Y : V → C) (v : V)
    (hroot : X v ≠ Y v) (hagree : ∀ u, u ≠ v → X u = Y u) (ω : I.Constraint → Bool) :
    (∑ c, colourGainCount (activatedSet_rootLocal I X Y ω v (X v) (Y v) rfl rfl hroot hagree) c) =
      ∑ u : I.graph.neighborSet v, activatedGainAt I X Y v ω u := by
  let FX := activeHardListInstance I (activatedSet I X ω)
  let FY := activeHardListInstance I (activatedSet I Y ω)
  have he (c : C) :
      colourGainCount (activatedSet_rootLocal I X Y ω v (X v) (Y v) rfl rfl hroot hagree) c =
        if c ≠ X v ∧ c ≠ Y v then ∑ i : RootIncidence FX X v c,
          (if c ∈ FX.list v then (componentSafe12 FX FY X Y v i.val c : ℝ) else 0) else 0 := by
    change (if c ≠ X v ∧ c ≠ Y v ∧ c ∈ FX.list v then
      (safety12Count FX FY X Y v c : ℝ) else 0) = _
    by_cases hc : c ≠ X v ∧ c ≠ Y v
    · rw [if_pos hc]
      by_cases hav : c ∈ FX.list v
      · rw [if_pos ⟨hc.1, hc.2, hav⟩]
        simp only [hav, if_true, safety12Count, Nat.cast_sum]
      · rw [if_neg (fun hh => hav hh.2.2)]
        simp only [hav, if_false, Finset.sum_const_zero]
    · have hn : ¬ (c ≠ X v ∧ c ≠ Y v ∧ c ∈ FX.list v) := by tauto
      simp only [if_neg hc, if_neg hn]
  rw [Finset.sum_congr rfl (fun c _ => he c)]
  simpa only [activatedGainAt, FX, FY] using active_regular_incidence_partition I X Y v hagree ω
    (fun c u => if c ∈ FX.list v then (componentSafe12 FX FY X Y v u c : ℝ) else 0)

lemma safeActivation_componentSafe11 (I : PinningData V C) (X Y : V → C) (v : V)
    (u : I.graph.neighborSet v) (ω : I.Constraint → Bool)
    (hroot : X v ≠ Y v) (hu : regularAt X Y v u.val)
    (hagree : ∀ w, w ≠ v → X w = Y w) (hsafe : safeActivation I X Y v u ω) :
    componentSafe11 (activeHardListInstance I (activatedSet I X ω))
      (activeHardListInstance I (activatedSet I Y ω)) X Y v u.val (X u.val) = 1 := by
  let h := activatedSet_rootLocal I X Y ω v (X v) (Y v) rfl rfl hroot hagree
  obtain ⟨hmem, hx, hy, _, _⟩ := safeActivation_singletons I X Y v u ω hroot hu hagree hsafe
  have hmemY := h.rootNeighbours_eq hu.2.1 hu.2.2 ▸ hmem
  have hsX := h.offRootComponent_eq_opposite_flipSet hu.2.2 hmem
  have hsY := h.symm.offRootComponent_eq_opposite_flipSet hu.2.1 hmemY
  rw [hy] at hsX
  rw [hx] at hsY
  unfold componentSafe11
  rw [if_pos]
  exact ⟨by rw [hsX]; rfl, by rw [hsY]; rfl,
    safeActivation_target_list I X Y v u ω hsafe (X v) (Or.inl rfl) X,
    safeActivation_target_list I X Y v u ω hsafe (Y v) (Or.inr rfl) Y⟩

theorem safeActivation_indicator_le_loss (I : PinningData V C) (X Y : V → C) (v : V)
    (u : I.graph.neighborSet v) (ω : I.Constraint → Bool)
    (hroot : X v ≠ Y v) (hu : regularAt X Y v u.val)
    (hagree : ∀ w, w ≠ v → X w = Y w) :
    (if safeActivation I X Y v u ω then (1 : ℝ) else 0) ≤ activatedLossAt I X Y v ω u := by
  by_cases hs : safeActivation I X Y v u ω
  · rw [if_pos hs, activatedLossAt, if_pos ⟨hu, hs.1⟩]
    rw [safeActivation_componentSafe11 I X Y v u ω hroot hu hagree hs]
    split_ifs <;> norm_num
  · rw [if_neg hs]
    unfold activatedLossAt
    split_ifs <;> positivity

theorem inputScore_le_expected_colourLoss (I : PinningData V C) (X Y : V → C) (v : V)
    (hroot : X v ≠ Y v) (hagree : ∀ w, w ≠ v → X w = Y w)
    (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    vertexScore I x X Y v ≤ expectReal (activityCoins I x hx)
      (fun ω => ∑ c, colourLossCount
        (activatedSet_rootLocal I X Y ω v (X v) (Y v) rfl rfl hroot hagree) c) := by
  have he (ω : I.Constraint → Bool) := sum_colourLossCount_eq I X Y v hroot hagree ω
  simp_rw [he]
  rw [expectReal_sum]
  have hs : vertexScore I x X Y v =
      ∑ u : I.graph.neighborSet v, if regularAt X Y v u.val then
        (1 - x) * x^(blockerCount I X Y v u.val) else 0 := by
    change (∑ u ∈ I.graph.neighborFinset v, incidenceDiscount I x X Y v u) = _
    rw [Finset.sum_subtype (I.graph.neighborFinset v) (p := fun u => I.graph.Adj v u)
      (by simp only [SimpleGraph.mem_neighborFinset,
          implies_true]) (fun u => incidenceDiscount I x X Y v u)]
    apply Finset.sum_congr rfl
    intro u _
    unfold incidenceDiscount regularAt
    split_ifs <;> rfl
  rw [hs]
  apply Finset.sum_le_sum
  intro u _
  by_cases hu : regularAt X Y v u.val
  · rw [if_pos hu]
    have hp := expectReal_mono (activityCoins I x hx)
      (fun ω => safeActivation_indicator_le_loss I X Y v u ω hroot hu hagree)
    have he := safeActivation_probability I X Y v u x hx
    change expectReal (activityCoins I x hx) _ = _ at he
    rw [he] at hp
    exact hp
  · rw [if_neg hu]
    have hz (ω : I.Constraint → Bool) : activatedLossAt I X Y v ω u = 0 := by
      exact if_neg (fun hh => hu hh.1)
    simp_rw [hz]
    rw [expectReal_const]

end
end ZeroFreeness.Appendix.CV

end

/-! ### Transplanted module `ZeroFreeness.Coupling.CV.SingleBlockerActivation` (`ZeroFreeness/Coupling/CV/SingleBlockerActivation.lean`) -/

section

/-! Every actual N₁₂ record lies in a unique active physical free-blocker
event. Its probability is bounded by the fresh-gain resource. -/
namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda PottsCI.FinDist RootComponentGeometry
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
variable {V C : Type*} [Fintype V] [Fintype C]

lemma rootNeighbours_empty_of_flipSet_card_one (F : HardListInstance V C) (X : V → C)
    (u : V) (c : C) (hc : c ≠ X u) (hs : (flipSet F.graph X u c).card = 1) :
    rootNeighbours F X u c = ∅ := by
  have hh := rootFlip_card_ge_neighbours F X u c hc
  apply Finset.card_eq_zero.mp
  omega

lemma rootNeighbours_card_one_of_flipSet_card_two (F : HardListInstance V C) (X : V → C)
    (u : V) (c : C) (hc : c ≠ X u) (hs : (flipSet F.graph X u c).card = 2) :
    (rootNeighbours F X u c).card = 1 := by
  have hh := rootFlip_card_ge_neighbours F X u c hc
  have hn : rootNeighbours F X u c ≠ ∅ := by
    intro he
    have hsing := root_flipSet_singleton_of_no_neighbours F X u c hc he
    rw [hsing, Finset.card_singleton] at hs
    contradiction
  have hpos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hn)
  omega

lemma componentSafe12_neighbour_shapes
    {FX FY : HardListInstance V C} {X Y : V → C} {v u : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b)
    (hu : u ∈ rootNeighbours FX X v c)
    (hsafe : componentSafe12 FX FY X Y v u c = 1) :
    ∃ w, ((rootNeighbours FY Y u a = {w} ∧ rootNeighbours FX X u b = ∅) ∨
      (rootNeighbours FY Y u a = ∅ ∧ rootNeighbours FX X u b = {w})) ∧
      a ∈ FY.list u ∧ b ∈ FX.list u := by
  have huv := rootNeighbour_ne_root hu
  have huY : u ∈ rootNeighbours FY Y v c := h.rootNeighbours_eq hca hcb ▸ hu
  have huc := (mem_rootNeighbours.mp hu).2
  have hucY := (mem_rootNeighbours.mp huY).2
  have hsca : a ≠ Y u := by rw [hucY]; exact hca.symm
  have hscb : b ≠ X u := by rw [huc]; exact hcb.symm
  have hSX := h.offRootComponent_eq_opposite_flipSet hcb hu
  have hSY := h.symm.offRootComponent_eq_opposite_flipSet hca huY
  unfold componentSafe12 at hsafe
  split_ifs at hsafe with hh
  have ha : a ∈ FY.list u := by
    rw [← h.offRoot_list_eq u huv, ← h.X_root]
    exact hh.2.1
  have hb : b ∈ FX.list u := by
    rw [h.offRoot_list_eq u huv, ← h.Y_root]
    exact hh.2.2
  have hshape := hh.1
  rw [h.X_root, h.Y_root, hSX, hSY] at hshape
  rcases hshape with ⟨h1, h2⟩ | ⟨h2, h1⟩
  · obtain ⟨w, hw⟩ := Finset.card_eq_one.mp
      (rootNeighbours_card_one_of_flipSet_card_two FX X u b hscb h2)
    exact ⟨w, Or.inr ⟨rootNeighbours_empty_of_flipSet_card_one FY Y u a hsca h1, hw⟩, ha, hb⟩
  · obtain ⟨w, hw⟩ := Finset.card_eq_one.mp
      (rootNeighbours_card_one_of_flipSet_card_two FY Y u a hsca h2)
    exact ⟨w, Or.inl ⟨hw, rootNeighbours_empty_of_flipSet_card_one FX X u b hscb h1⟩, ha, hb⟩

def blockerFreeConstraint (I : PinningData V C) (X Y : V → C) (v : V)
    (u : I.graph.neighborSet v) (w : freeBlockers I X Y v u.val) : I.Constraint :=
  rootFreeConstraint I u.val ⟨w.val, by
    change I.graph.Adj u.val w.val
    simpa only [SimpleGraph.mem_neighborFinset] using (Finset.mem_filter.mp w.property).1⟩

lemma blockerFreeConstraint_mem_targets (I : PinningData V C) (X Y : V → C) (v : V)
    (u : I.graph.neighborSet v) (w : freeBlockers I X Y v u.val) :
    blockerFreeConstraint I X Y v u w ∈ targetConstraints I X Y v u.val := by
  exact (mem_targetConstraints I X Y v u.val _).mpr
    ⟨w.val, rfl, (Finset.mem_filter.mp w.property).2.2⟩

lemma blockerFreeConstraint_ne_root (I : PinningData V C) (X Y : V → C) (v : V)
    (u : I.graph.neighborSet v) (w : freeBlockers I X Y v u.val) :
    blockerFreeConstraint I X Y v u w ≠ rootFreeConstraint I v u := by
  apply rootFreeConstraint_edge_ne I v u _ w.val rfl
  exact (Finset.mem_filter.mp w.property).2.1

def singleBlockerActivation (I : PinningData V C) (X Y : V → C) (v : V)
    (u : I.graph.neighborSet v) (w : freeBlockers I X Y v u.val) (ω : I.Constraint → Bool) : Prop :=
  coinPattern {rootFreeConstraint I v u, blockerFreeConstraint I X Y v u w}
    ((targetConstraints I X Y v u.val) \ {rootFreeConstraint I v u, blockerFreeConstraint I X Y v u w}) ω

theorem singleBlockerActivation_probability (I : PinningData V C) (X Y : V → C) (v : V)
    (u : I.graph.neighborSet v) (w : freeBlockers I X Y v u.val)
    (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    expectReal (activityCoins I x hx)
      (fun ω => if singleBlockerActivation I X Y v u w ω then (1 : ℝ) else 0) =
      (1 - x)^2 * x^(blockerCount I X Y v u.val - 1) := by
  let A : Finset I.Constraint := {rootFreeConstraint I v u, blockerFreeConstraint I X Y v u w}
  let D := targetConstraints I X Y v u.val
  have hA : A.card = 2 := by
    simp only [Finset.mem_singleton, (blockerFreeConstraint_ne_root I X Y v u w).symm,
        not_false_eq_true, Finset.card_insert_of_notMem, Finset.card_singleton, Nat.reduceAdd, A]
  have hsub : A ⊆ D := by
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact targetConstraints_root_edge_mem I X Y v u
    · rw [Finset.mem_singleton] at hk
      exact hk ▸ blockerFreeConstraint_mem_targets I X Y v u w
  have hD : (D \ A).card = blockerCount I X Y v u.val - 1 := by
    rw [Finset.card_sdiff_of_subset hsub, hA]
    have he := targetConstraints_erase_root_card I X Y v u
    rw [Finset.card_erase_of_mem (targetConstraints_root_edge_mem I X Y v u)] at he
    change D.card - 1 = blockerCount I X Y v u.val at he
    omega
  have hp := coinPatternProbability_eq_inactive x hx A (D \ A) Finset.disjoint_sdiff
  change expectReal (activityCoins I x hx) _ = _ at hp
  change expectReal (activityCoins I x hx) (fun ω => if coinPattern A (D \ A) ω then (1 : ℝ) else 0) = _
  simpa only [hA, hD] using hp

lemma active_target_other_eq_blocker (I : PinningData V C) (X Y : V → C) (v : V)
    (u : I.graph.neighborSet v) (ω : I.Constraint → Bool)
    (hu : regularAt X Y v u.val) (hagree : ∀ t, t ≠ v → X t = Y t)
    (w : V) (hw : I.graph.Adj u.val w)
    (hNX : ∀ t, t ∈ rootNeighbours (activeHardListInstance I (activatedSet I X ω)) X u.val (Y v) → t = w)
    (hNY : ∀ t, t ∈ rootNeighbours (activeHardListInstance I (activatedSet I Y ω)) Y u.val (X v) → t = w)
    (ha : X v ∈ (activeHardListInstance I (activatedSet I Y ω)).list u.val)
    (hb : Y v ∈ (activeHardListInstance I (activatedSet I X ω)).list u.val)
    (k : I.Constraint) (hk : k ∈ targetConstraints I X Y v u.val)
    (hne : k ≠ rootFreeConstraint I v u) (hcoin : ω k = true) :
    k = rootFreeConstraint I u.val ⟨w, hw⟩ := by
  have hsat := targetConstraints_satisfied I X Y v u.val hu hagree k hk
  rw [mem_targetConstraints] at hk
  cases k with
  | inl e =>
    obtain ⟨t, he, ht⟩ := hk
    have htv : t ≠ v := by
      intro hh
      apply hne
      apply congrArg Sum.inl
      apply Subtype.ext
      exact he.trans ((congrArg (fun z => s(u.val, z)) hh).trans Sym2.eq_swap)
    have hcol : X t = X v ∨ X t = Y v := by
      change X t = X v ∨ X t = Y v ∨ Y t = X v ∨ Y t = Y v at ht
      rw [← hagree t htv] at ht
      tauto
    have hax : (activeGraph I (activatedSet I X ω)).Adj u.val t :=
      ⟨e, (mem_activatedSet I X ω _).mpr ⟨hcoin, hsat.1⟩, he⟩
    have hay : (activeGraph I (activatedSet I Y ω)).Adj u.val t :=
      ⟨e, (mem_activatedSet I Y ω _).mpr ⟨hcoin, hsat.2⟩, he⟩
    have htw : t = w := hcol.elim
      (fun hh => hNY t (mem_rootNeighbours.mpr ⟨hay, (hagree t htv).symm.trans hh⟩))
      (fun hh => hNX t (mem_rootNeighbours.mpr ⟨hax, hh⟩))
    apply congrArg Sum.inl
    apply Subtype.ext
    exact he.trans (congrArg (fun t => s(u.val, t)) htw)
  | inr i =>
    obtain ⟨t, c, i⟩ := i
    obtain ⟨rfl, hc⟩ := hk
    rcases hc with rfl | rfl
    · have hlist := (Potts.mem_activeList_activated I Y ω u.val (X v)).mp ha
      exact (hlist ⟨⟨i, hcoin⟩, hsat.2⟩).elim
    · have hlist := (Potts.mem_activeList_activated I X ω u.val (Y v)).mp hb
      exact (hlist ⟨⟨i, hcoin⟩, hsat.1⟩).elim

/-- The graph record itself identifies one physical blocker; every other
collected target bit must be false. -/
theorem componentSafe12_implies_singleBlocker (I : PinningData V C) (X Y : V → C) (v : V)
    (u : I.graph.neighborSet v) (ω : I.Constraint → Bool)
    (hroot : X v ≠ Y v) (hu : regularAt X Y v u.val)
    (hagree : ∀ t, t ≠ v → X t = Y t) (hcoin : ω (rootFreeConstraint I v u) = true)
    (hsafe : componentSafe12 (activeHardListInstance I (activatedSet I X ω))
      (activeHardListInstance I (activatedSet I Y ω)) X Y v u.val (X u.val) = 1) :
    ∃ w : freeBlockers I X Y v u.val, singleBlockerActivation I X Y v u w ω := by
  let FX := activeHardListInstance I (activatedSet I X ω)
  let FY := activeHardListInstance I (activatedSet I Y ω)
  let h := activatedSet_rootLocal I X Y ω v (X v) (Y v) rfl rfl hroot hagree
  have hmem : u.val ∈ rootNeighbours FX X v (X u.val) :=
    (activeRootIncidence_iff_coin I X v (X u.val) hu.2.1 ω u).mpr ⟨rfl, hcoin⟩
  obtain ⟨w, hshape, ha, hb⟩ := componentSafe12_neighbour_shapes h hu.2.1 hu.2.2 hmem hsafe
  change (rootNeighbours FY Y u.val (X v) = {w} ∧ rootNeighbours FX X u.val (Y v) = ∅) ∨
    (rootNeighbours FY Y u.val (X v) = ∅ ∧ rootNeighbours FX X u.val (Y v) = {w}) at hshape
  have hNX : ∀ t, t ∈ rootNeighbours FX X u.val (Y v) → t = w := by
    intro t ht
    rcases hshape with ⟨_, he⟩ | ⟨_, he⟩
    · rw [he] at ht
      exact (Finset.notMem_empty t ht).elim
    · simpa only [he, Finset.mem_singleton] using ht
  have hNY : ∀ t, t ∈ rootNeighbours FY Y u.val (X v) → t = w := by
    intro t ht
    rcases hshape with ⟨he, _⟩ | ⟨he, _⟩
    · simpa only [he, Finset.mem_singleton] using ht
    · rw [he] at ht
      exact (Finset.notMem_empty t ht).elim
  have hwmem : w ∈ rootNeighbours FX X u.val (Y v) ∨ w ∈ rootNeighbours FY Y u.val (X v) := by
    rcases hshape with ⟨he, _⟩ | ⟨_, he⟩
    · exact Or.inr (by simp only [he, Finset.mem_singleton])
    · exact Or.inl (by simp only [he, Finset.mem_singleton])
  have hwphysical : I.graph.Adj u.val w := by
    rcases hwmem with hw | hw
    · exact activeGraph_le_original I _ (mem_rootNeighbours.mp hw).1
    · exact activeGraph_le_original I _ (mem_rootNeighbours.mp hw).1
  have hwv : w ≠ v := by
    intro hh
    rcases hwmem with hw | hw
    · exact hroot (hh ▸ (mem_rootNeighbours.mp hw).2)
    · exact hroot ((hh ▸ (mem_rootNeighbours.mp hw).2).symm)
  have hwtarget : targetAt X Y v w := by
    rcases hwmem with hw | hw
    · exact Or.inr (Or.inl (mem_rootNeighbours.mp hw).2)
    · exact Or.inr (Or.inr (Or.inl (mem_rootNeighbours.mp hw).2))
  let wi : freeBlockers I X Y v u.val :=
    ⟨w, Finset.mem_filter.mpr ⟨by simpa only [SimpleGraph.mem_neighborFinset] using hwphysical, hwv,
        hwtarget⟩⟩
  have hwcoin : ω (blockerFreeConstraint I X Y v u wi) = true := by
    rcases hwmem with hw | hw
    · have hed := (mem_rootNeighbours.mp hw).1
      change (activeGraph I (activatedSet I X ω)).Adj u.val w at hed
      rw [activeGraph_root_adj_iff I _ u.val ⟨w, hwphysical⟩] at hed
      exact ((mem_activatedSet I X ω _).mp hed).1
    · have hed := (mem_rootNeighbours.mp hw).1
      change (activeGraph I (activatedSet I Y ω)).Adj u.val w at hed
      rw [activeGraph_root_adj_iff I _ u.val ⟨w, hwphysical⟩] at hed
      exact ((mem_activatedSet I Y ω _).mp hed).1
  refine ⟨wi, ?_⟩
  unfold singleBlockerActivation coinPattern
  constructor
  · intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact hcoin
    · rw [Finset.mem_singleton] at hk
      exact hk ▸ hwcoin
  · intro k hk
    obtain ⟨hkt, hkne⟩ := Finset.mem_sdiff.mp hk
    apply Bool.eq_false_iff.mpr
    intro hktrue
    have hkr : k ≠ rootFreeConstraint I v u := fun hh => hkne (by simp only [hh, Finset.mem_insert,
        Finset.mem_singleton, true_or])
    have heq := active_target_other_eq_blocker I X Y v u ω hu hagree w hwphysical hNX hNY ha hb k hkt hkr hktrue
    apply hkne
    exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr heq)

theorem activatedGainAt_le_singleBlocker_events (I : PinningData V C) (X Y : V → C) (v : V)
    (u : I.graph.neighborSet v) (ω : I.Constraint → Bool)
    (hroot : X v ≠ Y v) (hagree : ∀ t, t ≠ v → X t = Y t) :
    activatedGainAt I X Y v ω u ≤
      ∑ w : freeBlockers I X Y v u.val,
        if singleBlockerActivation I X Y v u w ω then (1 : ℝ) else 0 := by
  have hnonneg : 0 ≤ ∑ w : freeBlockers I X Y v u.val,
      if singleBlockerActivation I X Y v u w ω then (1 : ℝ) else 0 := by
    apply Finset.sum_nonneg
    intro w _
    split_ifs <;> norm_num
  unfold activatedGainAt
  split_ifs with hu hav
  · by_cases hs : componentSafe12 (activeHardListInstance I (activatedSet I X ω))
        (activeHardListInstance I (activatedSet I Y ω)) X Y v u.val (X u.val) = 1
    · rw [hs, Nat.cast_one]
      obtain ⟨w, hw⟩ := componentSafe12_implies_singleBlocker I X Y v u ω hroot hu.1 hagree hu.2 hs
      calc
        _ = if singleBlockerActivation I X Y v u w ω then (1 : ℝ) else 0 := by rw [if_pos hw]
        _ ≤ _ := by
          apply Finset.single_le_sum _ (Finset.mem_univ w)
          intro t _
          split_ifs <;> norm_num
    · have hh := componentSafety_sum_le_one (activeHardListInstance I (activatedSet I X ω))
        (activeHardListInstance I (activatedSet I Y ω)) X Y v u.val (X u.val)
      have hz : componentSafe12 (activeHardListInstance I (activatedSet I X ω))
          (activeHardListInstance I (activatedSet I Y ω)) X Y v u.val (X u.val) = 0 := by omega
      rw [hz, Nat.cast_zero]
      exact hnonneg
  · exact hnonneg
  · exact hnonneg

theorem expected_activatedGainAt_le (I : PinningData V C) (X Y : V → C) (v : V)
    (u : I.graph.neighborSet v) (hroot : X v ≠ Y v)
    (hagree : ∀ t, t ≠ v → X t = Y t) (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    expectReal (activityCoins I x hx) (fun ω => activatedGainAt I X Y v ω u) ≤
      if regularAt X Y v u.val then
        (freeBlockers I X Y v u.val).card * (1 - x)^2 * x^(blockerCount I X Y v u.val - 1) else 0 := by
  by_cases hu : regularAt X Y v u.val
  · rw [if_pos hu]
    have hp := expectReal_mono (activityCoins I x hx)
      (fun ω => activatedGainAt_le_singleBlocker_events I X Y v u ω hroot hagree)
    rw [expectReal_sum] at hp
    simp only [singleBlockerActivation_probability I X Y v u _ x hx,
      Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul] at hp
    exact hp.trans_eq (by ring)
  · rw [if_neg hu]
    have hz (ω : I.Constraint → Bool) : activatedGainAt I X Y v ω u = 0 :=
      if_neg (fun hh => hu hh.1)
    simp_rw [hz]
    rw [expectReal_const]

/-- No N₁₂ credit exceeds the actual physical single-blocker probability.
The availability restriction can only discard events. -/
theorem expected_colourGain_le_singleBlockerTotal (I : PinningData V C) (X Y : V → C) (v : V)
    (hroot : X v ≠ Y v) (hagree : ∀ t, t ≠ v → X t = Y t)
    (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    expectReal (activityCoins I x hx)
      (fun ω => ∑ c, colourGainCount
        (activatedSet_rootLocal I X Y ω v (X v) (Y v) rfl rfl hroot hagree) c) ≤
      singleBlockerTotal I x X Y v := by
  have he (ω : I.Constraint → Bool) := sum_colourGainCount_eq I X Y v hroot hagree ω
  simp_rw [he]
  rw [expectReal_sum]
  have hs := Finset.sum_le_sum (s := Finset.univ)
    (fun u _ => expected_activatedGainAt_le I X Y v u hroot hagree x hx)
  apply hs.trans_eq
  unfold singleBlockerTotal
  exact (Finset.sum_subtype (I.graph.neighborFinset v) (p := fun u => I.graph.Adj v u)
    (by simp only [SimpleGraph.mem_neighborFinset,
        implies_true]) (fun u => if regularAt X Y v u then
      (freeBlockers I X Y v u).card * (1 - x)^2 * x^(blockerCount I X Y v u - 1) else 0)).symm

end
end ZeroFreeness.Appendix.CV

end

/-! ### Transplanted module `ZeroFreeness.Coupling.CV.GeometricDrift` (`ZeroFreeness/Coupling/CV/GeometricDrift.lean`) -/

section

/-! The actual adjacent CV coupling contracts the geometric metric.
Every component of the drift is discharged by the preceding graph,
activation, finite-certificate and scalar theorems. -/
namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda PottsCI.FinDist RootComponentGeometry
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
variable {V C : Type*} [Fintype V] [Fintype C] [Nonempty V] [Nonempty C]

def optimizedAdjacentChoices (I : PinningData V C) (X Y : V → C) (v : V)
    (hroot : X v ≠ Y v) (hagree : ∀ u, u ≠ v → X u = Y u) :
    AdjacentChoices I X Y v hroot hagree :=
  fun ω => optimizedChoice (activatedSet_rootLocal I X Y ω v (X v) (Y v) rfl rfl hroot hagree)

lemma adjacent_hamCard_one (I : PinningData V C) (X Y : V → C) (v : V)
    (hroot : X v ≠ Y v) (hagree : ∀ u, u ≠ v → X u = Y u) : hamCard X Y = 1 := by
  have hh := rootLocal_ham_one
    (activatedSet_rootLocal I X Y (fun _ => false) v (X v) (Y v) rfl rfl hroot hagree)
  change (hamCard X Y : ℝ) = 1 at hh
  exact_mod_cast hh

lemma adjacent_outputScore (I : PinningData V C) (x : ℝ) (X Y : V → C) (v : V)
    (hroot : X v ≠ Y v) (hagree : ∀ u, u ≠ v → X u = Y u) :
    outputScore I x X Y = vertexScore I x X Y v := by
  unfold outputScore
  rw [Finset.sum_eq_single v]
  · exact if_pos hroot
  · intro u _ huv
    exact if_neg ((fun hn => hn (hagree u huv)))
  · simp only [Finset.mem_univ, not_true_eq_false, ne_eq, ite_not, ite_eq_left_iff,
      IsEmpty.forall_iff]

lemma averaged_geometric_cost_le (I : PinningData V C) (X Y : V → C) (v : V)
    (hroot : X v ≠ Y v) (hagree : ∀ u, u ≠ v → X u = Y u)
    (choice : AdjacentChoices I X Y v hroot hagree) (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1)
    {Δ : ℕ} (hΔ : 0 < Δ) (hdegree : ∀ u, I.graph.degree u ≤ Δ)
    (hq : (1809 / 1000 : ℝ) * Δ ≤ Fintype.card C) :
    averagedCost I X Y v hroot hagree choice x hx (geometricMetric I x) ≤
      averagedCost I X Y v hroot hagree choice x hx ham -
        (17 / (200 * Fintype.card C)) * averagedCost I X Y v hroot hagree choice x hx (outputScore I x) := by
  have hp := expectReal_mono (activityCoins I x hx) fun ω =>
    cost_le_cost (adjacentHardCoupling I X Y v hroot hagree choice ω)
      (geometricMetric_path_upper I hx hΔ hdegree hq)
  simp only [coupling_cost_sub, cost_mul_left] at hp
  rw [expectReal_sub, expectReal_mul_const] at hp
  exact hp

lemma averaged_hamming_charge_le (I : PinningData V C) (X Y : V → C) (v : V)
    (hroot : X v ≠ Y v) (hagree : ∀ u, u ≠ v → X u = Y u)
    (choice : AdjacentChoices I X Y v hroot hagree) (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ((Fintype.card V : ℝ) * Fintype.card C) *
        (averagedCost I X Y v hroot hagree choice x hx ham - 1) ≤
      expectReal (activityCoins I x hx) (fun ω => ∑ c,
        hardColourCharge (activatedSet_rootLocal I X Y ω v (X v) (Y v) rfl rfl hroot hagree) (choice ω) c) := by
  have hp := expectReal_mono (activityCoins I x hx) fun ω =>
    fullHardCoupling_cost_charge_le
      (activatedSet_rootLocal I X Y ω v (X v) (Y v) rfl rfl hroot hagree) (choice ω)
  rw [expectReal_mul_const, expectReal_sub, expectReal_const] at hp
  exact hp

lemma actual_geometric_coefficients (q d θ L : ℝ) (hq : q ≠ 0) (hd : d ≠ 0) :
    gammaGain (q / d) d = (17 / (200 * q)) * (q - d - 2) ∧
    gammaLoss (q / d) d θ (L / d) =
      (17 / (200 * q)) * (q - (81 / 250) * θ * L + 2 + (1 + 81 / 250) * d) := by
  unfold gammaGain gammaLoss
  constructor
  · field_simp
  · field_simp
    ring

/-- The fully assembled metric drift is bounded by the expectation of the
actual corrected colour charges. -/
theorem averaged_geometric_drift_corrected_le
    (I : PinningData V C) (X Y : V → C) (v : V)
    (hroot : X v ≠ Y v) (hagree : ∀ u, u ≠ v → X u = Y u)
    (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) {Δ : ℕ}
    (hΔ : 0 < Δ) (hdegree : I.DegreeBound Δ)
    (hq : (1809 / 1000 : ℝ) * Δ ≤ Fintype.card C)
    {gain loss : ℝ} (hg0 : 0 ≤ gain) (hl0 : 0 ≤ loss)
    (hg : gain = gammaGain ((Fintype.card C : ℝ) / Δ) Δ)
    (hl : loss = gammaLoss ((Fintype.card C : ℝ) / Δ) Δ (1 - x)
      (lowAvailabilityMass I X Y v x / Δ)) :
    ((Fintype.card V : ℝ) * Fintype.card C) *
      (averagedCost I X Y v hroot hagree (optimizedAdjacentChoices I X Y v hroot hagree)
        x hx (geometricMetric I x) - geometricMetric I x X Y) ≤
      expectReal (activityCoins I x hx) (fun ω =>
        let h := activatedSet_rootLocal I X Y ω v (X v) (Y v) rfl rfl hroot hagree
        ∑ c, correctedHardColourCharge h (optimizedChoice h) gain loss c) := by
  let choice := optimizedAdjacentChoices I X Y v hroot hagree
  let n : ℝ := (Fintype.card V : ℝ) * Fintype.card C
  let w : ℝ := 17 / (200 * Fintype.card C)
  have hn : 0 < n := by dsimp [n]; positivity
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hd : (Δ : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hΔ)
  have hfree (u : V) : I.graph.degree u ≤ Δ :=
    (Nat.le_add_right _ _).trans (hdegree u)
  have hgeom := averaged_geometric_cost_le I X Y v hroot hagree choice x hx hΔ hfree hq
  have hham := averaged_hamming_charge_le I X Y v hroot hagree choice x hx
  have hdist : geometricMetric I x X Y = 1 - w * vertexScore I x X Y v := by
    rw [geometricMetric_adjacent I hx hΔ hfree hq (adjacent_hamCard_one I X Y v hroot hagree)]
    unfold edgeLength
    rw [adjacent_outputScore I x X Y v hroot hagree]
  have hdiscount := expected_discount_decrease_le I X Y v hroot hagree choice
    (physicalLowColours I X Y v) (by intro c hc; exact (Finset.mem_filter.mp hc).2) x hx Δ hdegree
  change vertexScore I x X Y v - averagedCost I X Y v hroot hagree choice x hx (outputScore I x) ≤
    (((Fintype.card C : ℝ) - (81 / 250) * (1 - x) * lowAvailabilityMass I X Y v x +
      2 + (1 + 81 / 250) * Δ) * vertexScore I x X Y v -
      ((Fintype.card C : ℝ) - Δ - 2) * singleBlockerTotal I x X Y v) / n at hdiscount
  obtain ⟨hg', hl'⟩ := actual_geometric_coefficients (Fintype.card C : ℝ) (Δ : ℝ) (1 - x)
    (lowAvailabilityMass I X Y v x) (by positivity) hd
  rw [← hg] at hg'
  rw [← hl] at hl'
  have hdisc := mul_le_mul_of_nonneg_left ((le_div_iff₀ hn).mp hdiscount) hw
  change w * ((vertexScore I x X Y v - averagedCost I X Y v hroot hagree choice x hx (outputScore I x)) * n) ≤ _ at hdisc
  have hdisc' : n * w *
      (vertexScore I x X Y v - averagedCost I X Y v hroot hagree choice x hx (outputScore I x)) ≤
      loss * vertexScore I x X Y v - gain * singleBlockerTotal I x X Y v := by
    rw [hg', hl']
    dsimp [w] at hdisc ⊢
    convert hdisc using 1 <;> ring
  have hLoss := mul_le_mul_of_nonneg_left
    (inputScore_le_expected_colourLoss I X Y v hroot hagree x hx) hl0
  have hGain := mul_le_mul_of_nonneg_left
    (expected_colourGain_le_singleBlockerTotal I X Y v hroot hagree x hx) hg0
  have hgeom' := mul_le_mul_of_nonneg_left hgeom hn.le
  change n * averagedCost I X Y v hroot hagree choice x hx (geometricMetric I x) ≤
    n * (averagedCost I X Y v hroot hagree choice x hx ham -
      w * averagedCost I X Y v hroot hagree choice x hx (outputScore I x)) at hgeom'
  change n * _ ≤ _ at hham
  have he := congrArg (expectReal (activityCoins I x hx))
    (funext fun ω => sum_correctedHardColourCharge
      (activatedSet_rootLocal I X Y ω v (X v) (Y v) rfl rfl hroot hagree) (choice ω) gain loss)
  simp only [expectReal_sub, expectReal_add, expectReal_mul_const] at he
  change n * (averagedCost I X Y v hroot hagree choice x hx (geometricMetric I x) -
    geometricMetric I x X Y) ≤ _
  change expectReal (activityCoins I x hx) (fun ω =>
    ∑ c, correctedHardColourCharge
      (activatedSet_rootLocal I X Y ω v (X v) (Y v) rfl rfl hroot hagree) (choice ω) gain loss c) = _ at he
  change n * (averagedCost I X Y v hroot hagree choice x hx (geometricMetric I x) -
    geometricMetric I x X Y) ≤ expectReal (activityCoins I x hx) (fun ω =>
      ∑ c, correctedHardColourCharge
        (activatedSet_rootLocal I X Y ω v (X v) (Y v) rfl rfl hroot hagree) (choice ω) gain loss c)
  rw [hdist, he]
  change averagedCost I X Y v hroot hagree choice x hx (geometricMetric I x) ≤
    averagedCost I X Y v hroot hagree choice x hx ham -
      w * averagedCost I X Y v hroot hagree choice x hx (outputScore I x) at hgeom
  linarith

/-- Adjacent states have the explicit negative geometric drift claimed in
Appendix CV, after averaging the fully constructed hard couplings. -/
theorem averaged_geometric_drift_le
    (I : PinningData V C) (X Y : V → C) (v : V)
    (hroot : X v ≠ Y v) (hagree : ∀ u, u ≠ v → X u = Y u)
    (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) {Δ : ℕ}
    (hreg : Regime Δ (Fintype.card C)) (hdegree : I.DegreeBound Δ) :
    averagedCost I X Y v hroot hagree (optimizedAdjacentChoices I X Y v hroot hagree)
      x hx (geometricMetric I x) ≤ geometricMetric I x X Y -
        gap * Δ / ((Fintype.card V : ℝ) * Fintype.card C) := by
  let q : ℝ := Fintype.card C
  let d : ℝ := Δ
  let L : ℝ := lowAvailabilityMass I X Y v x
  let ρ : ℝ := q / d
  let θ : ℝ := 1 - x
  let φ : ℝ := L / d
  let gain : ℝ := gammaGain ρ d
  let loss : ℝ := gammaLoss ρ d θ φ
  have hq : (1809 / 1000 : ℝ) * Δ ≤ Fintype.card C := hreg.colours
  have hd : 0 < d := by dsimp [d]; exact_mod_cast hreg.degree_pos
  have hn : 0 < (Fintype.card V : ℝ) * Fintype.card C := by positivity
  have hθ : θ ∈ Set.Icc (0 : ℝ) 1 := ⟨by dsimp [θ]; linarith [hx.2], by dsimp [θ]; linarith [hx.1]⟩
  have hφ : φ ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · exact div_nonneg (lowAvailabilityMass_nonneg I X Y v hx.1) hd.le
    · apply (div_le_one hd).mpr
      exact (lowAvailabilityMass_le_degree I X Y v hx).trans
        (by dsimp [d]; exact_mod_cast ((Nat.le_add_right _ _).trans (hdegree v) : I.graph.degree v ≤ Δ))
  obtain ⟨hg, hl0, hl⟩ := hreg.coefficients hθ hφ
  have hactual := averaged_geometric_drift_corrected_le I X Y v hroot hagree x hx
    hreg.degree_pos hdegree hq (by change 0 ≤ gammaGain ρ d; linarith) hl0
    (gain := gain) (loss := loss) rfl rfl
  have henv := expected_correctedHardCharge_envelope I X Y v hroot hagree x hx hdegree hg hl
  change expectReal (activityCoins I x hx) (fun ω =>
      let h := activatedSet_rootLocal I X Y ω v (X v) (Y v) rfl rfl hroot hagree
      ∑ c, correctedHardColourCharge h (optimizedChoice h) gain loss c) ≤
    -q + θ * low gain loss * L + bulk * (d - L) at henv
  have hscalar := mul_le_mul_of_nonneg_left (hreg.scalar_closure hθ hφ) hd.le
  have hid : d * (-ρ + bulk * (1 - φ) + θ * φ * low gain loss) =
      -q + θ * low gain loss * L + bulk * (d - L) := by
    dsimp [ρ, φ]
    field_simp
    ring
  change d * (-ρ + bulk * (1 - φ) + θ * φ * low gain loss) ≤ d * -gap at hscalar
  rw [hid] at hscalar
  have hb := hactual.trans (henv.trans hscalar)
  have hf :
      averagedCost I X Y v hroot hagree (optimizedAdjacentChoices I X Y v hroot hagree)
        x hx (geometricMetric I x) - geometricMetric I x X Y ≤
      -(gap * Δ) / ((Fintype.card V : ℝ) * Fintype.card C) := by
    apply (le_div_iff₀ hn).mpr
    dsimp [d] at hb
    linarith
  rw [neg_div] at hf
  linarith

/-- The concrete adjacent common-coin coupling contracts by the exact
factor used in the CV path-coupling argument. -/
theorem averaged_geometric_contract
    (I : PinningData V C) (X Y : V → C) (v : V)
    (hroot : X v ≠ Y v) (hagree : ∀ u, u ≠ v → X u = Y u)
    (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) {Δ : ℕ}
    (hreg : Regime Δ (Fintype.card C)) (hdegree : I.DegreeBound Δ) :
    averagedCost I X Y v hroot hagree (optimizedAdjacentChoices I X Y v hroot hagree)
      x hx (geometricMetric I x) ≤
      (1 - gap * Δ / ((Fintype.card V : ℝ) * Fintype.card C)) * geometricMetric I x X Y := by
  have hd := averaged_geometric_drift_le I X Y v hroot hagree x hx hreg hdegree
  have hfree (u : V) : I.graph.degree u ≤ Δ :=
    (Nat.le_add_right _ _).trans (hdegree u)
  have hupper := (geometricMetric_comparison I hx hreg.degree_pos hfree hreg.colours X Y).2
  have hham : ham X Y = 1 := by
    change (hamCard X Y : ℝ) = 1
    rw [adjacent_hamCard_one I X Y v hroot hagree]
    norm_num
  rw [hham] at hupper
  have hδ : 0 ≤ gap * Δ / ((Fintype.card V : ℝ) * Fintype.card C) := by
    unfold gap
    positivity
  nlinarith

end
end ZeroFreeness.Appendix.CV

end

/-! ### Transplanted module `ZeroFreeness.Potts.Geometry.Separator` (`ZeroFreeness/Potts/Geometry/Separator.lean`) -/

section

/-!
# Exact Potts factorization across a separator

The free vertex set is explicitly `U ⊕ (S ⊕ O)`. Only the absence of
`U`--`O` edges is assumed. Boundary-count factors and all actual graph-edge
factors are split into inside and exterior factors, then the original finite
partition sum is factored. The exterior factors are independent of the
inside coloring. All algebra works over any commutative semiring, hence
both for real activities and for complex activities, including zero.
-/

namespace ZeroFreeness.Potts.Separator

open PottsCI PottsCI.FinDist
open scoped BigOperators
attribute [local instance] Classical.propDecidable

noncomputable section

local instance (priority := 2000) (A B : Type*) : DecidableEq (A → B) := Classical.decEq _

variable {U S O C R : Type*}

section Weight

variable [CommSemiring R]

end Weight

section Finite

variable [Fintype U] [Fintype S] [Fintype O] [Fintype C] [CommSemiring R]

end Finite

section Real

variable [Fintype U] [Fintype S] [Fintype O] [Fintype C]

end Real

end

end ZeroFreeness.Potts.Separator

end

/-! ### Transplanted module `ZeroFreeness.Potts.Transfer.SeparatorResponse` (`ZeroFreeness/Potts/Transfer/SeparatorResponse.lean`) -/

section

/-!
# The separator response as an actual shell average

Polynomial factors commute with semiring homomorphisms. At a positive real
base all inside and exterior factors are positive, so the exact separator
identity gives the complex normalized response as a finite average under
the actual shell marginal.
-/

namespace ZeroFreeness.Potts.Separator

open PottsCI PottsCI.FinDist
open scoped BigOperators
attribute [local instance] Classical.propDecidable

noncomputable section

local instance (priority := 2000) (A B : Type*) : DecidableEq (A → B) := Classical.decEq _

variable {U S O C R R' : Type*}

section Map

variable [CommSemiring R] [CommSemiring R']

variable [Fintype U] [Fintype S] [Fintype O] [Fintype C]

end Map

section Positive

variable [Fintype U] [Fintype S] [Fintype O] [Fintype C]

end Positive

end

end ZeroFreeness.Potts.Separator

end

/-! ### Transplanted module `ZeroFreeness.Potts.Geometry.SeparatorExterior` (`ZeroFreeness/Potts/Geometry/SeparatorExterior.lean`) -/

section

/-!
# The separator exterior as a smaller actual Potts instance

Crossing separator--outside edges are converted to boundary occurrences,
while outside--outside edges remain free edges. This file identifies the
edge-filter definition of the exterior with that actual induced instance.
-/

namespace ZeroFreeness.Potts.Separator

open PottsCI
open scoped BigOperators
attribute [local instance] Classical.propDecidable

noncomputable section

local instance (priority := 2000) (A B : Type*) : DecidableEq (A → B) := Classical.decEq _

variable {U S O C R : Type*}

variable [Fintype U] [Fintype S] [Fintype O] [Fintype C]

section Weight

variable [CommSemiring R]

end Weight

end

end ZeroFreeness.Potts.Separator

end

/-! ### Transplanted module `ZeroFreeness.Potts.Geometry.SeparatorDegree` (`ZeroFreeness/Potts/Geometry/SeparatorDegree.lean`) -/

section

/-! The actual separator exterior preserves the original constraint-degree
budget: separator edges become boundary occurrences, while outside edges
remain free. This is the closure property needed for induction. -/

namespace ZeroFreeness.Potts.Separator

open PottsCI
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false

variable {U S O C : Type*} [Fintype U] [Fintype S] [Fintype O] [Fintype C]

lemma graph_degree_eq_adj_sum {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) :
    G.degree v = ∑ w : V, if G.Adj v w then 1 else 0 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
  simp only [Finset.card_filter]

end
end ZeroFreeness.Potts.Separator

end

/-! ### Transplanted module `ZeroFreeness.Potts.Model.OptionPinning` (`ZeroFreeness/Potts/Model/OptionPinning.lean`) -/

section

/-! Actual normalized one-vertex pinning with a distinguished free root.
The type `Option O` makes the common remaining vertex set exactly `O`. -/

namespace ZeroFreeness.Potts

open PottsCI Separator
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false

variable {O C : Type*} [Fintype O] [Fintype C]

def optionMiddleData (I : PinningData (Option O) C) : PinningData O C where
  graph := I.graph.comap Option.some
  boundaryCount o := I.boundaryCount (some o)

def optionRootNeighbours (I : PinningData (Option O) C) : Finset O :=
  Finset.univ.filter (fun o => I.graph.Adj none (some o))

/-- Pin the root, dropping all conflicts that have become pinned-only. -/
def optionChildData (I : PinningData (Option O) C) (a : C) : PinningData O C :=
  addBoundarySet (optionMiddleData I) (optionRootNeighbours I) a

lemma optionChildData_count (I : PinningData (Option O) C) (a c : C) (o : O) :
    (optionChildData I a).boundaryCount o c = I.boundaryCount (some o) c +
      if I.graph.Adj none (some o) ∧ c = a then 1 else 0 := by
  simp only [optionChildData, addBoundarySet, optionMiddleData, optionRootNeighbours,
    Finset.mem_filter, Finset.mem_univ, true_and]

lemma optionMiddleData_degree (I : PinningData (Option O) C) (o : O) :
    (optionMiddleData I).graph.degree o + (if I.graph.Adj none (some o) then 1 else 0) =
      I.graph.degree (some o) := by
  simp only [graph_degree_eq_adj_sum, Fintype.sum_option]
  change (∑ w : O, if I.graph.Adj (some o) (some w) then 1 else 0) +
    (if I.graph.Adj none (some o) then 1 else 0) = _
  rw [I.graph.adj_comm none (some o)]
  omega

theorem optionChildData_constraintDegree (I : PinningData (Option O) C) (a : C) (o : O) :
    (optionChildData I a).constraintDegree o = I.constraintDegree (some o) := by
  have hb : (∑ c : C, (optionChildData I a).boundaryCount o c) =
      (∑ c : C, I.boundaryCount (some o) c) +
        (if I.graph.Adj none (some o) then 1 else 0) := by
    simp only [optionChildData_count, Finset.sum_add_distrib]
    by_cases he : I.graph.Adj none (some o) <;> simp only [he, true_and, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, Nat.add_left_cancel_iff, false_and, Finset.sum_const_zero,
        add_zero]
  rw [PinningData.constraintDegree, hb]
  change (optionMiddleData I).graph.degree o + _ = _
  rw [PinningData.constraintDegree, ← optionMiddleData_degree I o]
  omega

theorem optionChildData_degreeBound (I : PinningData (Option O) C)
    {Δ : ℕ} (hdegree : I.DegreeBound Δ) (a : C) : (optionChildData I a).DegreeBound Δ := by
  intro o
  rw [optionChildData_constraintDegree]
  exact hdegree _

theorem optionRootNeighbours_card (I : PinningData (Option O) C) :
    (optionRootNeighbours I).card = I.graph.degree none := by
  rw [optionRootNeighbours, Finset.card_filter, graph_degree_eq_adj_sum, Fintype.sum_option]
  simp only [Finset.sum_boole, Nat.cast_id, SimpleGraph.irrefl, ↓reduceIte, zero_add]

theorem optionRootNeighbours_card_le (I : PinningData (Option O) C)
    {Δ : ℕ} (hdegree : I.DegreeBound Δ) : (optionRootNeighbours I).card ≤ Δ := by
  rw [optionRootNeighbours_card]
  have hd := hdegree none
  unfold PinningData.constraintDegree at hd
  omega

end
end ZeroFreeness.Potts

end

/-! ### Transplanted module `ZeroFreeness.Coupling.Vigoda.HardRootCost` (`ZeroFreeness/Coupling/Vigoda/HardRootCost.lean`) -/

section

/-! Exact signed cost accounting for the two actual root-colour matches. -/
namespace ZeroFreeness
open PottsCI PottsCI.FinDist PottsCI.Vigoda
attribute [local instance] Classical.propDecidable
noncomputable section
variable {V C : Type*} [Fintype V] [Fintype C] [Nonempty V] [Nonempty C]
local instance hardRootCostConfigDecEq : DecidableEq (V → C) := Classical.decEq _

end
end ZeroFreeness

end

/-! ### Transplanted module `ZeroFreeness.Coupling.Vigoda.HardBaselinePartition` (`ZeroFreeness/Coupling/Vigoda/HardBaselinePartition.lean`) -/

section

/-! The true residual support is partitioned by colour. Consequently
the common matching's entire completion charge is the sum of the local
baseline charges, with zero holding contribution. -/
namespace ZeroFreeness
open PottsCI PottsCI.Vigoda PottsCI.FinDist RootComponentGeometry
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C] [Nonempty V] [Nonempty C]
local instance baselinePartitionConfigDecEq : DecidableEq (V → C) := Classical.decEq _

end
end ZeroFreeness

end

/-! ### Transplanted module `ZeroFreeness.Coupling.Vigoda.VigodaFlexibleCharge` (`ZeroFreeness/Coupling/Vigoda/VigodaFlexibleCharge.lean`) -/

section

/-! The exceptional two-neighbour certificate permits either maximizing
component when component sizes tie. -/
namespace ZeroFreeness.VigodaArithmetic
noncomputable section

end
end ZeroFreeness.VigodaArithmetic

end

/-! ### Transplanted module `ZeroFreeness.Coupling.Vigoda.VigodaFlexibleFormula` (`ZeroFreeness/Coupling/Vigoda/VigodaFlexibleFormula.lean`) -/

section

namespace ZeroFreeness.VigodaArithmetic
noncomputable section

end
end ZeroFreeness.VigodaArithmetic

end

/-! ### Transplanted module `ZeroFreeness.Coupling.Vigoda.RegularColourTwo` (`ZeroFreeness/Coupling/Vigoda/RegularColourTwo.lean`) -/

section

/-! The actual two-neighbour regular-colour case and the complete regular
colour charge bound. -/
namespace ZeroFreeness.RegularColourCharge
open Finset PottsCI PottsCI.Vigoda RootComponentGeometry VigodaArithmetic
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
variable {V C : Type*} [Fintype V] [Fintype C]

end
end ZeroFreeness.RegularColourCharge

end

/-! ### Transplanted module `ZeroFreeness.Coupling.Vigoda.HardChargeSum` (`ZeroFreeness/Coupling/Vigoda/HardChargeSum.lean`) -/

section

/-! Sum the proved actual colour charges into the conditional hard budget. -/
namespace ZeroFreeness
open PottsCI PottsCI.Vigoda RootComponentGeometry
attribute [local instance] Classical.propDecidable
noncomputable section
variable {V C : Type*} [Fintype V] [Fintype C]

variable [Nonempty V] [Nonempty C]

end
end ZeroFreeness

end

/-! ### Transplanted module `ZeroFreeness.Coupling.Vigoda.HardCouplingCost` (`ZeroFreeness/Coupling/Vigoda/HardCouplingCost.lean`) -/

section

/-!
# The actual conditional hard coupling bound

The full matrix contains the common moves, every regular-colour matching,
and the two root-colour matchings. All transition capacities, residual
support decompositions, and component cost bounds are already proved for
the actual hard kernels. This module sums their charges and completes the
remaining mass to a genuine coupling.
-/

namespace ZeroFreeness

open PottsCI PottsCI.FinDist PottsCI.Vigoda RegularColourCharge
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section

variable {V C : Type*} [Fintype V] [Fintype C] [Nonempty V] [Nonempty C]

end
end ZeroFreeness

end

/-! ### Transplanted module `ZeroFreeness.Coupling.Vigoda.RootBoundary` (`ZeroFreeness/Coupling/Vigoda/RootBoundary.lean`) -/

section

/-!
# Boundary sensitivity of the actual root children

Single-occurrence soft boundary sensitivity is telescoped over the exact
remaining root-neighbour set. This discharges the boundary-input part of
stationary comparison using the original graph's degree bound.
-/

namespace ZeroFreeness.Potts

open PottsCI PottsCI.FinDist PottsCI.Vigoda
attribute [local instance] Classical.propDecidable

noncomputable section

local instance (priority := 2000) (α : Type*) : DecidableEq α := Classical.decEq α

variable {V C : Type*} [Fintype V] [Fintype C]

end

end ZeroFreeness.Potts

end

/-! ### Transplanted module `ZeroFreeness.Coupling.Vigoda.RootCoupling` (`ZeroFreeness/Coupling/Vigoda/RootCoupling.lean`) -/

section

/-!
# Coupling bounds for the actual newly pinned root laws

This file instantiates the stationary-comparison endgame on the two actual
`pinVertex` children and their common root-deleted middle instance.
The remaining concrete one-step inputs remain explicit in each theorem.
-/

namespace ZeroFreeness.Potts

open PottsCI PottsCI.FinDist
attribute [local instance] Classical.propDecidable

noncomputable section

variable {V C : Type*} [Fintype V] [Fintype C] [Nonempty C]

end

end ZeroFreeness.Potts

end

/-! ### Transplanted module `ZeroFreeness.Coupling.Vigoda.RootCI` (`ZeroFreeness/Coupling/Vigoda/RootCI.lean`) -/

section

/-!
# Actual root coupling independence from the conditional hard estimate

All activation averaging, boundary perturbation, stationary comparison,
root-state identifications, and strict-regime endpoint limits are theorems.
This module exposes the local estimate for the actual hard flip kernels
as an input. `PottsCITheorem.lean` proves that estimate and discharges it.
-/

namespace ZeroFreeness.Potts

open PottsCI PottsCI.FinDist
attribute [local instance] Classical.propDecidable

noncomputable section

variable {V C : Type*} [Fintype V] [Fintype C] [Nonempty C]

end

end ZeroFreeness.Potts

end

/-! ### Transplanted module `ZeroFreeness.Coupling.Vigoda.PottsCITheorem` (`ZeroFreeness/Coupling/Vigoda/PottsCITheorem.lean`) -/

section

/-! Coupling independence for the actual pinned Potts distributions.
The conditional hard estimate is proved here, rather than supplied as an
assumption to the stationary-comparison theorem. -/

namespace ZeroFreeness
open PottsCI PottsCI.FinDist PottsCI.Vigoda
attribute [local instance] Classical.propDecidable
noncomputable section

variable {V C : Type*} [Fintype V] [Fintype C]

namespace Potts
variable [Nonempty C]

end Potts
end
end ZeroFreeness

end

/-! ### Transplanted module `ZeroFreeness.Coupling.Vigoda.OptionCI` (`ZeroFreeness/Coupling/Vigoda/OptionCI.lean`) -/

section

/-! Coupling independence for the actual normalized children of arbitrary
boundary-count data with one distinguished free root. -/

namespace ZeroFreeness.Potts

open PottsCI PottsCI.FinDist PottsCI.Vigoda
attribute [local instance] Classical.propDecidable
noncomputable section

variable {O C : Type*} [Fintype O] [Fintype C] [Nonempty C]

end
end ZeroFreeness.Potts

end

/-! ### Transplanted module `ZeroFreeness.Coupling.CV.RootCI` (`ZeroFreeness/Coupling/CV/RootCI.lean`) -/

section

/-! Complete CV coupling independence for the actual normalized root
children, including empty remaining graphs and both real endpoints. -/
namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.FinDist ZeroFreeness.Potts
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {V C : Type*} [Fintype V] [Fintype C] [Nonempty C]
local instance cvRootCIConfigDecEq : DecidableEq (V → C) := Classical.decEq _

def ciConstant : ℝ := 2 / (metricLower * gap)

lemma ciConstant_bounds : 0 < ciConstant ∧ ciConstant = 409060125 / 50858 ∧
    ciConstant < 804319 / 100 := by norm_num [ciConstant, metricLower, gap]

lemma regime_colours_slack {Δ : ℕ} (h : Regime Δ (Fintype.card C)) : Δ + 2 ≤ Fintype.card C := by
  have hs := h.slack
  exact_mod_cast hs

/-- All concrete adjacent-drift hypotheses are discharged. -/
theorem soft_adjacent_contraction [Nonempty V]
    (I : PinningData V C) {Δ : ℕ} (hreg : Regime Δ (Fintype.card C)) (hd : I.DegreeBound Δ)
    (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) : AdjacentSoftContraction I Δ x hx0 hx1 := by
  intro X Y hXY
  obtain ⟨v, hv, hagree⟩ := ZeroFreeness.exists_unique_disagreement hXY
  have hd0 : 0 < Δ := hreg.degree_pos
  have hq := hreg.colours
  have hfree (u : V) : I.graph.degree u ≤ Δ := (Nat.le_add_right _ _).trans (hd u)
  have hh := (soft_W_le_averagedCost I X Y v hv hagree
    (optimizedAdjacentChoices I X Y v hv hagree) x hx0 hx1 (geometricMetric I x)
    (geometricMetric_nonneg I ⟨hx0.le, hx1.le⟩ hd0 hfree hq)).trans
      (averaged_geometric_contract I X Y v hv hagree x ⟨hx0.le, hx1.le⟩ hreg hd)
  rwa [geometricMetric_adjacent I ⟨hx0.le, hx1.le⟩ hd0 hfree hq hXY] at hh

variable {O : Type*} [Fintype O]

theorem optionChild_soft_boundary_W_le [Nonempty O]
    (I : PinningData (Option O) C) {Δ : ℕ} (hd : I.DegreeBound Δ)
    (a : C) (X : O → C) (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    W ham (softCVKernel (optionChildData I a) x hx0 hx1 X)
      (softCVKernel (optionMiddleData I) x hx0 hx1 X) ≤
        (1 - x) * Δ / ((Fintype.card O : ℝ) * Fintype.card C) := by
  apply (softCVKernel_addBoundarySet_W_le
    (optionMiddleData I) (optionRootNeighbours I) a X x hx0 hx1).trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  exact_mod_cast optionRootNeighbours_card_le I hd

/-- The exact interior bound has an extra factor `1-x`. -/
theorem option_root_ci_open [Nonempty O]
    (I : PinningData (Option O) C) {Δ : ℕ} (hreg : Regime Δ (Fintype.card C))
    (hd : I.DegreeBound Δ) (a b : C)
    (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    W ham ((optionChildData I a).gibbs x hx0.le ((optionChildData I a).partition_pos_of_parameter_pos hx0))
      ((optionChildData I b).gibbs x hx0.le ((optionChildData I b).partition_pos_of_parameter_pos hx0)) ≤
        2 * (1 - x) / (metricLower * gap) := by
  have hd0 : 0 < Δ := hreg.degree_pos
  have hchild (c : C) := optionChildData_degreeBound I hd c
  have hcomp (c : C) := gibbs_comparison_of_adjacent
    (optionChildData I c) (optionMiddleData I) hd0
    (fun u => (Nat.le_add_right _ _).trans (hchild c u)) hreg.colours x hx0 hx1
    (soft_adjacent_contraction _ hreg (hchild c) x hx0 hx1)
    (fun X => optionChild_soft_boundary_W_le I hd c X x hx0 hx1)
  have ht := W_triangle ham_nonneg ham_nonneg ham_nonneg ham_triangle
    ((optionChildData I a).gibbs x hx0.le ((optionChildData I a).partition_pos_of_parameter_pos hx0))
    ((optionMiddleData I).gibbs x hx0.le ((optionMiddleData I).partition_pos_of_parameter_pos hx0))
    ((optionChildData I b).gibbs x hx0.le ((optionChildData I b).partition_pos_of_parameter_pos hx0))
  rw [W_ham_comm ((optionMiddleData I).gibbs x hx0.le _) _] at ht
  exact (ht.trans (add_le_add (hcomp a) (hcomp b))).trans_eq (by ring)

/-- A useful finite-state endpoint lemma: uniform open-interval transport
bounds pass to activity zero, and activity one is the common product law. -/
theorem closed_gibbs_bound_of_open
    (I J : PinningData V C) {Δ : ℕ} (hI : I.DegreeBound Δ) (hJ : J.DegreeBound Δ)
    (hq : Δ + 2 ≤ Fintype.card C) {K : ℝ} (hK : 0 ≤ K)
    (hopen : ∀ (x : ℝ) (hx : 0 < x), x < 1 →
      W ham (I.gibbs x hx.le (I.partition_pos_of_parameter_pos hx))
        (J.gibbs x hx.le (J.partition_pos_of_parameter_pos hx)) ≤ K)
    (x : PinningData.NonnegativeParameter) (hx1 : (x : ℝ) ≤ 1) :
    W ham (I.nonnegativeGibbs hI hq x) (J.nonnegativeGibbs hJ hq x) ≤ K := by
  have hpos : ∀ y : PinningData.NonnegativeParameter, 0 < (y : ℝ) → (y : ℝ) ≤ 1 →
      W ham (I.nonnegativeGibbs hI hq y) (J.nonnegativeGibbs hJ hq y) ≤ K := by
    intro y hy hy1
    rcases lt_or_eq_of_le hy1 with hylt | hyeq
    · exact hopen y hy hylt
    · have hyeq' : y = ⟨1, by norm_num⟩ := Subtype.ext hyeq
      subst y
      rw [PinningData.nonnegativeGibbs, PinningData.nonnegativeGibbs, W_ham_gibbs_one]
      exact hK
  rcases eq_or_lt_of_le (show (0 : ℝ) ≤ x from x.property) with hxzero | hxpos
  · have hxeq : x = PinningData.hardParameter := Subtype.ext hxzero.symm
    subst x
    exact I.hard_W_le_of_positive_parameter_bound J hI hJ hq hardApproach tendsto_hardApproach
      (Filter.Eventually.of_forall hardApproach_pos)
      (Filter.Eventually.of_forall hardApproach_le_one)
      ham_nonneg ham_self ham_triangle ham_le_card hpos
  · exact hpos x hxpos hx1

/-- Full-interval CV root CI in either regime, on actual finite Gibbs laws,
with no external coupling or contraction premise. -/
theorem option_root_ci_of_regime
    (I : PinningData (Option O) C) {Δ : ℕ} (hreg : Regime Δ (Fintype.card C))
    (hd : I.DegreeBound Δ) (a b : C)
    (x : PinningData.NonnegativeParameter) (hx1 : (x : ℝ) ≤ 1) :
    W ham
      ((optionChildData I a).nonnegativeGibbs (optionChildData_degreeBound I hd a)
        (regime_colours_slack hreg) x)
      ((optionChildData I b).nonnegativeGibbs (optionChildData_degreeBound I hd b)
        (regime_colours_slack hreg) x) ≤
        ciConstant := by
  apply closed_gibbs_bound_of_open _ _ (optionChildData_degreeBound I hd a)
    (optionChildData_degreeBound I hd b) (regime_colours_slack hreg) ciConstant_bounds.1.le _ x hx1
  intro y hy0 hy1
  cases isEmpty_or_nonempty O with
  | inl h =>
    let := h
    rw [W_ham_eq_zero_of_isEmpty]
    exact ciConstant_bounds.1.le
  | inr h =>
    let := h
    apply (option_root_ci_open I hreg hd a b y hy0 hy1).trans
    unfold ciConstant
    apply div_le_div_of_nonneg_right _ (by norm_num [metricLower, gap])
    linarith

/-- The same bound on the critical line `q ≥ 11Δ/6`, for every degree `Δ ≥ 6`. -/
theorem option_root_ci_critical
    (I : PinningData (Option O) C) {Δ : ℕ} (hΔ : 6 ≤ Δ) (hd : I.DegreeBound Δ)
    (hq : (11 / 6 : ℝ) * Δ ≤ Fintype.card C) (a b : C)
    (x : PinningData.NonnegativeParameter) (hx1 : (x : ℝ) ≤ 1) :
    W ham
      ((optionChildData I a).nonnegativeGibbs (optionChildData_degreeBound I hd a)
        (regime_colours_slack (Or.inr ⟨hΔ, hq⟩)) x)
      ((optionChildData I b).nonnegativeGibbs (optionChildData_degreeBound I hd b)
        (regime_colours_slack (Or.inr ⟨hΔ, hq⟩)) x) ≤
        ciConstant :=
  option_root_ci_of_regime I (Or.inr ⟨hΔ, hq⟩) hd a b x hx1

end
end ZeroFreeness.Appendix.CV

end

/-! ## Bridge to the platform definitions -/

open Classical

namespace PottsCIZeroFree

noncomputable section

/-! ### Zero exponent of the pinned weight (copied from the proof of Lemma 2.1) -/

section PcritValid

variable {V : Type*} [Fintype V]

/-- A coloring of the free vertices creates no monochromatic edge outside `G[Λ]`. -/
def PcritValid (G : SimpleGraph V) (Λ : Set V) {q : ℕ} (τ : V → Fin q)
    (φ : {v // v ∉ Λ} → Fin q) : Prop :=
  (∀ u : {v // v ∉ Λ}, ∀ p, p ∈ Λ → G.Adj u p → τ p ≠ φ u) ∧
    (∀ u w : {v // v ∉ Λ}, G.Adj u w → φ u ≠ φ w)

omit [Fintype V] in
theorem pcrit_pin_subset (G : SimpleGraph V) (Λ : Set V) {q : ℕ} (τ : V → Fin q)
    (φ : {v // v ∉ Λ} → Fin q) :
    {e : Sym2 V | e ∈ G.edgeSet ∧ (∀ v ∈ e, v ∈ Λ) ∧ (e.map τ).IsDiag} ⊆
      {e : Sym2 V | e ∈ G.edgeSet ∧ (e.map (extend Λ τ φ)).IsDiag} := by
  rintro e ⟨he, hΛ, hd⟩
  refine ⟨he, ?_⟩
  induction e using Sym2.ind with
  | h a b =>
    have ha : a ∈ Λ := hΛ a (Sym2.mem_mk_left a b)
    have hb : b ∈ Λ := hΛ b (Sym2.mem_mk_right a b)
    simp only [Sym2.map_mk, Sym2.mk_isDiag_iff] at hd ⊢
    simp only [extend, ha, ↓reduceDIte, hd, hb]

omit [Fintype V] in
theorem pcrit_mono_subset_iff (G : SimpleGraph V) (Λ : Set V) {q : ℕ} (τ : V → Fin q)
    (φ : {v // v ∉ Λ} → Fin q) :
    {e : Sym2 V | e ∈ G.edgeSet ∧ (e.map (extend Λ τ φ)).IsDiag} ⊆
        {e : Sym2 V | e ∈ G.edgeSet ∧ (∀ v ∈ e, v ∈ Λ) ∧ (e.map τ).IsDiag} ↔
      PcritValid G Λ τ φ := by
  constructor
  · intro h
    refine ⟨fun u p hp hadj hτ => ?_, fun u w hadj hφ => ?_⟩
    · have hmem : s(u.1, p) ∈
          {e : Sym2 V | e ∈ G.edgeSet ∧ (e.map (extend Λ τ φ)).IsDiag} := by
        refine ⟨hadj, ?_⟩
        simp only [extend, Sym2.map_mk, u.2, ↓reduceDIte, Subtype.coe_eta, hp, hτ,
            Sym2.mk_isDiag_iff]
      exact u.2 ((h hmem).2.1 u.1 (Sym2.mem_mk_left _ _))
    · have hmem : s(u.1, w.1) ∈
          {e : Sym2 V | e ∈ G.edgeSet ∧ (e.map (extend Λ τ φ)).IsDiag} := by
        refine ⟨hadj, ?_⟩
        simp only [extend, Sym2.map_mk, u.2, ↓reduceDIte, Subtype.coe_eta, hφ, w.2,
            Sym2.mk_isDiag_iff]
      exact u.2 ((h hmem).2.1 u.1 (Sym2.mem_mk_left _ _))
  · rintro ⟨hL, hP⟩ e ⟨he, hd⟩
    induction e using Sym2.ind with
    | h a b =>
      rw [SimpleGraph.mem_edgeSet] at he
      simp only [Sym2.map_mk, Sym2.mk_isDiag_iff] at hd
      by_cases ha : a ∈ Λ <;> by_cases hb : b ∈ Λ
      · refine ⟨he, ?_, ?_⟩
        · intro v hv
          rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption
        · simpa only [Sym2.map_mk, Sym2.mk_isDiag_iff, extend, ha, ↓reduceDIte, hb] using hd
      · exfalso
        simp only [extend, ha, hb, dif_pos, dif_neg, not_false_eq_true] at hd
        exact hL ⟨b, hb⟩ a ha he.symm hd
      · exfalso
        simp only [extend, ha, hb, dif_pos, dif_neg, not_false_eq_true] at hd
        exact hL ⟨a, ha⟩ b hb he hd.symm
      · exfalso
        simp only [extend, ha, hb, dif_neg, not_false_eq_true] at hd
        exact hP ⟨a, ha⟩ ⟨b, hb⟩ he hd

theorem pcrit_pinExp_eq_zero_iff (G : SimpleGraph V) (Λ : Set V) {q : ℕ} (τ : V → Fin q)
    (φ : {v // v ∉ Λ} → Fin q) : pinExp G Λ τ φ = 0 ↔ PcritValid G Λ τ φ := by
  rw [← pcrit_mono_subset_iff, pinExp, monoCount, pinnedMono, Nat.sub_eq_zero_iff_le]
  constructor
  · intro h
    exact (Set.eq_of_subset_of_ncard_le (pcrit_pin_subset G Λ τ φ) h
      (Set.toFinite _)).symm.subset
  · intro h
    exact Set.ncard_le_ncard h (Set.toFinite _)

end PcritValid

/-! ### Transport costs: the platform `transportDist` is at most the repository's `W` -/

theorem pcrit_ham_eq {O : Type*} [Fintype O] {q : ℕ} {instC : DecidableEq (Fin q)}
    (σ σ' : O → Fin q) : ham σ σ' = @PottsCI.ham O (Fin q) _ instC σ σ' := by
  unfold ham PottsCI.ham PottsCI.hamCard
  congr 1
  rw [← Set.ncard_coe_finset]
  congr 1
  ext u
  simp only [ne_eq, Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_univ, true_and]

theorem pcrit_transportDist_le_W {W : Type*} {instF : Fintype W}
    (ρ : W → W → ℝ) (hρ : ∀ x y, 0 ≤ ρ x y) (μ ν : PottsCI.FinDist W) :
    MarkovMixing.transportDist ρ μ.w ν.w ≤ PottsCI.FinDist.W ρ μ ν := by
  apply PottsCI.FinDist.le_W
  intro γ
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro e ⟨p, hp, rfl⟩
    exact Finset.sum_nonneg fun x _ => mul_nonneg (hρ _ _) (hp.1.1 x)
  · refine ⟨fun p => γ.w p.1 p.2, ⟨⟨fun p => γ.nonneg _ _, ?_⟩, fun x => γ.sum_row x,
      fun y => γ.sum_col y⟩, ?_⟩
    · rw [Fintype.sum_prod_type]
      simp only [γ.sum_row]
      exact μ.sum_one
    · rw [PottsCI.FinDist.Coupling.cost, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      rw [mul_comm]

theorem pcrit_transportDist_le_W_ham {O : Type*} {q : ℕ} {instF : Fintype O}
    {instFF : Fintype (O → Fin q)} {instC : DecidableEq (Fin q)}
    (μ ν : PottsCI.FinDist (O → Fin q)) :
    MarkovMixing.transportDist (fun σ σ' => ham σ σ') μ.w ν.w ≤
      PottsCI.FinDist.W (@PottsCI.ham O (Fin q) instF instC) μ ν := by
  have hfun : (fun σ σ' : O → Fin q => ham σ σ') = @PottsCI.ham O (Fin q) instF instC := by
    funext σ σ'
    exact pcrit_ham_eq σ σ'
  calc MarkovMixing.transportDist (fun σ σ' => ham σ σ') μ.w ν.w
      ≤ PottsCI.FinDist.W (fun σ σ' : O → Fin q => ham σ σ') μ ν :=
        pcrit_transportDist_le_W _ (fun σ σ' => by unfold ham; positivity) μ ν
    _ = PottsCI.FinDist.W (@PottsCI.ham O (Fin q) instF instC) μ ν := by rw [hfun]

theorem pcrit_transportDist_congr {W : Type*} {i1 i2 : Fintype W} (ρ : W → W → ℝ)
    {f f' g g' : W → ℝ} (hf : f = f') (hg : g = g') :
    @MarkovMixing.transportDist W i1 ρ f g = @MarkovMixing.transportDist W i2 ρ f' g' := by
  subst hf hg
  rw [Subsingleton.elim i1 i2]

theorem pcrit_hardGibbs_w {V C : Type*} {iF : Fintype V} {iD : DecidableEq V}
    {iFC : Fintype C} {iDC : DecidableEq C} {iN : Nonempty C} (I : PottsCI.PinningData V C)
    {Δ : ℕ} (hd : I.DegreeBound Δ) (hc : Δ + 2 ≤ Fintype.card C) (σ : V → C) :
    (@PottsCI.PinningData.nonnegativeGibbs V C iF iD iFC iDC I iN Δ hd hc
        PottsCI.PinningData.hardParameter).w σ =
      @PottsCI.PinningData.weight V C iF iDC I 0 σ /
        @PottsCI.PinningData.partition V C iF iD iFC iDC I 0 :=
  rfl

/-! ### The repository's option-rooted pinning data of a platform instance -/

section PcritData

variable {n q : ℕ}

theorem pcrit_childPin_self {inst : DecidableEq (Fin n)} (τ : Fin n → Fin q) (r : Fin n)
    (a : Fin q) : @Function.update (Fin n) (fun _ => Fin q) inst τ r a r = a :=
  Function.update_self r a τ

theorem pcrit_childPin_ne {inst : DecidableEq (Fin n)} (τ : Fin n → Fin q) (r : Fin n)
    (a : Fin q) {p : Fin n} (hp : p ≠ r) :
    @Function.update (Fin n) (fun _ => Fin q) inst τ r a p = τ p :=
  Function.update_of_ne hp a τ

/-- Sums over a finite type do not depend on the `Fintype` instance. -/
theorem pcrit_sum_inst {α : Type*} {i1 i2 : Fintype α} (f : α → ℝ) :
    @Finset.sum α ℝ _ (@Finset.univ α i1) f = @Finset.sum α ℝ _ (@Finset.univ α i2) f := by
  rw [Subsingleton.elim i1 i2]

/-- The pinning `(Λ, τ)` as a repository partial colouring. -/
def pcritTau (Λ : Set (Fin n)) (τ : Fin n → Fin q) :
    PottsCI.PartialColouring (Fin n) (Fin q) where
  domain := Finset.univ.filter (fun v => v ∈ Λ)
  colour := fun v => τ v.1

theorem pcritTau_mem {Λ : Set (Fin n)} {τ : Fin n → Fin q} {v : Fin n} :
    v ∈ (pcritTau Λ τ).domain ↔ v ∈ Λ := by
  simp only [pcritTau, Finset.mem_filter, Finset.mem_univ, true_and]

theorem pcrit_mem_childSet {Λ : Set (Fin n)} {r v : Fin n} :
    v ∈ childSet Λ r ↔ v = r ∨ v ∈ Λ := by
  simp only [childSet, Set.mem_insert_iff]

/-- The free vertices of `(Λ, τ)` are the root `r` (as `none`) and the free vertices of
the child pinnings (as `some`). -/
def pcritEquiv (Λ : Set (Fin n)) (τ : Fin n → Fin q) (r : Fin n) (hr : r ∉ Λ) :
    (pcritTau Λ τ).FreeVertex ≃ Option {v : Fin n // v ∉ childSet Λ r} where
  toFun v := if h : v.1 = r then none else
    some ⟨v.1, fun hv => (pcrit_mem_childSet.mp hv).elim h
      (fun hΛ => (show v.1 ∉ (pcritTau Λ τ).domain from v.2) (pcritTau_mem.mpr hΛ))⟩
  invFun w := match w with
    | none => ⟨r, show r ∉ (pcritTau Λ τ).domain from fun h => hr (pcritTau_mem.mp h)⟩
    | some o => ⟨o.1, show o.1 ∉ (pcritTau Λ τ).domain from
        fun h => o.2 (pcrit_mem_childSet.mpr (Or.inr (pcritTau_mem.mp h)))⟩
  left_inv v := by
    dsimp only
    split_ifs with h
    · exact Subtype.ext h.symm
    · rfl
  right_inv w := by
    rcases w with _ | o
    · simp only [↓reduceDIte]
    · have : o.1 ≠ r := fun h => o.2 (pcrit_mem_childSet.mpr (Or.inl h))
      simp only [this, ↓reduceDIte, Subtype.coe_eta]

/-- The repository's `PinningData` of the pinning `(Λ, τ)`, with the root `r` as `none`. -/
def pcritData (G : SimpleGraph (Fin n)) (Λ : Set (Fin n)) (τ : Fin n → Fin q) (r : Fin n)
    (hr : r ∉ Λ) : PottsCI.PinningData (Option {v : Fin n // v ∉ childSet Λ r}) (Fin q) where
  graph := ((pcritTau Λ τ).toPinningData G).graph.comap (pcritEquiv Λ τ r hr).symm
  boundaryCount w :=
    ((pcritTau Λ τ).toPinningData G).boundaryCount ((pcritEquiv Λ τ r hr).symm w)

theorem pcritData_degreeBound (G : SimpleGraph (Fin n)) {Δ : ℕ} (hG : MaxDegLE G Δ)
    (Λ : Set (Fin n)) (τ : Fin n → Fin q) (r : Fin n) (hr : r ∉ Λ) :
    (pcritData G Λ τ r hr).DegreeBound Δ := by
  intro w
  have h1 : (pcritData G Λ τ r hr).constraintDegree w =
      ((pcritTau Λ τ).toPinningData G).constraintDegree ((pcritEquiv Λ τ r hr).symm w) := by
    unfold PottsCI.PinningData.constraintDegree
    congr 1
    rw [ZeroFreeness.Potts.Separator.graph_degree_eq_adj_sum,
      ZeroFreeness.Potts.Separator.graph_degree_eq_adj_sum]
    exact Fintype.sum_equiv (pcritEquiv Λ τ r hr).symm _ _ (fun _ => rfl)
  rw [h1, PottsCI.PartialColouring.constraintDegree_eq_degree]
  have hd := hG ((pcritEquiv Λ τ r hr).symm w).1
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card,
    Nat.card_coe_set_eq]
  exact hd

theorem pcrit_boundary_iff (G : SimpleGraph (Fin n)) (Λ : Set (Fin n)) (τ : Fin n → Fin q)
    (r : Fin n) (hr : r ∉ Λ) (a : Fin q) (u : {v : Fin n // v ∉ childSet Λ r}) (c : Fin q) :
    (ZeroFreeness.Potts.optionChildData (pcritData G Λ τ r hr) a).boundaryCount u c = 0 ↔
      (∀ p, p ∈ Λ → G.Adj u.1 p → τ p ≠ c) ∧ ¬ (G.Adj r u.1 ∧ c = a) := by
  rw [ZeroFreeness.Potts.optionChildData_count, Nat.add_eq_zero_iff]
  apply and_congr
  · change (((pcritTau Λ τ).pinnedNeighbours G _).filter
      (fun v => (pcritTau Λ τ).colour v = c)).card = 0 ↔ _
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    simp only [PottsCI.PartialColouring.pinnedNeighbours, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · intro h p hp hadj hτ
      exact h (x := ⟨p, pcritTau_mem.mpr hp⟩) hadj hτ
    · intro h v hadj hτ
      exact h v.1 (pcritTau_mem.mp v.2) hadj hτ
  · split_ifs with hh
    · simp only [false_iff, not_not]
      exact hh
    · simp only [true_iff]
      exact hh

theorem pcrit_hard_iff (G : SimpleGraph (Fin n)) (Λ : Set (Fin n)) (τ : Fin n → Fin q)
    (r : Fin n) (hr : r ∉ Λ) (a : Fin q) (φ : {v : Fin n // v ∉ childSet Λ r} → Fin q) :
    ((∀ u v, (ZeroFreeness.Potts.optionChildData (pcritData G Λ τ r hr) a).graph.Adj u v →
        φ u ≠ φ v) ∧
      ∀ u, (ZeroFreeness.Potts.optionChildData (pcritData G Λ τ r hr) a).boundaryCount u
        (φ u) = 0) ↔
    pinExp G (childSet Λ r) (childPin τ r a) φ = 0 := by
  rw [pcrit_pinExp_eq_zero_iff]
  unfold PcritValid
  simp only [pcrit_boundary_iff]
  constructor
  · rintro ⟨hP, hB⟩
    refine ⟨fun u p hp hadj => ?_, fun u w hadj => hP u w hadj⟩
    rcases pcrit_mem_childSet.mp hp with rfl | hpΛ
    · rw [childPin, pcrit_childPin_self]
      intro h
      exact (hB u).2 ⟨G.adj_symm hadj, h.symm⟩
    · have hpr : p ≠ r := fun h => hr (h ▸ hpΛ)
      rw [childPin, pcrit_childPin_ne τ r a hpr]
      exact (hB u).1 p hpΛ hadj
  · rintro ⟨hV, hP⟩
    refine ⟨fun u v hadj => hP u v hadj, fun u => ⟨fun p hp hadj => ?_, ?_⟩⟩
    · have hpr : p ≠ r := fun h => hr (h ▸ hp)
      have := hV u p (pcrit_mem_childSet.mpr (Or.inr hp)) hadj
      rwa [childPin, pcrit_childPin_ne τ r a hpr] at this
    · rintro ⟨hadj, hc⟩
      have := hV u r (pcrit_mem_childSet.mpr (Or.inl rfl)) (G.adj_symm hadj)
      rw [childPin, pcrit_childPin_self] at this
      exact this hc.symm

theorem pcrit_weight_zero (G : SimpleGraph (Fin n)) (Λ : Set (Fin n)) (τ : Fin n → Fin q)
    (r : Fin n) (hr : r ∉ Λ) (c : Fin q) {iD : DecidableEq (Fin q)}
    (φ : {v : Fin n // v ∉ childSet Λ r} → Fin q) :
    @PottsCI.PinningData.weight _ _ _ iD
        (ZeroFreeness.Potts.optionChildData (pcritData G Λ τ r hr) c) 0 φ =
      (0 : ℝ) ^ pinExp G (childSet Λ r) (childPin τ r c) φ := by
  rw [PottsCI.PinningData.weight_zero_eq]
  by_cases h : pinExp G (childSet Λ r) (childPin τ r c) φ = 0
  · rw [if_pos (show (ZeroFreeness.Potts.optionChildData (pcritData G Λ τ r hr) c).HardAdmissible φ
      from (pcrit_hard_iff G Λ τ r hr c φ).mpr h), h, pow_zero]
  · rw [if_neg (show ¬ (ZeroFreeness.Potts.optionChildData (pcritData G Λ τ r hr) c).HardAdmissible φ
      from fun h' => h ((pcrit_hard_iff G Λ τ r hr c φ).mp h')), zero_pow h]

theorem pcrit_partition_zero (G : SimpleGraph (Fin n)) (Λ : Set (Fin n)) (τ : Fin n → Fin q)
    (r : Fin n) (hr : r ∉ Λ) (c : Fin q)
    {iDO : DecidableEq {v : Fin n // v ∉ childSet Λ r}} {iFC : Fintype (Fin q)}
    {iD : DecidableEq (Fin q)} :
    @PottsCI.PinningData.partition _ _ _ iDO iFC iD
        (ZeroFreeness.Potts.optionChildData (pcritData G Λ τ r hr) c) 0 =
      normPinnedAt G (childSet Λ r) (childPin τ r c) 0 := by
  unfold PottsCI.PinningData.partition normPinnedAt
  simp only [pcrit_weight_zero]
  exact pcrit_sum_inst _

end PcritData

/-! ### Main argument -/

theorem pcrit_main (q Δ : ℕ) (hΔ : 2 ≤ Δ) (hq : 6 * q = 11 * Δ) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ CouplingIndependent q (GDelta Δ) C₀ {0} := by
  have hΔ6 : 6 ≤ Δ := by omega
  have : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
  have hqR : (11 / 6 : ℝ) * Δ ≤ Fintype.card (Fin q) := by
    rw [Fintype.card_fin]
    have : (6 : ℝ) * q = 11 * Δ := by exact_mod_cast hq
    linarith
  have hcol : Δ + 2 ≤ Fintype.card (Fin q) := by
    rw [Fintype.card_fin]
    omega
  refine ⟨ZeroFreeness.Appendix.CV.ciConstant,
    ZeroFreeness.Appendix.CV.ciConstant_bounds.1.le, ?_⟩
  intro n G hG Λ τ r hr a b x hx
  rw [Set.mem_singleton_iff] at hx
  subst hx
  have hd : (pcritData G Λ τ r hr).DegreeBound Δ := pcritData_degreeBound G hG Λ τ r hr
  have hpos : ∀ c, 0 < normPinnedAt G (childSet Λ r) (childPin τ r c) 0 := by
    intro c
    have h0 := PottsCI.PinningData.partition_zero_pos _
      (ZeroFreeness.Potts.optionChildData_degreeBound _ hd c) hcol
    rwa [pcrit_partition_zero] at h0
  refine ⟨hpos a, hpos b, ?_⟩
  have h := ZeroFreeness.Appendix.CV.option_root_ci_critical (pcritData G Λ τ r hr) hΔ6 hd hqR
    a b PottsCI.PinningData.hardParameter (by norm_num)
  have hW := (pcrit_transportDist_le_W_ham _ _).trans h
  refine (le_of_eq ?_).trans hW
  unfold childW1 childLaw
  refine pcrit_transportDist_congr _ ?_ ?_
  all_goals
    funext φ
    rw [pcrit_hardGibbs_w, pcrit_weight_zero, pcrit_partition_zero]
    rfl

end

end PottsCIZeroFree

open PottsCIZeroFree in
theorem solution (q Δ : ℕ) (hΔ : 2 ≤ Δ) (hq : 6 * q = 11 * Δ) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ CouplingIndependent q (GDelta Δ) C₀ {0} :=
  pcrit_main q Δ hΔ hq
