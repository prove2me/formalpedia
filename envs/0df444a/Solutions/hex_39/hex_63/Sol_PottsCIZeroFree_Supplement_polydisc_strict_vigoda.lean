-- Prove2me | solution 1 for PottsCIZeroFree.Supplement.polydisc_strict_vigoda
-- status  : ACCEPTED   (prove)
-- author  : @ANON CHIHAYA
-- created : 2026-12-08T14:10:33.640127+00:00
-- url     : https://prove2.me/submissions/6604a835-ba86-4f61-b011-6bfabc7b12c0

import Mathlib
import Definitions.hex_dc.hex_43.Def_PottsCIZeroFree_normPinnedPoly
import Definitions.hex_90.hex_a9.Def_PottsCIZeroFree_Supplement_fieldNormPinned

/-!
# `PottsCIZeroFree.Supplement.polydisc_strict_vigoda`

Theorem 5.2 (Lee–Yang polydisc) in one regime: Δ ≥ 2 and q > 11Δ/6 (strict Vigoda line).

The first part of this file is a transplant of the Lean formalization of the paper
(https://github.com/KeShih/coupling-independence-implies-zero-freeness, namespaces
`ZeroFreeness.*` and `PottsCI.*`): modules in topological order, each wrapped in its own
`section`, with the `import` lines removed and every declaration that this theorem does not use
deleted.  Comments were removed to stay below the platform's source-size limit.  The exhaustive
`decide` checks of the Vigoda and Carlson--Vigoda certificates were replaced by equivalent
kernel-checked factorisations, and some proofs were rewritten for compile speed (`simp only`
calls reported by `simp?`, `linarith` for `nlinarith`) without changing any statement.  One Mathlib
instance is switched off for the whole file, since the repository never imports it and it would
change elaborated instance terms.  The bridge to the platform definitions and the final `solution`
follow at the end.
-/

set_option linter.all false

attribute [-instance] SimpleGraph.instDecidableRelReachable

section
set_option autoImplicit true

namespace PottsCI

open Finset

variable {S : Type*} {T : Type*} {U : Type*} {S' : Type*} {T' : Type*}
variable [Fintype S] [Fintype T] [Fintype U] [Fintype S'] [Fintype T']

@[ext]
structure FinDist (S : Type*) [Fintype S] where

  w : S → ℝ
  nonneg : ∀ x, 0 ≤ w x
  sum_one : ∑ x, w x = 1

namespace FinDist

noncomputable def uniform (S : Type*) [Fintype S] [Nonempty S] : FinDist S where
  w := fun _ => (Fintype.card S : ℝ)⁻¹
  nonneg := fun _ => by positivity
  sum_one := by
    have hcard : (Fintype.card S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hcard]

def pure [DecidableEq S] (x₀ : S) : FinDist S where
  w := fun x => if x = x₀ then 1 else 0
  nonneg := fun x => by split <;> norm_num
  sum_one := by simp only [sum_ite_eq', mem_univ, ↓reduceIte]

def bind (μ : FinDist S) (K : S → FinDist T) : FinDist T where
  w := fun y => ∑ x, μ.w x * (K x).w y
  nonneg := fun y => Finset.sum_nonneg fun x _ => mul_nonneg (μ.nonneg x) ((K x).nonneg y)
  sum_one := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, FinDist.sum_one, mul_one]
    exact μ.sum_one

@[simp] lemma bind_w (μ : FinDist S) (K : S → FinDist T) (y : T) :
    (μ.bind K).w y = ∑ x, μ.w x * (K x).w y := rfl

structure Coupling (μ : FinDist S) (ν : FinDist T) where

  w : S → T → ℝ
  nonneg : ∀ x y, 0 ≤ w x y
  sum_row : ∀ x, ∑ y, w x y = μ.w x
  sum_col : ∀ y, ∑ x, w x y = ν.w y

namespace Coupling

variable {μ : FinDist S} {ν : FinDist T} {ρ : FinDist U}

def prod (μ : FinDist S) (ν : FinDist T) : Coupling μ ν where
  w := fun x y => μ.w x * ν.w y
  nonneg := fun x y => mul_nonneg (μ.nonneg x) (ν.nonneg y)
  sum_row := fun x => by rw [← Finset.mul_sum, ν.sum_one, mul_one]
  sum_col := fun y => by rw [← Finset.sum_mul, μ.sum_one, one_mul]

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

lemma total_mass (γ : Coupling μ ν) : ∑ x, ∑ y, γ.w x y = 1 := by
  simp_rw [γ.sum_row]; exact μ.sum_one

lemma eq_zero_of_col (γ : Coupling μ ν) {y : T} (hy : ν.w y = 0) (x : S) : γ.w x y = 0 := by
  have h0 : ∑ x, γ.w x y = 0 := by rw [γ.sum_col y, hy]
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => γ.nonneg i y)).mp h0 x (Finset.mem_univ x)

lemma eq_zero_of_row (γ : Coupling μ ν) {x : S} (hx : μ.w x = 0) (y : T) : γ.w x y = 0 := by
  have h0 : ∑ y, γ.w x y = 0 := by rw [γ.sum_row x, hx]
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => γ.nonneg x j)).mp h0 y (Finset.mem_univ y)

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

def costSet (d : S → T → ℝ) (μ : FinDist S) (ν : FinDist T) : Set ℝ :=
  Set.range fun γ : Coupling μ ν => γ.cost d

lemma costSet_nonempty (d : S → T → ℝ) (μ : FinDist S) (ν : FinDist T) :
    (costSet d μ ν).Nonempty := ⟨_, ⟨Coupling.prod μ ν, rfl⟩⟩

lemma costSet_bddBelow {d : S → T → ℝ} (hd : ∀ x y, 0 ≤ d x y) (μ : FinDist S) (ν : FinDist T) :
    BddBelow (costSet d μ ν) := by
  refine ⟨0, ?_⟩
  rintro r ⟨γ, rfl⟩
  exact γ.cost_nonneg hd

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

lemma exists_coupling_lt (_hd : ∀ x y, 0 ≤ d x y) {ε : ℝ} (hε : 0 < ε) :
    ∃ γ : Coupling μ ν, γ.cost d < W d μ ν + ε := by
  obtain ⟨r, hr, hlt⟩ := exists_lt_of_csInf_lt (costSet_nonempty d μ ν)
    (lt_add_of_pos_right (W d μ ν) hε)
  obtain ⟨γ, rfl⟩ := hr
  exact ⟨γ, hlt⟩

end Wlemmas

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

def IsStationary (K : S → FinDist S) (π : FinDist S) : Prop := π.bind K = π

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

section
set_option autoImplicit true

namespace PottsCI

open Finset

attribute [local instance] Classical.propDecidable

variable {V : Type*} {C : Type*}
variable [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]

structure PinningData (V C : Type*) where

  graph : SimpleGraph V

  boundaryCount : V → C → ℕ

namespace PinningData

variable (I : PinningData V C)

noncomputable def constraintDegree (u : V) : ℕ :=
  I.graph.degree u + ∑ c, I.boundaryCount u c

def DegreeBound (Δ : ℕ) : Prop := ∀ u, I.constraintDegree u ≤ Δ

def edgeFactor (x : ℝ) (σ : V → C) (e : Sym2 V) : ℝ :=
  Sym2.lift
    ⟨fun u v => if σ u = σ v then x else 1, fun u v => by simp only [eq_comm]⟩ e

omit [Fintype V] [DecidableEq V] [Fintype C] in
@[simp]
lemma edgeFactor_mk (x : ℝ) (σ : V → C) (u v : V) :
    edgeFactor x σ s(u, v) = if σ u = σ v then x else 1 := rfl

noncomputable def weight (x : ℝ) (σ : V → C) : ℝ :=
  (∏ u, x ^ I.boundaryCount u (σ u)) *
    ∏ e ∈ I.graph.edgeFinset, edgeFactor x σ e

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

noncomputable def gibbs (x : ℝ) (hx : 0 ≤ x) (hZ : 0 < I.partition x) :
    FinDist (V → C) where
  w := fun σ => I.weight x σ / I.partition x
  nonneg := fun σ => div_nonneg (I.weight_nonneg hx σ) hZ.le
  sum_one := by
    rw [← Finset.sum_div]
    exact div_self hZ.ne'

def HardAdmissible (σ : V → C) : Prop :=
  (∀ u v, I.graph.Adj u v → σ u ≠ σ v) ∧
    ∀ u, I.boundaryCount u (σ u) = 0

omit [DecidableEq V] [Fintype C] in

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

omit [Fintype C] in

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

noncomputable def hardList (u : V) : Finset C :=
  Finset.univ.filter fun c => I.boundaryCount u c = 0

omit [DecidableEq V] [DecidableEq C] in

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

lemma exists_hardAdmissible [Nonempty C] {Δ : ℕ} (hdegree : I.DegreeBound Δ)
    (hcolours : Δ + 2 ≤ Fintype.card C) :
    ∃ σ : V → C, I.HardAdmissible σ := by
  obtain ⟨σ, hproper, hlist⟩ := exists_proper_listColoring I.graph I.hardList (fun u => by
    have hsize := I.card_hardList hdegree hcolours u
    omega)
  refine ⟨σ, hproper, fun u => ?_⟩
  exact (Finset.mem_filter.mp (hlist u)).2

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

section
set_option autoImplicit true

namespace ZeroFreeness.Potts
open PottsCI
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
universe u v
variable {V W T : Type u} {C : Type v}

def restrictPinningData [Fintype V] (I : PinningData V C)
    (e : W ↪ V) (p : V → Option C) : PinningData W C where
  graph := I.graph.comap e
  boundaryCount w c := I.boundaryCount (e w) c +
    ∑ v : V, if I.graph.Adj (e w) v ∧ p v = some c then 1 else 0

@[simp] theorem restrictPinningData_graph [Fintype V]
    (I : PinningData V C) (e : W ↪ V) (p : V → Option C) :
    (restrictPinningData I e p).graph = I.graph.comap e := rfl

@[simp] theorem restrictPinningData_count [Fintype V]
    (I : PinningData V C) (e : W ↪ V) (p : V → Option C) (w : W) (c : C) :
    (restrictPinningData I e p).boundaryCount w c = I.boundaryCount (e w) c +
      ∑ v : V, if I.graph.Adj (e w) v ∧ p v = some c then 1 else 0 := rfl

end
end ZeroFreeness.Potts

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts
open PottsCI
universe u v

structure PinningFamily (C : Type v) [Fintype C] where
  contains : {V : Type u} → [Fintype V] → PinningData V C → Prop
  restrict_mem : ∀ {V W : Type u} [Fintype V] [Fintype W]
    (I : PinningData V C) (e : W ↪ V) (p : V → Option C),
    (∀ w, p (e w) = none) → contains I → contains (restrictPinningData I e p)

end ZeroFreeness.Potts

end

section
set_option autoImplicit true

namespace PottsCI

open Finset

variable {V : Type*} {C : Type*} [Fintype V] [DecidableEq C]

def hamCard (x y : V → C) : ℕ := (Finset.univ.filter fun u => x u ≠ y u).card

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

lemma W_ham_le_of_adjacent [DecidableEq V] [Fintype C]
    (K : (V → C) → FinDist (V → C)) {c : ℝ}
    (h1 : ∀ x y : V → C, hamCard x y = 1 → FinDist.W ham (K x) (K y) ≤ c) :
    ∀ x y : V → C, FinDist.W ham (K x) (K y) ≤ c * hamCard x y := by
  have main : ∀ k : ℕ, ∀ x y : V → C, hamCard x y = k →
      FinDist.W ham (K x) (K y) ≤ c * k := by
    intro k
    induction k with
    | zero =>
      intro x y hxy
      have hxy' : x = y := hamCard_eq_zero hxy
      subst hxy'
      rw [FinDist.W_self ham_nonneg ham_self]
      simp only [CharP.cast_eq_zero, mul_zero, Std.le_refl]
    | succ k ih =>
      intro x y hxy
      obtain ⟨z, hz1, hzk⟩ := exists_intermediate hxy
      have htri := FinDist.W_triangle ham_nonneg ham_nonneg ham_nonneg ham_triangle
        (K x) (K z) (K y)
      have h2 := h1 x z hz1
      have h3 := ih z y hzk
      have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
      calc FinDist.W ham (K x) (K y)
          ≤ FinDist.W ham (K x) (K z) + FinDist.W ham (K z) (K y) := htri
        _ ≤ c + c * k := add_le_add h2 h3
        _ = c * ((k : ℝ) + 1) := by ring
        _ = c * ((k + 1 : ℕ) : ℝ) := by rw [hcast]
  intro x y
  exact main (hamCard x y) x y rfl

lemma W_ham_bind_contract [DecidableEq V] [Fintype C]
    (K : (V → C) → FinDist (V → C)) {c : ℝ} (hc : 0 ≤ c)
    (h1 : ∀ x y : V → C, hamCard x y = 1 → FinDist.W ham (K x) (K y) ≤ c)
    (α β : FinDist (V → C)) :
    FinDist.W ham (α.bind K) (β.bind K) ≤ c * FinDist.W ham α β := by
  refine FinDist.W_bind_contract ham_nonneg ham_nonneg hc K ?_ α β
  intro x y
  exact W_ham_le_of_adjacent K h1 x y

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

  have htν : t = ∑ x, (ν.w x - m x) := by
    rw [htdef, Finset.sum_sub_distrib, Finset.sum_sub_distrib, μ.sum_one, ν.sum_one]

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
  ·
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
  ·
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

section
set_option autoImplicit true

namespace ZeroFreeness

open scoped BigOperators

noncomputable section

variable {ι : Type*} [Fintype ι]

def complexAverage (p : ι → ℝ) (f : ι → ℂ) : ℂ :=
  ∑ i, (p i : ℂ) * f i

theorem norm_complexAverage_le (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i, p i = 1) (f : ι → ℂ) (B : ℝ)
    (hf : ∀ i, ‖f i‖ ≤ B) : ‖complexAverage p f‖ ≤ B := by
  calc
    ‖complexAverage p f‖ ≤ ∑ i, ‖(p i : ℂ) * f i‖ := by
      exact norm_sum_le _ _
    _ = ∑ i, p i * ‖f i‖ := by
      apply Finset.sum_congr rfl
      intro i hi
      simp only [Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hp i)]
    _ ≤ ∑ i, p i * B := by
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hf i) (hp i)
    _ = B := by rw [← Finset.sum_mul, hsum, one_mul]

theorem complexAverage_sub_const (p : ι → ℝ) (hsum : ∑ i, p i = 1)
    (f : ι → ℂ) (a : ℂ) :
    complexAverage p (fun i => f i - a) = complexAverage p f - a := by
  have hsumC : ∑ i, (p i : ℂ) = 1 := by exact_mod_cast hsum
  simp only [complexAverage, mul_sub, Finset.sum_sub_distrib]
  rw [← Finset.sum_mul, hsumC, one_mul]

theorem norm_complexAverage_sub_le (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i, p i = 1) (f : ι → ℂ) (a : ℂ) (B : ℝ)
    (hf : ∀ i, ‖f i - a‖ ≤ B) : ‖complexAverage p f - a‖ ≤ B := by
  rw [← complexAverage_sub_const p hsum f a]
  exact norm_complexAverage_le p hp hsum _ B hf

theorem complexAverage_ne_zero_of_norm_sub_le (p : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1)
    (f : ι → ℂ) (a : ℂ) (B : ℝ) (hB : B < ‖a‖)
    (hf : ∀ i, ‖f i - a‖ ≤ B) : complexAverage p f ≠ 0 := by
  intro hz
  have hb := norm_complexAverage_sub_le p hp hsum f a B hf
  rw [hz, zero_sub, norm_neg] at hb
  exact (not_le_of_gt hB) hb

theorem exp_quarter_le_four_thirds : Real.exp (1 / 4 : ℝ) ≤ 4 / 3 := by
  have h := Real.add_one_le_exp (-(1 / 4 : ℝ))
  rw [Real.exp_neg] at h
  have hp := Real.exp_pos (1 / 4 : ℝ)
  have hm := mul_le_mul_of_nonneg_right h hp.le
  rw [inv_mul_cancel₀ (ne_of_gt hp)] at hm
  linarith

theorem norm_exp_sub_exp_le_four_thirds (u v : ℂ)
    (hu : ‖u‖ ≤ 1 / 4) (hv : ‖v‖ ≤ 1 / 4) :
    ‖Complex.exp u - Complex.exp v‖ ≤ (4 / 3 : ℝ) * ‖u - v‖ := by
  have bound : ∀ z ∈ Metric.closedBall (0 : ℂ) (1 / 4 : ℝ),
      ‖Complex.exp z‖ ≤ (4 / 3 : ℝ) := by
    intro z hz
    have hz' : ‖z‖ ≤ 1 / 4 := by simpa only [one_div, Metric.mem_closedBall, dist_eq_norm,
        sub_zero] using hz
    rw [Complex.norm_exp]
    exact (Real.exp_le_exp.mpr ((Complex.re_le_norm z).trans hz')).trans
      exp_quarter_le_four_thirds
  exact (convex_closedBall (0 : ℂ) (1 / 4 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => (Complex.hasDerivAt_exp z).hasDerivWithinAt) bound
    (by simpa only [one_div, Metric.mem_closedBall, dist_eq_norm, sub_zero] using hv)
    (by simpa only [one_div, Metric.mem_closedBall, dist_eq_norm, sub_zero] using hu)

theorem norm_exp_sub_one_le_third (u : ℂ) (hu : ‖u‖ ≤ 1 / 4) :
    ‖Complex.exp u - 1‖ ≤ (1 / 3 : ℝ) := by
  have h := norm_exp_sub_exp_le_four_thirds u 0 hu (by norm_num)
  simp only [Complex.exp_zero, sub_zero] at h
  linarith

theorem norm_complexAverage_exp_sub_one_le (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i, p i = 1) (u : ι → ℂ) (hu : ∀ i, ‖u i‖ ≤ 1 / 4) :
    ‖complexAverage p (fun i => Complex.exp (u i)) - 1‖ ≤ (1 / 3 : ℝ) := by
  exact norm_complexAverage_sub_le p hp hsum _ 1 _
    (fun i => norm_exp_sub_one_le_third (u i) (hu i))

theorem complexAverage_exp_ne_zero (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i, p i = 1) (u : ι → ℂ) (hu : ∀ i, ‖u i‖ ≤ 1 / 4) :
    complexAverage p (fun i => Complex.exp (u i)) ≠ 0 := by
  exact complexAverage_ne_zero_of_norm_sub_le p hp hsum _ 1 (1 / 3) (by norm_num)
    (fun i => norm_exp_sub_one_le_third (u i) (hu i))

theorem mem_slitPlane_of_norm_sub_one_le_third (z : ℂ)
    (hz : ‖z - 1‖ ≤ (1 / 3 : ℝ)) : z ∈ Complex.slitPlane := by
  apply Complex.mem_slitPlane_iff.mpr
  left
  have h := Complex.re_le_norm (1 - z)
  rw [norm_sub_rev] at h
  simp only [Complex.sub_re, Complex.one_re] at h
  linarith

theorem norm_log_sub_log_le_three_halves (u v : ℂ)
    (hu : ‖u - 1‖ ≤ (1 / 3 : ℝ)) (hv : ‖v - 1‖ ≤ (1 / 3 : ℝ)) :
    ‖Complex.log u - Complex.log v‖ ≤ (3 / 2 : ℝ) * ‖u - v‖ := by
  have hnorm : ∀ z ∈ Metric.closedBall (1 : ℂ) (1 / 3 : ℝ),
      ‖z - 1‖ ≤ (1 / 3 : ℝ) := by
    intro z hz
    simpa only [one_div, Metric.mem_closedBall, dist_eq_norm] using hz
  have bound : ∀ z ∈ Metric.closedBall (1 : ℂ) (1 / 3 : ℝ),
      ‖z⁻¹‖ ≤ (3 / 2 : ℝ) := by
    intro z hz
    have hn := norm_sub_norm_le (1 : ℂ) z
    rw [norm_one, norm_sub_rev] at hn
    have hz' := hnorm z hz
    have hlow : (2 / 3 : ℝ) ≤ ‖z‖ := by linarith
    rw [norm_inv]
    have hi := inv_anti₀ (by norm_num : (0 : ℝ) < 2 / 3) hlow
    norm_num at hi ⊢
    exact hi
  exact (convex_closedBall (1 : ℂ) (1 / 3 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z hz => (Complex.hasDerivAt_log
      (mem_slitPlane_of_norm_sub_one_le_third z (hnorm z hz))).hasDerivWithinAt) bound
    (by simpa only [one_div, Metric.mem_closedBall, dist_eq_norm] using hv)
    (by simpa only [one_div, Metric.mem_closedBall, dist_eq_norm] using hu)

theorem norm_complexAverage_sub_le_sum (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (f g : ι → ℂ) :
    ‖complexAverage p f - complexAverage p g‖ ≤ ∑ i, p i * ‖f i - g i‖ := by
  calc
    ‖complexAverage p f - complexAverage p g‖ =
        ‖∑ i, (p i : ℂ) * (f i - g i)‖ := by
      simp only [complexAverage, mul_sub, Finset.sum_sub_distrib]
    _ ≤ ∑ i, ‖(p i : ℂ) * (f i - g i)‖ := norm_sum_le _ _
    _ = ∑ i, p i * ‖f i - g i‖ := by
      apply Finset.sum_congr rfl
      intro i hi
      simp only [Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hp i)]

theorem norm_log_complexAverage_exp_sub_le (p : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1)
    (u v : ι → ℂ) (hu : ∀ i, ‖u i‖ ≤ 1 / 4) (hv : ∀ i, ‖v i‖ ≤ 1 / 4) :
    ‖Complex.log (complexAverage p (fun i => Complex.exp (u i))) -
      Complex.log (complexAverage p (fun i => Complex.exp (v i)))‖ ≤
      2 * ∑ i, p i * ‖u i - v i‖ := by
  have hav := norm_complexAverage_sub_le_sum p hp
    (fun i => Complex.exp (u i)) (fun i => Complex.exp (v i))
  have hsumExp : (∑ i, p i * ‖Complex.exp (u i) - Complex.exp (v i)‖) ≤
      (4 / 3 : ℝ) * ∑ i, p i * ‖u i - v i‖ := by
    calc
      _ ≤ ∑ i, p i * ((4 / 3 : ℝ) * ‖u i - v i‖) := by
        exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
          (norm_exp_sub_exp_le_four_thirds (u i) (v i) (hu i) (hv i)) (hp i)
      _ = _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        ring
  have hlog := norm_log_sub_log_le_three_halves
    (complexAverage p (fun i => Complex.exp (u i)))
    (complexAverage p (fun i => Complex.exp (v i)))
    (norm_complexAverage_exp_sub_one_le p hp hsum u hu)
    (norm_complexAverage_exp_sub_one_le p hp hsum v hv)
  linarith

theorem complexAverage_exp_add_const (p : ι → ℝ) (u : ι → ℂ) (a : ℂ) :
    complexAverage p (fun i => Complex.exp (u i + a)) =
      Complex.exp a * complexAverage p (fun i => Complex.exp (u i)) := by
  simp only [complexAverage, Complex.exp_add, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem complex_average_comparison (p : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1)
    (h₀ h₁ η₀ η₁ : ι → ℂ) (d : ι → ℝ) (A δ : ℝ)
    (hδ : δ ≤ 1 / 8)
    (hh₀ : ∀ i, ‖h₀ i‖ ≤ 1 / 8) (hh₁ : ∀ i, ‖h₁ i‖ ≤ 1 / 8)
    (hη₀ : ∀ i, ‖η₀ i‖ ≤ δ) (hη₁ : ∀ i, ‖η₁ i‖ ≤ δ)
    (hlip : ∀ i, ‖h₀ i - h₁ i‖ ≤ A * d i) :
    ‖Complex.log (complexAverage p (fun i => Complex.exp (h₀ i + η₀ i))) -
      Complex.log (complexAverage p (fun i => Complex.exp (h₁ i + η₁ i)))‖ ≤
      2 * A * (∑ i, p i * d i) + 4 * δ := by
  have hu : ∀ i, ‖h₀ i + η₀ i‖ ≤ 1 / 4 := by
    intro i
    have h := norm_add_le (h₀ i) (η₀ i)
    have hh := hh₀ i
    have he := hη₀ i
    linarith
  have hv : ∀ i, ‖h₁ i + η₁ i‖ ≤ 1 / 4 := by
    intro i
    have h := norm_add_le (h₁ i) (η₁ i)
    have hh := hh₁ i
    have he := hη₁ i
    linarith
  have hdiff : ∀ i, ‖h₀ i + η₀ i - (h₁ i + η₁ i)‖ ≤ A * d i + 2 * δ := by
    intro i
    have heq : h₀ i + η₀ i - (h₁ i + η₁ i) =
        (h₀ i - h₁ i) + (η₀ i - η₁ i) := by ring
    rw [heq]
    have h := norm_add_le (h₀ i - h₁ i) (η₀ i - η₁ i)
    have he := norm_sub_le (η₀ i) (η₁ i)
    have hl := hlip i
    have h0 := hη₀ i
    have h1 := hη₁ i
    linarith
  have hsumDiff : (∑ i, p i * ‖h₀ i + η₀ i - (h₁ i + η₁ i)‖) ≤
      A * (∑ i, p i * d i) + 2 * δ := by
    calc
      _ ≤ ∑ i, p i * (A * d i + 2 * δ) := by
        exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hdiff i) (hp i)
      _ = A * (∑ i, p i * d i) + 2 * δ := by
        simp only [mul_add, Finset.sum_add_distrib]
        rw [← Finset.sum_mul, hsum, one_mul, Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro i hi
        ring
  have h := norm_log_complexAverage_exp_sub_le p hp hsum
    (fun i => h₀ i + η₀ i) (fun i => h₁ i + η₁ i) hu hv
  linarith

theorem differentiableOn_log_complexAverage_exp (p : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1)
    (u : ι → ℂ → ℂ) (s : Set ℂ)
    (hu : ∀ i, DifferentiableOn ℂ (u i) s)
    (hbound : ∀ z ∈ s, ∀ i, ‖u i z‖ ≤ 1 / 4) :
    DifferentiableOn ℂ
      (fun z => Complex.log (complexAverage p (fun i => Complex.exp (u i z)))) s := by
  apply DifferentiableOn.clog
  · unfold complexAverage
    exact DifferentiableOn.fun_sum fun i _ => (hu i).cexp.const_mul (p i : ℂ)
  · intro z hz
    exact mem_slitPlane_of_norm_sub_one_le_third _
      (norm_complexAverage_exp_sub_one_le p hp hsum _ (hbound z hz))

theorem log_complexAverage_exp_zero (p : ι → ℝ) (hsum : ∑ i, p i = 1) :
    Complex.log (complexAverage p (fun _ => Complex.exp (0 : ℂ))) = 0 := by
  have hsumC : ∑ i, (p i : ℂ) = 1 := by exact_mod_cast hsum
  simp only [complexAverage, Complex.exp_zero, mul_one, hsumC, Complex.log_one]

end

end ZeroFreeness

end

section
set_option autoImplicit true

namespace ZeroFreeness

open scoped BigOperators
open PottsCI PottsCI.FinDist

noncomputable section

variable {S T : Type*} [Fintype S] [Fintype T]
variable {μ : FinDist S} {ν : FinDist T}

def expectReal (μ : FinDist S) (f : S → ℝ) : ℝ := ∑ x, μ.w x * f x

def expectComplex (μ : FinDist S) (f : S → ℂ) : ℂ := ∑ x, (μ.w x : ℂ) * f x

@[simp] theorem expectReal_const (μ : FinDist S) (c : ℝ) :
    expectReal μ (fun _ => c) = c := by
  simp only [expectReal, ← Finset.sum_mul, μ.sum_one, one_mul]

@[simp] theorem expectComplex_const (μ : FinDist S) (c : ℂ) :
    expectComplex μ (fun _ => c) = c := by
  simp only [expectComplex, ← Finset.sum_mul, ← Complex.ofReal_sum, μ.sum_one,
    Complex.ofReal_one, one_mul]

theorem expectReal_mono (μ : FinDist S) {f g : S → ℝ}
    (h : ∀ x, f x ≤ g x) : expectReal μ f ≤ expectReal μ g :=
  Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (μ.nonneg x)

theorem coupling_complex_left (π : Coupling μ ν) (f : S → ℂ) :
    (∑ x, ∑ y, (π.w x y : ℂ) * f x) = expectComplex μ f := by
  simp only [expectComplex, ← Finset.sum_mul, ← Complex.ofReal_sum, π.sum_row]

theorem coupling_complex_right (π : Coupling μ ν) (g : T → ℂ) :
    (∑ x, ∑ y, (π.w x y : ℂ) * g y) = expectComplex ν g := by
  rw [Finset.sum_comm]
  simp only [expectComplex, ← Finset.sum_mul, ← Complex.ofReal_sum, π.sum_col]

def couplingLaw (π : Coupling μ ν) : FinDist (S × T) where
  w p := π.w p.1 p.2
  nonneg p := π.nonneg p.1 p.2
  sum_one := by
    rw [Fintype.sum_prod_type]
    exact π.total_mass

theorem expectComplex_couplingLaw_left (π : Coupling μ ν) (f : S → ℂ) :
    expectComplex (couplingLaw π) (fun p => f p.1) = expectComplex μ f := by
  simp only [expectComplex, couplingLaw, Fintype.sum_prod_type]
  exact coupling_complex_left π f

theorem expectComplex_couplingLaw_right (π : Coupling μ ν) (g : T → ℂ) :
    expectComplex (couplingLaw π) (fun p => g p.2) = expectComplex ν g := by
  simp only [expectComplex, couplingLaw, Fintype.sum_prod_type]
  exact coupling_complex_right π g

theorem expectReal_couplingLaw_cost (π : Coupling μ ν) (d : S → T → ℝ) :
    expectReal (couplingLaw π) (fun p => d p.1 p.2) = π.cost d := by
  simp only [expectReal, couplingLaw, Fintype.sum_prod_type, Coupling.cost]

theorem cost_le_cost (π : Coupling μ ν) {d e : S → T → ℝ}
    (h : ∀ x y, d x y ≤ e x y) : π.cost d ≤ π.cost e :=
  Finset.sum_le_sum fun x _ =>
    Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h x y) (π.nonneg x y)

theorem sum_cost_eq_cost_sum {ι : Type*} [Fintype ι]
    (π : Coupling μ ν) (d : ι → S → T → ℝ) :
    (∑ i, π.cost (d i)) = π.cost (fun x y => ∑ i, d i x y) := by
  unfold Coupling.cost
  simp only [Finset.mul_sum]
  calc
    (∑ i, ∑ x, ∑ y, π.w x y * d i x y) =
        ∑ x, ∑ i, ∑ y, π.w x y * d i x y := Finset.sum_comm
    _ = ∑ x, ∑ y, ∑ i, π.w x y * d i x y := by
      exact Finset.sum_congr rfl fun x _ => Finset.sum_comm

theorem sum_cost_le_cost {ι : Type*} [Fintype ι]
    (π : Coupling μ ν) (d : ι → S → T → ℝ) (D : S → T → ℝ)
    (h : ∀ x y, ∑ i, d i x y ≤ D x y) :
    (∑ i, π.cost (d i)) ≤ π.cost D := by
  rw [sum_cost_eq_cost_sum]
  exact cost_le_cost π h

theorem sum_W_le_W {ι : Type*} [Fintype ι]
    (d : ι → S → T → ℝ) (D : S → T → ℝ)
    (hd : ∀ i x y, 0 ≤ d i x y)
    (h : ∀ x y, ∑ i, d i x y ≤ D x y) :
    (∑ i, W (d i) μ ν) ≤ W D μ ν := by
  apply le_W
  intro π
  calc
    (∑ i, W (d i) μ ν) ≤ ∑ i, π.cost (d i) :=
      Finset.sum_le_sum fun i _ => W_le_cost (hd i) π
    _ ≤ π.cost D := sum_cost_le_cost π d D h

theorem exists_low_W_shell {ι : Type*} [Fintype ι] [Nonempty ι]
    (d : ι → S → T → ℝ) (D : S → T → ℝ)
    (hd : ∀ i x y, 0 ≤ d i x y)
    (h : ∀ x y, ∑ i, d i x y ≤ D x y) {B : ℝ}
    (hbudget : W D μ ν ≤ B) :
    ∃ i, W (d i) μ ν ≤ B / Fintype.card ι := by
  classical
  have htotal : (∑ i, W (d i) μ ν) ≤ B := (sum_W_le_W d D hd h).trans hbudget
  by_contra hnone
  push Not at hnone
  have hsum : ∑ i : ι, B / (Fintype.card ι : ℝ) < ∑ i, W (d i) μ ν := by
    exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => hnone i)
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hconst : (∑ _ : ι, B / (Fintype.card ι : ℝ)) = B := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  linarith

theorem complex_average_comparison_coupling (π : Coupling μ ν)
    (h₀ η₀ : S → ℂ) (h₁ η₁ : T → ℂ) (d : S → T → ℝ) (A δ : ℝ)
    (hδ : δ ≤ 1 / 8)
    (hh₀ : ∀ x, ‖h₀ x‖ ≤ 1 / 8) (hh₁ : ∀ y, ‖h₁ y‖ ≤ 1 / 8)
    (hη₀ : ∀ x, ‖η₀ x‖ ≤ δ) (hη₁ : ∀ y, ‖η₁ y‖ ≤ δ)
    (hlip : ∀ x y, ‖h₀ x - h₁ y‖ ≤ A * d x y) :
    ‖Complex.log (expectComplex μ (fun x => Complex.exp (h₀ x + η₀ x))) -
      Complex.log (expectComplex ν (fun y => Complex.exp (h₁ y + η₁ y)))‖ ≤
      2 * A * π.cost d + 4 * δ := by
  have hcomp := complex_average_comparison (couplingLaw π).w
    (couplingLaw π).nonneg (couplingLaw π).sum_one
    (fun p => h₀ p.1) (fun p => h₁ p.2)
    (fun p => η₀ p.1) (fun p => η₁ p.2)
    (fun p => d p.1 p.2) A δ hδ
    (fun p => hh₀ p.1) (fun p => hh₁ p.2)
    (fun p => hη₀ p.1) (fun p => hη₁ p.2)
    (fun p => hlip p.1 p.2)
  change ‖Complex.log (expectComplex (couplingLaw π) (fun p => Complex.exp (h₀ p.1 + η₀ p.1))) -
      Complex.log (expectComplex (couplingLaw π) (fun p => Complex.exp (h₁ p.2 + η₁ p.2)))‖ ≤
      2 * A * expectReal (couplingLaw π) (fun p => d p.1 p.2) + 4 * δ at hcomp
  rw [expectComplex_couplingLaw_left π (fun x => Complex.exp (h₀ x + η₀ x)),
    expectComplex_couplingLaw_right π (fun y => Complex.exp (h₁ y + η₁ y)),
    expectReal_couplingLaw_cost π d] at hcomp
  exact hcomp

theorem complex_average_comparison_W
    (h₀ η₀ : S → ℂ) (h₁ η₁ : T → ℂ) (d : S → T → ℝ) {A : ℝ} (hA : 0 ≤ A) (δ : ℝ)
    (hδ : δ ≤ 1 / 8)
    (hh₀ : ∀ x, ‖h₀ x‖ ≤ 1 / 8) (hh₁ : ∀ y, ‖h₁ y‖ ≤ 1 / 8)
    (hη₀ : ∀ x, ‖η₀ x‖ ≤ δ) (hη₁ : ∀ y, ‖η₁ y‖ ≤ δ)
    (hlip : ∀ x y, ‖h₀ x - h₁ y‖ ≤ A * d x y) :
    ‖Complex.log (expectComplex μ (fun x => Complex.exp (h₀ x + η₀ x))) -
      Complex.log (expectComplex ν (fun y => Complex.exp (h₁ y + η₁ y)))‖ ≤
      2 * A * W d μ ν + 4 * δ := by
  let C := ‖Complex.log (expectComplex μ (fun x => Complex.exp (h₀ x + η₀ x))) -
      Complex.log (expectComplex ν (fun y => Complex.exp (h₁ y + η₁ y)))‖
  have hcost : ∀ π : Coupling μ ν, C ≤ 2 * A * π.cost d + 4 * δ := fun π =>
    complex_average_comparison_coupling π h₀ η₀ h₁ η₁ d A δ hδ hh₀ hh₁ hη₀ hη₁ hlip
  rcases eq_or_lt_of_le hA with hA | hA
  · simpa only [← hA, mul_zero, zero_mul, zero_add, ge_iff_le] using hcost (Coupling.prod μ ν)
  · have h2A : 0 < 2 * A := by positivity
    have hW : (C - 4 * δ) / (2 * A) ≤ W d μ ν := by
      apply le_W
      intro π
      apply (div_le_iff₀ h2A).2
      have hπ := hcost π
      linarith
    have h := (div_le_iff₀ h2A).1 hW
    change C ≤ _
    linarith

def mapLaw (μ : FinDist S) (f : S → T) : FinDist T := by
  classical
  exact μ.bind (fun x => FinDist.pure (f x))

def mapCoupling {S' T' : Type*} [Fintype S'] [Fintype T']
    (π : Coupling μ ν) (f : S → S') (g : T → T') :
    Coupling (mapLaw μ f) (mapLaw ν g) := by
  classical
  exact π.mixBind (fun x => FinDist.pure (f x)) (fun y => FinDist.pure (g y))
    (fun x y => Coupling.prod (FinDist.pure (f x)) (FinDist.pure (g y)))

theorem cost_mapCoupling {S' T' : Type*} [Fintype S'] [Fintype T']
    (π : Coupling μ ν) (f : S → S') (g : T → T') (d : S' → T' → ℝ) :
    (mapCoupling π f g).cost d = π.cost (fun x y => d (f x) (g y)) := by
  classical
  change (π.mixBind (fun x => FinDist.pure (f x)) (fun y => FinDist.pure (g y))
    (fun x y => Coupling.prod (FinDist.pure (f x)) (FinDist.pure (g y)))).cost d = _
  rw [Coupling.mixBind_cost]
  simp only [Coupling.cost, Coupling.prod, FinDist.pure]
  simp only [mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]

theorem W_mapLaw_le {S' T' : Type*} [Fintype S'] [Fintype T']
    (f : S → S') (g : T → T') (d : S' → T' → ℝ)
    (hd : ∀ x y, 0 ≤ d x y) :
    W d (mapLaw μ f) (mapLaw ν g) ≤ W (fun x y => d (f x) (g y)) μ ν := by
  apply le_W
  intro π
  calc
    W d (mapLaw μ f) (mapLaw ν g) ≤ (mapCoupling π f g).cost d := W_le_cost hd _
    _ = π.cost (fun x y => d (f x) (g y)) := cost_mapCoupling π f g d

section HammingShells

variable {V C ι : Type*} [Fintype V]
variable [DecidableEq C] [DecidableEq ι]

def shellHam (shellOf : V → Option ι) (i : ι) (σ τ : V → C) : ℝ :=
  ∑ v, if shellOf v = some i then (if σ v = τ v then 0 else 1) else 0

theorem shellHam_nonneg (shellOf : V → Option ι) (i : ι) (σ τ : V → C) :
    0 ≤ shellHam shellOf i σ τ := by
  unfold shellHam
  apply Finset.sum_nonneg
  intro v _
  split_ifs <;> norm_num

theorem sum_shellHam_le_ham [Fintype ι] (shellOf : V → Option ι) (σ τ : V → C) :
    (∑ i, shellHam shellOf i σ τ) ≤ PottsCI.ham σ τ := by
  classical
  have hham : PottsCI.ham σ τ = ∑ v, if σ v = τ v then (0 : ℝ) else 1 := by
    unfold PottsCI.ham PottsCI.hamCard
    rw [Finset.natCast_card_filter]
    apply Finset.sum_congr rfl
    intro v _
    split_ifs <;> simp_all
  rw [hham]
  unfold shellHam
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro v _
  cases shellOf v with
  | none =>
      simp only [reduceCtorEq, ↓reduceIte, Finset.sum_const_zero]
      split_ifs <;> norm_num
  | some i => simp only [Option.some.injEq, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      Std.le_refl]

theorem exists_low_hamming_shell [Fintype C] [Fintype ι] [DecidableEq V] [Nonempty ι]
    (μ ν : FinDist (V → C)) (shellOf : V → Option ι) {B : ℝ}
    (hCI : W PottsCI.ham μ ν ≤ B) :
    ∃ i, W (shellHam shellOf i) μ ν ≤ B / Fintype.card ι := by
  exact exists_low_W_shell (μ := μ) (ν := ν) (shellHam shellOf) PottsCI.ham
    (shellHam_nonneg shellOf) (sum_shellHam_le_ham shellOf) hCI

end HammingShells

end

end ZeroFreeness

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts.Separator

open PottsCI PottsCI.FinDist
open scoped BigOperators
attribute [local instance] Classical.propDecidable

noncomputable section

local instance (priority := 2000) (A B : Type*) : DecidableEq (A → B) := Classical.decEq _

variable {U S O C R : Type*}

abbrev Vertex (U S O : Type*) := U ⊕ (S ⊕ O)

def join (α : U → C) (ξ : S → C) (ζ : O → C) : Vertex U S O → C :=
  Sum.elim α (Sum.elim ξ ζ)

def shell (σ : Vertex U S O → C) : S → C := fun s => σ (Sum.inr (Sum.inl s))

def coloringEquiv : (Vertex U S O → C) ≃ (S → C) × ((U → C) × (O → C)) where
  toFun σ := (shell σ, (fun u => σ (Sum.inl u)), fun o => σ (Sum.inr (Sum.inr o)))
  invFun p := join p.2.1 p.1 p.2.2
  left_inv σ := by funext v; rcases v with u | s | o <;> rfl
  right_inv p := by cases p with | mk ξ p => cases p; rfl

def Separates (I : PinningData (Vertex U S O) C) : Prop :=
  ∀ u o, ¬ I.graph.Adj (Sum.inl u) (Sum.inr (Sum.inr o))

section Weight

variable [CommSemiring R]

def edgeWeight {V : Type*} (z : R) (σ : V → C) (e : Sym2 V) : R :=
  Sym2.lift ⟨fun u v => if σ u = σ v then z else 1, fun u v => by simp only [eq_comm]⟩ e

@[simp] theorem edgeWeight_mk {V : Type*} (z : R) (σ : V → C) (u v : V) :
    edgeWeight z σ s(u, v) = if σ u = σ v then z else 1 := rfl

def partialEdgeWeight (z : R) (σ : Vertex U S O → Option C) (e : Sym2 (Vertex U S O)) : R :=
  Sym2.lift ⟨fun u v => if ∃ c, σ u = some c ∧ σ v = some c then z else 1,
    fun u v => by simp only [and_comm]⟩ e

@[simp] theorem partialEdgeWeight_mk (z : R) (σ : Vertex U S O → Option C)
    (u v : Vertex U S O) :
    partialEdgeWeight z σ s(u, v) =
      if ∃ c, σ u = some c ∧ σ v = some c then z else 1 := rfl

end Weight

def insideColor (α : U → C) (ξ : S → C) : Vertex U S O → Option C :=
  Sum.elim (fun u => some (α u)) (Sum.elim (fun s => some (ξ s)) (fun _ => none))

def exteriorColor (ξ : S → C) (ζ : O → C) : Vertex U S O → Option C :=
  Sum.elim (fun _ => none) (Sum.elim (fun s => some (ξ s)) (fun o => some (ζ o)))

def isOutside : Vertex U S O → Prop := Sum.elim (fun _ => False) (Sum.elim (fun _ => False) (fun _ => True))

def touchesOutside (e : Sym2 (Vertex U S O)) : Prop :=
  Sym2.lift ⟨fun u v => isOutside u ∨ isOutside v, fun u v => by simp only [or_comm]⟩ e

@[simp] theorem touchesOutside_mk (u v : Vertex U S O) :
    touchesOutside s(u, v) ↔ isOutside u ∨ isOutside v := Iff.rfl

section Finite

variable [Fintype U] [Fintype S] [Fintype O] [Fintype C] [CommSemiring R]

def weight (I : PinningData (Vertex U S O) C) (z : R) (σ : Vertex U S O → C) : R :=
  (∏ v, z ^ I.boundaryCount v (σ v)) * ∏ e ∈ I.graph.edgeFinset, edgeWeight z σ e

def insideWeight (I : PinningData (Vertex U S O) C) (z : R) (α : U → C) (ξ : S → C) : R :=
  ((∏ u, z ^ I.boundaryCount (Sum.inl u) (α u)) *
    (∏ s, z ^ I.boundaryCount (Sum.inr (Sum.inl s)) (ξ s))) *
    ∏ e ∈ I.graph.edgeFinset.filter (fun e => ¬ touchesOutside e),
      partialEdgeWeight z (insideColor α ξ) e

def exteriorWeight (I : PinningData (Vertex U S O) C) (z : R) (ξ : S → C) (ζ : O → C) : R :=
  (∏ o, z ^ I.boundaryCount (Sum.inr (Sum.inr o)) (ζ o)) *
    ∏ e ∈ I.graph.edgeFinset.filter touchesOutside,
      partialEdgeWeight z (exteriorColor ξ ζ) e

def insidePartition (I : PinningData (Vertex U S O) C) (z : R) (ξ : S → C) : R :=
  ∑ α : U → C, insideWeight I z α ξ

def exteriorPartition (I : PinningData (Vertex U S O) C) (z : R) (ξ : S → C) : R :=
  ∑ ζ : O → C, exteriorWeight I z ξ ζ

omit [Fintype U] [Fintype S] [Fintype O] [Fintype C] in
lemma edgeWeight_eq_inside (z : R) (α : U → C) (ξ : S → C) (ζ : O → C)
    (e : Sym2 (Vertex U S O)) (he : ¬ touchesOutside e) :
    edgeWeight z (join α ξ ζ) e = partialEdgeWeight z (insideColor α ξ) e := by
  induction e using Sym2.ind with
  | _ v w =>
    rcases v with u | s | o <;> rcases w with u' | s' | o'
    all_goals simp_all [touchesOutside_mk, isOutside, insideColor, join, eq_comm]
    all_goals split_ifs <;> simp_all

omit [Fintype C] in
lemma edgeWeight_eq_exterior (I : PinningData (Vertex U S O) C) (hsep : Separates I)
    (z : R) (α : U → C) (ξ : S → C) (ζ : O → C)
    (e : Sym2 (Vertex U S O)) (he : e ∈ I.graph.edgeFinset) (hout : touchesOutside e) :
    edgeWeight z (join α ξ ζ) e = partialEdgeWeight z (exteriorColor ξ ζ) e := by
  induction e using Sym2.ind with
  | _ v w =>
    have hadj : I.graph.Adj v w := (SimpleGraph.mem_edgeFinset.mp he)
    rcases v with u | s | o <;> rcases w with u' | s' | o'
    all_goals simp_all [touchesOutside_mk, isOutside, exteriorColor, join, eq_comm]
    all_goals first
      | exact (hsep _ _ hadj).elim
      | exact (hsep _ _ hadj.symm).elim
      | split_ifs <;> simp_all

omit [Fintype C] in

theorem weight_join (I : PinningData (Vertex U S O) C) (hsep : Separates I)
    (z : R) (α : U → C) (ξ : S → C) (ζ : O → C) :
    weight I z (join α ξ ζ) = insideWeight I z α ξ * exteriorWeight I z ξ ζ := by
  have hin : (∏ e ∈ I.graph.edgeFinset.filter (fun e => ¬ touchesOutside e),
      edgeWeight z (join α ξ ζ) e) =
      ∏ e ∈ I.graph.edgeFinset.filter (fun e => ¬ touchesOutside e),
        partialEdgeWeight z (insideColor α ξ) e := by
    apply Finset.prod_congr rfl
    intro e he
    exact edgeWeight_eq_inside z α ξ ζ e (Finset.mem_filter.mp he).2
  have hout : (∏ e ∈ I.graph.edgeFinset.filter touchesOutside,
      edgeWeight z (join α ξ ζ) e) =
      ∏ e ∈ I.graph.edgeFinset.filter touchesOutside,
        partialEdgeWeight z (exteriorColor ξ ζ) e := by
    apply Finset.prod_congr rfl
    intro e he
    exact edgeWeight_eq_exterior I hsep z α ξ ζ e
      (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp he).2
  unfold weight insideWeight exteriorWeight
  rw [← Finset.prod_filter_mul_prod_filter_not I.graph.edgeFinset touchesOutside]
  rw [hin, hout]
  simp only [Fintype.prod_sum_type, join, Sum.elim_inl, Sum.elim_inr]
  ring

omit [CommSemiring R] in

theorem sum_colorings {M : Type*} [AddCommMonoid M] (f : (Vertex U S O → C) → M) :
    (∑ σ : Vertex U S O → C, f σ) =
      ∑ ξ : S → C, ∑ α : U → C, ∑ ζ : O → C, f (join α ξ ζ) := by
  rw [Fintype.sum_equiv coloringEquiv _
    (fun p : (S → C) × ((U → C) × (O → C)) => f (join p.2.1 p.1 p.2.2))
      (fun σ => by congr 1; exact (coloringEquiv.left_inv σ).symm)]
  simp only [Fintype.sum_prod_type]

end Finite

section Real

variable [Fintype U] [Fintype S] [Fintype O] [Fintype C]

omit [Fintype C] in

theorem weight_real (I : PinningData (Vertex U S O) C) (x : ℝ) (σ : Vertex U S O → C) :
    weight I x σ = I.weight x σ := rfl

def shellMarginal (I : PinningData (Vertex U S O) C) (x : ℝ) (hx : 0 ≤ x)
    (hZ : 0 < I.partition x) : FinDist (S → C) :=
  mapLaw (I.gibbs x hx hZ) shell

theorem shellMarginal_apply (I : PinningData (Vertex U S O) C) (hsep : Separates I)
    (x : ℝ) (hx : 0 ≤ x) (hZ : 0 < I.partition x) (ξ : S → C) :
    (shellMarginal I x hx hZ).w ξ =
      insidePartition I x ξ * exteriorPartition I x ξ / I.partition x := by
  simp only [shellMarginal, mapLaw, FinDist.bind, FinDist.pure, PinningData.gibbs]
  change (∑ σ : Vertex U S O → C,
    (weight I x σ / I.partition x) * (if ξ = shell σ then 1 else 0)) = _
  rw [sum_colorings]
  simp_rw [weight_join I hsep]
  change (∑ η : S → C, ∑ α : U → C, ∑ ζ : O → C,
    (insideWeight I x α η * exteriorWeight I x η ζ / I.partition x) *
      (if ξ = η then 1 else 0)) = _
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp_rw [← Finset.sum_div, ← Finset.mul_sum]
  rw [← Finset.sum_mul]
  rfl

end Real

end

end ZeroFreeness.Potts.Separator

end

section
set_option autoImplicit true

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

section
set_option autoImplicit true

namespace ZeroFreeness.Potts.Separator

open PottsCI
open scoped BigOperators
attribute [local instance] Classical.propDecidable

noncomputable section

local instance (priority := 2000) (A B : Type*) : DecidableEq (A → B) := Classical.decEq _

variable {U S O C R : Type*}

def outsideEmbedding : O ↪ Vertex U S O where
  toFun o := Sum.inr (Sum.inr o)
  inj' := by intro a b h; simpa only [Sum.inr.injEq] using h

@[simp] theorem outsideEmbedding_apply (o : O) :
    (outsideEmbedding : O ↪ Vertex U S O) o = Sum.inr (Sum.inr o) := rfl

def crossingEmbedding : S × O ↪ Sym2 (Vertex U S O) where
  toFun p := s(Sum.inr (Sum.inl p.1), Sum.inr (Sum.inr p.2))
  inj' := by
    intro a b h
    exact Prod.ext ((by simpa only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Sum.inr.injEq,
        Sum.inl.injEq, Prod.swap_prod_mk, reduceCtorEq, and_self,
        or_false] using h : a.1 = b.1 ∧ a.2 = b.2).1)
      ((by simpa only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Sum.inr.injEq, Sum.inl.injEq,
          Prod.swap_prod_mk, reduceCtorEq, and_self, or_false] using h : a.1 = b.1 ∧ a.2 = b.2).2)

@[simp] theorem crossingEmbedding_apply (p : S × O) :
    (crossingEmbedding : S × O ↪ Sym2 (Vertex U S O)) p =
      s(Sum.inr (Sum.inl p.1), Sum.inr (Sum.inr p.2)) := rfl

def allOutside (e : Sym2 (Vertex U S O)) : Prop :=
  Sym2.lift ⟨fun u v => isOutside u ∧ isOutside v, fun u v => by simp only [and_comm]⟩ e

@[simp] theorem allOutside_mk (u v : Vertex U S O) :
    allOutside s(u, v) ↔ isOutside u ∧ isOutside v := Iff.rfl

variable [Fintype U] [Fintype S] [Fintype O] [Fintype C]

def exteriorData (I : PinningData (Vertex U S O) C) (ξ : S → C) : PinningData O C where
  graph := I.graph.comap outsideEmbedding
  boundaryCount o c := I.boundaryCount (outsideEmbedding o) c +
    ∑ s : S, if I.graph.Adj (Sum.inr (Sum.inl s)) (outsideEmbedding o) ∧ ξ s = c then 1 else 0

def crossingPairs (I : PinningData (Vertex U S O) C) : Finset (S × O) :=
  Finset.univ.filter (fun p => I.graph.Adj (Sum.inr (Sum.inl p.1)) (outsideEmbedding p.2))

omit [Fintype C] in
lemma outsideEdges_eq_filter (I : PinningData (Vertex U S O) C) :
    (I.graph.comap outsideEmbedding).edgeFinset.map outsideEmbedding.sym2Map =
      I.graph.edgeFinset.filter allOutside := by
  ext e
  constructor
  · intro he
    obtain ⟨f, hf, rfl⟩ := Finset.mem_map.mp he
    induction f using Sym2.ind with
    | _ a b =>
      apply Finset.mem_filter.mpr
      constructor
      · have hadj : (I.graph.comap outsideEmbedding).Adj a b :=
          SimpleGraph.mem_edgeFinset.mp hf
        exact SimpleGraph.mem_edgeFinset.mpr hadj
      · change True ∧ True
        exact ⟨trivial, trivial⟩
  · intro he
    obtain ⟨hedge, hall⟩ := Finset.mem_filter.mp he
    induction e using Sym2.ind with
    | _ a b =>
      rcases a with u | s | o <;> rcases b with u' | s' | o'
      all_goals simp only [allOutside_mk, isOutside, Sum.elim_inl, Sum.elim_inr,
        false_and, and_false] at hall
      refine Finset.mem_map.mpr ⟨s(o, o'), ?_, rfl⟩
      have hadj : I.graph.Adj (Sum.inr (Sum.inr o)) (Sum.inr (Sum.inr o')) :=
        SimpleGraph.mem_edgeFinset.mp hedge
      exact SimpleGraph.mem_edgeFinset.mpr hadj

omit [Fintype C] in
lemma crossingEdges_eq_filter (I : PinningData (Vertex U S O) C) (hsep : Separates I) :
    (crossingPairs I).map crossingEmbedding =
      I.graph.edgeFinset.filter (fun e => touchesOutside e ∧ ¬ allOutside e) := by
  ext e
  constructor
  · intro he
    obtain ⟨⟨s, o⟩, hpair, rfl⟩ := Finset.mem_map.mp he
    have hadj : I.graph.Adj (Sum.inr (Sum.inl s)) (outsideEmbedding o) :=
      (Finset.mem_filter.mp hpair).2
    apply Finset.mem_filter.mpr
    refine ⟨SimpleGraph.mem_edgeFinset.mpr hadj, ?_, ?_⟩
    · change False ∨ True
      exact Or.inr trivial
    · change ¬ (False ∧ True)
      simp only [and_true, not_false_eq_true]
  · intro he
    obtain ⟨hedge, hout, hnot⟩ := Finset.mem_filter.mp he
    induction e using Sym2.ind with
    | _ a b =>
      have hadj : I.graph.Adj a b := SimpleGraph.mem_edgeFinset.mp hedge
      rcases a with u | s | o <;> rcases b with u' | s' | o'
      all_goals simp only [touchesOutside_mk, allOutside_mk, isOutside, Sum.elim_inl,
        Sum.elim_inr, false_or, or_false, true_and, and_true] at hout hnot
      · exact (hsep u o' hadj).elim
      · refine Finset.mem_map.mpr ⟨(s, o'), ?_, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩
      · exact (hsep u' o hadj.symm).elim
      · refine Finset.mem_map.mpr ⟨(s', o), ?_, ?_⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj.symm⟩
        · exact Sym2.eq_swap
      · exact (hnot trivial).elim

omit [Fintype U] [Fintype S] [Fintype O] [Fintype C] in
lemma allOutside_touchesOutside (e : Sym2 (Vertex U S O)) (h : allOutside e) :
    touchesOutside e := by
  induction e using Sym2.ind with
  | _ a b => exact Or.inl h.1

omit [Fintype C] in
lemma exterior_edge_product [CommMonoid R]
    (I : PinningData (Vertex U S O) C) (hsep : Separates I)
    (f : Sym2 (Vertex U S O) → R) :
    (∏ e ∈ I.graph.edgeFinset.filter touchesOutside, f e) =
      (∏ p ∈ crossingPairs I, f (crossingEmbedding p)) *
      ∏ e ∈ (I.graph.comap outsideEmbedding).edgeFinset, f (outsideEmbedding.sym2Map e) := by
  have hout : (I.graph.edgeFinset.filter touchesOutside).filter allOutside =
      I.graph.edgeFinset.filter allOutside := by
    ext e
    simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩,
      fun h => ⟨⟨h.1, allOutside_touchesOutside e h.2⟩, h.2⟩⟩
  rw [← Finset.prod_filter_not_mul_prod_filter
    (I.graph.edgeFinset.filter touchesOutside) allOutside f]
  rw [Finset.filter_filter, hout, ← crossingEdges_eq_filter I hsep, ← outsideEdges_eq_filter I]
  simp only [Finset.prod_map]

section Weight

variable [CommSemiring R]

omit [Fintype U] [Fintype S] [Fintype O] [Fintype C] in
lemma partialEdgeWeight_crossing (z : R) (ξ : S → C) (ζ : O → C) (p : S × O) :
    partialEdgeWeight z (exteriorColor ξ ζ) (crossingEmbedding (U := U) p) =
      if ξ p.1 = ζ p.2 then z else 1 := by
  simp only [crossingEmbedding_apply, partialEdgeWeight_mk, exteriorColor,
    Sum.elim_inl, Sum.elim_inr, Option.some.injEq]
  by_cases h : ξ p.1 = ζ p.2 <;> simp_all [eq_comm]

omit [Fintype U] [Fintype S] [Fintype O] [Fintype C] in
lemma partialEdgeWeight_outside (z : R) (ξ : S → C) (ζ : O → C) (e : Sym2 O) :
    partialEdgeWeight z (exteriorColor (U := U) ξ ζ) (outsideEmbedding.sym2Map e) =
      edgeWeight z ζ e := by
  induction e using Sym2.ind with
  | _ a b =>
    change (if ∃ c, some (ζ a) = some c ∧ some (ζ b) = some c then z else 1) =
      (if ζ a = ζ b then z else 1)
    by_cases h : ζ a = ζ b <;> simp_all [eq_comm]

omit [Fintype U] [Fintype C] in
lemma crossing_product_eq_boundary (I : PinningData (Vertex U S O) C)
    (z : R) (ξ : S → C) (ζ : O → C) :
    (∏ p ∈ crossingPairs I, if ξ p.1 = ζ p.2 then z else 1) =
      ∏ o : O, z ^ (∑ s : S,
        if I.graph.Adj (Sum.inr (Sum.inl s)) (outsideEmbedding o) ∧ ξ s = ζ o then 1 else 0) := by
  unfold crossingPairs
  rw [Finset.prod_filter]
  simp only [Fintype.prod_prod_type]
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro o _
  rw [← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_congr rfl
  intro s _
  by_cases ha : I.graph.Adj (Sum.inr (Sum.inl s)) (outsideEmbedding o)
  all_goals by_cases hc : ξ s = ζ o
  all_goals simp_all

def pinningProductWeight {V : Type*} [Fintype V] (I : PinningData V C)
    (z : R) (σ : V → C) : R :=
  (∏ v, z ^ I.boundaryCount v (σ v)) * ∏ e ∈ I.graph.edgeFinset, edgeWeight z σ e

omit [Fintype C] in

theorem exteriorWeight_eq_pinningProductWeight
    (I : PinningData (Vertex U S O) C) (hsep : Separates I)
    (z : R) (ξ : S → C) (ζ : O → C) :
    exteriorWeight I z ξ ζ = pinningProductWeight (exteriorData I ξ) z ζ := by
  unfold exteriorWeight
  rw [exterior_edge_product I hsep]
  simp_rw [partialEdgeWeight_crossing, partialEdgeWeight_outside]
  rw [crossing_product_eq_boundary]
  unfold pinningProductWeight exteriorData
  simp only [pow_add, Finset.prod_mul_distrib]
  dsimp only [outsideEmbedding]
  rw [mul_assoc]
  congr 1

end Weight

theorem exteriorPartition_eq_real_partition (I : PinningData (Vertex U S O) C)
    (hsep : Separates I) (x : ℝ) (ξ : S → C) :
    exteriorPartition I x ξ = (exteriorData I ξ).partition x := by
  unfold exteriorPartition PinningData.partition
  apply Finset.sum_congr rfl
  intro ζ _
  exact exteriorWeight_eq_pinningProductWeight I hsep x ξ ζ

end

end ZeroFreeness.Potts.Separator

end

section
set_option autoImplicit true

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

theorem exteriorData_boundary_sum (I : PinningData (Vertex U S O) C)
    (ξ : S → C) (o : O) :
    (∑ c : C, (exteriorData I ξ).boundaryCount o c) =
      (∑ c : C, I.boundaryCount (outsideEmbedding o) c) +
        ∑ s : S, if I.graph.Adj (Sum.inr (Sum.inl s)) (outsideEmbedding o) then 1 else 0 := by
  simp only [exteriorData, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  by_cases hadj : I.graph.Adj (Sum.inr (Sum.inl s)) (outsideEmbedding o)
  · change I.graph.Adj (Sum.inr (Sum.inl s)) (Sum.inr (Sum.inr o)) at hadj
    simp only [outsideEmbedding_apply, hadj, eq_comm, true_and, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte]
  · change ¬ I.graph.Adj (Sum.inr (Sum.inl s)) (Sum.inr (Sum.inr o)) at hadj
    simp only [outsideEmbedding_apply, hadj, false_and, ↓reduceIte, Finset.sum_const_zero]

theorem exteriorData_free_degree (I : PinningData (Vertex U S O) C)
    (hsep : Separates I) (ξ : S → C) (o : O) :
    (exteriorData I ξ).graph.degree o +
        (∑ s : S, if I.graph.Adj (Sum.inr (Sum.inl s)) (outsideEmbedding o) then 1 else 0) =
      I.graph.degree (outsideEmbedding o) := by
  simp only [graph_degree_eq_adj_sum, Fintype.sum_sum_type]
  have hz (u : U) : ¬ I.graph.Adj (outsideEmbedding o) (Sum.inl u) :=
    fun hh => hsep u o hh.symm
  simp only [hz, if_false, Finset.sum_const_zero, zero_add]
  have hs (s : S) : I.graph.Adj (Sum.inr (Sum.inl s)) (outsideEmbedding o) ↔
      I.graph.Adj (outsideEmbedding o) (Sum.inr (Sum.inl s)) := I.graph.adj_comm _ _
  simp only [hs]
  change (∑ w : O, if I.graph.Adj (outsideEmbedding o) (outsideEmbedding w) then 1 else 0) +
      (∑ s : S, if I.graph.Adj (outsideEmbedding o) (Sum.inr (Sum.inl s)) then 1 else 0) = _
  exact Nat.add_comm _ _

theorem exteriorData_constraintDegree (I : PinningData (Vertex U S O) C)
    (hsep : Separates I) (ξ : S → C) (o : O) :
    (exteriorData I ξ).constraintDegree o = I.constraintDegree (outsideEmbedding o) := by
  rw [PinningData.constraintDegree, exteriorData_boundary_sum]
  unfold PinningData.constraintDegree
  rw [← exteriorData_free_degree I hsep ξ o]
  omega

theorem exteriorData_degreeBound (I : PinningData (Vertex U S O) C)
    (hsep : Separates I) {Δ : ℕ} (hdegree : I.DegreeBound Δ) (ξ : S → C) :
    (exteriorData I ξ).DegreeBound Δ := by
  intro o
  rw [exteriorData_constraintDegree I hsep ξ o]
  exact hdegree (outsideEmbedding o)

end
end ZeroFreeness.Potts.Separator

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts

open PottsCI

attribute [local instance] Classical.propDecidable

noncomputable section

variable {V C : Type*}

def addBoundary (I : PinningData V C) (u : V) (c : C) : PinningData V C where
  graph := I.graph
  boundaryCount := fun v b => I.boundaryCount v b + if v = u ∧ b = c then 1 else 0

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

section
set_option autoImplicit true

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

section
set_option autoImplicit true

namespace PottsCI

open Finset

attribute [local instance] Classical.propDecidable

variable {V : Type*} {C : Type*}
variable [Fintype V] [Fintype C]

namespace PinningData

variable (I : PinningData V C)

abbrev FreeEdge (I : PinningData V C) := ↥I.graph.edgeFinset

abbrev BoundaryOccurrence (I : PinningData V C) :=
  Σ u : V, Σ c : C, Fin (I.boundaryCount u c)

abbrev Constraint (I : PinningData V C) := FreeEdge I ⊕ BoundaryOccurrence I

def constraintSatisfied (σ : V → C) : Constraint I → Prop
  | Sum.inl e =>
      Sym2.lift
        ⟨fun u v => σ u ≠ σ v, fun u v => by simp only [ne_eq, ne_comm]⟩ e.1
  | Sum.inr ⟨u, c, _⟩ => σ u ≠ c

noncomputable def constraintFactor (x : ℝ) (σ : V → C) (k : Constraint I) : ℝ :=
  if I.constraintSatisfied σ k then 1 else x

noncomputable def activationFactor (x : ℝ) (σ : V → C) (k : Constraint I) : ℝ :=
  if I.constraintSatisfied σ k then 1 - x else 0

noncomputable def activeSetWeight (x : ℝ) (σ : V → C)
    (A : Finset (Constraint I)) : ℝ := by
  classical
  exact (∏ k ∈ A, I.activationFactor x σ k) * ∏ _k ∈ Finset.univ \ A, x

def ActiveCompatible (σ : V → C) (A : Finset (Constraint I)) : Prop :=
  ∀ k ∈ A, I.constraintSatisfied σ k

noncomputable def eligibleSet (σ : V → C) : Finset (Constraint I) :=
  Finset.univ.filter fun k => I.constraintSatisfied σ k

noncomputable def activeScalar (x : ℝ) (A : Finset (Constraint I)) : ℝ := by
  exact (1 - x) ^ A.card * x ^ (Fintype.card (Constraint I) - A.card)

noncomputable def jointActiveWeight (x : ℝ) (A : Finset (Constraint I))
    (σ : V → C) : ℝ :=
  if I.ActiveCompatible σ A then I.activeScalar x A else 0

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

lemma weight_eq_constraintProduct (x : ℝ) (σ : V → C) :
    I.weight x σ = ∏ k : Constraint I, I.constraintFactor x σ k := by
  rw [Fintype.prod_sum_type, I.freeEdgeConstraintProduct, I.boundaryConstraintProduct]
  simp only [weight, mul_comm]

omit [Fintype C] in

lemma constraintFactor_eq_activation_add (x : ℝ) (σ : V → C) (k : Constraint I) :
    I.constraintFactor x σ k = I.activationFactor x σ k + x := by
  by_cases hk : I.constraintSatisfied σ k
  · simp only [constraintFactor, hk, ↓reduceIte, activationFactor, sub_add_cancel]
  · simp only [constraintFactor, hk, ↓reduceIte, activationFactor, zero_add]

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

lemma activeScalar_eq (x : ℝ) (A : Finset (Constraint I)) :
    I.activeScalar x A =
      (1 - x) ^ A.card * x ^ (Fintype.card (Constraint I) - A.card) := by
  rfl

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

lemma activeSetWeight_eq_jointActiveWeight (x : ℝ) (σ : V → C)
    (A : Finset (Constraint I)) :
    I.activeSetWeight x σ A = I.jointActiveWeight x A σ := by
  by_cases hA : I.ActiveCompatible σ A
  · rw [I.activeSetWeight_eq_activeScalar hA, jointActiveWeight, if_pos hA]
  · rw [I.activeSetWeight_eq_zero hA, jointActiveWeight, if_neg hA]

lemma sum_jointActiveWeight_eq_weight (x : ℝ) (σ : V → C) :
    (∑ A : Finset (Constraint I), I.jointActiveWeight x A σ) = I.weight x σ := by
  rw [I.weight_eq_sum_activeSetWeight]
  symm
  refine Finset.sum_congr rfl fun A _ => ?_
  exact I.activeSetWeight_eq_jointActiveWeight x σ A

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

lemma jointActiveWeight_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (A : Finset (Constraint I)) (σ : V → C) :
    0 ≤ I.jointActiveWeight x A σ := by
  by_cases hA : I.ActiveCompatible σ A
  · rw [jointActiveWeight, if_pos hA, I.activeScalar_eq]
    exact mul_nonneg (pow_nonneg (sub_nonneg.mpr hx1) _) (pow_nonneg hx0 _)
  · rw [jointActiveWeight, if_neg hA]

noncomputable def activeMass (x : ℝ) (A : Finset (Constraint I)) : ℝ :=
  ∑ σ : V → C, I.jointActiveWeight x A σ

lemma activeMass_eq (x : ℝ) (A : Finset (Constraint I)) :
    I.activeMass x A =
      (I.compatibleColorings A).card * I.activeScalar x A := by
  exact I.sum_jointActiveWeight_fixedActive x A

lemma compatibleColorings_nonempty_of_activeMass_pos {x : ℝ}
    {A : Finset (Constraint I)} (hmass : 0 < I.activeMass x A) :
    (I.compatibleColorings A).Nonempty := by
  by_contra hnone
  have hempty : I.compatibleColorings A = ∅ :=
    Finset.not_nonempty_iff_eq_empty.mp hnone
  rw [I.activeMass_eq, hempty] at hmass
  simp only [card_empty, CharP.cast_eq_zero, zero_mul, lt_self_iff_false] at hmass

lemma activeScalar_pos_of_activeMass_pos {x : ℝ} {A : Finset (Constraint I)}
    (hmass : 0 < I.activeMass x A) : 0 < I.activeScalar x A := by
  have hproduct :
      0 < (I.compatibleColorings A).card * I.activeScalar x A := by
    rw [← I.activeMass_eq]
    exact hmass
  exact pos_of_mul_pos_right hproduct (Nat.cast_nonneg _)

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

section
set_option autoImplicit true

namespace PottsCI

open Finset

attribute [local instance] Classical.propDecidable

variable {V C : Type*}
variable [Fintype V] [Fintype C]

namespace PinningData

variable (I : PinningData V C)

structure HardFibreKernel (A : Finset (Constraint I)) where
  kernel : (V → C) → FinDist (V → C)
  supported : ∀ σ τ, I.ActiveCompatible σ A →
    ¬ I.ActiveCompatible τ A → (kernel σ).w τ = 0
  stationary : ∀ hne : (I.compatibleColorings A).Nonempty,
    FinDist.IsStationary kernel (I.uniformHardFibre A hne)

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

section
set_option autoImplicit true

namespace PottsCI
namespace Vigoda

open Finset

attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false

variable {V C : Type*}
variable [Fintype V] [Fintype C]

structure HardListInstance (V C : Type*) where
  graph : SimpleGraph V
  list : V → Finset C

def HardListInstance.IsProper (F : HardListInstance V C) (X : V → C) : Prop :=
  (∀ u v, F.graph.Adj u v → X u ≠ X v) ∧ ∀ u, X u ∈ F.list u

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

lemma colour_eq_of_mem_flipSet {G : SimpleGraph V} {X : V → C} {u : V} {c : C} {w : V}
    (hw : w ∈ flipSet G X u c) : X w = X u ∨ X w = c := by
  rw [mem_flipSet] at hw
  induction hw with
  | refl => exact Or.inl rfl
  | tail _ hstep _ =>
      rcases hstep.2 with h | h
      · exact Or.inr h.2
      · exact Or.inl h.2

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

def flipAllowed (F : HardListInstance V C) (S : Finset V) (Y : V → C) : Prop :=
  ∀ w ∈ S, Y w ∈ F.list w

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

noncomputable def vigodaMass : ℕ → ℝ
  | 1 => 1
  | 2 => 13 / 42
  | 3 => 1 / 6
  | 4 => 2 / 21
  | 5 => 1 / 21
  | 6 => 1 / 84
  | _ => 0

lemma vigodaMass_nonneg (r : ℕ) : 0 ≤ vigodaMass r := by
  match r with
  | 0 => norm_num [vigodaMass]
  | 1 => norm_num [vigodaMass]
  | 2 => norm_num [vigodaMass]
  | 3 => norm_num [vigodaMass]
  | 4 => norm_num [vigodaMass]
  | 5 => norm_num [vigodaMass]
  | 6 => norm_num [vigodaMass]
  | _ + 7 => simp only [vigodaMass, Std.le_refl]

lemma vigodaMass_le_one (r : ℕ) : vigodaMass r ≤ 1 := by
  match r with
  | 0 => norm_num [vigodaMass]
  | 1 => norm_num [vigodaMass]
  | 2 => norm_num [vigodaMass]
  | 3 => norm_num [vigodaMass]
  | 4 => norm_num [vigodaMass]
  | 5 => norm_num [vigodaMass]
  | 6 => norm_num [vigodaMass]
  | _ + 7 => simp only [vigodaMass, zero_le_one]

lemma vigoda_central_bound (r : ℕ) :
    ((r : ℝ) - 2) * vigodaMass r ≤ 4 / 21 := by
  match r with
  | 0 => norm_num [vigodaMass]
  | 1 => norm_num [vigodaMass]
  | 2 => norm_num [vigodaMass]
  | 3 => norm_num [vigodaMass]
  | 4 => norm_num [vigodaMass]
  | 5 => norm_num [vigodaMass]
  | 6 => norm_num [vigodaMass]
  | _ + 7 => simp only [Nat.cast_add, Nat.cast_ofNat, vigodaMass, mul_zero, ge_iff_le]; norm_num

lemma vigoda_branch_bound (r : ℕ) : (r : ℝ) * vigodaMass r ≤ 1 := by
  match r with
  | 0 => norm_num [vigodaMass]
  | 1 => norm_num [vigodaMass]
  | 2 => norm_num [vigodaMass]
  | 3 => norm_num [vigodaMass]
  | 4 => norm_num [vigodaMass]
  | 5 => norm_num [vigodaMass]
  | 6 => norm_num [vigodaMass]
  | _ + 7 => simp only [Nat.cast_add, Nat.cast_ofNat, vigodaMass, mul_zero, zero_le_one]

lemma vigoda_size_minus_one_bound (r : ℕ) :
    ((r : ℝ) - 1) * vigodaMass r ≤ 1 / 3 := by
  match r with
  | 0 => norm_num [vigodaMass]
  | 1 => norm_num [vigodaMass]
  | 2 => norm_num [vigodaMass]
  | 3 => norm_num [vigodaMass]
  | 4 => norm_num [vigodaMass]
  | 5 => norm_num [vigodaMass]
  | 6 => norm_num [vigodaMass]
  | _ + 7 => simp only [Nat.cast_add, Nat.cast_ofNat, vigodaMass, mul_zero, one_div, inv_nonneg,
      Nat.ofNat_nonneg]

lemma vigoda_port_box_bound (j r k s : ℕ)
    (hj : 1 ≤ j) (hjr : j ≤ r) (hk : 1 ≤ k) (hks : k ≤ s)
    (alpha beta : ℝ)
    (ha0 : 0 ≤ alpha) (har : alpha ≤ vigodaMass r)
    (hb0 : 0 ≤ beta) (hbs : beta ≤ vigodaMass s) :
    ((r : ℝ) / j) * alpha + ((s : ℝ) / k) * beta -
        min (alpha / j) (beta / k) ≤ 4 / 3 := by
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hj.trans hjr
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hk.trans hks
  have hrm1 : 0 ≤ (r : ℝ) - 1 := by linarith
  have hsm1 : 0 ≤ (s : ℝ) - 1 := by linarith
  have hcentralR := vigoda_size_minus_one_bound r
  have hcentralS := vigoda_size_minus_one_bound s
  have hbranchR := vigoda_branch_bound r
  have hbranchS := vigoda_branch_bound s
  rcases le_total (alpha / j) (beta / k) with hmin | hmin
  · rw [min_eq_left hmin]
    have heq :
        (r : ℝ) / j * alpha + (s : ℝ) / k * beta - alpha / j =
          ((r : ℝ) - 1) / j * alpha + (s : ℝ) / k * beta := by ring
    rw [heq]
    have hleft : ((r : ℝ) - 1) / j * alpha ≤
        ((r : ℝ) - 1) * vigodaMass r :=
      calc
        ((r : ℝ) - 1) / j * alpha ≤ ((r : ℝ) - 1) * alpha :=
          mul_le_mul_of_nonneg_right (div_le_self hrm1 hj1) ha0
        _ ≤ ((r : ℝ) - 1) * vigodaMass r :=
          mul_le_mul_of_nonneg_left har hrm1
    have hright : (s : ℝ) / k * beta ≤ (s : ℝ) * vigodaMass s :=
      calc
        (s : ℝ) / k * beta ≤ (s : ℝ) * beta :=
          mul_le_mul_of_nonneg_right (div_le_self (by positivity) hk1) hb0
        _ ≤ (s : ℝ) * vigodaMass s :=
          mul_le_mul_of_nonneg_left hbs (by positivity)
    linarith
  · rw [min_eq_right hmin]
    have heq :
        (r : ℝ) / j * alpha + (s : ℝ) / k * beta - beta / k =
          (r : ℝ) / j * alpha + ((s : ℝ) - 1) / k * beta := by ring
    rw [heq]
    have hleft : (r : ℝ) / j * alpha ≤ (r : ℝ) * vigodaMass r :=
      calc
        (r : ℝ) / j * alpha ≤ (r : ℝ) * alpha :=
          mul_le_mul_of_nonneg_right (div_le_self (by positivity) hj1) ha0
        _ ≤ (r : ℝ) * vigodaMass r :=
          mul_le_mul_of_nonneg_left har (by positivity)
    have hright : ((s : ℝ) - 1) / k * beta ≤
        ((s : ℝ) - 1) * vigodaMass s :=
      calc
        ((s : ℝ) - 1) / k * beta ≤ ((s : ℝ) - 1) * beta :=
          mul_le_mul_of_nonneg_right (div_le_self hsm1 hk1) hb0
        _ ≤ ((s : ℝ) - 1) * vigodaMass s :=
          mul_le_mul_of_nonneg_left hbs hsm1
    linarith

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

noncomputable def acceptanceProbability (F : HardListInstance V C)
    (X : V → C) (u : V) (c : C) : ℝ :=
  if flipAllowed F (flipSet F.graph X u c)
      (flipConfiguration X (flipSet F.graph X u c) (X u) c) then
    vigodaMass (flipSet F.graph X u c).card / (flipSet F.graph X u c).card
  else 0

lemma acceptanceProbability_nonneg (F : HardListInstance V C)
    (X : V → C) (u : V) (c : C) : 0 ≤ acceptanceProbability F X u c := by
  unfold acceptanceProbability
  split
  · exact div_nonneg (vigodaMass_nonneg _) (Nat.cast_nonneg _)
  · exact le_rfl

lemma acceptanceProbability_le_one (F : HardListInstance V C)
    (X : V → C) (u : V) (c : C) : acceptanceProbability F X u c ≤ 1 := by
  unfold acceptanceProbability
  split
  · have hcard : (1 : ℝ) ≤ (flipSet F.graph X u c).card := by
      exact_mod_cast flipSet_card_pos (G := F.graph) (X := X) (u := u) (c := c)
    rw [div_le_one (by positivity)]
    exact (vigodaMass_le_one _).trans hcard
  · exact zero_le_one

noncomputable def proposalDistribution (F : HardListInstance V C)
    (X : V → C) (u : V) (c : C) : FinDist (V → C) :=
  if c = X u then FinDist.pure X
  else twoPoint (flipConfiguration X (flipSet F.graph X u c) (X u) c) X
    (acceptanceProbability F X u c)
    (acceptanceProbability_nonneg F X u c)
    (acceptanceProbability_le_one F X u c)

noncomputable def hardStep [Nonempty V] [Nonempty C]
    (F : HardListInstance V C) (X : V → C) : FinDist (V → C) :=
  (FinDist.uniform (V × C)).bind fun p => proposalDistribution F X p.1 p.2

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
        simp only [PinningData.compatibleColorings, mem_filter, mem_univ, true_and, hrep Y]
      rw [hcard]
      exact if_congr (hrep X).symm rfl rfl
    rw [hfibres]
    exact hstat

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

noncomputable def activeList (I : PinningData V C)
    (A : Finset (PinningData.Constraint I)) (u : V) : Finset C :=
  Finset.univ.filter fun c =>
    ¬ ∃ i : Fin (I.boundaryCount u c),
      (Sum.inr ⟨u, c, i⟩ : PinningData.Constraint I) ∈ A

noncomputable def activeHardListInstance (I : PinningData V C)
    (A : Finset (PinningData.Constraint I)) : HardListInstance V C where
  graph := activeGraph I A
  list := activeList I A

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

noncomputable def activeVigodaHardFibreKernel [Nonempty V] [Nonempty C]
    (I : PinningData V C) (A : Finset (PinningData.Constraint I)) :
    PinningData.HardFibreKernel I A :=
  hardFibreKernelOfListInstance I A (activeHardListInstance I A)
    (activeHardListInstance_isProper_iff I A)

noncomputable def softVigodaKernel [Nonempty V] [Nonempty C]
    (I : PinningData V C) (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    (V → C) → FinDist (V → C) :=
  I.softKernel x hx0 hx1 fun A => activeVigodaHardFibreKernel I A

theorem softVigodaKernel_stationary [Nonempty V] [Nonempty C]
    (I : PinningData V C) (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    FinDist.IsStationary (softVigodaKernel I x hx0 hx1)
      (I.gibbs x hx0.le (I.partition_pos_of_parameter_pos hx0)) :=
  I.softKernel_stationary x hx0 hx1 fun A => activeVigodaHardFibreKernel I A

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

lemma RootLocalPair.alternatingAdj_iff_off_root
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c₁ c₂ : C}
    (h : RootLocalPair FX FY X Y v a b)
    {u w : V} (hu : u ≠ v) (hw : w ≠ v) :
    alternatingAdj FX.graph X c₁ c₂ u w ↔ alternatingAdj FY.graph Y c₁ c₂ u w := by
  unfold alternatingAdj
  rw [h.offRoot_edge_iff u w hu hw, h.agree_off_root u hu, h.agree_off_root w hw]

def offRootAlternatingAdj (F : HardListInstance V C) (X : V → C)
    (v : V) (c₁ c₂ : C) (u w : V) : Prop :=
  u ≠ v ∧ w ≠ v ∧ alternatingAdj F.graph X c₁ c₂ u w

noncomputable def offRootComponent (F : HardListInstance V C) (X : V → C)
    (v : V) (c₁ c₂ : C) (u : V) : Finset V :=
  Finset.univ.filter fun w =>
    Relation.ReflTransGen (offRootAlternatingAdj F X v c₁ c₂) u w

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

end Vigoda
end PottsCI

end

section
set_option autoImplicit true

namespace PottsCI.Vigoda
open Finset
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]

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

lemma proposal_W_pure_le (F : HardListInstance V C) (X : V → C) (u : V) (c : C) :
    FinDist.W ham (proposalDistribution F X u c) (FinDist.pure X) ≤
      vigodaMass (flipSet F.graph X u c).card := by
  unfold proposalDistribution
  split
  · rw [FinDist.W_self ham_nonneg ham_self]
    exact vigodaMass_nonneg _
  · rename_i hc
    apply (FinDist.W_le_cost ham_nonneg
      (FinDist.Coupling.prod _ (FinDist.pure X))).trans
    rw [twoPoint_pure_cost, ham_flip_eq_card hc]
    unfold acceptanceProbability
    split
    · have hs : ((flipSet F.graph X u c).card : ℝ) ≠ 0 := by
        exact_mod_cast (flipSet_card_pos (G := F.graph) (X := X) (u := u) (c := c)).ne'
      rw [div_mul_cancel₀ _ hs]
    · simpa only [zero_mul] using vigodaMass_nonneg (flipSet F.graph X u c).card

lemma proposal_delete_W_bound (F : HardListInstance V C) (X : V → C)
    (r : V) (a : C) (hra : X r ≠ a) (u : V) (c : C) :
    FinDist.W ham (proposalDistribution F X u c)
        (proposalDistribution (deleteListColour F r a) X u c) ≤
      if u ∈ flipSet F.graph X r a ∧ c = (if X u = X r then a else X r)
      then vigodaMass (flipSet F.graph X r a).card else 0 := by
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
      exact vigodaMass_nonneg _
    · rw [if_neg hloc]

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
        then vigodaMass S.card else 0) := by
      apply Finset.sum_le_sum
      intro p _
      exact mul_le_mul_of_nonneg_left (proposal_delete_W_bound F X r a hra p.1 p.2) hk
    _ = (S.card : ℝ) * (k * vigodaMass S.card) := by
      simp_rw [mul_ite, mul_zero]
      exact sum_affected_proposals S (fun u => if X u = X r then a else X r) _
    _ = k * ((S.card : ℝ) * vigodaMass S.card) := by ring
    _ ≤ k * 1 := mul_le_mul_of_nonneg_left (vigoda_branch_bound S.card) hk
    _ = 1 / ((Fintype.card V : ℝ) * (Fintype.card C : ℝ)) := by
      simp only [Fintype.card_prod, Nat.cast_mul, mul_inv_rev, mul_one, one_div, k]

end PottsCI.Vigoda

end

section
set_option autoImplicit true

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

lemma proposal_mass_of_component_member (F : HardListInstance V C) (X : V → C)
    (u : V) (c : C) (hc : c ≠ X u)
    (ha : flipAllowed F (flipSet F.graph X u c)
      (flipConfiguration X (flipSet F.graph X u c) (X u) c))
    (v : V) (hv : v ∈ flipSet F.graph X u c) :
    let Y := flipConfiguration X (flipSet F.graph X u c) (X u) c
    (proposalDistribution F X v (Y v)).w Y =
      vigodaMass (flipSet F.graph X u c).card / (flipSet F.graph X u c).card := by
  let Y := flipConfiguration X (flipSet F.graph X u c) (X u) c
  change (proposalDistribution F X v (Y v)).w Y = _
  have hne : Y v ≠ X v := (flipConfiguration_ne_iff hc v).mpr hv
  have hYX : Y ≠ X := fun h => hne (congrFun h v)
  obtain ⟨hset, hconf⟩ := component_move_from_member F.graph X u c hc v hv
  change flipSet F.graph X v (Y v) = flipSet F.graph X u c at hset
  change flipConfiguration X (flipSet F.graph X v (Y v)) (X v) (Y v) = Y at hconf
  have hprob : acceptanceProbability F X v (Y v) =
      vigodaMass (flipSet F.graph X u c).card / (flipSet F.graph X u c).card := by
    unfold acceptanceProbability
    rw [hconf, hset, if_pos ha]
  unfold proposalDistribution
  rw [if_neg hne, twoPoint_w, hprob, hconf]
  simp only [↓reduceIte, hYX, add_zero]

theorem hardStep_component_mass [Nonempty V] [Nonempty C]
    (F : HardListInstance V C) (X : V → C) (u : V) (c : C) (hc : c ≠ X u)
    (ha : flipAllowed F (flipSet F.graph X u c)
      (flipConfiguration X (flipSet F.graph X u c) (X u) c)) :
    (hardStep F X).w (flipConfiguration X (flipSet F.graph X u c) (X u) c) =
      vigodaMass (flipSet F.graph X u c).card /
        ((Fintype.card V : ℝ) * Fintype.card C) := by
  let S := flipSet F.graph X u c
  let Y := flipConfiguration X S (X u) c
  let mass := vigodaMass S.card / (S.card : ℝ)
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
    · simp only [mem_univ, not_true_eq_false, mul_eq_zero, IsEmpty.forall_iff]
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
end PottsCI.Vigoda

end

section
set_option autoImplicit true

namespace ZeroFreeness
open Finset PottsCI
noncomputable section
variable {S T : Type*} [Fintype S] [Fintype T]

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

section
set_option autoImplicit true

namespace ZeroFreeness.VigodaArithmetic

open PottsCI.Vigoda

noncomputable section

lemma profile_zero_of_seven_le (r : ℕ) (hr : 7 ≤ r) : vigodaMass r = 0 := by
  match r with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => omega
  | _ + 7 => simp only [vigodaMass]

lemma profile_large_component_bound (r : ℕ) (hr : 3 ≤ r) :
    (r : ℝ) * vigodaMass r ≤ 1 / 2 := by
  by_cases hsmall : r ≤ 6
  · interval_cases r <;> norm_num [vigodaMass] at *
  · rw [profile_zero_of_seven_le r (by omega)]
    norm_num

def profileDiff (r : ℕ) : ℝ := vigodaMass r - vigodaMass (r + 1)

lemma profileDiff_nonneg (r : ℕ) (hr : 1 ≤ r) : 0 ≤ profileDiff r := by
  by_cases hsmall : r ≤ 6
  · interval_cases r <;> norm_num [profileDiff, vigodaMass] at *
  · have hlarge : 7 ≤ r := by omega
    simp only [profileDiff, profile_zero_of_seven_le r hlarge,
        profile_zero_of_seven_le (r + 1) (by omega), sub_self, Std.le_refl]

lemma size_mul_profileDiff_le (r : ℕ) (hr : 1 ≤ r) :
    (r : ℝ) * profileDiff r ≤ 29 / 42 := by
  by_cases hsmall : r ≤ 6
  · interval_cases r <;> norm_num [profileDiff, vigodaMass] at *
  · have hlarge : 7 ≤ r := by omega
    norm_num [profileDiff, profile_zero_of_seven_le r hlarge,
      profile_zero_of_seven_le (r + 1) (by omega)]

lemma sub_one_mul_profileDiff_le (r : ℕ) (hr : 1 ≤ r) :
    ((r : ℝ) - 1) * profileDiff r ≤ 1 / 7 := by
  by_cases hsmall : r ≤ 6
  · interval_cases r <;> norm_num [profileDiff, vigodaMass] at *
  · have hlarge : 7 ≤ r := by omega
    simp only [profileDiff, profile_zero_of_seven_le r hlarge,
        profile_zero_of_seven_le (r + 1) (by omega), sub_self, mul_zero, one_div, inv_nonneg,
        Nat.ofNat_nonneg]

def pairCharge (r s : ℕ) (u w : ℝ) : ℝ := r * u + s * w - min u w

theorem one_neighbour_box (r s : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s)
    (u w : ℝ) (_hu0 : 0 ≤ u) (hur : u ≤ profileDiff r)
    (_hw0 : 0 ≤ w) (hws : w ≤ profileDiff s) : pairCharge r s u w ≤ 5 / 6 := by
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hsR : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hru : (r : ℝ) * u ≤ 29 / 42 :=
    (mul_le_mul_of_nonneg_left hur (by positivity)).trans (size_mul_profileDiff_le r hr)
  have hsw : (s : ℝ) * w ≤ 29 / 42 :=
    (mul_le_mul_of_nonneg_left hws (by positivity)).trans (size_mul_profileDiff_le s hs)
  have hrmu : ((r : ℝ) - 1) * u ≤ 1 / 7 :=
    (mul_le_mul_of_nonneg_left hur (by linarith)).trans (sub_one_mul_profileDiff_le r hr)
  have hsmw : ((s : ℝ) - 1) * w ≤ 1 / 7 :=
    (mul_le_mul_of_nonneg_left hws (by linarith)).trans (sub_one_mul_profileDiff_le s hs)
  unfold pairCharge
  rcases le_total u w with huw | hwu
  · rw [min_eq_left huw]
    linarith
  · rw [min_eq_right hwu]
    linarith

theorem root_colour_one_neighbour_bound (s : ℕ) :
    (s : ℝ) * vigodaMass s - ((s + 1 : ℕ) : ℝ) * vigodaMass (s + 1) ≤ 8 / 21 := by
  by_cases hsmall : s ≤ 6
  · interval_cases s <;> norm_num [vigodaMass]
  · have hlarge : 7 ≤ s := by omega
    norm_num [profile_zero_of_seven_le s hlarge,
      profile_zero_of_seven_le (s + 1) (by omega)]

def scaledP : ℕ → ℤ
  | 1 => 84
  | 2 => 26
  | 3 => 14
  | 4 => 8
  | 5 => 4
  | 6 => 1
  | _ => 0

lemma scaledP_zero_of_seven_le (r : ℕ) (hr : 7 ≤ r) : scaledP r = 0 := by
  match r with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => omega
  | _ + 7 => simp only [scaledP]

lemma scaledP_eq_profile (r : ℕ) : (scaledP r : ℝ) = 84 * vigodaMass r := by
  by_cases hsmall : r ≤ 6
  · interval_cases r <;> norm_num [scaledP, vigodaMass]
  · rw [scaledP_zero_of_seven_le r (by omega), profile_zero_of_seven_le r (by omega)]
    norm_num

structure FamilyCharge where
  rootCost : ℤ
  firstResidual : ℤ
  secondResidual : ℤ
  firstCost : ℤ
  secondCost : ℤ

end

end ZeroFreeness.VigodaArithmetic

end

section
set_option autoImplicit true

namespace ZeroFreeness.VigodaArithmetic

open PottsCI.Vigoda

noncomputable section

lemma profile_antitone (r s : ℕ) (hr : 1 ≤ r) (hrs : r ≤ s) :
    vigodaMass s ≤ vigodaMass r := by
  by_cases hs : 7 ≤ s
  · rw [profile_zero_of_seven_le s hs]
    exact vigodaMass_nonneg r
  · have hs6 : s ≤ 6 := by omega
    have hr6 : r ≤ 6 := by omega
    interval_cases r <;> interval_cases s <;> norm_num [vigodaMass] at *

def familyRootRate (r s : ℕ) (f g : Bool) : ℝ :=
  if f && g then vigodaMass (1 + r + s) else 0

lemma min_size_root_bound (r s : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s) :
    ((min r s : ℕ) : ℝ) * vigodaMass (1 + r + s) ≤ 1 / 6 := by
  by_cases hlarge : 7 ≤ 1 + r + s
  · rw [profile_zero_of_seven_le _ hlarge]
    norm_num
  · have hrsmall : r ≤ 5 := by omega
    have hssmall : s ≤ 5 := by omega
    interval_cases r <;> interval_cases s <;> norm_num [vigodaMass] at *

theorem regular_high_multiplicity_arithmetic (m : ℕ) (hm : 3 ≤ m) :
    8 / 21 + 4 * (m : ℝ) / 3 ≤ 11 * (m : ℝ) / 6 - 1 := by
  have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm
  linarith

end

end ZeroFreeness.VigodaArithmetic

end

section
set_option autoImplicit true

namespace ZeroFreeness.IncidenceMatching

open scoped BigOperators
open PottsCI PottsCI.Vigoda ZeroFreeness.VigodaArithmetic

noncomputable section

variable {I A B : Type*} [Fintype I]
variable [DecidableEq A] [DecidableEq B]

def count (f : I → A) (a : A) : ℕ := (Finset.univ.filter fun i => f i = a).card

lemma count_pos (f : I → A) (i : I) : 0 < count f (f i) := by
  apply Finset.card_pos.mpr
  exact ⟨i, by simp⟩

lemma count_pos_of_surjective (f : I → A) (hf : Function.Surjective f) (a : A) :
    0 < count f a := by
  obtain ⟨i, rfl⟩ := hf a
  exact count_pos f i

lemma count_comp_equiv {J : Type*} [Fintype J] (e : I ≃ J) (f : J → A) (a : A) :
    count (fun i => f (e i)) a = count f a := by
  have hc := Fintype.card_congr (e.subtypeEquiv
    (p := fun i => f (e i) = a) (q := fun j => f j = a) (fun _ => Iff.rfl))
  simpa only [Fintype.card_subtype, count] using hc

def share (f : I → A) (r : A → ℝ) (i : I) : ℝ := r (f i) / count f (f i)

def atIncidence (f : I → A) (g : I → B) (r : A → ℝ) (s : B → ℝ) (i : I) : ℝ :=
  min (share f r i) (share g s i)

def matrix (f : I → A) (g : I → B) (r : A → ℝ) (s : B → ℝ) (a : A) (b : B) : ℝ :=
  ∑ i, if f i = a ∧ g i = b then atIncidence f g r s i else 0

lemma share_nonneg (f : I → A) (r : A → ℝ) (hr : ∀ a, 0 ≤ r a) (i : I) :
    0 ≤ share f r i := div_nonneg (hr _) (Nat.cast_nonneg _)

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
    (∑ i, if f i = a then share f r i else 0) =
      (count f a : ℝ) * (r a / count f a) := by
  have hterm (i : I) : (if f i = a then share f r i else 0) =
      if f i = a then r a / count f a else 0 := by
    by_cases h : f i = a <;> simp only [h, ↓reduceIte, share]
  simp_rw [hterm]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rfl

lemma sum_share_fibre_le (f : I → A) (r : A → ℝ) (hr : ∀ a, 0 ≤ r a) (a : A) :
    (∑ i, if f i = a then share f r i else 0) ≤ r a := by
  rw [sum_share_fibre]
  by_cases hc : count f a = 0
  · simpa only [hc, CharP.cast_eq_zero, div_zero, mul_zero] using hr a
  · have hcR : (count f a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc
    exact le_of_eq (by field_simp)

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
      rw [sum_share_fibre]
      have hc : (count f a : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.ne_of_gt (count_pos_of_surjective f hf a))
      field_simp

lemma sum_weighted_share [Fintype A] (f : I → A) (hf : Function.Surjective f)
    (r w : A → ℝ) : (∑ i, w (f i) * share f r i) = ∑ a, w a * r a := by
  have h := sum_share f hf (fun a => w a * r a)
  simpa only [share, mul_div_assoc] using h

theorem charge_as_incidence_sum [Fintype A] [Fintype B] (f : I → A) (g : I → B)
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (r aSize : A → ℝ) (s bSize : B → ℝ) :
    (∑ a, aSize a * r a) + (∑ b, bSize b * s b) -
        (∑ i, atIncidence f g r s i) =
      ∑ i, (aSize (f i) * share f r i + bSize (g i) * share g s i -
        atIncidence f g r s i) := by
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
    sum_weighted_share f hf, sum_weighted_share g hg]

theorem incidence_charge_le_four_thirds [Fintype A] [Fintype B] (f : I → A) (g : I → B)
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (r : A → ℝ) (s : B → ℝ) (aSize : A → ℕ) (bSize : B → ℕ)
    (hr : ∀ a, 0 ≤ r a) (hs : ∀ b, 0 ≤ s b)
    (hrp : ∀ a, r a ≤ vigodaMass (aSize a))
    (hsp : ∀ b, s b ≤ vigodaMass (bSize b))
    (hcardA : ∀ a, count f a ≤ aSize a) (hcardB : ∀ b, count g b ≤ bSize b) :
    (∑ a, (aSize a : ℝ) * r a) + (∑ b, (bSize b : ℝ) * s b) -
        (∑ i, atIncidence f g r s i) ≤ (4 / 3 : ℝ) * Fintype.card I := by
  rw [charge_as_incidence_sum f g hf hg]
  calc
    (∑ i, ((aSize (f i) : ℝ) * share f r i + (bSize (g i) : ℝ) * share g s i -
        atIncidence f g r s i)) ≤ ∑ _ : I, (4 / 3 : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      have hb := vigoda_port_box_bound (count f (f i)) (aSize (f i))
        (count g (g i)) (bSize (g i)) (count_pos f i) (hcardA _)
        (count_pos g i) (hcardB _) (r (f i)) (s (g i)) (hr _) (hrp _) (hs _) (hsp _)
      simpa only [share, atIncidence, div_mul_eq_mul_div, mul_div_assoc] using hb
    _ = (4 / 3 : ℝ) * Fintype.card I := by simp only [Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_comm]

end

end ZeroFreeness.IncidenceMatching

end

section
set_option autoImplicit true

namespace ZeroFreeness
open PottsCI PottsCI.Vigoda PottsCI.FinDist
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]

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

def hardCommonOffRootPartial [Nonempty V] [Nonempty C]
    (FX FY : HardListInstance V C) (X Y : V → C) (v : V) :
    PartialCoupling (hardStep FX X) (hardStep FY Y) :=
  commonOffRootPartial (hardStep FX X) (hardStep FY Y) X Y v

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
        vigodaMass (flipSet FX.graph X u c).card /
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

namespace PartialCoupling
variable {S T : Type*} [Fintype S] [Fintype T]
variable {mu : FinDist S} {nu : FinDist T}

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

def matchResidualIncidences {J : Type*} [Fintype J]
    (kappa : PartialCoupling mu nu) (f : J → S) (g : J → T) : PartialCoupling mu nu where
  w x y := kappa.w x y +
    IncidenceMatching.matrix f g kappa.leftResidual kappa.rightResidual x y
  nonneg x y := add_nonneg (kappa.nonneg x y)
    (IncidenceMatching.matrix_nonneg f g _ _
      kappa.leftResidual_nonneg kappa.rightResidual_nonneg x y)
  row_le x := by
    rw [Finset.sum_add_distrib]
    have hb := IncidenceMatching.matrix_row_le f g kappa.leftResidual kappa.rightResidual
      kappa.leftResidual_nonneg x
    dsimp only [leftResidual] at hb
    linarith [kappa.row_le x]
  col_le y := by
    rw [Finset.sum_add_distrib]
    have hb := IncidenceMatching.matrix_col_le f g kappa.leftResidual kappa.rightResidual
      kappa.rightResidual_nonneg y
    dsimp only [rightResidual] at hb
    linarith [kappa.col_le y]

end PartialCoupling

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
end ZeroFreeness

end

section
set_option autoImplicit true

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

lemma incidence_mem_component (F : HardListInstance V C) (X : V → C) (v : V) (c : C)
    (u : RootIncidence F X v c) : u.val ∈ (componentOf F X v c u).val :=
  self_mem_offRootComponent F X v u (X v) c

lemma component_incidence_count_le (F : HardListInstance V C) (X : V → C) (v : V) (c : C)
    (S : RootPiece F X v c) : IncidenceMatching.count (componentOf F X v c) S ≤ S.val.card := by
  let toVertex : {u : RootIncidence F X v c // componentOf F X v c u = S} → S.val :=
    fun u => ⟨u.val.val, by
      have hmem := incidence_mem_component F X v c u.val
      rwa [u.property] at hmem⟩
  have hinj : Function.Injective toVertex := by
    intro u w huw
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun t : S.val => t.val) huw
  have h := Fintype.card_le_of_injective toVertex hinj
  rw [Fintype.card_coe] at h
  simpa only [Fintype.card_subtype, IncidenceMatching.count] using h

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

lemma opposite_component_incidence_count_le [Fintype C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b)
    (S : RootPiece FY Y v c) :
    IncidenceMatching.count (oppositeComponentOf h hca hcb) S ≤ S.val.card := by
  change IncidenceMatching.count
    (fun u => componentOf FY Y v c (rootIncidenceEquiv h hca hcb u)) S ≤ _
  rw [IncidenceMatching.count_comp_equiv]
  exact component_incidence_count_le FY Y v c S

theorem actual_incidence_charge_le_four_thirds [Fintype C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b)
    (r : RootPiece FX X v c → ℝ) (s : RootPiece FY Y v c → ℝ)
    (hr : ∀ S, 0 ≤ r S) (hs : ∀ S, 0 ≤ s S)
    (hrp : ∀ S, r S ≤ vigodaMass S.val.card)
    (hsp : ∀ S, s S ≤ vigodaMass S.val.card) :
    (∑ S, (S.val.card : ℝ) * r S) + (∑ S, (S.val.card : ℝ) * s S) -
      (∑ i, IncidenceMatching.atIncidence (componentOf FX X v c)
        (oppositeComponentOf h hca hcb) r s i) ≤
      (4 / 3 : ℝ) * (rootNeighbours FX X v c).card := by
  have hb := IncidenceMatching.incidence_charge_le_four_thirds
    (componentOf FX X v c) (oppositeComponentOf h hca hcb)
    (componentOf_surjective FX X v c) (oppositeComponentOf_surjective h hca hcb)
    r s (fun S => S.val.card) (fun S => S.val.card) hr hs hrp hsp
    (component_incidence_count_le FX X v c) (opposite_component_incidence_count_le h hca hcb)
  simpa only [Fintype.card_coe] using hb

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

section
set_option autoImplicit true

namespace ZeroFreeness
open PottsCI PottsCI.Vigoda PottsCI.FinDist
open RootComponentGeometry VigodaArithmetic
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]
local instance rootAllocationFunctionDecEq : DecidableEq (V → C) := Classical.decEq _

lemma hardStep_blocked_component_mass [Nonempty V] [Nonempty C]
    (F : HardListInstance V C) (X : V → C) (hX : F.IsProper X) (u : V) (c : C)
    (ha : ¬ flipAllowed F (flipSet F.graph X u c)
      (flipConfiguration X (flipSet F.graph X u c) (X u) c)) :
    (hardStep F X).w (flipConfiguration X (flipSet F.graph X u c) (X u) c) = 0 := by
  apply hardStep_support hX
  intro hproper
  exact ha (fun w _ => hproper.2 w)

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
end ZeroFreeness

end

section
set_option autoImplicit true

namespace ZeroFreeness
open PottsCI PottsCI.Vigoda PottsCI.FinDist
open RootComponentGeometry
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]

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

section
set_option autoImplicit true

namespace PottsCI.Vigoda
open Finset
attribute [local instance] Classical.propDecidable
noncomputable section
variable {V C : Type*} [Fintype V]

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

theorem root_offRoot_match_coalesces {X Y : V → C} {v : V} {S : Finset V} {a b : C}
    (hXa : X v = a) (hYb : Y v = b) (hagree : ∀ w, w ≠ v → X w = Y w)
    (hv : v ∉ S) :
    flipConfiguration X (insert v S) a b = flipConfiguration Y S a b := by
  funext w
  by_cases hw : w = v
  · subst w
    simp only [flipConfiguration, mem_insert, hv, or_false, ↓reduceIte, hXa, hYb]
  · simp only [flipConfiguration, mem_insert, hw, false_or, hagree w hw]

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

section
set_option autoImplicit true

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

def regularColourPartial [Nonempty V] [Nonempty C]
    (FX FY : HardListInstance V C) (X Y : V → C) (v : V) (c : C) (u w : V) :
    PartialCoupling (hardStep FX X) (hardStep FY Y) :=
  (regularRootPartial FX FY X Y v c u w).matchResidualIncidences
    (regularIncidenceLeft FX X Y v c) (regularIncidenceRight FX FY X Y v c)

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

lemma regularColourPartial_ge_common [Nonempty V] [Nonempty C]
    (FX FY : HardListInstance V C) (X Y : V → C) (v : V) (c : C) (u w : V)
    (U Z : V → C) :
    (hardCommonOffRootPartial FX FY X Y v).w U Z ≤
      (regularColourPartial FX FY X Y v c u w).w U Z := by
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
  exact IncidenceMatching.matrix_nonneg _ _ _ _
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

lemma regularColourPartial_eq_common_off_rows [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b)
    (u w : V) (hu : u ∈ rootNeighbours FX X v c) (hw : w ∈ rootNeighbours FY Y v c)
    (U Z : V → C) (hU : U ∉ regularMoveRows FX X v b c) :
    (regularColourPartial FX FY X Y v c u w).w U Z =
      (hardCommonOffRootPartial FX FY X Y v).w U Z := by
  change (regularRootPartial FX FY X Y v c u w).w U Z + _ = _
  rw [regularRootPartial_eq_common_off_rows h hca hcb u w hu hw U Z hU]
  apply add_eq_left.mpr
  apply Finset.sum_eq_zero
  intro i _
  apply if_neg
  rintro ⟨heq, _⟩
  exact hU (heq ▸ regularIncidenceLeft_mem h i)

lemma regularColourPartial_eq_common_off_cols [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b)
    (u w : V) (hu : u ∈ rootNeighbours FX X v c) (hw : w ∈ rootNeighbours FY Y v c)
    (U Z : V → C) (hZ : Z ∉ regularMoveRows FY Y v a c) :
    (regularColourPartial FX FY X Y v c u w).w U Z =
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
end ZeroFreeness

end

section
set_option autoImplicit true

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

section
set_option autoImplicit true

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

def largestPiece (F : HardListInstance V C) (X : V → C) (v : V) (c : C) : Finset V :=
  offRootComponent F X v (X v) c (selectedRepresentative F X v c)

omit [Fintype C] in
lemma selectedRepresentative_mem (F : HardListInstance V C) (X : V → C) (v : V) (c : C)
    (hN : (rootNeighbours F X v c).Nonempty) :
    selectedRepresentative F X v c ∈ rootNeighbours F X v c := by
  simp only [selectedRepresentative, dif_pos hN]
  exact (Classical.choose_spec ((rootNeighbours F X v c).exists_max_image
    (fun u => (offRootComponent F X v (X v) c u).card) hN)).1

omit [Fintype C] in
lemma largestPiece_mem (F : HardListInstance V C) (X : V → C) (v : V) (c : C)
    (hN : (rootNeighbours F X v c).Nonempty) : largestPiece F X v c ∈ rootFamily F X v c :=
  mem_image.mpr ⟨_, selectedRepresentative_mem F X v c hN, rfl⟩

omit [Fintype C] in
lemma largestPiece_max (F : HardListInstance V C) (X : V → C) (v : V) (c : C)
    (hN : (rootNeighbours F X v c).Nonempty) (S : Finset V)
    (hS : S ∈ rootFamily F X v c) : S.card ≤ (largestPiece F X v c).card := by
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hS
  simp only [largestPiece, selectedRepresentative, dif_pos hN]
  exact (Classical.choose_spec ((rootNeighbours F X v c).exists_max_image
    (fun u => (offRootComponent F X v (X v) c u).card) hN)).2 u hu

def pieceRate (F : HardListInstance V C) (X : V → C) (v : V) (c : C) (S : Finset V) : ℝ :=
  if flipAllowed F S (flipConfiguration X S (X v) c) then vigodaMass S.card else 0

def rootRate (F : HardListInstance V C) (X : V → C) (v : V) (c : C) : ℝ :=
  if flipAllowed F (flipSet F.graph X v c)
    (flipConfiguration X (flipSet F.graph X v c) (X v) c)
  then vigodaMass (flipSet F.graph X v c).card else 0

def residual (F : HardListInstance V C) (X : V → C) (v : V) (c : C) (S : Finset V) : ℝ :=
  pieceRate F X v c S - if S = largestPiece F X v c then rootRate F X v c else 0

def rootCharge (F : HardListInstance V C) (X : V → C) (v : V) (c : C) : ℝ :=
  ((flipSet F.graph X v c).card - (largestPiece F X v c).card - 1 : ℝ) * rootRate F X v c

omit [Fintype V] [Fintype C] in
lemma pieceRate_nonneg (F : HardListInstance V C) (X : V → C) (v : V) (c : C) (S : Finset V) :
    0 ≤ pieceRate F X v c S := by
  unfold pieceRate
  split_ifs
  · exact vigodaMass_nonneg _
  · exact le_rfl

omit [Fintype V] [Fintype C] in
lemma pieceRate_le_profile (F : HardListInstance V C) (X : V → C) (v : V) (c : C) (S : Finset V) :
    pieceRate F X v c S ≤ vigodaMass S.card := by
  unfold pieceRate
  split_ifs
  · exact le_rfl
  · exact vigodaMass_nonneg _

omit [Fintype C] in
lemma rootRate_nonneg (F : HardListInstance V C) (X : V → C) (v : V) (c : C) :
    0 ≤ rootRate F X v c := by
  unfold rootRate
  split_ifs
  · exact vigodaMass_nonneg _
  · exact le_rfl

lemma rootRate_le_pieceRate (F : HardListInstance V C) (X : V → C) (v : V) (c : C)
    (hc : c ≠ X v) (S : Finset V) (hS : S ∈ rootFamily F X v c) :
    rootRate F X v c ≤ pieceRate F X v c S := by
  unfold rootRate
  split_ifs with hroot
  · have hp := ((root_flipAllowed_iff F X v c hc).mp hroot).2 S hS
    rw [pieceRate, if_pos hp]
    exact profile_antitone _ _ (card_pos.mpr (rootFamily_nonempty_component hS))
      (card_le_card (root_piece_subset_root hc hS))
  · exact pieceRate_nonneg F X v c S

lemma residual_nonneg (F : HardListInstance V C) (X : V → C) (v : V) (c : C)
    (hc : c ≠ X v) (S : RootPiece F X v c) : 0 ≤ residual F X v c S := by
  unfold residual
  split_ifs
  · exact sub_nonneg.mpr (rootRate_le_pieceRate F X v c hc S S.property)
  · simpa only [sub_zero] using pieceRate_nonneg F X v c S

omit [Fintype C] in
lemma residual_le_profile (F : HardListInstance V C) (X : V → C) (v : V) (c : C)
    (S : Finset V) : residual F X v c S ≤ vigodaMass S.card := by
  have hr := rootRate_nonneg F X v c
  have hp := pieceRate_le_profile F X v c S
  unfold residual
  split_ifs <;> linarith

lemma rootRate_zero_of_unavailable (F : HardListInstance V C) (X : V → C) (v : V) (c : C)
    (hc : c ∉ F.list v) : rootRate F X v c = 0 := by
  unfold rootRate
  rw [if_neg]
  intro hallowed
  apply hc
  simpa only [flipConfiguration_at_start] using hallowed v self_mem_flipSet

omit [Fintype C] in
lemma rootCharge_le_four_twenty_firsts (F : HardListInstance V C) (X : V → C) (v : V) (c : C)
    (hN : (rootNeighbours F X v c).Nonempty) : rootCharge F X v c ≤ 4 / 21 := by
  have hSpos : 1 ≤ (largestPiece F X v c).card :=
    card_pos.mpr (rootFamily_nonempty_component (largestPiece_mem F X v c hN))
  have hSposR : (1 : ℝ) ≤ (largestPiece F X v c).card := by exact_mod_cast hSpos
  unfold rootCharge rootRate
  split_ifs
  · have hp := vigodaMass_nonneg (flipSet F.graph X v c).card
    have hb := vigoda_central_bound (flipSet F.graph X v c).card
    nlinarith
  · norm_num

def offRootCharge {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b) : ℝ :=
  (∑ S : RootPiece FX X v c, (S.val.card : ℝ) * residual FX X v c S) +
  (∑ S : RootPiece FY Y v c, (S.val.card : ℝ) * residual FY Y v c S) -
  ∑ i, IncidenceMatching.atIncidence (componentOf FX X v c) (oppositeComponentOf h hca hcb)
    (fun S => residual FX X v c S) (fun S => residual FY Y v c S) i

def perColourCharge {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b) : ℝ :=
  if (rootNeighbours FX X v c).Nonempty then
    rootCharge FX X v c + rootCharge FY Y v c + offRootCharge h hca hcb
  else -(if c ∈ FX.list v then 1 else 0)

lemma offRootCharge_le_four_thirds {FX FY : HardListInstance V C} {X Y : V → C}
    {v : V} {a b c : C} (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b) :
    offRootCharge h hca hcb ≤ (4 / 3 : ℝ) * (rootNeighbours FX X v c).card := by
  exact actual_incidence_charge_le_four_thirds h hca hcb _ _
    (residual_nonneg FX X v c (by rwa [h.X_root]))
    (residual_nonneg FY Y v c (by rwa [h.Y_root]))
    (fun S => residual_le_profile FX X v c S)
    (fun S => residual_le_profile FY Y v c S)

theorem perColourCharge_le_of_three_le {FX FY : HardListInstance V C} {X Y : V → C}
    {v : V} {a b c : C} (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b)
    (hm : 3 ≤ (rootNeighbours FX X v c).card) :
    perColourCharge h hca hcb ≤ (11 / 6 : ℝ) * (rootNeighbours FX X v c).card -
      if c ∈ FX.list v then 1 else 0 := by
  have hNX : (rootNeighbours FX X v c).Nonempty := card_pos.mp (by omega)
  have hNY : (rootNeighbours FY Y v c).Nonempty := by rwa [← h.rootNeighbours_eq hca hcb]
  rw [perColourCharge, if_pos hNX]
  have hRX := rootCharge_le_four_twenty_firsts FX X v c hNX
  have hRY := rootCharge_le_four_twenty_firsts FY Y v c hNY
  have hO := offRootCharge_le_four_thirds h hca hcb
  have hnum := regular_high_multiplicity_arithmetic _ hm
  split_ifs <;> linarith

theorem perColourCharge_le_of_unavailable {FX FY : HardListInstance V C} {X Y : V → C}
    {v : V} {a b c : C} (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b)
    (hc : c ∉ FX.list v) :
    perColourCharge h hca hcb ≤ (11 / 6 : ℝ) * (rootNeighbours FX X v c).card := by
  have hcY : c ∉ FY.list v := fun hcY => hc ((h.root_list_regular_iff c hca hcb).mpr hcY)
  unfold perColourCharge
  split_ifs with hN
  · have hO := offRootCharge_le_four_thirds h hca hcb
    simp only [rootCharge, rootRate_zero_of_unavailable FX X v c hc,
      rootRate_zero_of_unavailable FY Y v c hcY, mul_zero, zero_add]
    have hm : (0 : ℝ) ≤ (rootNeighbours FX X v c).card := Nat.cast_nonneg _
    linarith
  · norm_num [hc]

omit [Fintype C] in
lemma largestPiece_single_neighbour (F : HardListInstance V C) (X : V → C)
    (v u : V) (c : C) (hN : rootNeighbours F X v c = {u}) :
    largestPiece F X v c = offRootComponent F X v (X v) c u := by
  have hm := selectedRepresentative_mem F X v c (by rw [hN]; exact singleton_nonempty _)
  have hu : selectedRepresentative F X v c = u := by simpa only [hN, mem_singleton] using hm
  simp only [largestPiece, hu]

lemma rootCharge_zero_single_neighbour (F : HardListInstance V C) (X : V → C)
    (v u : V) (c : C) (hc : c ≠ X v) (hN : rootNeighbours F X v c = {u}) :
    rootCharge F X v c = 0 := by
  unfold rootCharge
  rw [root_flipSet_card_single_neighbour F X v u c hc hN,
    largestPiece_single_neighbour F X v u c hN]
  push_cast
  ring

lemma residual_le_diff_single_neighbour (F : HardListInstance V C) (X : V → C)
    (v u : V) (c : C) (hc : c ≠ X v) (hav : c ∈ F.list v)
    (hN : rootNeighbours F X v c = {u}) (S : RootPiece F X v c) :
    residual F X v c S ≤ profileDiff S.val.card := by
  have hS : S.val = offRootComponent F X v (X v) c u := by
    have hm := S.property
    simpa only [rootFamily, hN, image_singleton, mem_singleton] using hm
  have hroot : flipAllowed F (flipSet F.graph X v c)
      (flipConfiguration X (flipSet F.graph X v c) (X v) c) ↔
      flipAllowed F S.val (flipConfiguration X S.val (X v) c) := by
    rw [root_flipAllowed_iff F X v c hc]
    simp only [hav, rootFamily, hN, image_singleton, mem_singleton, forall_eq, true_and, hS]
  have hsize : (flipSet F.graph X v c).card = S.val.card + 1 := by
    rw [root_flipSet_card_single_neighbour F X v u c hc hN, hS]
    omega
  have hlargest : S.val = largestPiece F X v c := by
    rw [largestPiece_single_neighbour F X v u c hN]
    exact hS
  unfold residual pieceRate rootRate
  rw [if_pos hlargest, hroot, hsize]
  split_ifs
  · exact le_rfl
  · simpa only [sub_self, ge_iff_le] using profileDiff_nonneg S.val.card
      (card_pos.mpr (rootFamily_nonempty_component S.property))

omit [Fintype V] [Fintype C] in
lemma incidence_count_eq_one {I A : Type*} [Fintype I] [DecidableEq A] (hcard : Fintype.card I = 1)
    (f : I → A) (i : I) : IncidenceMatching.count f (f i) = 1 := by
  have hpos := IncidenceMatching.count_pos f i
  have hle : IncidenceMatching.count f (f i) ≤ Fintype.card I :=
    card_le_card (filter_subset _ _)
  omega

theorem perColourCharge_le_of_one {FX FY : HardListInstance V C} {X Y : V → C}
    {v : V} {a b c : C} (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b)
    (hav : c ∈ FX.list v) (hm : (rootNeighbours FX X v c).card = 1) :
    perColourCharge h hca hcb ≤ 5 / 6 := by
  obtain ⟨u, hNX⟩ := card_eq_one.mp hm
  have hNY : rootNeighbours FY Y v c = {u} := by rwa [← h.rootNeighbours_eq hca hcb]
  have hcX : c ≠ X v := by rwa [h.X_root]
  have hcY : c ≠ Y v := by rwa [h.Y_root]
  have havY := (h.root_list_regular_iff c hca hcb).mp hav
  have hn : (rootNeighbours FX X v c).Nonempty := by rw [hNX]; exact singleton_nonempty _
  rw [perColourCharge, if_pos hn, rootCharge_zero_single_neighbour FX X v u c hcX hNX,
    rootCharge_zero_single_neighbour FY Y v u c hcY hNY, zero_add, zero_add]
  unfold offRootCharge
  rw [IncidenceMatching.charge_as_incidence_sum _ _
    (componentOf_surjective FX X v c) (oppositeComponentOf_surjective h hca hcb)]
  have hcardI : Fintype.card (RootIncidence FX X v c) = 1 := by simpa only [Fintype.card_coe] using hm
  have hcountA := incidence_count_eq_one hcardI (componentOf FX X v c)
  have hcountB := incidence_count_eq_one hcardI (oppositeComponentOf h hca hcb)
  calc
    _ ≤ ∑ _ : RootIncidence FX X v c, (5 / 6 : ℝ) := by
      apply sum_le_sum
      intro i _
      simp only [IncidenceMatching.atIncidence, IncidenceMatching.share,
        hcountA i, hcountB i, Nat.cast_one, div_one]
      exact one_neighbour_box _ _
        (card_pos.mpr (rootFamily_nonempty_component (componentOf FX X v c i).property))
        (card_pos.mpr (rootFamily_nonempty_component (oppositeComponentOf h hca hcb i).property))
        _ _ (residual_nonneg FX X v c hcX _)
        (residual_le_diff_single_neighbour FX X v u c hcX hav hNX _)
        (residual_nonneg FY Y v c hcY _)
        (residual_le_diff_single_neighbour FY Y v u c hcY havY hNY _)
    _ = 5 / 6 := by simp only [univ_eq_attach, sum_const, card_attach, hm, one_smul]

omit [Fintype C] in
lemma largestPiece_of_family_singleton (F : HardListInstance V C) (X : V → C)
    (v : V) (c : C) (hN : (rootNeighbours F X v c).Nonempty)
    (S : Finset V) (hF : rootFamily F X v c = {S}) : largestPiece F X v c = S := by
  simpa only [hF, mem_singleton] using largestPiece_mem F X v c hN

lemma rootCharge_zero_of_family_singleton (F : HardListInstance V C) (X : V → C)
    (v : V) (c : C) (hc : c ≠ X v) (hN : (rootNeighbours F X v c).Nonempty)
    (S : Finset V) (hF : rootFamily F X v c = {S}) : rootCharge F X v c = 0 := by
  unfold rootCharge
  rw [root_flipSet_card F X v c hc, hF, sum_singleton,
    largestPiece_of_family_singleton F X v c hN S hF]
  push_cast
  ring

lemma rootCharge_le_sixth_two_neighbours (F : HardListInstance V C) (X : V → C)
    (v u w : V) (c : C) (hc : c ≠ X v) (hN : rootNeighbours F X v c = {u, w}) :
    rootCharge F X v c ≤ 1 / 6 := by
  have hn : (rootNeighbours F X v c).Nonempty := by rw [hN]; exact insert_nonempty _ _
  let S := offRootComponent F X v (X v) c u
  let T := offRootComponent F X v (X v) c w
  have hF : rootFamily F X v c = {S, T} := by simp only [rootFamily, hN, image_insert,
      image_singleton, S, T]
  by_cases hST : S = T
  · have hF' : rootFamily F X v c = {S} := by simpa only [hST, mem_singleton,
      insert_eq_of_mem] using hF
    rw [rootCharge_zero_of_family_singleton F X v c hc hn S hF']
    norm_num
  · have hS : S ∈ rootFamily F X v c := by rw [hF]; simp only [mem_insert, mem_singleton, true_or]
    have hT : T ∈ rootFamily F X v c := by rw [hF]; simp only [mem_insert, mem_singleton, or_true]
    have hSpos := card_pos.mpr (rootFamily_nonempty_component hS)
    have hTpos := card_pos.mpr (rootFamily_nonempty_component hT)
    have hsize : (flipSet F.graph X v c).card = 1 + S.card + T.card :=
      root_flipSet_card_two_neighbours F X v u w c hc hN hST
    have hmax := largestPiece_mem F X v c hn
    rw [hF, mem_insert, mem_singleton] at hmax
    have hmin := min_size_root_bound S.card T.card hSpos hTpos
    unfold rootCharge rootRate
    split_ifs
    · rw [hsize]
      push_cast
      rcases hmax with hmax | hmax
      · have hm := largestPiece_max F X v c hn T hT
        rw [hmax] at hm ⊢
        rw [Nat.min_eq_right hm] at hmin
        linarith
      · have hm := largestPiece_max F X v c hn S hS
        rw [hmax] at hm ⊢
        rw [Nat.min_eq_left hm] at hmin
        linarith
    · norm_num

def familyResidualCost (F : HardListInstance V C) (X : V → C) (v : V) (c : C) : ℝ :=
  ∑ S : RootPiece F X v c, (S.val.card : ℝ) * residual F X v c S

omit [Fintype C] in
lemma familyResidualCost_le_two (F : HardListInstance V C) (X : V → C)
    (v u w : V) (c : C) (hN : rootNeighbours F X v c = {u, w}) :
    familyResidualCost F X v c ≤ 2 := by
  have hcard : Fintype.card (RootPiece F X v c) ≤ 2 := by
    simp only [Fintype.card_coe, rootFamily]
    have hncard : (rootNeighbours F X v c).card ≤ 2 := by
      rw [hN]
      exact (card_insert_le _ _).trans (by simp only [card_singleton, Nat.reduceAdd, Std.le_refl])
    exact card_image_le.trans hncard
  calc
    _ ≤ ∑ _ : RootPiece F X v c, (1 : ℝ) := by
      apply sum_le_sum
      intro S _
      exact (mul_le_mul_of_nonneg_left (residual_le_profile F X v c S)
        (Nat.cast_nonneg _)).trans (vigoda_branch_bound S.val.card)
    _ ≤ 2 := by
      simp only [sum_const, card_univ, nsmul_eq_mul, mul_one]
      exact_mod_cast hcard

lemma familyResidualCost_le_half_of_shared (F : HardListInstance V C) (X : V → C)
    (v u w : V) (c : C) (hc : c ≠ X v) (huw : u ≠ w)
    (hN : rootNeighbours F X v c = {u, w})
    (hST : offRootComponent F X v (X v) c u = offRootComponent F X v (X v) c w) :
    rootCharge F X v c = 0 ∧ familyResidualCost F X v c ≤ 1 / 2 := by
  let S := offRootComponent F X v (X v) c u
  have hF : rootFamily F X v c = {S} := by simp only [rootFamily, hN, image_insert, hST,
      image_singleton, mem_singleton, insert_eq_of_mem, S]
  have hn : (rootNeighbours F X v c).Nonempty := by rw [hN]; exact insert_nonempty _ _
  constructor
  · exact rootCharge_zero_of_family_singleton F X v c hc hn S hF
  · have hu : u ∈ rootNeighbours F X v c := by rw [hN]; simp only [mem_insert, mem_singleton,
      true_or]
    have hw : w ∈ rootNeighbours F X v c := by rw [hN]; simp only [mem_insert, mem_singleton,
        or_true]
    have hwS : w ∈ S := by
      change w ∈ offRootComponent F X v (X v) c u
      rw [hST]
      exact self_mem_offRootComponent F X v w (X v) c
    have hsize : 3 ≤ S.card := shared_component_card_ge_three hc.symm
      (mem_rootNeighbours.mp hu).2 (mem_rootNeighbours.mp hw).2 huw hwS
    unfold familyResidualCost
    rw [← Finset.sum_subtype (F := inferInstance) (rootFamily F X v c) (fun _ => Iff.rfl)
      (fun T : Finset V => (T.card : ℝ) * residual F X v c T),
      hF, sum_singleton]
    exact (mul_le_mul_of_nonneg_left (residual_le_profile F X v c S)
      (Nat.cast_nonneg _)).trans (profile_large_component_bound S.card hsize)

end
end ZeroFreeness.RegularColourCharge

end

section
set_option autoImplicit true

namespace ZeroFreeness
open PottsCI PottsCI.Vigoda PottsCI.FinDist
open RootComponentGeometry RegularColourCharge
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]
local instance globalRegularFunctionDecEq : DecidableEq (V → C) := Classical.decEq _

abbrev RegularColour (a b : C) := {c : C // c ≠ a ∧ c ≠ b}

def singletonRegularPartial [Nonempty V] [Nonempty C]
    (FX FY : HardListInstance V C) (X Y : V → C) (v : V) (c : C) :
    PartialCoupling (hardStep FX X) (hardStep FY Y) :=
  let RX := flipConfiguration X (flipSet FX.graph X v c) (X v) c
  let SY := flipConfiguration Y (flipSet FY.graph Y v c) (Y v) c
  (hardCommonOffRootPartial FX FY X Y v).matchPointAtMost RX SY
    ((hardStep FX X).w RX) ((hardStep FX X).nonneg RX)

def selectedRegularPartial [Nonempty V] [Nonempty C]
    (FX FY : HardListInstance V C) (X Y : V → C) (v : V) (c : C) :
    PartialCoupling (hardStep FX X) (hardStep FY Y) :=
  if (rootNeighbours FX X v c).Nonempty then
    regularColourPartial FX FY X Y v c
      (selectedRepresentative FX X v c) (selectedRepresentative FY Y v c)
  else singletonRegularPartial FX FY X Y v c

lemma selectedRegularPartial_ge_common [Nonempty V] [Nonempty C]
    (FX FY : HardListInstance V C) (X Y : V → C) (v : V) (c : C) (U Z : V → C) :
    (hardCommonOffRootPartial FX FY X Y v).w U Z ≤
      (selectedRegularPartial FX FY X Y v c).w U Z := by
  unfold selectedRegularPartial
  split_ifs
  · exact regularColourPartial_ge_common _ _ _ _ _ _ _ _ _ _
  · change _ ≤ _ + if _ then _ else _
    apply le_add_of_nonneg_right
    split_ifs
    · exact le_min ((hardStep FX X).nonneg _)
        (le_min (PartialCoupling.leftResidual_nonneg _ _) (PartialCoupling.rightResidual_nonneg _ _))
    · exact le_rfl

lemma selectedRegularPartial_eq_common_off_rows [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b)
    (U Z : V → C) (hU : U ∉ regularMoveRows FX X v b c) :
    (selectedRegularPartial FX FY X Y v c).w U Z =
      (hardCommonOffRootPartial FX FY X Y v).w U Z := by
  unfold selectedRegularPartial
  split_ifs with hN
  · have hNY : (rootNeighbours FY Y v c).Nonempty := (h.rootNeighbours_eq hca hcb) ▸ hN
    exact regularColourPartial_eq_common_off_rows h hca hcb _ _
      (selectedRepresentative_mem _ _ _ _ hN) (selectedRepresentative_mem _ _ _ _ hNY) U Z hU
  · have hne : U ≠ flipConfiguration X (flipSet FX.graph X v c) (X v) c := by
      intro heq
      exact hU ((mem_regularMoveRows FX X v b c U).mpr (Or.inl heq))
    simp only [singletonRegularPartial, PartialCoupling.matchPointAtMost, PartialCoupling.addPoint,
        hne, false_and, ↓reduceIte, add_zero]

lemma selectedRegularPartial_eq_common_off_cols [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b)
    (U Z : V → C) (hZ : Z ∉ regularMoveRows FY Y v a c) :
    (selectedRegularPartial FX FY X Y v c).w U Z =
      (hardCommonOffRootPartial FX FY X Y v).w U Z := by
  unfold selectedRegularPartial
  split_ifs with hN
  · have hNY : (rootNeighbours FY Y v c).Nonempty := (h.rootNeighbours_eq hca hcb) ▸ hN
    exact regularColourPartial_eq_common_off_cols h hca hcb _ _
      (selectedRepresentative_mem _ _ _ _ hN) (selectedRepresentative_mem _ _ _ _ hNY) U Z hZ
  · have hne : Z ≠ flipConfiguration Y (flipSet FY.graph Y v c) (Y v) c := by
      intro heq
      exact hZ ((mem_regularMoveRows FY Y v a c Z).mpr (Or.inl heq))
    simp only [singletonRegularPartial, PartialCoupling.matchPointAtMost, PartialCoupling.addPoint,
        hne, and_false, ↓reduceIte, add_zero]

def globalRegularPartial [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) :
    PartialCoupling (hardStep FX X) (hardStep FY Y) :=
  PartialCoupling.combineDisjoint (hardCommonOffRootPartial FX FY X Y v)
    (fun c : RegularColour a b => selectedRegularPartial FX FY X Y v c.val)
    (fun c : RegularColour a b => regularMoveRows FX X v b c.val)
    (fun c : RegularColour a b => regularMoveRows FY Y v a c.val)
    (fun c => selectedRegularPartial_ge_common FX FY X Y v c.val)
    (fun c => selectedRegularPartial_eq_common_off_rows h c.property.1 c.property.2)
    (fun c => selectedRegularPartial_eq_common_off_cols h c.property.1 c.property.2)
    (fun c d hcd => regularMoveRows_disjoint h c.property.1 c.property.2
      d.property.1 d.property.2 (fun heq => hcd (Subtype.ext heq)))
    (fun c d hcd => regularMoveRows_disjoint h.symm c.property.2 c.property.1
      d.property.2 d.property.1 (fun heq => hcd (Subtype.ext heq)))

end
end ZeroFreeness

end

section
set_option autoImplicit true

namespace ZeroFreeness

open PottsCI PottsCI.FinDist PottsCI.Vigoda
open RootComponentGeometry RegularColourCharge
open scoped BigOperators
attribute [local instance] Classical.propDecidable

noncomputable section

namespace PartialCoupling

variable {S T K : Type*} [Fintype S] [Fintype T]
variable {μ : FinDist S} {ν : FinDist T}

def completionCharge (κ : PartialCoupling μ ν) (d : S → T → ℝ)
    (a : S → ℝ) (b : T → ℝ) : ℝ :=
  (∑ x, μ.w x * a x) + (∑ y, ν.w y * b y) +
    κ.cost (fun x y => d x y - a x - b y)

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

theorem complete_cost_le_completionCharge (κ : PartialCoupling μ ν)
    (d : S → T → ℝ) (a : S → ℝ) (b : T → ℝ)
    (hd : ∀ x y, d x y ≤ a x + b y) :
    κ.complete.cost d ≤ κ.completionCharge d a b := by
  rw [completionCharge_eq]
  exact κ.complete_cost_le_separable d a b hd

theorem cost_eq_add_of_w_eq (κ κ' : PartialCoupling μ ν) (M : S → T → ℝ)
    (hw : ∀ x y, κ'.w x y = κ.w x y + M x y) (d : S → T → ℝ) :
    κ'.cost d = κ.cost d + ∑ x, ∑ y, M x y * d x y := by
  simp only [cost, hw, add_mul, Finset.sum_add_distrib]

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

theorem charge_matchResidualIncidences [Fintype K]
    (κ : PartialCoupling μ ν) (f : K → S) (g : K → T)
    (d : S → T → ℝ) (a : S → ℝ) (b : T → ℝ) :
    (κ.matchResidualIncidences f g).completionCharge d a b =
      κ.completionCharge d a b + ∑ i,
        IncidenceMatching.atIncidence f g κ.leftResidual κ.rightResidual i *
          (d (f i) (g i) - a (f i) - b (g i)) := by
  unfold completionCharge
  rw [cost_eq_add_of_w_eq κ (κ.matchResidualIncidences f g) _ (fun _ _ => rfl),
    IncidenceMatching.matrix_weighted_sum]
  ring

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

def hamDrift (U Z : V → C) : ℝ := ham U Z - 1

def hamDefect (X Y U Z : V → C) : ℝ := ham U Z - 1 - ham X U - ham Y Z

def hamCompletionCharge {μ ν : FinDist (V → C)} (κ : PartialCoupling μ ν)
    (X Y : V → C) : ℝ :=
  κ.completionCharge hamDrift (ham X) (ham Y)

omit [Fintype C] in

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

theorem hamDrift_le_moves {X Y : V → C} (hXY : ham X Y = 1) (U Z : V → C) :
    hamDrift U Z ≤ ham X U + ham Y Z := by
  have h1 := ham_triangle U X Z
  have h2 := ham_triangle X Y Z
  rw [ham_comm U X] at h1
  rw [hXY] at h2
  unfold hamDrift
  linarith

theorem coupling_hamDrift_cost {μ ν : FinDist (V → C)} (γ : Coupling μ ν) :
    γ.cost hamDrift = γ.cost ham - 1 := by
  unfold Coupling.cost hamDrift
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib, γ.sum_row, μ.sum_one]

theorem globalRegular_charge_eq [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) :
    hamCompletionCharge (globalRegularPartial h) X Y =
      hamCompletionCharge (hardCommonOffRootPartial FX FY X Y v) X Y +
      ∑ c : RegularColour a b,
        (hamCompletionCharge (selectedRegularPartial FX FY X Y v c.val) X Y -
          hamCompletionCharge (hardCommonOffRootPartial FX FY X Y v) X Y) := by
  apply PartialCoupling.charge_sum_increments
  intro U Z
  rfl

end Hamming

end

end ZeroFreeness

end

section
set_option autoImplicit true

namespace ZeroFreeness
open PottsCI PottsCI.Vigoda PottsCI.FinDist
open RootComponentGeometry RegularColourCharge
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]
local instance regularRatesFunctionDecEq : DecidableEq (V → C) := Classical.decEq _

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

theorem selectedRootPartial_rightResidual [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b)
    (u : V) (hu : u ∈ rootNeighbours FX X v c) :
    (regularRootPartial FX FY X Y v c
      (selectedRepresentative FX X v c) (selectedRepresentative FY Y v c)).rightResidual
      (flipConfiguration Y (flipSet FY.graph Y u a) (Y u) a) =
    residual FX X v c (offRootComponent FX X v a c u) /
      ((Fintype.card V : ℝ) * Fintype.card C) := by
  have hN : (rootNeighbours FX X v c).Nonempty := ⟨u, hu⟩
  have hNY : (rootNeighbours FY Y v c).Nonempty := (h.rootNeighbours_eq hca hcb) ▸ hN
  have huStar := selectedRepresentative_mem FX X v c hN
  have hwStar := selectedRepresentative_mem FY Y v c hNY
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
  have hstarset : offRootComponent FX X v a c (selectedRepresentative FX X v c) =
      largestPiece FX X v c := by
    simp only [largestPiece, h.X_root]
  have heq := opposite_output_eq_iff_piece_eq h hca hcb u
    (selectedRepresentative FX X v c) hu huStar
  rw [hstarset] at heq
  simp only [heq]
  rw [hardStep_opposite_pieceRate h hca hcb u hu,
    hardStep_rootRate FX X h.properX v c (by rwa [h.X_root])]
  unfold RegularColourCharge.residual
  by_cases hsame : offRootComponent FX X v a c u = largestPiece FX X v c
  · rw [if_pos hsame, if_pos hsame, sub_div]
  · rw [if_neg hsame, if_neg hsame, sub_zero, sub_zero]

theorem selectedRootPartial_leftResidual [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b)
    (u : V) (hu : u ∈ rootNeighbours FY Y v c) :
    (regularRootPartial FX FY X Y v c
      (selectedRepresentative FX X v c) (selectedRepresentative FY Y v c)).leftResidual
      (flipConfiguration X (flipSet FX.graph X u b) (X u) b) =
    residual FY Y v c (offRootComponent FY Y v b c u) /
      ((Fintype.card V : ℝ) * Fintype.card C) := by
  have hNY : (rootNeighbours FY Y v c).Nonempty := ⟨u, hu⟩
  have hN : (rootNeighbours FX X v c).Nonempty := (h.rootNeighbours_eq hca hcb).symm ▸ hNY
  have huStar := selectedRepresentative_mem FX X v c hN
  have hwStar := selectedRepresentative_mem FY Y v c hNY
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
  have hstarset : offRootComponent FY Y v b c (selectedRepresentative FY Y v c) =
      largestPiece FY Y v c := by
    simp only [largestPiece, h.Y_root]
  have heq := opposite_output_eq_iff_piece_eq h.symm hcb hca u
    (selectedRepresentative FY Y v c) hu hwStar
  rw [hstarset] at heq
  simp only [heq]
  rw [hardStep_opposite_pieceRate h.symm hcb hca u hu,
    hardStep_rootRate FY Y h.properY v c (by rwa [h.Y_root])]
  unfold RegularColourCharge.residual
  by_cases hsame : offRootComponent FY Y v b c u = largestPiece FY Y v c
  · rw [if_pos hsame, if_pos hsame, sub_div]
  · rw [if_neg hsame, if_neg hsame, sub_zero, sub_zero]

end
end ZeroFreeness

end

section
set_option autoImplicit true

namespace ZeroFreeness
open PottsCI PottsCI.Vigoda PottsCI.FinDist
open RootComponentGeometry RegularColourCharge
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]
local instance incidenceRatesFunctionDecEq : DecidableEq (V → C) := Classical.decEq _

lemma regularIncidenceRight_count
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b)
    (i : RootIncidence FX X v c) :
    IncidenceMatching.count (regularIncidenceRight FX FY X Y v c)
      (regularIncidenceRight FX FY X Y v c i) =
    IncidenceMatching.count (componentOf FX X v c) (componentOf FX X v c i) := by
  unfold IncidenceMatching.count
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have heq := opposite_output_eq_iff_piece_eq h hca hcb j.val i.val j.property i.property
  simpa only [regularIncidenceRight, h.X_root, componentOf, Subtype.mk.injEq] using heq

lemma regularIncidenceLeft_count
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b)
    (i : RootIncidence FX X v c) :
    IncidenceMatching.count (regularIncidenceLeft FX X Y v c)
      (regularIncidenceLeft FX X Y v c i) =
    IncidenceMatching.count (oppositeComponentOf h hca hcb) (oppositeComponentOf h hca hcb i) := by
  unfold IncidenceMatching.count
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hj : j.val ∈ rootNeighbours FY Y v c := (h.rootNeighbours_eq hca hcb) ▸ j.property
  have hi : i.val ∈ rootNeighbours FY Y v c := (h.rootNeighbours_eq hca hcb) ▸ i.property
  have heq := opposite_output_eq_iff_piece_eq h.symm hcb hca j.val i.val hj hi
  simpa only [regularIncidenceLeft, h.Y_root, oppositeComponentOf, componentOf, rootIncidenceEquiv,
      Equiv.subtypeEquivRight_apply_coe, Subtype.mk.injEq] using heq

abbrev selectedRootPlan [Nonempty V] [Nonempty C]
    (FX FY : HardListInstance V C) (X Y : V → C) (v : V) (c : C) :=
  regularRootPartial FX FY X Y v c
    (selectedRepresentative FX X v c) (selectedRepresentative FY Y v c)

lemma regularIncidenceRight_residual [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b)
    (i : RootIncidence FX X v c) :
    (selectedRootPlan FX FY X Y v c).rightResidual (regularIncidenceRight FX FY X Y v c i) =
      RegularColourCharge.residual FX X v c (componentOf FX X v c i).val /
        ((Fintype.card V : ℝ) * Fintype.card C) := by
  have hr := selectedRootPartial_rightResidual h hca hcb i.val i.property
  simpa only [regularIncidenceRight, componentOf, h.X_root] using hr

lemma regularIncidenceLeft_residual [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b)
    (i : RootIncidence FX X v c) :
    (selectedRootPlan FX FY X Y v c).leftResidual (regularIncidenceLeft FX X Y v c i) =
      RegularColourCharge.residual FY Y v c (oppositeComponentOf h hca hcb i).val /
        ((Fintype.card V : ℝ) * Fintype.card C) := by
  have hi : i.val ∈ rootNeighbours FY Y v c := (h.rootNeighbours_eq hca hcb) ▸ i.property
  have hr := selectedRootPartial_leftResidual h hca hcb i.val hi
  simpa only [regularIncidenceLeft, oppositeComponentOf, rootIncidenceEquiv,
    componentOf, Equiv.subtypeEquivRight_apply_coe, h.Y_root] using hr

lemma regularIncidenceRight_share [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b)
    (i : RootIncidence FX X v c) :
    IncidenceMatching.share (regularIncidenceRight FX FY X Y v c)
      (selectedRootPlan FX FY X Y v c).rightResidual i =
    IncidenceMatching.share (componentOf FX X v c)
      (fun S => RegularColourCharge.residual FX X v c S.val) i /
        ((Fintype.card V : ℝ) * Fintype.card C) := by
  unfold IncidenceMatching.share
  rw [regularIncidenceRight_residual h hca hcb i, regularIncidenceRight_count h hca hcb i]
  simp only [div_eq_mul_inv]
  ring

lemma regularIncidenceLeft_share [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b)
    (i : RootIncidence FX X v c) :
    IncidenceMatching.share (regularIncidenceLeft FX X Y v c)
      (selectedRootPlan FX FY X Y v c).leftResidual i =
    IncidenceMatching.share (oppositeComponentOf h hca hcb)
      (fun S => RegularColourCharge.residual FY Y v c S.val) i /
        ((Fintype.card V : ℝ) * Fintype.card C) := by
  unfold IncidenceMatching.share
  rw [regularIncidenceLeft_residual h hca hcb i, regularIncidenceLeft_count h hca hcb i]
  simp only [div_eq_mul_inv]
  ring

theorem regularIncidence_atIncidence [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b)
    (i : RootIncidence FX X v c) :
    IncidenceMatching.atIncidence
      (regularIncidenceLeft FX X Y v c) (regularIncidenceRight FX FY X Y v c)
      (selectedRootPlan FX FY X Y v c).leftResidual
      (selectedRootPlan FX FY X Y v c).rightResidual i =
    IncidenceMatching.atIncidence (componentOf FX X v c) (oppositeComponentOf h hca hcb)
      (fun S => RegularColourCharge.residual FX X v c S.val)
      (fun S => RegularColourCharge.residual FY Y v c S.val) i /
        ((Fintype.card V : ℝ) * Fintype.card C) := by
  unfold IncidenceMatching.atIncidence
  rw [regularIncidenceLeft_share h hca hcb i, regularIncidenceRight_share h hca hcb i,
    min_div_div_right (by positivity), min_comm]

end
end ZeroFreeness

end

section
set_option autoImplicit true

namespace ZeroFreeness
open PottsCI PottsCI.Vigoda PottsCI.FinDist
open RootComponentGeometry RegularColourCharge
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]
local instance pieceSumsFunctionDecEq : DecidableEq (V → C) := Classical.decEq _

lemma sum_weighted_share_image {J S : Type*} [Fintype J] [Fintype S]
    (f : J → S) (r a : S → ℝ) :
    (∑ i, a (f i) * IncidenceMatching.share f r i) =
      ∑ s ∈ Finset.univ.image f, a s * r s := by
  have hterm (i : J) : a (f i) * IncidenceMatching.share f r i =
      ∑ s ∈ Finset.univ.image f,
        if f i = s then a s * IncidenceMatching.share f r i else 0 := by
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
      (if f i = s then a s * IncidenceMatching.share f r i else 0) =
      a s * (if f i = s then IncidenceMatching.share f r i else 0) := by
    split_ifs <;> simp only [mul_zero]
  simp_rw [hfactor]
  rw [← Finset.mul_sum, IncidenceMatching.sum_share_fibre]
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hs
  have hn : (IncidenceMatching.count f s : ℝ) ≠ 0 := by
    rw [← hi]
    exact_mod_cast (IncidenceMatching.count_pos f i).ne'
  field_simp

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

theorem regularIncidenceRight_weightedResidual_sum [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b) :
    (∑ Z ∈ Finset.univ.image (regularIncidenceRight FX FY X Y v c),
      ham Y Z * (selectedRootPlan FX FY X Y v c).rightResidual Z) =
    (∑ S : RootPiece FX X v c, (S.val.card : ℝ) * RegularColourCharge.residual FX X v c S.val) /
      ((Fintype.card V : ℝ) * Fintype.card C) := by
  rw [← sum_weighted_share_image]
  simp_rw [regularIncidenceRight_ham h hca hcb, regularIncidenceRight_share h hca hcb,
    ← mul_div_assoc]
  rw [← Finset.sum_div]
  congr 1
  exact IncidenceMatching.sum_weighted_share (componentOf FX X v c)
    (componentOf_surjective FX X v c) (fun S => RegularColourCharge.residual FX X v c S.val)
    (fun S => (S.val.card : ℝ))

theorem regularIncidenceLeft_weightedResidual_sum [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b) :
    (∑ U ∈ Finset.univ.image (regularIncidenceLeft FX X Y v c),
      ham X U * (selectedRootPlan FX FY X Y v c).leftResidual U) =
    (∑ S : RootPiece FY Y v c, (S.val.card : ℝ) * RegularColourCharge.residual FY Y v c S.val) /
      ((Fintype.card V : ℝ) * Fintype.card C) := by
  rw [← sum_weighted_share_image]
  simp_rw [regularIncidenceLeft_ham h hca hcb, regularIncidenceLeft_share h hca hcb,
    ← mul_div_assoc]
  rw [← Finset.sum_div]
  congr 1
  exact IncidenceMatching.sum_weighted_share (oppositeComponentOf h hca hcb)
    (oppositeComponentOf_surjective h hca hcb) (fun S => RegularColourCharge.residual FY Y v c S.val)
    (fun S => (S.val.card : ℝ))

end
end ZeroFreeness

end

section
set_option autoImplicit true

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

theorem singletonRegularPartial_full [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b)
    (hN : rootNeighbours FX X v c = ∅) (U Z : V → C) :
    let RX := flipConfiguration X (flipSet FX.graph X v c) (X v) c
    let SY := flipConfiguration Y (flipSet FY.graph Y v c) (Y v) c
    (selectedRegularPartial FX FY X Y v c).w U Z =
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
end ZeroFreeness

end

section
set_option autoImplicit true

namespace ZeroFreeness
open PottsCI PottsCI.Vigoda
attribute [local instance] Classical.propDecidable
noncomputable section
variable {V C : Type*} [Fintype V] [Fintype C] [Nonempty V] [Nonempty C]
local instance baselineDataConfigDecEq : DecidableEq (V → C) := Classical.decEq _

def regularBaseline (FX FY : HardListInstance V C) (X Y : V → C) (v : V) (c : C) : ℝ :=
  (∑ U ∈ regularMoveRows FX X v (Y v) c,
    (hardCommonOffRootPartial FX FY X Y v).leftResidual U * ham X U) +
  ∑ Z ∈ regularMoveRows FY Y v (X v) c,
    (hardCommonOffRootPartial FX FY X Y v).rightResidual Z * ham Y Z

end
end ZeroFreeness

end

section
set_option autoImplicit true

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

theorem regularColour_incidence_charge_le [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b) :
    hamCompletionCharge (regularColourPartial FX FY X Y v c
      (selectedRepresentative FX X v c) (selectedRepresentative FY Y v c)) X Y ≤
    hamCompletionCharge (selectedRootPlan FX FY X Y v c) X Y -
      (∑ i, IncidenceMatching.atIncidence (componentOf FX X v c) (oppositeComponentOf h hca hcb)
        (fun S => residual FX X v c S.val) (fun S => residual FY Y v c S.val) i) /
        ((Fintype.card V : ℝ) * Fintype.card C) := by
  have hcharge := PartialCoupling.charge_matchResidualIncidences
    (selectedRootPlan FX FY X Y v c) (regularIncidenceLeft FX X Y v c)
    (regularIncidenceRight FX FY X Y v c) hamDrift (ham X) (ham Y)
  change hamCompletionCharge ((selectedRootPlan FX FY X Y v c).matchResidualIncidences
    (regularIncidenceLeft FX X Y v c) (regularIncidenceRight FX FY X Y v c)) X Y ≤ _
  unfold hamCompletionCharge
  rw [hcharge]
  have hsum : (∑ i, IncidenceMatching.atIncidence
      (regularIncidenceLeft FX X Y v c) (regularIncidenceRight FX FY X Y v c)
      (selectedRootPlan FX FY X Y v c).leftResidual (selectedRootPlan FX FY X Y v c).rightResidual i *
      hamDefect X Y (regularIncidenceLeft FX X Y v c i) (regularIncidenceRight FX FY X Y v c i)) ≤
    - (∑ i, IncidenceMatching.atIncidence
      (regularIncidenceLeft FX X Y v c) (regularIncidenceRight FX FY X Y v c)
      (selectedRootPlan FX FY X Y v c).leftResidual (selectedRootPlan FX FY X Y v c).rightResidual i) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro i _
    have hn := IncidenceMatching.atIncidence_nonneg
      (regularIncidenceLeft FX X Y v c) (regularIncidenceRight FX FY X Y v c)
      (selectedRootPlan FX FY X Y v c).leftResidual (selectedRootPlan FX FY X Y v c).rightResidual
      (PartialCoupling.leftResidual_nonneg _) (PartialCoupling.rightResidual_nonneg _) i
    simpa only [mul_neg_one] using mul_le_mul_of_nonneg_left
      (regularIncidence_defect_le h hca hcb i) hn
  simp_rw [regularIncidence_atIncidence h hca hcb] at hsum
  rw [← Finset.sum_div] at hsum
  change _ + (∑ i, _ * hamDefect X Y _ _) ≤ _
  simp_rw [regularIncidence_atIncidence h hca hcb]
  linarith

theorem selectedRootPlan_cost [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b)
    (hN : (rootNeighbours FX X v c).Nonempty) :
    (selectedRootPlan FX FY X Y v c).cost hamDrift =
      (rootCharge FX X v c + rootCharge FY Y v c) /
        ((Fintype.card V : ℝ) * Fintype.card C) := by
  have hNY : (rootNeighbours FY Y v c).Nonempty := (h.rootNeighbours_eq hca hcb) ▸ hN
  have hu := selectedRepresentative_mem FX X v c hN
  have hw := selectedRepresentative_mem FY Y v c hNY
  have hcost := PartialCoupling.cost_eq_add_of_w_eq
    (hardCommonOffRootPartial FX FY X Y v) (selectedRootPlan FX FY X Y v c)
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
  simp only [rootCharge, largestPiece, h.X_root, h.Y_root]
  ring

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

lemma selectedRootPlan_root_leftResidual [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b)
    (hN : (rootNeighbours FX X v c).Nonempty) :
    (selectedRootPlan FX FY X Y v c).leftResidual
      (flipConfiguration X (flipSet FX.graph X v c) (X v) c) = 0 := by
  have hNY : (rootNeighbours FY Y v c).Nonempty := (h.rootNeighbours_eq hca hcb) ▸ hN
  have hu := selectedRepresentative_mem FX X v c hN
  have hw := selectedRepresentative_mem FY Y v c hNY
  have hne : flipConfiguration X (flipSet FX.graph X v c) (X v) c ≠
      flipConfiguration X (flipSet FX.graph X (selectedRepresentative FY Y v c) b)
        (X (selectedRepresentative FY Y v c)) b := by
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
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b)
    (hN : (rootNeighbours FX X v c).Nonempty) :
    (selectedRootPlan FX FY X Y v c).rightResidual
      (flipConfiguration Y (flipSet FY.graph Y v c) (Y v) c) = 0 := by
  have hNY : (rootNeighbours FY Y v c).Nonempty := (h.rootNeighbours_eq hca hcb) ▸ hN
  have hu := selectedRepresentative_mem FX X v c hN
  have hw := selectedRepresentative_mem FY Y v c hNY
  have hne : flipConfiguration Y (flipSet FY.graph Y v c) (Y v) c ≠
      flipConfiguration Y (flipSet FY.graph Y (selectedRepresentative FX X v c) a)
        (Y (selectedRepresentative FX X v c)) a := by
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
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b)
    (hN : (rootNeighbours FX X v c).Nonempty) :
    (∑ U ∈ regularMoveRows FX X v b c,
      (selectedRootPlan FX FY X Y v c).leftResidual U * ham X U) =
    (∑ S : RootPiece FY Y v c, (S.val.card : ℝ) * residual FY Y v c S.val) /
      ((Fintype.card V : ℝ) * Fintype.card C) := by
  rw [regularMoveRows_eq_incidenceLeft h]
  have hz := selectedRootPlan_root_leftResidual h hca hcb hN
  by_cases hm : flipConfiguration X (flipSet FX.graph X v c) (X v) c ∈
      Finset.univ.image (regularIncidenceLeft FX X Y v c)
  · rw [Finset.insert_eq_of_mem hm]
    simpa only [mul_comm] using regularIncidenceLeft_weightedResidual_sum h hca hcb
  · rw [Finset.sum_insert hm, hz, zero_mul, zero_add]
    simpa only [mul_comm] using regularIncidenceLeft_weightedResidual_sum h hca hcb

theorem selectedRootPlan_cols_sum [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b)
    (hN : (rootNeighbours FX X v c).Nonempty) :
    (∑ Z ∈ regularMoveRows FY Y v a c,
      (selectedRootPlan FX FY X Y v c).rightResidual Z * ham Y Z) =
    (∑ S : RootPiece FX X v c, (S.val.card : ℝ) * residual FX X v c S.val) /
      ((Fintype.card V : ℝ) * Fintype.card C) := by
  rw [regularMoveRows_eq_incidenceRight h hca hcb]
  have hz := selectedRootPlan_root_rightResidual h hca hcb hN
  by_cases hm : flipConfiguration Y (flipSet FY.graph Y v c) (Y v) c ∈
      Finset.univ.image (regularIncidenceRight FX FY X Y v c)
  · rw [Finset.insert_eq_of_mem hm]
    simpa only [mul_comm] using regularIncidenceRight_weightedResidual_sum h hca hcb
  · rw [Finset.sum_insert hm, hz, zero_mul, zero_add]
    simpa only [mul_comm] using regularIncidenceRight_weightedResidual_sum h hca hcb

theorem selectedRootPlan_local_charge [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b)
    (hN : (rootNeighbours FX X v c).Nonempty) :
    hamCompletionCharge (selectedRootPlan FX FY X Y v c) X Y -
      hamCompletionCharge (hardCommonOffRootPartial FX FY X Y v) X Y +
      ((∑ U ∈ regularMoveRows FX X v b c,
        (hardCommonOffRootPartial FX FY X Y v).leftResidual U * ham X U) +
      ∑ Z ∈ regularMoveRows FY Y v a c,
        (hardCommonOffRootPartial FX FY X Y v).rightResidual Z * ham Y Z) =
      (rootCharge FX X v c + rootCharge FY Y v c +
        (∑ S : RootPiece FX X v c, (S.val.card : ℝ) * residual FX X v c S.val) +
        ∑ S : RootPiece FY Y v c, (S.val.card : ℝ) * residual FY Y v c S.val) /
        ((Fintype.card V : ℝ) * Fintype.card C) := by
  have hNY : (rootNeighbours FY Y v c).Nonempty := (h.rootNeighbours_eq hca hcb) ▸ hN
  have hu := selectedRepresentative_mem FX X v c hN
  have hw := selectedRepresentative_mem FY Y v c hNY
  have heq := PartialCoupling.charge_localize
    (hardCommonOffRootPartial FX FY X Y v) (selectedRootPlan FX FY X Y v c)
    (regularMoveRows FX X v b c) (regularMoveRows FY Y v a c) hamDrift (ham X) (ham Y)
    (fun U hU => by
      unfold PartialCoupling.leftResidual
      simp_rw [regularRootPartial_eq_common_off_rows h hca hcb _ _ hu hw U _ hU])
    (fun Z hZ => by
      unfold PartialCoupling.rightResidual
      simp_rw [regularRootPartial_eq_common_off_cols h hca hcb _ _ hu hw _ Z hZ])
  unfold hamCompletionCharge
  rw [heq, hardCommon_cost_hamDrift h, sub_zero, selectedRootPlan_cost h hca hcb hN,
    selectedRootPlan_rows_sum h hca hcb hN, selectedRootPlan_cols_sum h hca hcb hN]
  ring

theorem regularColour_local_charge_le [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b)
    (hN : (rootNeighbours FX X v c).Nonempty) :
    hamCompletionCharge (selectedRegularPartial FX FY X Y v c) X Y -
      hamCompletionCharge (hardCommonOffRootPartial FX FY X Y v) X Y +
      ((∑ U ∈ regularMoveRows FX X v b c,
        (hardCommonOffRootPartial FX FY X Y v).leftResidual U * ham X U) +
      ∑ Z ∈ regularMoveRows FY Y v a c,
        (hardCommonOffRootPartial FX FY X Y v).rightResidual Z * ham Y Z) ≤
      perColourCharge h hca hcb / ((Fintype.card V : ℝ) * Fintype.card C) := by
  have hb := selectedRootPlan_local_charge h hca hcb hN
  have hs := regularColour_incidence_charge_le h hca hcb
  rw [selectedRegularPartial, if_pos hN]
  simp only [perColourCharge, if_pos hN, offRootCharge, add_div, sub_div]
  simp only [add_div] at hb
  linarith

theorem singletonColour_local_charge [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b)
    (hN : rootNeighbours FX X v c = ∅) :
    hamCompletionCharge (selectedRegularPartial FX FY X Y v c) X Y -
      hamCompletionCharge (hardCommonOffRootPartial FX FY X Y v) X Y +
      ((∑ U ∈ regularMoveRows FX X v b c,
        (hardCommonOffRootPartial FX FY X Y v).leftResidual U * ham X U) +
      ∑ Z ∈ regularMoveRows FY Y v a c,
        (hardCommonOffRootPartial FX FY X Y v).rightResidual Z * ham Y Z) =
      perColourCharge h hca hcb / ((Fintype.card V : ℝ) * Fintype.card C) := by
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
    (hardCommonOffRootPartial FX FY X Y v) (selectedRegularPartial FX FY X Y v c)
    _ _ _ (singletonRegularPartial_full h hca hcb hN) hamDrift (ham X) (ham Y)
  rw [hd, hL, hR] at hc
  have hm := singleton_regular_mass h hca hcb hN
  simp only [regularMoveRows, hN, hNY, Finset.image_empty, Finset.insert_empty,
    Finset.sum_singleton, regular_root_common_leftResidual h hca,
    regular_root_common_rightResidual h hcb, hL, hR, hm.1, hm.2, mul_one]
  unfold hamCompletionCharge
  rw [hc]
  simp only [perColourCharge, hN, Finset.not_nonempty_empty, if_false, neg_div]
  ring

theorem selectedRegular_local_charge_le [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b) :
    hamCompletionCharge (selectedRegularPartial FX FY X Y v c) X Y -
      hamCompletionCharge (hardCommonOffRootPartial FX FY X Y v) X Y +
      ((∑ U ∈ regularMoveRows FX X v b c,
        (hardCommonOffRootPartial FX FY X Y v).leftResidual U * ham X U) +
      ∑ Z ∈ regularMoveRows FY Y v a c,
        (hardCommonOffRootPartial FX FY X Y v).rightResidual Z * ham Y Z) ≤
      perColourCharge h hca hcb / ((Fintype.card V : ℝ) * Fintype.card C) := by
  by_cases hN : (rootNeighbours FX X v c).Nonempty
  · exact regularColour_local_charge_le h hca hcb hN
  · exact (singletonColour_local_charge h hca hcb (Finset.not_nonempty_iff_eq_empty.mp hN)).le

theorem selectedRegular_charge_baseline_le [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b) :
    hamCompletionCharge (selectedRegularPartial FX FY X Y v c) X Y -
      hamCompletionCharge (hardCommonOffRootPartial FX FY X Y v) X Y +
      regularBaseline FX FY X Y v c ≤
      perColourCharge h hca hcb / ((Fintype.card V : ℝ) * Fintype.card C) := by
  simpa only [regularBaseline, h.X_root, h.Y_root] using
    selectedRegular_local_charge_le h hca hcb

end
end ZeroFreeness

end

section
set_option autoImplicit true

namespace ZeroFreeness
open PottsCI PottsCI.Vigoda RootComponentGeometry
attribute [local instance] Classical.propDecidable
noncomputable section
variable {V C : Type*} [Fintype V] [Fintype C]

theorem hardStep_positive_move [Nonempty V] [Nonempty C]
    (F : HardListInstance V C) (X U : V → C) (hU : U ≠ X)
    (hp : 0 < (hardStep F X).w U) :
    ∃ u c, c ≠ X u ∧
      flipAllowed F (flipSet F.graph X u c)
        (flipConfiguration X (flipSet F.graph X u c) (X u) c) ∧
      U = flipConfiguration X (flipSet F.graph X u c) (X u) c := by
  rw [hardStep_w] at hp
  have hex : ∃ p ∈ (Finset.univ : Finset (V × C)),
      0 < (Fintype.card (V × C) : ℝ)⁻¹ *
        (proposalDistribution F X p.1 p.2).w U := by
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

theorem common_component_sets
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) (u : V) (c : C)
    (hvX : v ∉ flipSet FX.graph X u c) (hvY : v ∉ flipSet FY.graph Y u c) :
    flipSet FX.graph X u c = flipSet FY.graph Y u c := by
  have hu : u ≠ v := fun heq => hvX (heq ▸ self_mem_flipSet)
  rw [flipSet_eq_offRootComponent_of_not_mem FX X v u c hvX,
    flipSet_eq_offRootComponent_of_not_mem FY Y v u c hvY,
    h.offRootComponent_eq, h.agree_off_root u hu]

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

lemma offRootComponent_swap_colours (F : HardListInstance V C) (X : V → C)
    (v u : V) (a b : C) :
    offRootComponent F X v a b u = offRootComponent F X v b a u := by
  have hr : offRootAlternatingAdj F X v a b = offRootAlternatingAdj F X v b a := by
    funext w z
    apply propext
    simp only [offRootAlternatingAdj, alternatingAdj_comm_colours (c₁ := a) (c₂ := b)]
  simp only [offRootComponent, hr]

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
end ZeroFreeness

end

section
set_option autoImplicit true

namespace ZeroFreeness
open PottsCI PottsCI.Vigoda PottsCI.FinDist RootComponentGeometry
attribute [local instance] Classical.propDecidable
noncomputable section
variable {V C : Type*} [Fintype V] [Fintype C]
local instance hardRootColoursColouringDecEq : DecidableEq (V → C) := Classical.decEq _

lemma hardStep_move_mass_le_inv_nq [Nonempty V] [Nonempty C]
    (F : HardListInstance V C) (X : V → C) (hX : F.IsProper X)
    (u : V) (c : C) (hc : c ≠ X u) :
    (hardStep F X).w (flipConfiguration X (flipSet F.graph X u c) (X u) c) ≤
      1 / ((Fintype.card V : ℝ) * Fintype.card C) := by
  by_cases ha : flipAllowed F (flipSet F.graph X u c)
      (flipConfiguration X (flipSet F.graph X u c) (X u) c)
  · rw [hardStep_component_mass F X u c hc ha]
    exact div_le_div_of_nonneg_right (vigodaMass_le_one _) (by positivity)
  · rw [hardStep_blocked_component_mass F X hX u c ha]
    positivity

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
    apply VigodaArithmetic.profile_antitone _ _ flipSet_card_pos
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

def rootColourCanPair (FX FY : HardListInstance V C) (X Y : V → C) (v : V) : Prop :=
  ∃ u, rootNeighbours FY Y v (X v) = {u} ∧ v ∉ flipSet FX.graph X u (Y v)

def rootColourPartner (FX FY : HardListInstance V C) (X Y : V → C) (v : V) : V → C :=
  if hp : rootColourCanPair FX FY X Y v then
    let u := hp.choose
    flipConfiguration X (flipSet FX.graph X u (Y v)) (X u) (Y v)
  else X

def rootColourPartial [Nonempty V] [Nonempty C]
    (FX FY : HardListInstance V C) (X Y : V → C) (v : V) :
    PartialCoupling (hardStep FX X) (hardStep FY Y) :=
  let SY := flipConfiguration Y (flipSet FY.graph Y v (X v)) (Y v) (X v)
  (hardCommonOffRootPartial FX FY X Y v).matchPointAtMost
    (rootColourPartner FX FY X Y v) SY ((hardStep FY Y).w SY) ((hardStep FY Y).nonneg SY)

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

section
set_option autoImplicit true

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

lemma globalRegularPartial_ge_common [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) (U Z : V → C) :
    (hardCommonOffRootPartial FX FY X Y v).w U Z ≤ (globalRegularPartial h).w U Z := by
  change _ ≤ _ + ∑ c : RegularColour a b, _
  apply le_add_of_nonneg_right
  exact Finset.sum_nonneg fun c _ => sub_nonneg.mpr (selectedRegularPartial_ge_common FX FY X Y v c U Z)

lemma globalRegularPartial_eq_common_off_allRows [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) (U Z : V → C)
    (hU : U ∉ allRegularRows FX X v a b) :
    (globalRegularPartial h).w U Z = (hardCommonOffRootPartial FX FY X Y v).w U Z := by
  have hz (c : RegularColour a b) : (selectedRegularPartial FX FY X Y v c).w U Z =
      (hardCommonOffRootPartial FX FY X Y v).w U Z :=
    selectedRegularPartial_eq_common_off_rows h c.property.1 c.property.2 U Z
      (fun hm => hU (Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, hm⟩))
  change _ + (∑ c : RegularColour a b, _) = _
  simp only [hz, sub_self, Finset.sum_const_zero, add_zero]

lemma globalRegularPartial_eq_common_off_allCols [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) (U Z : V → C)
    (hZ : Z ∉ allRegularRows FY Y v b a) :
    (globalRegularPartial h).w U Z = (hardCommonOffRootPartial FX FY X Y v).w U Z := by
  have hz (c : RegularColour a b) : (selectedRegularPartial FX FY X Y v c).w U Z =
      (hardCommonOffRootPartial FX FY X Y v).w U Z :=
    selectedRegularPartial_eq_common_off_cols h c.property.1 c.property.2 U Z
      (fun hm => hZ (Finset.mem_biUnion.mpr
        ⟨⟨c.val, c.property.2, c.property.1⟩, Finset.mem_univ _, hm⟩))
  change _ + (∑ c : RegularColour a b, _) = _
  simp only [hz, sub_self, Finset.sum_const_zero, add_zero]

def fullColourPlans [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) : Fin 3 → PartialCoupling (hardStep FX X) (hardStep FY Y) :=
  ![globalRegularPartial h, rootColourPartial FX FY X Y v, reverseRootColourPartial FX FY X Y v]

def fullColourRows {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (_h : RootLocalPair FX FY X Y v a b) : Fin 3 → Finset (V → C) :=
  ![allRegularRows FX X v a b, {rootColourPartner FX FY X Y v},
    {flipConfiguration X (flipSet FX.graph X v (Y v)) (X v) (Y v)}]

def fullColourCols {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (_h : RootLocalPair FX FY X Y v a b) : Fin 3 → Finset (V → C) :=
  ![allRegularRows FY Y v b a,
    {flipConfiguration Y (flipSet FY.graph Y v (X v)) (Y v) (X v)}, {rootColourPartner FY FX Y X v}]

lemma fullColourPlans_ge_common [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) (k : Fin 3) (U Z : V → C) :
    (hardCommonOffRootPartial FX FY X Y v).w U Z ≤ (fullColourPlans h k).w U Z := by
  fin_cases k
  · exact globalRegularPartial_ge_common h U Z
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
    (h : RootLocalPair FX FY X Y v a b) (k : Fin 3) (U Z : V → C)
    (hU : U ∉ fullColourRows h k) :
    (fullColourPlans h k).w U Z = (hardCommonOffRootPartial FX FY X Y v).w U Z := by
  fin_cases k
  · exact globalRegularPartial_eq_common_off_allRows h U Z hU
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
    (h : RootLocalPair FX FY X Y v a b) (k : Fin 3) (U Z : V → C)
    (hZ : Z ∉ fullColourCols h k) :
    (fullColourPlans h k).w U Z = (hardCommonOffRootPartial FX FY X Y v).w U Z := by
  fin_cases k
  · exact globalRegularPartial_eq_common_off_allCols h U Z hZ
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

def fullHardPartial [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) : PartialCoupling (hardStep FX X) (hardStep FY Y) :=
  PartialCoupling.combineDisjoint (hardCommonOffRootPartial FX FY X Y v)
    (fullColourPlans h) (fullColourRows h) (fullColourCols h)
    (fullColourPlans_ge_common h) (fullColourPlans_eq_common_off_rows h)
    (fullColourPlans_eq_common_off_cols h) (fullColourRows_disjoint h) (fullColourCols_disjoint h)

def fullHardCoupling [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) : Coupling (hardStep FX X) (hardStep FY Y) :=
  (fullHardPartial h).complete

theorem fullHardPartial_w [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) (U Z : V → C) :
    (fullHardPartial h).w U Z = (globalRegularPartial h).w U Z +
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

end
end ZeroFreeness

end

section
set_option autoImplicit true

namespace ZeroFreeness
open PottsCI PottsCI.Vigoda PottsCI.FinDist RootComponentGeometry
attribute [local instance] Classical.propDecidable
noncomputable section
variable {V C : Type*} [Fintype V] [Fintype C] [Nonempty V] [Nonempty C]
local instance rootColourChargeColouringDecEq : DecidableEq (V → C) := Classical.decEq _

def scaledMoveMass (F : HardListInstance V C) (X : V → C) (u : V) (c : C) : ℝ :=
  ((Fintype.card V : ℝ) * Fintype.card C) *
    (hardStep F X).w (flipConfiguration X (flipSet F.graph X u c) (X u) c)

lemma scaledMoveMass_of_allowed (F : HardListInstance V C) (X : V → C)
    (u : V) (c : C) (hc : c ≠ X u)
    (ha : flipAllowed F (flipSet F.graph X u c)
      (flipConfiguration X (flipSet F.graph X u c) (X u) c)) :
    scaledMoveMass F X u c = vigodaMass (flipSet F.graph X u c).card := by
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
    exact vigoda_branch_bound _
  · rw [scaledMoveMass_of_blocked F X hX u c ha]
    norm_num

lemma root_colour_holding_charge_le
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) :
    (ham X (flipConfiguration Y (flipSet FY.graph Y v a) (Y v) a) - 1) *
      scaledMoveMass FY Y v a ≤ 4 / 21 := by
  rw [root_colour_holding_ham h]
  by_cases ha : flipAllowed FY (flipSet FY.graph Y v a)
      (flipConfiguration Y (flipSet FY.graph Y v a) (Y v) a)
  · rw [scaledMoveMass_of_allowed FY Y v a
      (by simpa only [h.Y_root] using h.colours_ne) ha]
    exact vigoda_central_bound _
  · rw [scaledMoveMass_of_blocked FY Y h.properY v a ha]
    norm_num

theorem root_colour_single_charge_le
    {FX FY : HardListInstance V C} {X Y : V → C} {v u : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b)
    (hn : rootNeighbours FY Y v a = {u}) (hv : v ∉ flipSet FX.graph X u b)
    (hl : a ∈ FY.list v) :
    ((flipSet FX.graph X u b).card : ℝ) * scaledMoveMass FX X u b -
      (((flipSet FX.graph X u b).card : ℝ) + 1) * scaledMoveMass FY Y v a ≤ 8 / 21 := by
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
      VigodaArithmetic.root_colour_one_neighbour_bound (flipSet FX.graph X u b).card
  · have hb : ¬ flipAllowed FY (flipSet FY.graph Y v a)
        (flipConfiguration Y (flipSet FY.graph Y v a) (Y v) a) :=
      fun hh => ha ((root_colour_single_allowed_iff h hn hv).mp hh).2
    rw [scaledMoveMass_of_blocked FX X h.properX u b ha,
      scaledMoveMass_of_blocked FY Y h.properY v a hb]
    norm_num

def rootColourOffRows (FX FY : HardListInstance V C) (X Y : V → C) (v : V) :
    Finset (V → C) :=
  ((rootNeighbours FY Y v (X v)).image
    (fun u => flipConfiguration X (flipSet FX.graph X u (Y v)) (X u) (Y v))).filter
      (fun U => U v = X v)

def rootColourOffCharge (FX FY : HardListInstance V C) (X Y : V → C) (v : V) : ℝ :=
  ∑ U ∈ rootColourOffRows FX FY X Y v,
    ham X U * (((Fintype.card V : ℝ) * Fintype.card C) * (hardStep FX X).w U)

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

lemma rootColourCharge_single_le
    {FX FY : HardListInstance V C} {X Y : V → C} {v u : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b)
    (hn : rootNeighbours FY Y v a = {u}) (hv : v ∉ flipSet FX.graph X u b)
    (hl : a ∈ FY.list v) : rootColourCharge FX FY X Y v ≤ 8 / 21 := by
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
    rootColourCharge FX FY X Y v ≤ 4 / 21 := by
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
      (11 / 6 : ℝ) * (rootNeighbours FY Y v a).card - (if a ∈ FY.list v then 1 else 0) := by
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
end ZeroFreeness

end

section
set_option autoImplicit true

namespace ZeroFreeness
open PottsCI PottsCI.FinDist PottsCI.Vigoda
attribute [local instance] Classical.propDecidable
noncomputable section
variable {V C : Type*} [Fintype V] [Fintype C] [Nonempty V] [Nonempty C]
local instance hardRootCostConfigDecEq : DecidableEq (V → C) := Classical.decEq _

def rootBaseline (FX FY : HardListInstance V C) (X Y : V → C) (v : V) : ℝ :=
  let SY := flipConfiguration Y (flipSet FY.graph Y v (X v)) (Y v) (X v)
  rootColourOffCharge FX FY X Y v / ((Fintype.card V : ℝ) * Fintype.card C) +
    ham Y SY * (hardStep FY Y).w SY

def rootPointCorrection (FX FY : HardListInstance V C) (X Y : V → C) (v : V) : ℝ :=
  let SY := flipConfiguration Y (flipSet FY.graph Y v (X v)) (Y v) (X v)
  (hardStep FY Y).w SY * hamDefect X Y (rootColourPartner FX FY X Y v) SY

theorem rootBaseline_add_correction (FX FY : HardListInstance V C)
    (X Y : V → C) (v : V) :
    rootBaseline FX FY X Y v + rootPointCorrection FX FY X Y v =
      rootColourCharge FX FY X Y v / ((Fintype.card V : ℝ) * Fintype.card C) := by
  have hN : ((Fintype.card V : ℝ) * Fintype.card C) ≠ 0 := by positivity
  unfold rootBaseline rootPointCorrection rootColourCharge scaledMoveMass hamDefect
  field_simp
  ring

theorem fullHard_charge_eq
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) :
    hamCompletionCharge (fullHardPartial h) X Y =
      hamCompletionCharge (globalRegularPartial h) X Y +
        rootPointCorrection FX FY X Y v + rootPointCorrection FY FX Y X v := by
  have hc : (fullHardPartial h).cost (hamDefect X Y) =
      (globalRegularPartial h).cost (hamDefect X Y) +
        rootPointCorrection FX FY X Y v + rootPointCorrection FY FX Y X v := by
    simp only [PartialCoupling.cost, fullHardPartial_w h, add_mul, Finset.sum_add_distrib]
    simp only [ite_mul, zero_mul, ite_and]
    simp only [Finset.sum_ite_irrel, Finset.sum_const_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    dsimp only [rootPointCorrection]
    congr 1
    unfold hamDefect
    rw [ham_comm
      (flipConfiguration X (flipSet FX.graph X v (Y v)) (X v) (Y v))]
    ring
  change _ + _ + (fullHardPartial h).cost (hamDefect X Y) = _
  rw [hc]
  unfold hamCompletionCharge PartialCoupling.completionCharge
  change _ + _ + ((globalRegularPartial h).cost (hamDefect X Y) + _ + _) =
    _ + _ + (globalRegularPartial h).cost (hamDefect X Y) + _ + _
  ring

end
end ZeroFreeness

end

section
set_option autoImplicit true

namespace ZeroFreeness
open PottsCI PottsCI.Vigoda PottsCI.FinDist RootComponentGeometry
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C] [Nonempty V] [Nonempty C]
local instance baselinePartitionConfigDecEq : DecidableEq (V → C) := Classical.decEq _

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
end ZeroFreeness

end

section
set_option autoImplicit true

namespace ZeroFreeness.VigodaArithmetic
noncomputable section

def flexibleFamily (r s : ℕ) (f g pick : Bool) : FamilyCharge :=
  let P := if f && g then scaledP (1 + r + s) else 0
  let u := (if f then scaledP r else 0) - if pick then P else 0
  let w := (if g then scaledP s else 0) - if pick then 0 else P
  { rootCost := (if pick then (s : ℤ) else r) * P
    firstResidual := u
    secondResidual := w
    firstCost := (r : ℤ) * u
    secondCost := (s : ℤ) * w }

def flexibleCharge (r₁ r₂ s₁ s₂ : ℕ) (f₁ f₂ g₁ g₂ pickA pickB : Bool) : ℤ :=
  let a := flexibleFamily r₁ r₂ f₁ f₂ pickA
  let b := flexibleFamily s₁ s₂ g₁ g₂ pickB
  a.rootCost + b.rootCost + a.firstCost + a.secondCost + b.firstCost + b.secondCost -
    min a.firstResidual b.firstResidual - min a.secondResidual b.secondResidual

lemma flexibleFamily_cap (r s : ℕ) (f g pick : Bool) :
    flexibleFamily (min r 7) (min s 7) f g pick = flexibleFamily r s f g pick := by
  by_cases hr : r ≤ 7 <;> by_cases hs : s ≤ 7
  · rw [Nat.min_eq_left hr, Nat.min_eq_left hs]
  · have hs7 : 7 ≤ s := by omega
    have hroot : scaledP (1 + r + s) = 0 := scaledP_zero_of_seven_le _ (by omega)
    have hroot' : scaledP (1 + r + 7) = 0 := scaledP_zero_of_seven_le _ (by omega)
    simp only [Nat.min_eq_left hr, Nat.min_eq_right hs7, flexibleFamily,
      hroot, hroot', scaledP_zero_of_seven_le s hs7, show scaledP 7 = 0 from rfl]
    cases pick <;> simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, ite_self, mul_zero,
        sub_zero, sub_self, mul_ite, Nat.cast_ofNat]
  · have hr7 : 7 ≤ r := by omega
    have hroot : scaledP (1 + r + s) = 0 := scaledP_zero_of_seven_le _ (by omega)
    have hroot' : scaledP (1 + 7 + s) = 0 := scaledP_zero_of_seven_le _ (by omega)
    simp only [Nat.min_eq_left hs, Nat.min_eq_right hr7, flexibleFamily,
      hroot, hroot', scaledP_zero_of_seven_le r hr7, show scaledP 7 = 0 from rfl]
    cases pick <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_ofNat, Bool.and_eq_true,
        ite_self, mul_zero, sub_self, sub_zero, mul_ite]
  · have hr7 : 7 ≤ r := by omega
    have hs7 : 7 ≤ s := by omega
    have hroot : scaledP (1 + r + s) = 0 := scaledP_zero_of_seven_le _ (by omega)
    simp only [Nat.min_eq_right hr7, Nat.min_eq_right hs7, flexibleFamily, hroot,
      scaledP_zero_of_seven_le r hr7, scaledP_zero_of_seven_le s hs7,
      show scaledP 7 = 0 from rfl, show scaledP (1 + 7 + 7) = 0 from rfl]
    cases pick <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_ofNat, Bool.and_eq_true,
        ite_self, mul_zero, sub_self]

lemma flexibleCharge_cap (r₁ r₂ s₁ s₂ : ℕ) (f₁ f₂ g₁ g₂ pickA pickB : Bool) :
    flexibleCharge (min r₁ 7) (min r₂ 7) (min s₁ 7) (min s₂ 7) f₁ f₂ g₁ g₂ pickA pickB =
      flexibleCharge r₁ r₂ s₁ s₂ f₁ f₂ g₁ g₂ pickA pickB := by
  simp only [flexibleCharge, flexibleFamily_cap]

def FamilyCharge.bounded (x : FamilyCharge) : Bool :=
  decide (x.rootCost + x.firstCost + x.secondCost - x.firstResidual - x.secondResidual ≤ 56) &&
    decide (x.rootCost + x.firstCost + x.secondCost - x.firstResidual ≤ 110) &&
    decide (x.rootCost + x.firstCost + x.secondCost - x.secondResidual ≤ 110) &&
    decide (x.rootCost + x.firstCost + x.secondCost ≤ 168)

theorem FamilyCharge.pair_charge_le (a b : FamilyCharge) (ha : a.bounded = true)
    (hb : b.bounded = true) :
    a.rootCost + b.rootCost + a.firstCost + a.secondCost + b.firstCost + b.secondCost -
      min a.firstResidual b.firstResidual - min a.secondResidual b.secondResidual ≤ 224 := by
  simp only [FamilyCharge.bounded, Bool.and_eq_true, decide_eq_true_eq] at ha hb
  omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in

theorem flexibleFamily_bounded (r s : Fin 7) (f g pick : Bool)
    (h : if pick then s.val ≤ r.val else r.val ≤ s.val) :
    (flexibleFamily (r.val + 1) (s.val + 1) f g pick).bounded = true := by
  revert r s f g pick
  decide +kernel

theorem flexibleCharge_small (r₁ r₂ s₁ s₂ : Fin 7) (f₁ f₂ g₁ g₂ pickA pickB : Bool) :
    (if pickA then r₂.val ≤ r₁.val else r₁.val ≤ r₂.val) →
    (if pickB then s₂.val ≤ s₁.val else s₁.val ≤ s₂.val) →
    flexibleCharge (r₁.val + 1) (r₂.val + 1) (s₁.val + 1) (s₂.val + 1)
      f₁ f₂ g₁ g₂ pickA pickB ≤ 224 := by
  intro hA hB
  exact FamilyCharge.pair_charge_le _ _ (flexibleFamily_bounded r₁ r₂ f₁ f₂ pickA hA)
    (flexibleFamily_bounded s₁ s₂ g₁ g₂ pickB hB)

theorem flexibleCharge_le (r₁ r₂ s₁ s₂ : ℕ)
    (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂) (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂)
    (f₁ f₂ g₁ g₂ pickA pickB : Bool)
    (hA : if pickA then r₂ ≤ r₁ else r₁ ≤ r₂)
    (hB : if pickB then s₂ ≤ s₁ else s₁ ≤ s₂) :
    flexibleCharge r₁ r₂ s₁ s₂ f₁ f₂ g₁ g₂ pickA pickB ≤ 224 := by
  have h (r : ℕ) (hr : 1 ≤ r) : min r 7 - 1 + 1 = min r 7 := by omega
  let R₁ : Fin 7 := ⟨min r₁ 7 - 1, by omega⟩
  let R₂ : Fin 7 := ⟨min r₂ 7 - 1, by omega⟩
  let S₁ : Fin 7 := ⟨min s₁ 7 - 1, by omega⟩
  let S₂ : Fin 7 := ⟨min s₂ 7 - 1, by omega⟩
  have hA' : if pickA then R₂.val ≤ R₁.val else R₁.val ≤ R₂.val := by
    dsimp [R₁, R₂]
    cases pickA <;> simp only [Bool.false_eq_true, ↓reduceIte, tsub_le_iff_right, inf_le_iff, Nat.reduceLeDiff] at hA ⊢ <;> omega
  have hB' : if pickB then S₂.val ≤ S₁.val else S₁.val ≤ S₂.val := by
    dsimp [S₁, S₂]
    cases pickB <;> simp only [Bool.false_eq_true, ↓reduceIte, tsub_le_iff_right, inf_le_iff, Nat.reduceLeDiff] at hB ⊢ <;> omega
  have hc := flexibleCharge_small R₁ R₂ S₁ S₂ f₁ f₂ g₁ g₂ pickA pickB hA' hB'
  dsimp [R₁, R₂, S₁, S₂] at hc
  rw [h r₁ hr₁, h r₂ hr₂, h s₁ hs₁, h s₂ hs₂, flexibleCharge_cap] at hc
  exact hc

end
end ZeroFreeness.VigodaArithmetic

end

section
set_option autoImplicit true

namespace ZeroFreeness.VigodaArithmetic
noncomputable section

def flexibleFirstResidual (r s : ℕ) (f g pick : Bool) : ℝ :=
  (if f then PottsCI.Vigoda.vigodaMass r else 0) - if pick then familyRootRate r s f g else 0

def flexibleSecondResidual (r s : ℕ) (f g pick : Bool) : ℝ :=
  (if g then PottsCI.Vigoda.vigodaMass s else 0) - if pick then 0 else familyRootRate r s f g

def flexibleRootCost (r s : ℕ) (f g pick : Bool) : ℝ :=
  (if pick then (s : ℝ) else r) * familyRootRate r s f g

def flexibleFormula (r₁ r₂ s₁ s₂ : ℕ) (f₁ f₂ g₁ g₂ pickA pickB : Bool) : ℝ :=
  flexibleRootCost r₁ r₂ f₁ f₂ pickA + flexibleRootCost s₁ s₂ g₁ g₂ pickB +
  pairCharge r₁ s₁ (flexibleFirstResidual r₁ r₂ f₁ f₂ pickA)
    (flexibleFirstResidual s₁ s₂ g₁ g₂ pickB) +
  pairCharge r₂ s₂ (flexibleSecondResidual r₁ r₂ f₁ f₂ pickA)
    (flexibleSecondResidual s₁ s₂ g₁ g₂ pickB)

lemma flexibleFamily_root_cast (r s : ℕ) (f g pick : Bool) :
    ((flexibleFamily r s f g pick).rootCost : ℝ) = 84 * flexibleRootCost r s f g pick := by
  simp only [flexibleFamily, flexibleRootCost, familyRootRate]
  push_cast
  simp only [scaledP_eq_profile]
  split_ifs <;> ring

lemma flexibleFamily_first_cast (r s : ℕ) (f g pick : Bool) :
    ((flexibleFamily r s f g pick).firstResidual : ℝ) =
      84 * flexibleFirstResidual r s f g pick := by
  simp only [flexibleFamily, flexibleFirstResidual, familyRootRate]
  push_cast
  simp only [scaledP_eq_profile]
  split_ifs <;> ring

lemma flexibleFamily_second_cast (r s : ℕ) (f g pick : Bool) :
    ((flexibleFamily r s f g pick).secondResidual : ℝ) =
      84 * flexibleSecondResidual r s f g pick := by
  simp only [flexibleFamily, flexibleSecondResidual, familyRootRate]
  push_cast
  simp only [scaledP_eq_profile]
  split_ifs <;> ring

lemma flexibleFamily_firstCost_cast (r s : ℕ) (f g pick : Bool) :
    ((flexibleFamily r s f g pick).firstCost : ℝ) =
      84 * (r : ℝ) * flexibleFirstResidual r s f g pick := by
  change (((r : ℤ) * (flexibleFamily r s f g pick).firstResidual : ℤ) : ℝ) = _
  rw [Int.cast_mul, Int.cast_natCast, flexibleFamily_first_cast]
  ring

lemma flexibleFamily_secondCost_cast (r s : ℕ) (f g pick : Bool) :
    ((flexibleFamily r s f g pick).secondCost : ℝ) =
      84 * (s : ℝ) * flexibleSecondResidual r s f g pick := by
  change (((s : ℤ) * (flexibleFamily r s f g pick).secondResidual : ℤ) : ℝ) = _
  rw [Int.cast_mul, Int.cast_natCast, flexibleFamily_second_cast]
  ring

lemma flexibleCharge_eq_formula (r₁ r₂ s₁ s₂ : ℕ) (f₁ f₂ g₁ g₂ pickA pickB : Bool) :
    (flexibleCharge r₁ r₂ s₁ s₂ f₁ f₂ g₁ g₂ pickA pickB : ℝ) =
      84 * flexibleFormula r₁ r₂ s₁ s₂ f₁ f₂ g₁ g₂ pickA pickB := by
  simp only [flexibleCharge, Int.cast_add, Int.cast_sub, Int.cast_min]
  rw [flexibleFamily_root_cast, flexibleFamily_root_cast,
    flexibleFamily_firstCost_cast, flexibleFamily_secondCost_cast,
    flexibleFamily_firstCost_cast, flexibleFamily_secondCost_cast,
    flexibleFamily_first_cast, flexibleFamily_first_cast,
    flexibleFamily_second_cast, flexibleFamily_second_cast]
  rw [← mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 84),
    ← mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 84)]
  unfold flexibleFormula pairCharge
  ring

theorem flexibleFormula_le (r₁ r₂ s₁ s₂ : ℕ)
    (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂) (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂)
    (f₁ f₂ g₁ g₂ pickA pickB : Bool)
    (hA : if pickA then r₂ ≤ r₁ else r₁ ≤ r₂)
    (hB : if pickB then s₂ ≤ s₁ else s₁ ≤ s₂) :
    flexibleFormula r₁ r₂ s₁ s₂ f₁ f₂ g₁ g₂ pickA pickB ≤ 8 / 3 := by
  have hb : (flexibleCharge r₁ r₂ s₁ s₂ f₁ f₂ g₁ g₂ pickA pickB : ℝ) ≤ 224 := by
    exact_mod_cast flexibleCharge_le r₁ r₂ s₁ s₂ hr₁ hr₂ hs₁ hs₂
      f₁ f₂ g₁ g₂ pickA pickB hA hB
  rw [flexibleCharge_eq_formula] at hb
  linarith

end
end ZeroFreeness.VigodaArithmetic

end

section
set_option autoImplicit true

namespace ZeroFreeness.RegularColourCharge
open Finset PottsCI PottsCI.Vigoda RootComponentGeometry VigodaArithmetic
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
variable {V C : Type*} [Fintype V] [Fintype C]

lemma perColourCharge_le_familyCosts {FX FY : HardListInstance V C} {X Y : V → C}
    {v : V} {a b c : C} (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b)
    (hN : (rootNeighbours FX X v c).Nonempty) :
    perColourCharge h hca hcb ≤ rootCharge FX X v c + rootCharge FY Y v c +
      familyResidualCost FX X v c + familyResidualCost FY Y v c := by
  have hsaving : 0 ≤ ∑ i, IncidenceMatching.atIncidence (componentOf FX X v c)
      (oppositeComponentOf h hca hcb) (fun S => residual FX X v c S)
      (fun S => residual FY Y v c S) i := by
    exact sum_nonneg fun i _ => IncidenceMatching.atIncidence_nonneg _ _ _ _
      (residual_nonneg FX X v c (by rwa [h.X_root]))
      (residual_nonneg FY Y v c (by rwa [h.Y_root])) i
  simp only [perColourCharge, if_pos hN, offRootCharge, familyResidualCost]
  linarith

lemma perColourCharge_le_two_shared_left {FX FY : HardListInstance V C} {X Y : V → C}
    {v u w : V} {a b c : C} (h : RootLocalPair FX FY X Y v a b)
    (hca : c ≠ a) (hcb : c ≠ b) (huw : u ≠ w)
    (hN : rootNeighbours FX X v c = {u, w})
    (hST : offRootComponent FX X v (X v) c u = offRootComponent FX X v (X v) c w) :
    perColourCharge h hca hcb ≤ 8 / 3 := by
  have hNY : rootNeighbours FY Y v c = {u, w} := by rwa [← h.rootNeighbours_eq hca hcb]
  have hleft := familyResidualCost_le_half_of_shared FX X v u w c
    (by rwa [h.X_root]) huw hN hST
  have hroot := rootCharge_le_sixth_two_neighbours FY Y v u w c (by rwa [h.Y_root]) hNY
  have hright := familyResidualCost_le_two FY Y v u w c hNY
  have htotal := perColourCharge_le_familyCosts h hca hcb (by rw [hN]; exact insert_nonempty _ _)
  linarith

lemma perColourCharge_le_two_shared_right {FX FY : HardListInstance V C} {X Y : V → C}
    {v u w : V} {a b c : C} (h : RootLocalPair FX FY X Y v a b)
    (hca : c ≠ a) (hcb : c ≠ b) (huw : u ≠ w)
    (hN : rootNeighbours FX X v c = {u, w})
    (hST : offRootComponent FY Y v (Y v) c u = offRootComponent FY Y v (Y v) c w) :
    perColourCharge h hca hcb ≤ 8 / 3 := by
  have hNY : rootNeighbours FY Y v c = {u, w} := by rwa [← h.rootNeighbours_eq hca hcb]
  have hright := familyResidualCost_le_half_of_shared FY Y v u w c
    (by rwa [h.Y_root]) huw hNY hST
  have hroot := rootCharge_le_sixth_two_neighbours FX X v u w c (by rwa [h.X_root]) hN
  have hleft := familyResidualCost_le_two FX X v u w c hN
  have htotal := perColourCharge_le_familyCosts h hca hcb (by rw [hN]; exact insert_nonempty _ _)
  linarith

def feasibleBool (F : HardListInstance V C) (X : V → C) (v : V) (c : C) (S : Finset V) : Bool :=
  decide (flipAllowed F S (flipConfiguration X S (X v) c))

def picksFirst (F : HardListInstance V C) (X : V → C) (v u : V) (c : C) : Bool :=
  decide (largestPiece F X v c = offRootComponent F X v (X v) c u)

theorem two_piece_formulas (F : HardListInstance V C) (X : V → C) (v u w : V) (c : C)
    (hc : c ≠ X v) (hav : c ∈ F.list v) (hN : rootNeighbours F X v c = {u, w})
    (hST : offRootComponent F X v (X v) c u ≠ offRootComponent F X v (X v) c w) :
    let S := offRootComponent F X v (X v) c u
    let T := offRootComponent F X v (X v) c w
    let f := feasibleBool F X v c S
    let g := feasibleBool F X v c T
    let p := picksFirst F X v u c
    (if p then T.card ≤ S.card else S.card ≤ T.card) ∧
    rootCharge F X v c = flexibleRootCost S.card T.card f g p ∧
    residual F X v c S = flexibleFirstResidual S.card T.card f g p ∧
    residual F X v c T = flexibleSecondResidual S.card T.card f g p := by
  dsimp only
  let S := offRootComponent F X v (X v) c u
  let T := offRootComponent F X v (X v) c w
  have hF : rootFamily F X v c = {S, T} := by simp [rootFamily, hN, S, T]
  have hn : (rootNeighbours F X v c).Nonempty := by rw [hN]; exact insert_nonempty _ _
  have hS : S ∈ rootFamily F X v c := by rw [hF]; simp
  have hT : T ∈ rootFamily F X v c := by rw [hF]; simp
  have hsize : (flipSet F.graph X v c).card = 1 + S.card + T.card :=
    root_flipSet_card_two_neighbours F X v u w c hc hN hST
  have hrate : rootRate F X v c = familyRootRate S.card T.card
      (feasibleBool F X v c S) (feasibleBool F X v c T) := by
    unfold rootRate familyRootRate feasibleBool
    rw [root_flipAllowed_iff F X v c hc, hF]
    simp [hav, hsize, Bool.and_eq_true]
  have hmax := largestPiece_mem F X v c hn
  rw [hF, mem_insert, mem_singleton] at hmax
  by_cases hp : largestPiece F X v c = S
  · have hge := largestPiece_max F X v c hn T hT
    rw [hp] at hge
    have hTne : T ≠ largestPiece F X v c := by rw [hp]; exact hST.symm
    have hpB : picksFirst F X v u c = true := by simp [picksFirst, hp, S]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [picksFirst, S, hp] using hge
    · unfold rootCharge flexibleRootCost
      rw [hsize, hp, hrate]
      simp only [picksFirst, show largestPiece F X v c = offRootComponent F X v (X v) c u from hp,
        decide_true, ↓reduceIte]
      push_cast
      ring
    · change residual F X v c S = flexibleFirstResidual S.card T.card
        (feasibleBool F X v c S) (feasibleBool F X v c T) (picksFirst F X v u c)
      unfold residual flexibleFirstResidual
      rw [if_pos hp.symm, hpB, hrate]
      simp [pieceRate, feasibleBool]
    · change residual F X v c T = flexibleSecondResidual S.card T.card
        (feasibleBool F X v c S) (feasibleBool F X v c T) (picksFirst F X v u c)
      unfold residual flexibleSecondResidual
      rw [if_neg hTne, hpB]
      simp [pieceRate, feasibleBool]
  · have hpT : largestPiece F X v c = T := hmax.resolve_left hp
    have hge := largestPiece_max F X v c hn S hS
    rw [hpT] at hge
    have hSne : S ≠ largestPiece F X v c := by rw [hpT]; exact hST
    have hpB : picksFirst F X v u c = false := by
      change decide (largestPiece F X v c = S) = false
      simp [hp]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [picksFirst, S, hp] using hge
    · unfold rootCharge flexibleRootCost
      rw [hsize, hpT, hrate]
      simp only [picksFirst, show ¬largestPiece F X v c = offRootComponent F X v (X v) c u from hp,
        decide_false, Bool.false_eq_true, ↓reduceIte]
      push_cast
      ring
    · change residual F X v c S = flexibleFirstResidual S.card T.card
        (feasibleBool F X v c S) (feasibleBool F X v c T) (picksFirst F X v u c)
      unfold residual flexibleFirstResidual
      rw [if_neg hSne, hpB]
      simp [pieceRate, feasibleBool]
    · change residual F X v c T = flexibleSecondResidual S.card T.card
        (feasibleBool F X v c S) (feasibleBool F X v c T) (picksFirst F X v u c)
      unfold residual flexibleSecondResidual
      rw [if_pos hpT.symm, hpB, hrate]
      simp [pieceRate, feasibleBool]

omit [Fintype C] in
lemma componentOf_injective_two (F : HardListInstance V C) (X : V → C)
    (v u w : V) (c : C) (hN : rootNeighbours F X v c = {u, w})
    (hST : offRootComponent F X v (X v) c u ≠ offRootComponent F X v (X v) c w) :
    Function.Injective (componentOf F X v c) := by
  intro i j hij
  apply Subtype.ext
  have hi : i.val = u ∨ i.val = w := by simpa only [hN, mem_insert, mem_singleton] using i.property
  have hj : j.val = u ∨ j.val = w := by simpa only [hN, mem_insert, mem_singleton] using j.property
  have hc := congrArg Subtype.val hij
  change offRootComponent F X v (X v) c i.val = offRootComponent F X v (X v) c j.val at hc
  rcases hi with hi | hi <;> rcases hj with hj | hj
  · exact hi.trans hj.symm
  · exact (hST (by simpa only [hi, hj] using hc)).elim
  · exact (hST (by simpa only [hj, hi] using hc.symm)).elim
  · exact hi.trans hj.symm

omit [Fintype V] [Fintype C] in
lemma incidence_count_eq_one_of_injective {I A : Type*} [Fintype I] [DecidableEq A]
    (f : I → A) (hf : Function.Injective f) (i : I) :
    IncidenceMatching.count f (f i) = 1 := by
  simp only [IncidenceMatching.count, hf.eq_iff]
  apply card_eq_one.mpr
  refine ⟨i, ?_⟩
  ext j
  simp only [mem_filter, mem_univ, true_and, mem_singleton]

theorem offRootCharge_two_distinct {FX FY : HardListInstance V C} {X Y : V → C}
    {v u w : V} {a b c : C} (h : RootLocalPair FX FY X Y v a b)
    (hca : c ≠ a) (hcb : c ≠ b) (huw : u ≠ w)
    (hN : rootNeighbours FX X v c = {u, w})
    (hAX : offRootComponent FX X v (X v) c u ≠ offRootComponent FX X v (X v) c w)
    (hBY : offRootComponent FY Y v (Y v) c u ≠ offRootComponent FY Y v (Y v) c w) :
    let A₁ := offRootComponent FX X v (X v) c u
    let A₂ := offRootComponent FX X v (X v) c w
    let B₁ := offRootComponent FY Y v (Y v) c u
    let B₂ := offRootComponent FY Y v (Y v) c w
    offRootCharge h hca hcb =
      pairCharge A₁.card B₁.card (residual FX X v c A₁) (residual FY Y v c B₁) +
      pairCharge A₂.card B₂.card (residual FX X v c A₂) (residual FY Y v c B₂) := by
  dsimp only
  have hNY : rootNeighbours FY Y v c = {u, w} := by rwa [← h.rootNeighbours_eq hca hcb]
  have hcountA := incidence_count_eq_one_of_injective (componentOf FX X v c)
    (componentOf_injective_two FX X v u w c hN hAX)
  have hcountB := incidence_count_eq_one_of_injective (oppositeComponentOf h hca hcb)
    ((componentOf_injective_two FY Y v u w c hNY hBY).comp
      (rootIncidenceEquiv h hca hcb).injective)
  unfold offRootCharge
  rw [IncidenceMatching.charge_as_incidence_sum _ _
    (componentOf_surjective FX X v c) (oppositeComponentOf_surjective h hca hcb)]
  simp only [IncidenceMatching.atIncidence, IncidenceMatching.share,
    hcountA, hcountB, Nat.cast_one, div_one]
  let H (z : V) := pairCharge
    (offRootComponent FX X v (X v) c z).card (offRootComponent FY Y v (Y v) c z).card
    (residual FX X v c (offRootComponent FX X v (X v) c z))
    (residual FY Y v c (offRootComponent FY Y v (Y v) c z))
  change (∑ i : RootIncidence FX X v c, H i.val) = H u + H w
  rw [← Finset.sum_subtype (F := inferInstance) (rootNeighbours FX X v c)
    (fun _ => Iff.rfl) H, hN, sum_pair huw]

theorem perColourCharge_le_two_distinct {FX FY : HardListInstance V C} {X Y : V → C}
    {v u w : V} {a b c : C} (h : RootLocalPair FX FY X Y v a b)
    (hca : c ≠ a) (hcb : c ≠ b) (hav : c ∈ FX.list v) (huw : u ≠ w)
    (hN : rootNeighbours FX X v c = {u, w})
    (hAX : offRootComponent FX X v (X v) c u ≠ offRootComponent FX X v (X v) c w)
    (hBY : offRootComponent FY Y v (Y v) c u ≠ offRootComponent FY Y v (Y v) c w) :
    perColourCharge h hca hcb ≤ 8 / 3 := by
  have hNY : rootNeighbours FY Y v c = {u, w} := by rwa [← h.rootNeighbours_eq hca hcb]
  have hX := two_piece_formulas FX X v u w c (by rwa [h.X_root]) hav hN hAX
  have hY := two_piece_formulas FY Y v u w c (by rwa [h.Y_root])
    ((h.root_list_regular_iff c hca hcb).mp hav) hNY hBY
  dsimp only at hX hY
  have hpos (F : HardListInstance V C) (Z : V → C) (z : V) :
      1 ≤ (offRootComponent F Z v (Z v) c z).card :=
    card_pos.mpr ⟨z, self_mem_offRootComponent F Z v z (Z v) c⟩
  have hbound := flexibleFormula_le
    (offRootComponent FX X v (X v) c u).card (offRootComponent FX X v (X v) c w).card
    (offRootComponent FY Y v (Y v) c u).card (offRootComponent FY Y v (Y v) c w).card
    (hpos FX X u) (hpos FX X w) (hpos FY Y u) (hpos FY Y w)
    (feasibleBool FX X v c (offRootComponent FX X v (X v) c u))
    (feasibleBool FX X v c (offRootComponent FX X v (X v) c w))
    (feasibleBool FY Y v c (offRootComponent FY Y v (Y v) c u))
    (feasibleBool FY Y v c (offRootComponent FY Y v (Y v) c w))
    (picksFirst FX X v u c) (picksFirst FY Y v u c) hX.1 hY.1
  unfold flexibleFormula at hbound
  have hNne : (rootNeighbours FX X v c).Nonempty := by rw [hN]; exact insert_nonempty _ _
  rw [perColourCharge, if_pos hNne, offRootCharge_two_distinct h hca hcb huw hN hAX hBY,
    hX.2.1, hY.2.1, hX.2.2.1, hX.2.2.2, hY.2.2.1, hY.2.2.2]
  linarith

theorem perColourCharge_le_of_two {FX FY : HardListInstance V C} {X Y : V → C}
    {v : V} {a b c : C} (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b)
    (hav : c ∈ FX.list v) (hm : (rootNeighbours FX X v c).card = 2) :
    perColourCharge h hca hcb ≤ 8 / 3 := by
  obtain ⟨u, w, huw, hN⟩ := card_eq_two.mp hm
  by_cases hAX : offRootComponent FX X v (X v) c u = offRootComponent FX X v (X v) c w
  · exact perColourCharge_le_two_shared_left h hca hcb huw hN hAX
  · by_cases hBY : offRootComponent FY Y v (Y v) c u = offRootComponent FY Y v (Y v) c w
    · exact perColourCharge_le_two_shared_right h hca hcb huw hN hBY
    · exact perColourCharge_le_two_distinct h hca hcb hav huw hN hAX hBY

theorem perColourCharge_le {FX FY : HardListInstance V C} {X Y : V → C}
    {v : V} {a b c : C} (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b) :
    perColourCharge h hca hcb ≤ (11 / 6 : ℝ) * (rootNeighbours FX X v c).card -
      if c ∈ FX.list v then 1 else 0 := by
  by_cases hav : c ∈ FX.list v
  · rw [if_pos hav]
    by_cases hzero : (rootNeighbours FX X v c).card = 0
    · have hn : ¬ (rootNeighbours FX X v c).Nonempty := by
        simpa only [card_eq_zero, not_nonempty_iff_eq_empty] using hzero
      simp only [perColourCharge, hn, ↓reduceIte, hav, hzero, CharP.cast_eq_zero, mul_zero,
          zero_sub, Std.le_refl]
    · by_cases hone : (rootNeighbours FX X v c).card = 1
      · have hb := perColourCharge_le_of_one h hca hcb hav hone
        norm_num [hone]
        exact hb
      · by_cases htwo : (rootNeighbours FX X v c).card = 2
        · have hb := perColourCharge_le_of_two h hca hcb hav htwo
          norm_num [htwo]
          exact hb
        · simpa only [if_pos hav] using perColourCharge_le_of_three_le h hca hcb (by omega)
  · simpa only [if_neg hav, sub_zero] using perColourCharge_le_of_unavailable h hca hcb hav

end
end ZeroFreeness.RegularColourCharge

end

section
set_option autoImplicit true

namespace ZeroFreeness
open PottsCI PottsCI.Vigoda RootComponentGeometry
attribute [local instance] Classical.propDecidable
noncomputable section
variable {V C : Type*} [Fintype V] [Fintype C]

def unionRootNeighbours (FX FY : HardListInstance V C) (X : V → C) (v : V) (c : C) :
    Finset V := ((FX.graph ⊔ FY.graph).neighborFinset v).filter (fun w => X w = c)

omit [Fintype C] in
lemma mem_unionRootNeighbours (FX FY : HardListInstance V C) (X : V → C) (v w : V) (c : C) :
    w ∈ unionRootNeighbours FX FY X v c ↔
      (FX.graph.Adj v w ∨ FY.graph.Adj v w) ∧ X w = c := by
  simp only [unionRootNeighbours, Finset.mem_filter, SimpleGraph.mem_neighborFinset,
    SimpleGraph.sup_adj]

omit [Fintype C] in
lemma unionRootNeighbours_first
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) :
    unionRootNeighbours FX FY X v a = rootNeighbours FY Y v a := by
  ext w
  rw [mem_unionRootNeighbours, mem_rootNeighbours]
  constructor
  · rintro ⟨he | he, hc⟩
    · exact (h.properX.1 v w he (h.X_root.trans hc.symm)).elim
    · exact ⟨he, (h.agree_off_root w he.ne.symm).symm.trans hc⟩
  · rintro ⟨he, hc⟩
    exact ⟨Or.inr he, (h.agree_off_root w he.ne.symm).trans hc⟩

omit [Fintype C] in
lemma unionRootNeighbours_second
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) :
    unionRootNeighbours FX FY X v b = rootNeighbours FX X v b := by
  ext w
  rw [mem_unionRootNeighbours, mem_rootNeighbours]
  constructor
  · rintro ⟨he | he, hc⟩
    · exact ⟨he, hc⟩
    · have hy : Y w = b := (h.agree_off_root w he.ne.symm).symm.trans hc
      exact (h.properY.1 v w he (h.Y_root.trans hy.symm)).elim
  · rintro ⟨he, hc⟩
    exact ⟨Or.inl he, hc⟩

omit [Fintype C] in
lemma unionRootNeighbours_regular
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b) :
    unionRootNeighbours FX FY X v c = rootNeighbours FX X v c := by
  ext w
  rw [mem_unionRootNeighbours, mem_rootNeighbours]
  constructor
  · rintro ⟨he | he, hc⟩
    · exact ⟨he, hc⟩
    · exact ⟨(h.regular_root_edge_iff w c he.ne.symm hc hca hcb).mpr he, hc⟩
  · rintro ⟨he, hc⟩
    exact ⟨Or.inl he, hc⟩

lemma sum_unionRootNeighbours_card (FX FY : HardListInstance V C)
    (X : V → C) (v : V) :
    ∑ c : C, (unionRootNeighbours FX FY X v c).card = (FX.graph ⊔ FY.graph).degree v := by
  exact (Finset.card_eq_sum_card_fiberwise (f := X)
    (s := (FX.graph ⊔ FY.graph).neighborFinset v) (t := Finset.univ) (by simp only [SimpleGraph.neighborFinset_sup,
        Finset.coe_union, SimpleGraph.coe_neighborFinset, Finset.coe_univ, Set.mapsTo_univ])).symm

variable [Nonempty V] [Nonempty C]

def hardColourCharge {FX FY : HardListInstance V C} {X Y : V → C}
    {v : V} {a b : C} (h : RootLocalPair FX FY X Y v a b) (c : C) : ℝ :=
  if hca : c = a then rootColourCharge FX FY X Y v
  else if hcb : c = b then rootColourCharge FY FX Y X v
  else RegularColourCharge.perColourCharge h hca hcb

theorem hardColourCharge_le
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) (c : C) :
    hardColourCharge h c ≤ (11 / 6 : ℝ) * (unionRootNeighbours FX FY X v c).card -
      if c ∈ FX.list v ∩ FY.list v then 1 else 0 := by
  have hXa : a ∈ FX.list v := by simpa only [h.X_root] using h.properX.2 v
  have hYb : b ∈ FY.list v := by simpa only [h.Y_root] using h.properY.2 v
  by_cases hca : c = a
  · subst c
    rw [hardColourCharge, dif_pos rfl]
    simpa only [unionRootNeighbours_first h,
      Finset.mem_inter, hXa, true_and] using rootColourCharge_le h
  · by_cases hcb : c = b
    · subst c
      rw [hardColourCharge, dif_neg hca, dif_pos rfl]
      simpa only [unionRootNeighbours_second h,
        Finset.mem_inter, hYb, and_true] using rootColourCharge_le h.symm
    · have hc : (c ∈ FX.list v ∧ c ∈ FY.list v) ↔ c ∈ FX.list v :=
        ⟨And.left, fun hc => ⟨hc, (h.root_list_regular_iff c hca hcb).mp hc⟩⟩
      simpa only [hardColourCharge, dif_neg hca, dif_neg hcb, unionRootNeighbours_regular h hca hcb,
        Finset.mem_inter, hc] using RegularColourCharge.perColourCharge_le h hca hcb

theorem sum_hardColourCharge_le
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) :
    ∑ c : C, hardColourCharge h c ≤
      (11 / 6 : ℝ) * (FX.graph ⊔ FY.graph).degree v -
        ((FX.list v ∩ FY.list v).card : ℝ) := by
  have hb := Finset.sum_le_sum (s := Finset.univ) (fun c _ => hardColourCharge_le h c)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Nat.cast_sum,
    sum_unionRootNeighbours_card] at hb
  have hs : (∑ c : C, if c ∈ FX.list v ∩ FY.list v then (1 : ℝ) else 0) =
      ((FX.list v ∩ FY.list v).card : ℝ) := by
    rw [← Finset.sum_filter]
    simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
      nsmul_eq_mul, mul_one]
  rw [hs] at hb
  exact hb

theorem sum_hardColourCharge_eq
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) :
    ∑ c : C, hardColourCharge h c =
      rootColourCharge FX FY X Y v + rootColourCharge FY FX Y X v +
        ∑ c : {c : C // c ≠ a ∧ c ≠ b},
          RegularColourCharge.perColourCharge h c.property.1 c.property.2 := by
  have heach (c : C) : hardColourCharge h c =
      (if c = a then rootColourCharge FX FY X Y v else 0) +
      (if c = b then rootColourCharge FY FX Y X v else 0) +
      (if c ≠ a ∧ c ≠ b then hardColourCharge h c else 0) := by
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
        RegularColourCharge.perColourCharge h c.property.1 c.property.2) =
      ∑ c : C, if c ≠ a ∧ c ≠ b then hardColourCharge h c else 0 := by
    calc
      _ = ∑ c : {c : C // c ≠ a ∧ c ≠ b}, hardColourCharge h c.val := by
        apply Finset.sum_congr rfl
        intro c _
        simp only [hardColourCharge, dif_neg c.property.1, dif_neg c.property.2]
      _ = ∑ c ∈ Finset.univ.filter (fun c => c ≠ a ∧ c ≠ b), hardColourCharge h c :=
        (Finset.sum_subtype _ (by simp only [ne_eq, Finset.mem_filter, Finset.mem_univ, true_and,
            implies_true]) _).symm
      _ = _ := by rw [Finset.sum_filter]
  rw [Finset.sum_congr rfl (fun c _ => heach c)]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [hreg]

end
end ZeroFreeness

end

section
set_option autoImplicit true

namespace ZeroFreeness

open PottsCI PottsCI.FinDist PottsCI.Vigoda RegularColourCharge
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section

variable {V C : Type*} [Fintype V] [Fintype C] [Nonempty V] [Nonempty C]

theorem fullHard_charge_le
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) :
    hamCompletionCharge (fullHardPartial h) X Y ≤
      (∑ c : C, hardColourCharge h c) / ((Fintype.card V : ℝ) * Fintype.card C) := by
  have hs := Finset.sum_le_sum (s := Finset.univ)
    (fun (c : RegularColour a b) _ => selectedRegular_charge_baseline_le h c.property.1 c.property.2)
  rw [Finset.sum_add_distrib] at hs
  have hb := common_hamCompletionCharge_partition h
  have hrX := rootBaseline_add_correction FX FY X Y v
  have hrY := rootBaseline_add_correction FY FX Y X v
  rw [fullHard_charge_eq, globalRegular_charge_eq, sum_hardColourCharge_eq,
    add_div, add_div, Finset.sum_div]
  linarith

theorem fullHardCoupling_cost_drift_le
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) :
    (fullHardCoupling h).cost ham - 1 ≤
      ((11 / 6 : ℝ) * (FX.graph ⊔ FY.graph).degree v -
        ((FX.list v ∩ FY.list v).card : ℝ)) /
        ((Fintype.card V : ℝ) * Fintype.card C) := by
  have hcomplete := (fullHardPartial h).complete_cost_le_completionCharge hamDrift
    (ham X) (ham Y) (hamDrift_le_moves (rootLocal_ham_one h))
  rw [coupling_hamDrift_cost] at hcomplete
  have hc := (fullHard_charge_le h).trans
    (div_le_div_of_nonneg_right (sum_hardColourCharge_le h) (by positivity))
  exact hcomplete.trans hc

theorem hardStep_W_drift_le
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) :
    ((Fintype.card V : ℝ) * Fintype.card C) *
      (W ham (hardStep FX X) (hardStep FY Y) - 1) ≤
      (11 / 6 : ℝ) * (FX.graph ⊔ FY.graph).degree v -
        ((FX.list v ∩ FY.list v).card : ℝ) := by
  have hN : 0 < (Fintype.card V : ℝ) * Fintype.card C := by positivity
  have hW := (sub_le_sub_right (W_le_cost ham_nonneg (fullHardCoupling h)) 1).trans
    (fullHardCoupling_cost_drift_le h)
  simpa only [mul_comm] using (le_div_iff₀ hN).mp hW

end
end ZeroFreeness

end

section
set_option autoImplicit true

namespace ZeroFreeness

attribute [local instance] Classical.propDecidable

open PottsCI PottsCI.FinDist
open scoped BigOperators
noncomputable section

variable {K A B : Type*} [Fintype K] [DecidableEq K] [Fintype A] [Fintype B]

def productLaw (p : K → FinDist A) : FinDist (K → A) where
  w ω := ∏ k, (p k).w (ω k)
  nonneg ω := Finset.prod_nonneg fun k _ => (p k).nonneg (ω k)
  sum_one := by
    rw [← Fintype.prod_sum]
    simp only [FinDist.sum_one, Finset.prod_const_one]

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

def bernoulliLaw (t : ℝ) (ht : t ∈ Set.Icc 0 1) : FinDist Bool where
  w b := if b then t else 1 - t
  nonneg b := by
    cases b
    · exact sub_nonneg.mpr ht.2
    · exact ht.1
  sum_one := by simp only [Fintype.univ_bool, Finset.mem_singleton, Bool.true_eq_false,
      not_false_eq_true, Finset.sum_insert, ↓reduceIte, Finset.sum_singleton, Bool.false_eq_true,
      add_sub_cancel]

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

section
set_option autoImplicit true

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

theorem activation_coordinate_weight (I : PinningData V C) (X : V → C)
    (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) (A : Finset I.Constraint) (k : I.Constraint) :
    (mapLaw (bernoulliLaw (1 - x) ⟨by linarith, by linarith⟩)
      (fun b => b && decide (I.constraintSatisfied X k))).w (decide (k ∈ A)) =
      (if k ∈ A then I.activationFactor x X k else x) / I.constraintFactor x X k := by
  by_cases hs : I.constraintSatisfied X k <;> by_cases ha : k ∈ A <;>
    simp [mapLaw, FinDist.bind_w, FinDist.pure, bernoulliLaw,
      PinningData.activationFactor, PinningData.constraintFactor, hs, ha, hx0.ne']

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

theorem softVigodaKernel_eq_coin_mixture [Nonempty V] [Nonempty C]
    (I : PinningData V C) (X : V → C) (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    softVigodaKernel I x hx0 hx1 X =
      (commonCoinLaw (K := I.Constraint) (1 - x) ⟨by linarith, by linarith⟩).bind
        (fun ω => hardStep (activeHardListInstance I (activatedSet I X ω)) X) := by
  change (I.activeLawGivenSpin x hx0 hx1 X).bind
    (fun A => hardStep (activeHardListInstance I A) X) = _
  rw [← activatedSet_law I X x hx0 hx1]
  exact mapLaw_bind _ _ _

theorem softVigoda_W_le_average [Nonempty V] [Nonempty C]
    (I : PinningData V C) (X Y : V → C) (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    W ham (softVigodaKernel I x hx0 hx1 X) (softVigodaKernel I x hx0 hx1 Y) ≤
      expectReal (commonCoinLaw (K := I.Constraint) (1 - x) ⟨by linarith, by linarith⟩)
        (fun ω => W ham (hardStep (activeHardListInstance I (activatedSet I X ω)) X)
          (hardStep (activeHardListInstance I (activatedSet I Y ω)) Y)) := by
  rw [softVigodaKernel_eq_coin_mixture, softVigodaKernel_eq_coin_mixture]
  exact W_bind_diag ham_nonneg _ _ _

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

section
set_option autoImplicit true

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

theorem expected_coin {K : Type*} [Fintype K] [DecidableEq K]
    (t : ℝ) (ht : t ∈ Set.Icc 0 1) (k : K) :
    expectReal (commonCoinLaw t ht) (fun ω => if ω k then (1 : ℝ) else 0) = t := by
  simpa only [expectReal, commonCoinLaw, bernoulliLaw, mul_ite, mul_one, mul_zero,
      Fintype.univ_bool, Finset.sum_ite_eq', Finset.mem_insert, Finset.mem_singleton,
      Bool.true_eq_false, or_false, ↓reduceIte] using
    expectReal_product_coordinate (fun _ : K => bernoulliLaw t ht) k
      (fun b : Bool => if b then (1 : ℝ) else 0)

variable {V C : Type*} [Fintype V] [Fintype C]

def rootFreeConstraint (I : PinningData V C) (v : V) (u : I.graph.neighborSet v) :
    I.Constraint := Sum.inl ⟨s(v, u.1), by
      rw [SimpleGraph.mem_edgeFinset]
      exact u.2⟩

def rootFreeCoinCount (I : PinningData V C) (v : V) (ω : I.Constraint → Bool) : ℝ :=
  ∑ u : I.graph.neighborSet v, if ω (rootFreeConstraint I v u) then 1 else 0

def rootBoundaryCoinCount (I : PinningData V C) (v : V) (ω : I.Constraint → Bool) : ℝ :=
  ∑ c : C, ∑ i : Fin (I.boundaryCount v c), if ω (Sum.inr ⟨v, c, i⟩) then 1 else 0

def rootCommonListCount (I : PinningData V C) (X Y : V → C)
    (v : V) (ω : I.Constraint → Bool) : ℝ :=
  ∑ c : C, if c ∈ activeList I (activatedSet I X ω) v ∧
      c ∈ activeList I (activatedSet I Y ω) v then 1 else 0

theorem rootCommonListCount_eq_card (I : PinningData V C) (X Y : V → C)
    (v : V) (ω : I.Constraint → Bool) :
    rootCommonListCount I X Y v ω =
      ((activeList I (activatedSet I X ω) v ∩
        activeList I (activatedSet I Y ω) v).card : ℝ) := by
  rw [rootCommonListCount, ← Finset.natCast_card_filter]
  congr 2
  ext c
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter]

theorem expected_rootFreeCoinCount (I : PinningData V C) (v : V)
    (t : ℝ) (ht : t ∈ Set.Icc 0 1) :
    expectReal (commonCoinLaw t ht) (rootFreeCoinCount I v) = I.graph.degree v * t := by
  unfold rootFreeCoinCount
  rw [expectReal_sum]
  simp only [expected_coin, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    SimpleGraph.card_neighborSet_eq_degree]

theorem expected_rootBoundaryCoinCount (I : PinningData V C) (v : V)
    (t : ℝ) (ht : t ∈ Set.Icc 0 1) :
    expectReal (commonCoinLaw t ht) (rootBoundaryCoinCount I v) =
      (∑ c, (I.boundaryCount v c : ℝ)) * t := by
  unfold rootBoundaryCoinCount
  simp_rw [expectReal_sum, expected_coin]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul]

theorem root_common_list_budget (I : PinningData V C) (X Y : V → C)
    (v : V) (ω : I.Constraint → Bool) :
    (Fintype.card C : ℝ) ≤ rootCommonListCount I X Y v ω + rootBoundaryCoinCount I v ω := by
  unfold rootCommonListCount rootBoundaryCoinCount
  rw [← Finset.sum_add_distrib]
  have hsingle (c : C) : (1 : ℝ) ≤
      (if c ∈ activeList I (activatedSet I X ω) v ∧
        c ∈ activeList I (activatedSet I Y ω) v then 1 else 0) +
      ∑ i : Fin (I.boundaryCount v c), if ω (Sum.inr ⟨v, c, i⟩) then 1 else 0 := by
    have hallowed (h : ∀ i : Fin (I.boundaryCount v c), ω (Sum.inr ⟨v, c, i⟩) ≠ true)
        (Z : V → C) : c ∈ activeList I (activatedSet I Z ω) v := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      rintro ⟨i, hi⟩
      exact h i ((mem_activatedSet I Z ω _).mp hi).1
    by_cases h : c ∈ activeList I (activatedSet I X ω) v ∧
        c ∈ activeList I (activatedSet I Y ω) v
    · simp only [if_pos h]
      have hn : 0 ≤ ∑ i : Fin (I.boundaryCount v c),
          (if ω (Sum.inr ⟨v, c, i⟩) then (1 : ℝ) else 0) :=
        Finset.sum_nonneg fun i _ => by split <;> norm_num
      linarith
    · have he : ∃ i : Fin (I.boundaryCount v c), ω (Sum.inr ⟨v, c, i⟩) = true := by
        by_contra hn
        have hall : ∀ i : Fin (I.boundaryCount v c), ω (Sum.inr ⟨v, c, i⟩) ≠ true :=
          fun i hi => hn ⟨i, hi⟩
        exact h ⟨hallowed hall X, hallowed hall Y⟩
      obtain ⟨i, hi⟩ := he
      simp only [if_neg h, zero_add]
      have hle := Finset.single_le_sum (s := Finset.univ)
        (f := fun j : Fin (I.boundaryCount v c) =>
          if ω (Sum.inr ⟨v, c, j⟩) then (1 : ℝ) else 0)
        (fun j _ => by split <;> norm_num) (Finset.mem_univ i)
      simpa only [Finset.sum_boole, Nat.one_le_cast, Finset.one_le_card, hi, ↓reduceIte] using hle
  simpa only [Finset.sum_boole, ge_iff_le, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one] using Finset.sum_le_sum (s := Finset.univ) (fun c _ => hsingle c)

theorem expected_rootCommonListCount_lower (I : PinningData V C)
    (X Y : V → C) (v : V) (t : ℝ) (ht : t ∈ Set.Icc 0 1) :
    (Fintype.card C : ℝ) - (∑ c, (I.boundaryCount v c : ℝ)) * t ≤
      expectReal (commonCoinLaw t ht) (rootCommonListCount I X Y v) := by
  have h := expectReal_mono (commonCoinLaw t ht) (fun ω => root_common_list_budget I X Y v ω)
  rw [expectReal_const, expectReal_add, expected_rootBoundaryCoinCount] at h
  linarith

theorem softVigoda_contraction_of_hard_estimate [Nonempty V] [Nonempty C]
    (I : PinningData V C) (X Y : V → C) (v : V)
    (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) {Δ : ℕ} (hdegree : I.DegreeBound Δ)
    (hconditional : ∀ ω : I.Constraint → Bool,
      ((Fintype.card V : ℝ) * Fintype.card C) *
        (W ham (hardStep (activeHardListInstance I (activatedSet I X ω)) X)
          (hardStep (activeHardListInstance I (activatedSet I Y ω)) Y) - 1) ≤
      (11 / 6 : ℝ) * rootFreeCoinCount I v ω - rootCommonListCount I X Y v ω) :
    W ham (softVigodaKernel I x hx0 hx1 X) (softVigodaKernel I x hx0 hx1 Y) ≤
      1 - ((Fintype.card C : ℝ) - (11 / 6 : ℝ) * (1 - x) * Δ) /
        ((Fintype.card V : ℝ) * Fintype.card C) := by
  let ht : 1 - x ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  let p := commonCoinLaw (K := I.Constraint) (1 - x) ht
  let w (ω : I.Constraint → Bool) := W ham
    (hardStep (activeHardListInstance I (activatedSet I X ω)) X)
    (hardStep (activeHardListInstance I (activatedSet I Y ω)) Y)
  have havg := expectReal_mono p hconditional
  change expectReal p (fun ω => ((Fintype.card V : ℝ) * Fintype.card C) * (w ω - 1)) ≤ _ at havg
  rw [expectReal_mul_const, expectReal_sub, expectReal_const,
    expectReal_sub, expectReal_mul_const] at havg
  have hf : expectReal p (rootFreeCoinCount I v) = I.graph.degree v * (1 - x) :=
    expected_rootFreeCoinCount I v (1 - x) ht
  rw [hf] at havg
  have hl : (Fintype.card C : ℝ) - (∑ c, (I.boundaryCount v c : ℝ)) * (1 - x) ≤
      expectReal p (rootCommonListCount I X Y v) :=
    expected_rootCommonListCount_lower I X Y v (1 - x) ht
  have hd : (I.graph.degree v : ℝ) + (∑ c, (I.boundaryCount v c : ℝ)) ≤ Δ := by
    exact_mod_cast hdegree v
  have hb : 0 ≤ ∑ c, (I.boundaryCount v c : ℝ) := Finset.sum_nonneg (fun c _ => Nat.cast_nonneg _)
  have hdeg : 0 ≤ (I.graph.degree v : ℝ) := Nat.cast_nonneg _
  have ht0 : 0 ≤ 1 - x := ht.1
  have hsum : (I.graph.degree v : ℝ) * (1 - x) +
      (∑ c, (I.boundaryCount v c : ℝ)) * (1 - x) ≤ (Δ : ℝ) * (1 - x) := by
    linarith [mul_le_mul_of_nonneg_right hd ht0]
  have hnq : 0 < (Fintype.card V : ℝ) * (Fintype.card C : ℝ) := by
    exact mul_pos (by exact_mod_cast Fintype.card_pos (α := V))
      (by exact_mod_cast Fintype.card_pos (α := C))
  have htarget : expectReal p w ≤
      1 - ((Fintype.card C : ℝ) - (11 / 6 : ℝ) * (1 - x) * Δ) /
        ((Fintype.card V : ℝ) * Fintype.card C) := by
    have hcancel : ((Fintype.card V : ℝ) * Fintype.card C) *
        (1 - ((Fintype.card C : ℝ) - (11 / 6 : ℝ) * (1 - x) * Δ) /
          ((Fintype.card V : ℝ) * Fintype.card C)) =
        ((Fintype.card V : ℝ) * Fintype.card C) -
          ((Fintype.card C : ℝ) - (11 / 6 : ℝ) * (1 - x) * Δ) := by
      field_simp
    nlinarith [mul_nonneg hb ht0]
  exact (softVigoda_W_le_average I X Y x hx0 hx1).trans htarget

end
end ZeroFreeness

end

section
set_option autoImplicit true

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

theorem active_union_root_adj_iff_coin (I : PinningData V C) (X Y : V → C)
    (ω : I.Constraint → Bool) (v : V) (u : I.graph.neighborSet v)
    (hroot : X v ≠ Y v) (hagree : X u.1 = Y u.1) :
    ((activeGraph I (activatedSet I X ω)) ⊔ (activeGraph I (activatedSet I Y ω))).Adj v u.1 ↔
      ω (rootFreeConstraint I v u) = true := by
  change (activeGraph I (activatedSet I X ω)).Adj v u.1 ∨
      (activeGraph I (activatedSet I Y ω)).Adj v u.1 ↔ _
  rw [activeGraph_root_adj_iff, activeGraph_root_adj_iff,
    mem_activatedSet, mem_activatedSet]
  have hs : I.constraintSatisfied X (rootFreeConstraint I v u) ∨
      I.constraintSatisfied Y (rootFreeConstraint I v u) := by
    change X v ≠ X u.1 ∨ Y v ≠ Y u.1
    by_cases h : X v = X u.1
    · right
      intro hy
      exact hroot (h.trans (hagree.trans hy.symm))
    · exact Or.inl h
  tauto

theorem union_active_degree_eq_coin_count (I : PinningData V C) (X Y : V → C)
    (ω : I.Constraint → Bool) (v : V) (hroot : X v ≠ Y v)
    (hagree : ∀ u, u ≠ v → X u = Y u) :
    ((((activeGraph I (activatedSet I X ω)) ⊔
      (activeGraph I (activatedSet I Y ω))).degree v) : ℝ) = rootFreeCoinCount I v ω := by
  let H := (activeGraph I (activatedSet I X ω)) ⊔ (activeGraph I (activatedSet I Y ω))
  have hle : H ≤ I.graph := sup_le
    (activeGraph_le_original I _) (activeGraph_le_original I _)
  let e : H.neighborSet v ≃
      {u : I.graph.neighborSet v // ω (rootFreeConstraint I v u) = true} :=
    { toFun := fun u => ⟨⟨u.1, hle u.2⟩,
        (active_union_root_adj_iff_coin I X Y ω v ⟨u.1, hle u.2⟩ hroot
          (hagree u.1 (hle u.2).ne.symm)).mp u.2⟩
      invFun := fun u => ⟨u.1.1,
        (active_union_root_adj_iff_coin I X Y ω v u.1 hroot
          (hagree u.1.1 u.1.2.ne.symm)).mpr u.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hc := Fintype.card_congr e
  change (H.degree v : ℝ) = _
  rw [← SimpleGraph.card_neighborSet_eq_degree, hc]
  simp only [Fintype.card_subtype, Finset.natCast_card_filter, rootFreeCoinCount]

end
end ZeroFreeness

end

section
set_option autoImplicit true

namespace PottsCI

open Finset

attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false

variable {V : Type*} {C : Type*}
variable [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]

structure PartialColouring (V C : Type*) [DecidableEq V] where
  domain : Finset V
  colour : domain → C

namespace PartialColouring

variable (tau : PartialColouring V C)

def freeSet : Set V := {v | v ∉ tau.domain}

abbrev FreeVertex := tau.freeSet

def extend (sigma : tau.FreeVertex → C) (v : V) : C :=
  if h : v ∈ tau.domain then tau.colour ⟨v, h⟩ else sigma ⟨v, h⟩

@[simp]
lemma extend_of_mem (sigma : tau.FreeVertex → C) {v : V} (hv : v ∈ tau.domain) :
    tau.extend sigma v = tau.colour ⟨v, hv⟩ := by
  simp only [extend, hv, ↓reduceDIte]

@[simp]
lemma extend_of_not_mem (sigma : tau.FreeVertex → C) {v : V} (hv : v ∉ tau.domain) :
    tau.extend sigma v = sigma ⟨v, hv⟩ := by
  simp only [extend, hv, ↓reduceDIte]

def Extends (sigma : V → C) : Prop :=
  ∀ v (hv : v ∈ tau.domain), sigma v = tau.colour ⟨v, hv⟩

def restrictFree (sigma : V → C) : tau.FreeVertex → C := fun v ↦ sigma v.1

@[simp]
lemma restrictFree_extend (sigma : tau.FreeVertex → C) :
    tau.restrictFree (tau.extend sigma) = sigma := by
  funext v
  exact tau.extend_of_not_mem sigma v.2

lemma extend_extends (sigma : tau.FreeVertex → C) : tau.Extends (tau.extend sigma) := by
  intro v hv
  exact tau.extend_of_mem sigma hv

lemma extend_restrictFree {sigma : V → C} (hsigma : tau.Extends sigma) :
    tau.extend (tau.restrictFree sigma) = sigma := by
  funext v
  by_cases hv : v ∈ tau.domain
  · rw [tau.extend_of_mem _ hv, hsigma v hv]
  · rw [tau.extend_of_not_mem _ hv]
    rfl

def extensionEquiv : (tau.FreeVertex → C) ≃ {sigma : V → C // tau.Extends sigma} where
  toFun := fun sigma ↦ ⟨tau.extend sigma, tau.extend_extends sigma⟩
  invFun := fun sigma ↦ tau.restrictFree sigma.1
  left_inv := tau.restrictFree_extend
  right_inv := fun sigma ↦ by
    apply Subtype.ext
    exact tau.extend_restrictFree sigma.2

def freeGraph (G : SimpleGraph V) : SimpleGraph tau.FreeVertex :=
  G.induce tau.freeSet

noncomputable def pinnedNeighbours (G : SimpleGraph V) (u : tau.FreeVertex) : Finset tau.domain :=
  Finset.univ.filter fun v ↦ G.Adj u.1 v.1

noncomputable def boundaryCount (G : SimpleGraph V) (u : tau.FreeVertex) (c : C) : ℕ :=
  (tau.pinnedNeighbours G u).filter (fun v ↦ tau.colour v = c) |>.card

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

lemma degreeBound_of_original (G : SimpleGraph V) {Δ : ℕ}
    (hdegree : ∀ v, G.degree v ≤ Δ) : (tau.toPinningData G).DegreeBound Δ := by
  intro u
  rw [tau.constraintDegree_eq_degree G u]
  exact hdegree u.1

def sameColour (sigma : tau.FreeVertex → C) (e : Sym2 tau.FreeVertex) : Prop :=
  Sym2.lift
    ⟨fun u v ↦ sigma u = sigma v, fun u v ↦ by simp only [eq_comm]⟩ e

@[simp]
lemma sameColour_mk (sigma : tau.FreeVertex → C) (u v : tau.FreeVertex) :
    tau.sameColour sigma s(u, v) ↔ sigma u = sigma v := by
  rfl

noncomputable def freeConflictCount (G : SimpleGraph V) (sigma : tau.FreeVertex → C) : ℕ :=
  ((tau.freeGraph G).edgeFinset.filter (tau.sameColour sigma)).card

noncomputable def boundaryConflictCount (G : SimpleGraph V) (sigma : tau.FreeVertex → C) : ℕ :=
  ∑ u, tau.boundaryCount G u (sigma u)

lemma edgeFactor_eq_of_sameColour (x : ℝ) (sigma : tau.FreeVertex → C)
    (e : Sym2 tau.FreeVertex) :
    PinningData.edgeFactor x sigma e = if tau.sameColour sigma e then x else 1 := by
  induction e using Sym2.ind with
  | _ u v =>
      by_cases h : sigma u = sigma v <;> simp only [PinningData.edgeFactor_mk, h, ↓reduceIte,
          sameColour, Sym2.lift_mk]

lemma prod_edgeFactor_eq_pow (G : SimpleGraph V) (x : ℝ)
    (sigma : tau.FreeVertex → C) :
    (∏ e ∈ (tau.freeGraph G).edgeFinset, PinningData.edgeFactor x sigma e) =
      x ^ tau.freeConflictCount G sigma := by
  let S := (tau.freeGraph G).edgeFinset
  have hprod : ∀ T : Finset (Sym2 tau.FreeVertex),
      (∏ e ∈ T, PinningData.edgeFactor x sigma e) =
        x ^ (T.filter (tau.sameColour sigma)).card := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp only [prod_empty, filter_empty, card_empty, pow_zero]
    | @insert e T he ih =>
      by_cases hsame : tau.sameColour sigma e
      · have hefilter : e ∉ T.filter (tau.sameColour sigma) :=
          fun he' ↦ he (Finset.mem_filter.mp he').1
        have hcard : ((insert e T).filter (tau.sameColour sigma)).card =
            (T.filter (tau.sameColour sigma)).card + 1 := by
          rw [Finset.filter_insert]
          simp only [hsame, ↓reduceIte, hefilter, not_false_eq_true, card_insert_of_notMem,
              Nat.add_left_cancel_iff]
        rw [Finset.prod_insert he, ih, tau.edgeFactor_eq_of_sameColour x sigma e,
          if_pos hsame, hcard, pow_succ]
        ring
      · have hcard : ((insert e T).filter (tau.sameColour sigma)).card =
            (T.filter (tau.sameColour sigma)).card := by
          rw [Finset.filter_insert]
          simp only [hsame, ↓reduceIte]
        rw [Finset.prod_insert he, ih, tau.edgeFactor_eq_of_sameColour x sigma e,
          if_neg hsame, one_mul, hcard]
  exact hprod S

lemma childWeight_eq_pow (G : SimpleGraph V) (x : ℝ)
    (sigma : tau.FreeVertex → C) :
    (tau.toPinningData G).weight x sigma =
      x ^ tau.boundaryConflictCount G sigma * x ^ tau.freeConflictCount G sigma := by
  unfold PinningData.weight boundaryConflictCount
  change (∏ u, x ^ tau.boundaryCount G u (sigma u)) *
      (∏ e ∈ (tau.freeGraph G).edgeFinset, PinningData.edgeFactor x sigma e) = _
  rw [Finset.prod_pow_eq_pow_sum, tau.prod_edgeFactor_eq_pow G x sigma]

def pinnedEdge (e : Sym2 V) : Prop :=
  Sym2.lift
    ⟨fun u v ↦ u ∈ tau.domain ∧ v ∈ tau.domain,
      fun u v ↦ by simp only [and_comm]⟩ e

def freeEdge (e : Sym2 V) : Prop :=
  Sym2.lift
    ⟨fun u v ↦ u ∉ tau.domain ∧ v ∉ tau.domain,
      fun u v ↦ by simp only [and_comm]⟩ e

def crossingEdge (e : Sym2 V) : Prop :=
  Sym2.lift
    ⟨fun u v ↦
        (u ∉ tau.domain ∧ v ∈ tau.domain) ∨
          (u ∈ tau.domain ∧ v ∉ tau.domain),
      fun u v ↦ by aesop⟩ e

def fullSameColour (rho : V → C) (e : Sym2 V) : Prop :=
  Sym2.lift
    ⟨fun u v ↦ rho u = rho v, fun u v ↦ by simp only [eq_comm]⟩ e

def pinnedSameColour (e : Sym2 V) : Prop :=
  Sym2.lift
    ⟨fun u v ↦ ∃ hu : u ∈ tau.domain, ∃ hv : v ∈ tau.domain,
        tau.colour ⟨u, hu⟩ = tau.colour ⟨v, hv⟩,
      fun u v ↦ by
        apply propext
        constructor
        · rintro ⟨hu, hv, h⟩
          exact ⟨hv, hu, h.symm⟩
        · rintro ⟨hv, hu, h⟩
          exact ⟨hu, hv, h.symm⟩⟩ e

@[simp] lemma pinnedEdge_mk (u v : V) :
    tau.pinnedEdge s(u, v) ↔ u ∈ tau.domain ∧ v ∈ tau.domain := by rfl

@[simp] lemma freeEdge_mk (u v : V) :
    tau.freeEdge s(u, v) ↔ u ∉ tau.domain ∧ v ∉ tau.domain := by rfl

@[simp] lemma crossingEdge_mk (u v : V) :
    tau.crossingEdge s(u, v) ↔
      (u ∉ tau.domain ∧ v ∈ tau.domain) ∨
        (u ∈ tau.domain ∧ v ∉ tau.domain) := by rfl

@[simp] lemma fullSameColour_mk (rho : V → C) (u v : V) :
    fullSameColour rho s(u, v) ↔ rho u = rho v := by rfl

@[simp] lemma pinnedSameColour_mk (u v : V) :
    tau.pinnedSameColour s(u, v) ↔
      ∃ hu : u ∈ tau.domain, ∃ hv : v ∈ tau.domain,
        tau.colour ⟨u, hu⟩ = tau.colour ⟨v, hv⟩ := by rfl

noncomputable def fullConflictEdges (G : SimpleGraph V) (sigma : tau.FreeVertex → C) :
    Finset (Sym2 V) :=
  G.edgeFinset.filter (fullSameColour (tau.extend sigma))

noncomputable def pinnedConflictEdges (G : SimpleGraph V) : Finset (Sym2 V) :=
  G.edgeFinset.filter tau.pinnedSameColour

noncomputable def crossingConflictEdges (G : SimpleGraph V)
    (sigma : tau.FreeVertex → C) : Finset (Sym2 V) :=
  (tau.fullConflictEdges G sigma).filter tau.crossingEdge

noncomputable def originalFreeConflictEdges (G : SimpleGraph V)
    (sigma : tau.FreeVertex → C) : Finset (Sym2 V) :=
  (tau.fullConflictEdges G sigma).filter tau.freeEdge

noncomputable def boundaryConflictPairs (G : SimpleGraph V)
    (sigma : tau.FreeVertex → C) : Finset (Σ _u : tau.FreeVertex, tau.domain) :=
  Finset.univ.sigma fun u ↦
    (tau.pinnedNeighbours G u).filter (fun v ↦ tau.colour v = sigma u)

lemma card_boundaryConflictPairs (G : SimpleGraph V) (sigma : tau.FreeVertex → C) :
    (tau.boundaryConflictPairs G sigma).card = tau.boundaryConflictCount G sigma := by
  rw [boundaryConflictPairs, Finset.card_sigma]
  simp only [boundaryConflictCount, boundaryCount]

lemma card_boundaryConflictPairs_eq_crossing (G : SimpleGraph V)
    (sigma : tau.FreeVertex → C) :
    (tau.boundaryConflictPairs G sigma).card =
      (tau.crossingConflictEdges G sigma).card := by
  apply Finset.card_bij
      (fun z _ ↦ s((z.1 : V), (z.2 : V)))
  · rintro ⟨u, v⟩ huv
    simp only [boundaryConflictPairs, Finset.mem_sigma, Finset.mem_univ, true_and,
      Finset.mem_filter] at huv
    rcases huv with ⟨hvu, hcolour⟩
    have hadj : G.Adj u.1 v.1 := by
      simpa only [pinnedNeighbours, univ_eq_attach, mem_filter, mem_attach, true_and] using hvu
    have hfree : u.1 ∉ tau.domain := u.2
    have hpinned : v.1 ∈ tau.domain := v.2
    have hsame : tau.extend sigma u.1 = tau.extend sigma v.1 := by
      rw [tau.extend_of_not_mem sigma hfree, tau.extend_of_mem sigma hpinned]
      exact hcolour.symm
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
    · rw [SimpleGraph.mem_edgeFinset]
      exact (SimpleGraph.mem_edgeSet G).mpr hadj
    · exact hsame
    · exact Or.inl ⟨hfree, hpinned⟩
  · rintro ⟨u, v⟩ huv ⟨u', v'⟩ huv' heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · cases u with
      | mk u hufree =>
        cases u' with
        | mk u' hu'free =>
          cases v with
          | mk v hvpin =>
            cases v' with
            | mk v' hv'pin =>
              have huu : (⟨u, hufree⟩ : tau.FreeVertex) = ⟨u', hu'free⟩ :=
                Subtype.ext hu
              have hvv : (⟨v, hvpin⟩ : tau.domain) = ⟨v', hv'pin⟩ :=
                Subtype.ext hv
              cases huu
              cases hvv
              rfl
    · have hufree : u.1 ∉ tau.domain := u.2
      have hv'pin : v'.1 ∈ tau.domain := v'.2
      exact False.elim (hufree (hu.symm ▸ hv'pin))
  · intro e he
    induction e using Sym2.ind with
    | _ a b =>
      simp only [crossingConflictEdges, fullConflictEdges, Finset.mem_filter] at he
      rcases he with ⟨⟨hedge, hsame⟩, hcross⟩
      rw [tau.crossingEdge_mk] at hcross
      rw [fullSameColour_mk] at hsame
      have hadj : G.Adj a b := by
        simpa only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] using hedge
      rcases hcross with ⟨hafree, hbpin⟩ | ⟨hapin, hbfree⟩
      · let u : tau.FreeVertex := ⟨a, hafree⟩
        let v : tau.domain := ⟨b, hbpin⟩
        have hcolour : tau.colour v = sigma u := by
          simpa only [tau.extend_of_mem sigma hbpin,
              tau.extend_of_not_mem sigma hafree] using hsame.symm
        refine ⟨⟨u, v⟩, ?_, rfl⟩
        simp only [boundaryConflictPairs, pinnedNeighbours, univ_eq_attach, mem_sigma, mem_univ,
          mem_filter, mem_attach, hadj, and_self, hcolour, u, v]
      · let u : tau.FreeVertex := ⟨b, hbfree⟩
        let v : tau.domain := ⟨a, hapin⟩
        have hcolour : tau.colour v = sigma u := by
          simpa only [tau.extend_of_mem sigma hapin, tau.extend_of_not_mem sigma hbfree] using hsame
        refine ⟨⟨u, v⟩, ?_, ?_⟩
        · simp only [boundaryConflictPairs, pinnedNeighbours, univ_eq_attach, mem_sigma, mem_univ,
            mem_filter, mem_attach, hadj.symm, and_self, hcolour, u, v]
        · exact Sym2.eq_iff.mpr (Or.inr ⟨rfl, rfl⟩)

lemma card_originalFreeConflictEdges (G : SimpleGraph V)
    (sigma : tau.FreeVertex → C) :
    (tau.originalFreeConflictEdges G sigma).card = tau.freeConflictCount G sigma := by
  symm
  apply Finset.card_bij
      (fun e _ ↦ (Function.Embedding.subtype (fun x => x ∈ tau.freeSet)).sym2Map e)
  · intro e he
    induction e using Sym2.ind with
    | _ u v =>
      simp only [Finset.mem_filter] at he
      rcases he with ⟨hedge, hsame⟩
      have hadjFree : (tau.freeGraph G).Adj u v :=
        (SimpleGraph.mem_edgeSet _).mp ((SimpleGraph.mem_edgeFinset).mp hedge)
      have hadj : G.Adj u.1 v.1 := hadjFree
      have hfull : tau.extend sigma u.1 = tau.extend sigma v.1 := by
        rw [tau.extend_of_not_mem sigma u.2, tau.extend_of_not_mem sigma v.2]
        exact hsame
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
      · rw [SimpleGraph.mem_edgeFinset]
        exact (SimpleGraph.mem_edgeSet G).mpr hadj
      · exact hfull
      · exact ⟨u.2, v.2⟩
  · intro e he e' he' heq
    exact (Function.Embedding.sym2Map (Function.Embedding.subtype (fun x => x ∈ tau.freeSet))).injective heq
  · intro e he
    induction e using Sym2.ind with
    | _ a b =>
      simp only [originalFreeConflictEdges, fullConflictEdges, Finset.mem_filter] at he
      rcases he with ⟨⟨hedge, hsame⟩, hfree⟩
      rw [tau.freeEdge_mk] at hfree
      rw [fullSameColour_mk] at hsame
      rcases hfree with ⟨hafree, hbfree⟩
      let u : tau.FreeVertex := ⟨a, hafree⟩
      let v : tau.FreeVertex := ⟨b, hbfree⟩
      have hadj : (tau.freeGraph G).Adj u v := by
        exact (SimpleGraph.mem_edgeSet G).mp ((SimpleGraph.mem_edgeFinset).mp hedge)
      have hcolour : sigma u = sigma v := by
        simpa only [tau.extend_of_not_mem sigma hafree,
            tau.extend_of_not_mem sigma hbfree] using hsame
      refine ⟨s(u, v), ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨
        ((SimpleGraph.mem_edgeFinset).mpr ((SimpleGraph.mem_edgeSet _).mpr hadj)), hcolour⟩

lemma pinned_part_eq (G : SimpleGraph V) (sigma : tau.FreeVertex → C) :
    (tau.fullConflictEdges G sigma).filter tau.pinnedEdge = tau.pinnedConflictEdges G := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    by_cases hu : u ∈ tau.domain <;> by_cases hv : v ∈ tau.domain <;>
      simp only [fullConflictEdges, mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
          fullSameColour_mk, extend, hu, ↓reduceDIte, hv, pinnedEdge_mk, and_self, and_true,
          pinnedConflictEdges, pinnedSameColour_mk, exists_true_left, and_false, IsEmpty.exists_iff,
          exists_const]

lemma conflictEdges_partition (G : SimpleGraph V) (sigma : tau.FreeVertex → C) :
    (tau.fullConflictEdges G sigma).card =
      (tau.pinnedConflictEdges G).card +
        (tau.crossingConflictEdges G sigma).card +
        (tau.originalFreeConflictEdges G sigma).card := by
  let S := tau.fullConflictEdges G sigma
  have hfree :
      (S.filter (fun e ↦ ¬ tau.pinnedEdge e)).filter tau.freeEdge =
        S.filter tau.freeEdge := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      by_cases hu : u ∈ tau.domain <;> by_cases hv : v ∈ tau.domain <;>
        simp only [mem_filter, pinnedEdge_mk, hu, hv, and_self, not_true_eq_false, and_false,
            freeEdge_mk, not_false_eq_true, and_true]
  have hcross :
      (S.filter (fun e ↦ ¬ tau.pinnedEdge e)).filter (fun e ↦ ¬ tau.freeEdge e) =
        S.filter tau.crossingEdge := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      by_cases hu : u ∈ tau.domain <;> by_cases hv : v ∈ tau.domain <;>
        simp only [mem_filter, pinnedEdge_mk, hu, hv, and_self, not_true_eq_false, and_false,
            freeEdge_mk, not_false_eq_true, and_true, crossingEdge_mk, or_self, or_true, or_false]
  have hfirst := Finset.card_filter_add_card_filter_not
    (s := S) (p := tau.pinnedEdge)
  have hsecond := Finset.card_filter_add_card_filter_not
    (s := S.filter (fun e ↦ ¬ tau.pinnedEdge e)) (p := tau.freeEdge)
  rw [hfree, hcross] at hsecond
  rw [← tau.pinned_part_eq G sigma]
  change S.card = (S.filter tau.pinnedEdge).card +
    (S.filter tau.crossingEdge).card + (S.filter tau.freeEdge).card
  omega

noncomputable def fullConflictCount (G : SimpleGraph V)
    (sigma : tau.FreeVertex → C) : ℕ :=
  (tau.fullConflictEdges G sigma).card

noncomputable def pinnedConflictCount (G : SimpleGraph V) : ℕ :=
  (tau.pinnedConflictEdges G).card

lemma fullConflictCount_add (G : SimpleGraph V) (sigma : tau.FreeVertex → C) :
    tau.fullConflictCount G sigma =
      tau.pinnedConflictCount G + tau.boundaryConflictCount G sigma +
        tau.freeConflictCount G sigma := by
  have hpartition := tau.conflictEdges_partition G sigma
  have hboundary : (tau.crossingConflictEdges G sigma).card =
      tau.boundaryConflictCount G sigma := by
    rw [← tau.card_boundaryConflictPairs_eq_crossing G sigma,
      tau.card_boundaryConflictPairs G sigma]
  have hfree : (tau.originalFreeConflictEdges G sigma).card =
      tau.freeConflictCount G sigma := tau.card_originalFreeConflictEdges G sigma
  unfold fullConflictCount pinnedConflictCount
  omega

end PartialColouring

end PottsCI

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts

open Finset PottsCI

attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false

variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]

lemma card_hardList_of_succ_le (I : PinningData V C) {Δ : ℕ}
    (hdegree : I.DegreeBound Δ) (hcolours : Δ + 1 ≤ Fintype.card C) (u : V) :
    I.graph.degree u + 1 ≤ (I.hardList u).card := by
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
  unfold PinningData.constraintDegree at htotal
  unfold PinningData.hardList
  omega

lemma exists_hardAdmissible_of_succ_le [Nonempty C] (I : PinningData V C) {Δ : ℕ}
    (hdegree : I.DegreeBound Δ) (hcolours : Δ + 1 ≤ Fintype.card C) :
    ∃ sigma : V → C, I.HardAdmissible sigma := by
  obtain ⟨sigma, hproper, hlist⟩ := PinningData.exists_proper_listColoring I.graph I.hardList
    (card_hardList_of_succ_le I hdegree hcolours)
  refine ⟨sigma, hproper, fun u => ?_⟩
  exact (Finset.mem_filter.mp (hlist u)).2

lemma partition_zero_pos_of_succ_le [Nonempty C] (I : PinningData V C) {Δ : ℕ}
    (hdegree : I.DegreeBound Δ) (hcolours : Δ + 1 ≤ Fintype.card C) :
    0 < I.partition 0 := by
  obtain ⟨sigma, hsigma⟩ := exists_hardAdmissible_of_succ_le I hdegree hcolours
  have hweight : I.weight 0 sigma = 1 := by
    rw [I.weight_zero_eq, if_pos hsigma]
  have hle : I.weight 0 sigma ≤ I.partition 0 :=
    Finset.single_le_sum (f := fun eta => I.weight 0 eta)
      (fun eta _ => I.weight_nonneg le_rfl eta) (Finset.mem_univ sigma)
  rw [hweight] at hle
  linarith

lemma partition_pos_of_succ_le [Nonempty C] (I : PinningData V C) {Δ : ℕ} {x : ℝ}
    (hx : 0 ≤ x) (hdegree : I.DegreeBound Δ) (hcolours : Δ + 1 ≤ Fintype.card C) :
    0 < I.partition x := by
  rcases eq_or_lt_of_le hx with hzero | hpos
  · rw [← hzero]
    exact partition_zero_pos_of_succ_le I hdegree hcolours
  · exact I.partition_pos_of_parameter_pos hpos

end ZeroFreeness.Potts

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts

open scoped BigOperators
open PottsCI Finset

attribute [local instance] Classical.propDecidable

noncomputable section

variable {V C : Type*} [Fintype V] [Fintype C]

end

end ZeroFreeness.Potts

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts
open PottsCI PottsCI.Vigoda
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]

def boundaryIndexEmbedding (I : PinningData V C) (r : V) (a : C) (u : V) (c : C) :
    Fin (I.boundaryCount u c) ↪ Fin ((addBoundary I r a).boundaryCount u c) :=
  Fin.castLEEmb (by simp only [addBoundary_count]; omega)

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

section
set_option autoImplicit true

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

theorem map_commonCoinLaw_embedding (e : K ↪ L) (t : ℝ) (ht : t ∈ Set.Icc 0 1) :
    mapLaw (commonCoinLaw (K := L) t ht) (fun ω k => ω (e k)) =
      commonCoinLaw (K := K) t ht :=
  map_productLaw_embedding (fun _ : L => bernoulliLaw t ht) e

end
end ZeroFreeness

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts
open PottsCI PottsCI.Vigoda PottsCI.FinDist
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]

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

theorem softVigodaKernel_addBoundary_W_le [Nonempty V] [Nonempty C]
    (I : PinningData V C) (r : V) (a : C) (X : V → C)
    (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    W ham (softVigodaKernel I x hx0 hx1 X)
      (softVigodaKernel (addBoundary I r a) x hx0 hx1 X) ≤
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
  rw [softVigodaKernel_eq_coin_mixture, softVigodaKernel_eq_coin_mixture]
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

theorem softVigodaKernel_addBoundary_W_le_reverse [Nonempty V] [Nonempty C]
    (I : PinningData V C) (r : V) (a : C) (X : V → C)
    (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    W ham (softVigodaKernel (addBoundary I r a) x hx0 hx1 X)
      (softVigodaKernel I x hx0 hx1 X) ≤
        (1 - x) / ((Fintype.card V : ℝ) * (Fintype.card C : ℝ)) := by
  rw [W_ham_comm]
  exact softVigodaKernel_addBoundary_W_le I r a X x hx0 hx1

end
end ZeroFreeness.Potts

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts

open PottsCI PottsCI.FinDist PottsCI.Vigoda
attribute [local instance] Classical.propDecidable

noncomputable section

local instance (priority := 2000) (α : Type*) : DecidableEq α := Classical.decEq α

variable {V C : Type*} [Fintype V] [Fintype C]

theorem softVigodaKernel_addBoundarySet_W_le [Nonempty V] [Nonempty C]
    (I : PinningData V C) (S : Finset V) (a : C) (X : V → C)
    (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    W ham (softVigodaKernel (addBoundarySet I S a) x hx0 hx1 X)
      (softVigodaKernel I x hx0 hx1 X) ≤
        (1 - x) * S.card / ((Fintype.card V : ℝ) * Fintype.card C) := by
  induction S using Finset.induction_on with
  | empty => simp only [addBoundarySet_empty, W_self ham_nonneg ham_self, Finset.card_empty,
      CharP.cast_eq_zero, mul_zero, zero_div, Std.le_refl]
  | @insert u S hu ih =>
    rw [addBoundarySet_insert I S u a hu]
    calc
      _ ≤ W ham
          (softVigodaKernel (addBoundary (addBoundarySet I S a) u a) x hx0 hx1 X)
          (softVigodaKernel (addBoundarySet I S a) x hx0 hx1 X) +
          W ham (softVigodaKernel (addBoundarySet I S a) x hx0 hx1 X)
            (softVigodaKernel I x hx0 hx1 X) :=
        W_triangle ham_nonneg ham_nonneg ham_nonneg ham_triangle _ _ _
      _ ≤ (1 - x) / ((Fintype.card V : ℝ) * Fintype.card C) +
          (1 - x) * S.card / ((Fintype.card V : ℝ) * Fintype.card C) :=
        add_le_add (softVigodaKernel_addBoundary_W_le_reverse
          (addBoundarySet I S a) u a X x hx0 hx1) ih
      _ = _ := by rw [Finset.card_insert_of_notMem hu, Nat.cast_add, Nat.cast_one]; ring

end

end ZeroFreeness.Potts

end

section
set_option autoImplicit true

namespace PottsCI
namespace Vigoda

open FinDist

variable {V : Type*} {C : Type*}
variable [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]

private def reverseCoupling {S : Type*} [Fintype S]
    {mu nu : FinDist S} (gamma : FinDist.Coupling mu nu) :
    FinDist.Coupling nu mu where
  w := fun y x => gamma.w x y
  nonneg := fun y x => gamma.nonneg x y
  sum_row := gamma.sum_col
  sum_col := gamma.sum_row

private lemma reverseCoupling_cost {S : Type*} [Fintype S]
    {mu nu : FinDist S} {d : S → S → ℝ}
    (hsymm : ∀ x y, d x y = d y x) (gamma : FinDist.Coupling mu nu) :
    (reverseCoupling gamma).cost d = gamma.cost d := by
  unfold FinDist.Coupling.cost reverseCoupling
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  rw [hsymm y x]

private lemma W_comm_of_comm {S : Type*} [Fintype S]
    {d : S → S → ℝ} (hd : ∀ x y, 0 ≤ d x y)
    (hsymm : ∀ x y, d x y = d y x) (mu nu : FinDist S) :
    W d mu nu = W d nu mu := by
  apply le_antisymm
  · apply le_W
    intro gamma
    calc
      W d mu nu ≤ (reverseCoupling gamma).cost d := W_le_cost hd _
      _ = gamma.cost d := reverseCoupling_cost hsymm gamma
  · apply le_W
    intro gamma
    calc
      W d nu mu ≤ (reverseCoupling gamma).cost d := W_le_cost hd _
      _ = gamma.cost d := reverseCoupling_cost hsymm gamma

theorem child_middle_of_component_input
    (KChild KMiddle : (V → C) → FinDist (V → C))
    (piChild piMiddle : FinDist (V → C))
    (hpiChild : IsStationary KChild piChild)
    (hpiMiddle : IsStationary KMiddle piMiddle)
    {kappa D : ℝ} (hkappa_pos : 0 < kappa) (hkappa_le_one : kappa ≤ 1)
    (hcomponent : ∀ X Y : V → C, hamCard X Y = 1 →
      W ham (KChild X) (KChild Y) ≤ 1 - kappa)
    (hrow : ∀ X, W ham (KChild X) (KMiddle X) ≤ D) :
    W ham piChild piMiddle ≤ D / kappa := by
  have hcontraction : ∀ alpha beta : FinDist (V → C),
      W ham (alpha.bind KChild) (beta.bind KChild) ≤
        (1 - kappa) * W ham alpha beta := by
    intro alpha beta
    exact W_ham_bind_contract KChild (sub_nonneg.mpr hkappa_le_one)
      hcomponent alpha beta
  have hcomparison := stationary_comparison ham_nonneg ham_triangle
    KChild KMiddle piChild piMiddle hpiChild hpiMiddle
    (sub_nonneg.mpr hkappa_le_one) (by linarith : 1 - kappa < 1)
    hcontraction hrow
  simpa only [sub_sub_cancel] using hcomparison

theorem two_children_of_component_inputs
    (KChildA KChildB KMiddle : (V → C) → FinDist (V → C))
    (piChildA piChildB piMiddle : FinDist (V → C))
    (hpiChildA : IsStationary KChildA piChildA)
    (hpiChildB : IsStationary KChildB piChildB)
    (hpiMiddle : IsStationary KMiddle piMiddle)
    {kappa D : ℝ} (hkappa_pos : 0 < kappa) (hkappa_le_one : kappa ≤ 1)
    (hcomponentA : ∀ X Y : V → C, hamCard X Y = 1 →
      W ham (KChildA X) (KChildA Y) ≤ 1 - kappa)
    (hcomponentB : ∀ X Y : V → C, hamCard X Y = 1 →
      W ham (KChildB X) (KChildB Y) ≤ 1 - kappa)
    (hrowA : ∀ X, W ham (KChildA X) (KMiddle X) ≤ D)
    (hrowB : ∀ X, W ham (KChildB X) (KMiddle X) ≤ D) :
    W ham piChildA piChildB ≤ 2 * D / kappa := by
  have hA : W ham piChildA piMiddle ≤ D / kappa :=
    child_middle_of_component_input KChildA KMiddle piChildA piMiddle
      hpiChildA hpiMiddle hkappa_pos hkappa_le_one hcomponentA hrowA
  have hB : W ham piChildB piMiddle ≤ D / kappa :=
    child_middle_of_component_input KChildB KMiddle piChildB piMiddle
      hpiChildB hpiMiddle hkappa_pos hkappa_le_one hcomponentB hrowB
  have htriangle : W ham piChildA piChildB ≤
      W ham piChildA piMiddle + W ham piMiddle piChildB :=
    W_triangle ham_nonneg ham_nonneg ham_nonneg ham_triangle _ _ _
  have hsymm : W ham piMiddle piChildB = W ham piChildB piMiddle :=
    W_comm_of_comm ham_nonneg ham_comm _ _
  rw [hsymm] at htriangle
  calc
    W ham piChildA piChildB
        ≤ W ham piChildA piMiddle + W ham piChildB piMiddle := htriangle
    _ ≤ D / kappa + D / kappa := add_le_add hA hB
    _ = 2 * D / kappa := by ring

theorem nearVigoda_two_children_endgame
    (KChildA KChildB KMiddle : (V → C) → FinDist (V → C))
    (piChildA piChildB piMiddle : FinDist (V → C))
    (hpiChildA : IsStationary KChildA piChildA)
    (hpiChildB : IsStationary KChildB piChildB)
    (hpiMiddle : IsStationary KMiddle piMiddle)
    (theta Delta q n : ℝ)
    (htheta : 0 ≤ theta) (hDelta : 0 ≤ Delta)
    (hq : 0 < q) (hn : 1 ≤ n)
    (hgap : 0 < q - (11 / 6 : ℝ) * theta * Delta)
    (hcomponentA : ∀ X Y : V → C, hamCard X Y = 1 →
      W ham (KChildA X) (KChildA Y) ≤
        1 - (q - (11 / 6 : ℝ) * theta * Delta) / (n * q))
    (hcomponentB : ∀ X Y : V → C, hamCard X Y = 1 →
      W ham (KChildB X) (KChildB Y) ≤
        1 - (q - (11 / 6 : ℝ) * theta * Delta) / (n * q))
    (hrowA : ∀ X, W ham (KChildA X) (KMiddle X) ≤ theta * Delta / (n * q))
    (hrowB : ∀ X, W ham (KChildB X) (KMiddle X) ≤ theta * Delta / (n * q)) :
    W ham piChildA piChildB ≤
      2 * theta * Delta / (q - (11 / 6 : ℝ) * theta * Delta) := by
  have hn_pos : 0 < n := lt_of_lt_of_le zero_lt_one hn
  have hnq_pos : 0 < n * q := mul_pos hn_pos hq
  have hpenalty : 0 ≤ (11 / 6 : ℝ) * theta * Delta :=
    mul_nonneg (mul_nonneg (by norm_num) htheta) hDelta
  have hgap_le_q : q - (11 / 6 : ℝ) * theta * Delta ≤ q := by
    linarith
  have hq_le_nq : q ≤ n * q := by
    nlinarith
  have hkappa_le_one :
      (q - (11 / 6 : ℝ) * theta * Delta) / (n * q) ≤ 1 := by
    rw [div_le_one hnq_pos]
    exact hgap_le_q.trans hq_le_nq
  have hbound := two_children_of_component_inputs
    KChildA KChildB KMiddle piChildA piChildB piMiddle
    hpiChildA hpiChildB hpiMiddle (div_pos hgap hnq_pos) hkappa_le_one
    hcomponentA hcomponentB hrowA hrowB
  have hnq_ne : n * q ≠ 0 := ne_of_gt hnq_pos
  have hgap_ne : q - (11 / 6 : ℝ) * theta * Delta ≠ 0 := ne_of_gt hgap
  calc
    W ham piChildA piChildB
        ≤ 2 * (theta * Delta / (n * q)) /
          ((q - (11 / 6 : ℝ) * theta * Delta) / (n * q)) := hbound
    _ = 2 * theta * Delta / (q - (11 / 6 : ℝ) * theta * Delta) := by
      field_simp

end Vigoda
end PottsCI

end

section
set_option autoImplicit true

namespace PottsCI

open Finset Filter Topology

variable {S : Type*} [Fintype S]

namespace FinDist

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

end FinDist

end PottsCI

end

section
set_option autoImplicit true

namespace PottsCI

open Finset Filter Topology

attribute [local instance] Classical.propDecidable

variable {V : Type*} {C : Type*}
variable [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]

namespace PinningData

abbrev NonnegativeParameter : Type := Set.Ici (0 : ℝ)

def hardParameter : NonnegativeParameter := ⟨0, by simp⟩

@[simp]
lemma coe_hardParameter : (hardParameter : ℝ) = 0 := rfl

variable (I : PinningData V C)

noncomputable def nonnegativeWeight (x : NonnegativeParameter) (σ : V → C) : ℝ :=
  I.weight (x : ℝ) σ

noncomputable def nonnegativePartition (x : NonnegativeParameter) : ℝ :=
  I.partition (x : ℝ)

noncomputable def nonnegativeGibbs [Nonempty C] {Δ : ℕ}
    (hdegree : I.DegreeBound Δ) (hcolours : Δ + 2 ≤ Fintype.card C)
    (x : NonnegativeParameter) : FinDist (V → C) :=
  I.gibbs (x : ℝ) x.property (I.partition_pos x.property hdegree hcolours)

noncomputable def hardGibbs [Nonempty C] {Δ : ℕ}
    (hdegree : I.DegreeBound Δ) (hcolours : Δ + 2 ≤ Fintype.card C) :
    FinDist (V → C) :=
  I.gibbs 0 le_rfl (I.partition_zero_pos hdegree hcolours)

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

theorem tendsto_nonnegativeWeight_hard (σ : V → C) :
    Tendsto (fun x : NonnegativeParameter => I.nonnegativeWeight x σ)
      (nhds hardParameter) (nhds (I.weight 0 σ)) := by
  exact (I.continuous_weight σ).continuousAt.comp
    continuous_subtype_val.continuousAt

theorem tendsto_nonnegativePartition_hard :
    Tendsto I.nonnegativePartition (nhds hardParameter) (nhds (I.partition 0)) := by
  exact I.continuous_partition.continuousAt.comp continuous_subtype_val.continuousAt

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

theorem tendsto_nonnegativeGibbs_apply [Nonempty C] {Δ : ℕ}
    (hdegree : I.DegreeBound Δ) (hcolours : Δ + 2 ≤ Fintype.card C)
    (σ : V → C) :
    Tendsto (fun x : NonnegativeParameter => (I.nonnegativeGibbs hdegree hcolours x).w σ)
      (nhds hardParameter) (nhds ((I.hardGibbs hdegree hcolours).w σ)) := by
  have hweight := I.tendsto_nonnegativeWeight_hard σ
  have hpartition := I.tendsto_nonnegativePartition_hard
  convert hweight.div hpartition (I.partition_zero_pos hdegree hcolours).ne' using 1 <;> rfl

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

section
set_option autoImplicit true

namespace ZeroFreeness

open scoped BigOperators
open PottsCI PottsCI.FinDist

attribute [local instance] Classical.propDecidable

noncomputable section

def ciDenominator (q Δ x : ℝ) : ℝ := q - (11 / 6 : ℝ) * (1 - x) * Δ

def ciBound (q Δ x : ℝ) : ℝ := 2 * (1 - x) * Δ / ciDenominator q Δ x

def ciGap (q Δ : ℝ) : ℝ := q / Δ - 11 / 6

theorem ciDenominator_pos_of_strict {q Δ x : ℝ} (hΔ : 0 ≤ Δ)
    (hx : 0 ≤ x) (hq : (11 / 6 : ℝ) * Δ < q) : 0 < ciDenominator q Δ x := by
  unfold ciDenominator
  nlinarith

theorem ciGap_pos {q Δ : ℝ} (hΔ : 0 < Δ) (hq : (11 / 6 : ℝ) * Δ < q) :
    0 < ciGap q Δ := by
  unfold ciGap
  have h := (lt_div_iff₀ hΔ).2 hq
  linarith

theorem ciBound_nonneg {q Δ x : ℝ} (hΔ : 0 ≤ Δ) (hx : x ≤ 1)
    (hden : 0 < ciDenominator q Δ x) : 0 ≤ ciBound q Δ x := by
  unfold ciBound
  exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hx)) hΔ) hden.le

theorem ciBound_le_strict_uniform {q Δ x : ℝ} (hΔ : 0 < Δ)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hq : (11 / 6 : ℝ) * Δ < q) :
    ciBound q Δ x ≤ 2 / ciGap q Δ := by
  have hb : 0 < q - (11 / 6 : ℝ) * Δ := by linarith
  have hd := ciDenominator_pos_of_strict hΔ.le hx.1 hq
  have hbase : q - (11 / 6 : ℝ) * Δ ≤ ciDenominator q Δ x := by
    unfold ciDenominator
    linarith [mul_nonneg hx.1 hΔ.le]
  have hnum : 2 * (1 - x) * Δ ≤ 2 * Δ := by linarith [mul_nonneg hx.1 hΔ.le]
  calc
    ciBound q Δ x ≤ 2 * Δ / ciDenominator q Δ x := by
      exact div_le_div_of_nonneg_right hnum hd.le
    _ ≤ 2 * Δ / (q - (11 / 6 : ℝ) * Δ) :=
      div_le_div_of_nonneg_left (by positivity) hb hbase
    _ = 2 / ciGap q Δ := by
      unfold ciGap
      field_simp

@[simp] theorem ciBound_one (q Δ : ℝ) : ciBound q Δ 1 = 0 := by
  simp only [ciBound, sub_self, mul_zero, zero_mul, zero_div]

theorem ciBound_zero_eq_strict_uniform {q Δ : ℝ} (hΔ : 0 < Δ)
    (hq : (11 / 6 : ℝ) * Δ < q) : ciBound q Δ 0 = 2 / ciGap q Δ := by
  have hg := ciGap_pos hΔ hq
  have hd : q - (11 / 6 : ℝ) * Δ ≠ 0 := ne_of_gt (by linarith)
  unfold ciBound ciDenominator ciGap
  simp only [sub_zero, mul_one]
  field_simp

theorem colours_slack_of_vigoda_line {q Δ : ℕ} (hΔ : 2 ≤ Δ)
    (hq : (11 / 6 : ℝ) * Δ ≤ q) : Δ + 2 ≤ q := by
  by_contra hh
  have hnat : q ≤ Δ + 1 := by omega
  have hreal : (q : ℝ) ≤ (Δ : ℝ) + 1 := by exact_mod_cast hnat
  have hΔreal : (2 : ℝ) ≤ Δ := by exact_mod_cast hΔ
  linarith

variable {V C : Type*} [Fintype V] [Fintype C]

theorem W_ham_eq_zero_of_isEmpty [IsEmpty V] (μ ν : FinDist (V → C)) :
    W ham μ ν = 0 := by
  apply le_antisymm
  · exact W_le_bound ham_nonneg (fun σ τ => by simp only [ham, hamCard, ne_eq, Finset.univ_eq_empty,
      Finset.filter_empty, Finset.card_empty, CharP.cast_eq_zero, Std.le_refl])
  · exact W_nonneg ham_nonneg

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

structure SoftVigodaCouplingInputs [Nonempty V] [Nonempty C]
    (I J M : PinningData V C) (Δ : ℕ) (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) : Prop where
  contraction_left : ∀ σ τ : V → C, hamCard σ τ = 1 →
    W ham (Vigoda.softVigodaKernel I x hx0 hx1 σ)
      (Vigoda.softVigodaKernel I x hx0 hx1 τ) ≤
      1 - ciDenominator (Fintype.card C) Δ x /
        ((Fintype.card V : ℝ) * Fintype.card C)
  contraction_right : ∀ σ τ : V → C, hamCard σ τ = 1 →
    W ham (Vigoda.softVigodaKernel J x hx0 hx1 σ)
      (Vigoda.softVigodaKernel J x hx0 hx1 τ) ≤
      1 - ciDenominator (Fintype.card C) Δ x /
        ((Fintype.card V : ℝ) * Fintype.card C)
  boundary_left : ∀ σ : V → C,
    W ham (Vigoda.softVigodaKernel I x hx0 hx1 σ)
      (Vigoda.softVigodaKernel M x hx0 hx1 σ) ≤
      (1 - x) * Δ / ((Fintype.card V : ℝ) * Fintype.card C)
  boundary_right : ∀ σ : V → C,
    W ham (Vigoda.softVigodaKernel J x hx0 hx1 σ)
      (Vigoda.softVigodaKernel M x hx0 hx1 σ) ≤
      (1 - x) * Δ / ((Fintype.card V : ℝ) * Fintype.card C)

theorem gibbs_ci_of_softVigoda_inputs [Nonempty V] [Nonempty C]
    (I J M : PinningData V C) (Δ : ℕ) (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1)
    (hgap : 0 < ciDenominator (Fintype.card C) Δ x)
    (hinput : SoftVigodaCouplingInputs I J M Δ x hx0 hx1) :
    W ham (I.gibbs x hx0.le (I.partition_pos_of_parameter_pos hx0))
      (J.gibbs x hx0.le (J.partition_pos_of_parameter_pos hx0)) ≤
      ciBound (Fintype.card C) Δ x := by
  have hq : (0 : ℝ) < Fintype.card C := by exact_mod_cast Fintype.card_pos
  have hn : (1 : ℝ) ≤ Fintype.card V := by
    exact_mod_cast (Nat.succ_le_of_lt (Fintype.card_pos (α := V)))
  exact Vigoda.nearVigoda_two_children_endgame
    (Vigoda.softVigodaKernel I x hx0 hx1)
    (Vigoda.softVigodaKernel J x hx0 hx1)
    (Vigoda.softVigodaKernel M x hx0 hx1)
    (I.gibbs x hx0.le (I.partition_pos_of_parameter_pos hx0))
    (J.gibbs x hx0.le (J.partition_pos_of_parameter_pos hx0))
    (M.gibbs x hx0.le (M.partition_pos_of_parameter_pos hx0))
    (Vigoda.softVigodaKernel_stationary I x hx0 hx1)
    (Vigoda.softVigodaKernel_stationary J x hx0 hx1)
    (Vigoda.softVigodaKernel_stationary M x hx0 hx1)
    (1 - x) Δ (Fintype.card C) (Fintype.card V)
    (sub_nonneg.mpr hx1.le) (Nat.cast_nonneg _) hq hn hgap
    hinput.contraction_left hinput.contraction_right hinput.boundary_left hinput.boundary_right

theorem gibbs_ci_of_softVigoda_inputs_le_one [Nonempty V] [Nonempty C]
    (I J M : PinningData V C) (Δ : ℕ) (x : ℝ) (hx0 : 0 < x) (hx1 : x ≤ 1)
    (hgap : 0 < ciDenominator (Fintype.card C) Δ x)
    (hinput : ∀ hx : x < 1, SoftVigodaCouplingInputs I J M Δ x hx0 hx) :
    W ham (I.gibbs x hx0.le (I.partition_pos_of_parameter_pos hx0))
      (J.gibbs x hx0.le (J.partition_pos_of_parameter_pos hx0)) ≤
      ciBound (Fintype.card C) Δ x := by
  rcases lt_or_eq_of_le hx1 with hlt | rfl
  · exact gibbs_ci_of_softVigoda_inputs I J M Δ x hx0 hlt hgap (hinput hlt)
  · rw [W_ham_gibbs_one, ciBound_one]

open Filter Topology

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

theorem hard_ciBound_of_positive_bound [Nonempty C] (I J : PinningData V C)
    {Δ : ℕ} (hΔ : 2 ≤ Δ) (hdegreeI : I.DegreeBound Δ) (hdegreeJ : J.DegreeBound Δ)
    (hq : (11 / 6 : ℝ) * Δ < Fintype.card C)
    (hsoft : ∀ y : PinningData.NonnegativeParameter,
      0 < (y : ℝ) → (y : ℝ) ≤ 1 →
      W ham
        (I.nonnegativeGibbs hdegreeI (colours_slack_of_vigoda_line hΔ hq.le) y)
        (J.nonnegativeGibbs hdegreeJ (colours_slack_of_vigoda_line hΔ hq.le) y) ≤
        ciBound (Fintype.card C) Δ y) :
    W ham
      (I.hardGibbs hdegreeI (colours_slack_of_vigoda_line hΔ hq.le))
      (J.hardGibbs hdegreeJ (colours_slack_of_vigoda_line hΔ hq.le)) ≤
      ciBound (Fintype.card C) Δ 0 := by
  have hΔpos : (0 : ℝ) < Δ := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) hΔ)
  rw [ciBound_zero_eq_strict_uniform hΔpos hq]
  apply I.hard_W_le_of_positive_parameter_bound J hdegreeI hdegreeJ
    (colours_slack_of_vigoda_line hΔ hq.le) hardApproach tendsto_hardApproach
    (Filter.Eventually.of_forall hardApproach_pos)
    (Filter.Eventually.of_forall hardApproach_le_one)
    ham_nonneg ham_self ham_triangle ham_le_card
  intro y hy hy1
  exact (hsoft y hy hy1).trans (ciBound_le_strict_uniform hΔpos ⟨hy.le, hy1⟩ hq)

theorem strict_ci_of_softVigoda_family [Nonempty V] [Nonempty C]
    (I J M : PinningData V C) {Δ : ℕ} (hΔ : 2 ≤ Δ)
    (hdegreeI : I.DegreeBound Δ) (hdegreeJ : J.DegreeBound Δ)
    (hq : (11 / 6 : ℝ) * Δ < Fintype.card C)
    (hinputs : ∀ (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1),
      SoftVigodaCouplingInputs I J M Δ x hx0 hx1)
    (x : PinningData.NonnegativeParameter) (hx1 : (x : ℝ) ≤ 1) :
    W ham
      (I.nonnegativeGibbs hdegreeI (colours_slack_of_vigoda_line hΔ hq.le) x)
      (J.nonnegativeGibbs hdegreeJ (colours_slack_of_vigoda_line hΔ hq.le) x) ≤
      ciBound (Fintype.card C) Δ x := by
  have hsoft : ∀ y : PinningData.NonnegativeParameter,
      0 < (y : ℝ) → (y : ℝ) ≤ 1 →
      W ham
        (I.nonnegativeGibbs hdegreeI (colours_slack_of_vigoda_line hΔ hq.le) y)
        (J.nonnegativeGibbs hdegreeJ (colours_slack_of_vigoda_line hΔ hq.le) y) ≤
        ciBound (Fintype.card C) Δ y := by
    intro y hy hy1
    exact gibbs_ci_of_softVigoda_inputs_le_one I J M Δ y hy hy1
      (ciDenominator_pos_of_strict (Nat.cast_nonneg _) hy.le hq)
      (fun hlt => hinputs y hy hlt)
  rcases eq_or_lt_of_le (show (0 : ℝ) ≤ x from x.property) with hxzero | hxpos
  · have hx : x = PinningData.hardParameter := Subtype.ext hxzero.symm
    subst x
    exact hard_ciBound_of_positive_bound I J hΔ hdegreeI hdegreeJ hq hsoft
  · exact hsoft x hxpos hx1

theorem strict_ci_including_empty [Nonempty C]
    (I J M : PinningData V C) {Δ : ℕ} (hΔ : 2 ≤ Δ)
    (hdegreeI : I.DegreeBound Δ) (hdegreeJ : J.DegreeBound Δ)
    (hq : (11 / 6 : ℝ) * Δ < Fintype.card C)
    (hinputs : ∀ [Nonempty V], ∀ (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1),
      SoftVigodaCouplingInputs I J M Δ x hx0 hx1)
    (x : PinningData.NonnegativeParameter) (hx1 : (x : ℝ) ≤ 1) :
    W ham
      (I.nonnegativeGibbs hdegreeI (colours_slack_of_vigoda_line hΔ hq.le) x)
      (J.nonnegativeGibbs hdegreeJ (colours_slack_of_vigoda_line hΔ hq.le) x) ≤
      ciBound (Fintype.card C) Δ x := by
  by_cases hV : Nonempty V
  · let : Nonempty V := hV
    exact strict_ci_of_softVigoda_family I J M hΔ hdegreeI hdegreeJ hq hinputs x hx1
  · let : IsEmpty V := ⟨fun v => hV ⟨v⟩⟩
    rw [W_ham_eq_zero_of_isEmpty]
    exact ciBound_nonneg (Nat.cast_nonneg _) hx1
      (ciDenominator_pos_of_strict (Nat.cast_nonneg _) x.property hq)

end

end ZeroFreeness

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts

open PottsCI PottsCI.FinDist
attribute [local instance] Classical.propDecidable

noncomputable section

variable {V C : Type*} [Fintype V] [Fintype C] [Nonempty C]

end

end ZeroFreeness.Potts

end

section
set_option autoImplicit true

namespace ZeroFreeness

open scoped BigOperators
open PottsCI PottsCI.FinDist PottsCI.Vigoda
attribute [local instance] Classical.propDecidable

noncomputable section

variable {V C : Type*} [Fintype V] [Fintype C] [Nonempty V] [Nonempty C]

def ConditionalHardCouplingEstimate (I : PinningData V C) : Prop :=
  ∀ (X Y : V → C) (v : V), X v ≠ Y v → (∀ u, u ≠ v → X u = Y u) →
  ∀ ω : I.Constraint → Bool,
    ((Fintype.card V : ℝ) * Fintype.card C) *
      (W ham (hardStep (activeHardListInstance I (activatedSet I X ω)) X)
        (hardStep (activeHardListInstance I (activatedSet I Y ω)) Y) - 1) ≤
    (11 / 6 : ℝ) * rootFreeCoinCount I v ω - rootCommonListCount I X Y v ω

omit [Fintype C] [Nonempty V] [Nonempty C] in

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

theorem soft_adjacent_contraction_of_conditional_hard (I : PinningData V C)
    {Δ : ℕ} (hdegree : I.DegreeBound Δ) (hconditional : ConditionalHardCouplingEstimate I)
    (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) (X Y : V → C) (hXY : hamCard X Y = 1) :
    W ham (softVigodaKernel I x hx0 hx1 X) (softVigodaKernel I x hx0 hx1 Y) ≤
      1 - ciDenominator (Fintype.card C) Δ x /
        ((Fintype.card V : ℝ) * Fintype.card C) := by
  obtain ⟨v, hv, hoff⟩ := exists_unique_disagreement hXY
  exact softVigoda_contraction_of_hard_estimate I X Y v x hx0 hx1 hdegree
    (hconditional X Y v hv hoff)

theorem softVigoda_inputs_of_conditional_hard (I J M : PinningData V C)
    {Δ : ℕ} (hdegreeI : I.DegreeBound Δ) (hdegreeJ : J.DegreeBound Δ)
    (hI : ConditionalHardCouplingEstimate I) (hJ : ConditionalHardCouplingEstimate J)
    (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1)
    (hrowI : ∀ σ, W ham (softVigodaKernel I x hx0 hx1 σ)
      (softVigodaKernel M x hx0 hx1 σ) ≤
        (1 - x) * Δ / ((Fintype.card V : ℝ) * Fintype.card C))
    (hrowJ : ∀ σ, W ham (softVigodaKernel J x hx0 hx1 σ)
      (softVigodaKernel M x hx0 hx1 σ) ≤
        (1 - x) * Δ / ((Fintype.card V : ℝ) * Fintype.card C)) :
    SoftVigodaCouplingInputs I J M Δ x hx0 hx1 where
  contraction_left := soft_adjacent_contraction_of_conditional_hard I hdegreeI hI x hx0 hx1
  contraction_right := soft_adjacent_contraction_of_conditional_hard J hdegreeJ hJ x hx0 hx1
  boundary_left := hrowI
  boundary_right := hrowJ

end

end ZeroFreeness

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts

open PottsCI PottsCI.FinDist
attribute [local instance] Classical.propDecidable

noncomputable section

variable {V C : Type*} [Fintype V] [Fintype C] [Nonempty C]

end

end ZeroFreeness.Potts

end

section
set_option autoImplicit true

namespace ZeroFreeness
open PottsCI PottsCI.FinDist PottsCI.Vigoda
attribute [local instance] Classical.propDecidable
noncomputable section

variable {V C : Type*} [Fintype V] [Fintype C]

theorem conditionalHardCouplingEstimate [Nonempty V] [Nonempty C]
    (I : PinningData V C) : ConditionalHardCouplingEstimate I := by
  intro X Y v hroot hagree ω
  have hb := hardStep_W_drift_le
    (activatedSet_rootLocal I X Y ω v (X v) (Y v) rfl rfl hroot hagree)
  change _ ≤ (11 / 6 : ℝ) * (((activeGraph I (activatedSet I X ω)) ⊔
      (activeGraph I (activatedSet I Y ω))).degree v : ℕ) -
    ((activeList I (activatedSet I X ω) v ∩ activeList I (activatedSet I Y ω) v).card : ℝ) at hb
  rw [union_active_degree_eq_coin_count I X Y ω v hroot hagree,
    ← rootCommonListCount_eq_card] at hb
  exact hb

namespace Potts
variable [Nonempty C]

end Potts
end
end ZeroFreeness

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts

open PottsCI PottsCI.FinDist PottsCI.Vigoda
attribute [local instance] Classical.propDecidable
noncomputable section

variable {O C : Type*} [Fintype O] [Fintype C] [Nonempty C]

theorem optionChild_soft_boundary_W_le [Nonempty O]
    (I : PinningData (Option O) C) {Δ : ℕ} (hdegree : I.DegreeBound Δ)
    (a : C) (X : O → C) (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    W ham (softVigodaKernel (optionChildData I a) x hx0 hx1 X)
      (softVigodaKernel (optionMiddleData I) x hx0 hx1 X) ≤
        (1 - x) * Δ / ((Fintype.card O : ℝ) * Fintype.card C) := by
  have hb := softVigodaKernel_addBoundarySet_W_le (optionMiddleData I)
    (optionRootNeighbours I) a X x hx0 hx1
  apply hb.trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  exact_mod_cast optionRootNeighbours_card_le I hdegree

theorem option_softVigoda_inputs [Nonempty O]
    (I : PinningData (Option O) C) {Δ : ℕ} (hdegree : I.DegreeBound Δ)
    (a b : C) (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    SoftVigodaCouplingInputs (optionChildData I a) (optionChildData I b)
      (optionMiddleData I) Δ x hx0 hx1 := by
  apply softVigoda_inputs_of_conditional_hard
    (optionChildData I a) (optionChildData I b) (optionMiddleData I)
    (optionChildData_degreeBound I hdegree a) (optionChildData_degreeBound I hdegree b)
    (conditionalHardCouplingEstimate _) (conditionalHardCouplingEstimate _) x hx0 hx1
  · exact fun X => optionChild_soft_boundary_W_le I hdegree a X x hx0 hx1
  · exact fun X => optionChild_soft_boundary_W_le I hdegree b X x hx0 hx1

theorem option_root_strict_ci (I : PinningData (Option O) C)
    {Δ : ℕ} (hΔ : 2 ≤ Δ) (hdegree : I.DegreeBound Δ)
    (hq : (11 / 6 : ℝ) * Δ < Fintype.card C) (a b : C)
    (x : PinningData.NonnegativeParameter) (hx1 : (x : ℝ) ≤ 1) :
    W ham
      ((optionChildData I a).nonnegativeGibbs (optionChildData_degreeBound I hdegree a)
        (colours_slack_of_vigoda_line hΔ hq.le) x)
      ((optionChildData I b).nonnegativeGibbs (optionChildData_degreeBound I hdegree b)
        (colours_slack_of_vigoda_line hΔ hq.le) x) ≤ ciBound (Fintype.card C) Δ x := by
  apply strict_ci_including_empty (optionChildData I a) (optionChildData I b) (optionMiddleData I)
    hΔ (optionChildData_degreeBound I hdegree a) (optionChildData_degreeBound I hdegree b) hq
  · intro hO y hy0 hy1
    exact option_softVigoda_inputs I hdegree a b y hy0 hy1
  · exact hx1

theorem option_root_strict_uniform_ci (I : PinningData (Option O) C)
    {Δ : ℕ} (hΔ : 2 ≤ Δ) (hdegree : I.DegreeBound Δ)
    (hq : (11 / 6 : ℝ) * Δ < Fintype.card C) (a b : C)
    (x : PinningData.NonnegativeParameter) (hx1 : (x : ℝ) ≤ 1) :
    W ham
      ((optionChildData I a).nonnegativeGibbs (optionChildData_degreeBound I hdegree a)
        (colours_slack_of_vigoda_line hΔ hq.le) x)
      ((optionChildData I b).nonnegativeGibbs (optionChildData_degreeBound I hdegree b)
        (colours_slack_of_vigoda_line hΔ hq.le) x) ≤ 2 / ciGap (Fintype.card C) Δ := by
  have hΔpos : (0 : ℝ) < Δ := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) hΔ)
  exact (option_root_strict_ci I hΔ hdegree hq a b x hx1).trans
    (ciBound_le_strict_uniform hΔpos ⟨x.property, hx1⟩ hq)

end
end ZeroFreeness.Potts

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts
open PottsCI PottsCI.FinDist
noncomputable section
attribute [local instance] Classical.propDecidable
universe u v

def RootCouplingBound (C : Type v) [Fintype C] [Nonempty C]
    (Δ : ℕ) (hq : Δ + 1 ≤ Fintype.card C)
    (x : PinningData.NonnegativeParameter) (cost : ℝ) : Prop :=
  ∀ {O : Type u} [Fintype O] (I : PinningData (Option O) C)
    (hd : I.DegreeBound Δ) (a b : C),
    W ham
      ((optionChildData I a).gibbs x x.property
        (partition_pos_of_succ_le _ x.property (optionChildData_degreeBound I hd a) hq))
      ((optionChildData I b).gibbs x x.property
        (partition_pos_of_succ_le _ x.property (optionChildData_degreeBound I hd b) hq)) ≤ cost

end
end ZeroFreeness.Potts

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts.PinningFamily
open PottsCI PottsCI.FinDist
noncomputable section
attribute [local instance] Classical.propDecidable
universe u v
variable {C : Type v} [Fintype C] [Nonempty C]

def RootCouplingBound (F : PinningFamily.{u, v} C)
    (Δ : ℕ) (hq : Δ + 1 ≤ Fintype.card C)
    (x : PinningData.NonnegativeParameter) (cost : ℝ) : Prop :=
  ∀ {O : Type u} [Fintype O] (I : PinningData (Option O) C), F.contains I →
    ∀ (hd : I.DegreeBound Δ) (a b : C),
    W ham
      ((optionChildData I a).gibbs x x.property
        (partition_pos_of_succ_le _ x.property (optionChildData_degreeBound I hd a) hq))
      ((optionChildData I b).gibbs x x.property
        (partition_pos_of_succ_le _ x.property (optionChildData_degreeBound I hd b) hq)) ≤ cost

theorem rootCouplingBound_of_all (F : PinningFamily.{u, v} C)
    {Δ : ℕ} {hq : Δ + 1 ≤ Fintype.card C}
    {x : PinningData.NonnegativeParameter} {cost : ℝ}
    (h : Potts.RootCouplingBound.{u, v} C Δ hq x cost) :
    F.RootCouplingBound Δ hq x cost := by
  intro O _ I _ hd a b
  exact h I hd a b

end
end ZeroFreeness.Potts.PinningFamily

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
noncomputable section

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda
attribute [local instance] Classical.propDecidable
variable {V C : Type*} [Fintype V] [Fintype C]

end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda PottsCI.FinDist
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda PottsCI.FinDist
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda PottsCI.FinDist RootComponentGeometry
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]
local instance rootAllocationFunctionDecEq : DecidableEq (V → C) := Classical.decEq _

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda PottsCI.FinDist RootComponentGeometry
attribute [local instance] Classical.propDecidable
noncomputable section
variable {V C : Type*} [Fintype V] [Fintype C]
local instance cvRootColoursColouringDecEq : DecidableEq (V → C) := Classical.decEq _

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV.CanonicalMatching
open PottsCI PottsCI.FinDist
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {I A B : Type*} [Fintype I]
variable [DecidableEq A] [DecidableEq B]

end
end ZeroFreeness.Appendix.CV.CanonicalMatching

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda PottsCI.FinDist RootComponentGeometry
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false

namespace CanonicalMatching
variable {I S T : Type*} [Fintype I] [Fintype S] [Fintype T]
variable {mu : FinDist S} {nu : FinDist T}

end CanonicalMatching

variable {V C : Type*} [Fintype V] [Fintype C]
local instance cvCanonicalColouringDecidableEq : DecidableEq (V → C) := Classical.decEq _

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda RootComponentGeometry
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda PottsCI.FinDist RootComponentGeometry
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]
local instance cvRegularSupportDecEq : DecidableEq (V → C) := Classical.decEq _

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda PottsCI.FinDist
open RootComponentGeometry
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]
local instance cvGlobalRegularFunctionDecEq : DecidableEq (V → C) := Classical.decEq _

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda PottsCI.FinDist RootComponentGeometry
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
variable {V C : Type*} [Fintype V] [Fintype C]
local instance cvGlobalCouplingColouringDecEq : DecidableEq (V → C) := Classical.decEq _

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda PottsCI.FinDist
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C] [Nonempty V] [Nonempty C]

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.FinDist
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]

namespace Route

end Route

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
open PottsCI
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
local instance (priority := 2000) cVGeometryDecidableEq (α : Type*) : DecidableEq α := Classical.decEq α
variable {V C : Type*} [Fintype V] [Fintype C]

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda PottsCI.FinDist RootComponentGeometry
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda PottsCI.FinDist RootComponentGeometry
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]
local instance cvRatesColouringDecEq : DecidableEq (V → C) := Classical.decEq _

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda PottsCI.FinDist RootComponentGeometry
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]
local instance cvIncidenceRatesColouringDecEq : DecidableEq (V → C) := Classical.decEq _

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda PottsCI.FinDist RootComponentGeometry
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]
local instance cvDiscountSingletonColouringDecEq : DecidableEq (V → C) := Classical.decEq _

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda PottsCI.FinDist RootComponentGeometry
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C] [Nonempty V] [Nonempty C]

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
open PottsCI
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda PottsCI.FinDist
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.FinDist
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {K : Type*} [Fintype K] [DecidableEq K]

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda PottsCI.FinDist RootComponentGeometry
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
open PottsCI
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
open PottsCI
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda PottsCI.FinDist
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda PottsCI.FinDist
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]
local instance cvFreshAccountConfigDecEq : DecidableEq (V → C) := Classical.decEq _

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
noncomputable section

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.FinDist
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {K : Type*} [Fintype K] [DecidableEq K]

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda PottsCI.FinDist RootComponentGeometry
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]
local instance cvSingletonRegularDecEq : DecidableEq (V → C) := Classical.decEq _

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda PottsCI.FinDist RootComponentGeometry
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]
local instance cvRootEventDecEq : DecidableEq (V → C) := Classical.decEq _

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda PottsCI.FinDist RootComponentGeometry
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda PottsCI.FinDist
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {V C : Type*} [Fintype V] [Fintype C]
local instance cvDiscountTotalConfigDecEq : DecidableEq (V → C) := Classical.decEq _

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda PottsCI.FinDist ZeroFreeness.Potts
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]

local instance (priority := 2000) cVBoundaryDecidableEq (α : Type*) : DecidableEq α := Classical.decEq α

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace PottsCI

open Finset

variable {S : Type*} [Fintype S]

namespace FinDist

end FinDist

end PottsCI

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.FinDist ZeroFreeness.Potts
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
variable {V C : Type*} [Fintype V] [Fintype C]
local instance cvSoftEndgameConfigDecEq : DecidableEq (V → C) := Classical.decEq _

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda PottsCI.FinDist RootComponentGeometry
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV

noncomputable section

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
noncomputable section

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
noncomputable section

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda PottsCI.FinDist RootComponentGeometry
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda PottsCI.FinDist RootComponentGeometry
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
attribute [local instance] Classical.propDecidable
noncomputable section

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV.CanonicalMatching
open PottsCI PottsCI.FinDist
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {I A B : Type*} [Fintype I]

end
end ZeroFreeness.Appendix.CV.CanonicalMatching

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda PottsCI.FinDist RootComponentGeometry
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda PottsCI.FinDist RootComponentGeometry
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda RootComponentGeometry
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda PottsCI.FinDist RootComponentGeometry
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]
local instance cvPieceSumsDecEq : DecidableEq (V → C) := Classical.decEq _

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda PottsCI.FinDist RootComponentGeometry
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]
local instance cvRegularCostDecEq : DecidableEq (V → C) := Classical.decEq _

namespace CanonicalMatching
end CanonicalMatching

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda PottsCI.FinDist RootComponentGeometry
attribute [local instance] Classical.propDecidable
noncomputable section
variable {V C : Type*} [Fintype V] [Fintype C] [Nonempty V] [Nonempty C]
local instance cvRootColourChargeDecEq : DecidableEq (V → C) := Classical.decEq _

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.FinDist PottsCI.Vigoda
attribute [local instance] Classical.propDecidable
noncomputable section
variable {V C : Type*} [Fintype V] [Fintype C] [Nonempty V] [Nonempty C]
local instance cvRootCostConfigDecEq : DecidableEq (V → C) := Classical.decEq _

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda RootComponentGeometry
attribute [local instance] Classical.propDecidable
noncomputable section
variable {V C : Type*} [Fintype V] [Fintype C]

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda PottsCI.FinDist RootComponentGeometry
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C] [Nonempty V] [Nonempty C]
local instance cvBaselinePartitionConfigDecEq : DecidableEq (V → C) := Classical.decEq _

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda PottsCI.FinDist RootComponentGeometry
attribute [local instance] Classical.propDecidable
noncomputable section
variable {V C : Type*} [Fintype V] [Fintype C] [Nonempty V] [Nonempty C]
local instance cvCouplingChargeDecEq : DecidableEq (V → C) := Classical.decEq _

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
noncomputable section

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda PottsCI.FinDist RootComponentGeometry
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda PottsCI.FinDist RootComponentGeometry
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {K : Type*} [Fintype K] [DecidableEq K]

variable {V C : Type*} [Fintype V] [Fintype C]

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda PottsCI.FinDist RootComponentGeometry
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda PottsCI.FinDist RootComponentGeometry
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {V C : Type*} [Fintype V] [Fintype C]

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda PottsCI.FinDist RootComponentGeometry
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
variable {V C : Type*} [Fintype V] [Fintype C]

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda PottsCI.FinDist RootComponentGeometry
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
variable {V C : Type*} [Fintype V] [Fintype C] [Nonempty V] [Nonempty C]

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.FinDist ZeroFreeness.Potts
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {V C : Type*} [Fintype V] [Fintype C] [Nonempty C]
local instance cvRootCIConfigDecEq : DecidableEq (V → C) := Classical.decEq _

variable {O : Type*} [Fintype O]

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.BFS
open Finset PottsCI
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
variable {V C : Type*} [Fintype V]

def ball (G : SimpleGraph V) (v : V) (r : ℕ) : Finset V :=
  univ.filter fun w => G.Reachable v w ∧ G.dist v w ≤ r

def shell (G : SimpleGraph V) (v : V) (r : ℕ) : Finset V :=
  univ.filter fun w => G.Reachable v w ∧ G.dist v w = r

@[simp] lemma mem_ball {G : SimpleGraph V} {v w : V} {r : ℕ} :
    w ∈ ball G v r ↔ G.Reachable v w ∧ G.dist v w ≤ r := by simp only [ball, mem_filter, mem_univ,
        true_and]

@[simp] lemma mem_shell {G : SimpleGraph V} {v w : V} {r : ℕ} :
    w ∈ shell G v r ↔ G.Reachable v w ∧ G.dist v w = r := by simp only [shell, mem_filter, mem_univ,
        true_and]

lemma center_mem_ball (G : SimpleGraph V) (v : V) (r : ℕ) : v ∈ ball G v r := by
  exact mem_ball.mpr ⟨SimpleGraph.Reachable.refl v, by simp⟩

@[simp] lemma ball_zero (G : SimpleGraph V) (v : V) : ball G v 0 = {v} := by
  ext w
  simp only [mem_ball, Nat.le_zero, mem_singleton]
  constructor
  · rintro ⟨hr, hd⟩
    exact (hr.dist_eq_zero_iff.mp hd).symm
  · rintro rfl
    exact ⟨SimpleGraph.Reachable.refl _, by simp⟩

lemma ball_mono (G : SimpleGraph V) (v : V) {r s : ℕ} (hrs : r ≤ s) :
    ball G v r ⊆ ball G v s := by
  intro w hw
  exact mem_ball.mpr ⟨(mem_ball.mp hw).1, (mem_ball.mp hw).2.trans hrs⟩

lemma ball_succ_eq_union_shell (G : SimpleGraph V) (v : V) (r : ℕ) :
    ball G v (r + 1) = ball G v r ∪ shell G v (r + 1) := by
  ext w
  simp only [mem_ball, mem_union, mem_shell]
  constructor
  · rintro ⟨hr, hd⟩
    by_cases hle : G.dist v w ≤ r
    · exact Or.inl ⟨hr, hle⟩
    · exact Or.inr ⟨hr, by omega⟩
  · rintro (⟨hr, hd⟩ | ⟨hr, hd⟩) <;> exact ⟨hr, by omega⟩

lemma shell_succ_disjoint_ball (G : SimpleGraph V) (v : V) (r : ℕ) :
    Disjoint (shell G v (r + 1)) (ball G v r) := by
  apply disjoint_left.mpr
  intro w hw hb
  have hs := (mem_shell.mp hw).2
  have hd := (mem_ball.mp hb).2
  omega

lemma adjacent_mem_ball_succ {G : SimpleGraph V} {v u w : V} {r : ℕ}
    (hu : u ∈ ball G v r) (huw : G.Adj u w) : w ∈ ball G v (r + 1) := by
  obtain ⟨hr, hd⟩ := mem_ball.mp hu
  refine mem_ball.mpr ⟨hr.trans huw.reachable, ?_⟩
  have ht := huw.reachable.dist_triangle_right v
  rw [SimpleGraph.dist_eq_one_iff_adj.mpr huw] at ht
  omega

theorem no_edge_inside_outside {G : SimpleGraph V} {v u w : V} {r : ℕ}
    (hu : u ∈ ball G v r) (hw : w ∉ ball G v (r + 1)) : ¬ G.Adj u w :=
  fun hadj => hw (adjacent_mem_ball_succ hu hadj)

theorem walk_hits_shell {G : SimpleGraph V} {v u w : V} {r : ℕ} (p : G.Walk u w) :
    u ∈ ball G v r → w ∉ ball G v (r + 1) → ∃ s ∈ p.support, s ∈ shell G v (r + 1) := by
  induction p with
  | nil =>
    intro hi ho
    exact (ho (ball_mono G v (by omega) hi)).elim
  | @cons u z w hadj p ih =>
    intro hi ho
    by_cases hz : z ∈ ball G v r
    · obtain ⟨s, hsp, hss⟩ := ih hz ho
      exact ⟨s, by simp only [SimpleGraph.Walk.support_cons, List.mem_cons, hsp, or_true], hss⟩
    · have hz' := adjacent_mem_ball_succ hi hadj
      rw [ball_succ_eq_union_shell, mem_union] at hz'
      exact ⟨z, by simp, hz'.resolve_left hz⟩

theorem ball_succ_eq_neighbors (G : SimpleGraph V) (v : V) (r : ℕ) :
    ball G v (r + 1) = insert v ((ball G v r).biUnion fun w => G.neighborFinset w) := by
  ext w
  constructor
  · intro hw
    obtain ⟨hr, hd⟩ := mem_ball.mp hw
    obtain ⟨p, hp⟩ := hr.symm.exists_walk_length_eq_dist
    rw [SimpleGraph.dist_comm] at hp
    cases p with
    | nil => simp only [mem_insert, mem_biUnion, mem_ball, SimpleGraph.mem_neighborFinset, true_or]
    | @cons w z v hwz p =>
      have hdist : G.dist v z ≤ r := by
        have hle := SimpleGraph.dist_le p
        rw [SimpleGraph.dist_comm] at hle
        simp only [SimpleGraph.Walk.length_cons] at hp
        omega
      exact mem_insert_of_mem (mem_biUnion.mpr
        ⟨z, mem_ball.mpr ⟨p.reachable.symm, hdist⟩,
            by simpa only [SimpleGraph.mem_neighborFinset] using hwz.symm⟩)
  · intro hw
    rcases mem_insert.mp hw with rfl | hw
    · exact center_mem_ball G _ (r + 1)
    · obtain ⟨z, hz, hzw⟩ := mem_biUnion.mp hw
      exact adjacent_mem_ball_succ hz (by simpa only [SimpleGraph.mem_neighborFinset] using hzw)

theorem ball_card_succ_le (G : SimpleGraph V) (v : V) (r Δ : ℕ)
    (hdeg : ∀ w, G.degree w ≤ Δ) :
    (ball G v (r + 1)).card ≤ 1 + Δ * (ball G v r).card := by
  rw [ball_succ_eq_neighbors]
  calc
    _ ≤ ((ball G v r).biUnion fun w => G.neighborFinset w).card + 1 := card_insert_le _ _
    _ ≤ (∑ w ∈ ball G v r, (G.neighborFinset w).card) + 1 := Nat.add_le_add_right card_biUnion_le _
    _ ≤ (∑ _w ∈ ball G v r, Δ) + 1 := Nat.add_le_add_right
      (sum_le_sum fun w _ => by simpa only [SimpleGraph.card_neighborFinset_eq_degree] using hdeg w) _
    _ = 1 + Δ * (ball G v r).card := by simp only [sum_const, smul_eq_mul, Nat.mul_comm,
        Nat.add_comm, Nat.add_left_cancel_iff]

theorem ball_card_le_geom (G : SimpleGraph V) (v : V) (r Δ : ℕ)
    (hdeg : ∀ w, G.degree w ≤ Δ) :
    (ball G v r).card ≤ ∑ k ∈ range (r + 1), Δ ^ k := by
  induction r with
  | zero => simp only [ball_zero, card_singleton, zero_add, range_one, sum_singleton, pow_zero,
      Std.le_refl]
  | succ r ih =>
    calc
      _ ≤ 1 + Δ * (ball G v r).card := ball_card_succ_le G v r Δ hdeg
      _ ≤ 1 + Δ * ∑ k ∈ range (r + 1), Δ ^ k :=
        Nat.add_le_add_left (Nat.mul_le_mul_left Δ ih) 1
      _ = ∑ k ∈ range (r + 1 + 1), Δ ^ k := by
        rw [sum_range_succ' (fun k => Δ ^ k) (r + 1)]
        simp_rw [pow_succ']
        rw [← mul_sum]
        simp only [pow_zero, Nat.add_comm, Nat.add_left_cancel_iff]

theorem reachable_mem_ball_of_shell_empty (G : SimpleGraph V) (v : V) (r : ℕ)
    (hs : shell G v (r + 1) = ∅) {w : V} (hr : G.Reachable v w) :
    w ∈ ball G v r := by
  by_contra hw
  have ho : w ∉ ball G v (r + 1) := by
    simpa only [ball_succ_eq_union_shell, hs, union_empty, mem_ball, not_and, not_le] using hw
  obtain ⟨p⟩ := hr
  obtain ⟨s, _, hss⟩ := walk_hits_shell p (center_mem_ball G v r) ho
  simp only [hs, notMem_empty] at hss

def shellLabelFrom (G : SimpleGraph V) (v : V) (offset R : ℕ) (w : V) : Option (Fin R) :=
  if h : G.Reachable v w ∧ offset < G.dist v w ∧ G.dist v w ≤ offset + R
  then some ⟨G.dist v w - (offset + 1), by omega⟩ else none

@[simp] theorem shellLabelFrom_eq_some_iff (G : SimpleGraph V) (v w : V)
    (offset R : ℕ) (i : Fin R) :
    shellLabelFrom G v offset R w = some i ↔ w ∈ shell G v (offset + i.val + 1) := by
  unfold shellLabelFrom
  split_ifs with h
  · simp only [Option.some.injEq, Fin.ext_iff, mem_shell]
    exact ⟨fun hi => ⟨h.1, by omega⟩, fun hi => by omega⟩
  · simp only [false_iff, mem_shell]
    rintro ⟨hr, hd⟩
    exact h ⟨hr, by omega, by omega⟩

abbrev Inside (G : SimpleGraph V) (v : V) (r : ℕ) := {w : V // w ∈ ball G v r}
abbrev Shell (G : SimpleGraph V) (v : V) (r : ℕ) := {w : V // w ∈ shell G v (r + 1)}
abbrev Outside (G : SimpleGraph V) (v : V) (r : ℕ) := {w : V // w ∉ ball G v (r + 1)}
abbrev SplitVertex (G : SimpleGraph V) (v : V) (r : ℕ) :=
  ZeroFreeness.Potts.Separator.Vertex (Inside G v r) (Shell G v r) (Outside G v r)

def unsplit (G : SimpleGraph V) (v : V) (r : ℕ) : SplitVertex G v r → V :=
  Sum.elim Subtype.val (Sum.elim Subtype.val Subtype.val)

def splitPinning (I : PinningData V C) (v : V) (r : ℕ) : PinningData (SplitVertex I.graph v r) C where
  graph := I.graph.comap (unsplit I.graph v r)
  boundaryCount w := I.boundaryCount (unsplit I.graph v r w)

end
end ZeroFreeness.BFS

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts.Separator

open PottsCI
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false

variable {V W C R : Type*} [Fintype V] [Fintype W] [Fintype C]

def relabelData (I : PinningData V C) (e : V ≃ W) : PinningData W C where
  graph := I.graph.comap e.symm
  boundaryCount w := I.boundaryCount (e.symm w)

def relabelColouring (e : V ≃ W) : (V → C) ≃ (W → C) where
  toFun σ := σ ∘ e.symm
  invFun τ := τ ∘ e
  left_inv σ := by funext v; simp only [Function.comp_apply, Equiv.symm_apply_apply]
  right_inv τ := by funext w; simp only [Function.comp_apply, Equiv.apply_symm_apply]

section Products
variable [CommSemiring R]

lemma edgeWeight_map (e : V ≃ W) (z : R) (τ : W → C) (p : Sym2 V) :
    edgeWeight z τ (e.toEmbedding.sym2Map p) = edgeWeight z (τ ∘ e) p := by
  induction p using Sym2.ind with
  | _ u v => rfl

theorem pinningProductWeight_relabel (I : PinningData V C) (e : V ≃ W)
    (z : R) (τ : W → C) :
    pinningProductWeight (relabelData I e) z τ = pinningProductWeight I z (τ ∘ e) := by
  unfold pinningProductWeight
  apply congrArg₂ (· * ·)
  · exact Fintype.prod_equiv e.symm _ _ (fun w => by simp only [relabelData, Function.comp_apply,
      Equiv.apply_symm_apply])
  · have hg : (relabelData I e).graph = I.graph.map e.toEmbedding :=
      SimpleGraph.comap_symm I.graph e
    have he : (relabelData I e).graph.edgeFinset =
        I.graph.edgeFinset.map e.toEmbedding.sym2Map := by
      rw [hg]
      convert SimpleGraph.edgeFinset_map e.toEmbedding I.graph using 1
      apply Finset.coe_injective
      simp only [SimpleGraph.coe_edgeFinset]
    rw [he, Finset.prod_map]
    apply Finset.prod_congr rfl
    intro p _
    exact edgeWeight_map e z τ p

omit [CommSemiring R] in
theorem relabelData_constraintDegree (I : PinningData V C) (e : V ≃ W) (w : W) :
    (relabelData I e).constraintDegree w = I.constraintDegree (e.symm w) := by
  unfold PinningData.constraintDegree
  congr 1
  rw [graph_degree_eq_adj_sum, graph_degree_eq_adj_sum]
  exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)

omit [CommSemiring R] in
theorem relabelData_degreeBound (I : PinningData V C) (e : V ≃ W)
    {Δ : ℕ} (hdegree : I.DegreeBound Δ) : (relabelData I e).DegreeBound Δ := by
  intro w
  rw [relabelData_constraintDegree]
  exact hdegree _

end Products

variable [CommSemiring R]

def pinningProductPartition (I : PinningData V C) (z : R) : R :=
  ∑ σ : V → C, pinningProductWeight I z σ

theorem pinningProductPartition_relabel (I : PinningData V C) (e : V ≃ W) (z : R) :
    pinningProductPartition (relabelData I e) z = pinningProductPartition I z := by
  unfold pinningProductPartition
  apply Fintype.sum_equiv (relabelColouring (C := C) e).symm
  intro τ
  exact pinningProductWeight_relabel I e z τ

end
end ZeroFreeness.Potts.Separator

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts.OptionBFS
open PottsCI Finset Separator
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
variable {O C : Type*} [Fintype O]
local instance (priority := 2000) : DecidableEq (Option O) := Classical.decEq _

abbrev Inside (G : SimpleGraph (Option O)) (k : ℕ) :=
  {o : O // some o ∈ BFS.ball G none k}
abbrev Vertex (G : SimpleGraph (Option O)) (k : ℕ) :=
  Separator.Vertex (Inside G k) (BFS.Shell G none k) (BFS.Outside G none k)

private def unSome (w : Option O) (hw : w ≠ none) : O :=
  match w with
  | none => False.elim (hw rfl)
  | some o => o

omit [Fintype O] in
private lemma some_unSome (w : Option O) (hw : w ≠ none) : some (unSome w hw) = w := by
  cases w with
  | none => exact (hw rfl).elim
  | some o => rfl

lemma shell_ne_none (G : SimpleGraph (Option O)) (k : ℕ) (s : BFS.Shell G none k) :
    s.val ≠ none := by
  intro he
  have hd := (BFS.mem_shell.mp s.property).2
  rw [he, SimpleGraph.dist_self] at hd
  omega

lemma outside_ne_none (G : SimpleGraph (Option O)) (k : ℕ) (o : BFS.Outside G none k) :
    o.val ≠ none := by
  intro he
  apply o.property
  rw [he]
  exact BFS.center_mem_ball G none (k + 1)

def parentValue (G : SimpleGraph (Option O)) (k : ℕ) : Vertex G k → Option O :=
  Sum.elim (fun u => some u.val) (Sum.elim Subtype.val Subtype.val)

def parentEmbedding (G : SimpleGraph (Option O)) (k : ℕ) : Vertex G k → BFS.SplitVertex G none k :=
  Sum.elim (fun u => Sum.inl ⟨some u.val, u.property⟩)
    (Sum.elim (fun s => Sum.inr (Sum.inl s)) (fun o => Sum.inr (Sum.inr o)))

lemma unsplit_parentEmbedding (G : SimpleGraph (Option O)) (k : ℕ) (w : Vertex G k) :
    BFS.unsplit G none k (parentEmbedding G k w) = parentValue G k w := by
  rcases w with u | s | o <;> rfl

private def childJoin (G : SimpleGraph (Option O)) (k : ℕ) : Vertex G k → O :=
  Sum.elim Subtype.val
    (Sum.elim (fun s => unSome s.val (shell_ne_none G k s))
      (fun o => unSome o.val (outside_ne_none G k o)))

def childEquiv (G : SimpleGraph (Option O)) (k : ℕ) : O ≃ Vertex G k where
  toFun o := if hi : some o ∈ BFS.ball G none k then Sum.inl ⟨o, hi⟩
    else if hb : some o ∈ BFS.ball G none (k + 1) then Sum.inr (Sum.inl ⟨some o, by
      rw [BFS.ball_succ_eq_union_shell, mem_union] at hb
      exact hb.resolve_left hi⟩)
    else Sum.inr (Sum.inr ⟨some o, hb⟩)
  invFun := childJoin G k
  left_inv o := by dsimp only; split_ifs <;> rfl
  right_inv w := by
    rcases w with u | s | o
    · simp only [childJoin, Sum.elim_inl, u.property, ↓reduceDIte, Subtype.coe_eta]
    · have hv := some_unSome s.val (shell_ne_none G k s)
      have hi : s.val ∉ BFS.ball G none k :=
        fun hh => disjoint_left.mp (BFS.shell_succ_disjoint_ball G none k) s.property hh
      have hb : s.val ∈ BFS.ball G none (k + 1) := by
        rw [BFS.ball_succ_eq_union_shell, mem_union]
        exact Or.inr s.property
      simp only [childJoin, Sum.elim_inr, Sum.elim_inl, hv, hi, ↓reduceDIte, hb, Subtype.coe_eta]
    · have hv := some_unSome o.val (outside_ne_none G k o)
      have hi : o.val ∉ BFS.ball G none k :=
        fun hh => o.property (BFS.ball_mono G none (by omega) hh)
      simp only [childJoin, Sum.elim_inr, hv, hi, ↓reduceDIte, o.property, Subtype.coe_eta]

lemma some_childEquiv_symm (G : SimpleGraph (Option O)) (k : ℕ) (w : Vertex G k) :
    some ((childEquiv G k).symm w) =
      BFS.unsplit G none k (parentEmbedding G k w) := by
  rcases w with u | s | o
  · rfl
  · exact some_unSome s.val (shell_ne_none G k s)
  · exact some_unSome o.val (outside_ne_none G k o)

@[simp] lemma some_childEquiv_symm_inside (G : SimpleGraph (Option O)) (k : ℕ)
    (u : Inside G k) : some ((childEquiv G k).symm (Sum.inl u)) = some u.val := rfl

@[simp] lemma some_childEquiv_symm_shell (G : SimpleGraph (Option O)) (k : ℕ)
    (s : BFS.Shell G none k) : some ((childEquiv G k).symm (Sum.inr (Sum.inl s))) = s.val :=
  some_unSome s.val (shell_ne_none G k s)

@[simp] lemma some_childEquiv_symm_outside (G : SimpleGraph (Option O)) (k : ℕ)
    (o : BFS.Outside G none k) : some ((childEquiv G k).symm (Sum.inr (Sum.inr o))) = o.val :=
  some_unSome o.val (outside_ne_none G k o)

variable [Fintype C]

def childSplit (I : PinningData (Option O) C) (a : C) (k : ℕ) : PinningData (Vertex I.graph k) C :=
  relabelData (optionChildData I a) (childEquiv I.graph k)

omit [Fintype C] in
lemma childSplit_adj (I : PinningData (Option O) C) (a : C) (k : ℕ)
    (u w : Vertex I.graph k) :
    (childSplit I a k).graph.Adj u w ↔ I.graph.Adj (parentValue I.graph k u) (parentValue I.graph k w) := by
  change I.graph.Adj (some ((childEquiv I.graph k).symm u))
    (some ((childEquiv I.graph k).symm w)) ↔ _
  rw [some_childEquiv_symm, some_childEquiv_symm, unsplit_parentEmbedding, unsplit_parentEmbedding]

omit [Fintype C] in
theorem childSplit_separates (I : PinningData (Option O) C) (a : C) (k : ℕ) :
    Separates (childSplit I a k) := by
  intro u o
  rw [childSplit_adj]
  exact BFS.no_edge_inside_outside u.property o.property

theorem childSplit_degreeBound (I : PinningData (Option O) C) (a : C) (k : ℕ)
    {Δ : ℕ} (hd : I.DegreeBound Δ) : (childSplit I a k).DegreeBound Δ :=
  relabelData_degreeBound (optionChildData I a) (childEquiv I.graph k)
    (optionChildData_degreeBound I hd a)

omit [Fintype C] in
theorem inside_shell_card_le_ball (G : SimpleGraph (Option O)) (k : ℕ) :
    Fintype.card (Inside G k) + Fintype.card (BFS.Shell G none k) ≤
      (BFS.ball G none (k + 1)).card := by
  have hI : Fintype.card (Inside G k) ≤ Fintype.card (BFS.Inside G none k) := by
    apply Fintype.card_le_of_injective
      (fun u : Inside G k => (⟨some u.val, u.property⟩ : BFS.Inside G none k))
    intro u v he
    apply Subtype.ext
    exact Option.some.inj (congrArg Subtype.val he)
  have hI' : Fintype.card (Inside G k) ≤ (BFS.ball G none k).card := by
    simpa only [BFS.Inside, Fintype.card_coe] using hI
  have hS : Fintype.card (BFS.Shell G none k) = (BFS.shell G none (k + 1)).card := by
    simp only [BFS.Shell, Fintype.card_coe]
  rw [hS, BFS.ball_succ_eq_union_shell,
    card_union_of_disjoint (BFS.shell_succ_disjoint_ball G none k).symm]
  exact Nat.add_le_add_right hI' _

theorem inside_shell_card_le_geom (I : PinningData (Option O) C) (k Δ : ℕ)
    (hd : I.DegreeBound Δ) :
    Fintype.card (Inside I.graph k) + Fintype.card (BFS.Shell I.graph none k) ≤
      ∑ j ∈ range (k + 1 + 1), Δ ^ j := by
  apply (inside_shell_card_le_ball I.graph k).trans
  apply BFS.ball_card_le_geom
  intro w
  have hw := hd w
  unfold PinningData.constraintDegree at hw
  omega

omit [Fintype C] in
lemma outside_not_root_adj (G : SimpleGraph (Option O)) (k : ℕ) (o : BFS.Outside G none k) :
    ¬ G.Adj none o.val := by
  intro ha
  exact o.property (BFS.adjacent_mem_ball_succ (BFS.center_mem_ball G none k) ha)

lemma childSplit_boundary_outside (I : PinningData (Option O) C) (a c : C) (k : ℕ)
    (o : BFS.Outside I.graph none k) :
    (childSplit I a k).boundaryCount (Sum.inr (Sum.inr o)) c = I.boundaryCount o.val c := by
  change (optionChildData I a).boundaryCount ((childEquiv I.graph k).symm (Sum.inr (Sum.inr o))) c = _
  rw [optionChildData_count, some_childEquiv_symm_outside]
  simp only [outside_not_root_adj I.graph k o, false_and, ↓reduceIte, add_zero]

theorem childSplit_exterior_eq_parent (I : PinningData (Option O) C) (a : C) (k : ℕ)
    (ξ : BFS.Shell I.graph none k → C) :
    exteriorData (childSplit I a k) ξ = exteriorData (BFS.splitPinning I none k) ξ := by
  have hg : (exteriorData (childSplit I a k) ξ).graph =
      (exteriorData (BFS.splitPinning I none k) ξ).graph := by
    ext u v
    change (childSplit I a k).graph.Adj (Sum.inr (Sum.inr u)) (Sum.inr (Sum.inr v)) ↔
      I.graph.Adj u.val v.val
    rw [childSplit_adj]
    rfl
  have hb : (exteriorData (childSplit I a k) ξ).boundaryCount =
      (exteriorData (BFS.splitPinning I none k) ξ).boundaryCount := by
    funext o c
    change (childSplit I a k).boundaryCount (Sum.inr (Sum.inr o)) c +
        (∑ s : BFS.Shell I.graph none k,
          if (childSplit I a k).graph.Adj (Sum.inr (Sum.inl s)) (Sum.inr (Sum.inr o)) ∧ ξ s = c
            then 1 else 0) =
      I.boundaryCount o.val c +
        ∑ s : BFS.Shell I.graph none k, if I.graph.Adj s.val o.val ∧ ξ s = c then 1 else 0
    rw [childSplit_boundary_outside]
    congr 1
    apply sum_congr rfl
    intro s _
    simp only [childSplit_adj, parentValue, Sum.elim_inl, Sum.elim_inr]
  exact congrArg₂ PinningData.mk hg hb

end
end ZeroFreeness.Potts.OptionBFS

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts.OptionBFS
open PottsCI Finset
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
variable {O C : Type*} [Fintype O]
local instance (priority := 2000) : DecidableEq (Option O) := Classical.decEq _

abbrev RootComponent (G : SimpleGraph (Option O)) := {w : Option O // G.Reachable none w}

theorem shell_nonempty_of_component_card_gt_ball (G : SimpleGraph (Option O)) (k : ℕ)
    (hlarge : (BFS.ball G none k).card < Fintype.card (RootComponent G)) :
    Nonempty (BFS.Shell G none k) := by
  have hs : (BFS.shell G none (k + 1)).Nonempty := by
    apply Finset.nonempty_iff_ne_empty.mpr
    intro he
    have hc : Fintype.card (RootComponent G) ≤ Fintype.card (BFS.Inside G none k) := by
      apply Fintype.card_le_of_injective
        (fun w : RootComponent G =>
          (⟨w.val, BFS.reachable_mem_ball_of_shell_empty G none k he w.property⟩ : BFS.Inside G none k))
      intro u v huv
      exact Subtype.ext (congrArg (fun w : BFS.Inside G none k => w.val) huv)
    have hc' : Fintype.card (RootComponent G) ≤ (BFS.ball G none k).card := by
      simpa only [BFS.Inside, Fintype.card_coe] using hc
    omega
  obtain ⟨w, hw⟩ := hs
  exact ⟨⟨w, hw⟩⟩

theorem shell_nonempty_of_component_card_gt_geom [Fintype C]
    (I : PinningData (Option O) C) (Δ L : ℕ) (hd : I.DegreeBound Δ)
    (hlarge : (∑ j ∈ range (L + 1), Δ ^ j) < Fintype.card (RootComponent I.graph))
    (k : ℕ) (hk : k ≤ L) : Nonempty (BFS.Shell I.graph none k) := by
  apply shell_nonempty_of_component_card_gt_ball
  apply lt_of_le_of_lt _ hlarge
  apply (Finset.card_le_card (BFS.ball_mono I.graph none hk)).trans
  apply BFS.ball_card_le_geom
  intro w
  have hw := hd w
  unfold PinningData.constraintDegree at hw
  omega

theorem shell_nonempty_of_component_card_gt_bound [Fintype C]
    (I : PinningData (Option O) C) (Δ L B : ℕ) (hd : I.DegreeBound Δ)
    (hB : (∑ j ∈ range (L + 1), Δ ^ j) ≤ B)
    (hlarge : B < Fintype.card (RootComponent I.graph))
    (k : ℕ) (hk : k ≤ L) : Nonempty (BFS.Shell I.graph none k) :=
  shell_nonempty_of_component_card_gt_geom I Δ L hd (hB.trans_lt hlarge) k hk

theorem child_card_eq_sum (G : SimpleGraph (Option O)) (k : ℕ) :
    Fintype.card O = Fintype.card (Inside G k) +
      Fintype.card (BFS.Shell G none k) + Fintype.card (BFS.Outside G none k) := by
  have h := Fintype.card_congr (childEquiv G k)
  simpa only [Vertex, Separator.Vertex, Fintype.card_sum, Nat.add_assoc] using h

theorem outside_card_lt_parent (G : SimpleGraph (Option O)) (k : ℕ) :
    Fintype.card (BFS.Outside G none k) < Fintype.card (Option O) := by
  have h := child_card_eq_sum G k
  simp only [Fintype.card_option]
  omega

theorem outside_card_lt_child (G : SimpleGraph (Option O)) (k : ℕ)
    (hs : Nonempty (BFS.Shell G none k)) :
    Fintype.card (BFS.Outside G none k) < Fintype.card O := by
  have h := child_card_eq_sum G k
  have hS := Fintype.card_pos_iff.mpr hs
  omega

theorem unpinOutside_card_lt_parent (G : SimpleGraph (Option O)) (k : ℕ)
    (hs : Nonempty (BFS.Shell G none k)) :
    Fintype.card (Option (BFS.Outside G none k)) < Fintype.card (Option O) := by
  have h := outside_card_lt_child G k hs
  simp only [Fintype.card_option]
  omega

end
end ZeroFreeness.Potts.OptionBFS

end

section
set_option autoImplicit true

namespace ZeroFreeness

open Set Metric

noncomputable section

end
end ZeroFreeness

end

section
set_option autoImplicit true

namespace ZeroFreeness
open PottsCI
attribute [local instance] Classical.propDecidable
noncomputable section

namespace Potts
variable {V C : Type*} [Fintype V] [Fintype C]

end Potts
end
end ZeroFreeness

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts

open PottsCI Separator
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false

variable {V C R : Type*} [Fintype V] [Fintype C]

def pinningSameColour (σ : V → C) (e : Sym2 V) : Prop :=
  Sym2.lift ⟨fun u v => σ u = σ v, fun _ _ => propext eq_comm⟩ e

@[simp] lemma pinningSameColour_mk (σ : V → C) (u v : V) :
    pinningSameColour σ s(u, v) ↔ σ u = σ v := Iff.rfl

def pinningExponent (I : PinningData V C) (σ : V → C) : ℕ :=
  (∑ v : V, I.boundaryCount v (σ v)) + (I.graph.edgeFinset.filter (pinningSameColour σ)).card

lemma edgeWeight_eq_ite [CommSemiring R] (z : R) (σ : V → C) (e : Sym2 V) :
    edgeWeight z σ e = if pinningSameColour σ e then z else 1 := by
  induction e using Sym2.ind with
  | _ u v => rfl

theorem pinningProductWeight_eq_pow [CommSemiring R]
    (I : PinningData V C) (z : R) (σ : V → C) :
    pinningProductWeight I z σ = z ^ pinningExponent I σ := by
  unfold pinningProductWeight pinningExponent
  rw [pow_add, Finset.prod_pow_eq_pow_sum]
  congr 1
  simp only [edgeWeight_eq_ite, Finset.prod_ite, Finset.prod_const_one,
    mul_one, Finset.prod_const, Finset.card_eq_sum_ones]

end
end ZeroFreeness.Potts

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts.Separator

open PottsCI
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false

variable {U S O C : Type*} [Fintype U] [Fintype S] [Fintype O] [Fintype C]

def unpinShellEmbedding (s : S) : Option O ↪ Vertex U S O where
  toFun
    | none => Sum.inr (Sum.inl s)
    | some o => Sum.inr (Sum.inr o)
  inj' := by intro u v he; cases u <;> cases v <;> simp_all

@[simp] lemma unpinShellEmbedding_none (s : S) :
    (unpinShellEmbedding s : Option O ↪ Vertex U S O) none = Sum.inr (Sum.inl s) := rfl

@[simp] lemma unpinShellEmbedding_some (s : S) (o : O) :
    (unpinShellEmbedding s : Option O ↪ Vertex U S O) (some o) = outsideEmbedding o := rfl

def unpinnedExteriorData (I : PinningData (Vertex U S O) C) (ξ : S → C) (s : S) :
    PinningData (Option O) C where
  graph := I.graph.comap (unpinShellEmbedding s)
  boundaryCount w c := I.boundaryCount (unpinShellEmbedding s w) c +
    ∑ t ∈ Finset.univ.erase s,
      if I.graph.Adj (Sum.inr (Sum.inl t)) (unpinShellEmbedding s w) ∧ ξ t = c then 1 else 0

lemma exterior_update_count (I : PinningData (Vertex U S O) C) (ξ : S → C)
    (s : S) (a c : C) (o : O) :
    (exteriorData I (Function.update ξ s a)).boundaryCount o c =
      (unpinnedExteriorData I ξ s).boundaryCount (some o) c +
        if I.graph.Adj (Sum.inr (Sum.inl s)) (outsideEmbedding o) ∧ c = a then 1 else 0 := by
  unfold exteriorData unpinnedExteriorData
  simp only [unpinShellEmbedding_some]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ s)]
  have he : (∑ t ∈ Finset.univ.erase s,
      if I.graph.Adj (Sum.inr (Sum.inl t)) (outsideEmbedding o) ∧ Function.update ξ s a t = c
        then 1 else 0) =
      ∑ t ∈ Finset.univ.erase s,
        if I.graph.Adj (Sum.inr (Sum.inl t)) (outsideEmbedding o) ∧ ξ t = c then 1 else 0 := by
    apply Finset.sum_congr rfl
    intro t ht
    rw [Function.update_of_ne (Finset.mem_erase.mp ht).1]
  rw [he, Function.update_self]
  simp only [eq_comm (a := a) (b := c)]
  rw [← Nat.add_assoc]
  congr 2

theorem optionChildData_unpinnedExterior (I : PinningData (Vertex U S O) C)
    (ξ : S → C) (s : S) (a : C) :
    optionChildData (unpinnedExteriorData I ξ s) a = exteriorData I (Function.update ξ s a) := by
  have hg : (optionChildData (unpinnedExteriorData I ξ s) a).graph =
      (exteriorData I (Function.update ξ s a)).graph := rfl
  have hb : (optionChildData (unpinnedExteriorData I ξ s) a).boundaryCount =
      (exteriorData I (Function.update ξ s a)).boundaryCount := by
    funext o c
    rw [optionChildData_count, exterior_update_count]
    rfl
  exact congrArg₂ PinningData.mk hg hb

lemma unpinnedExterior_boundary_sum (I : PinningData (Vertex U S O) C)
    (ξ : S → C) (s : S) (w : Option O) :
    (∑ c : C, (unpinnedExteriorData I ξ s).boundaryCount w c) =
      (∑ c : C, I.boundaryCount (unpinShellEmbedding s w) c) +
        ∑ t ∈ Finset.univ.erase s,
          if I.graph.Adj (Sum.inr (Sum.inl t)) (unpinShellEmbedding s w) then 1 else 0 := by
  simp only [unpinnedExteriorData, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  by_cases he : I.graph.Adj (Sum.inr (Sum.inl t)) (unpinShellEmbedding s w)
  · simp only [he, true_and, if_true]
    simp only [eq_comm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  · simp only [he, false_and, if_false, Finset.sum_const_zero]

lemma unpinnedExterior_free_degree_le (I : PinningData (Vertex U S O) C)
    (ξ : S → C) (s : S) (w : Option O) :
    (unpinnedExteriorData I ξ s).graph.degree w +
        (∑ t ∈ Finset.univ.erase s,
          if I.graph.Adj (Sum.inr (Sum.inl t)) (unpinShellEmbedding s w) then 1 else 0) ≤
      I.graph.degree (unpinShellEmbedding s w) := by
  have hs := Finset.sum_erase_add Finset.univ
    (fun t : S => if I.graph.Adj (unpinShellEmbedding s w) (Sum.inr (Sum.inl t)) then 1 else 0)
    (Finset.mem_univ s)
  have he (t : S) :
      (if I.graph.Adj (Sum.inr (Sum.inl t)) (unpinShellEmbedding s w) then 1 else 0) =
      (if I.graph.Adj (unpinShellEmbedding s w) (Sum.inr (Sum.inl t)) then 1 else 0) := by
    rw [I.graph.adj_comm]
  simp only [he, graph_degree_eq_adj_sum, Fintype.sum_sum_type, Fintype.sum_option]
  change (if I.graph.Adj (unpinShellEmbedding s w) (Sum.inr (Sum.inl s)) then 1 else 0) +
      (∑ o : O, if I.graph.Adj (unpinShellEmbedding s w) (outsideEmbedding o) then 1 else 0) +
      (∑ t ∈ Finset.univ.erase s,
        if I.graph.Adj (unpinShellEmbedding s w) (Sum.inr (Sum.inl t)) then 1 else 0) ≤ _
  have hO : (∑ o : O,
      if I.graph.Adj (unpinShellEmbedding s w) (outsideEmbedding o) then 1 else 0) =
      ∑ o : O, if I.graph.Adj (unpinShellEmbedding s w) (Sum.inr (Sum.inr o)) then 1 else 0 := rfl
  omega

theorem unpinnedExterior_constraintDegree_le (I : PinningData (Vertex U S O) C)
    (ξ : S → C) (s : S) (w : Option O) :
    (unpinnedExteriorData I ξ s).constraintDegree w ≤
      I.constraintDegree (unpinShellEmbedding s w) := by
  rw [PinningData.constraintDegree, unpinnedExterior_boundary_sum, PinningData.constraintDegree]
  have hd := unpinnedExterior_free_degree_le I ξ s w
  omega

theorem unpinnedExterior_degreeBound (I : PinningData (Vertex U S O) C)
    {Δ : ℕ} (hdegree : I.DegreeBound Δ) (ξ : S → C) (s : S) :
    (unpinnedExteriorData I ξ s).DegreeBound Δ := by
  intro w
  exact (unpinnedExterior_constraintDegree_le I ξ s w).trans (hdegree _)

end
end ZeroFreeness.Potts.Separator

end

section
set_option autoImplicit true

namespace ZeroFreeness

open Set Metric Complex

noncomputable section

theorem exists_normalized_log_on_ball (f : ℂ → ℂ) {c : ℂ} {r : ℝ}
    (hr : 0 < r) (hf : DifferentiableOn ℂ f (ball c r))
    (hnz : ∀ z ∈ ball c r, f z ≠ 0) :
    ∃ L : ℂ → ℂ, L c = 0 ∧
      (∀ z ∈ ball c r, HasDerivAt L (deriv f z / f z) z) ∧
      ∀ z ∈ ball c r, exp (L z) = f z / f c := by
  have hc : c ∈ ball c r := mem_ball_self hr
  have hquot : DifferentiableOn ℂ (fun z => deriv f z / f z) (ball c r) :=
    (hf.deriv isOpen_ball).div hf hnz
  obtain ⟨L, hLc, hL⟩ := hquot.isExactOn_ball.with_val_at c 0
  refine ⟨L, hLc, hL, ?_⟩
  have hprod : ∀ z ∈ ball c r,
      HasDerivAt (fun w => f w * exp (-L w)) 0 z := by
    intro z hz
    have hd := (hf.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt.mul
      ((hL z hz).neg.cexp)
    convert hd using 1 <;> first | rfl | (field_simp [hnz z hz]; ring)
  intro z hz
  have heq : f z * exp (-L z) = f c * exp (-L c) :=
    isOpen_ball.is_const_of_deriv_eq_zero (convex_ball c r).isPreconnected
      (fun w hw => (hprod w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => (hprod w hw).deriv) hz hc
  rw [hLc, neg_zero, exp_zero, mul_one, exp_neg, ← div_eq_mul_inv] at heq
  apply (eq_div_iff (hnz c hc)).mpr
  have hmul := (div_eq_iff (exp_ne_zero (L z))).mp heq
  simpa only [mul_comm] using hmul.symm

theorem logs_eq_on_ball_of_exp_eq {c : ℂ} {r : ℝ} (hr : 0 < r)
    (L M : ℂ → ℂ)
    (hL : DifferentiableOn ℂ L (ball c r))
    (hM : DifferentiableOn ℂ M (ball c r))
    (hexp : EqOn (fun z => exp (L z)) (fun z => exp (M z)) (ball c r))
    (hc : L c = M c) : EqOn L M (ball c r) := by
  apply isOpen_ball.eqOn_of_deriv_eq (convex_ball c r).isPreconnected hL hM
  · intro z hz
    have hDL := (hL.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt.cexp
    have hDM := (hM.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt.cexp
    have heq := hexp.deriv isOpen_ball hz
    rw [hDL.deriv, hDM.deriv] at heq
    have hexpz : exp (L z) = exp (M z) := hexp hz
    rw [hexpz] at heq
    exact mul_left_cancel₀ (exp_ne_zero (M z)) heq
  · exact mem_ball_self hr
  · exact hc

end
end ZeroFreeness

end

section
set_option autoImplicit true

namespace ZeroFreeness
open PottsCI
attribute [local instance] Classical.propDecidable
noncomputable section
variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]

theorem exists_update_of_hamCard_eq_one {sigma eta : V → C}
    (h : hamCard sigma eta = 1) :
    ∃ u, eta = Function.update sigma u (eta u) := by
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp h
  refine ⟨u, ?_⟩
  funext w
  by_cases hw : w = u
  · subst w
    simp only [Function.update_self]
  · have he : sigma w = eta w := by
      by_contra hn
      have hm : w ∈ Finset.univ.filter (fun t => sigma t ≠ eta t) := by simp only [ne_eq,
          Finset.mem_filter, Finset.mem_univ, hn, not_false_eq_true, and_self]
      rw [hu] at hm
      exact hw (Finset.mem_singleton.mp hm)
    simp only [ne_eq, hw, not_false_eq_true, Function.update_of_ne, he]

section Additive
variable {E : Type*} [SeminormedAddCommGroup E]

theorem norm_sub_le_ham_of_adjacent (f : (V → C) → E) {alpha : ℝ}
    (hstep : ∀ sigma eta, hamCard sigma eta = 1 → ‖f sigma - f eta‖ ≤ alpha)
    (sigma eta : V → C) : ‖f sigma - f eta‖ ≤ alpha * ham sigma eta := by
  have main : ∀ k : ℕ, ∀ sigma eta, hamCard sigma eta = k →
      ‖f sigma - f eta‖ ≤ alpha * k := by
    intro k
    induction k with
    | zero =>
      intro sigma eta he
      have heq := hamCard_eq_zero he
      simp only [heq, sub_self, norm_zero, CharP.cast_eq_zero, mul_zero, Std.le_refl]
    | succ k ih =>
      intro sigma eta he
      obtain ⟨mid, hfirst, hrest⟩ := exists_intermediate he
      calc
        ‖f sigma - f eta‖ = ‖(f sigma - f mid) + (f mid - f eta)‖ := by
          congr 1
          abel
        _ ≤ ‖f sigma - f mid‖ + ‖f mid - f eta‖ := norm_add_le _ _
        _ ≤ alpha + alpha * k := add_le_add (hstep sigma mid hfirst) (ih mid eta hrest)
        _ = alpha * (k + 1 : ℕ) := by push_cast; ring
  exact main (hamCard sigma eta) sigma eta rfl

theorem norm_sub_le_ham_of_coordinates (f : (V → C) → E) {alpha : ℝ}
    (hstep : ∀ sigma u c, ‖f (Function.update sigma u c) - f sigma‖ ≤ alpha)
    (sigma eta : V → C) : ‖f sigma - f eta‖ ≤ alpha * ham sigma eta := by
  apply norm_sub_le_ham_of_adjacent f _ sigma eta
  intro x y hxy
  obtain ⟨u, he⟩ := exists_update_of_hamCard_eq_one hxy
  rw [he, norm_sub_rev]
  exact hstep x u _

end Additive

end
end ZeroFreeness

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts.Separator

open PottsCI
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false

variable {U S O C : Type*} [Fintype U] [Fintype S] [Fintype O] [Fintype C]

end
end ZeroFreeness.Potts.Separator

end

section
set_option autoImplicit true

namespace ZeroFreeness
open PottsCI
open scoped BigOperators
noncomputable section

namespace Potts
attribute [local instance] Classical.propDecidable
variable {V C : Type*} [Fintype V] [Fintype C]

end Potts
end
end ZeroFreeness

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts.Separator
open PottsCI Finset
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
variable {U S O C R : Type*}

def insideEmbedding : U ⊕ S ↪ Vertex U S O where
  toFun := Sum.elim Sum.inl (fun s => Sum.inr (Sum.inl s))
  inj' := by intro a b h; cases a <;> cases b <;> simp_all

@[simp] lemma insideEmbedding_inl (u : U) :
    (insideEmbedding (Sum.inl u) : Vertex U S O) = Sum.inl u := rfl

@[simp] lemma insideEmbedding_inr (s : S) :
    (insideEmbedding (Sum.inr s) : Vertex U S O) = Sum.inr (Sum.inl s) := rfl

def insideData (I : PinningData (Vertex U S O) C) : PinningData (U ⊕ S) C where
  graph := I.graph.comap insideEmbedding
  boundaryCount u := I.boundaryCount (insideEmbedding u)

variable [Fintype U] [Fintype S] [Fintype O] [Fintype C]

omit [Fintype C] in
lemma insideEdges_eq_filter (I : PinningData (Vertex U S O) C) :
    (insideData I).graph.edgeFinset.map insideEmbedding.sym2Map =
      I.graph.edgeFinset.filter (fun e => ¬ touchesOutside e) := by
  ext e
  constructor
  · intro he
    obtain ⟨f, hf, rfl⟩ := mem_map.mp he
    induction f using Sym2.ind with
    | _ a b =>
      have ha : (insideData I).graph.Adj a b := SimpleGraph.mem_edgeFinset.mp hf
      refine mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr ha, ?_⟩
      cases a <;> cases b <;> simp only [Function.Embedding.sym2Map_apply, Sym2.map_mk,
          insideEmbedding_inl, touchesOutside_mk, isOutside, Sum.elim_inl, or_self,
          not_false_eq_true, insideEmbedding_inr, Sum.elim_inr]
  · intro he
    obtain ⟨he, hn⟩ := mem_filter.mp he
    induction e using Sym2.ind with
    | _ a b =>
      have ha : I.graph.Adj a b := SimpleGraph.mem_edgeFinset.mp he
      rcases a with u | s | o <;> rcases b with v | t | p
      all_goals simp_all only [touchesOutside_mk, isOutside, Sum.elim_inl,
        Sum.elim_inr, false_or, or_false, true_or, not_true_eq_false]
      · exact mem_map.mpr ⟨s(Sum.inl u, Sum.inl v), SimpleGraph.mem_edgeFinset.mpr ha, rfl⟩
      · exact mem_map.mpr ⟨s(Sum.inl u, Sum.inr t), SimpleGraph.mem_edgeFinset.mpr ha, rfl⟩
      · exact mem_map.mpr ⟨s(Sum.inr s, Sum.inl v), SimpleGraph.mem_edgeFinset.mpr ha, rfl⟩
      · exact mem_map.mpr ⟨s(Sum.inr s, Sum.inr t), SimpleGraph.mem_edgeFinset.mpr ha, rfl⟩

omit [Fintype C] in
theorem insideWeight_eq_pinningProductWeight [CommSemiring R]
    (I : PinningData (Vertex U S O) C) (z : R) (α : U → C) (ξ : S → C) :
    insideWeight I z α ξ = pinningProductWeight (insideData I) z (Sum.elim α ξ) := by
  have he (e : Sym2 (U ⊕ S)) :
      partialEdgeWeight z (insideColor (O := O) α ξ) (insideEmbedding.sym2Map e) =
        edgeWeight z (Sum.elim α ξ) e := by
    induction e using Sym2.ind with
    | _ a b =>
      cases a <;> cases b <;>
        simp only [insideColor, Function.Embedding.sym2Map_apply, Sym2.map_mk, insideEmbedding_inl,
            partialEdgeWeight_mk, Sum.elim_inl, eq_comm, Option.some.injEq, exists_eq_left,
            edgeWeight_mk, insideEmbedding_inr, Sum.elim_inr]
      all_goals split_ifs <;> simp_all
  unfold insideWeight pinningProductWeight
  rw [← insideEdges_eq_filter, prod_map]
  simp only [he, Fintype.prod_sum_type, insideData, insideEmbedding_inl, insideEmbedding_inr,
    Sum.elim_inl, Sum.elim_inr]

def insideExponent (I : PinningData (Vertex U S O) C) (α : U → C) (ξ : S → C) : ℕ :=
  pinningExponent (insideData I) (Sum.elim α ξ)

theorem insideWeight_eq_pow [CommSemiring R] (I : PinningData (Vertex U S O) C)
    (z : R) (α : U → C) (ξ : S → C) : insideWeight I z α ξ = z ^ insideExponent I α ξ := by
  rw [insideWeight_eq_pinningProductWeight, pinningProductWeight_eq_pow]
  rfl

theorem insideWeight_zero_eq [CommSemiring R] (I : PinningData (Vertex U S O) C)
    (α : U → C) (ξ : S → C) :
    insideWeight I (0 : R) α ξ = if insideExponent I α ξ = 0 then 1 else 0 := by
  rw [insideWeight_eq_pow]
  cases insideExponent I α ξ <;> simp only [pow_zero, ↓reduceIte, ne_eq, Nat.add_eq_zero_iff,
      one_ne_zero, and_false, not_false_eq_true, zero_pow]

end
end ZeroFreeness.Potts.Separator

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts

open PottsCI Separator
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false

variable {O C R : Type*} [Fintype O] [Fintype C]

variable [CommSemiring R]

end
end ZeroFreeness.Potts

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts
open PottsCI Separator
noncomputable section
attribute [local instance] Classical.propDecidable

def HasSmallResponseLog (f g : ℂ → ℂ) (x : ℂ) (r alpha : ℝ) : Prop :=
  ∃ L : ℂ → ℂ, L x = 0 ∧ DifferentiableOn ℂ L (Metric.ball x r) ∧
    (∀ z ∈ Metric.ball x r, Complex.exp (L z) = (f z / f x) / (g z / g x)) ∧
    ∀ z ∈ Metric.ball x r, ‖L z‖ ≤ alpha

universe u v

end
end ZeroFreeness.Potts

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts.OptionBFS
open PottsCI PottsCI.FinDist Separator
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
universe u v
variable {O : Type u} {C : Type v} [Fintype O] [Fintype C]
local instance (priority := 2000) : DecidableEq (Option O) := Classical.decEq _

theorem inside_shell_card_le_bound (I : PinningData (Option O) C) {Δ L B : ℕ}
    (hd : I.DegreeBound Δ) (hB : (∑ j ∈ Finset.range (L + 2), Δ ^ j) ≤ B)
    (k : ℕ) (hk : k ≤ L) :
    Fintype.card (Inside I.graph k) + Fintype.card (BFS.Shell I.graph none k) ≤ B := by
  apply (inside_shell_card_le_geom I k Δ hd).trans
  apply le_trans _ hB
  apply Finset.sum_le_sum_of_subset
  exact Finset.range_mono (by omega)

end
end ZeroFreeness.Potts.OptionBFS

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts.Separator
open PottsCI PottsCI.FinDist
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
section Generic
variable {V W C : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  [Fintype C] [DecidableEq C]

lemma real_weight_eq_product (I : PinningData V C) (x : ℝ) (σ : V → C) :
    I.weight x σ = pinningProductWeight I x σ := by
  unfold PinningData.weight pinningProductWeight
  apply congrArg₂ (· * ·)
  · rfl
  · apply Finset.prod_congr (by ext e; simp only [SimpleGraph.mem_edgeFinset])
    intro e _
    induction e using Sym2.ind with
    | _ u v =>
      rw [PinningData.edgeFactor_mk, edgeWeight_mk]
      split_ifs <;> rfl

lemma real_partition_eq_product (I : PinningData V C) (x : ℝ) :
    I.partition x = pinningProductPartition I x := by
  unfold PinningData.partition pinningProductPartition
  apply Finset.sum_congr (by ext σ; simp only [Finset.mem_univ])
  intro σ _
  exact real_weight_eq_product I x σ

theorem weight_relabel (I : PinningData V C) (e : V ≃ W) (x : ℝ) (τ : W → C) :
    (relabelData I e).weight x τ = I.weight x ((relabelColouring e).symm τ) := by
  rw [real_weight_eq_product, real_weight_eq_product]
  exact pinningProductWeight_relabel I e x τ

theorem partition_relabel (I : PinningData V C) (e : V ≃ W) (x : ℝ) :
    (relabelData I e).partition x = I.partition x := by
  rw [real_partition_eq_product, real_partition_eq_product]
  exact pinningProductPartition_relabel I e x

theorem partition_relabel_pos (I : PinningData V C) (e : V ≃ W) (x : ℝ)
    (hZ : 0 < I.partition x) : 0 < (relabelData I e).partition x := by
  rw [partition_relabel]
  exact hZ

theorem gibbs_relabel (I : PinningData V C) (e : V ≃ W) (x : ℝ) (hx : 0 ≤ x)
    (hZ : 0 < I.partition x) (hZ' : 0 < (relabelData I e).partition x) :
    (relabelData I e).gibbs x hx hZ' =
      mapLaw (I.gibbs x hx hZ) (relabelColouring (C := C) e) := by
  apply FinDist.ext
  funext τ
  rw [mapLaw_equiv_w]
  change (relabelData I e).weight x τ / (relabelData I e).partition x =
    I.weight x ((relabelColouring e).symm τ) / I.partition x
  rw [weight_relabel, partition_relabel]

theorem map_gibbs_relabel {T : Type*} [Fintype T]
    (I : PinningData V C) (e : V ≃ W) (x : ℝ) (hx : 0 ≤ x)
    (hZ : 0 < I.partition x) (hZ' : 0 < (relabelData I e).partition x)
    (p : (W → C) → T) :
    mapLaw ((relabelData I e).gibbs x hx hZ') p =
      mapLaw (I.gibbs x hx hZ) (fun σ => p (relabelColouring e σ)) := by
  rw [gibbs_relabel I e x hx hZ hZ', mapLaw_comp]

theorem coordinate_marginal_gibbs_relabel {A : Type*} [Fintype A]
    (I : PinningData V C) (e : V ≃ W) (x : ℝ) (hx : 0 ≤ x)
    (hZ : 0 < I.partition x) (hZ' : 0 < (relabelData I e).partition x)
    (j : A → W) :
    mapLaw ((relabelData I e).gibbs x hx hZ') (fun τ a => τ (j a)) =
      mapLaw (I.gibbs x hx hZ) (fun σ a => σ (e.symm (j a))) := by
  exact map_gibbs_relabel I e x hx hZ hZ' (fun τ a => τ (j a))

end Generic
variable {V C : Type*} [Fintype V] [Fintype C]

theorem shellMarginal_relabel {U S O : Type*} [Fintype U] [Fintype S] [Fintype O]
    (I : PinningData V C) (e : V ≃ Vertex U S O) (x : ℝ) (hx : 0 ≤ x)
    (hZ : 0 < I.partition x) (hZ' : 0 < (relabelData I e).partition x) :
    shellMarginal (relabelData I e) x hx hZ' =
      mapLaw (I.gibbs x hx hZ) (fun σ s => σ (e.symm (Sum.inr (Sum.inl s)))) := by
  exact coordinate_marginal_gibbs_relabel I e x hx hZ hZ' (fun s => Sum.inr (Sum.inl s))

end
end ZeroFreeness.Potts.Separator

end

section
set_option autoImplicit true

namespace ZeroFreeness

open scoped BigOperators
open PottsCI PottsCI.FinDist

noncomputable section

variable {V C ι : Type*} [Fintype V] [DecidableEq C] [DecidableEq ι]

variable [Fintype C] [DecidableEq V]

variable [Fintype ι]

end

end ZeroFreeness

end

section
set_option autoImplicit true

namespace ZeroFreeness.BFS
open Finset PottsCI PottsCI.FinDist
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]

def restrictSphere (G : SimpleGraph V) (v : V) (r : ℕ) (σ : V → C) :
    {w : V // w ∈ shell G v r} → C := fun w => σ w.val

def sphereMarginal (μ : FinDist (V → C)) (G : SimpleGraph V) (v : V) (r : ℕ) :
    FinDist ({w : V // w ∈ shell G v r} → C) :=
  mapLaw μ (restrictSphere G v r)

omit [DecidableEq V] [Fintype C] in
lemma ham_restrictSphere (G : SimpleGraph V) (v : V) (offset R : ℕ) (i : Fin R)
    (σ τ : V → C) :
    ham (restrictSphere G v (offset + i.val + 1) σ)
      (restrictSphere G v (offset + i.val + 1) τ) =
      shellHam (shellLabelFrom G v offset R) i σ τ := by
  classical
  unfold ham hamCard
  rw [natCast_card_filter]
  change (∑ w : {w : V // w ∈ shell G v (offset + i.val + 1)},
    if σ w.val ≠ τ w.val then (1 : ℝ) else 0) = _
  trans ∑ w ∈ shell G v (offset + i.val + 1), if σ w ≠ τ w then (1 : ℝ) else 0
  · exact (sum_subtype (p := fun w : V => w ∈ shell G v (offset + i.val + 1))
      (shell G v (offset + i.val + 1)) (fun _ => Iff.rfl)
      (fun w : V => if σ w ≠ τ w then (1 : ℝ) else 0)).symm
  unfold shell shellHam
  rw [sum_filter]
  apply sum_congr rfl
  intro w _
  simp only [shellLabelFrom_eq_some_iff, mem_shell]
  by_cases h : σ w = τ w <;> simp only [h, ne_eq, not_true_eq_false, ↓reduceIte, ite_self,
      not_false_eq_true]

theorem W_sphereMarginal_le (μ ν : FinDist (V → C)) (G : SimpleGraph V)
    (v : V) (offset R : ℕ) (i : Fin R) :
    W ham (sphereMarginal μ G v (offset + i.val + 1))
      (sphereMarginal ν G v (offset + i.val + 1)) ≤
      W (shellHam (shellLabelFrom G v offset R) i) μ ν := by
  calc
    _ ≤ W (fun σ τ => ham (restrictSphere G v (offset + i.val + 1) σ)
        (restrictSphere G v (offset + i.val + 1) τ)) μ ν :=
      W_mapLaw_le _ _ ham ham_nonneg
    _ = _ := by
      congr 1
      funext σ τ
      exact ham_restrictSphere G v offset R i σ τ

theorem exists_low_W_sphereMarginal (μ ν : FinDist (V → C)) (G : SimpleGraph V)
    (v : V) {R : ℕ} (hR : 0 < R) {B : ℝ} (hCI : W ham μ ν ≤ B) :
    ∃ r : ℕ, 2 ≤ r ∧ r ≤ R + 1 ∧
      W ham (sphereMarginal μ G v r) (sphereMarginal ν G v r) ≤ B / R := by
  have : Nonempty (Fin R) := ⟨⟨0, hR⟩⟩
  obtain ⟨i, hi⟩ := exists_low_hamming_shell μ ν (shellLabelFrom G v 1 R) hCI
  refine ⟨1 + i.val + 1, by omega, by omega, ?_⟩
  exact (W_sphereMarginal_le μ ν G v 1 R i).trans (by simpa only [Fintype.card_fin] using hi)

end
end ZeroFreeness.BFS

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts
open PottsCI PottsCI.FinDist Finset
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
variable {O C : Type*} [Fintype O] [Fintype C]

def padRoot (a : C) (σ : O → C) : Option O → C := Option.elim' a σ

omit [Fintype C] in
theorem ham_padRoot (a : C) (σ τ : O → C) :
    ham (padRoot a σ) (padRoot a τ) = ham σ τ := by
  unfold ham hamCard
  rw [natCast_card_filter, natCast_card_filter, Fintype.sum_option]
  simp only [padRoot, Option.elim'_none, Option.elim'_some, ne_eq,
    not_true_eq_false, if_false, zero_add]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> simp_all

def paddedRootLaw (μ : FinDist (O → C)) (a : C) : FinDist (Option O → C) :=
  mapLaw μ (padRoot a)

theorem W_paddedRootLaw_le (μ ν : FinDist (O → C)) (a : C) :
    W ham (paddedRootLaw μ a) (paddedRootLaw ν a) ≤ W ham μ ν := by
  have ht := W_mapLaw_le (μ := μ) (ν := ν) (padRoot a) (padRoot a) ham ham_nonneg
  simpa only [ham_padRoot, paddedRootLaw] using ht

theorem exists_low_root_sphere (I : PinningData (Option O) C)
    (μ ν : FinDist (O → C)) (a : C) {R : ℕ} (hR : 0 < R)
    {B : ℝ} (hCI : W ham μ ν ≤ B) :
    ∃ r : ℕ, 2 ≤ r ∧ r ≤ R + 1 ∧
      W ham (BFS.sphereMarginal (paddedRootLaw μ a) I.graph none r)
        (BFS.sphereMarginal (paddedRootLaw ν a) I.graph none r) ≤ B / R :=
  BFS.exists_low_W_sphereMarginal _ _ I.graph none hR ((W_paddedRootLaw_le μ ν a).trans hCI)

end
end ZeroFreeness.Potts

end

section
set_option autoImplicit true

namespace PottsCI.FinDist
noncomputable section

def reenumerate {A : Type*} {i : Fintype A} [j : Fintype A]
    (μ : @FinDist A i) : @FinDist A j where
  w := @FinDist.w A i μ
  nonneg := @FinDist.nonneg A i μ
  sum_one := by
    have he : i = j := Subsingleton.elim _ _
    cases he
    exact @FinDist.sum_one A i μ

@[simp] theorem reenumerate_w {A : Type*} {i : Fintype A} [j : Fintype A]
    (μ : @FinDist A i) (a : A) : (reenumerate μ).w a = @FinDist.w A i μ a := rfl

@[simp] theorem reenumerate_same {A : Type*} [i : Fintype A]
    (μ : FinDist A) : reenumerate μ = μ := by
  apply FinDist.ext
  rfl

theorem W_reenumerate {A : Type*} {i : Fintype A} [j : Fintype A]
    (μ ν : @FinDist A i) (d : A → A → ℝ) :
    W d (reenumerate μ) (reenumerate ν) = @W A A i i d μ ν := by
  have he : i = j := Subsingleton.elim _ _
  cases he
  rw [reenumerate_same, reenumerate_same]

theorem reenumerate_mapLaw {A B : Type*} [Fintype A]
    {i : Fintype B} [j : Fintype B] (μ : FinDist A) (f : A → B) :
    reenumerate (@ZeroFreeness.mapLaw A B _ i μ f) = ZeroFreeness.mapLaw μ f := by
  have he : i = j := Subsingleton.elim _ _
  cases he
  exact reenumerate_same _

end
end PottsCI.FinDist

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts.OptionBFS
open PottsCI PottsCI.FinDist Separator
attribute [local instance] Classical.propDecidable
noncomputable section
variable {O C : Type*} [Fintype O] [Fintype C]
local instance (priority := 2000) optionBFSMarginalInsideFintype
    (G : SimpleGraph (Option O)) (k : ℕ) : Fintype (Inside G k) :=
  @Subtype.fintype O (fun o => some o ∈ BFS.ball G none k)
    (fun o => @Finset.decidableMem (Option O) (Classical.decEq _) (some o) (BFS.ball G none k))
    inferInstance
local instance (priority := 2000) optionBFSMarginalOutsideFintype
    (G : SimpleGraph (Option O)) (k : ℕ) : Fintype (BFS.Outside G none k) :=
  @Subtype.fintype (Option O) (fun w => w ∉ BFS.ball G none (k + 1))
    (fun w => @instDecidableNot (w ∈ BFS.ball G none (k + 1))
      (@Finset.decidableMem (Option O) (Classical.decEq _) w (BFS.ball G none (k + 1))))
    inferInstance
local instance (priority := 2000) optionBFSMarginalInsideEq (G : SimpleGraph (Option O)) (k : ℕ) :
    DecidableEq (Inside G k) := Classical.decEq _
local instance (priority := 2000) optionBFSMarginalShellEq (G : SimpleGraph (Option O)) (k : ℕ) :
    DecidableEq (BFS.Shell G none k) := Classical.decEq _
local instance (priority := 2000) optionBFSMarginalOutsideEq (G : SimpleGraph (Option O)) (k : ℕ) :
    DecidableEq (BFS.Outside G none k) := Classical.decEq _

theorem childSplit_shellMarginal_eq_sphere
    (I : PinningData (Option O) C) (a padding : C) (k : ℕ)
    (x : ℝ) (hx : 0 ≤ x)
    (hZ : 0 < (optionChildData I a).partition x)
    (hZ' : 0 < (childSplit I a k).partition x) :
    Separator.shellMarginal (childSplit I a k) x hx hZ' =
      reenumerate (BFS.sphereMarginal
        (paddedRootLaw ((optionChildData I a).gibbs x hx hZ) padding)
        I.graph none (k + 1)) := by
  unfold childSplit at hZ' ⊢
  rw [shellMarginal_relabel (optionChildData I a) (childEquiv I.graph k) x hx hZ hZ']
  unfold BFS.sphereMarginal paddedRootLaw
  rw [reenumerate_mapLaw, mapLaw_comp]
  congr 1
  funext σ s
  change σ ((childEquiv I.graph k).symm (Sum.inr (Sum.inl s))) = padRoot padding σ s.val
  rw [← some_childEquiv_symm_shell I.graph k s]
  rfl

def childGibbsShellLaw (I : PinningData (Option O) C) (a : C) (k : ℕ)
    (x : ℝ) (hx : 0 ≤ x) (hZ : 0 < (optionChildData I a).partition x) :
    FinDist (BFS.Shell I.graph none k → C) :=
  Separator.shellMarginal (childSplit I a k) x hx
    (partition_relabel_pos (optionChildData I a) (childEquiv I.graph k) x hZ)

theorem childGibbsShellLaw_eq_sphere
    (I : PinningData (Option O) C) (a padding : C) (k : ℕ)
    (x : ℝ) (hx : 0 ≤ x) (hZ : 0 < (optionChildData I a).partition x) :
    childGibbsShellLaw I a k x hx hZ =
      reenumerate (BFS.sphereMarginal
        (paddedRootLaw ((optionChildData I a).gibbs x hx hZ) padding)
        I.graph none (k + 1)) :=
  childSplit_shellMarginal_eq_sphere I a padding k x hx hZ _

theorem exists_low_childGibbsShellLaw_of_ci
    (I : PinningData (Option O) C) (a b : C) (x : ℝ) (hx : 0 ≤ x)
    (hZa : 0 < (optionChildData I a).partition x)
    (hZb : 0 < (optionChildData I b).partition x)
    {R : ℕ} (hR : 0 < R) {B : ℝ}
    (hCI : W ham ((optionChildData I a).gibbs x hx hZa)
      ((optionChildData I b).gibbs x hx hZb) ≤ B) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ R ∧
      W ham (childGibbsShellLaw I a k x hx hZa)
        (childGibbsShellLaw I b k x hx hZb) ≤ B / R := by
  obtain ⟨r, hr2, hrR, hr⟩ := exists_low_root_sphere I _ _ a hR hCI
  cases r with
  | zero => omega
  | succ k =>
    refine ⟨k, by omega, by omega, ?_⟩
    rw [childGibbsShellLaw_eq_sphere I a a, childGibbsShellLaw_eq_sphere I b a, W_reenumerate]
    exact hr

end
end ZeroFreeness.Potts.OptionBFS

end

section
set_option autoImplicit true

namespace ZeroFreeness

open scoped BigOperators
open PottsCI PottsCI.FinDist

noncomputable section

variable {S : Type*} [Fintype S]

def centeredAverageLogRatio (μ ν : FinDist S) (h η η' : S → ℂ) (anchor : S) : ℂ :=
  Complex.log (expectComplex μ (fun x => Complex.exp (h x - h anchor + η x))) -
    Complex.log (expectComplex ν (fun x => Complex.exp (h x - h anchor + η' x)))

theorem expectComplex_exp_center (μ : FinDist S) (h η : S → ℂ) (a : ℂ) :
    expectComplex μ (fun x => Complex.exp (h x + η x)) =
      Complex.exp a * expectComplex μ (fun x => Complex.exp (h x - a + η x)) := by
  have hc := complexAverage_exp_add_const μ.w (fun x => h x - a + η x) a
  change complexAverage μ.w (fun x => Complex.exp (h x + η x)) =
    Complex.exp a * complexAverage μ.w (fun x => Complex.exp (h x - a + η x))
  convert hc using 1
  congr 1
  funext x
  congr 1
  ring

theorem paper_complex_average_with_anchor (μ ν : FinDist S)
    (h η η' : S → ℂ) (d : S → S → ℝ) {A δ : ℝ}
    (hA : 0 ≤ A) (hδ : δ ∈ Set.Icc 0 (1 / 8 : ℝ))
    (hlip : ∀ x y, ‖h x - h y‖ ≤ A * d x y)
    (hosc : ∀ x y, ‖h x - h y‖ ≤ (1 / 8 : ℝ))
    (hη : ∀ x, ‖η x‖ ≤ δ) (hη' : ∀ x, ‖η' x‖ ≤ δ) (anchor : S) :
    expectComplex μ (fun x => Complex.exp (h x + η x)) ≠ 0 ∧
    expectComplex ν (fun x => Complex.exp (h x + η' x)) ≠ 0 ∧
    Complex.exp (centeredAverageLogRatio μ ν h η η' anchor) =
      expectComplex μ (fun x => Complex.exp (h x + η x)) /
        expectComplex ν (fun x => Complex.exp (h x + η' x)) ∧
    ‖centeredAverageLogRatio μ ν h η η' anchor‖ ≤ 2 * A * W d μ ν + 4 * δ := by
  have hu : ∀ x, ‖h x - h anchor + η x‖ ≤ (1 / 4 : ℝ) := by
    intro x
    have h := norm_add_le (h x - h anchor) (η x)
    have hh := hosc x anchor
    have he := hη x
    have hd := hδ.2
    linarith
  have hv : ∀ x, ‖h x - h anchor + η' x‖ ≤ (1 / 4 : ℝ) := by
    intro x
    have h := norm_add_le (h x - h anchor) (η' x)
    have hh := hosc x anchor
    have he := hη' x
    have hd := hδ.2
    linarith
  have hμ : expectComplex μ (fun x => Complex.exp (h x - h anchor + η x)) ≠ 0 :=
    complexAverage_exp_ne_zero μ.w μ.nonneg μ.sum_one _ hu
  have hν : expectComplex ν (fun x => Complex.exp (h x - h anchor + η' x)) ≠ 0 :=
    complexAverage_exp_ne_zero ν.w ν.nonneg ν.sum_one _ hv
  have hcμ := expectComplex_exp_center μ h η (h anchor)
  have hcν := expectComplex_exp_center ν h η' (h anchor)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hcμ]
    exact mul_ne_zero (Complex.exp_ne_zero _) hμ
  · rw [hcν]
    exact mul_ne_zero (Complex.exp_ne_zero _) hν
  · rw [centeredAverageLogRatio, Complex.exp_sub, Complex.exp_log hμ, Complex.exp_log hν]
    rw [hcμ, hcν, mul_div_mul_left _ _ (Complex.exp_ne_zero _)]
  · apply complex_average_comparison_W (μ := μ) (ν := ν)
      (fun x => h x - h anchor) η (fun x => h x - h anchor) η' d hA δ hδ.2
      (fun x => hosc x anchor) (fun x => hosc x anchor) hη hη'
    intro x y
    have heq : (h x - h anchor) - (h y - h anchor) = h x - h y := by ring
    rw [heq]
    exact hlip x y

end

end ZeroFreeness

end

section
set_option autoImplicit true

namespace ZeroFreeness
open PottsCI PottsCI.FinDist
noncomputable section
variable {S : Type*} [Fintype S]

def analyticCenteredLog (μ ν : FinDist S) (h η θ : S → ℂ → ℂ)
    (anchor : S) (z : ℂ) : ℂ :=
  centeredAverageLogRatio μ ν (fun i => h i z) (fun i => η i z) (fun i => θ i z) anchor

theorem analyticCenteredLog_differentiable (μ ν : FinDist S)
    (h η θ : S → ℂ → ℂ) (anchor : S) (D : Set ℂ)
    (hh : ∀ i, DifferentiableOn ℂ (h i) D)
    (hη : ∀ i, DifferentiableOn ℂ (η i) D)
    (hθ : ∀ i, DifferentiableOn ℂ (θ i) D)
    (hosc : ∀ z ∈ D, ∀ i j, ‖h i z - h j z‖ ≤ (1 / 8 : ℝ))
    (hbη : ∀ z ∈ D, ∀ i, ‖η i z‖ ≤ (1 / 8 : ℝ))
    (hbθ : ∀ z ∈ D, ∀ i, ‖θ i z‖ ≤ (1 / 8 : ℝ)) :
    DifferentiableOn ℂ (analyticCenteredLog μ ν h η θ anchor) D := by
  have ha (e : S → ℂ → ℂ) (he : ∀ i, DifferentiableOn ℂ (e i) D)
      (hb : ∀ z ∈ D, ∀ i, ‖e i z‖ ≤ (1 / 8 : ℝ)) (π : FinDist S) :
      DifferentiableOn ℂ (fun z => Complex.log
        (expectComplex π (fun i => Complex.exp (h i z - h anchor z + e i z)))) D := by
    apply differentiableOn_log_complexAverage_exp π.w π.nonneg π.sum_one
    · intro i
      exact ((hh i).sub (hh anchor)).add (he i)
    · intro z hz i
      have ht := norm_add_le (h i z - h anchor z) (e i z)
      have ho := hosc z hz i anchor
      have hb' := hb z hz i
      linarith
  exact (ha η hη hbη μ).sub (ha θ hθ hbθ ν)

theorem analyticCenteredLog_zero (μ ν : FinDist S) (h η θ : S → ℂ → ℂ)
    (anchor : S) (x : ℂ) (hh : ∀ i, h i x = 0) (hη : ∀ i, η i x = 0)
    (hθ : ∀ i, θ i x = 0) : analyticCenteredLog μ ν h η θ anchor x = 0 := by
  simp only [analyticCenteredLog, centeredAverageLogRatio, hh, hη, hθ,
    sub_self, add_zero]
  change Complex.log (complexAverage μ.w (fun _ => Complex.exp (0 : ℂ))) -
    Complex.log (complexAverage ν.w (fun _ => Complex.exp (0 : ℂ))) = 0
  rw [log_complexAverage_exp_zero μ.w μ.sum_one,
    log_complexAverage_exp_zero ν.w ν.sum_one, sub_self]

end
end ZeroFreeness

end

section
set_option autoImplicit true

namespace ZeroFreeness
open PottsCI PottsCI.FinDist
noncomputable section
variable {S : Type*} [Fintype S]

end
end ZeroFreeness

end

section
set_option autoImplicit true

namespace ZeroFreeness
noncomputable section

def principalResponseLog (f : ℂ → ℂ) (x z : ℂ) : ℂ := Complex.log (f z / f x)

theorem principalResponseLog_control (f : ℂ → ℂ) {x : ℂ} {r alpha : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.ball x r)) (hx : f x ≠ 0)
    (hbound : ∀ z ∈ Metric.ball x r,
      ‖f z / f x - 1‖ ≤ min (1 / 2 : ℝ) (alpha / 12)) :
    principalResponseLog f x x = 0 ∧
      DifferentiableOn ℂ (principalResponseLog f x) (Metric.ball x r) ∧
      (∀ z ∈ Metric.ball x r, Complex.exp (principalResponseLog f x z) = f z / f x) ∧
      ∀ z ∈ Metric.ball x r, ‖principalResponseLog f x z‖ ≤ alpha / 8 := by
  have hhalf (z : ℂ) (hz : z ∈ Metric.ball x r) :
      ‖f z / f x - 1‖ ≤ (1 / 2 : ℝ) := (hbound z hz).trans (min_le_left _ _)
  have hslit (z : ℂ) (hz : z ∈ Metric.ball x r) : f z / f x ∈ Complex.slitPlane := by
    have hs := Complex.mem_slitPlane_of_norm_lt_one ((hhalf z hz).trans_lt (by norm_num))
    simpa only [add_sub_cancel] using hs
  refine ⟨by simp only [principalResponseLog, ne_eq, hx, not_false_eq_true, div_self,
      Complex.log_one], ?_, ?_, ?_⟩
  · exact (hf.div_const _).clog hslit
  · intro z hz
    exact Complex.exp_log (Complex.slitPlane_ne_zero (hslit z hz))
  · intro z hz
    have hb := Complex.norm_log_one_add_half_le_self (hhalf z hz)
    simp only [add_sub_cancel] at hb
    have ha := (hbound z hz).trans (min_le_right _ _)
    change ‖Complex.log (f z / f x)‖ ≤ _
    linarith

namespace Potts.Separator
open PottsCI
attribute [local instance] Classical.propDecidable

end Potts.Separator
end
end ZeroFreeness

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts.Separator
open PottsCI PottsCI.FinDist
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
variable {U S O C : Type*} [Fintype U] [Fintype S] [Fintype O] [Fintype C] [Nonempty C]

end
end ZeroFreeness.Potts.Separator

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts
open PottsCI
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
section Generic
variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
local instance hardCountConfigDecEq : DecidableEq (V → C) := Classical.decEq _

end Generic

variable {V C : Type*} [Fintype V] [Fintype C]

end
end ZeroFreeness.Potts

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts
open PottsCI
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {O C : Type*} [Fintype O] [Fintype C]

namespace Separator
variable {U S : Type*} [Fintype U] [Fintype S]

end Separator
end
end ZeroFreeness.Potts

end

section
set_option autoImplicit true

namespace ZeroFreeness
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section

section Configurations
variable {V C P : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C] [Fintype P]

end Configurations
end
end ZeroFreeness

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts.Separator
open PottsCI
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {U S O C : Type*} [Fintype U] [Fintype S] [Fintype O] [Fintype C]

end
end ZeroFreeness.Potts.Separator

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts.Separator
open PottsCI PottsCI.FinDist
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
variable {U S O C : Type*} [Fintype U] [Fintype S] [Fintype O] [Fintype C]

end
end ZeroFreeness.Potts.Separator

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts.Separator
open PottsCI
attribute [local instance] Classical.propDecidable
noncomputable section
variable {U S O C : Type*} [Fintype U] [Fintype S] [Fintype O] [Fintype C]

end
end ZeroFreeness.Potts.Separator

end

section
set_option autoImplicit true

namespace ZeroFreeness
open PottsCI PottsCI.FinDist
noncomputable section
variable {S : Type*} [Fintype S]

end
end ZeroFreeness

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts.Separator
open PottsCI PottsCI.FinDist
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
variable {U S O C : Type*} [Fintype U] [Fintype S] [Fintype O] [Fintype C] [Nonempty C]

end
end ZeroFreeness.Potts.Separator

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts
noncomputable section

theorem exists_geometric_transfer_scales (Delta : ℕ) (cost : ℝ) :
    ∃ L B : ℕ, 0 < L ∧ 64 * cost ≤ (L : ℝ) ∧
      (∑ j ∈ Finset.range (L + 2), Delta ^ j) ≤ B ∧
      ∃ alpha : ℝ, 0 < alpha ∧ alpha ≤ (1 / 16 : ℝ) ∧
        alpha * (B : ℝ) ≤ 1 / 16 := by
  obtain ⟨L, hL⟩ := exists_nat_gt (64 * max cost 1)
  have hmax : (1 : ℝ) ≤ max cost 1 := le_max_right _ _
  have hLpos : 0 < L := by exact_mod_cast (show (0 : ℝ) < L by linarith)
  let B : ℕ := ∑ j ∈ Finset.range (L + 2), Delta ^ j
  let alpha : ℝ := 1 / (32 * ((B : ℝ) + 1))
  have hB : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  have ha : 0 < alpha := by dsimp [alpha]; positivity
  have he : alpha * (32 * ((B : ℝ) + 1)) = 1 := by
    dsimp [alpha]
    exact div_mul_cancel₀ 1 (by positivity)
  refine ⟨L, B, hLpos, ?_, le_rfl, alpha, ha, ?_, ?_⟩
  · have hc := le_max_left cost 1
    linarith
  · linarith [mul_nonneg ha.le hB]
  · linarith

theorem positive_shell_budget_closes {L : ℕ} {cost alpha W delta : ℝ}
    (hL : 0 < L) (hcost : 64 * cost ≤ (L : ℝ)) (ha : 0 ≤ alpha)
    (hW : W ≤ cost / L) (hd : delta ≤ alpha / 8) :
    2 * alpha * W + 4 * delta ≤ alpha := by
  have hp : (0 : ℝ) < L := by exact_mod_cast hL
  have hc : cost / L ≤ (1 / 64 : ℝ) := by
    apply (div_le_iff₀ hp).mpr
    linarith
  have hbound := mul_le_mul_of_nonneg_left (hW.trans hc) (show 0 ≤ 2 * alpha by positivity)
  linarith

end
end ZeroFreeness.Potts

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts.Component
open Finset PottsCI ZeroFreeness.Potts.Separator
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
local instance (priority := 3000) (A : Type*) : DecidableEq A := Classical.decEq A
variable {U O V C R : Type*}

def leftEmbedding : U ↪ U ⊕ O where
  toFun := Sum.inl
  inj' := Sum.inl_injective

def rightEmbedding : O ↪ U ⊕ O where
  toFun := Sum.inr
  inj' := Sum.inr_injective

def leftData (I : PinningData (U ⊕ O) C) : PinningData U C where
  graph := I.graph.comap leftEmbedding
  boundaryCount u := I.boundaryCount (Sum.inl u)

def rightData (I : PinningData (U ⊕ O) C) : PinningData O C where
  graph := I.graph.comap rightEmbedding
  boundaryCount o := I.boundaryCount (Sum.inr o)

def Separated (I : PinningData (U ⊕ O) C) : Prop :=
  ∀ u o, ¬ I.graph.Adj (Sum.inl u) (Sum.inr o)

section SumSplit
variable [Fintype U] [Fintype O]

variable [CommSemiring R]

def colouringEquiv : ((U ⊕ O) → C) ≃ (U → C) × (O → C) where
  toFun σ := (fun u => σ (Sum.inl u), fun o => σ (Sum.inr o))
  invFun p := Sum.elim p.1 p.2
  left_inv σ := by funext v; cases v <;> rfl
  right_inv p := by cases p; rfl

variable [Fintype C]

end SumSplit

def restrictData (I : PinningData V C) (p : V → Prop) : PinningData {v // p v} C where
  graph := I.graph.comap Subtype.val
  boundaryCount v := I.boundaryCount v.val

def cutEquiv (p : V → Prop) : V ≃ {v // p v} ⊕ {v // ¬ p v} where
  toFun v := if h : p v then Sum.inl ⟨v, h⟩ else Sum.inr ⟨v, h⟩
  invFun := Sum.elim Subtype.val Subtype.val
  left_inv v := by dsimp only; split_ifs <;> rfl
  right_inv v := by rcases v with ⟨v, h⟩ | ⟨v, h⟩ <;> simp only [Sum.elim_inl, h, ↓reduceDIte,
      Sum.elim_inr]

section Cut
variable [Fintype V] [Fintype C]

theorem restrictData_degreeBound (I : PinningData V C) (p : V → Prop)
    (hclosed : ∀ u, p u → ∀ w, I.graph.Adj u w → p w)
    {Δ : ℕ} (hd : I.DegreeBound Δ) : (restrictData I p).DegreeBound Δ := by
  intro u
  have hg : (restrictData I p).graph.degree u = I.graph.degree u.val := by
    apply SimpleGraph.degree_induce_of_neighborSet_subset
    intro w hw
    exact hclosed u.val u.property w hw
  change (restrictData I p).graph.degree u + (∑ c : C, I.boundaryCount u.val c) ≤ Δ
  rw [hg]
  exact hd u.val

end Cut

abbrev RootComponent (G : SimpleGraph V) (v : V) := {w : V // G.Reachable v w}

variable [Fintype V] [Fintype C]

end
end ZeroFreeness.Potts.Component

end

section
set_option autoImplicit true

namespace ZeroFreeness
noncomputable section

namespace Potts
open PottsCI Separator
attribute [local instance] Classical.propDecidable

end Potts
end
end ZeroFreeness

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts.Component
open PottsCI ZeroFreeness.Potts.Separator
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false
variable {O C R : Type*} [Fintype O] [Fintype C]

def optionInRootComponent (I : PinningData (Option O) C) (o : O) : Prop :=
  I.graph.Reachable none (some o)

def optionComponentChildData (I : PinningData (Option O) C) (a : C) :
    PinningData {o : O // optionInRootComponent I o} C :=
  restrictData (optionChildData I a) (optionInRootComponent I)

def optionCommonRemainderData (I : PinningData (Option O) C) :
    PinningData {o : O // ¬ optionInRootComponent I o} C :=
  restrictData (optionMiddleData I) (fun o => ¬ optionInRootComponent I o)

lemma optionInRootComponent_closed (I : PinningData (Option O) C) (a : C)
    (u : O) (hu : optionInRootComponent I u) (w : O)
    (hadj : (optionChildData I a).graph.Adj u w) : optionInRootComponent I w :=
  hu.trans (show I.graph.Adj (some u) (some w) from hadj).reachable

lemma optionOutside_not_root_adj (I : PinningData (Option O) C) (o : O)
    (ho : ¬ optionInRootComponent I o) : ¬ I.graph.Adj none (some o) :=
  fun hadj => ho hadj.reachable

theorem optionChild_remainder_eq_common (I : PinningData (Option O) C) (a : C) :
    restrictData (optionChildData I a) (fun o => ¬ optionInRootComponent I o) =
      optionCommonRemainderData I := by
  unfold optionCommonRemainderData restrictData
  congr 1
  funext o c
  rw [optionChildData_count]
  simp only [optionOutside_not_root_adj I o.val o.property, false_and, ↓reduceIte, add_zero,
      optionMiddleData]

theorem optionComponentChildData_degreeBound (I : PinningData (Option O) C)
    {Δ : ℕ} (hd : I.DegreeBound Δ) (a : C) :
    (optionComponentChildData I a).DegreeBound Δ :=
  restrictData_degreeBound _ _ (optionInRootComponent_closed I a)
    (optionChildData_degreeBound I hd a)

theorem optionCommonRemainderData_degreeBound (I : PinningData (Option O) C)
    {Δ : ℕ} (hd : I.DegreeBound Δ) : (optionCommonRemainderData I).DegreeBound Δ := by
  have hm : (optionMiddleData I).DegreeBound Δ := by
    intro o
    have h := hd (some o)
    have hg := optionMiddleData_degree I o
    change (optionMiddleData I).graph.degree o +
      (∑ c : C, I.boundaryCount (some o) c) ≤ Δ
    unfold PinningData.constraintDegree at h
    omega
  have hc (u : O) (hu : ¬ optionInRootComponent I u) (w : O)
      (hadj : (optionMiddleData I).graph.Adj u w) : ¬ optionInRootComponent I w := by
    intro hw
    exact hu (hw.trans (show I.graph.Adj (some w) (some u) from hadj.symm).reachable)
  convert restrictData_degreeBound _ (fun o => ¬ optionInRootComponent I o) hc hm using 1
  rfl

theorem optionComponentChild_card_le (I : PinningData (Option O) C) :
    Fintype.card {o : O // optionInRootComponent I o} ≤
      Fintype.card (RootComponent I.graph none) := by
  apply Fintype.card_le_of_injective
    (fun o : {o : O // optionInRootComponent I o} =>
      (⟨some o.val, o.property⟩ : RootComponent I.graph none))
  intro u w he
  exact Subtype.ext (Option.some.inj (congrArg Subtype.val he))

theorem optionCommonRemainder_card_lt_parent (I : PinningData (Option O) C) :
    Fintype.card {o : O // ¬ optionInRootComponent I o} < Fintype.card (Option O) := by
  have h := Fintype.card_le_of_injective
    (Subtype.val : {o : O // ¬ optionInRootComponent I o} → O) Subtype.coe_injective
  rw [Fintype.card_option]
  omega

end
end ZeroFreeness.Potts.Component

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts
open PottsCI Separator
noncomputable section
attribute [local instance] Classical.propDecidable
universe u v

end
end ZeroFreeness.Potts

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts.OptionBFS
open PottsCI PottsCI.FinDist Separator
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
universe u v
variable {O : Type u} {C : Type v} [Fintype O] [Fintype C] [Nonempty C]
local instance (priority := 2000) : DecidableEq (Option O) := Classical.decEq _
attribute [local instance] optionBFSMarginalInsideEq optionBFSMarginalShellEq
  optionBFSMarginalOutsideEq optionBFSMarginalInsideFintype optionBFSMarginalOutsideFintype

end
end ZeroFreeness.Potts.OptionBFS

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts
open PottsCI
noncomputable section
attribute [local instance] Classical.propDecidable
universe u v

end
end ZeroFreeness.Potts

end

section
set_option autoImplicit true

namespace ZeroFreeness
open PottsCI
open scoped BigOperators
noncomputable section

namespace Potts
attribute [local instance] Classical.propDecidable
variable {V C : Type*} [Fintype V] [Fintype C] [Nonempty C]

end Potts
end
end ZeroFreeness

end

section
set_option autoImplicit true

namespace ZeroFreeness
open PottsCI
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section

namespace Potts
variable {V C : Type*} [Fintype V] [Fintype C]

end Potts
end
end ZeroFreeness

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts
open PottsCI Separator
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false
variable {O C : Type*} [Fintype O] [Fintype C]

theorem option_exists_zero_root_boundary (I : PinningData (Option O) C)
    {Δ : ℕ} (hd : I.DegreeBound Δ) (hq : Δ + 1 ≤ Fintype.card C) :
    ∃ a : C, I.boundaryCount none a = 0 := by
  have hc := card_hardList_of_succ_le I hd hq none
  have hn : (I.hardList none).Nonempty := by
    rw [← Finset.card_pos]
    omega
  obtain ⟨a, ha⟩ := hn
  exact ⟨a, (Finset.mem_filter.mp ha).2⟩

end
end ZeroFreeness.Potts

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts
open PottsCI Separator
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
universe u v

end
end ZeroFreeness.Potts

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts
open PottsCI Separator
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false

variable {V C R : Type*} [Fintype V] [Fintype C]

def rootOptionEquiv (v : V) : V ≃ Option {w : V // w ≠ v} :=
  (Equiv.optionSubtypeNe v).symm

@[simp] theorem rootOptionEquiv_root (v : V) : rootOptionEquiv v v = none :=
  Equiv.optionSubtypeNe_symm_self v

@[simp] theorem rootOptionEquiv_symm_none (v : V) :
    (rootOptionEquiv v).symm none = v := rfl

@[simp] theorem rootOptionEquiv_symm_some (v : V) (w : {w : V // w ≠ v}) :
    (rootOptionEquiv v).symm (some w) = w.val := rfl

def rootOptionData (I : PinningData V C) (v : V) :
    PinningData (Option {w : V // w ≠ v}) C := relabelData I (rootOptionEquiv v)

theorem rootOptionData_degreeBound (I : PinningData V C) (v : V)
    {Δ : ℕ} (hd : I.DegreeBound Δ) : (rootOptionData I v).DegreeBound Δ :=
  relabelData_degreeBound I _ hd

theorem rootOptionData_card (v : V) :
    Fintype.card (Option {w : V // w ≠ v}) = Fintype.card V :=
  Fintype.card_congr (rootOptionEquiv v).symm

theorem rootDeletedData_card_lt (v : V) :
    Fintype.card {w : V // w ≠ v} < Fintype.card V := by
  rw [← rootOptionData_card v, Fintype.card_option]
  omega

end
end ZeroFreeness.Potts

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts
open PottsCI Separator
noncomputable section
attribute [local instance] Classical.propDecidable
universe u v

end
end ZeroFreeness.Potts

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts
open PottsCI
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
universe u v

end
end ZeroFreeness.Potts

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts.OptionBFS
open PottsCI PottsCI.FinDist Separator
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] optionBFSMarginalInsideEq optionBFSMarginalShellEq
  optionBFSMarginalOutsideEq optionBFSMarginalInsideFintype optionBFSMarginalOutsideFintype
universe u v
variable {O : Type u} {C : Type v} [Fintype O] [Fintype C] [Nonempty C]

end
end ZeroFreeness.Potts.OptionBFS

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts
open PottsCI
noncomputable section
attribute [local instance] Classical.propDecidable
universe u v

end
end ZeroFreeness.Potts

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts

open PottsCI Metric

attribute [local instance] Classical.propDecidable

noncomputable section

variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]

end
end ZeroFreeness.Potts

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts
open PottsCI Separator Set Metric
noncomputable section
attribute [local instance] Classical.propDecidable
universe u v

end
end ZeroFreeness.Potts

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts
open PottsCI Set Metric
noncomputable section
attribute [local instance] Classical.propDecidable
universe u v

end
end ZeroFreeness.Potts

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
open PottsCI ZeroFreeness.Potts
noncomputable section
attribute [local instance] Classical.propDecidable
universe u v
variable (C : Type v) [Fintype C] [Nonempty C]

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix

end ZeroFreeness.Appendix

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts
open PottsCI Finset
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
universe u v
variable {V W T : Type u} {C : Type v} [Fintype V] [Fintype W]

end
end ZeroFreeness.Potts

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts
open PottsCI Separator Component
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
local instance (priority := 3000) ambientRealizationDecEq (T : Type*) : DecidableEq T :=
  Classical.decEq T
set_option linter.unusedSectionVars false
universe u v w
variable {V : Type u} {A : Type v} {C : Type w}
  [Fintype V] [Fintype A] [Fintype C]

namespace AmbientRealization

end AmbientRealization

end
end ZeroFreeness.Potts

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts
open PottsCI PottsCI.FinDist
noncomputable section
attribute [local instance] Classical.propDecidable
local instance (priority := 3000) graphClassInputsDecEq (T : Type*) : DecidableEq T :=
  Classical.decEq T
universe u v

namespace GraphClass

end GraphClass
end
end ZeroFreeness.Potts

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts
open PottsCI
noncomputable section
attribute [local instance] Classical.propDecidable
universe u v

end
end ZeroFreeness.Potts

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts
open PottsCI PottsCI.FinDist Separator
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
local instance (priority := 3000) rootLawRelabelDecEq (T : Type*) : DecidableEq T :=
  Classical.decEq T
set_option linter.unusedSectionVars false
variable {O A C : Type*} [Fintype O] [Fintype A] [Fintype C]

end
end ZeroFreeness.Potts

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts
open PottsCI PottsCI.FinDist Separator
noncomputable section
attribute [local instance] Classical.propDecidable
local instance (priority := 3000) graphClassCouplingDecEq (T : Type*) : DecidableEq T :=
  Classical.decEq T
universe u v

end
end ZeroFreeness.Potts

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts.PinningLeaves
open PottsCI Separator
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
universe u v
variable {V : Type u} {C : Type v} [Fintype V] [Fintype C]

end
end ZeroFreeness.Potts.PinningLeaves

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts

end ZeroFreeness.Potts

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts
open PottsCI
noncomputable section
attribute [local instance] Classical.propDecidable
universe u v

section Cited
local instance (priority := 3000) externalCriticalDecEq (T : Type*) : DecidableEq T :=
  Classical.decEq T

end Cited

end
end ZeroFreeness.Potts

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix
open PottsCI ZeroFreeness.Potts
noncomputable section
attribute [local instance] Classical.propDecidable
universe u v
variable (C : Type v) [Fintype C] [Nonempty C]

end
end ZeroFreeness.Appendix

end

section
set_option autoImplicit true

namespace ZeroFreeness.LeeYang
open PottsCI ZeroFreeness.Potts ZeroFreeness.Appendix
noncomputable section
universe u v
variable (C : Type v) [Fintype C] [Nonempty C]

def allPinningFamily : PinningFamily.{u,v} C where
  contains := fun _ => True
  restrict_mem := by intros; trivial

end
end ZeroFreeness.LeeYang

end

section
set_option autoImplicit true

namespace ZeroFreeness.LeeYang

open PottsCI ZeroFreeness.Potts
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false

variable {V C : Type*} [Fintype V] [Fintype C]

def oneField : V → C → ℂ := fun _ _ => 1

def fieldWeight (I : PinningData V C) (ℓ : V → C → ℂ) (σ : V → C) : ℂ :=
  if I.HardAdmissible σ then ∏ v, ℓ v (σ v) else 0

def fieldPartition (I : PinningData V C) (ℓ : V → C → ℂ) : ℂ :=
  ∑ σ : V → C, fieldWeight I ℓ σ

@[simp] theorem oneField_apply (v : V) (c : C) : oneField v c = 1 := rfl

theorem fieldWeight_eq_hardWeight_mul (I : PinningData V C)
    (ℓ : V → C → ℂ) (σ : V → C) :
    fieldWeight I ℓ σ = (I.weight 0 σ : ℂ) * ∏ v, ℓ v (σ v) := by
  rw [I.weight_zero_eq]
  by_cases h : I.HardAdmissible σ <;> simp only [fieldWeight, h, ↓reduceIte, Complex.ofReal_one,
      one_mul, Complex.ofReal_zero, zero_mul]

@[simp] theorem fieldWeight_one (I : PinningData V C) (σ : V → C) :
    fieldWeight I oneField σ = (I.weight 0 σ : ℂ) := by
  simp only [fieldWeight_eq_hardWeight_mul, oneField_apply, Finset.prod_const_one, mul_one]

@[simp] theorem fieldPartition_one (I : PinningData V C) :
    fieldPartition I oneField = (I.partition 0 : ℂ) := by
  simp only [fieldPartition, fieldWeight_one, PinningData.partition, Complex.ofReal_sum]

theorem fieldPartition_one_ne_zero [Nonempty C] (I : PinningData V C) {Δ : ℕ}
    (hdegree : I.DegreeBound Δ) (hq : Δ + 1 ≤ Fintype.card C) :
    fieldPartition I oneField ≠ 0 := by
  rw [fieldPartition_one]
  exact_mod_cast (partition_zero_pos_of_succ_le I hdegree hq).ne'

end
end ZeroFreeness.LeeYang

end

section
set_option autoImplicit true

namespace ZeroFreeness.LeeYang
noncomputable section
set_option linter.unusedSectionVars false
variable {V W T C : Type*}

def fieldPull (e : W → V) (ℓ : V → C → ℂ) : W → C → ℂ :=
  fun w c => ℓ (e w) c

def fieldLine (d : V → C → ℂ) (z : ℂ) : V → C → ℂ :=
  fun v c => 1 + z * d v c

def DirectionBound (d : V → C → ℂ) : Prop := ∀ v c, ‖d v c‖ ≤ 1

@[simp] theorem fieldPull_apply (e : W → V) (ℓ : V → C → ℂ) (w : W) (c : C) :
    fieldPull e ℓ w c = ℓ (e w) c := rfl

@[simp] theorem fieldLine_apply (d : V → C → ℂ) (z : ℂ) (v : V) (c : C) :
    fieldLine d z v c = 1 + z * d v c := rfl

@[simp] theorem fieldPull_id (ℓ : V → C → ℂ) : fieldPull id ℓ = ℓ := rfl

@[simp] theorem fieldPull_comp (e : W → V) (f : T → W) (ℓ : V → C → ℂ) :
    fieldPull f (fieldPull e ℓ) = fieldPull (e ∘ f) ℓ := rfl

@[simp] theorem fieldPull_oneField (e : W → V) :
    fieldPull e (oneField : V → C → ℂ) = oneField := rfl

@[simp] theorem fieldPull_fieldLine (e : W → V) (d : V → C → ℂ) (z : ℂ) :
    fieldPull e (fieldLine d z) = fieldLine (fieldPull e d) z := rfl

@[simp] theorem fieldLine_zero (d : V → C → ℂ) : fieldLine d 0 = oneField := by
  funext v c
  simp only [fieldLine, zero_mul, add_zero, oneField]

theorem DirectionBound.pull {d : V → C → ℂ} (hd : DirectionBound d) (e : W → V) :
    DirectionBound (fieldPull e d) := fun w c => hd (e w) c

theorem fieldLine_dist_one_le {d : V → C → ℂ} (hd : DirectionBound d)
    (z : ℂ) (v : V) (c : C) : ‖fieldLine d z v c - 1‖ ≤ ‖z‖ := by
  simp only [fieldLine, add_sub_cancel_left, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg z) (hd v c)

end
end ZeroFreeness.LeeYang

end

section
set_option autoImplicit true

namespace ZeroFreeness.LeeYang
open PottsCI ZeroFreeness.Potts
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false

variable {V C : Type*} [Fintype V] [Fintype C]

def fieldCurve (I : PinningData V C) (d : V → C → ℂ) (z : ℂ) : ℂ :=
  fieldPartition I (fieldLine d z)

@[simp] theorem fieldCurve_zero (I : PinningData V C) (d : V → C → ℂ) :
    fieldCurve I d 0 = (I.partition 0 : ℂ) := by
  simp only [fieldCurve, fieldLine_zero, fieldPartition_one]

theorem fieldCurve_differentiable (I : PinningData V C) (d : V → C → ℂ) :
    Differentiable ℂ (fieldCurve I d) := by
  unfold fieldCurve fieldPartition fieldWeight
  apply Differentiable.fun_sum
  intro σ _
  split_ifs
  · apply Differentiable.fun_finsetProd
    intro v _
    exact (differentiable_const (1 : ℂ)).add (differentiable_id.mul_const (d v (σ v)))
  · exact differentiable_const _

def CurveNonzeroOn (I : PinningData V C) (d : V → C → ℂ) (r : ℝ) : Prop :=
  ∀ z ∈ Metric.ball 0 r, fieldCurve I d z ≠ 0

def CurveRootResponses (I : PinningData (Option V) C)
    (d : Option V → C → ℂ) (r α : ℝ) : Prop :=
  ∀ a b : C, HasSmallResponseLog
    (fieldCurve (optionChildData I a) (fieldPull some d))
    (fieldCurve (optionChildData I b) (fieldPull some d)) 0 r α

theorem exists_curve_response_log (I : PinningData V C) (d : V → C → ℂ)
    {r : ℝ} (hr : 0 < r) (hnz : CurveNonzeroOn I d r) :
    ∃ L : ℂ → ℂ, L 0 = 0 ∧ DifferentiableOn ℂ L (Metric.ball 0 r) ∧
      ∀ z ∈ Metric.ball 0 r, Complex.exp (L z) = fieldCurve I d z / fieldCurve I d 0 := by
  obtain ⟨L, h0, hd, he⟩ := exists_normalized_log_on_ball (fieldCurve I d) hr
    (fieldCurve_differentiable I d).differentiableOn hnz
  exact ⟨L, h0, fun z hz => (hd z hz).differentiableAt.differentiableWithinAt, he⟩

theorem fieldPartition_of_isEmpty [IsEmpty V] (I : PinningData V C)
    (ℓ : V → C → ℂ) : fieldPartition I ℓ = 1 := by
  have hadm (σ : V → C) : I.HardAdmissible σ :=
    ⟨fun v => isEmptyElim v, fun v => isEmptyElim v⟩
  simp only [fieldPartition, Finset.univ_unique, fieldWeight, hadm, ↓reduceIte,
      Finset.univ_eq_empty, Finset.prod_empty, Finset.sum_const, Finset.card_singleton, one_smul]

theorem curveNonzeroOn_of_isEmpty [IsEmpty V] (I : PinningData V C)
    (d : V → C → ℂ) (r : ℝ) : CurveNonzeroOn I d r := by
  intro z _
  simp only [fieldCurve, fieldPartition_of_isEmpty, ne_eq, one_ne_zero, not_false_eq_true]

end
end ZeroFreeness.LeeYang

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts
open PottsCI Separator Finset
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
universe u v
variable {V W U S O : Type u} {C : Type v}

theorem restrictPinningData_none [Fintype V] (I : PinningData V C) (e : W ↪ V) :
    restrictPinningData I e (fun _ => none) =
      ⟨I.graph.comap e, fun w c => I.boundaryCount (e w) c⟩ := by
  unfold restrictPinningData
  congr 1
  funext w c
  simp only [reduceCtorEq, and_false, ↓reduceIte, sum_const_zero, add_zero]

theorem relabelData_eq_restrictPinningData [Fintype V]
    (I : PinningData V C) (e : V ≃ W) :
    relabelData I e = restrictPinningData I e.symm.toEmbedding (fun _ => none) := by
  rw [restrictPinningData_none]
  rfl

theorem cutData_eq_restrictPinningData [Fintype V]
    (I : PinningData V C) (p : V → Prop) :
    Component.restrictData I p =
      restrictPinningData I (Function.Embedding.subtype p) (fun _ => none) := by
  rw [restrictPinningData_none]
  rfl

def someEmbedding : O ↪ Option O := ⟨Option.some, Option.some_injective _⟩

def rootOnlyPinning (a : C) : Option O → Option C := Option.elim' (some a) (fun _ => none)

theorem optionMiddleData_eq_restrictPinningData [Fintype O]
    (I : PinningData (Option O) C) :
    optionMiddleData I = restrictPinningData I someEmbedding (fun _ => none) := by
  rw [restrictPinningData_none]
  rfl

theorem optionChildData_eq_restrictPinningData [Fintype O] [Fintype C]
    (I : PinningData (Option O) C) (a : C) :
    optionChildData I a = restrictPinningData I someEmbedding (rootOnlyPinning a) := by
  have hg : (optionChildData I a).graph =
      (restrictPinningData I someEmbedding (rootOnlyPinning a)).graph := rfl
  have hb : (optionChildData I a).boundaryCount =
      (restrictPinningData I someEmbedding (rootOnlyPinning a)).boundaryCount := by
    funext o c
    rw [optionChildData_count, restrictPinningData_count, Fintype.sum_option]
    simp only [eq_comm, someEmbedding, Function.Embedding.coeFn_mk, I.graph.adj_comm,
        rootOnlyPinning, Option.elim'_none, Option.some.injEq, Option.elim'_some, reduceCtorEq,
        and_false, ↓reduceIte, sum_const_zero, add_zero, Nat.add_left_cancel_iff]
  exact congrArg₂ PinningData.mk hg hb

def shellOnlyPinning (ξ : S → C) : Separator.Vertex U S O → Option C :=
  Sum.elim (fun _ => none) (Sum.elim (fun s => some (ξ s)) (fun _ => none))

theorem exteriorData_eq_restrictPinningData [Fintype U] [Fintype S] [Fintype O]
    (I : PinningData (Separator.Vertex U S O) C) (ξ : S → C) :
    exteriorData I ξ = restrictPinningData I outsideEmbedding (shellOnlyPinning ξ) := by
  have hg : (exteriorData I ξ).graph =
      (restrictPinningData I outsideEmbedding (shellOnlyPinning ξ)).graph := rfl
  have hb : (exteriorData I ξ).boundaryCount =
      (restrictPinningData I outsideEmbedding (shellOnlyPinning ξ)).boundaryCount := by
    funext o c
    simp only [exteriorData, restrictPinningData, Fintype.sum_sum_type,
      shellOnlyPinning, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, and_false,
      if_false, Finset.sum_const_zero, zero_add, add_zero, Option.some.injEq]
    congr 1
    apply Finset.sum_congr rfl
    intro s _
    simp only [I.graph.adj_comm]
  exact congrArg₂ PinningData.mk hg hb

def exceptShellPinning (ξ : S → C) (s : S) : Separator.Vertex U S O → Option C :=
  Sum.elim (fun _ => none)
    (Sum.elim (fun t => if t = s then none else some (ξ t)) (fun _ => none))

theorem unpinnedExteriorData_eq_restrictPinningData [Fintype U] [Fintype S] [Fintype O]
    (I : PinningData (Separator.Vertex U S O) C) (ξ : S → C) (s : S) :
    unpinnedExteriorData I ξ s = restrictPinningData I (unpinShellEmbedding s) (exceptShellPinning ξ s) := by
  have hg : (unpinnedExteriorData I ξ s).graph =
      (restrictPinningData I (unpinShellEmbedding s) (exceptShellPinning ξ s)).graph := rfl
  have hb : (unpinnedExteriorData I ξ s).boundaryCount =
      (restrictPinningData I (unpinShellEmbedding s) (exceptShellPinning ξ s)).boundaryCount := by
    funext w c
    simp only [unpinnedExteriorData, restrictPinningData, Fintype.sum_sum_type,
      exceptShellPinning, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, and_false,
      if_false, Finset.sum_const_zero, zero_add, add_zero]
    congr 1
    symm
    calc
      _ = ∑ t ∈ Finset.univ.erase s,
          if I.graph.Adj (unpinShellEmbedding s w) (Sum.inr (Sum.inl t)) ∧
            (if t = s then none else some (ξ t)) = some c then 1 else 0 := by
        symm
        apply Finset.sum_subset (Finset.erase_subset _ _)
        intro t ht hn
        have he : t = s := by simpa only [Finset.mem_erase, ht, and_true, not_not] using hn
        subst t
        simp only [↓reduceIte, reduceCtorEq, and_false]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro t ht
        simp only [if_neg (Finset.mem_erase.mp ht).1, Option.some.injEq, I.graph.adj_comm]
  exact congrArg₂ PinningData.mk hg hb

namespace PinningFamily
variable [Fintype C] (F : PinningFamily.{u, v} C)

theorem relabel_mem [Fintype V] [Fintype W] {I : PinningData V C}
    (hI : F.contains I) (e : V ≃ W) : F.contains (relabelData I e) := by
  rw [relabelData_eq_restrictPinningData]
  exact F.restrict_mem I _ _ (fun _ => rfl) hI

theorem cut_mem [Fintype V] {I : PinningData V C}
    (hI : F.contains I) (p : V → Prop) : F.contains (Component.restrictData I p) := by
  rw [cutData_eq_restrictPinningData]
  exact F.restrict_mem I _ _ (fun _ => rfl) hI

theorem optionMiddle_mem [Fintype O] {I : PinningData (Option O) C}
    (hI : F.contains I) : F.contains (optionMiddleData I) := by
  rw [optionMiddleData_eq_restrictPinningData]
  exact F.restrict_mem I _ _ (fun _ => rfl) hI

theorem optionChild_mem [Fintype O] {I : PinningData (Option O) C}
    (hI : F.contains I) (a : C) : F.contains (optionChildData I a) := by
  rw [optionChildData_eq_restrictPinningData]
  exact F.restrict_mem I _ _ (fun _ => rfl) hI

theorem exterior_mem [Fintype U] [Fintype S] [Fintype O]
    {I : PinningData (Separator.Vertex U S O) C} (hI : F.contains I) (ξ : S → C) :
    F.contains (exteriorData I ξ) := by
  rw [exteriorData_eq_restrictPinningData]
  exact F.restrict_mem I _ _ (fun _ => rfl) hI

theorem unpinnedExterior_mem [Fintype U] [Fintype S] [Fintype O]
    {I : PinningData (Separator.Vertex U S O) C} (hI : F.contains I) (ξ : S → C) (s : S) :
    F.contains (unpinnedExteriorData I ξ s) := by
  rw [unpinnedExteriorData_eq_restrictPinningData]
  apply F.restrict_mem I _ _ _ hI
  intro w
  cases w with
  | none => simp only [unpinShellEmbedding_none, exceptShellPinning,
      Sum.elim_inr, Sum.elim_inl, if_true]
  | some o => rfl

end PinningFamily
end
end ZeroFreeness.Potts

end

section
set_option autoImplicit true

namespace ZeroFreeness.LeeYang
open PottsCI ZeroFreeness.Potts
noncomputable section
universe u v
variable {C : Type v} [Fintype C]

def SmallerCurvesNonzero (F : PinningFamily.{u, v} C) (Δ n : ℕ) (r : ℝ) : Prop :=
  ∀ {V : Type u} [Fintype V] (I : PinningData V C), F.contains I →
    I.DegreeBound Δ → Fintype.card V < n →
    ∀ d : V → C → ℂ, DirectionBound d → CurveNonzeroOn I d r

def SmallerCurveResponses (F : PinningFamily.{u, v} C) (Δ n : ℕ) (r α : ℝ) : Prop :=
  ∀ {V : Type u} [Fintype V] (I : PinningData (Option V) C), F.contains I →
    I.DegreeBound Δ → Fintype.card (Option V) < n →
    ∀ d : Option V → C → ℂ, DirectionBound d → CurveRootResponses I d r α

end
end ZeroFreeness.LeeYang

end

section
set_option autoImplicit true

namespace ZeroFreeness.LeeYang
open PottsCI ZeroFreeness.Potts ZeroFreeness.Potts.Separator
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false
universe u v
variable {V W T : Type u} {C : Type v} [Fintype V] [Fintype W] [Fintype T] [Fintype C]

theorem fieldWeight_relabel (I : PinningData V C) (e : V ≃ W)
    (ℓ : V → C → ℂ) (τ : W → C) :
    fieldWeight (relabelData I e) (fieldPull e.symm ℓ) τ = fieldWeight I ℓ (τ ∘ e) := by
  rw [fieldWeight_eq_hardWeight_mul, fieldWeight_eq_hardWeight_mul, weight_relabel]
  congr 1
  exact Fintype.prod_equiv e.symm _ _ (fun w => by simp only [fieldPull, Function.comp_apply,
      Equiv.apply_symm_apply])

theorem fieldPartition_relabel (I : PinningData V C) (e : V ≃ W) (ℓ : V → C → ℂ) :
    fieldPartition (relabelData I e) (fieldPull e.symm ℓ) = fieldPartition I ℓ := by
  unfold fieldPartition
  apply Fintype.sum_equiv (relabelColouring (C := C) e).symm
  intro τ
  exact fieldWeight_relabel I e ℓ τ

theorem fieldPartition_rootOption (I : PinningData V C) (v : V) (ℓ : V → C → ℂ) :
    fieldPartition (rootOptionData I v) (fieldPull (rootOptionEquiv v).symm ℓ) =
      fieldPartition I ℓ := fieldPartition_relabel I (rootOptionEquiv v) ℓ

end
end ZeroFreeness.LeeYang

end

section
set_option autoImplicit true

namespace ZeroFreeness.LeeYang
open PottsCI ZeroFreeness.Potts
noncomputable section
attribute [local instance] Classical.propDecidable
universe u v
variable {C : Type v} [Fintype C]

theorem uniform_curve_induction (F : PinningFamily.{u, v} C) (Δ : ℕ) (r α : ℝ)
    (response_step : ∀ {V : Type u} [Fintype V] (I : PinningData (Option V) C),
      F.contains I → I.DegreeBound Δ →
      SmallerCurvesNonzero F Δ (Fintype.card (Option V)) r →
      SmallerCurveResponses F Δ (Fintype.card (Option V)) r α →
      ∀ d, DirectionBound d → CurveRootResponses I d r α)
    (parent_step : ∀ {V : Type u} [Fintype V] (I : PinningData (Option V) C),
      F.contains I → I.DegreeBound Δ → ∀ d, DirectionBound d →
      (∀ a : C, CurveNonzeroOn (optionChildData I a) (fieldPull some d) r) →
      CurveRootResponses I d r α → CurveNonzeroOn I d r) :
    (∀ {V : Type u} [Fintype V] (I : PinningData V C),
      F.contains I → I.DegreeBound Δ → ∀ d, DirectionBound d → CurveNonzeroOn I d r) ∧
    ∀ {V : Type u} [Fintype V] (I : PinningData (Option V) C),
      F.contains I → I.DegreeBound Δ → ∀ d, DirectionBound d → CurveRootResponses I d r α := by
  have hlevel : ∀ n : ℕ,
      (∀ {V : Type u} [Fintype V] (I : PinningData V C), F.contains I →
        I.DegreeBound Δ → Fintype.card V = n →
        ∀ d, DirectionBound d → CurveNonzeroOn I d r) ∧
      (∀ {V : Type u} [Fintype V] (I : PinningData (Option V) C), F.contains I →
        I.DegreeBound Δ → Fintype.card (Option V) = n →
        ∀ d, DirectionBound d → CurveRootResponses I d r α) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have hsmallNZ : SmallerCurvesNonzero F Δ n r := by
        intro V _ I hI hd hn
        exact (ih (Fintype.card V) hn).1 I hI hd rfl
      have hsmallResponse : SmallerCurveResponses F Δ n r α := by
        intro V _ I hI hd hn
        exact (ih (Fintype.card (Option V)) hn).2 I hI hd rfl
      have hcurrentResponse {V : Type u} [Fintype V]
          (I : PinningData (Option V) C) (hI : F.contains I) (hd : I.DegreeBound Δ)
          (hn : Fintype.card (Option V) = n) :
          ∀ d, DirectionBound d → CurveRootResponses I d r α := by
        apply response_step I hI hd
        · intro W _ J hmJ hdJ hJ
          exact hsmallNZ J hmJ hdJ (hJ.trans_eq hn)
        · intro W _ J hmJ hdJ hJ
          exact hsmallResponse J hmJ hdJ (hJ.trans_eq hn)
      refine ⟨?_, fun I hI hd hn => hcurrentResponse I hI hd hn⟩
      intro V _ I hI hd hn d hdir
      cases isEmpty_or_nonempty V with
      | inl hEmpty =>
        let := hEmpty
        exact curveNonzeroOn_of_isEmpty I d r
      | inr hNonempty =>
        let := hNonempty
        let w : V := Classical.arbitrary V
        let d' := fieldPull (rootOptionEquiv w).symm d
        have hdir' : DirectionBound d' := hdir.pull _
        have hmOption : F.contains (rootOptionData I w) := F.relabel_mem hI (rootOptionEquiv w)
        have hdOption := rootOptionData_degreeBound I w hd
        have hcard : Fintype.card (Option {v : V // v ≠ w}) = n :=
          (rootOptionData_card w).trans hn
        have hchild (a : C) :
            CurveNonzeroOn (optionChildData (rootOptionData I w) a) (fieldPull some d') r := by
          exact hsmallNZ _ (F.optionChild_mem hmOption a) (optionChildData_degreeBound _ hdOption a)
            ((rootDeletedData_card_lt w).trans_eq hn) _ (hdir'.pull _)
        have hparent := parent_step (rootOptionData I w) hmOption hdOption d' hdir' hchild
          (hcurrentResponse _ hmOption hdOption hcard d' hdir')
        intro z hz
        have hp := hparent z hz
        change fieldPartition (rootOptionData I w)
          (fieldLine (fieldPull (rootOptionEquiv w).symm d) z) ≠ 0 at hp
        simpa only [← fieldPull_fieldLine, fieldPartition_rootOption, fieldCurve] using hp
  exact ⟨fun I hI hd => (hlevel _).1 I hI hd rfl,
    fun I hI hd => (hlevel _).2 I hI hd rfl⟩

end
end ZeroFreeness.LeeYang

end

section
set_option autoImplicit true

namespace ZeroFreeness.LeeYang
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false

variable {A W C : Type*} [Fintype W]

def supportedFieldPartition (T : Finset A) (σ : A → W → C) (ℓ : W → C → ℂ) : ℂ :=
  ∑ a ∈ T, ∏ w, ℓ w (σ a w)

@[simp] theorem supportedFieldPartition_one (T : Finset A) (σ : A → W → C) :
    supportedFieldPartition T σ (fun _ _ => 1) = (T.card : ℂ) := by
  simp only [supportedFieldPartition, Finset.prod_const_one, Finset.sum_const, nsmul_eq_mul,
      mul_one]

theorem supportedFieldPartition_zero_at_one_iff (T : Finset A) (σ : A → W → C) :
    supportedFieldPartition T σ (fun _ _ => 1) = 0 ↔ T = ∅ := by
  simp only [supportedFieldPartition_one, Nat.cast_eq_zero, Finset.card_eq_zero]

theorem supportedFieldPartition_zero_of_zero_at_one (T : Finset A) (σ : A → W → C)
    (hz : supportedFieldPartition T σ (fun _ _ => 1) = 0) (ℓ : W → C → ℂ) :
    supportedFieldPartition T σ ℓ = 0 := by
  rw [(supportedFieldPartition_zero_at_one_iff T σ).mp hz]
  simp only [supportedFieldPartition, Finset.sum_empty]

theorem supportedFieldPartition_one_ne_zero (T : Finset A) (σ : A → W → C)
    (hT : T.Nonempty) : supportedFieldPartition T σ (fun _ _ => 1) ≠ 0 := by
  simpa only [supportedFieldPartition_one, ne_eq, Nat.cast_eq_zero,
      Finset.card_eq_zero] using hT.ne_empty

theorem norm_prod_sub_one_le (s : Finset W) (f : W → ℂ) {θ : ℝ}
    (_hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (hf : ∀ w ∈ s, ‖f w - 1‖ ≤ θ) :
    ‖(∏ w ∈ s, f w) - 1‖ ≤ ((2 : ℝ) ^ s.card - 1) * θ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, sub_self, norm_zero, Finset.card_empty, pow_zero,
      zero_mul, Std.le_refl]
  | @insert w s hw ih =>
    have hwθ := hf w (Finset.mem_insert_self _ _)
    have hw2 : ‖f w‖ ≤ 2 := by
      have ht := norm_add_le (f w - 1) (1 : ℂ)
      simp only [sub_add_cancel, norm_one] at ht
      linarith
    have ih' := ih (fun v hv => hf v (Finset.mem_insert_of_mem hv))
    rw [Finset.prod_insert hw, Finset.card_insert_of_notMem hw]
    have he : f w * (∏ v ∈ s, f v) - 1 =
        f w * ((∏ v ∈ s, f v) - 1) + (f w - 1) := by ring
    rw [he]
    calc
      _ ≤ ‖f w * ((∏ v ∈ s, f v) - 1)‖ + ‖f w - 1‖ := norm_add_le _ _
      _ = ‖f w‖ * ‖(∏ v ∈ s, f v) - 1‖ + ‖f w - 1‖ := by rw [norm_mul]
      _ ≤ 2 * (((2 : ℝ) ^ s.card - 1) * θ) + θ :=
        add_le_add (mul_le_mul hw2 ih' (norm_nonneg _) (by norm_num)) hwθ
      _ = _ := by rw [pow_succ]; ring

theorem norm_local_monomial_sub_one_le (σ : W → C) (ℓ : W → C → ℂ)
    {B : ℕ} (hB : Fintype.card W ≤ B) {θ : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hℓ : ∀ w c, ‖ℓ w c - 1‖ ≤ θ) :
    ‖(∏ w, ℓ w (σ w)) - 1‖ ≤ (2 : ℝ)^B * θ := by
  have h := norm_prod_sub_one_le Finset.univ (fun w => ℓ w (σ w)) hθ hθ1
    (fun w _ => hℓ w (σ w))
  have hp : (2 : ℝ) ^ Fintype.card W ≤ (2 : ℝ)^B :=
    pow_le_pow_right₀ (by norm_num) hB
  simp only [Finset.card_univ] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by linarith) hθ)

theorem supportedFieldPartition_error (T : Finset A) (σ : A → W → C)
    (ℓ : W → C → ℂ) {B : ℕ} (hB : Fintype.card W ≤ B)
    {θ : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (hℓ : ∀ w c, ‖ℓ w c - 1‖ ≤ θ) :
    ‖supportedFieldPartition T σ ℓ - supportedFieldPartition T σ (fun _ _ => 1)‖ ≤
      (T.card : ℝ) * ((2 : ℝ)^B * θ) := by
  simp only [supportedFieldPartition, Finset.prod_const_one, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ a ∈ T, ‖(∏ w, ℓ w (σ a w)) - 1‖ := norm_sum_le _ _
    _ ≤ ∑ _a ∈ T, (2 : ℝ)^B * θ := Finset.sum_le_sum
      (fun a _ => norm_local_monomial_sub_one_le (σ a) ℓ hB hθ hθ1 hℓ)
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]

theorem supportedFieldPartition_relative (T : Finset A) (σ : A → W → C)
    (hT : T.Nonempty) (ℓ : W → C → ℂ) {B : ℕ} (hB : Fintype.card W ≤ B)
    {θ : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (hℓ : ∀ w c, ‖ℓ w c - 1‖ ≤ θ) :
    ‖supportedFieldPartition T σ ℓ / supportedFieldPartition T σ (fun _ _ => 1) - 1‖ ≤
      (2 : ℝ)^B * θ := by
  rw [div_sub_one (supportedFieldPartition_one_ne_zero T σ hT), norm_div]
  have hbase : ‖supportedFieldPartition T σ (fun _ _ => 1)‖ = (T.card : ℝ) := by simp only [supportedFieldPartition_one,
      RCLike.norm_natCast]
  rw [hbase]
  apply (div_le_iff₀ (by exact_mod_cast hT.card_pos : (0 : ℝ) < T.card)).mpr
  simpa only [mul_comm] using supportedFieldPartition_error T σ ℓ hB hθ hθ1 hℓ

def localFieldRadius (B : ℕ) (α : ℝ) : ℝ :=
  min (1 / 2) (min (1 / 2) (α / 12) / (2 : ℝ)^B)

theorem localFieldRadius_pos (B : ℕ) {α : ℝ} (hα : 0 < α) :
    0 < localFieldRadius B α := by unfold localFieldRadius; positivity

theorem localFieldRadius_le_half (B : ℕ) (α : ℝ) : localFieldRadius B α ≤ 1 / 2 :=
  min_le_left _ _

theorem localFieldRadius_budget (B : ℕ) (α : ℝ) :
    (2 : ℝ)^B * localFieldRadius B α ≤ min (1 / 2) (α / 12) := by
  have h := min_le_right (1 / 2 : ℝ) (min (1 / 2) (α / 12) / (2 : ℝ)^B)
  simpa only [localFieldRadius, mul_comm] using
    (le_div_iff₀ (by positivity : (0 : ℝ) < 2^B)).mp h

theorem supportedFieldPartition_local_control (T : Finset A) (σ : A → W → C)
    (hT : T.Nonempty) {B : ℕ} (hB : Fintype.card W ≤ B) {α : ℝ} (hα : 0 < α)
    (ℓ : W → C → ℂ) (hℓ : ∀ w c, ‖ℓ w c - 1‖ ≤ localFieldRadius B α) :
    ‖supportedFieldPartition T σ ℓ / supportedFieldPartition T σ (fun _ _ => 1) - 1‖ ≤
      min (1 / 2) (α / 12) :=
  (supportedFieldPartition_relative T σ hT ℓ hB (localFieldRadius_pos B hα).le
    (le_trans (localFieldRadius_le_half B α) (by norm_num)) hℓ).trans (localFieldRadius_budget B α)

end
end ZeroFreeness.LeeYang

end

section
set_option autoImplicit true

namespace ZeroFreeness.LeeYang
open scoped BigOperators
open PottsCI ZeroFreeness.Potts ZeroFreeness.Potts.Separator
noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false

variable {U S O C : Type*} [Fintype U] [Fintype S] [Fintype O] [Fintype C]

def insideField (ℓ : Vertex U S O → C → ℂ) : U ⊕ S → C → ℂ :=
  fun v => ℓ (insideEmbedding v)

def exteriorField (ℓ : Vertex U S O → C → ℂ) : O → C → ℂ :=
  fun o => ℓ (Sum.inr (Sum.inr o))

def insideFieldWeight (I : PinningData (Vertex U S O) C)
    (ℓ : Vertex U S O → C → ℂ) (α : U → C) (ξ : S → C) : ℂ :=
  ((insideWeight I (0 : ℝ) α ξ : ℝ) : ℂ) *
    ((∏ u, ℓ (Sum.inl u) (α u)) * ∏ s, ℓ (Sum.inr (Sum.inl s)) (ξ s))

def insideFieldPartition (I : PinningData (Vertex U S O) C)
    (ℓ : Vertex U S O → C → ℂ) (ξ : S → C) : ℂ :=
  ∑ α : U → C, insideFieldWeight I ℓ α ξ

theorem fieldWeight_join (I : PinningData (Vertex U S O) C) (hsep : Separates I)
    (ℓ : Vertex U S O → C → ℂ) (α : U → C) (ξ : S → C) (ζ : O → C) :
    fieldWeight I ℓ (join α ξ ζ) =
      insideFieldWeight I ℓ α ξ * fieldWeight (exteriorData I ξ) (exteriorField ℓ) ζ := by
  have hw : I.weight 0 (join α ξ ζ) =
      insideWeight I (0 : ℝ) α ξ * (exteriorData I ξ).weight 0 ζ := by
    rw [← weight_real, weight_join I hsep, exteriorWeight_eq_pinningProductWeight I hsep]
    rfl
  rw [fieldWeight_eq_hardWeight_mul, hw, Complex.ofReal_mul, fieldWeight_eq_hardWeight_mul]
  simp only [insideFieldWeight,
    Fintype.prod_sum_type, join, Sum.elim_inl, Sum.elim_inr, exteriorField]
  ring

theorem fieldPartition_separator (I : PinningData (Vertex U S O) C)
    (hsep : Separates I) (ℓ : Vertex U S O → C → ℂ) :
    fieldPartition I ℓ = ∑ ξ : S → C,
      insideFieldPartition I ℓ ξ * fieldPartition (exteriorData I ξ) (exteriorField ℓ) := by
  let : DecidableEq (Vertex U S O) := fun _ _ => Classical.propDecidable _
  unfold fieldPartition
  rw [Fintype.sum_equiv coloringEquiv (fun σ => fieldWeight I ℓ σ)
    (fun p : (S → C) × ((U → C) × (O → C)) => fieldWeight I ℓ (join p.2.1 p.1 p.2.2))
    (fun σ => by congr 1; exact (coloringEquiv.left_inv σ).symm)]
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro ξ _
  simp_rw [fieldWeight_join I hsep]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul]
  rfl

@[simp] theorem insideField_one :
    insideField (oneField : Vertex U S O → C → ℂ) = oneField := rfl

@[simp] theorem exteriorField_one :
    exteriorField (oneField : Vertex U S O → C → ℂ) = oneField := rfl

@[simp] theorem insideFieldPartition_one (I : PinningData (Vertex U S O) C) (ξ : S → C) :
    insideFieldPartition I oneField ξ = ((insidePartition I (0 : ℝ) ξ : ℝ) : ℂ) := by
  simp only [insideFieldPartition, insideFieldWeight, oneField, Finset.prod_const_one, mul_one,
      insidePartition, Complex.ofReal_sum]

end
end ZeroFreeness.LeeYang

end

section
set_option autoImplicit true

namespace ZeroFreeness.LeeYang
open scoped BigOperators
open PottsCI ZeroFreeness.Potts ZeroFreeness.Potts.Separator
noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false

section Partition
variable {V C : Type*} [Fintype V] [Fintype C]

def fieldSupport (I : PinningData V C) : Finset (V → C) :=
  Finset.univ.filter I.HardAdmissible

theorem fieldPartition_eq_supported (I : PinningData V C) (ℓ : V → C → ℂ) :
    fieldPartition I ℓ = supportedFieldPartition (fieldSupport I) id ℓ := by
  simp only [fieldPartition, fieldWeight, supportedFieldPartition, fieldSupport, Finset.sum_filter,
    id_eq]

theorem fieldSupport_nonempty_of_base_ne_zero (I : PinningData V C)
    (hbase : fieldPartition I oneField ≠ 0) : (fieldSupport I).Nonempty := by
  apply Finset.nonempty_iff_ne_empty.mpr
  intro hz
  apply hbase
  rw [fieldPartition_eq_supported, hz]
  simp only [supportedFieldPartition, id_eq, oneField_apply, Finset.prod_const_one,
      Finset.sum_const, Finset.card_empty, zero_nsmul]

theorem fieldPartition_local_control (I : PinningData V C)
    (hbase : fieldPartition I oneField ≠ 0) {B : ℕ} (hB : Fintype.card V ≤ B)
    {α : ℝ} (hα : 0 < α) (ℓ : V → C → ℂ)
    (hℓ : ∀ v c, ‖ℓ v c - 1‖ ≤ localFieldRadius B α) :
    ‖fieldPartition I ℓ / fieldPartition I oneField - 1‖ ≤ min (1 / 2) (α / 12) := by
  simpa only [fieldPartition_eq_supported, supportedFieldPartition, id_eq, oneField,
      Finset.prod_const_one, Finset.sum_const, nsmul_eq_mul, mul_one, one_div, le_inf_iff] using
    supportedFieldPartition_local_control (fieldSupport I) id
      (fieldSupport_nonempty_of_base_ne_zero I hbase) hB hα ℓ hℓ

theorem fieldLine_local_bound {B : ℕ} {α r : ℝ} (hr : r ≤ localFieldRadius B α)
    {d : V → C → ℂ} (hd : DirectionBound d) {z : ℂ} (hz : z ∈ Metric.ball 0 r)
    (v : V) (c : C) : ‖fieldLine d z v c - 1‖ ≤ localFieldRadius B α := by
  have hz' : ‖z‖ < r := by simpa only [Metric.mem_ball, dist_zero_right] using hz
  exact (fieldLine_dist_one_le hd z v c).trans (hz'.le.trans hr)

theorem bounded_fieldCurve_log_control (I : PinningData V C)
    (hbase : fieldPartition I oneField ≠ 0) {B : ℕ} (hB : Fintype.card V ≤ B)
    {α r : ℝ} (hα : 0 < α) (hr : r ≤ localFieldRadius B α)
    (d : V → C → ℂ) (hd : DirectionBound d) :
    principalResponseLog (fieldCurve I d) 0 0 = 0 ∧
      DifferentiableOn ℂ (principalResponseLog (fieldCurve I d) 0) (Metric.ball 0 r) ∧
      (∀ z ∈ Metric.ball 0 r, Complex.exp (principalResponseLog (fieldCurve I d) 0 z) =
        fieldCurve I d z / fieldCurve I d 0) ∧
      ∀ z ∈ Metric.ball 0 r, ‖principalResponseLog (fieldCurve I d) 0 z‖ ≤ α / 8 := by
  apply principalResponseLog_control
  · exact (fieldCurve_differentiable I d).differentiableOn
  · simpa only [fieldCurve, fieldLine_zero] using hbase
  · intro z hz
    change ‖fieldPartition I (fieldLine d z) / fieldPartition I (fieldLine d 0) - 1‖ ≤ _
    rw [fieldLine_zero]
    apply fieldPartition_local_control I hbase hB hα
    intro v c
    have hz' : ‖z‖ ≤ localFieldRadius B α := (by simpa only [Metric.mem_ball,
        dist_zero_right] using hz : ‖z‖ < r).le.trans hr
    simp only [fieldLine, add_sub_cancel_left, norm_mul]
    exact (mul_le_mul_of_nonneg_left (hd v c) (norm_nonneg z)).trans (by simpa only [mul_one] using hz')

end Partition

section Separator
variable {U S O C : Type*} [Fintype U] [Fintype S] [Fintype O] [Fintype C]

def insideFieldSupport (I : PinningData (Vertex U S O) C) (ξ : S → C) : Finset (U → C) :=
  Finset.univ.filter (fun α => insideExponent I α ξ = 0)

theorem insideFieldWeight_eq_ite (I : PinningData (Vertex U S O) C)
    (ℓ : Vertex U S O → C → ℂ) (α : U → C) (ξ : S → C) :
    insideFieldWeight I ℓ α ξ = if insideExponent I α ξ = 0 then
      ∏ v : U ⊕ S, insideField ℓ v (Sum.elim α ξ v) else 0 := by
  simp only [insideFieldWeight, insideWeight_zero_eq]
  split_ifs <;> simp only [Complex.ofReal_one, one_mul, insideField, Fintype.prod_sum_type,
      insideEmbedding_inl, Sum.elim_inl, insideEmbedding_inr, Sum.elim_inr, Complex.ofReal_zero,
      zero_mul]

theorem insideFieldPartition_eq_supported (I : PinningData (Vertex U S O) C)
    (ℓ : Vertex U S O → C → ℂ) (ξ : S → C) :
    insideFieldPartition I ℓ ξ = supportedFieldPartition (insideFieldSupport I ξ)
      (fun α => Sum.elim α ξ) (insideField ℓ) := by
  simp only [insideFieldPartition, supportedFieldPartition, insideFieldSupport, Finset.sum_filter,
    insideFieldWeight_eq_ite]

theorem insideFieldPartition_zero_of_zero_at_one (I : PinningData (Vertex U S O) C)
    (ξ : S → C) (hz : insideFieldPartition I oneField ξ = 0) (ℓ : Vertex U S O → C → ℂ) :
    insideFieldPartition I ℓ ξ = 0 := by
  rw [insideFieldPartition_eq_supported, insideField_one] at hz
  rw [insideFieldPartition_eq_supported]
  exact supportedFieldPartition_zero_of_zero_at_one _ _ hz _

theorem insideFieldSupport_nonempty_of_base_ne_zero (I : PinningData (Vertex U S O) C)
    (ξ : S → C) (hbase : insideFieldPartition I oneField ξ ≠ 0) :
    (insideFieldSupport I ξ).Nonempty := by
  apply Finset.nonempty_iff_ne_empty.mpr
  intro hz
  apply hbase
  rw [insideFieldPartition_eq_supported, hz]
  simp only [supportedFieldPartition, insideField_one, oneField_apply, Finset.prod_const_one,
      Finset.sum_const, Finset.card_empty, zero_nsmul]

theorem insideFieldPartition_local_control (I : PinningData (Vertex U S O) C)
    (ξ : S → C) (hbase : insideFieldPartition I oneField ξ ≠ 0)
    {B : ℕ} (hB : Fintype.card U + Fintype.card S ≤ B) {α : ℝ} (hα : 0 < α)
    (ℓ : Vertex U S O → C → ℂ)
    (hℓ : ∀ v c, ‖ℓ v c - 1‖ ≤ localFieldRadius B α) :
    ‖insideFieldPartition I ℓ ξ / insideFieldPartition I oneField ξ - 1‖ ≤
      min (1 / 2) (α / 12) := by
  rw [insideFieldPartition_eq_supported, insideFieldPartition_eq_supported, insideField_one]
  exact supportedFieldPartition_local_control _ _
    (insideFieldSupport_nonempty_of_base_ne_zero I ξ hbase)
    (by simpa only [Fintype.card_sum] using hB) hα _ (fun v c => hℓ (insideEmbedding v) c)

def insideFieldLog (I : PinningData (Vertex U S O) C)
    (ℓ : Vertex U S O → C → ℂ) (ξ : S → C) : ℂ :=
  if insideFieldPartition I oneField ξ = 0 then 0
  else Complex.log (insideFieldPartition I ℓ ξ / insideFieldPartition I oneField ξ)

@[simp] theorem insideFieldLog_one (I : PinningData (Vertex U S O) C) (ξ : S → C) :
    insideFieldLog I oneField ξ = 0 := by
  unfold insideFieldLog
  split_ifs with hz
  · rfl
  · simp only [insideFieldPartition_one, Complex.log_div_self]

theorem insideFieldLog_bound (I : PinningData (Vertex U S O) C) (ξ : S → C)
    {B : ℕ} (hB : Fintype.card U + Fintype.card S ≤ B) {α : ℝ} (hα : 0 < α)
    (ℓ : Vertex U S O → C → ℂ)
    (hℓ : ∀ v c, ‖ℓ v c - 1‖ ≤ localFieldRadius B α) :
    ‖insideFieldLog I ℓ ξ‖ ≤ α / 8 := by
  unfold insideFieldLog
  split_ifs with hz
  · simp only [norm_zero]
    positivity
  · have hc := insideFieldPartition_local_control I ξ hz hB hα ℓ hℓ
    have hl := Complex.norm_log_one_add_half_le_self (hc.trans (min_le_left _ _))
    simp only [add_sub_cancel] at hl
    have ha := hc.trans (min_le_right _ _)
    linarith

theorem insideFieldLog_exp_mul (I : PinningData (Vertex U S O) C) (ξ : S → C)
    {B : ℕ} (hB : Fintype.card U + Fintype.card S ≤ B) {α : ℝ} (hα : 0 < α)
    (ℓ : Vertex U S O → C → ℂ)
    (hℓ : ∀ v c, ‖ℓ v c - 1‖ ≤ localFieldRadius B α) :
    insideFieldPartition I oneField ξ * Complex.exp (insideFieldLog I ℓ ξ) =
      insideFieldPartition I ℓ ξ := by
  by_cases hz : insideFieldPartition I oneField ξ = 0
  · rw [hz, zero_mul, insideFieldPartition_zero_of_zero_at_one I ξ hz ℓ]
  · have hc := insideFieldPartition_local_control I ξ hz hB hα ℓ hℓ
    have hslit := Complex.mem_slitPlane_of_norm_lt_one
      ((hc.trans (min_le_left _ _)).trans_lt (by norm_num))
    simp only [add_sub_cancel] at hslit
    rw [insideFieldLog, if_neg hz, Complex.exp_log (Complex.slitPlane_ne_zero hslit)]
    exact mul_div_cancel₀ _ hz

theorem insideFieldPartition_curve_differentiable (I : PinningData (Vertex U S O) C)
    (d : Vertex U S O → C → ℂ) (ξ : S → C) :
    Differentiable ℂ (fun z => insideFieldPartition I (fieldLine d z) ξ) := by
  have he : (fun z => insideFieldPartition I (fieldLine d z) ξ) =
      (fun z => supportedFieldPartition (insideFieldSupport I ξ)
        (fun α => Sum.elim α ξ) (insideField (fieldLine d z))) :=
    funext (fun z => insideFieldPartition_eq_supported I _ ξ)
  rw [he]
  unfold supportedFieldPartition
  apply Differentiable.fun_sum
  intro a _
  apply Differentiable.fun_finsetProd
  intro v _
  exact (differentiable_const (1 : ℂ)).add
    (differentiable_id.mul_const (d (insideEmbedding v) (Sum.elim a ξ v)))

theorem insideFieldLog_curve_differentiableOn (I : PinningData (Vertex U S O) C)
    (ξ : S → C) {B : ℕ} (hB : Fintype.card U + Fintype.card S ≤ B)
    {α r : ℝ} (hα : 0 < α) (hr : r ≤ localFieldRadius B α)
    (d : Vertex U S O → C → ℂ) (hd : DirectionBound d) :
    DifferentiableOn ℂ (fun z => insideFieldLog I (fieldLine d z) ξ) (Metric.ball 0 r) := by
  unfold insideFieldLog
  split_ifs with hz
  · exact differentiableOn_const _
  · apply ((insideFieldPartition_curve_differentiable I d ξ).differentiableOn.div_const _).clog
    intro z hzr
    have hc := insideFieldPartition_local_control I ξ hz hB hα (fieldLine d z)
      (fieldLine_local_bound hr hd hzr)
    have hs := Complex.mem_slitPlane_of_norm_lt_one
      ((hc.trans (min_le_left _ _)).trans_lt (by norm_num))
    simpa only [add_sub_cancel] using hs

@[simp] theorem insideFieldLog_curve_zero (I : PinningData (Vertex U S O) C)
    (d : Vertex U S O → C → ℂ) (ξ : S → C) :
    insideFieldLog I (fieldLine d 0) ξ = 0 := by rw [fieldLine_zero, insideFieldLog_one]

theorem insideFieldLog_curve_bound (I : PinningData (Vertex U S O) C)
    (ξ : S → C) {B : ℕ} (hB : Fintype.card U + Fintype.card S ≤ B)
    {α r : ℝ} (hα : 0 < α) (hr : r ≤ localFieldRadius B α)
    (d : Vertex U S O → C → ℂ) (hd : DirectionBound d)
    {z : ℂ} (hz : z ∈ Metric.ball 0 r) :
    ‖insideFieldLog I (fieldLine d z) ξ‖ ≤ α / 8 :=
  insideFieldLog_bound I ξ hB hα _ (fieldLine_local_bound hr hd hz)

theorem insideFieldLog_curve_exp_mul (I : PinningData (Vertex U S O) C)
    (ξ : S → C) {B : ℕ} (hB : Fintype.card U + Fintype.card S ≤ B)
    {α r : ℝ} (hα : 0 < α) (hr : r ≤ localFieldRadius B α)
    (d : Vertex U S O → C → ℂ) (hd : DirectionBound d)
    {z : ℂ} (hz : z ∈ Metric.ball 0 r) :
    insideFieldPartition I oneField ξ * Complex.exp (insideFieldLog I (fieldLine d z) ξ) =
      insideFieldPartition I (fieldLine d z) ξ :=
  insideFieldLog_exp_mul I ξ hB hα _ (fieldLine_local_bound hr hd hz)

end Separator
end
end ZeroFreeness.LeeYang

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts.PinningFamily
open PottsCI
noncomputable section
attribute [local instance] Classical.propDecidable
universe u v
variable {C : Type v} [Fintype C]

theorem commonRemainder_mem (F : PinningFamily.{u, v} C)
    {O : Type u} [Fintype O] {I : PinningData (Option O) C} (hI : F.contains I) :
    F.contains (Component.optionCommonRemainderData I) := by
  convert F.cut_mem (F.optionMiddle_mem hI) (fun o => ¬ Component.optionInRootComponent I o) using 1
  congr 1

end
end ZeroFreeness.Potts.PinningFamily

end

section
set_option autoImplicit true

namespace ZeroFreeness.LeeYang
open PottsCI ZeroFreeness.Potts ZeroFreeness.Potts.Component
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
local instance (priority := 3000) (A : Type*) : DecidableEq A := Classical.decEq A
set_option linter.unusedSectionVars false
universe u v
variable {U O : Type u} {C : Type v} [Fintype U] [Fintype O] [Fintype C]

theorem hardAdmissible_sum (I : PinningData (U ⊕ O) C) (hsep : Separated I)
    (σ : U → C) (τ : O → C) :
    I.HardAdmissible (Sum.elim σ τ) ↔
      (leftData I).HardAdmissible σ ∧ (rightData I).HardAdmissible τ := by
  constructor
  · intro h
    exact ⟨⟨fun u v huv => h.1 (.inl u) (.inl v) huv, fun u => h.2 (.inl u)⟩,
      ⟨fun u v huv => h.1 (.inr u) (.inr v) huv, fun u => h.2 (.inr u)⟩⟩
  · rintro ⟨hσ, hτ⟩
    refine ⟨?_, ?_⟩
    · intro u v huv
      rcases u with u | u <;> rcases v with v | v
      · exact hσ.1 u v huv
      · exact (hsep u v huv).elim
      · exact (hsep v u huv.symm).elim
      · exact hτ.1 u v huv
    · intro u
      rcases u with u | u
      · exact hσ.2 u
      · exact hτ.2 u

theorem sum_fieldWeight (I : PinningData (U ⊕ O) C) (hsep : Separated I)
    (ℓ : U ⊕ O → C → ℂ) (σ : U → C) (τ : O → C) :
    fieldWeight I ℓ (Sum.elim σ τ) =
      fieldWeight (leftData I) (fieldPull Sum.inl ℓ) σ *
        fieldWeight (rightData I) (fieldPull Sum.inr ℓ) τ := by
  unfold fieldWeight
  rw [hardAdmissible_sum I hsep]
  by_cases hσ : (leftData I).HardAdmissible σ <;>
    by_cases hτ : (rightData I).HardAdmissible τ <;>
    simp only [hσ, hτ, and_self, ↓reduceIte, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr,
        fieldPull, and_false, mul_zero, and_true, zero_mul]

theorem sum_fieldPartition (I : PinningData (U ⊕ O) C) (hsep : Separated I)
    (ℓ : U ⊕ O → C → ℂ) :
    fieldPartition I ℓ = fieldPartition (leftData I) (fieldPull Sum.inl ℓ) *
      fieldPartition (rightData I) (fieldPull Sum.inr ℓ) := by
  unfold fieldPartition
  trans ∑ p : (U → C) × (O → C), fieldWeight I ℓ (Sum.elim p.1 p.2)
  · exact Fintype.sum_equiv colouringEquiv _ _
      (fun σ => by congr 1; exact (colouringEquiv.left_inv σ).symm)
  simp only [Fintype.sum_prod_type, sum_fieldWeight I hsep]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul]

theorem cut_fieldPartition {V : Type u} [Fintype V]
    (I : PinningData V C) (p : V → Prop)
    (hclosed : ∀ u, p u → ∀ w, I.graph.Adj u w → p w) (ℓ : V → C → ℂ) :
    fieldPartition I ℓ = fieldPartition (restrictData I p) (fieldPull Subtype.val ℓ) *
      fieldPartition (restrictData I (fun v => ¬ p v)) (fieldPull Subtype.val ℓ) := by
  rw [← fieldPartition_relabel I (cutEquiv p)]
  apply sum_fieldPartition
  intro u o hadj
  exact o.property (hclosed u.val u.property o.val hadj)

theorem optionChild_field_factorization (I : PinningData (Option O) C) (a : C)
    (ℓ : O → C → ℂ) :
    fieldPartition (optionChildData I a) ℓ =
      fieldPartition (optionComponentChildData I a) (fieldPull Subtype.val ℓ) *
        fieldPartition (optionCommonRemainderData I) (fieldPull Subtype.val ℓ) := by
  rw [cut_fieldPartition _ _ (optionInRootComponent_closed I a),
    optionChild_remainder_eq_common]
  rfl

theorem optionChild_curve_factorization (I : PinningData (Option O) C) (a : C)
    (d : O → C → ℂ) (z : ℂ) :
    fieldCurve (optionChildData I a) d z =
      fieldCurve (optionComponentChildData I a) (fieldPull Subtype.val d) z *
        fieldCurve (optionCommonRemainderData I) (fieldPull Subtype.val d) z :=
  optionChild_field_factorization I a (fieldLine d z)

theorem small_component_curve_response [Nonempty C]
    (F : PinningFamily.{u, v} C) (I : PinningData (Option O) C) (hI : F.contains I)
    {Δ B : ℕ} (hd : I.DegreeBound Δ) (hq : Δ + 1 ≤ Fintype.card C)
    (hB : Fintype.card (Component.RootComponent I.graph none) ≤ B)
    {α r : ℝ} (hα : 0 < α) (hr : 0 < r) (hrB : r ≤ localFieldRadius B α)
    (hNZ : SmallerCurvesNonzero F Δ (Fintype.card (Option O)) r)
    (d : Option O → C → ℂ) (hdir : DirectionBound d) : CurveRootResponses I d r α := by
  let d' := fieldPull some d
  have hE : CurveNonzeroOn (optionCommonRemainderData I) (fieldPull Subtype.val d') r :=
    hNZ _ (F.commonRemainder_mem hI) (optionCommonRemainderData_degreeBound I hd)
      (optionCommonRemainder_card_lt_parent I) _ ((hdir.pull some).pull _)
  have hlocal (a : C) := bounded_fieldCurve_log_control (optionComponentChildData I a)
    (fieldPartition_one_ne_zero _ (optionComponentChildData_degreeBound I hd a) hq)
    ((optionComponentChild_card_le I).trans hB) hα hrB
    (fieldPull Subtype.val d') ((hdir.pull some).pull _)
  let L (a : C) := principalResponseLog
    (fieldCurve (optionComponentChildData I a) (fieldPull Subtype.val d')) 0
  intro a b
  refine ⟨fun z => L a z - L b z, ?_, (hlocal a).2.1.sub (hlocal b).2.1, ?_, ?_⟩
  · simp only [L, (hlocal a).1, (hlocal b).1, sub_self]
  · intro z hz
    rw [Complex.exp_sub, (hlocal a).2.2.1 z hz, (hlocal b).2.2.1 z hz]
    simp only [optionChild_curve_factorization]
    rw [mul_div_mul_comm, mul_div_mul_comm]
    exact (mul_div_mul_right _ _ (div_ne_zero (hE z hz) (hE 0 (Metric.mem_ball_self hr)))).symm
  · intro z hz
    exact (norm_sub_le _ _).trans (by linarith [(hlocal a).2.2.2 z hz, (hlocal b).2.2.2 z hz])

end
end ZeroFreeness.LeeYang

end

section
set_option autoImplicit true

namespace ZeroFreeness.LeeYang
open PottsCI ZeroFreeness.Potts
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false

variable {O C : Type*} [Fintype O] [Fintype C]

def optionJoin (a : C) (σ : O → C) : Option O → C := Option.elim' a σ

def optionColouringEquiv : (Option O → C) ≃ C × (O → C) where
  toFun σ := (σ none, fun o => σ (some o))
  invFun p := optionJoin p.1 p.2
  left_inv σ := by funext o; cases o <;> rfl
  right_inv _ := rfl

theorem hardAdmissible_optionJoin (I : PinningData (Option O) C) (a : C) (σ : O → C) :
    I.HardAdmissible (optionJoin a σ) ↔
      I.boundaryCount none a = 0 ∧ (optionChildData I a).HardAdmissible σ := by
  constructor
  · intro h
    refine ⟨h.2 none, ⟨?_, ?_⟩⟩
    · intro u v huv
      exact h.1 (some u) (some v) huv
    · intro o
      rw [optionChildData_count]
      have hb := h.2 (some o)
      change I.boundaryCount (some o) (σ o) = 0 at hb
      rw [hb, zero_add]
      exact if_neg (fun hh => (h.1 none (some o) hh.1) hh.2.symm)
  · rintro ⟨hroot, hchild⟩
    have hb (o : O) : I.boundaryCount (some o) (σ o) = 0 := by
      have h := hchild.2 o
      rw [optionChildData_count] at h
      omega
    have hc (o : O) (hadj : I.graph.Adj none (some o)) : a ≠ σ o := by
      intro he
      have h := hchild.2 o
      rw [optionChildData_count, if_pos ⟨hadj, he.symm⟩] at h
      omega
    refine ⟨?_, ?_⟩
    · intro u v huv
      cases u with
      | none =>
        cases v with
        | none => exact (I.graph.loopless.irrefl none huv).elim
        | some v => exact hc v huv
      | some u =>
        cases v with
        | none => exact (hc u huv.symm).symm
        | some v => exact hchild.1 u v huv
    · intro o
      cases o with
      | none => exact hroot
      | some o => exact hb o

theorem option_fieldWeight (I : PinningData (Option O) C)
    (ℓ : Option O → C → ℂ) (a : C) (σ : O → C) :
    fieldWeight I ℓ (optionJoin a σ) =
      (if I.boundaryCount none a = 0 then ℓ none a else 0) *
        fieldWeight (optionChildData I a) (fun o => ℓ (some o)) σ := by
  unfold fieldWeight
  rw [hardAdmissible_optionJoin]
  by_cases hr : I.boundaryCount none a = 0 <;>
    by_cases hc : (optionChildData I a).HardAdmissible σ <;>
    simp only [hr, hc, and_self, ↓reduceIte, optionJoin, Fintype.prod_option, Option.elim'_none,
        Option.elim'_some, and_false, mul_zero, and_true, zero_mul]

theorem option_parent_fieldPartition (I : PinningData (Option O) C)
    (ℓ : Option O → C → ℂ) :
    fieldPartition I ℓ =
      ∑ a : C, (if I.boundaryCount none a = 0 then ℓ none a else 0) *
        fieldPartition (optionChildData I a) (fun o => ℓ (some o)) := by
  unfold fieldPartition
  have he : (∑ σ : Option O → C, fieldWeight I ℓ σ) =
      ∑ p : C × (O → C), fieldWeight I ℓ (optionJoin p.1 p.2) := by
    exact Fintype.sum_equiv (optionColouringEquiv (O := O) (C := C))
      (fun σ => fieldWeight I ℓ σ)
      (fun p => fieldWeight I ℓ (optionJoin p.1 p.2))
      (fun σ => by congr 1; exact (optionColouringEquiv.left_inv σ).symm)
  have hp : (∑ p : C × (O → C), fieldWeight I ℓ (optionJoin p.1 p.2)) =
      ∑ a : C, (if I.boundaryCount none a = 0 then ℓ none a else 0) *
        ∑ σ : O → C, fieldWeight (optionChildData I a) (fun o => ℓ (some o)) σ := by
    rw [Fintype.sum_prod_type]
    simp_rw [option_fieldWeight, Finset.mul_sum]
  convert he.trans hp using 1
  congr 2
  exact Subsingleton.elim _ _

theorem option_parent_fieldPartition_allowed (I : PinningData (Option O) C)
    (ℓ : Option O → C → ℂ) :
    fieldPartition I ℓ =
      ∑ a ∈ Finset.univ.filter (fun a => I.boundaryCount none a = 0),
        ℓ none a * fieldPartition (optionChildData I a) (fun o => ℓ (some o)) := by
  rw [option_parent_fieldPartition, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  split_ifs <;> simp_all

end
end ZeroFreeness.LeeYang

end

section
set_option autoImplicit true

namespace ZeroFreeness.LeeYang
open PottsCI ZeroFreeness.Potts
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false

theorem field_mul_exp_re_pos (ℓ L : ℂ)
    (hfield : ‖ℓ - 1‖ < (1 / 2 : ℝ)) (hlog : ‖L‖ ≤ (1 / 4 : ℝ)) :
    0 < (ℓ * Complex.exp L).re := by
  have he := ZeroFreeness.norm_exp_sub_one_le_third L hlog
  have hn : ‖Complex.exp L‖ ≤ (4 / 3 : ℝ) := by
    calc
      ‖Complex.exp L‖ = ‖(Complex.exp L - 1) + 1‖ := by congr 1; ring
      _ ≤ ‖Complex.exp L - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ ≤ 4 / 3 := by norm_num at *; linarith
  have hdist : ‖ℓ * Complex.exp L - 1‖ < 1 := by
    calc
      ‖ℓ * Complex.exp L - 1‖ =
          ‖(ℓ - 1) * Complex.exp L + (Complex.exp L - 1)‖ := by congr 1; ring
      _ ≤ ‖ℓ - 1‖ * ‖Complex.exp L‖ + ‖Complex.exp L - 1‖ := by
        simpa only [norm_mul] using norm_add_le ((ℓ - 1) * Complex.exp L) (Complex.exp L - 1)
      _ ≤ ‖ℓ - 1‖ * (4 / 3) + 1 / 3 :=
        add_le_add (mul_le_mul_of_nonneg_left hn (norm_nonneg _)) he
      _ < 1 := by linarith
  have hre := Complex.re_le_norm (1 - ℓ * Complex.exp L)
  rw [norm_sub_rev] at hre
  simp only [Complex.sub_re, Complex.one_re] at hre
  linarith

variable {O C : Type*} [Fintype O] [Fintype C] [Nonempty C]

theorem option_field_nonzero_of_child_logs (I : PinningData (Option O) C)
    {Δ : ℕ} (hd : I.DegreeBound Δ) (hq : Δ + 1 ≤ Fintype.card C)
    (ℓ : Option O → C → ℂ)
    (hfield : ∀ c, ‖ℓ none c - 1‖ < (1 / 2 : ℝ))
    (hchild : ∀ c, fieldPartition (optionChildData I c) (fun o => ℓ (some o)) ≠ 0)
    (hlogs : ∀ a b : C, ∃ L : ℂ,
      Complex.exp L =
        (fieldPartition (optionChildData I a) (fun o => ℓ (some o)) /
          fieldPartition (optionChildData I a) oneField) /
        (fieldPartition (optionChildData I b) (fun o => ℓ (some o)) /
          fieldPartition (optionChildData I b) oneField) ∧ ‖L‖ ≤ (1 / 4 : ℝ)) :
    fieldPartition I ℓ ≠ 0 := by
  obtain ⟨anchor, hanchor⟩ := option_exists_zero_root_boundary I hd hq
  choose L hexp hnorm using fun c => hlogs c anchor
  let Z (c : C) : ℝ := (optionChildData I c).partition 0
  have hZ (c : C) : 0 < Z c :=
    partition_zero_pos_of_succ_le _ (optionChildData_degreeBound I hd c) hq
  have hZne (c : C) : (Z c : ℂ) ≠ 0 := by exact_mod_cast (hZ c).ne'
  dsimp [Z] at hZne
  let A := fieldPartition (optionChildData I anchor) (fun o => ℓ (some o)) / (Z anchor : ℂ)
  have hA : A ≠ 0 := div_ne_zero (hchild anchor) (hZne anchor)
  have hr (c : C) : fieldPartition (optionChildData I c) (fun o => ℓ (some o)) =
      A * ((Z c : ℂ) * Complex.exp (L c)) := by
    rw [hexp c]
    simp only [fieldPartition_one]
    dsimp [A, Z]
    field_simp [(hZne c), (hZne anchor), hchild anchor]
  let S := Finset.univ.filter (fun c => I.boundaryCount none c = 0)
  let Q : ℂ := ∑ c ∈ S, (Z c : ℂ) * (ℓ none c * Complex.exp (L c))
  have hQre : 0 < Q.re := by
    dsimp [Q]
    simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    apply Finset.sum_pos
    · intro c _
      exact mul_pos (hZ c) (field_mul_exp_re_pos _ _ (hfield c) (hnorm c))
    · exact ⟨anchor, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hanchor⟩⟩
  have hQ : Q ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at hQre
    exact (lt_irrefl 0) hQre
  have he : fieldPartition I ℓ = A * Q := by
    rw [option_parent_fieldPartition_allowed]
    dsimp [Q, S]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c _
    rw [hr c]
    ring
  rw [he]
  exact mul_ne_zero hA hQ

theorem curveNonzeroOn_of_child_responses (I : PinningData (Option O) C)
    {Δ : ℕ} (hd : I.DegreeBound Δ) (hq : Δ + 1 ≤ Fintype.card C)
    (d : Option O → C → ℂ) (hdir : DirectionBound d)
    {r α : ℝ} (hr : r ≤ 1 / 2) (hα : α ≤ 1 / 16)
    (hchild : ∀ c, CurveNonzeroOn (optionChildData I c) (fieldPull some d) r)
    (hresponse : CurveRootResponses I d r α) : CurveNonzeroOn I d r := by
  intro z hz
  have hz' : ‖z‖ < r := by simpa only [Metric.mem_ball, dist_zero_right] using hz
  apply option_field_nonzero_of_child_logs I hd hq (fieldLine d z)
  · intro c
    exact (fieldLine_dist_one_le hdir z none c).trans_lt (hz'.trans_le hr)
  · intro c
    exact hchild c z hz
  · intro a b
    obtain ⟨L, _, _, he, hL⟩ := hresponse a b
    refine ⟨L z, ?_, (hL z hz).trans (by linarith)⟩
    convert he z hz using 1
    simp only [fieldCurve, fieldLine_zero]
    congr 3

end
end ZeroFreeness.LeeYang

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts.Separator
open PottsCI
noncomputable section
attribute [local instance] Classical.propDecidable
variable {U S O C : Type*} [Fintype U] [Fintype S] [Fintype O] [Fintype C]

end
end ZeroFreeness.Potts.Separator

namespace ZeroFreeness.Potts.PinningFamily
open PottsCI PottsCI.FinDist Separator OptionBFS
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] optionBFSMarginalInsideEq optionBFSMarginalShellEq
  optionBFSMarginalOutsideEq optionBFSMarginalInsideFintype optionBFSMarginalOutsideFintype
universe u v
variable {O : Type u} {C : Type v} [Fintype O] [Fintype C] [Nonempty C]
local instance (priority := 2000) : DecidableEq (Option O) := Classical.decEq _

omit [Nonempty C] in

theorem childSplit_mem (F : PinningFamily.{u, v} C)
    {I : PinningData (Option O) C} (hI : F.contains I) (a : C) (k : ℕ) :
    F.contains (childSplit I a k) :=
  F.relabel_mem (F.optionChild_mem hI a) (childEquiv I.graph k)

end
end ZeroFreeness.Potts.PinningFamily

end

section
set_option autoImplicit true

namespace ZeroFreeness.LeeYang
open PottsCI ZeroFreeness.Potts ZeroFreeness.Potts.Separator ZeroFreeness.Potts.OptionBFS
noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] optionBFSMarginalInsideEq optionBFSMarginalShellEq
  optionBFSMarginalOutsideEq optionBFSMarginalInsideFintype optionBFSMarginalOutsideFintype
set_option linter.unusedSectionVars false
universe u v
variable {O : Type u} {C : Type v} [Fintype O] [Fintype C]
local instance (priority := 2000) : DecidableEq (Option O) := Classical.decEq _

theorem fieldPull_childEquiv_symm (I : PinningData (Option O) C) (k : ℕ)
    (ℓ : Option O → C → ℂ) :
    fieldPull (childEquiv I.graph k).symm (fieldPull some ℓ) =
      fieldPull (parentValue I.graph k) ℓ := by
  funext w c
  change ℓ (some ((childEquiv I.graph k).symm w)) c = _
  rw [some_childEquiv_symm, unsplit_parentEmbedding]
  rfl

theorem fieldPartition_childSplit (I : PinningData (Option O) C) (a : C) (k : ℕ)
    (ℓ : Option O → C → ℂ) :
    fieldPartition (childSplit I a k) (fieldPull (parentValue I.graph k) ℓ) =
      fieldPartition (optionChildData I a) (fieldPull some ℓ) := by
  rw [← fieldPull_childEquiv_symm]
  exact fieldPartition_relabel (optionChildData I a) (childEquiv I.graph k) _

theorem fieldCurve_childSplit (I : PinningData (Option O) C) (a : C) (k : ℕ)
    (d : Option O → C → ℂ) (z : ℂ) :
    fieldCurve (childSplit I a k) (fieldPull (parentValue I.graph k) d) z =
      fieldCurve (optionChildData I a) (fieldPull some d) z :=
  fieldPartition_childSplit I a k (fieldLine d z)

@[simp] theorem exteriorField_fieldLine {U S : Type*} [Fintype U] [Fintype S]
    (d : Separator.Vertex U S O → C → ℂ) (z : ℂ) :
    exteriorField (fieldLine d z) = fieldLine (exteriorField d) z := rfl

theorem fieldCurve_unpinnedExterior {U S : Type*} [Fintype U] [Fintype S]
    (I : PinningData (Separator.Vertex U S O) C) (d : Separator.Vertex U S O → C → ℂ)
    (ξ : S → C) (s : S) (a : C) (z : ℂ) :
    fieldCurve (optionChildData (unpinnedExteriorData I ξ s) a)
        (fieldPull some (fieldPull (unpinShellEmbedding s) d)) z =
      fieldCurve (exteriorData I (Function.update ξ s a)) (exteriorField d) z := by
  rw [optionChildData_unpinnedExterior]
  rfl

end
end ZeroFreeness.LeeYang

end

section
set_option autoImplicit true

namespace ZeroFreeness.LeeYang
open PottsCI ZeroFreeness.Potts ZeroFreeness.Potts.Separator ZeroFreeness.Potts.OptionBFS
noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false
variable {U S O C : Type*} [Fintype U] [Fintype S] [Fintype O] [Fintype C]

theorem exterior_logs_lipschitz_of_actual_repinning_responses
    (I : PinningData (Separator.Vertex U S O) C)
    (d : Separator.Vertex U S O → C → ℂ)
    {r α : ℝ} (hr : 0 < r) (h : (S → C) → ℂ → ℂ)
    (hzero : ∀ ξ, h ξ 0 = 0)
    (hdiff : ∀ ξ, DifferentiableOn ℂ (h ξ) (Metric.ball 0 r))
    (hexp : ∀ ξ, ∀ z ∈ Metric.ball 0 r,
      Complex.exp (h ξ z) = fieldCurve (exteriorData I ξ) (exteriorField d) z /
        fieldCurve (exteriorData I ξ) (exteriorField d) 0)
    (hroot : ∀ (ξ : S → C) (s : S), CurveRootResponses
      (unpinnedExteriorData I ξ s) (fieldPull (unpinShellEmbedding s) d) r α) :
    ∀ z ∈ Metric.ball 0 r, ∀ ξ ξ' : S → C,
      ‖h ξ z - h ξ' z‖ ≤ α * ham ξ ξ' := by
  have hstep (ξ : S → C) (s : S) (a : C) :
      ∀ z ∈ Metric.ball 0 r, ‖h (Function.update ξ s a) z - h ξ z‖ ≤ α := by
    obtain ⟨L, hLzero, hLdiff, hLexp, hLbound⟩ := hroot ξ s a (ξ s)
    have hEq : Set.EqOn (fun z => h (Function.update ξ s a) z - h ξ z) L (Metric.ball 0 r) := by
      apply logs_eq_on_ball_of_exp_eq hr _ L ((hdiff _).sub (hdiff ξ)) hLdiff
      · intro z hz
        change Complex.exp (h (Function.update ξ s a) z - h ξ z) = Complex.exp (L z)
        rw [Complex.exp_sub, hexp _ z hz, hexp _ z hz, hLexp z hz]
        simp only [fieldCurve_unpinnedExterior, Function.update_eq_self]
      · change h (Function.update ξ s a) 0 - h ξ 0 = L 0
        rw [hzero, hzero, sub_self, hLzero]
    intro z hz
    rw [show h (Function.update ξ s a) z - h ξ z = L z from hEq hz]
    exact hLbound z hz
  intro z hz ξ ξ'
  exact norm_sub_le_ham_of_coordinates (fun η => h η z) (fun η s a => hstep η s a z hz) ξ ξ'

end
end ZeroFreeness.LeeYang

namespace ZeroFreeness.LeeYang
open PottsCI ZeroFreeness.Potts ZeroFreeness.Potts.Separator ZeroFreeness.Potts.OptionBFS
noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] optionBFSMarginalInsideEq optionBFSMarginalShellEq
  optionBFSMarginalOutsideEq optionBFSMarginalInsideFintype optionBFSMarginalOutsideFintype
universe u v
variable {O : Type u} {C : Type v} [Fintype O] [Fintype C]
local instance (priority := 2000) : DecidableEq (Option O) := Classical.decEq _

theorem childSplit_exterior_response_logs (F : PinningFamily.{u, v} C)
    (I : PinningData (Option O) C) (hI : F.contains I) (a : C)
    (d : Option O → C → ℂ) (hdir : DirectionBound d)
    {Δ : ℕ} (hd : I.DegreeBound Δ) (k : ℕ)
    (hs : Nonempty (BFS.Shell I.graph none k))
    {r α : ℝ} (hr : 0 < r)
    (hNZ : SmallerCurvesNonzero F Δ (Fintype.card (Option O)) r)
    (hRoot : SmallerCurveResponses F Δ (Fintype.card (Option O)) r α) :
    ∃ h : (BFS.Shell I.graph none k → C) → ℂ → ℂ,
      (∀ ξ, h ξ 0 = 0) ∧
      (∀ ξ, DifferentiableOn ℂ (h ξ) (Metric.ball 0 r)) ∧
      (∀ ξ, ∀ z ∈ Metric.ball 0 r, Complex.exp (h ξ z) =
        fieldCurve (exteriorData (childSplit I a k) ξ) (fieldPull Subtype.val d) z /
          fieldCurve (exteriorData (childSplit I a k) ξ) (fieldPull Subtype.val d) 0) ∧
      ∀ z ∈ Metric.ball 0 r, ∀ ξ ξ', ‖h ξ z - h ξ' z‖ ≤ α * ham ξ ξ' := by
  have hm := F.childSplit_mem hI a k
  have hsep := childSplit_separates I a k
  have hdegree := childSplit_degreeBound I a k hd
  have hnz (ξ : BFS.Shell I.graph none k → C) :
      CurveNonzeroOn (exteriorData (childSplit I a k) ξ) (fieldPull Subtype.val d) r :=
    hNZ _ (F.exterior_mem hm ξ) (exteriorData_degreeBound _ hsep hdegree ξ)
      (outside_card_lt_parent I.graph k) _ (hdir.pull Subtype.val)
  choose h hzero hdiff hexp using fun ξ => exists_curve_response_log _ _ hr (hnz ξ)
  refine ⟨h, hzero, hdiff, hexp, ?_⟩
  apply exterior_logs_lipschitz_of_actual_repinning_responses (childSplit I a k)
    (fieldPull (parentValue I.graph k) d) hr h hzero hdiff hexp
  intro ξ s
  exact hRoot (unpinnedExteriorData (childSplit I a k) ξ s) (F.unpinnedExterior_mem hm ξ s)
    (unpinnedExterior_degreeBound _ hdegree ξ s) (unpinOutside_card_lt_parent I.graph k hs)
    _ ((hdir.pull _).pull _)

end
end ZeroFreeness.LeeYang

end

section
set_option autoImplicit true

namespace ZeroFreeness.LeeYang
open scoped BigOperators
open PottsCI PottsCI.FinDist ZeroFreeness.Potts ZeroFreeness.Potts.Separator
noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false

variable {U S O C : Type*} [Fintype U] [Fintype S] [Fintype O] [Fintype C]

theorem field_response_eq_exp_average (I : PinningData (Vertex U S O) C)
    (hi : Separates I) (hZ : 0 < I.partition 0) (ℓ : Vertex U S O → C → ℂ)
    (h eta : (S → C) → ℂ)
    (he : ∀ ξ, fieldPartition (exteriorData I ξ) oneField * Complex.exp (h ξ) =
      fieldPartition (exteriorData I ξ) (exteriorField ℓ))
    (hd : ∀ ξ, insideFieldPartition I oneField ξ * Complex.exp (eta ξ) =
      insideFieldPartition I ℓ ξ) :
    fieldPartition I ℓ / fieldPartition I oneField =
      expectComplex (ZeroFreeness.Potts.Separator.shellMarginal I 0 le_rfl hZ) (fun ξ => Complex.exp (h ξ + eta ξ)) := by
  rw [fieldPartition_separator I hi, fieldPartition_one, Finset.sum_div]
  unfold expectComplex
  apply Finset.sum_congr rfl
  intro ξ _
  rw [shellMarginal_apply I hi, exteriorPartition_eq_real_partition I hi]
  rw [← hd ξ, ← he ξ, insideFieldPartition_one, fieldPartition_one]
  simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.exp_add]
  ring_nf
  congr!

theorem field_separator_control [Nonempty C]
    (I J : PinningData (Vertex U S O) C) (hi : Separates I) (hj : Separates J)
    (hcommon : ∀ ξ, exteriorData I ξ = exteriorData J ξ)
    (hZI : 0 < I.partition 0) (hZJ : 0 < J.partition 0)
    {B : ℕ} (hB : Fintype.card U + Fintype.card S ≤ B)
    {α r : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hr : r ≤ localFieldRadius B α)
    (d : Vertex U S O → C → ℂ) (hd : DirectionBound d)
    (h : (S → C) → ℂ → ℂ)
    (hh : ∀ ξ, DifferentiableOn ℂ (h ξ) (Metric.ball 0 r)) (hh0 : ∀ ξ, h ξ 0 = 0)
    (hexp : ∀ z ∈ Metric.ball 0 r, ∀ ξ, Complex.exp (h ξ z) =
      fieldCurve (exteriorData I ξ) (fieldPull outsideEmbedding d) z /
        fieldCurve (exteriorData I ξ) (fieldPull outsideEmbedding d) 0)
    (hlip : ∀ z ∈ Metric.ball 0 r, ∀ ξ ξ', ‖h ξ z - h ξ' z‖ ≤ α * ham ξ ξ')
    (hosc : ∀ z ∈ Metric.ball 0 r, ∀ ξ ξ', ‖h ξ z - h ξ' z‖ ≤ (1 / 8 : ℝ)) :
    let μ := ZeroFreeness.Potts.Separator.shellMarginal I 0 le_rfl hZI
    let ν := ZeroFreeness.Potts.Separator.shellMarginal J 0 le_rfl hZJ
    (CurveNonzeroOn I d r ∧ CurveNonzeroOn J d r) ∧
      HasSmallResponseLog (fieldCurve I d) (fieldCurve J d) 0 r
        (2 * α * W ham μ ν + α / 2) := by
  dsimp only
  let μ := ZeroFreeness.Potts.Separator.shellMarginal I 0 le_rfl hZI
  let ν := ZeroFreeness.Potts.Separator.shellMarginal J 0 le_rfl hZJ
  let eta : (S → C) → ℂ → ℂ := fun ξ z => insideFieldLog I (fieldLine d z) ξ
  let theta : (S → C) → ℂ → ℂ := fun ξ z => insideFieldLog J (fieldLine d z) ξ
  let anchor : S → C := fun _ => Classical.choice (inferInstance : Nonempty C)
  have hdelta : α / 8 ∈ Set.Icc (0 : ℝ) (1 / 8) := by constructor <;> linarith
  have heta (ξ : S → C) : DifferentiableOn ℂ (eta ξ) (Metric.ball 0 r) :=
    insideFieldLog_curve_differentiableOn I ξ hB hα hr d hd
  have htheta (ξ : S → C) : DifferentiableOn ℂ (theta ξ) (Metric.ball 0 r) :=
    insideFieldLog_curve_differentiableOn J ξ hB hα hr d hd
  have heta0 (ξ : S → C) : eta ξ 0 = 0 := insideFieldLog_curve_zero I d ξ
  have htheta0 (ξ : S → C) : theta ξ 0 = 0 := insideFieldLog_curve_zero J d ξ
  have hbeta (z : ℂ) (hz : z ∈ Metric.ball 0 r) (ξ : S → C) : ‖eta ξ z‖ ≤ α / 8 :=
    insideFieldLog_curve_bound I ξ hB hα hr d hd hz
  have hbtheta (z : ℂ) (hz : z ∈ Metric.ball 0 r) (ξ : S → C) : ‖theta ξ z‖ ≤ α / 8 :=
    insideFieldLog_curve_bound J ξ hB hα hr d hd hz
  have heI (z : ℂ) (hz : z ∈ Metric.ball 0 r) (ξ : S → C) :
      fieldPartition (exteriorData I ξ) oneField * Complex.exp (h ξ z) =
        fieldPartition (exteriorData I ξ) (exteriorField (fieldLine d z)) := by
    have he := hexp z hz ξ
    simp only [fieldCurve, fieldLine_zero] at he
    change Complex.exp (h ξ z) =
      fieldPartition (exteriorData I ξ) (exteriorField (fieldLine d z)) /
        fieldPartition (exteriorData I ξ) oneField at he
    have hn : fieldPartition (exteriorData I ξ) oneField ≠ 0 := by
      intro hz0
      rw [hz0, div_zero] at he
      exact Complex.exp_ne_zero _ he
    rw [he]
    exact mul_div_cancel₀ _ hn
  have heJ (z : ℂ) (hz : z ∈ Metric.ball 0 r) (ξ : S → C) :
      fieldPartition (exteriorData J ξ) oneField * Complex.exp (h ξ z) =
        fieldPartition (exteriorData J ξ) (exteriorField (fieldLine d z)) := by
    simpa only [hcommon ξ] using heI z hz ξ
  have hri (z : ℂ) (hz : z ∈ Metric.ball 0 r) :
      fieldCurve I d z / fieldCurve I d 0 =
        expectComplex μ (fun ξ => Complex.exp (h ξ z + eta ξ z)) := by
    simpa only [fieldCurve, fieldLine_zero] using
      field_response_eq_exp_average I hi hZI (fieldLine d z) (fun ξ => h ξ z) (fun ξ => eta ξ z)
        (heI z hz) (fun ξ => insideFieldLog_curve_exp_mul I ξ hB hα hr d hd hz)
  have hrj (z : ℂ) (hz : z ∈ Metric.ball 0 r) :
      fieldCurve J d z / fieldCurve J d 0 =
        expectComplex ν (fun ξ => Complex.exp (h ξ z + theta ξ z)) := by
    simpa only [fieldCurve, fieldLine_zero] using
      field_response_eq_exp_average J hj hZJ (fieldLine d z) (fun ξ => h ξ z) (fun ξ => theta ξ z)
        (heJ z hz) (fun ξ => insideFieldLog_curve_exp_mul J ξ hB hα hr d hd hz)
  have hp (z : ℂ) (hz : z ∈ Metric.ball 0 r) :=
    paper_complex_average_with_anchor μ ν (fun ξ => h ξ z) (fun ξ => eta ξ z)
      (fun ξ => theta ξ z) ham hα.le hdelta (hlip z hz) (hosc z hz)
      (hbeta z hz) (hbtheta z hz) anchor
  refine ⟨⟨?_, ?_⟩, analyticCenteredLog μ ν h eta theta anchor, ?_, ?_, ?_, ?_⟩
  · intro z hz hz0
    have hn := (hp z hz).1
    rw [← hri z hz, hz0, zero_div] at hn
    exact hn rfl
  · intro z hz hz0
    have hn := (hp z hz).2.1
    rw [← hrj z hz, hz0, zero_div] at hn
    exact hn rfl
  · exact analyticCenteredLog_zero μ ν h eta theta anchor 0 hh0 heta0 htheta0
  · exact analyticCenteredLog_differentiable μ ν h eta theta anchor _ hh heta htheta hosc
      (fun z hz ξ => (hbeta z hz ξ).trans hdelta.2)
      (fun z hz ξ => (hbtheta z hz ξ).trans hdelta.2)
  · intro z hz
    rw [hri z hz, hrj z hz]
    exact (hp z hz).2.2.1
  · intro z hz
    simpa only [analyticCenteredLog, μ, ν, show 4 * (α / 8) = α / 2 by ring] using
      (hp z hz).2.2.2

theorem exists_field_separator_quotient_log [Nonempty C]
    (I J : PinningData (Vertex U S O) C) (hi : Separates I) (hj : Separates J)
    (hcommon : ∀ ξ, exteriorData I ξ = exteriorData J ξ)
    (hZI : 0 < I.partition 0) (hZJ : 0 < J.partition 0)
    {B : ℕ} (hB : Fintype.card U + Fintype.card S ≤ B)
    {α r : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hr : r ≤ localFieldRadius B α)
    (d : Vertex U S O → C → ℂ) (hd : DirectionBound d)
    (h : (S → C) → ℂ → ℂ)
    (hh : ∀ ξ, DifferentiableOn ℂ (h ξ) (Metric.ball 0 r)) (hh0 : ∀ ξ, h ξ 0 = 0)
    (hexp : ∀ z ∈ Metric.ball 0 r, ∀ ξ, Complex.exp (h ξ z) =
      fieldCurve (exteriorData I ξ) (fieldPull outsideEmbedding d) z /
        fieldCurve (exteriorData I ξ) (fieldPull outsideEmbedding d) 0)
    (hlip : ∀ z ∈ Metric.ball 0 r, ∀ ξ ξ', ‖h ξ z - h ξ' z‖ ≤ α * ham ξ ξ')
    (hosc : ∀ z ∈ Metric.ball 0 r, ∀ ξ ξ', ‖h ξ z - h ξ' z‖ ≤ (1 / 8 : ℝ)) :
    HasSmallResponseLog (fieldCurve I d) (fieldCurve J d) 0 r
      (2 * α * W ham (ZeroFreeness.Potts.Separator.shellMarginal I 0 le_rfl hZI) (ZeroFreeness.Potts.Separator.shellMarginal J 0 le_rfl hZJ) + α / 2) :=
  (field_separator_control I J hi hj hcommon hZI hZJ hB hα hα1 hr d hd h hh hh0 hexp hlip hosc).2

end
end ZeroFreeness.LeeYang

end

section
set_option autoImplicit true

namespace ZeroFreeness.LeeYang
open PottsCI PottsCI.FinDist ZeroFreeness.Potts ZeroFreeness.Potts.Separator ZeroFreeness.Potts.OptionBFS
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] optionBFSMarginalInsideEq optionBFSMarginalShellEq
  optionBFSMarginalOutsideEq optionBFSMarginalInsideFintype optionBFSMarginalOutsideFintype
universe u v
variable {O : Type u} {C : Type v} [Fintype O] [Fintype C] [Nonempty C]
local instance (priority := 2000) : DecidableEq (Option O) := Classical.decEq _

theorem bfs_curve_response_step (F : PinningFamily.{u, v} C)
    (I : PinningData (Option O) C) (hI : F.contains I) (a b : C)
    {Δ L B : ℕ} (hd : I.DegreeBound Δ) (hq : Δ + 1 ≤ Fintype.card C) (hL : 0 < L)
    (hB : (∑ j ∈ Finset.range (L + 2), Δ ^ j) ≤ B)
    (hlarge : B < Fintype.card (RootComponent I.graph))
    {r α cost : ℝ} (hr : 0 < r) (hrB : r ≤ localFieldRadius B α)
    (ha : 0 < α) (ha1 : α ≤ 1) (haB : α * (B : ℝ) ≤ 1 / 8)
    (hcost : 64 * cost ≤ (L : ℝ))
    (hCI : W ham
      ((optionChildData I a).gibbs 0 le_rfl
        (partition_zero_pos_of_succ_le _ (optionChildData_degreeBound I hd a) hq))
      ((optionChildData I b).gibbs 0 le_rfl
        (partition_zero_pos_of_succ_le _ (optionChildData_degreeBound I hd b) hq)) ≤ cost)
    (hNZ : SmallerCurvesNonzero F Δ (Fintype.card (Option O)) r)
    (hRoot : SmallerCurveResponses F Δ (Fintype.card (Option O)) r α)
    (d : Option O → C → ℂ) (hdir : DirectionBound d) :
    HasSmallResponseLog (fieldCurve (optionChildData I a) (fieldPull some d))
      (fieldCurve (optionChildData I b) (fieldPull some d)) 0 r α := by
  obtain ⟨k, hk, hkL, hW⟩ := exists_low_childGibbsShellLaw_of_ci I a b 0 le_rfl _ _ hL hCI
  have hs := shell_nonempty_of_component_card_gt_bound I Δ (L + 1) B hd
    (by simpa only [Nat.add_assoc] using hB) hlarge k (by omega)
  have hcard := inside_shell_card_le_bound I hd hB k hkL
  have hda := childSplit_degreeBound I a k hd
  have hdb := childSplit_degreeBound I b k hd
  have hsa := childSplit_separates I a k
  have hsb := childSplit_separates I b k
  obtain ⟨h, hzero, hdiff, hexp, hlip⟩ :=
    childSplit_exterior_response_logs F I hI a d hdir hd k hs hr hNZ hRoot
  have hosc (z : ℂ) (hz : z ∈ Metric.ball 0 r)
      (ξ ξ' : BFS.Shell I.graph none k → C) : ‖h ξ z - h ξ' z‖ ≤ (1 / 8 : ℝ) := by
    apply (hlip z hz ξ ξ').trans
    apply le_trans (mul_le_mul_of_nonneg_left (ham_le_card ξ ξ') ha.le)
    have hsB : Fintype.card (BFS.Shell I.graph none k) ≤ B := by omega
    have hsB' : (Fintype.card (BFS.Shell I.graph none k) : ℝ) ≤ B := by exact_mod_cast hsB
    exact (mul_le_mul_of_nonneg_left hsB' ha.le).trans haB
  have hcommon (ξ : BFS.Shell I.graph none k → C) :
      exteriorData (childSplit I a k) ξ = exteriorData (childSplit I b k) ξ := by
    rw [childSplit_exterior_eq_parent, childSplit_exterior_eq_parent]
  have hZA := partition_zero_pos_of_succ_le (childSplit I a k) hda hq
  have hZB := partition_zero_pos_of_succ_le (childSplit I b k) hdb hq
  obtain ⟨H, hH0, hHD, hHE, hHB⟩ := exists_field_separator_quotient_log
    (childSplit I a k) (childSplit I b k) hsa hsb hcommon hZA hZB hcard
    ha ha1 hrB (fieldPull (parentValue I.graph k) d) (hdir.pull _) h
    hdiff hzero (fun z hz ξ => hexp ξ z hz) hlip hosc
  refine ⟨H, hH0, hHD, ?_, ?_⟩
  · intro z hz
    simpa only [fieldCurve_childSplit] using hHE z hz
  · intro z hz
    apply (hHB z hz).trans
    have hw := positive_shell_budget_closes hL hcost ha.le hW (le_refl (α / 8))
    simpa only [childGibbsShellLaw, show 4 * (α / 8) = α / 2 by ring] using hw

end
end ZeroFreeness.LeeYang

end

section
set_option autoImplicit true

namespace ZeroFreeness.LeeYang
open PottsCI ZeroFreeness.Potts
noncomputable section
attribute [local instance] Classical.propDecidable
universe u v
variable {C : Type v} [Fintype C] [Nonempty C]

theorem uniform_curve_transfer (F : PinningFamily.{u, v} C)
    (Δ : ℕ) (hq : Δ + 1 ≤ Fintype.card C) (cost : ℝ)
    (hCI : F.RootCouplingBound Δ hq PinningData.hardParameter cost) :
    ∃ r > 0, ∀ {V : Type u} [Fintype V] (I : PinningData V C),
      F.contains I → I.DegreeBound Δ → ∀ d, DirectionBound d → CurveNonzeroOn I d r := by
  obtain ⟨L, B, hL, hcost, hB, α, ha, ha1, haB⟩ := exists_geometric_transfer_scales Δ cost
  let r := localFieldRadius B α
  have hr : 0 < r := localFieldRadius_pos B ha
  have hbase := uniform_curve_induction F Δ r α
    (fun I hI hd hNZ hRoot d hdir => by
      by_cases hsmall : Fintype.card (Component.RootComponent I.graph none) ≤ B
      · exact small_component_curve_response F I hI hd hq hsmall ha hr le_rfl hNZ d hdir
      · intro a b
        exact bfs_curve_response_step F I hI a b hd hq hL hB (Nat.lt_of_not_ge hsmall)
          hr le_rfl ha (by linarith) (by linarith) hcost (hCI I hI hd a b) hNZ hRoot d hdir)
    (fun I _ hd d hdir hchildren hresponses =>
      curveNonzeroOn_of_child_responses I hd hq d hdir
        (localFieldRadius_le_half B α) ha1 hchildren hresponses)
  exact ⟨r, hr, hbase.1⟩

end
end ZeroFreeness.LeeYang

end

section
set_option autoImplicit true

namespace ZeroFreeness.LeeYang
open PottsCI ZeroFreeness.Potts
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]

def scaledFieldDirection (ℓ : V → C → ℂ) (θ : ℝ) : V → C → ℂ :=
  fun v c => (ℓ v c - 1) / (θ : ℂ)

theorem scaledFieldDirection_bound (ℓ : V → C → ℂ) {θ : ℝ} (hθ : 0 < θ)
    (hℓ : ∀ v c, ‖ℓ v c - 1‖ ≤ θ) : DirectionBound (scaledFieldDirection ℓ θ) := by
  intro v c
  simp only [scaledFieldDirection, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hθ]
  exact (div_le_one hθ).mpr (hℓ v c)

theorem fieldLine_scaledFieldDirection (ℓ : V → C → ℂ) {θ : ℝ} (hθ : 0 < θ) :
    fieldLine (scaledFieldDirection ℓ θ) (θ : ℂ) = ℓ := by
  have ht : (θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hθ.ne'
  funext v c
  simp only [fieldLine, scaledFieldDirection]
  rw [mul_div_cancel₀ _ ht]
  ring

theorem fieldPartition_ne_zero_of_all_curves (I : PinningData V C)
    {r θ : ℝ} (hθ : 0 < θ) (hθr : θ < r)
    (hNZ : ∀ d, DirectionBound d → CurveNonzeroOn I d r)
    (ℓ : V → C → ℂ) (hℓ : ∀ v c, ‖ℓ v c - 1‖ ≤ θ) : fieldPartition I ℓ ≠ 0 := by
  have hz : (θ : ℂ) ∈ Metric.ball 0 r := by
    simpa only [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hθ] using hθr
  have hn := hNZ (scaledFieldDirection ℓ θ) (scaledFieldDirection_bound ℓ hθ hℓ) (θ : ℂ) hz
  simpa only [fieldCurve, fieldLine_scaledFieldDirection ℓ hθ] using hn

end
end ZeroFreeness.LeeYang

end

section
set_option autoImplicit true

namespace ZeroFreeness.LeeYang
open PottsCI ZeroFreeness.Potts
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false

variable {V C : Type*} [Fintype V] [Fintype C]

def normalizedFieldPartition (tau : PartialColouring V C) (G : SimpleGraph V)
    (ℓ : V → C → ℂ) : ℂ :=
  ∑ σ : tau.FreeVertex → C,
    if tau.boundaryConflictCount G σ + tau.freeConflictCount G σ = 0
    then ∏ v : tau.FreeVertex, ℓ v.val (σ v) else 0

def fullFieldPartition (tau : PartialColouring V C) (G : SimpleGraph V)
    (ℓ : V → C → ℂ) : ℂ :=
  ∑ σ : tau.FreeVertex → C,
    if tau.fullConflictCount G σ = 0 then ∏ v : V, ℓ v (tau.extend σ v) else 0

def pinnedFieldProduct (tau : PartialColouring V C) (ℓ : V → C → ℂ) : ℂ :=
  ∏ v : tau.domain, ℓ v.val (tau.colour v)

def ProperPinning (tau : PartialColouring V C) (G : SimpleGraph V) : Prop :=
  tau.pinnedConflictCount G = 0

theorem hardAdmissible_toPinningData_iff (tau : PartialColouring V C)
    (G : SimpleGraph V) (σ : tau.FreeVertex → C) :
    (tau.toPinningData G).HardAdmissible σ ↔
      tau.boundaryConflictCount G σ + tau.freeConflictCount G σ = 0 := by
  have h := tau.childWeight_eq_pow G (0 : ℝ) σ
  rw [(tau.toPinningData G).weight_zero_eq, ← pow_add] at h
  by_cases ha : (tau.toPinningData G).HardAdmissible σ <;>
    by_cases hz : tau.boundaryConflictCount G σ + tau.freeConflictCount G σ = 0 <;>
    simp_all

theorem normalizedFieldPartition_eq (tau : PartialColouring V C) (G : SimpleGraph V)
    (ℓ : V → C → ℂ) :
    normalizedFieldPartition tau G ℓ =
      fieldPartition (tau.toPinningData G) (fun v => ℓ v.val) := by
  unfold normalizedFieldPartition fieldPartition fieldWeight
  simp_rw [hardAdmissible_toPinningData_iff]
  congr 2
  exact Subsingleton.elim _ _

theorem properPinning_iff (tau : PartialColouring V C) (G : SimpleGraph V) :
    ProperPinning tau G ↔
      ∀ u v : tau.domain, G.Adj u.val v.val → tau.colour u ≠ tau.colour v := by
  unfold ProperPinning PartialColouring.pinnedConflictCount
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro h u v huv heq
    apply h s(u.val, v.val)
    simp only [PartialColouring.pinnedConflictEdges, Finset.mem_filter,
      SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
      PartialColouring.pinnedSameColour_mk]
    exact ⟨huv, u.property, v.property, heq⟩
  · intro h e he
    induction e using Sym2.ind with
    | _ u v =>
      simp only [PartialColouring.pinnedConflictEdges, Finset.mem_filter,
        SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
        PartialColouring.pinnedSameColour_mk] at he
      obtain ⟨huv, hu, hv, hc⟩ := he
      exact h ⟨u, hu⟩ ⟨v, hv⟩ huv hc

theorem fullConflictCount_zero_iff (tau : PartialColouring V C) (G : SimpleGraph V)
    (σ : tau.FreeVertex → C) :
    tau.fullConflictCount G σ = 0 ↔
      ∀ u v, G.Adj u v → tau.extend σ u ≠ tau.extend σ v := by
  unfold PartialColouring.fullConflictCount
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro h u v huv heq
    apply h s(u, v)
    simp only [PartialColouring.fullConflictEdges, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
        SimpleGraph.mem_edgeSet, huv, PartialColouring.fullSameColour_mk, heq, and_self]
  · intro h e he
    induction e using Sym2.ind with
    | _ u v =>
      simp only [PartialColouring.fullConflictEdges, Finset.mem_filter,
        SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
        PartialColouring.fullSameColour_mk] at he
      exact h u v he.1 he.2

theorem fullFieldPartition_eq_proper_extensions (tau : PartialColouring V C)
    (G : SimpleGraph V) (ℓ : V → C → ℂ) :
    fullFieldPartition tau G ℓ =
      ∑ σ : {σ : V → C // tau.Extends σ},
        if (∀ u v, G.Adj u v → σ.val u ≠ σ.val v)
        then ∏ v, ℓ v (σ.val v) else 0 := by
  unfold fullFieldPartition
  simp_rw [fullConflictCount_zero_iff]
  exact Fintype.sum_equiv tau.extensionEquiv _ _ (fun _ => rfl)

theorem fieldProduct_extend (tau : PartialColouring V C) (ℓ : V → C → ℂ)
    (σ : tau.FreeVertex → C) :
    (∏ v : V, ℓ v (tau.extend σ v)) =
      pinnedFieldProduct tau ℓ * ∏ v : tau.FreeVertex, ℓ v.val (σ v) := by
  let e : tau.domain ⊕ tau.FreeVertex ≃ V := Equiv.sumCompl (fun v => v ∈ tau.domain)
  have h : (∏ v : V, ℓ v (tau.extend σ v)) =
      ∏ v : tau.domain ⊕ tau.FreeVertex,
        Sum.elim (fun u => ℓ u.val (tau.colour u)) (fun u => ℓ u.val (σ u)) v := by
    symm
    apply Fintype.prod_equiv e
    intro v
    cases v with
    | inl v => exact (congrArg (ℓ v.val) (tau.extend_of_mem σ v.property)).symm
    | inr v => exact (congrArg (ℓ v.val) (tau.extend_of_not_mem σ v.property)).symm
  rw [Fintype.prod_sum_type] at h
  convert h using 1
  congr 2

theorem fullFieldPartition_eq (tau : PartialColouring V C) (G : SimpleGraph V)
    (ℓ : V → C → ℂ) :
    fullFieldPartition tau G ℓ =
      if ProperPinning tau G then pinnedFieldProduct tau ℓ *
        normalizedFieldPartition tau G ℓ else 0 := by
  unfold fullFieldPartition normalizedFieldPartition
  by_cases hp : ProperPinning tau G
  · rw [if_pos hp, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro σ _
    rw [tau.fullConflictCount_add]
    have hpin : tau.pinnedConflictCount G = 0 := hp
    rw [hpin, zero_add, fieldProduct_extend]
    split_ifs <;> simp only [mul_zero]
  · rw [if_neg hp]
    apply Finset.sum_eq_zero
    intro σ _
    have hn : tau.fullConflictCount G σ ≠ 0 := by
      rw [tau.fullConflictCount_add]
      unfold ProperPinning at hp
      omega
    exact if_neg hn

theorem fullFieldPartition_of_proper (tau : PartialColouring V C) (G : SimpleGraph V)
    (ℓ : V → C → ℂ) (hp : ProperPinning tau G) :
    fullFieldPartition tau G ℓ =
      pinnedFieldProduct tau ℓ * normalizedFieldPartition tau G ℓ := by
  rw [fullFieldPartition_eq, if_pos hp]

theorem fullFieldPartition_of_improper (tau : PartialColouring V C) (G : SimpleGraph V)
    (ℓ : V → C → ℂ) (hp : ¬ ProperPinning tau G) :
    fullFieldPartition tau G ℓ = 0 := by
  rw [fullFieldPartition_eq, if_neg hp]

theorem fullFieldPartition_ne_zero_of_proper (tau : PartialColouring V C)
    (G : SimpleGraph V) (ℓ : V → C → ℂ) (hp : ProperPinning tau G)
    (hpin : ∀ v : tau.domain, ℓ v.val (tau.colour v) ≠ 0)
    (hn : normalizedFieldPartition tau G ℓ ≠ 0) :
    fullFieldPartition tau G ℓ ≠ 0 := by
  rw [fullFieldPartition_of_proper tau G ℓ hp]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun v _ => hpin v) hn

end
end ZeroFreeness.LeeYang

end

section
set_option autoImplicit true

namespace ZeroFreeness.LeeYang
open PottsCI ZeroFreeness.Potts
noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false
universe u v
variable {C : Type v} [Fintype C] [Nonempty C]

theorem fullFieldPartition_ne_zero_iff_proper {V : Type u} [Fintype V]
    (tau : PartialColouring V C) (G : SimpleGraph V) (ℓ : V → C → ℂ)
    (hpin : ∀ v : tau.domain, ℓ v.val (tau.colour v) ≠ 0)
    (hn : normalizedFieldPartition tau G ℓ ≠ 0) :
    fullFieldPartition tau G ℓ ≠ 0 ↔ ProperPinning tau G := by
  constructor
  · intro h
    by_contra hp
    exact h (fullFieldPartition_of_improper tau G ℓ hp)
  · intro hp
    exact fullFieldPartition_ne_zero_of_proper tau G ℓ hp hpin hn

theorem uniform_field_transfer_closed (F : PinningFamily.{u, v} C) (Δ : ℕ)
    (hq : Δ + 1 ≤ Fintype.card C) (cost : ℝ)
    (hCI : F.RootCouplingBound Δ hq PinningData.hardParameter cost) :
    ∃ θ > 0, θ ≤ (1 / 2 : ℝ) ∧
      ∀ {V : Type u} [Fintype V] (I : PinningData V C), F.contains I →
        I.DegreeBound Δ → ∀ ℓ : V → C → ℂ,
        (∀ v c, ‖ℓ v c - 1‖ ≤ θ) → fieldPartition I ℓ ≠ 0 := by
  obtain ⟨r, hr, hnz⟩ := uniform_curve_transfer F Δ hq cost hCI
  let θ : ℝ := min (r / 2) (1 / 2)
  have hθ : 0 < θ := lt_min (by positivity) (by norm_num)
  have hθr : θ < r := (min_le_left _ _).trans_lt (by linarith)
  refine ⟨θ, hθ, min_le_right _ _, ?_⟩
  intro V _ I hI hd ℓ hℓ
  exact fieldPartition_ne_zero_of_all_curves I hθ hθr (hnz I hI hd) ℓ hℓ

end
end ZeroFreeness.LeeYang

end

section
set_option autoImplicit true

namespace ZeroFreeness.LeeYang
open PottsCI ZeroFreeness.Potts ZeroFreeness.Appendix
noncomputable section
attribute [local instance] Classical.propDecidable
universe u v

def UniformVertexFieldZeroFree (C : Type v) [Fintype C] (Δ : ℕ) (θ : ℝ) : Prop :=
  ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
    (∀ v, G.degree v ≤ Δ) → ∀ (tau : PartialColouring V C) (ℓ : V → C → ℂ),
    (∀ (v : tau.FreeVertex) c, ‖ℓ v.val c - 1‖ ≤ θ) →
    normalizedFieldPartition tau G ℓ ≠ 0 ∧
      ((∀ v : tau.domain, ℓ v.val (tau.colour v) ≠ 0) →
        (fullFieldPartition tau G ℓ ≠ 0 ↔ ProperPinning tau G))

variable (C : Type v) [Fintype C] [Nonempty C]

theorem all_vertex_field_transfer (Δ : ℕ) (hq : Δ + 1 ≤ Fintype.card C)
    (cost : ℝ) (hCI : RootCouplingBound.{u,v} C Δ hq PinningData.hardParameter cost) :
    ∃ θ > 0, θ ≤ (1 / 2 : ℝ) ∧ UniformVertexFieldZeroFree.{u,v} C Δ θ := by
  obtain ⟨θ, hθ, hθ1, h⟩ := uniform_field_transfer_closed (allPinningFamily.{u,v} C)
    Δ hq cost ((allPinningFamily C).rootCouplingBound_of_all (hq := hq) hCI)
  refine ⟨θ, hθ, hθ1, ?_⟩
  intro V _ G hd tau ℓ hℓ
  have hn : normalizedFieldPartition tau G ℓ ≠ 0 := by
    rw [normalizedFieldPartition_eq]
    exact h (tau.toPinningData G) trivial (tau.degreeBound_of_original G hd)
      (fun v => ℓ v.val) hℓ
  exact ⟨hn, fun hp => fullFieldPartition_ne_zero_iff_proper tau G ℓ hp hn⟩

end
end ZeroFreeness.LeeYang

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Girth

open scoped BigOperators
open Finset

set_option linter.unusedSectionVars false

noncomputable section

variable {C D : Type*} [Fintype C] [Fintype D]

end

end ZeroFreeness.Appendix.Girth

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Girth

open scoped BigOperators
open Finset

noncomputable section

variable {C D : Type*} [Fintype C] [Fintype D]

end

end ZeroFreeness.Appendix.Girth

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Girth

open Set

noncomputable section

end

end ZeroFreeness.Appendix.Girth

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Girth

open Set

noncomputable section

end

end ZeroFreeness.Appendix.Girth

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Girth

open scoped BigOperators
open Finset

noncomputable section

variable {C D : Type*} [Fintype C] [Fintype D] [DecidableEq C]

end

end ZeroFreeness.Appendix.Girth

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Girth

open scoped BigOperators
open Finset PottsCI

noncomputable section

variable {S C : Type*} [Fintype S] [Fintype C]

variable [DecidableEq C]

end

end ZeroFreeness.Appendix.Girth

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Girth

open scoped BigOperators
open Finset PottsCI

set_option linter.unusedSectionVars false

noncomputable section

variable {C D : Type*} [Fintype C] [Fintype D]

variable [DecidableEq C]

end

end ZeroFreeness.Appendix.Girth

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Girth

open scoped BigOperators
open Finset PottsCI

set_option linter.unusedSectionVars false

noncomputable section

variable {C D : Type*} [Fintype C] [Fintype D] [DecidableEq C]

namespace LocalRecursion

end LocalRecursion

end

end ZeroFreeness.Appendix.Girth

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Girth

open scoped BigOperators
open Finset PottsCI

set_option linter.unusedSectionVars false

noncomputable section

variable {C D : Type*} [Fintype C] [Fintype D] [DecidableEq C]

end

end ZeroFreeness.Appendix.Girth

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Girth

open scoped BigOperators
open Finset Set

noncomputable section

variable {C : Type*} [Fintype C]

end

end ZeroFreeness.Appendix.Girth

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Girth

open scoped BigOperators
open Finset PottsCI

noncomputable section

variable {C D : Type*} [Fintype C] [Fintype D] [DecidableEq C]

end

end ZeroFreeness.Appendix.Girth

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Girth

open scoped BigOperators
open Finset Set PottsCI

set_option linter.unusedSectionVars false

noncomputable section

variable {C D : Type*} [Fintype C] [Fintype D] [DecidableEq C]

namespace LocalRecursion

end LocalRecursion

end

end ZeroFreeness.Appendix.Girth

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Girth

open scoped BigOperators
open Finset PottsCI

noncomputable section

variable {C : Type*} [Fintype C]

variable [DecidableEq C]

end

end ZeroFreeness.Appendix.Girth

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Girth

open scoped BigOperators
open Finset PottsCI

set_option linter.unusedSectionVars false

noncomputable section

namespace CavityTree

variable {C : Type*} [Fintype C] [DecidableEq C]

end CavityTree

end

end ZeroFreeness.Appendix.Girth

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Girth.CavityTree

open scoped BigOperators
open Finset PottsCI

set_option linter.unusedSectionVars false

noncomputable section

universe u

variable {C : Type u} [Fintype C] [DecidableEq C]

end

end ZeroFreeness.Appendix.Girth.CavityTree

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Girth.CavityTree

open scoped BigOperators
open Finset Set PottsCI

set_option linter.unusedSectionVars false

noncomputable section

variable {C : Type*} [Fintype C] [DecidableEq C]

end

end ZeroFreeness.Appendix.Girth.CavityTree

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Girth

open scoped BigOperators
open Finset Set PottsCI

set_option linter.unusedSectionVars false

noncomputable section

variable {C D : Type*} [Fintype C] [Fintype D] [DecidableEq C]

end

end ZeroFreeness.Appendix.Girth

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Girth

open scoped BigOperators
open Finset Set PottsCI

set_option linter.unusedSectionVars false

noncomputable section

variable {C : Type*} [Fintype C] [DecidableEq C]

namespace CavityTree

end CavityTree

end

end ZeroFreeness.Appendix.Girth

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Girth.CavityTree

open scoped BigOperators
open Finset Set PottsCI

set_option linter.unusedSectionVars false

noncomputable section

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C]

end

end ZeroFreeness.Appendix.Girth.CavityTree

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Girth.CavityTree

open scoped BigOperators
open Finset Set PottsCI

set_option linter.unusedSectionVars false

noncomputable section

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C]

end

end ZeroFreeness.Appendix.Girth.CavityTree

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Girth.CavityTree

open scoped BigOperators
open Finset Set PottsCI

set_option linter.unusedSectionVars false

noncomputable section

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C]

end

end ZeroFreeness.Appendix.Girth.CavityTree

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Girth

open scoped BigOperators
open Finset Set PottsCI

noncomputable section

namespace CavityTree

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C]

end CavityTree

end

end ZeroFreeness.Appendix.Girth

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Girth

open scoped BigOperators
open Finset

attribute [local instance] Classical.propDecidable

noncomputable section

variable {V : Type*} (G : SimpleGraph V)

variable [Fintype V]

end

end ZeroFreeness.Appendix.Girth

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts.PinningFamily
open PottsCI Separator Set Metric
noncomputable section
attribute [local instance] Classical.propDecidable
universe u v
variable {C : Type v} [Fintype C] [Nonempty C]

end
end ZeroFreeness.Potts.PinningFamily

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Girth

open scoped BigOperators
open PottsCI PottsCI.FinDist ZeroFreeness.Potts ZeroFreeness.Potts.Separator Set Metric

noncomputable section

attribute [local instance] Classical.propDecidable

universe u v

variable {C : Type v} [Fintype C] [Nonempty C]

end

end ZeroFreeness.Appendix.Girth

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CLMM
open scoped BigOperators
open PottsCI PottsCI.FinDist ZeroFreeness.Potts
noncomputable section
attribute [local instance] Classical.propDecidable
universe u v
variable {C : Type v} [Fintype C]

end
end ZeroFreeness.Appendix.CLMM

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CLMM
open scoped BigOperators
open PottsCI ZeroFreeness.Potts ZeroFreeness.Potts.Separator Finset
noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false
universe u v
variable {A O : Type u} {C : Type v} [Fintype A] [Fintype O] [Fintype C]

end
end ZeroFreeness.Appendix.CLMM

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Girth

open scoped BigOperators
open PottsCI Finset

noncomputable section

variable {C T : Type*} [Fintype C] [Fintype T]

variable [DecidableEq C]

variable {D : Type*} [Fintype D]

end

end ZeroFreeness.Appendix.Girth

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Girth

open scoped BigOperators
open PottsCI Finset

noncomputable section

attribute [local instance] Classical.propDecidable

variable {C D : Type*} [Fintype C] [Fintype D]

variable [DecidableEq C]

namespace ConditionalStar

end ConditionalStar

end

end ZeroFreeness.Appendix.Girth

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Girth

open scoped BigOperators
open PottsCI Finset

noncomputable section
attribute [local instance] Classical.propDecidable

variable {C D I : Type*} [Fintype C] [Fintype D]

variable {L : Type*}

variable [Fintype I]

end

end ZeroFreeness.Appendix.Girth

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Girth
open scoped BigOperators
open PottsCI
noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false
variable {Ω Λ C U O : Type*} [Fintype Ω] [Fintype Λ] [Fintype C] [Fintype U] [Fintype O]

namespace InsertionModel
variable [DecidableEq C] [DecidableEq U]

end InsertionModel
end
end ZeroFreeness.Appendix.Girth

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Girth
open scoped BigOperators
open PottsCI
noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false
variable {Ω C U W : Type*} [Fintype Ω] [Fintype C] [Fintype U] [Fintype W]

end
end ZeroFreeness.Appendix.Girth

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Girth
open scoped BigOperators
open PottsCI
noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false
variable {Ω C : Type*} [Fintype Ω] [Fintype C] [DecidableEq C]

end
end ZeroFreeness.Appendix.Girth

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Edge
open PottsCI Finset
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
local instance (priority := 2000) (A : Type*) : DecidableEq A := Classical.decEq A
set_option linter.unusedSectionVars false

namespace FiniteSystem
variable {V E A L : Type*} [Fintype V] [Fintype E] [Fintype A] [Fintype L]

end FiniteSystem
end
end ZeroFreeness.Appendix.Edge

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Edge.FiniteSystem
open PottsCI Finset
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
local instance (priority := 2000) (A : Type*) : DecidableEq A := Classical.decEq A
set_option linter.unusedSectionVars false
variable {V E A L : Type*} [Fintype V] [Fintype E] [Fintype A] [Fintype L]

end
end ZeroFreeness.Appendix.Edge.FiniteSystem

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Edge.FiniteSystem
open PottsCI Finset
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
local instance (priority := 2000) (A : Type*) : DecidableEq A := Classical.decEq A
set_option linter.unusedSectionVars false
variable {V E A L : Type*} [Fintype V] [Fintype E] [Fintype A] [Fintype L]

end
end ZeroFreeness.Appendix.Edge.FiniteSystem

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Edge

open PottsCI PottsCI.FinDist
open scoped BigOperators

noncomputable section

variable {S T J : Type*} [Fintype S] [Fintype T] [Fintype J]

end
end ZeroFreeness.Appendix.Edge

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Edge
open PottsCI PottsCI.FinDist
open scoped BigOperators
noncomputable section
variable {S T J : Type*} [Fintype S] [Fintype T] [Fintype J]

end
end ZeroFreeness.Appendix.Edge

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Edge.FiniteLaw
open PottsCI PottsCI.FinDist Finset
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
variable {S T J : Type*} [Fintype S] [Fintype T] [Fintype J]

end
end ZeroFreeness.Appendix.Edge.FiniteLaw

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Girth.Doob
open scoped BigOperators
open PottsCI Finset
noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false
variable {Ω A C : Type*} [Fintype Ω] [Fintype A] [Fintype C]

variable [DecidableEq C]

end
end ZeroFreeness.Appendix.Girth.Doob

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Girth.Doob
open scoped BigOperators
open PottsCI Finset
noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false
variable {Ω C : Type*} [Fintype Ω] [Fintype C] [DecidableEq C]

end
end ZeroFreeness.Appendix.Girth.Doob

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Edge

open Polynomial
open scoped BigOperators

noncomputable section

end
end ZeroFreeness.Appendix.Edge

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Edge

open Polynomial
open scoped BigOperators

noncomputable section

attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false

variable {R : Type*} [Fintype R] [DecidableEq R]

end
end ZeroFreeness.Appendix.Edge

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Edge

open scoped BigOperators

noncomputable section

attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false

variable {I J R : Type*} [Fintype I] [Fintype J] [Fintype R]
variable [DecidableEq I] [DecidableEq J] [DecidableEq R]

end
end ZeroFreeness.Appendix.Edge

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Edge

open PottsCI
open scoped BigOperators

noncomputable section

attribute [local instance] Classical.propDecidable
local instance (priority := 2000) (A : Type*) : DecidableEq A := Classical.decEq A
set_option linter.unusedSectionVars false

namespace EndpointGeometry

variable {V E C R : Type*} [Fintype V] [Fintype E] [Fintype C] [Fintype R]

end EndpointGeometry
end
end ZeroFreeness.Appendix.Edge

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Edge

open Polynomial
open scoped BigOperators

noncomputable section

end
end ZeroFreeness.Appendix.Edge

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Edge

open Polynomial Filter
open scoped BigOperators Topology

noncomputable section

end
end ZeroFreeness.Appendix.Edge

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Edge

open PottsCI Filter
open scoped BigOperators Topology

noncomputable section
attribute [local instance] Classical.propDecidable
local instance (priority := 2000) (A : Type*) : DecidableEq A := Classical.decEq A
set_option linter.unusedSectionVars false

namespace EndpointGeometry

variable {V E C : Type*} [Fintype V] [Fintype E] [Fintype C]

end EndpointGeometry
end
end ZeroFreeness.Appendix.Edge

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Edge

open scoped BigOperators

noncomputable section

attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false

namespace SlotWeights

end SlotWeights

variable {C : Type*} [Fintype C]

section Removal

variable {S L : Type*}

end Removal

end
end ZeroFreeness.Appendix.Edge

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Edge
open PottsCI
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
local instance (priority := 2000) (A : Type*) : DecidableEq A := Classical.decEq A
set_option linter.unusedSectionVars false

namespace EndpointGeometry
variable {V E C R : Type*} [Fintype V] [Fintype E] [Fintype C] [Fintype R]

end EndpointGeometry
end
end ZeroFreeness.Appendix.Edge

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Edge
open PottsCI
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
local instance (priority := 2000) (A : Type*) : DecidableEq A := Classical.decEq A
set_option linter.unusedSectionVars false

namespace EndpointGeometry
variable {V E C : Type*} [Fintype V] [Fintype E] [Fintype C]

end EndpointGeometry
end
end ZeroFreeness.Appendix.Edge

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Edge
open PottsCI
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
local instance (priority := 2000) (A : Type*) : DecidableEq A := Classical.decEq A
set_option linter.unusedSectionVars false

namespace EndpointGeometry
variable {V E F C : Type*} [Fintype V] [Fintype E] [Fintype F] [Fintype C]

end EndpointGeometry
end
end ZeroFreeness.Appendix.Edge

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Edge
open PottsCI
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
local instance (priority := 2000) (A : Type*) : DecidableEq A := Classical.decEq A
set_option linter.unusedSectionVars false

namespace EndpointGeometry
variable {V E C R : Type*} [Fintype V] [Fintype E] [Fintype C] [Fintype R]

end EndpointGeometry
end
end ZeroFreeness.Appendix.Edge

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Edge.FiniteSystem
open PottsCI PottsCI.FinDist Finset FiniteLaw
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false
variable {V E A L : Type*} [Fintype V] [Fintype E] [Fintype A] [Fintype L]
local instance (priority := 2000) : DecidableEq V := Classical.decEq V
local instance (priority := 2000) : DecidableEq E := Classical.decEq E
local instance (priority := 2000) : DecidableEq A := Classical.decEq A
local instance (priority := 2000) : DecidableEq L := Classical.decEq L

end
end ZeroFreeness.Appendix.Edge.FiniteSystem

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Edge.FiniteSystem
open PottsCI PottsCI.FinDist Finset FiniteLaw
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false
variable {V E A L : Type*} [Fintype V] [Fintype E] [Fintype A] [Fintype L]
local instance (priority := 2000) : DecidableEq V := Classical.decEq V
local instance (priority := 2000) : DecidableEq E := Classical.decEq E
local instance (priority := 2000) : DecidableEq A := Classical.decEq A
local instance (priority := 2000) : DecidableEq L := Classical.decEq L

end
end ZeroFreeness.Appendix.Edge.FiniteSystem

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Edge.FiniteSystem
open PottsCI PottsCI.FinDist Finset FiniteLaw
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false
variable {V E A L : Type*} [Fintype V] [Fintype E] [Fintype A] [Fintype L]
local instance (priority := 2000) : DecidableEq V := Classical.decEq V
local instance (priority := 2000) : DecidableEq E := Classical.decEq E
local instance (priority := 2000) : DecidableEq A := Classical.decEq A
local instance (priority := 2000) : DecidableEq L := Classical.decEq L

end
end ZeroFreeness.Appendix.Edge.FiniteSystem

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Edge.FiniteSystem
open PottsCI PottsCI.FinDist Finset FiniteLaw
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false
variable {V E A L : Type*} [Fintype V] [Fintype E] [Fintype A] [Fintype L]
local instance (priority := 2000) : DecidableEq V := Classical.decEq V
local instance (priority := 2000) : DecidableEq E := Classical.decEq E
local instance (priority := 2000) : DecidableEq A := Classical.decEq A
local instance (priority := 2000) : DecidableEq L := Classical.decEq L

end
end ZeroFreeness.Appendix.Edge.FiniteSystem

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Edge.FiniteSystem
open PottsCI PottsCI.FinDist Finset FiniteLaw
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false
variable {V E A L : Type*} [Fintype V] [Fintype E] [Fintype A] [Fintype L]
local instance (priority := 2000) : DecidableEq V := Classical.decEq V
local instance (priority := 2000) : DecidableEq E := Classical.decEq E
local instance (priority := 2000) : DecidableEq A := Classical.decEq A
local instance (priority := 2000) : DecidableEq L := Classical.decEq L

end
end ZeroFreeness.Appendix.Edge.FiniteSystem

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Edge.FiniteSystem
open PottsCI PottsCI.FinDist Finset FiniteLaw
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false
variable {V E A L : Type*} [Fintype V] [Fintype E] [Fintype A] [Fintype L]
local instance (priority := 2000) : DecidableEq V := Classical.decEq V
local instance (priority := 2000) : DecidableEq E := Classical.decEq E
local instance (priority := 2000) : DecidableEq A := Classical.decEq A
local instance (priority := 2000) : DecidableEq L := Classical.decEq L

end
end ZeroFreeness.Appendix.Edge.FiniteSystem

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Edge
open PottsCI PottsCI.FinDist Filter
open scoped BigOperators Topology
noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false

namespace FiniteLaw
variable {S T : Type*} [Fintype S] [Fintype T]

end FiniteLaw

namespace EndpointGeometry
open FiniteLaw FiniteSystem
variable {V E C R : Type*} [Fintype V] [Fintype E] [Fintype C] [Fintype R]
local instance (priority := 2000) : DecidableEq V := Classical.decEq V
local instance (priority := 2000) : DecidableEq E := Classical.decEq E
local instance (priority := 2000) : DecidableEq C := Classical.decEq C
local instance (priority := 2000) : DecidableEq R := Classical.decEq R

end EndpointGeometry
end
end ZeroFreeness.Appendix.Edge

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Girth
open scoped BigOperators
open PottsCI Finset
noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false
variable {Ω Λ C : Type*} [Fintype Ω] [Fintype Λ] [Fintype C] [DecidableEq C]

namespace Doob

end Doob
end
end ZeroFreeness.Appendix.Girth

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Girth
open scoped BigOperators
open PottsCI
noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false
variable {Ω U C : Type*} [Fintype Ω] [Fintype U] [Fintype C] [DecidableEq C]

namespace RootInsertion
variable (μ : FinDist Ω) (k : U → Ω → C) (s : ℝ)

end RootInsertion

end
end ZeroFreeness.Appendix.Girth

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Girth
open scoped BigOperators
open PottsCI ZeroFreeness.Potts ZeroFreeness.Potts.Separator
noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C] [Nonempty C]

namespace GraphResponseRoot
variable (I : PinningData (Option V) C)

variable (x : ℝ) (hx : 0 < x)

end GraphResponseRoot
end
end ZeroFreeness.Appendix.Girth

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Girth
open scoped BigOperators
open PottsCI ZeroFreeness.Potts ZeroFreeness.Potts.Separator Finset
noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C] [Nonempty C]

namespace GraphResponseRoot
variable (I : PinningData (Option V) C) (x : ℝ) (hx : 0 < x)

end GraphResponseRoot
end
end ZeroFreeness.Appendix.Girth

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Girth.DoobPinning
open scoped BigOperators
open PottsCI ZeroFreeness.Potts ZeroFreeness.Potts.Separator Finset
noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C] [Nonempty C]

end
end ZeroFreeness.Appendix.Girth.DoobPinning

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CLMM.Lemma513
open scoped BigOperators
open PottsCI PottsCI.FinDist ZeroFreeness ZeroFreeness.Potts ZeroFreeness.Appendix.Edge.FiniteLaw
open ZeroFreeness.Appendix.Girth
noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false

universe u v

section Couplings

end Couplings

section Separated
variable {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C]

end Separated

section PottsSplit
variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C] [Nonempty C]

end PottsSplit

section Graph
variable {A : Type*} [Fintype A] (G : SimpleGraph A)

end Graph

section Numeric

end Numeric

section NormalForm
variable {A : Type u} [Fintype A] {C : Type v} [Fintype C]

end NormalForm

section Sub
variable {A : Type u} [Fintype A] {C : Type v} [Fintype C]
variable {W : Type u} [Fintype W] [DecidableEq W]

end Sub

section Extend
variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C] [Nonempty C]

end Extend

section Breadth
variable {A : Type u} [Fintype A]

end Breadth

section Instances

end Instances

section Main
variable {C : Type v} [Fintype C] [DecidableEq C] [Nonempty C]
variable {A : Type u} [Fintype A]

end Main

end
end ZeroFreeness.Appendix.CLMM.Lemma513

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CLMM
open scoped BigOperators
open PottsCI PottsCI.FinDist ZeroFreeness.Potts Filter Set
open ZeroFreeness.Appendix.Girth

noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false

universe u v
variable {C : Type v} [Fintype C] [DecidableEq C] [Nonempty C]

end
end ZeroFreeness.Appendix.CLMM

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CLMM.Eq10
open scoped BigOperators
open Finset ZeroFreeness.Appendix.Girth

noncomputable section
set_option linter.unusedSectionVars false

universe u v

section L519
variable {Y ι C : Type*} [Fintype Y] [Fintype C]

end L519

section Masses
variable {Ω Y ι C : Type*} [Fintype Ω] [Fintype Y] [DecidableEq Y] [Fintype C] [DecidableEq C]

variable (f : Ω → ℝ) (π : Ω → Y) (obs : ι → Ω → C)

end Masses

section L520
variable {Y C : Type*} [Fintype Y]

end L520
set_option linter.unusedSectionVars false

section Girth
variable {A : Type*} (G : SimpleGraph A)

end Girth
set_option linter.unusedSectionVars false

section Indep
variable {X : Type*} [Fintype X] [DecidableEq X] {C : Type*} [Fintype C] [DecidableEq C]
  [Nonempty C]

end Indep

section TreeBuild
variable {X : Type u} [Fintype X] [DecidableEq X] {C : Type v} [Fintype C] [DecidableEq C]
variable (H : SimpleGraph X) [DecidableRel H.Adj] (d : X → ℕ∞) (b : X → C → ℕ)

section Unique
variable (L : ℕ)
  (hpar : ∀ (z w w' : X) (j : ℕ), H.Adj z w → H.Adj z w' → d z = ((j + 1 : ℕ) : ℕ∞) →
    d w = j → d w' = j → j + 1 ≤ L → w = w')
include hpar

end Unique

variable (y : X → C)

variable [Nonempty C]

section Push
variable (L : ℕ)
  (hpar : ∀ (z w w' : X) (j : ℕ), H.Adj z w → H.Adj z w' → d z = ((j + 1 : ℕ) : ℕ∞) →
    d w = j → d w' = j → j + 1 ≤ L → w = w')
include hpar

end Push

section Weight
variable (L : ℕ)
  (hpar : ∀ (z w w' : X) (j : ℕ), H.Adj z w → H.Adj z w' → d z = ((j + 1 : ℕ) : ℕ∞) →
    d w = j → d w' = j → j + 1 ≤ L → w = w')
include hpar

end Weight

section Budget

end Budget

section Domain

end Domain

section Labels

end Labels

section Edges

variable (L : ℕ) (x₀ : X) (hx₀ : d x₀ = 0)
  (hstep : ∀ u w, H.Adj u w → d w ≤ d u + 1)
  (hlayer : ∀ (u w : X) (j : ℕ), H.Adj u w → d u = j → d w = j → j ≤ L → False)
  (hpar : ∀ (z w w' : X) (j : ℕ), H.Adj z w → H.Adj z w' → d z = ((j + 1 : ℕ) : ℕ∞) →
    d w = j → d w' = j → j + 1 ≤ L → w = w')
include hx₀ hstep hlayer hpar

end Edges

section Global
variable (I : PottsCI.PinningData X C) [DecidableRel I.graph.Adj] (L : ℕ) (x₀ : X)

variable (hx₀ : d x₀ = 0)
  (hstep : ∀ u w, I.graph.Adj u w → d w ≤ d u + 1)
  (hlayer : ∀ (u w : X) (j : ℕ), I.graph.Adj u w → d u = j → d w = j → j ≤ L → False)
  (hpar : ∀ (z w w' : X) (j : ℕ), I.graph.Adj z w → I.graph.Adj z w' →
    d z = ((j + 1 : ℕ) : ℕ∞) → d w = j → d w' = j → j + 1 ≤ L → w = w')
include hx₀ hstep hlayer hpar

end Global

end TreeBuild

section Assembly
variable {C : Type v} [Fintype C] [DecidableEq C] [Nonempty C]
variable {O : Type u} [Fintype O] [DecidableEq O]
variable (I : PottsCI.PinningData (Option O) C) [DecidableRel I.graph.Adj]
  (d : Option O → ℕ∞) (L : ℕ)

section Hyp
variable (hx₀ : d none = 0)
  (hstep : ∀ u w, I.graph.Adj u w → d w ≤ d u + 1)
  (hlayer : ∀ (u w : Option O) (j : ℕ), I.graph.Adj u w → d u = j → d w = j → j ≤ L → False)
  (hpar : ∀ (z w w' : Option O) (j : ℕ), I.graph.Adj z w → I.graph.Adj z w' →
    d z = ((j + 1 : ℕ) : ℕ∞) → d w = j → d w' = j → j + 1 ≤ L → w = w')
include hx₀ hstep hlayer hpar

end Hyp
end Assembly

section Bridge
open PottsCI ZeroFreeness.Potts ZeroFreeness.Appendix.CLMM

variable {C : Type v} [Fintype C] [DecidableEq C] [Nonempty C]

end Bridge

end
end ZeroFreeness.Appendix.CLMM.Eq10

namespace ZeroFreeness.Appendix.CLMM
universe u v

end ZeroFreeness.Appendix.CLMM

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Girth.CavityTree

open scoped BigOperators
open Finset PottsCI

noncomputable section

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C]

end

end ZeroFreeness.Appendix.Girth.CavityTree

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Girth.CavityTree

open scoped BigOperators
open Finset PottsCI

noncomputable section

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C]

end
end ZeroFreeness.Appendix.Girth.CavityTree

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Girth.CavityTree

open scoped BigOperators
open Finset PottsCI

set_option linter.unusedSectionVars false

noncomputable section

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C]

end

end ZeroFreeness.Appendix.Girth.CavityTree

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Girth

open scoped BigOperators
open PottsCI PottsCI.FinDist ZeroFreeness.Potts ZeroFreeness.Potts.Separator Set Metric
open CavityTree

noncomputable section

attribute [local instance] Classical.propDecidable

universe u v
variable {C : Type v} [Fintype C] [Nonempty C]

end

end ZeroFreeness.Appendix.Girth

end

section
set_option autoImplicit true

namespace ZeroFreeness.LeeYang
open PottsCI ZeroFreeness.Potts ZeroFreeness.Appendix ZeroFreeness.Appendix.Girth
noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false
universe u v
variable {C : Type v} [Fintype C] [Nonempty C]

end
end ZeroFreeness.LeeYang

end

open Classical

namespace PottsCIZeroFree.Supplement

open PottsCIZeroFree

noncomputable section

section t52_bridge

variable {V : Type} [Fintype V] {q : ℕ}

def t52_tau (Λ : Set V) (τ : V → Fin q) : PottsCI.PartialColouring V (Fin q) where
  domain := Finset.univ.filter (· ∈ Λ)
  colour := fun v => τ v.1

theorem t52_mem_domain (Λ : Set V) (τ : V → Fin q) (v : V) :
    v ∈ (t52_tau Λ τ).domain ↔ v ∈ Λ := by
  simp only [t52_tau, Finset.mem_filter, Finset.mem_univ, true_and]

theorem t52_colour (Λ : Set V) (τ : V → Fin q) (v : (t52_tau Λ τ).domain) :
    (t52_tau Λ τ).colour v = τ v.1 := rfl

def t52_freeEquiv (Λ : Set V) (τ : V → Fin q) :
    (t52_tau Λ τ).FreeVertex ≃ {v // v ∉ Λ} :=
  Equiv.subtypeEquivRight (fun v => by
    change v ∉ (t52_tau Λ τ).domain ↔ v ∉ Λ
    rw [t52_mem_domain])

@[simp] theorem t52_freeEquiv_val (Λ : Set V) (τ : V → Fin q)
    (v : (t52_tau Λ τ).FreeVertex) : (t52_freeEquiv Λ τ v).1 = v.1 := rfl

theorem t52_extend (Λ : Set V) (τ : V → Fin q) (φ : {v // v ∉ Λ} → Fin q) (v : V) :
    (t52_tau Λ τ).extend (φ ∘ t52_freeEquiv Λ τ) v = extend Λ τ φ v := by
  by_cases hv : v ∈ Λ
  · have hv' : v ∈ (t52_tau Λ τ).domain := (t52_mem_domain Λ τ v).2 hv
    rw [PottsCI.PartialColouring.extend_of_mem _ _ hv']
    simp only [t52_colour, extend, hv, ↓reduceDIte]
  · have hv' : v ∉ (t52_tau Λ τ).domain := fun h => hv ((t52_mem_domain Λ τ v).1 h)
    rw [PottsCI.PartialColouring.extend_of_not_mem _ _ hv']
    simp only [Function.comp_apply, extend, hv, ↓reduceDIte]
    rfl

abbrev t52_data (G : SimpleGraph V) (Λ : Set V) (τ : V → Fin q) :
    PottsCI.PinningData (t52_tau Λ τ).FreeVertex (Fin q) :=
  @PottsCI.PartialColouring.toPinningData V (Fin q) _ (fun a b => Classical.propDecidable (a = b))
    (t52_tau Λ τ) G

theorem t52_freeProper_iff (G : SimpleGraph V) (Λ : Set V) (τ : V → Fin q)
    (φ : {v // v ∉ Λ} → Fin q) :
    FreeProper G Λ τ φ ↔ (t52_data G Λ τ).HardAdmissible (φ ∘ t52_freeEquiv Λ τ) := by
  unfold PottsCI.PinningData.HardAdmissible
  constructor
  · intro h
    refine ⟨fun u v huv => ?_, fun u => ?_⟩
    · have hadj : G.Adj u.1 v.1 := huv
      have hu : u.1 ∉ Λ := (t52_freeEquiv Λ τ u).2
      have := h u.1 v.1 hadj (Or.inl hu)
      rw [← t52_extend, ← t52_extend] at this
      rwa [PottsCI.PartialColouring.extend_of_not_mem _ _ u.2,
        PottsCI.PartialColouring.extend_of_not_mem _ _ v.2] at this
    · simp only [PottsCI.PartialColouring.toPinningData_boundaryCount,
        PottsCI.PartialColouring.boundaryCount, PottsCI.PartialColouring.pinnedNeighbours,
        Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_filter,
        Finset.mem_univ, true_and]
      intro p hp hc
      have hu : u.1 ∉ Λ := (t52_freeEquiv Λ τ u).2
      have := h u.1 p.1 hp (Or.inl hu)
      rw [← t52_extend, ← t52_extend] at this
      rw [PottsCI.PartialColouring.extend_of_not_mem _ _ u.2,
        PottsCI.PartialColouring.extend_of_mem _ _ p.2] at this
      exact this hc.symm
  · rintro ⟨hfree, hbd⟩ u v huv huv'
    rw [← t52_extend, ← t52_extend]
    by_cases hu : u ∈ (t52_tau Λ τ).domain <;> by_cases hv : v ∈ (t52_tau Λ τ).domain
    · exfalso
      rcases huv' with h | h
      · exact h ((t52_mem_domain Λ τ u).1 hu)
      · exact h ((t52_mem_domain Λ τ v).1 hv)
    · rw [PottsCI.PartialColouring.extend_of_mem _ _ hu,
        PottsCI.PartialColouring.extend_of_not_mem _ _ hv]
      intro heq
      have h0 := hbd ⟨v, hv⟩
      simp only [PottsCI.PartialColouring.toPinningData_boundaryCount,
        PottsCI.PartialColouring.boundaryCount, PottsCI.PartialColouring.pinnedNeighbours,
        Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_filter,
        Finset.mem_univ, true_and] at h0
      exact h0 (x := ⟨u, hu⟩) huv.symm heq
    · rw [PottsCI.PartialColouring.extend_of_not_mem _ _ hu,
        PottsCI.PartialColouring.extend_of_mem _ _ hv]
      intro heq
      have h0 := hbd ⟨u, hu⟩
      simp only [PottsCI.PartialColouring.toPinningData_boundaryCount,
        PottsCI.PartialColouring.boundaryCount, PottsCI.PartialColouring.pinnedNeighbours,
        Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_filter,
        Finset.mem_univ, true_and] at h0
      exact h0 (x := ⟨v, hv⟩) huv heq.symm
    · rw [PottsCI.PartialColouring.extend_of_not_mem _ _ hu,
        PottsCI.PartialColouring.extend_of_not_mem _ _ hv]
      exact hfree ⟨u, hu⟩ ⟨v, hv⟩ huv

theorem t52_fieldNormPinned_eq (G : SimpleGraph V) (Λ : Set V) (τ : V → Fin q)
    (lam : V → Fin q → ℂ) :
    fieldNormPinned G Λ τ lam =
      ZeroFreeness.LeeYang.normalizedFieldPartition (t52_tau Λ τ) G lam := by
  unfold fieldNormPinned ZeroFreeness.LeeYang.normalizedFieldPartition
  symm
  refine Fintype.sum_equiv ((t52_freeEquiv Λ τ).arrowCongr (Equiv.refl (Fin q))) _ _ ?_
  intro σ
  have hσ : σ = ((t52_freeEquiv Λ τ).arrowCongr (Equiv.refl (Fin q)) σ) ∘ t52_freeEquiv Λ τ := by
    funext v
    simp only [Function.comp_apply, Equiv.arrowCongr_apply, Equiv.coe_refl, Equiv.symm_apply_apply,
        id_eq]
  have hprod : (∏ v : (t52_tau Λ τ).FreeVertex, lam v.1 (σ v)) =
      ∏ u : {v // v ∉ Λ}, lam u.1 (((t52_freeEquiv Λ τ).arrowCongr (Equiv.refl (Fin q)) σ) u) := by
    refine Fintype.prod_equiv (t52_freeEquiv Λ τ) _ _ ?_
    intro v
    simp only [t52_freeEquiv_val, Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply,
        Equiv.symm_apply_apply, id_eq]
  have h1 := t52_freeProper_iff G Λ τ ((t52_freeEquiv Λ τ).arrowCongr (Equiv.refl (Fin q)) σ)
  rw [← hσ] at h1
  have hc := h1.trans (ZeroFreeness.LeeYang.hardAdmissible_toPinningData_iff (t52_tau Λ τ) G σ)
  by_cases h : FreeProper G Λ τ ((t52_freeEquiv Λ τ).arrowCongr (Equiv.refl (Fin q)) σ)
  · rw [if_pos h, if_pos (hc.1 h), hprod]
  · rw [if_neg h, if_neg (fun h' => h (hc.2 h'))]

theorem t52_fieldPinned_eq (G : SimpleGraph V) (Λ : Set V) (τ : V → Fin q)
    (lam : V → Fin q → ℂ) :
    fieldPinned G Λ τ lam =
      ZeroFreeness.LeeYang.fullFieldPartition (t52_tau Λ τ) G lam := by
  have key : ∀ σ : V → Fin q,
      σ ∈ Finset.univ.filter (fun σ : V → Fin q => ∀ v ∈ Λ, σ v = τ v) ↔
        (t52_tau Λ τ).Extends σ := by
    intro σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, PottsCI.PartialColouring.Extends]
    constructor
    · intro h v hv
      exact (h v ((t52_mem_domain Λ τ v).1 hv)).trans (t52_colour Λ τ ⟨v, hv⟩).symm
    · intro h v hv
      exact (h v ((t52_mem_domain Λ τ v).2 hv)).trans (t52_colour Λ τ _)
  rw [ZeroFreeness.LeeYang.fullFieldPartition_eq_proper_extensions]
  unfold fieldPinned
  have h := Finset.sum_subtype (F := inferInstance) _ key
    (fun σ => if (∀ u v, G.Adj u v → σ u ≠ σ v) then ∏ v, lam v (σ v) else 0)
  rw [Finset.sum_filter] at h
  rw [Finset.sum_filter]
  refine Eq.trans ?_ (h.trans ?_)
  · refine Finset.sum_congr rfl (fun σ _ => ?_)
    by_cases h1 : ∀ v ∈ Λ, σ v = τ v <;> by_cases h2 : ∀ u v, G.Adj u v → σ u ≠ σ v
    · rw [if_pos ⟨h2, h1⟩, if_pos h1, if_pos h2]
    · rw [if_neg (fun h => h2 h.1), if_pos h1, if_neg h2]
    · rw [if_neg (fun h => h1 h.2), if_neg h1]
    · rw [if_neg (fun h => h1 h.2), if_neg h1]
  · exact Finset.sum_congr rfl (fun σ _ => by split_ifs <;> rfl)

theorem t52_properPinning (G : SimpleGraph V) (Λ : Set V) (τ : V → Fin q)
    (h : pinnedMono G Λ τ = 0) : ZeroFreeness.LeeYang.ProperPinning (t52_tau Λ τ) G := by
  rw [ZeroFreeness.LeeYang.properPinning_iff]
  intro u v huv heq
  unfold pinnedMono at h
  rw [Set.ncard_eq_zero (Set.toFinite _)] at h
  have hmem : s(u.1, v.1) ∈ {e : Sym2 V | e ∈ G.edgeSet ∧ (∀ w ∈ e, w ∈ Λ) ∧ (e.map τ).IsDiag} := by
    refine ⟨huv, ?_, ?_⟩
    · intro w hw
      rcases Sym2.mem_iff.1 hw with rfl | rfl
      · exact (t52_mem_domain Λ τ _).1 u.2
      · exact (t52_mem_domain Λ τ _).1 v.2
    · rw [Sym2.map_mk, Sym2.mk_isDiag_iff]
      exact heq
  rw [h] at hmem
  exact hmem

omit [Fintype V] in

theorem t52_degree_le {G : SimpleGraph V} {Δ : ℕ} (h : MaxDegLE G Δ) (v : V)
    {inst : Fintype (G.neighborSet v)} : @SimpleGraph.degree V G v inst ≤ Δ := by
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  exact h v

theorem t52_clauses {G : SimpleGraph V} {θ : ℝ} (hθ1 : θ ≤ 1 / 2)
    (h : ∀ (tau : PottsCI.PartialColouring V (Fin q)) (ℓ : V → Fin q → ℂ),
      (∀ (v : tau.FreeVertex) c, ‖ℓ v.val c - 1‖ < θ) →
      ZeroFreeness.LeeYang.normalizedFieldPartition tau G ℓ ≠ 0 ∧
        ((∀ v : tau.domain, ℓ v.val (tau.colour v) ≠ 0) →
          (ZeroFreeness.LeeYang.fullFieldPartition tau G ℓ ≠ 0 ↔
            ZeroFreeness.LeeYang.ProperPinning tau G)))
    (Λ : Set V) (τ : V → Fin q) (lam : V → Fin q → ℂ) :
      ((∀ u, u ∉ Λ → ∀ c, ‖lam u c - 1‖ < θ) → fieldNormPinned G Λ τ lam ≠ 0) ∧
      (pinnedMono G Λ τ = 0 → (∀ u, u ∉ Λ → ∀ c, ‖lam u c - 1‖ < θ) →
        (∀ v ∈ Λ, lam v (τ v) ≠ 0) → fieldPinned G Λ τ lam ≠ 0) ∧
      (pinnedMono G Λ τ = 0 → (∀ u c, ‖lam u c - 1‖ < θ) → fieldPinned G Λ τ lam ≠ 0) := by
  have hfree : (∀ u, u ∉ Λ → ∀ c, ‖lam u c - 1‖ < θ) →
      ∀ (v : (t52_tau Λ τ).FreeVertex) c, ‖lam v.val c - 1‖ < θ :=
    fun hl v c => hl v.1 (t52_freeEquiv Λ τ v).2 c
  have hclause2 : pinnedMono G Λ τ = 0 → (∀ u, u ∉ Λ → ∀ c, ‖lam u c - 1‖ < θ) →
      (∀ v ∈ Λ, lam v (τ v) ≠ 0) → fieldPinned G Λ τ lam ≠ 0 := by
    intro hm hl hp
    rw [t52_fieldPinned_eq]
    refine ((h (t52_tau Λ τ) lam (hfree hl)).2 (fun v => ?_)).2 (t52_properPinning G Λ τ hm)
    rw [t52_colour]
    exact hp v.1 ((t52_mem_domain Λ τ v.1).1 v.2)
  refine ⟨fun hl => ?_, hclause2, fun hm hl => ?_⟩
  · rw [t52_fieldNormPinned_eq]
    exact (h (t52_tau Λ τ) lam (hfree hl)).1
  · refine hclause2 hm (fun u _ c => hl u c) (fun v _ => ?_)
    intro hz
    have hh := hl v (τ v)
    rw [hz] at hh
    norm_num at hh
    linarith

theorem t52_of_uniform {Δ : ℕ} {θ : ℝ} (hθ1 : θ ≤ 1 / 2)
    (h : ZeroFreeness.LeeYang.UniformVertexFieldZeroFree.{0, 0} (Fin q) Δ θ) :
    PolydiscZeroFree q (fun {V} [Fintype V] (G : SimpleGraph V) => MaxDegLE G Δ) θ := by
  intro V _ G hG Λ τ lam
  refine t52_clauses hθ1 (fun tau ℓ hℓ => ?_) Λ τ lam
  exact h G (fun v => t52_degree_le hG v) tau ℓ (fun v c => (hℓ v c).le)

end t52_bridge

end

end PottsCIZeroFree.Supplement

namespace PottsCIZeroFree.Supplement

open PottsCIZeroFree

theorem t52_polydisc_strict_vigoda (q Δ : ℕ) (hΔ : 2 ≤ Δ) (hq : (11 / 6 : ℝ) * Δ < q) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 / 2 ∧
      PolydiscZeroFree q (fun {V} [Fintype V] (G : SimpleGraph V) => MaxDegLE G Δ) θ := by
  have hs : (11 / 6 : ℝ) * Δ < Fintype.card (Fin q) := by rw [Fintype.card_fin]; exact hq
  have hcolours : Δ + 1 ≤ Fintype.card (Fin q) := by
    rw [Fintype.card_fin]
    have h0 : (0 : ℝ) ≤ Δ := Nat.cast_nonneg _
    have hr : (Δ : ℝ) < q := by linarith
    have hn : Δ < q := by exact_mod_cast hr
    omega
  have hq1 : 1 ≤ q := by rw [Fintype.card_fin] at hcolours; omega
  have : Nonempty (Fin q) := ⟨⟨0, hq1⟩⟩
  obtain ⟨θ, hθ, hθ1, h⟩ := ZeroFreeness.LeeYang.all_vertex_field_transfer.{0, 0} (Fin q) Δ
    hcolours (2 / ZeroFreeness.ciGap (Fintype.card (Fin q)) Δ) (by
      intro O _ I hdI a b
      exact ZeroFreeness.Potts.option_root_strict_uniform_ci I hΔ hdI hs a b _
        (by norm_num [PottsCI.PinningData.hardParameter]))
  exact ⟨θ, hθ, hθ1, t52_of_uniform hθ1 h⟩

end PottsCIZeroFree.Supplement

open PottsCIZeroFree PottsCIZeroFree.Supplement in
theorem solution (q Δ : ℕ) (hΔ : 2 ≤ Δ) (hq : (11 / 6 : ℝ) * Δ < q) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 / 2 ∧
      PolydiscZeroFree q (fun {V} [Fintype V] (G : SimpleGraph V) => MaxDegLE G Δ) θ :=
  PottsCIZeroFree.Supplement.t52_polydisc_strict_vigoda q Δ hΔ hq
