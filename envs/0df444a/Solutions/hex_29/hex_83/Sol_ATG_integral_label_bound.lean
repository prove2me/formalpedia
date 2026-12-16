-- Prove2me | solution 1 for ATG.integral_label_bound
-- status  : ACCEPTED   (prove)
-- author  : @wdaochen
-- created : 2026-12-16T01:11:50.406408+00:00
-- url     : https://prove2.me/submissions/0536cb5d-dbe5-48a1-9028-08a0622eedf8

import Mathlib
import Definitions.hex_a2.hex_4b.Def_OAIQ843VT013
import Theorems.hex_f4.hex_85.Thm_ATG_modular_wire_obstruction

/- 
Adapted from OpenAI, openai/math, Lean sources in
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Transcendence
Licensed under the Apache License, Version 2.0.

This version combines the referenced Lean modules and ports them to Lean 4.33.1.
It adjusts import scopes, lemma names, simplification and proof elaboration, and
assembles the component theorems for the application to stabilizer rank. The
original module names appear in the source at the corresponding boundaries.
-/

set_option maxHeartbeats 1200000

-- OAI.NumberTheory.Transcendence.Tensor.Robust.Table
section
/-!
# Two-error bookkeeping: tables with split budgets

A table giving an exact tensor expansion carries two filtrations,
on rows and columns respectively:

* The row sums can have a small archimedean norm (we do **not**
  need this entry-by-entry in the row).
* Every entry can have a divisibility guarantee.

In powers we first discard rows of large archimedean exponent (small
in the whole row), then entries of large divisibility exponent. To
make this useful we want all the remaining entries cheap, which is
most cleanly maintained using a price bound affine in the two exponents.

`Table.discount` turns such estimates for a single block into a
`BlockDiscount`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Robust

variable {ι : Type}

/-! ## Divisibility with signed exponents -/

namespace DivBy

variable {z w : ℂ} {d e : ℤ}

theorem zero (d : ℤ) : DivBy 0 d :=
  ⟨0, by simp⟩

theorem one : DivBy 1 0 :=
  ⟨1, by simp⟩

theorem neg (hz : DivBy z d) : DivBy (-z) d := by
  obtain ⟨c, rfl⟩ := hz
  exact ⟨-c, by rw [Int.cast_neg, mul_neg]⟩

theorem add (hz : DivBy z d) (hw : DivBy w d) : DivBy (z + w) d := by
  obtain ⟨b, rfl⟩ := hz
  obtain ⟨c, rfl⟩ := hw
  exact ⟨b + c, by rw [Int.cast_add, mul_add]⟩

theorem mul (hz : DivBy z d) (hw : DivBy w e) : DivBy (z * w) (d + e) := by
  obtain ⟨b, rfl⟩ := hz
  obtain ⟨c, rfl⟩ := hw
  exact ⟨b * c, by rw [zpow_add₀ (by norm_num : (2 : ℂ) ≠ 0), Int.cast_mul]; ring⟩

theorem mono (hz : DivBy z d) (he : e ≤ d) : DivBy z e := by
  let n := (d - e).toNat
  have ed : d = e + n := by
    rw [Int.toNat_of_nonneg (sub_nonneg.mpr he), add_sub_cancel]
  obtain ⟨c, rfl⟩ := hz
  refine ⟨2 ^ n * c, ?_⟩
  rw [ed, zpow_add₀ (by norm_num : (2 : ℂ) ≠ 0), zpow_natCast, mul_assoc]
  simp

theorem sum {s : Finset ι} {f : ι → ℂ} (hf : ∀ i ∈ s, DivBy (f i) d) :
    DivBy (∑ i ∈ s, f i) d := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero d
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact add (hf i (Finset.mem_insert_self ..))
      (ih fun _ hj => hf _ (Finset.mem_insert_of_mem hj))

theorem prod {s : Finset ι} {f : ι → ℂ} {g : ι → ℤ}
    (hf : ∀ i ∈ s, DivBy (f i) (g i)) :
    DivBy (∏ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty]; exact one
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact mul (hf i (Finset.mem_insert_self ..))
      (ih fun _ hj => hf _ (Finset.mem_insert_of_mem hj))

end DivBy

/-! ## Table powers -/

namespace Table

variable {I J X K : Type}

theorem Divisible.power {T : Table I J X} (h : T.Divisible)
    (K : Type) [Fintype K] : (T.power K).Divisible :=
  fun _ _ _ => DivBy.prod fun _ _ => h _ _ _

section
variable [Fintype K] [DecidableEq K] [Fintype J]

theorem power_row (T : Table I J X) (i : K → I) (x : K → X) :
    (T.power K).row i x = ∏ k, T.row (i k) (x k) :=
  (Fintype.prod_sum fun k j => T.z (i k) j (x k)).symm

theorem power_total [Fintype I] (T : Table I J X) (x : K → X) :
    (T.power K).total x = ∏ k, T.total (x k) := by
  simp_rw [total, power_row]
  exact (Fintype.prod_sum fun k i => T.row i (x k)).symm

theorem Arch.power {T : Table I J X} (h : T.Arch) :
    (T.power K).Arch := by
  intro i x
  rw [power_row, norm_prod]
  simp only [Table.power, ← Finset.sum_neg_distrib,
    Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun _ _ => h _ _

end

variable [Fintype I] [Fintype J]

/-- Two-stage trimming. Keep the rectangle of rows with exponent at
most precision + row-count budget, columns with exponent at most
precision. -/
theorem trim (T : Table I J X) (hA : T.Arch) (hD : T.Divisible)
    (p : ℕ) (b : ℝ) (hb : (Fintype.card I : ℝ) ≤ (2 : ℝ) ^ b) :
    ∃ s : Finset (I × J), (∀ t ∈ s, T.a t.1 ≤ (p : ℝ) + b ∧ T.d t.2 ≤ p) ∧
      ∀ x, ∃ c : ℤ,
        ‖T.total x - (∑ t ∈ s, T.z t.1 t.2 x) - (2 : ℂ) ^ p * c‖ ≤
          ((2 : ℝ) ^ p)⁻¹ := by
  classical
  let R := Finset.univ.filter fun i => T.a i ≤ (p : ℝ) + b
  let C := Finset.univ.filter fun j => T.d j ≤ p
  refine ⟨R ×ˢ C, ?_, ?_⟩
  · simp [R, C]
  intro x
  have hdiv : DivBy (∑ i ∈ R, ∑ j ∈ Cᶜ, T.z i j x) p := by
    apply DivBy.sum
    intro i _
    apply DivBy.sum
    intro j hj
    exact (hD i j x).mono (le_of_lt (by simpa [C] using hj))
  obtain ⟨c, hc⟩ := hdiv
  rw [zpow_natCast] at hc
  refine ⟨c, ?_⟩
  -- Subtracting the rectangle and the expensive columns
  -- leaves precisely the rows with high archimedean exponent.
  rw [← hc, Finset.sum_product, sub_sub, ← Finset.sum_add_distrib]
  simp_rw [Finset.sum_add_sum_compl]
  change ‖(∑ i, T.row i x) - ∑ i ∈ R, T.row i x‖ ≤ _
  rw [← Finset.sum_compl_add_sum R, add_sub_cancel_right]
  let r := (2 : ℝ) ^ (-((p : ℝ) + b))
  have hr : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
  calc
    _ ≤ ∑ i ∈ Rᶜ, ‖T.row i x‖ := norm_sum_le _ _
    _ ≤ Rᶜ.card • r := by
      apply Finset.sum_le_card_nsmul
      intro i hi
      apply (hA i x).trans
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      exact neg_le_neg (le_of_lt (by simpa [R] using hi))
    _ ≤ (2 : ℝ) ^ b * r := by
      rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right (le_trans ?_ hb) hr
      exact_mod_cast Finset.card_le_univ _
    _ = _ := by
      dsimp [r]
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        show b + (-((p : ℝ) + b)) = -(p : ℝ) by ring,
        Real.rpow_neg (by norm_num), Real.rpow_natCast]

end Table

namespace Table

variable {I J X : Type}

theorem price_sum {K : Type} [Fintype K] (T : Table I J X)
    (c α β : ℝ) (i : K → I) (j : K → J) :
    ∑ k, T.price c α β (i k) (j k) =
      (T.power K).price (Fintype.card K * c) α β i j := by
  simp [price, Finset.sum_add_distrib, ← Finset.mul_sum, power]

variable [Fintype I] [Fintype J]

private theorem card_rows_power [Nonempty J] (r : ℝ)
    (hc : (Fintype.card (I × J) : ℝ) ≤ (2 : ℝ) ^ r) (n : ℕ) :
    (Fintype.card (Fin n → I) : ℝ) ≤ (2 : ℝ) ^ (r * n) := by
  have hI : Fintype.card I ≤ Fintype.card (I × J) := by
    obtain ⟨j⟩ := (inferInstance : Nonempty J)
    exact Fintype.card_le_of_injective (fun i => (i, j)) (fun _ _ => congrArg Prod.fst)
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
    Real.rpow_mul_natCast (by norm_num)]
  exact pow_le_pow_left₀ (by positivity) ((Nat.cast_le.mpr hI).trans hc) n

variable {H : Type} [Fintype H] [Nonempty H]
variable [Nonempty I] [Nonempty J]

/-- Sufficient estimates to turn a table expansion into
a block discount. The price inequality is tested just once,
by substituting precision (and row entropy) as exponents. -/
theorem discount {W : Wires Plane} {δ η c α β : ℝ} {p : ℕ}
    (T : Table I J (H → W.Index))
    (htotal : ∀ x, T.total x = ∏ h, W.tensor ℂ (x h))
    (hA : T.Arch) (hD : T.Divisible)
    (hprice : T.Priced (Layout.pi fun _ => W.layout) c α β)
    (hcard : (Fintype.card (I × J) : ℝ) ≤ (2 : ℝ) ^ (η * Fintype.card H))
    (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hbudget : c + (α * (p + η) + β * p) * Fintype.card H ≤
      (W.cost - δ) * Fintype.card H) :
    Nonempty (BlockDiscount W δ p η) := by
  refine ⟨{
    H := H
    I := I × J
    card_le := hcard
    z := fun t => T.z t.1 t.2
    price := fun t => T.price c α β t.1 t.2
    tp := fun t => hprice t.1 t.2
    expansion := ?_
  }⟩
  intro k
  let N := Fintype.card H
  let P := T.power (Fin k)
  obtain ⟨s, hs, hx⟩ := P.trim hA.power (hD.power _)
    (p * k * N) (η * N * k) (card_rows_power _ hcard k)
  -- Zip row-column pairs into the alphabet I × J.
  let e := (Equiv.arrowProdEquivProdArrow (Fin k) (fun _ => I) (fun _ => J)).symm
  refine ⟨s.map e.toEmbedding, ?_, ?_⟩
  · intro f hf
    obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp hf
    change ∑ l, T.price c α β (t.1 l) (t.2 l) ≤ (W.cost - δ) * k * N
    rw [price_sum, Fintype.card_fin]
    obtain ⟨ha, hd⟩ := hs t ht
    have hd' : (P.d t.2 : ℝ) ≤ (p : ℝ) * k * N := by exact_mod_cast hd
    rw [Nat.cast_mul, Nat.cast_mul] at ha
    calc
      _ ≤ (k : ℝ) * c + α * ((p : ℝ) * k * N + η * N * k) + β * ((p : ℝ) * k * N) :=
        add_le_add
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left ha hα))
          (mul_le_mul_of_nonneg_left hd' hβ)
      _ = (k : ℝ) * (c + (α * (p + η) + β * p) * N) := by ring
      _ ≤ (k : ℝ) * ((W.cost - δ) * N) :=
        mul_le_mul_of_nonneg_left hbudget (by positivity)
      _ = _ := by ring
  · intro x
    have ex : P.total x = ∏ i, ∏ h, W.tensor ℂ (x i h) := by
      rw [power_total]
      simp_rw [htotal]
    obtain ⟨d, hd⟩ := hx x
    refine ⟨d, ?_⟩
    rw [← ex, Finset.sum_map]
    exact hd

end Table
end OAI.NumberTheory.Transcendence.Tensor.Robust

end
end
end

-- OAI.NumberTheory.Transcendence.Tensor.Robust.Spec
section
/-!
# Robust label-price obstruction

Shared tensor input for arithmetic transfer in the six papers.
This interface is a qualitative (asymptotic) version of the
modular-approximation bound for shared labels (Theorem 6.4 of
the robust Euclidean paper), for the labels we need (wires and
triples), with an ℓ¹ hypothesis.

`TP` is our upper-bound predicate. We prove directly that
asymptotic discounts as below are impossible, without having to
choose one universal price function.
-/

section

namespace OAI.NumberTheory.Transcendence.Tensor

namespace IsTarget

variable {X : Type} {L : Layout Plane X} {Y : X → ℂ} {w : ℝ}

theorem pow (h : IsTarget L Y w) (n : ℕ) :
    IsTarget (L.pow n) (tpow Y n) (w * n) := by
  simpa [mul_comm] using IsTarget.pi fun _ : Fin n => h

theorem finite (h : IsTarget L Y w) : Finite X := by
  induction h with
  | wire => infer_instance
  | triple => infer_instance
  | prod => infer_instance
  | pi => infer_instance
  | reindex _ e => exact Finite.of_equiv _ e.symm

theorem zero_or_one (h : IsTarget L Y w) (x : X) : Y x = 0 ∨ Y x = 1 := by
  induction h with
  | wire => unfold Tensor.wire; split <;> simp
  | triple => unfold Tensor.triple; split <;> simp
  | prod _ _ iT iU =>
    rw [tmul_apply]
    rcases iT x.1 with e | e
    · exact .inl (by rw [e, zero_mul])
    rw [e, one_mul]
    exact iU _
  | @pi I _ A _ T _ _ ih =>
    rw [tpi_apply]
    by_cases he : ∃ i, T i (x i) = 0
    · obtain ⟨i, hi⟩ := he
      exact .inl (Finset.prod_eq_zero (Finset.mem_univ i) hi)
    · exact .inr (Finset.prod_eq_one fun i _ =>
        (ih i (x i)).resolve_left fun hi => he ⟨i, hi⟩)
  | reindex _ e _ hU ih => rw [hU]; exact ih (e _)

end IsTarget

theorem Wires.isTarget (W : Wires Plane) : IsTarget W.layout (W.tensor ℂ) W.cost :=
  .pi fun _ => .wire ..

end OAI.NumberTheory.Transcendence.Tensor

end
end

-- OAI.NumberTheory.Transcendence.Tensor.Robust.AmplifierSpec
section
/-!
# Geometric amplifier: interface

We will amplify a fixed discount, including its two error exponents,
by packing many small copies of a target in the plane and extracting
macroscopic wires with negligible relative losses.

This file is the exact interface between geometry and the two-error
bookkeeping algebra. The geometry can operate solely with zero-one
relations and diagonal-support conditions.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Robust

open Classical

variable {X Z : Type}

theorem ind_of_true {P : Prop} (h : P) : ind P = 1 := by simp [h]

theorem ind_of_false {P : Prop} (h : ¬P) : ind P = 0 := by simp [h]

theorem ind_and (P Q : Prop) : ind (P ∧ Q) = ind P * ind Q := by
  by_cases h : P <;> simp [h]

theorem ind_forall {I : Type} [Fintype I] (P : I → Prop) :
    ind (∀ i, P i) = ∏ i, ind (P i) := by
  by_cases h : ∀ i, P i
  · rw [ind_of_true h]
    exact (Finset.prod_eq_one fun i _ => ind_of_true (h i)).symm
  · rw [ind_of_false h]
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (ind_of_false hi)).symm

theorem ind_exists [Fintype X] {P : X → Prop}
    (hu : ∀ x y, P x → P y → x = y) :
    ind (∃ x, P x) = ∑ x, ind (P x) := by
  by_cases h : ∃ x, P x
  · rw [ind_of_true h]
    obtain ⟨x, hx⟩ := h
    rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ _)]
    · exact (ind_of_true hx).symm
    · exact fun y _ hne => ind_of_false fun hy => hne (hu _ _ hy hx)
  · rw [ind_of_false h]
    exact (Finset.sum_eq_zero fun x _ => ind_of_false (not_exists.mp h x)).symm

end OAI.NumberTheory.Transcendence.Tensor.Robust

end
end
end

-- OAI.NumberTheory.Transcendence.Tensor.Robust.TablePush
section
/-!
# Pushing tables through routing kernels

The delicate point is control of the archimedean error.
Before routing, we ask that each row sum satisfy a stronger,
ℓ¹-like bound. The index can be grouped in fibers of confusable
inputs, with a norm majorant for each fiber; then the ℓ¹ cost is
only charged over fibers. This hypothesis is preserved in powers,
and suffices for a pointwise bound after routing.

We also construct the small input table for the robust price proof
and verify these estimates (except for price, treated separately).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Robust.Table

variable {I J X Z : Type}

section

variable [Fintype J] {T : Table I J X} {r : X → X → Prop}

end

section

variable [Fintype X]

variable {T : Table I J X}

theorem Divisible.push (h : T.Divisible) (ok : X × Z → Prop) :
    (T.push ok).Divisible := by
  intro i j y
  apply DivBy.sum
  intro x _
  by_cases e : ok (x, y)
  · rw [ind_of_true e, mul_one]
    exact h i j x
  · rw [ind_of_false e, mul_zero]
    exact DivBy.zero _

variable [Fintype J]

theorem push_row (T : Table I J X) (ok : X × Z → Prop) (i : I) (y : Z) :
    (T.push ok).row i y = ∑ x, T.row i x * ind (ok (x, y)) := by
  simp only [row, push, Finset.sum_mul]
  rw [Finset.sum_comm]

theorem push_total [Fintype I] (T : Table I J X) (ok : X × Z → Prop) (y : Z) :
    (T.push ok).total y = ∑ x, T.total x * ind (ok (x, y)) := by
  simp only [total, push_row, Finset.sum_mul]
  rw [Finset.sum_comm]

variable {L : Layout Plane X} {P : X → Prop} {r : X → X → Prop}
  {M : Layout Plane Z} {Q : Z → Prop} {c : ℝ} {ok : X × Z → Prop}

theorem push_total_route [Fintype I]
    (hT : ∀ x, T.total x = ind (P x))
    (hk : IsRoute L P r M Q c ok) (hr : ∀ x y, P x → P y → r x y)
    (z : Z) :
    (T.push ok).total z = ind (Q z) := by
  rw [push_total, hk.support z, ind_exists]
  · simp_rw [ind_and, hT]
  · exact fun _ _ hx hy => hk.sep z hx.2 hy.2 (hr _ _ hx.1 hy.1)

end

/-! ## The input table

Suppose the zero-one tensor `Y` differs from `Z + D` by ℓ¹ norm
at most `2 ^ (-n)`. We split `Y` using the displayed table:

| row | 0 | 1 | 2 |
|---|---|---|---|
| unmarked | 0 | Z | D |
| marked | Y | -Z | -D |

The marked row sum is very small. For the unmarked row we exploit
that it is very close to the ideal support.
-/

section

variable (Y Z D : X → ℂ) (n : ℕ) (b d : ℤ)

theorem splitTable_marked (x : X) :
    (splitTable Y Z D n b d).row true x = Y x - Z x - D x := by
  rw [row, Fintype.sum_option, Fintype.sum_bool]
  change Y x + (-D x + -Z x) = _
  ring

theorem splitTable_unmarked (x : X) :
    (splitTable Y Z D n b d).row false x = Y x - (Y x - Z x - D x) := by
  rw [row, Fintype.sum_option, Fintype.sum_bool]
  change 0 + (D x + Z x) = _
  ring

theorem splitTable_total (x : X) :
    (splitTable Y Z D n b d).total x = Y x := by
  rw [total, Fintype.sum_bool, splitTable_marked, splitTable_unmarked]
  ring

theorem splitTable_divisible (hY : ∀ x, Y x = 0 ∨ Y x = 1)
    (hZ : ∀ x, DivBy (Z x) b) (hD : ∀ x, DivBy (D x) d) :
    (splitTable Y Z D n b d).Divisible := by
  rintro (_ | _) (_ | (_ | _)) x
  · exact DivBy.zero _
  · exact hZ _
  · exact hD _
  · change DivBy (Y x) 0
    rcases hY x with e | e
    · rw [e]; exact DivBy.zero _
    · rw [e]; exact DivBy.one
  · exact (hZ x).neg
  · exact (hD x).neg

end

end OAI.NumberTheory.Transcendence.Tensor.Robust.Table

end
end
end

-- OAI.NumberTheory.Transcendence.Tensor.Price.Basic
section
/-! # Basic tensor price calculus

No obstruction assumptions are required. Even the distances can be
arbitrary for many of the upper bounds (we then use just `[Dist S]`).

For network upper bounds one useful pattern is:

* enlarge the layout with pairs of wire indices as needed
  (`.prod (Layout.wire a b X)`, etc.);
* establish TP there using local factors (`Layout.At.tp`), local reindexing
  (`TP.pull`) and multiplication (`TP.mul`);
* contract, paying for the wires (`TP.trace`, `TP.send`);
* or sum out variables for free (`TP.contract`).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor

variable {S S' X Y Z : Type}

/-! ## Size -/

/-! ## Wires -/

namespace Wires

theorem layout_map (W : Wires S) (f : S → S') :
    (W.map f).layout = W.layout.map f := by
  simp [map,layout,Layout.wire]

theorem cost_map_le [Dist S] [Dist S'] (W : Wires S) (f : S → S') {c : ℝ}
    (hf : ∀ s t, dist (f s) (f t) ≤ c * dist s t) :
    (W.map f).cost ≤ c * W.cost := by
  simp only [map,cost,Finset.mul_sum, ← mul_assoc]
  exact Finset.sum_le_sum fun _ _ =>
    mul_le_mul_of_nonneg_right (hf _ _) (bits_nonneg _)

end Wires

variable [Dist S] {L : Layout S X} {M : Layout S Y}
variable {T T' : X → ℂ} {U : Y → ℂ} {p q r d : ℝ}

/-! ## Exact supply -/

theorem Supply.map [Dist S'] (h : Supply L T p) (f : S → S') {c : ℝ}
    (hc : 0 ≤ c) (hf : ∀ s t, dist (f s) (f t) ≤ c * dist s t) :
    Supply (L.map f) T (c * p) := by
  obtain ⟨W,hw,e⟩ := h
  refine ⟨W.map f, (W.cost_map_le f hf).trans (mul_le_mul_of_nonneg_left hw hc), ?_⟩
  rw [W.layout_map f]
  exact e.map f

/-! ## Short sums -/

namespace ShortSupply

theorem map [Dist S'] (h : ShortSupply L T p r) (f : S → S') {c : ℝ}
    (hc : 0 ≤ c) (hf : ∀ s t, dist (f s) (f t) ≤ c * dist s t) :
    ShortSupply (L.map f) T (c * p) r := by
  obtain ⟨I,inst,W,hI,hw,e⟩ := h
  exact ⟨I,inst,W,hI,fun i => (hw i).map f hc hf,e⟩

end ShortSupply

/-! ## Tensor price upper bounds -/

namespace TP

theorem map [Dist S'] (h : TP L T p) (f : S → S') {c : ℝ}
    (hc : 0 ≤ c) (hf : ∀ s t, dist (f s) (f t) ≤ c * dist s t) :
    TP (L.map f) T (c * p) := by
  intro ε hε
  let δ := ε / (c+1)
  have hδ : 0 < δ := by unfold δ; positivity
  have he : c * δ + δ = ε := by unfold δ; field_simp
  filter_upwards [h δ hδ] with n hn
  replace hn := hn.map f hc hf
  rw [Layout.pow, Layout.map_pi, ← mul_assoc, mul_add] at hn
  exact hn.mono (by gcongr; linarith) (by gcongr; linarith [mul_nonneg hc hδ.le])

end TP

namespace Width

variable {A B : Set S}

end Width

end OAI.NumberTheory.Transcendence.Tensor

end
end
end

-- OAI.NumberTheory.Transcendence.Tensor.Robust.Routes
section
/-!
# Building routes

We price zero-one relations under conjunction, unique quantification
and local pullback. We also provide product and reindexing rules
for routes. Finally, we have a general way of proving the routing
uniqueness conditions by working with differences.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Robust

variable {X Z X' Z' : Type}
variable {L : Layout Plane X} {L' : Layout Plane X'}
  {M : Layout Plane Z} {M' : Layout Plane Z'}
variable {P : X → Prop} {P' : X' → Prop} {r : X → X → Prop} {r' : X' → X' → Prop}
variable {Q : Z → Prop} {Q' : Z' → Prop} {c c' : ℝ}

namespace Pays

theorem tp (h : Pays L P c) : TP L (fun x => ind (P x)) c := h

theorem mono (h : Pays L P c) (hc : c ≤ c') : Pays L P c' :=
  h.tp.mono hc

variable [Finite X]

theorem both {Q : X → Prop} (h : Pays L P c) (k : Pays L Q c') :
    Pays L (fun x => P x ∧ Q x) (c + c') :=
  (h.tp.mul k.tp).congr fun _ => (ind_and ..).symm

theorem all {I : Type} [Fintype I] {P : I → X → Prop} {c : I → ℝ}
    (h : ∀ i, Pays L (P i) (c i)) :
    Pays L (fun x => ∀ i, P i x) (∑ i, c i) :=
  (TP.prod fun i _ => (h i).tp).congr fun _ => (ind_forall _).symm

theorem both_zero {Q : X → Prop} (h : Pays L P 0) (k : Pays L Q 0) :
    Pays L (fun x => P x ∧ Q x) 0 := by
  simpa using h.both k

theorem all_zero {I : Type} [Finite I] {P : I → X → Prop}
    (h : ∀ i, Pays L (P i) 0) :
    Pays L (fun x => ∀ i, P i x) 0 := by
  let := Fintype.ofFinite I
  simpa using all h

theorem pull (h : Pays L P c) {f : X' → X} (hf : L'.Local L f) :
    Pays L' (fun x => P (f x)) c :=
  h.tp.pull hf

theorem site (s : Plane) (h : L.At s P) : Pays L P 0 :=
  (h.then_apply ind).tp

omit [Finite X] in
theorem eq {A : Type} [Finite A] {f g : X → A} {s t : Plane}
    (hf : L.At s f) (hg : L.At t g) :
    Pays L (fun x => f x = g x) (dist s t * bits A) :=
  (tp_wire s t A).pull (hf.local_atom.prod hg.local_atom)

theorem projected [Finite Z] {P : X × Z → Prop}
    (h : Pays (L.prod M) P c)
    (hu : ∀ x z z', P (x, z) → P (x, z') → z = z') :
    Pays L (fun x => ∃ z, P (x, z)) c := by
  let := Fintype.ofFinite Z
  exact h.tp.contract.congr fun x => (ind_exists (hu x)).symm

end Pays

namespace CanRoute

theorem mono (h : CanRoute L P r M Q c) (hc : c ≤ c') :
    CanRoute L P r M Q c' := by
  obtain ⟨ok, hk⟩ := h
  exact ⟨ok, { hk with tp := hk.tp.mono hc }⟩

/-- Parallel composition. -/
theorem pi {I : Type} [Fintype I] {X Z : I → Type}
    [∀ i, Finite (X i)] [∀ i, Finite (Z i)]
    {L : ∀ i, Layout Plane (X i)} {M : ∀ i, Layout Plane (Z i)}
    {P : ∀ i, X i → Prop} {r : ∀ i, X i → X i → Prop} {Q : ∀ i, Z i → Prop}
    {c : I → ℝ}
    (h : ∀ i, CanRoute (L i) (P i) (r i) (M i) (Q i) (c i)) :
    CanRoute (Layout.pi L)
      (fun x => ∀ i, P i (x i)) (fun x y => ∀ i, r i (x i) (y i))
      (Layout.pi M) (fun z => ∀ i, Q i (z i)) (∑ i, c i) := by
  choose ok hk using h
  refine ⟨fun p => ∀ i, ok i (p.1 i, p.2 i), ?_, ?_, ?_⟩
  · apply Pays.tp
    apply Pays.all
    intro i
    exact (hk i).tp.pull fun _ _ _ hp => ⟨hp.1 i, hp.2 i⟩
  · intro z
    constructor
    · intro hz
      choose x hx hzx using fun i => (hk i).support _ |>.mp (hz i)
      exact ⟨x, hx, hzx⟩
    · rintro ⟨x, hx, hzx⟩ i
      exact ((hk i).support _).mpr ⟨x i, hx i, hzx i⟩
  · intro z x x' hx hx' hxx'
    exact funext fun i => (hk i).sep (z i) (hx i) (hx' i) (hxx' i)

/-- With equivalence on the input side. -/
theorem reindex [Finite X] [Finite Z] (h : CanRoute L P r M Q c)
    (e : X' ≃ X) (g : Z' → Z)
    (hL : L'.Local L e) (hM : M'.Local M g)
    (hP : ∀ x, P' x ↔ P (e x))
    (hr : ∀ x y, r' x y → r (e x) (e y)) (hQ : ∀ z, Q' z ↔ Q (g z)) :
    CanRoute L' P' r' M' Q' c :=
  h.pull e g e.injective hL hM hP (fun x _ => e.surjective x) hr hQ

variable {A : Type} {N : Layout Plane A}

/-- A routing protocol via an additive system of constraints.

Think of `X` as observations of input legs, `Z` the output legs,
`A` all auxiliary legs. On ideal inputs this system must realize
the desired output relation. Further require the homogeneous
problem (ideal input, zero output) to have trivial kernel.
-/
theorem additive [Finite X] [Finite Z] [Finite A]
    [AddGroup X] [AddGroup Z] [AddGroup A]
    (S : (X × Z) × A → Prop)
    (hp : Pays ((L.prod M).prod N) S c)
    (hsub : ∀ u v, S u → S v → S (u - v))
    (hsound : ∀ x z a, P x → S ((x, z), a) → Q z)
    (hcomplete : ∀ z, Q z → ∃ x a, P x ∧ S ((x, z), a))
    (hker : ∀ x a, P x → S ((x, 0), a) → x = 0 ∧ a = 0)
    (hp₀ : P 0) (hr : ∀ x y, r x y → P (x - y)) :
    CanRoute L P r M Q c := by
  have un (z x y a b) (hx : S ((x, z), a)) (hy : S ((y, z), b)) (hxy : P (x - y)) :
      x = y ∧ a = b := by
    have hk : S ((x - y, z - z), a - b) := hsub _ _ hx hy
    rw [sub_self] at hk
    obtain ⟨h₁, h₂⟩ := hker _ _ hxy hk
    exact ⟨sub_eq_zero.mp h₁, sub_eq_zero.mp h₂⟩
  refine ⟨fun p => ∃ a, S (p, a), ?_, ?_, ?_⟩
  · apply Pays.tp
    exact hp.projected fun _ _ _ ha hb => (un _ _ _ _ _ ha hb (by simpa)).2
  · intro z
    constructor
    · intro hz
      obtain ⟨x, a, hx, ha⟩ := hcomplete z hz
      exact ⟨x, hx, a, ha⟩
    · rintro ⟨x, hx, a, ha⟩
      exact hsound x z a hx ha
  · rintro z x y ⟨a, ha⟩ ⟨b, hb⟩ hxy
    exact (un z x y a b ha hb (hr x y hxy)).1

end CanRoute

namespace Amplifier

variable {Y : X → ℂ} {w ε : ℝ} {R : ℕ} {W : Wires Plane}

/-- Parallel repetition of a route. -/
theorem pow_route [Finite X] (a : Amplifier L Y r w W ε R) (n : ℕ) :
    CanRoute (Layout.pi fun u => (L.pow n).map (a.place u))
      (fun x => ∀ u, tpow Y n (x u) ≠ 0)
      (fun x y => ∀ u k, r (x u k) (y u k))
      (Layout.pi fun _ : Fin n × a.H => W.layout)
      (fun z => ∀ h, W.tensor ℂ (z h) ≠ 0)
      (n * ((W.cost - w + ε) * Fintype.card a.H)) := by
  let e : (a.U → Fin n → X) ≃ (Fin n → a.U → X) :=
    ⟨fun x k u => x u k, fun x u k => x k u, fun _ => rfl, fun _ => rfl⟩
  have h := CanRoute.pi fun _ : Fin n => a.route
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  apply h.reindex e (fun z k h => z (k, h))
  · exact fun _ _ _ hx k u _ he => hx u _ he k
  · exact fun _ _ _ hz k h => hz (k, h)
  · intro x
    simp only [tpow, tpi_ne_zero]
    exact forall_comm
  · exact fun _ _ hxy k u => hxy u k
  · intro z
    simp only [Prod.forall]

end Amplifier
end OAI.NumberTheory.Transcendence.Tensor.Robust

end
end
end

-- OAI.NumberTheory.Transcendence.Tensor.Robust.AmplifyPrice
section
/-!
# Amplifying the price saving

Here we use the geometric amplifier as a black box. We deduce that,
if the block obstruction is valid, the discounted modular
approximations are impossible.

The price bound we track is affine-linear in the two error exponents of
the table. The coefficients are scaled down in the packing, so we can
allow arbitrarily large precision in the final block problem by choosing
a sufficiently large amplification ratio. Meanwhile, the number of terms
in the table-expansion for a block is controlled by taking a sufficiently
large initial tensor power (where we feed in the hypothesis).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Robust

variable {I J X Z : Type}
variable {L : Layout Plane X} {M : Layout Plane Z}
variable {c α β : ℝ}

namespace Table

theorem Priced.map_power [Finite X] {T : Table I J X}
    (h : T.Priced L c α β)
    {U : Type} [Fintype U] (f : U → Plane → Plane) {r : ℝ} (hr : 0 ≤ r)
    (hf : ∀ u x y, dist (f u x) (f u y) = r * dist x y) :
    (T.power U).Priced (Layout.pi fun u => L.map (f u))
      (r * (Fintype.card U * c)) (r * α) (r * β) := by
  intro i j
  refine (TP.tpi (fun u =>
    (h (i u) (j u)).map (f u) hr (fun x y => (hf u x y).le))).mono ?_
  rw [← Finset.mul_sum, price_sum]
  unfold price
  exact le_of_eq (by ring)

theorem Priced.push [Fintype X] [Finite Z] {T : Table I J X}
    (h : T.Priced L c α β)
    {ok : X × Z → Prop} {d : ℝ} (hk : Pays (L.prod M) ok d) :
    (T.push ok).Priced M (c + d) α β := by
  intro i j
  have hs : (M.prod L).Local (L.prod M) Prod.swap :=
    fun _ _ _ he => ⟨he.2, he.1⟩
  refine (((h i j).pull (M.local_snd L)).mul (hk.pull hs).tp).contract.mono ?_
  change T.price c α β i j + d ≤ T.price (c + d) α β i j
  unfold price
  exact le_of_eq (by ring)

theorem splitTable_priced [Finite X] {Y Z D : X → ℂ}
    {w g h : ℝ} {n u v : ℕ}
    (hY : TP L Y (w * n)) (hZ : TP L Z ((w - g) * n))
    (hD : TP L D ((w + h) * n))
    (hα : 0 ≤ α) (hg : g = α + β * u) (hh : h = β * v - α) :
    (splitTable Y Z D n (-↑(u * n)) (v * n)).Priced L
      ((w - α) * n + 2 * α) α β := by
  have neg {T : X → ℂ} {p : ℝ} (hT : TP L T p) : TP L (-T) p := by
    simpa using hT.smul (-1)
  have := mul_nonneg hα (Nat.cast_nonneg (α := ℝ) n)
  subst g
  subst h
  rintro (_|_) (_|(_|_)) <;>
    simp only [price, splitTable] <;> push_cast
  · exact TP.zero L _
  · exact hZ.mono (le_of_eq (by ring))
  · exact hD.mono (le_of_eq (by ring))
  · exact hY.mono (le_of_eq (by ring))
  · exact (neg hZ).mono (by linarith only [this])
  · exact (neg hD).mono (by linarith only [this])

theorem Priced.mono {T : Table I J X} (h : T.Priced L c α β)
    {c' : ℝ} (hc : c ≤ c') : T.Priced L c' α β :=
  fun i j => (h i j).mono <| by unfold price; gcongr

/-! ## Surviving the push

A table survives if its row estimates are strong enough to give
row estimates after pushing through a route. We allow transforming
the table depending on the route and a modest loss on the estimates
(to be absorbed by the amplification ratio).

There will be two versions:

* ℓ¹-error with the minimal confusability relation (below)
* Frobenius error with support cosets and random transformations
  (later file)

All price and two-error bookkeeping is common.
-/

variable [Fintype I] [Fintype J]

variable [Fintype X] {T : Table I J X} {r : X → X → Prop} {P : X → Prop}

theorem Plan.power (h : T.Plan L P c α β)
    {U : Type} [Fintype U] [DecidableEq U] (f : U → Plane → Plane) {s : ℝ}
    (hs : 0 ≤ s) (hf : ∀ u x y, dist (f u x) (f u y) = s * dist x y) :
    (T.power U).Plan (Layout.pi fun u => L.map (f u)) (fun x => ∀ u, P (x u))
      (s * (Fintype.card U * c)) (s * α) (s * β) where
  total x := by simp_rw [power_total, h.total, ind_forall]
  divisible := h.divisible.power _
  priced := h.priced.map_power f hs hf

theorem Plan.push (h : T.Plan L P c α β) (hs : T.Survives L P r)
    [Fintype Z] [Nonempty Z] {Q d} (hk : CanRoute L P r M Q d)
    (hr : ∀ x y, P x → P y → r x y) :
    ∃ A : Table I J Z, A.Arch ∧ A.Plan M Q (c + d + α * (bits I + bits Z)) α β := by
  obtain ⟨ok, hok⟩ := hk
  obtain ⟨S, hp, hrow⟩ := hs hok h
  let A := { S.push ok with a := fun i => S.a i - (bits I + bits Z) }
  refine ⟨A, ?_, push_total_route hp.total hok hr, hp.divisible.push _, ?_⟩
  · intro i z
    simpa only [row, A, sub_eq_add_neg, neg_add, neg_neg] using hrow i z
  · intro i j
    refine ((hp.priced.push hok.tp) i j).mono ?_
    simp only [price, A, Table.push]
    exact le_of_eq (by ring)

end Table

open Filter

private theorem target_ind {Y : X → ℂ} {w : ℝ}
    (hY : IsTarget L Y w) (x : X) :
    ind (Y x ≠ 0) = Y x := by
  rcases hY.zero_or_one x with e|e <;> simp [e]

variable [BlockObstruction]

/-- For nonnegative error prices and any finite table shape,
a ready expansion cannot have a strict saving.
Here “saving” refers just to the base term in the affine price
bound; there is no restriction on the size of the coefficients. -/
theorem forbid_tile_table (I J : Type) [Fintype I] [Fintype J]
    [Nonempty I] [Nonempty J]
    {Y : X → ℂ} {w : ℝ} [Fintype X] {r : X → X → Prop}
    (h : Amplifies L Y r w)
    (hr : ∀ x y, Y x ≠ 0 → Y y ≠ 0 → r x y)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ T : Table I J (Fin n → X),
      T.Ready (L.pow n) (fun x => tpow Y n x ≠ 0) (fun x y => ∀ i, r (x i) (y i)) →
      ¬ T.Plan (L.pow n) (fun x => tpow Y n x ≠ 0) ((w - 3 * δ) * n) α β := by
  classical
  obtain ⟨W, hW⟩ := h hδ
  -- Pick forbidden block parameters
  obtain ⟨p, η, hη, hno⟩ : ∃ p η, 0 < η ∧ ¬ Nonempty (BlockDiscount W δ p η) := by
    by_contra! h
    apply BlockObstruction.forbid W δ hδ
    exact h
  have large (C s : ℝ) (hs : 0 < s) : ∀ᶠ n : ℕ in atTop, C ≤ n * s := by
    obtain ⟨k, hk⟩ := exists_nat_gt (C / s)
    filter_upwards [eventually_ge_atTop k] with n hn
    exact (div_le_iff₀ hs).mp (hk.le.trans (by exact_mod_cast hn))
  -- Ratio large enough to pay for precision and losses
  obtain ⟨R, ⟨a⟩, hR, hb⟩ := (hW.and ((eventually_gt_atTop 0).and
    (large (α * (p + 2 * η + bits W.Index) + β * p) δ hδ))).exists
  have hR' : 0 < (R : ℝ) := by exact_mod_cast hR
  have hcopies : 0 < Fintype.card a.H := Fintype.card_pos
  -- Power large enough for entropy
  filter_upwards [eventually_gt_atTop 0, large
      (bits ((a.U → I) × (a.U → J))) (η * Fintype.card a.H) (by positivity)]
    with n hn hsize
  intro T hready hplan
  have : NeZero n := ⟨hn.ne'⟩
  let := Fintype.ofFinite W.Index
  -- Expansion on the wires: take powers on tiles, then push
  have hp := hplan.power a.place (by positivity) a.scale
  obtain ⟨A, ha, ht⟩ := hp.push (hready _ _) (a.pow_route n)
    (fun _ _ hx hy u i => hr _ _ (tpi_ne_zero.mp (hx u) i) (tpi_ne_zero.mp (hy u) i))
  apply hno
  refine A.discount ?_ ha ht.divisible ht.priced ?_ (by positivity) (by positivity) ?_
  · intro z
    rw [ht.total, ind_forall]
    exact Finset.prod_congr rfl fun _ _ => target_ind W.isTarget _
  · rw [← bits_le_iff, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    exact hsize.trans (le_of_eq (by ring))
  · -- Saving survives. Log of row count bounded by log of table size.
    rw [bits_fun _ W.Index, Nat.card_eq_fintype_card, a.card, Fintype.card_prod, Fintype.card_fin]
    simp only [Nat.cast_mul]
    rw [mul_assoc (R : ℝ), inv_mul_cancel_left₀ hR'.ne']
    rw [bits_prod] at hsize
    have he := (inv_mul_le_iff₀ hR').mpr hb
    have hi := (le_add_of_nonneg_right (bits_nonneg (a.U → J))).trans hsize
    apply (add_le_add (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (add_le_add hi le_rfl) (by positivity))) le_rfl).trans
    linear_combination ((n : ℝ) * (Fintype.card a.H : ℝ)) * he

omit [BlockObstruction] in
private theorem slope {g h u v : ℝ}
    (hg : 0 < g) (hh : 0 ≤ h) (hu : 0 ≤ u) (hgap : u * h < v * g) :
    ∃ α β : ℝ, 0 < α ∧ 0 ≤ β ∧ g = α + β * u ∧ h = β * v - α := by
  have hv : 0 < v := pos_of_mul_pos_left
    ((mul_nonneg hu hh).trans_lt hgap) hg.le
  refine ⟨(v * g - u * h) / (u + v), (g + h) / (u + v),
    div_pos (sub_pos.mpr hgap) (by positivity), by positivity, ?_, ?_⟩ <;>
    field_simp <;> ring

/-- Modular approximations with a saving force failure to be
ready (we use different error notions guaranteeing readiness
in different contexts). -/
theorem not_ready_of_discount [Fintype X]
    {Y : X → ℂ} {w : ℝ} (hY : IsTarget L Y w) (htp : TP L Y w)
    {r : X → X → Prop} (h : Amplifies L Y r w)
    (hr : ∀ x y, Y x ≠ 0 → Y y ≠ 0 → r x y)
    {u v : ℕ} {g h' : ℝ}
    (hg : 0 < g) (hh : 0 ≤ h') (hgap : u * h' < v * g) :
    ∀ᶠ n : ℕ in atTop, ∀ Z D,
      TP (L.pow n) Z ((w - g) * n) →
      TP (L.pow n) D ((w + h') * n) →
      (∀ x, DivBy (Z x) (-↑(u * n))) →
      (∀ x, DivBy (D x) (v * n)) →
      ¬ (Table.splitTable (tpow Y n) Z D n (-↑(u * n)) (v * n)).Ready
        (L.pow n) (fun x => tpow Y n x ≠ 0) (fun x y => ∀ i, r (x i) (y i)) := by
  obtain ⟨a, b, ha, hb, hlow, hhigh⟩ := slope hg hh (by positivity) hgap
  filter_upwards [eventually_ge_atTop 8,
    forbid_tile_table Bool (Option Bool) h hr ha.le hb
      (show 0 < a / 4 by positivity)] with n hn hno
  intro Z D hZ hD hdZ hdD hready
  apply hno _ hready
  refine ⟨fun x => ?_, Table.splitTable_divisible _ _ _ _ _ _
    (hY.pow n).zero_or_one hdZ hdD, ?_⟩
  · rw [Table.splitTable_total, target_ind (hY.pow n)]
  · have hy := htp.tpow n
    rw [mul_comm] at hy
    apply (Table.splitTable_priced hy hZ hD ha.le hlow hhigh).mono
    have h8 : 8 ≤ (n : ℝ) := by exact_mod_cast hn
    linarith only [mul_le_mul_of_nonneg_left h8 ha.le]

end OAI.NumberTheory.Transcendence.Tensor.Robust

end
end
end

-- OAI.NumberTheory.Transcendence.Tensor.Robust.Twirl
section
/-!
# Frobenius estimates with signed permutations

For an additive tensor with subgroup target, consider random
signed permutations that preserve that target. We specialize
to alphabets of exponent two, so all characters are signs.

Two uses, both adaptations of paper I §S.6 and the robust Euclidean
paper §§shared labels and modular approximation of shared labels:

* A table with Frobenius estimates survives pushing through a
  routing kernel that separates in each coset of the subgroup.
  Indeed we can transform the table by a signed permutation to
  get desirable row estimates after the push. This will show,
  using `not_ready_of_discount`, that there cannot be a modular
  approximation with a saving — with archimedean error measured
  in relative Frobenius norm.
* We can use the signed permutations to convert a fixed noisy
  target to an exponentially good approximation to the target,
  by averaging after taking powers (next file).

Throughout, squared norms are more convenient than norms.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor

open scoped Classical BigOperators ComplexConjugate

namespace Robust

section Energy

variable {X : Type} [Fintype X]

/-- Squared Frobenius norm. -/
def energy (T : X → ℂ) : ℝ := ∑ x, ‖T x‖ ^ 2

theorem energy_nonneg (T : X → ℂ) : 0 ≤ energy T :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem energy_smul (c : ℂ) (T : X → ℂ) :
    energy (c • T) = ‖c‖ ^ 2 * energy T := by
  simp [energy, mul_pow, Finset.mul_sum]

theorem energy_neg (T : X → ℂ) : energy (-T) = energy T := by
  simp [energy]

theorem energy_add (T U : X → ℂ) :
    energy (T + U) ≤ 2 * (energy T + energy U) := by
  unfold energy
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le ..) 2).trans
  linarith only [sq_nonneg (‖T x‖ - ‖U x‖)]

theorem energy_sub (T U : X → ℂ) :
    energy (T - U) ≤ 2 * (energy T + energy U) := by
  simpa only [sub_eq_add_neg, energy_neg] using energy_add T (-U)

theorem energy_pi {I : Type} [Fintype I] [DecidableEq I] (T : I → X → ℂ) :
    energy (tpi T) = ∏ i, energy (T i) := by
  simp only [energy, tpi_apply, norm_prod, ← Finset.prod_pow]
  exact (Fintype.prod_sum fun i x => ‖T i x‖ ^ 2).symm

theorem energy_pow (T : X → ℂ) (n : ℕ) :
    energy (tpow T n) = energy T ^ n := by
  simp [tpow, energy_pi]

end Energy

/-! ## Additive layouts -/

variable {X : Type} [AddCommGroup X]

/-- Index group of exponent two, translations local. -/
structure Binary (L : Layout Plane X) : Prop where
  double (x : X) : x + x = 0
  translate (x : X) : L.Local L (· + x)

namespace Binary

variable {L : Layout Plane X}

theorem map (h : Binary L) (f : Plane → Plane) : Binary (L.map f) where
  double := h.double
  translate x := (h.translate x).map f

theorem array {I : Type} {L : I → Layout Plane X}
    (h : ∀ i, Binary (L i)) : Binary (Layout.pi L) where
  double _ := funext fun i => (h i).double _
  translate x _ _ _ e i := (h i).translate (x i) _ (e i)

theorem rel_add (h : Binary L) {p : Plane} {x y z w}
    (ha : L.rel p x y) (hb : L.rel p z w) :
    L.rel p (x + z) (y + w) := by
  apply L.trans (h.translate z _ ha)
  beta_reduce
  rw [add_comm y z, add_comm y w]
  exact h.translate y _ hb

theorem rel_sum (h : Binary L) {p : Plane} {I : Type}
    {s : Finset I} {f g : I → X} (he : ∀ i, L.rel p (f i) (g i)) :
    L.rel p (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact h.rel_add (he i) ih

/-- Every character splits as a product over sites. -/
theorem pure [Finite X] (h : Binary L) (χ : AddChar X ℂ) :
    L.Pure (χ : X → ℂ) := by
  let sites := L.finite_supp.toFinset
  -- projection onto the coordinate at site q
  choose proj hproj using fun (q : Plane) x =>
    L.glue 0 (fun p => if q = p then x else 0)
  refine ⟨sites, 1, fun q x => χ (proj q x), ?_, ?_⟩
  · intro q x y e
    apply congrArg χ
    refine L.separate fun p => L.trans (hproj q x p)
      (L.trans ?_ (L.symm (hproj q y p)))
    split
    · subst p; exact e
    · rfl
  · intro x
    have esum : ∑ q ∈ sites, proj q x = x := by
      refine L.separate fun p => ?_
      by_cases hp : p ∈ L.supp
      · have hp' : p ∈ sites := by simpa [sites]
        simpa [hp'] using h.rel_sum (s := sites) (fun q => hproj q x p)
      · exact L.rel_of_notMem hp _ _
    rw [one_mul]
    apply (congrArg χ esum.symm).trans
    exact (congrArg χ.toMonoidHom (ofAdd_sum sites (proj · x))).trans (map_prod ..)

theorem sign (h : Binary L) (χ : AddChar X ℂ) (x : X) :
    χ x = 1 ∨ χ x = -1 := by
  have : χ x ^ 2 = 1 := by
    rw [sq, ← χ.map_add_eq_mul, h.double, χ.map_zero_eq_one]
  exact sq_eq_one_iff.mp this

end Binary

/-! ## Twirling -/

namespace Twirl

variable (H : AddSubgroup X)

/-- Uniform randomness for twirling. -/
abbrev Seed := H × AddChar (X ⧸ H) ℂ

def phase (s : Seed H) : AddChar X ℂ :=
  s.2.compAddMonoidHom (QuotientAddGroup.mk' H)

/-- Monomial matrix (signed permutation in exponent two) preserving the subgroup indicator. -/
def run (s : Seed H) : (X → ℂ) →ₗ[ℂ] (X → ℂ) where
  toFun T x := T (x + s.1.val) * phase H s x
  map_add' _ _ := funext fun _ => add_mul ..
  map_smul' _ _ := funext fun _ => mul_assoc ..

theorem run_apply (s : Seed H) (T : X → ℂ) (x : X) :
    run H s T x = T (x + s.1.val) * s.2 (x : X ⧸ H) := rfl

theorem run_ind (s : Seed H) :
    run H s (fun x => ind (x ∈ H)) = (fun x => ind (x ∈ H)) := by
  funext x
  rw [run_apply, AddSubgroup.add_mem_cancel_right (H := H) s.1.property]
  by_cases hx : x ∈ H
  · simp [hx, (QuotientAddGroup.eq_zero_iff x).mpr hx]
  · simp [hx]

theorem divisible {L : Layout Plane X} (hb : Binary L)
    (s : Seed H) {d : ℤ} {T : X → ℂ} (h : ∀ x, DivBy (T x) d)
    (x : X) : DivBy (run H s T x) d := by
  change DivBy (_ * phase H s x) _
  rcases hb.sign (phase H s) x with e | e
  · rw [e, mul_one]
    exact h _
  · rw [e, mul_neg_one]
    exact (h _).neg

variable [Fintype X]

theorem tp {L : Layout Plane X} (hb : Binary L)
    (s : Seed H) {p : ℝ} {T : X → ℂ} (h : TP L T p) :
    TP L (run H s T) p :=
  ((h.pull (hb.translate s.1.val)).mul (hb.pure (phase H s)).tp).mono (add_zero p).le

theorem energy_run (s : Seed H) (T : X → ℂ) :
    energy (run H s T) = energy T := by
  simp only [energy, run_apply, norm_mul, AddChar.norm_apply, mul_one]
  exact Equiv.sum_comp (Equiv.addRight s.1.val) (fun x => ‖T x‖ ^ 2)

/-- Diagonal projection coefficient. -/
def coeff (T : X → ℂ) : ℂ := 𝔼 x : H, T x

theorem expect_run (T : X → ℂ) (x : X) :
    𝔼 s : Seed H, run H s T x = coeff H T * ind (x ∈ H) := by
  rw [← Finset.univ_product_univ, Finset.expect_product]
  simp only [run_apply, ← Finset.mul_expect, AddChar.expect_apply_eq_ite,
    QuotientAddGroup.eq_zero_iff]
  by_cases hx : x ∈ H
  · simp only [hx, ite_true, ind_true, mul_one]
    exact Fintype.expect_equiv (Equiv.addLeft (⟨x, hx⟩ : H)) _ (fun y => T y) (fun _ => rfl)
  · simp [hx]

/-- Orthogonality across different support cosets. -/
theorem cross (T : X → ℂ) {x y : X} (h : x - y ∉ H) :
    𝔼 s : Seed H, conj (run H s T y) * run H s T x = 0 := by
  have e (s : Seed H) :
      conj (run H s T y) * run H s T x =
        (conj (T (y + s.1.val)) * T (x + s.1.val)) * s.2 ((x - y : X) : X ⧸ H) := by
    simp [run_apply, sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj]
    ring
  rw [← Finset.univ_product_univ, Finset.expect_product]
  simp only [e, ← Finset.mul_expect, AddChar.expect_apply_eq_ite, QuotientAddGroup.eq_zero_iff]
  simp [h]

/-- On a transversal, mean-square of sum is at most the relative energy.
This estimate prevents dimension-dependent losses during routing. -/
theorem expect_sq_sum_le (T : X → ℂ) (t : Finset X)
    (h : ∀ x ∈ t, ∀ y ∈ t, x - y ∈ H → x = y) :
    𝔼 s : Seed H, ‖∑ x ∈ t, run H s T x‖ ^ 2 ≤ energy T / Fintype.card H := by
  have e :
      𝔼 s : Seed H, ‖∑ x ∈ t, run H s T x‖ ^ 2 =
        𝔼 s : Seed H, ∑ x ∈ t, ‖run H s T x‖ ^ 2 := by
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_expect, Complex.ofReal_sum, Complex.sq_norm,
      Complex.normSq_eq_conj_mul_self, map_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum, Finset.expect_sum_comm]
    refine Finset.sum_congr rfl fun y hy => Finset.sum_eq_single_of_mem y hy ?_
    exact fun x hx hne => cross H T (hne ∘ h x hx y hy)
  rw [e, ← Finset.univ_product_univ, Finset.expect_product]
  simp only [run_apply, norm_mul, AddChar.norm_apply, mul_one, Fintype.expect_const]
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  let f := fun z : H × X => z.2 + z.1.val
  have hf : Set.InjOn f (Finset.univ ×ˢ t : Finset (H × X)) := by
    rintro ⟨a, x⟩ hx ⟨b, y⟩ hy e
    change x + a.val = y + b.val at e
    have hd : x - y = b.val - a.val := by rw [sub_eq_sub_iff_add_eq_add, e, add_comm]
    have eq := h x (Finset.mem_product.mp hx).2 y (Finset.mem_product.mp hy).2
      (hd ▸ H.sub_mem b.property a.property)
    subst y
    exact Prod.ext (Subtype.ext (add_left_cancel e)) rfl
  rw [← Finset.sum_product', ← Finset.sum_image (f := fun x => ‖T x‖ ^ 2) hf]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)

end Twirl

/-! ## Frobenius table estimates -/

namespace Table

variable {I J : Type} [Fintype I] [Fintype J]

private theorem simultaneous {S : Type} [Fintype S] [Nonempty S] [Nonempty I]
    (g : S → I → ℂ) (a : I → ℝ)
    (h : ∀ i, 𝔼 s : S, ‖g s i‖ ^ 2 ≤ ((2 : ℝ) ^ a i) ^ 2) :
    ∃ s, ∀ i, ‖g s i‖ ≤ (2 : ℝ) ^ (a i + bits I) := by
  let f := fun s i => ‖g s i‖ ^ 2 / ((2 : ℝ) ^ a i)^2
  have hsum : 𝔼 s : S, ∑ i : I, f s i ≤ (Fintype.card I : ℝ) := by
    rw [Finset.expect_sum_comm]
    apply (Finset.sum_le_sum (g := fun _ => 1) _).trans (by simp)
    intro i _
    simp only [f, div_eq_mul_inv, ← Finset.expect_mul]
    rw [← div_eq_mul_inv]
    exact (div_le_one (by positivity)).mpr (h i)
  obtain ⟨s, _, hs⟩ := Finset.exists_le_of_expect_le Finset.univ_nonempty hsum
  refine ⟨s, fun i => ?_⟩
  rw [Real.rpow_add (by norm_num)]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, ← div_le_iff₀' (by positivity)]
  apply ((Finset.single_le_sum (f := f s)
    (fun _ _ => by dsimp [f]; positivity) (Finset.mem_univ i)).trans hs).trans
  exact ((bits_le_iff I _).mp le_rfl).trans
    (le_self_pow₀ (Real.one_le_rpow (by norm_num) (bits_nonneg _)) (by decide))

variable (H : AddSubgroup X)

/-- Apply twirl to every tensor in a table. -/
def twirled (T : Table I J X) (s : Twirl.Seed H) : Table I J X where
  z i j := Twirl.run H s (T.z i j)
  a := T.a
  d := T.d

omit [Fintype I] in
theorem twirled_row (T : Table I J X) (s : Twirl.Seed H) (i : I) :
    (T.twirled H s).row i = Twirl.run H s (T.row i) := by
  ext
  simp [twirled, row, Twirl.run_apply, Finset.sum_mul]

variable [Fintype X] {T : Table I J X} {L : Layout Plane X}

theorem Plan.twirled (hb : Binary L) {c α β : ℝ}
    (hp : T.Plan L (· ∈ H) c α β) (s : Twirl.Seed H) :
    (T.twirled H s).Plan L (· ∈ H) c α β where
  total x := by
    rw [Table.total]
    simp_rw [twirled_row, Twirl.run_apply]
    rw [← Finset.sum_mul, ← Table.total, hp.total]
    exact congrFun (Twirl.run_ind H s) x
  divisible i j := Twirl.divisible H hb s (hp.divisible i j)
  priced i j := Twirl.tp H hb s (hp.priced i j)

variable [Nonempty I]

/-- Survival for tables meeting the relative energy estimates.
Choose the signed permutation simultaneously for all rows and outputs. -/
theorem survives_of_energy (hb : Binary L)
    (hr : ∀ i, energy (T.row i) ≤ ((2 : ℝ) ^ (-T.a i)) ^ 2 * Fintype.card H) :
    T.Survives L (· ∈ H) (fun x y => x - y ∈ H) := by
  intro Z _ _ M Q d ok hk c α β hp
  refine Exists.elim (simultaneous
    (fun s (iz : I × Z) => ((T.twirled H s).push ok).row iz.1 iz.2)
    (fun iz => -T.a iz.1) ?_) (fun s hs =>
      ⟨_, hp.twirled H hb s, fun i z => by rw [← bits_prod]; exact hs (i, z)⟩)
  · rintro ⟨i, z⟩
    simp_rw [push_row, twirled_row]
    let t := Finset.univ.filter (fun x => ok (x, z))
    have e (w : X → ℂ) :
        (∑ x, w x * ind (ok (x, z))) = ∑ x ∈ t, w x := by
      simp [ind, t, Finset.sum_filter]
    simp_rw [e]
    refine (Twirl.expect_sq_sum_le H (T.row i) t (fun _ hx _ hy =>
      hk.sep z (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2)).trans ?_
    exact (div_le_iff₀ (by positivity)).mpr (hr i)

end Table

/-! ## Power compatibility -/

/-- Pointwise subgroup in a power. -/
def many (H : AddSubgroup X) (U : Type) : AddSubgroup (U → X) where
  carrier := { x | ∀ u, x u ∈ H }
  add_mem' hx hy u := H.add_mem (hx u) (hy u)
  zero_mem' _ := H.zero_mem
  neg_mem' hx u := H.neg_mem (hx u)

def manyEquiv (H : AddSubgroup X) (U : Type) : (many H U) ≃ (U → H) where
  toFun x u := ⟨x.val u, x.property u⟩
  invFun y := ⟨fun u => (y u).val, fun u => (y u).property⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype X]

theorem many_card (H : AddSubgroup X) (U : Type) [Fintype U] [DecidableEq U] :
    Fintype.card (many H U) = Fintype.card H ^ Fintype.card U := by
  rw [Fintype.card_congr (manyEquiv ..), Fintype.card_fun]

namespace Table

theorem ready_of_energy
    {I J : Type} [Fintype I] [Fintype J] [Nonempty I] {T : Table I J X}
    (H : AddSubgroup X) {L : Layout Plane X} (hb : Binary L)
    (hr : ∀ i, energy (T.row i) ≤ ((2 : ℝ) ^ (-T.a i)) ^ 2 * Fintype.card H) :
    T.Ready L (· ∈ H) (fun x y => x - y ∈ H) := by
  intro U _ _ f
  refine survives_of_energy (many H U) (Binary.array fun u => hb.map (f u)) ?_
  intro i
  have e : (T.power U).row i = tpi (fun u => T.row (i u)) :=
    funext (power_row T i)
  rw [e, energy_pi, many_card]
  apply (Finset.prod_le_prod (fun _ _ => energy_nonneg _) (fun _ _ => hr _)).trans
  simp only [power, ← Finset.sum_neg_distrib, Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [Finset.prod_mul_distrib, ← Finset.prod_pow, Finset.prod_const,
    Finset.card_univ, Nat.cast_pow]

end Table

variable (H : AddSubgroup X)

theorem energy_ind :
    energy (fun x => ind (x ∈ H)) = Fintype.card H := by
  simp only [energy, ind, apply_ite (‖·‖), norm_one, norm_zero, ite_pow, one_pow,
    zero_pow (by decide : 2 ≠ 0)]
  simp
  exact (Fintype.card_subtype _).symm

namespace Table

theorem splitTable_ready {L : Layout Plane X} (hb : Binary L)
    {Y Z D : X → ℂ} (hY : Y = fun x => ind (x ∈ H))
    {n : ℕ} (herr : energy (Y - Z - D) ≤ (((2 : ℝ)^n)⁻¹)^2 * energy Y)
    (a b : ℤ) :
    (splitTable Y Z D n a b).Ready L (· ∈ H) (fun x y => x - y ∈ H) := by
  apply ready_of_energy H hb
  have e : energy Y = Fintype.card H := hY ▸ energy_ind H
  rw [← e]
  rintro (_ | _)
  · rw [show (splitTable Y Z D n a b).row false = Y - (Y - Z - D) from
      funext (fun x => splitTable_unmarked ..)]
    apply (energy_sub _ _).trans
    have le : energy (Y - Z - D) ≤ energy Y := herr.trans
      (mul_le_of_le_one_left (energy_nonneg _)
        (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))))
    norm_num [splitTable]
    linarith only [le, energy_nonneg Y]
  · rw [show (splitTable Y Z D n a b).row true = Y - Z - D from
      funext (fun x => splitTable_marked ..)]
    apply herr.trans
    rw [← Real.rpow_natCast _ n, ← Real.rpow_neg (by norm_num)]
    gcongr
    · exact energy_nonneg _
    · norm_num
    · simp [splitTable]

end Table

omit [Fintype X] in
theorem ind_pow (n : ℕ) {Y : X → ℂ} (h : Y = fun x => ind (x ∈ H)) :
    tpow Y n = fun x => ind (x ∈ many H (Fin n)) := by
  subst Y
  funext x
  exact (ind_forall (fun i => x i ∈ H)).symm

/-- Frobenius-error form of the robust obstruction, for binary
subgroup targets allowing the stronger amplification. -/
theorem energy_obstruction [BlockObstruction]
    {L : Layout Plane X} (hb : Binary L)
    {Y : X → ℂ} {w : ℝ} (hY : IsTarget L Y w) (htp : TP L Y w)
    (hind : Y = fun x => ind (x ∈ H))
    (ha : Amplifies L Y (fun x y => x - y ∈ H) w)
    {u v : ℕ} {g h : ℝ}
    (hg : 0 < g) (hh : 0 ≤ h) (hgap : u * h < v * g) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ Z D,
      TP (L.pow n) Z ((w - g) * n) →
      TP (L.pow n) D ((w + h) * n) →
      (∀ x, DivBy (Z x) (-↑(u * n))) →
      (∀ x, DivBy (D x) (v * n)) →
      ¬ energy (tpow Y n - Z - D) ≤ (((2 : ℝ)^n)⁻¹)^2 * energy (tpow Y n) := by
  have he (x : X) : Y x ≠ 0 ↔ x ∈ H := by simp [hind, ind]
  filter_upwards [not_ready_of_discount hY htp ha
    (fun _ _ hx hy => H.sub_mem ((he _).mp hx) ((he _).mp hy)) hg hh hgap] with n hno
  intro Z D hZ hD hdZ hdD herr
  apply hno Z D hZ hD hdZ hdD
  simp only [tpow, tpi_ne_zero, he]
  exact Table.splitTable_ready (many H (Fin n)) (Binary.array fun _ => hb)
    (ind_pow H n hind) herr _ _

end Robust
end OAI.NumberTheory.Transcendence.Tensor

end
end
end

-- OAI.NumberTheory.Transcendence.Tensor.Robust.Labels
section
/-!
# Books of labels

To build amplifiers we reduce to a convenient normal form of targets.
We want our input to consist purely of a number of triangle labels,
each with an additive alphabet. Wire inputs are handled by repeating
a leg.

We only care about the supports. The key relation is local embedding
bijective on supports, which lets us pull an amplifier back.

Then we do the packing of amplifiers for many labels together,
reducing the problem to a single grid routing statement.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Robust

variable {X Y Z : Type}
  {L : Layout Plane X} {M : Layout Plane Y} {N : Layout Plane Z}
  {T : X → ℂ} {U : Y → ℂ} {V : Z → ℂ}

namespace Label
variable (t : Label)

end Label

namespace Book
variable (b : Book)

namespace Representable

end Representable

theorem mem_diag (x : b.Index) : x ∈ b.diag ↔ b.tensor x ≠ 0 := .rfl

end Book

/-! ## Packing grids

We will have a single-label amplifier using an R-by-R grid of inputs,
and producing R copies of fixed wires. Input placements have offsets
running through a grid adapted to the label triangle. We arrange a
product grid over all labels: along each slice we can run the amplifier
for that label, by taking the offsets from the other grids into account
as a translation.
-/

namespace Label

variable (t : Label)

theorem norm_offset_le {R i j : ℕ} (hR : 0 < R) (hi : i ≤ R) (hj : j ≤ R) :
    ‖t.offset R i j‖ ≤ ‖t.u‖ + ‖t.v‖ := by
  rw [offset, norm_smul, Real.norm_of_nonneg (by positivity),
    inv_mul_le_iff₀ (by positivity : 0 < (R : ℝ)), mul_add]
  apply (norm_add_le ..).trans
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)]
  gcongr

/-- Running slices in parallel. -/
theorem extract_slices {W : Wires Plane} {δ : ℝ}
    {U H S A B : Type} [Fintype H] [Fintype S] [Finite A] [Fintype B]
    (e : S × A ≃ U) (d : S × B ≃ H) {f : U → Plane → Plane}
    (h : ∀ s, t.Extract W δ (fun a => f (e (s, a))) B) :
    t.Extract W δ f H := by
  unfold Extract at *
  have hs := CanRoute.pi h
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_left_comm] at hs
  rw [← Fintype.card_congr d, Fintype.card_prod, Nat.cast_mul]
  let p := (e.symm.arrowCongr (Equiv.refl t.Index)).trans (Equiv.curry ..)
  apply hs.reindex p (fun z s b => z (d (s, b)))
  · exact fun _ _ _ hx s a => hx (e (s, a))
  · exact fun _ _ _ hz s b => hz (d (s, b))
  · intro x
    rw [← e.forall_congr_right, Prod.forall]
    rfl
  · exact fun _ _ hx s a => hx (e (s, a))
  · intro z
    rw [← d.forall_congr_right, Prod.forall]

end Label

namespace Book

variable (b : Book)

theorem scale {R : ℕ} (u : b.Tiles R) (x y : Plane) :
    dist (b.place u x) (b.place u y) = (R : ℝ)⁻¹ * dist x y := by
  rw [place, place, dist_add_left, dist_smul₀, Real.norm_of_nonneg (by positivity)]

open Filter

theorem packed_label [DecidableEq b.I] (i : b.I) (h : (b.lab i).HasGrid)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ W, ∀ᶠ R in atTop, (b.lab i).Extract W δ (b.place (R := R)) (b.Copies R) := by
  let J := {j // j ≠ i}
  let C := ∑ j : J, (‖(b.lab j.val).u‖ + ‖(b.lab j.val).v‖)
  obtain ⟨W, hW⟩ := h δ hδ C (Finset.sum_nonneg fun _ _ => by positivity)
  refine ⟨W, ?_⟩
  filter_upwards [hW, eventually_gt_atTop 0] with R hslice hR
  let V := J → Cell R
  let S := V × Fin R
  let cut := Equiv.piSplitAt i (fun _ => Cell R)
  let join : V × Cell R ≃ b.Copies R := (Equiv.prodComm ..).trans cut.symm
  let e : S × Cell R ≃ b.Tiles R :=
    (Equiv.prodCongr (Equiv.prodComm ..) (Equiv.refl _)).trans
      ((Equiv.prodAssoc ..).trans (Equiv.prodCongr (Equiv.refl _) join))
  let d : S × Fin R ≃ b.Copies R := (Equiv.prodAssoc ..).trans join
  apply Label.extract_slices _ e d
  intro s
  let o := ∑ j : J, (b.lab j.val).offset R (s.1 j).1 (s.1 j).2
  have ho : (fun c => b.place (e (s, c))) = (b.lab i).place o := by
    funext c z
    have hc : cut (e (s, c)).2 = (c, s.1) := cut.apply_symm_apply _
    have hi : (e (s, c)).2 i = c := congrArg Prod.fst hc
    rw [place, Fintype.sum_eq_add_sum_subtype_ne _ i, Label.place, hi]
    congr 2
    apply Finset.sum_congr rfl
    intro j _
    have hj : (e (s, c)).2 j.val = s.1 j := congrFun (congrArg Prod.snd hc) j
    rw [hj]
  rw [ho]
  apply hslice
  exact (norm_sum_le ..).trans (Finset.sum_le_sum fun j _ =>
    Label.norm_offset_le _ hR (s.1 j).1.isLt.le (s.1 j).2.isLt.le)

theorem bundle_cost (W : b.I → Wires Plane) :
    (b.bundle W).cost = ∑ i, (W i).cost := by
  exact Fintype.sum_sigma' (fun i e => dist ((W i).src e) ((W i).dst e) * bits ((W i).alphabet e))

theorem bundle_good (W : b.I → Wires Plane) (z : (b.bundle W).Index) :
    (b.bundle W).tensor ℂ z ≠ 0 ↔
      ∀ i, (W i).tensor ℂ (fun e => z ⟨i, e⟩) ≠ 0 := by
  constructor
  · intro h i
    apply tpi_ne_zero.mpr
    intro e
    exact tpi_ne_zero.mp h ⟨i,e⟩
  · intro h
    apply tpi_ne_zero.mpr
    rintro ⟨i,e⟩
    exact tpi_ne_zero.mp (h i) e

theorem combine [DecidableEq b.I] (W : b.I → Wires Plane) (R : ℕ) [NeZero R]
    {ε δ : ℝ} (hδε : Fintype.card b.I * δ ≤ ε)
    (h : ∀ i, (b.lab i).Extract (W i) δ (b.place (R := R)) (b.Copies R)) :
    Nonempty (Amplifier b.layout b.tensor b.Similar b.cost (b.bundle W) ε R) := by
  refine ⟨{
    U := b.Tiles R
    H := b.Copies R
    card := by simp [Tiles]
    place := b.place
    scale := b.scale
    route := ?_ }⟩
  unfold Label.Extract at h
  have hp := CanRoute.pi h
  have hc :
      (∑ i, ((W i).cost - (b.lab i).cost + δ) * Fintype.card (b.Copies R)) ≤
      ((b.bundle W).cost - b.cost + ε) * Fintype.card (b.Copies R) := by
    rw [bundle_cost, cost, ← Finset.sum_mul, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    gcongr
  let e := Equiv.piComm fun (_ : b.Tiles R) i => (b.lab i).Index
  apply (hp.mono hc).reindex e (fun z i h j => z h ⟨i, j⟩)
  · exact fun _ _ _ hx i u _ he => hx u _ he i
  · exact fun _ _ _ hz i h j => hz h ⟨i, j⟩
  · intro x
    simp only [tensor_ne_zero]
    exact forall_comm
  · intro x y hx i u
    exact (b.tensor_ne_zero (x u - y u)).mp (hx u) i
  · intro z
    simp only [bundle_good]
    exact forall_comm

theorem amplifies_of_hasGrid (h : ∀ t : Label, t.HasGrid) :
    Amplifies b.layout b.tensor b.Similar b.cost := by
  classical
  intro ε hε
  let δ := ε / (Fintype.card b.I + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  have hδε : Fintype.card b.I * δ ≤ ε := by
    unfold δ
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith only [hε]
  choose W hW using fun i => b.packed_label i (h _) hδ
  refine ⟨b.bundle W, ?_⟩
  filter_upwards [eventually_all.mpr hW, eventually_gt_atTop 0] with R hh hR
  have : NeZero R := ⟨hR.ne'⟩
  exact b.combine W R hδε hh

end Book
end OAI.NumberTheory.Transcendence.Tensor.Robust

end
end
end

-- OAI.NumberTheory.Transcendence.Tensor.Robust.TwirlSpec
section
/-!
# Mesh robustness for noisy targets

Here using books of triangle labels, with elementary abelian 2-group
alphabets. If a tensor `U` is close to the label tensor in Frobenius norm,
then it has a modular robustness property too.

This interface asks only for separation at small absolute ℓ¹ tolerance
and allows a scalar multiple and taking real part.
-/

section

namespace OAI.NumberTheory.Transcendence.Tensor.Robust

open Classical

/-- The target and its noisy version. -/
structure Noisy (b : Book) (U : b.Index → ℂ) : Prop where
  binary (i : b.I) (a : (b.lab i).A) : a + a = 0
  width : Width b.layout.supp 100
  error : 4 * ∑ x, ‖U x - b.tensor x‖ ^ 2 ≤ ∑ x, ‖b.tensor x‖ ^ 2

class NoisyPrice : Prop where
  obstruction {b : Book} {U : b.Index → ℂ} (hU : Noisy b U)
    {u v : ℕ} {g h : ℝ}
    (hg : 10000 ≤ g) (hh : g ≤ h) (hgap : 10 * u * h < v * g) :
    ∀ᶠ n : ℕ in Filter.atTop, ∃ c : ℂ,
      ¬ ∃ Z D : (Fin n → b.Index) → ℂ,
        TP (b.layout.pow n) Z ((b.cost - g) * n) ∧
        TP (b.layout.pow n) D ((b.cost + h) * n) ∧
        (∀ x, ∃ k : ℤ, Z x = (k : ℂ) / 2^(u*n)) ∧
        (∀ x, ∃ k : ℤ, D x = (2 : ℂ)^(v*n) * k) ∧
        ∑ x, ‖((c * tpow U n x).re : ℂ) - Z x - D x‖ ≤ ((2 : ℝ)^(20*n))⁻¹

end OAI.NumberTheory.Transcendence.Tensor.Robust

end
end

-- OAI.NumberTheory.Transcendence.Tensor.Price.Width
section
/-!
# Sharing at half the perimeter

A common variable on the vertices of a polygon can be supplied at cost
(half the perimeter) times its size in bits. Our proof goes through
a simple wire *degeneration*.

Amplify and break the variable into (intercept, slope). Choose one closing
edge and send slope across that edge. On the remaining path, on edge j send
"intercept + j * slope". This by itself would allow inconsistent choices of
the variable; to repair it, penalize the square of the deviation of the slope
read at each vertex from the closing-edge slope. The *total* penalty can be
priced into local factors by telescoping (thus no need to communicate the
closing-edge slope to everyone). In the limit only the diagonal survives.

We expose here the resulting `Width` API, including the important case of
a triangle. We also provide the `Band` API for simple network upper
bounds via delivering information to a site.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor

variable {S X Y I J : Type}
variable [PseudoMetricSpace S]
open scoped Classical

/-! ### Sharing restrictions -/

/-! ### Specializing a Laurent weighting -/

/-! ### Intercept-slope construction -/

namespace SharingCycle

variable {n q : ℕ}

variable (f : Fin (n+1) → S)

end SharingCycle

/-! ### Amplification -/

variable {n : ℕ}

/-! ### Short polygons -/

theorem tp_triple (a b c : S) (X : Type) [Finite X] :
    TP (Layout.triple a b c X) (triple X ℂ) (perim3 a b c * bits X) := by
  have hf : (Layout.triple a b c X).Local (Layout.shared ![a,b,c] X)
      (fun x => ![x.1,x.2.1,x.2.2]) := by
    intro _ _ _ h i
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  refine (((width_triangle a b c).tp _ ?_ X).pull hf).congr ?_
  · intro i; fin_cases i <;> simp
  · intro x
    simp [triple,shared,Fin.forall_fin_succ]
    grind

/-! ### Band: delivering data to a site

For network upper bounds where a site requires several inputs at once and
indices are moved among sites.
-/

variable {A B : Type}

variable {L : Layout S X} {s : S} {a : X → A} {p q : ℝ}

namespace Band

end Band

/-! ### Finiteness and closedness -/

end OAI.NumberTheory.Transcendence.Tensor

end
end
end

-- OAI.NumberTheory.Transcendence.Tensor.Robust.TargetPrice
section
/-! Targets trivially have the nominal price, by the price rules. -/

section
namespace OAI.NumberTheory.Transcendence.Tensor

theorem IsTarget.tp {X : Type} {L : Layout Plane X} {Y : X → ℂ} {w : ℝ}
    (h : IsTarget L Y w) : TP L Y w := by
  induction h with
  | wire => exact tp_wire _ _ _
  | triple => exact tp_triple _ _ _ _
  | prod h₁ h₂ i₁ i₂ =>
    have := h₁.finite
    have := h₂.finite
    exact i₁.tmul i₂
  | pi h ih =>
    have := fun i => (h i).finite
    exact TP.tpi ih
  | reindex h e he hU ih =>
    have := h.finite
    exact (ih.pull (f := e) (fun _ _ _ => (he ..).mp)).congr fun _ => (hU _).symm

end OAI.NumberTheory.Transcendence.Tensor

end
end

-- OAI.NumberTheory.Transcendence.Tensor.Robust.Grid
section
/-!
# Grid routing: combinatorics

We give an explicit triangular-grid protocol, as our variant
of the lattice packing and unique routing idea for shared labels
(OpenAI, *Robust Euclidean Tensor Costs and Coefficient Lower Bounds
for Arithmetic Circuits*, in particular section “Correlation with
products of shared labels” and subsection “Shared labels with a
divisible error”). Instead of the parity box and boundary flux,
we can extract straight wires directly by pairing with reflected
triangles.
Here it's convenient to use a full parallelogram, with extra
halo triangles on two sides.

In the ideal configuration there is one variable per face (up
triangle or down triangle). The paths are straight lines along
edges. The signal on a path is constrained to be the difference
“up minus down” at each step. This lets the signal travel the
whole path by purely local rules applied separately at vertices,
given access to triangle sharings.

All path signals can be chosen independently, and determine the
face variables uniquely with a pinning. We give a discrete integration
formula. The variables lie in any abelian group.

In the protocol itself the up triangles are *inputs*, so the
three legs can in fact be independent. Thus we keep a separate
variable for the path signal at each vertex. The constraints are
additive, so uniqueness on ideal configurations also gives uniqueness
when the *difference* of two inputs is ideal.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Robust.Grid

/-! ## Triangles and sides -/

variable {R : ℕ}

theorem edge (c : Cell R) (s : Side) (b : Bool) :
    up c (s.pos b) = down (opp c s) (s.neg b) := by
  cases s <;> cases b <;> rfl

/-! ## Paths -/

namespace Line

theorem bounds (p : Line R) {n : ℕ} (hn : n ≤ p.len) :
    (p.coord n).1 ≤ R ∧ (p.coord n).2 ≤ R := by
  rcases p with ⟨k, _|_|_|_⟩ <;> simp only [len, coord] at * <;> omega

theorem step (p : Line R) (i : Fin p.len) (b : Bool) :
    shift (p.coord (endpoint i b)) = up (p.cell i) (p.side.pos b) := by
  rcases p with ⟨k, _|_|_|_⟩ <;> cases b <;> rfl

theorem cover (c : Cell R) (s : Side) :
    ∃ (p : Line R) (i : Fin p.len), p.cell i = c ∧ p.side = s := by
  rcases c with ⟨a, b⟩
  cases s with
  | h => exact ⟨(b, .h), a, rfl, rfl⟩
  | v => exact ⟨(a, .v), b, rfl, rfl⟩
  | d =>
    by_cases h : a.val ≤ b.val
    · let k : Fin R := ⟨b.val - a.val, by omega⟩
      refine ⟨(k, .upper), ⟨a.val, ?_⟩, ?_, rfl⟩
      · simp only [len, k]
        omega
      · simp [cell, k, Fin.ext_iff]
        omega
    · let k : Fin R := ⟨R + b.val - a.val, by omega⟩
      refine ⟨(k, .lower), ⟨b.val, ?_⟩, ?_, rfl⟩
      · simp only [len, k]
        omega
      · simp [cell, k, Fin.ext_iff]
        omega

theorem key_injective : Function.Injective (fun p : Line R => (p.side, p.idx)) := by
  rintro ⟨k, _|_|_|_⟩ ⟨j, _|_|_|_⟩ <;>
    simp [side, idx, Tag.side] <;> omega

end Line

theorem Line.intercept_cell (p : Line R) (i : Fin p.len) :
    intercept (p.cell i) p.side = p.idx := by
  rcases p with ⟨k, _|_|_|_⟩ <;>
    simp [cell, side, Tag.side, intercept, idx] <;> omega

/-! ## Face potentials -/

variable {A : Type}

/-- Assign arbitrary signals to the paths. We can integrate them:
make each the up-minus-down difference across every step. -/
theorem integrate [NeZero R] [AddCommGroup A] (w : Line R → A) :
    ∃ (u : Cell R → A) (v : Down R → A), u origin = 0 ∧
      ∀ (p : Line R) (i : Fin p.len),
        u (p.cell i) - v (opp (p.cell i) p.side) = w p := by
  let f := Function.extend (fun p : Line R => (p.side, p.idx)) w (fun _ => 0)
  let F (s : Side) (n : ℕ) := ∑ i ∈ Finset.range n, f (s, i)
  have shiftF (s n) : F s (n + 1) = F s n + f (s, n) :=
    Finset.sum_range_succ _ _
  -- The horizontal, vertical, and diagonal families contribute
  -- separately, each with a cumulative sum.
  let u (c : Cell R) :=
    F .h (c.2.val + 1) - F .v c.1.val - F .d (intercept c .d)
  let v (d : Down R) :=
    F .h d.val.2.val - F .v d.val.1.val -
      F .d (R + d.val.2.val - d.val.1.val)
  have huv (c : Cell R) (s : Side) :
      u c - v (opp c s) = f (s, intercept c s) := by
    cases s <;> simp only [u, v, opp, neighbor, intercept, Fin.val_castSucc, Fin.val_succ]
    · rw [shiftF]
      abel
    · rw [shiftF .v, ← add_assoc R, Nat.add_sub_add_right]
      abel
    · rw [show R + (c.2.val + 1) - c.1.val = R + c.2.val - c.1.val + 1 by omega, shiftF .d]
      abel
  refine ⟨fun c => u c - u origin, fun d => v d - u origin, sub_self _, ?_⟩
  intro p i
  rw [sub_sub_sub_cancel_right, huv, Line.intercept_cell]
  exact Line.key_injective.extend_apply ..

/-- Zero differences mean both potentials are constant. -/
theorem rigid [NeZero R] (u : Cell R → A) (v : Down R → A)
    (he : ∀ (p : Line R) (i : Fin p.len),
      u (p.cell i) = v (opp (p.cell i) p.side)) :
    (∀ c, u c = u origin) ∧ (∀ d, v d = u origin) := by
  have h (c s) : u c = v (opp c s) := by
    obtain ⟨p, i, rfl, rfl⟩ := Line.cover c s
    exact he p i
  suffices hu : ∀ c, u c = u origin by
    refine ⟨hu, ?_⟩
    rintro ⟨d, c, s, rfl⟩
    exact (h c s).symm.trans (hu c)
  cases R with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ r =>
    rintro ⟨i, j⟩
    induction i using Fin.induction with
    | succ i ih =>
      rw [← ih, h _ .d, h (_, _) .v]
      rfl
    | zero =>
      induction j using Fin.induction with
      | zero => rfl
      | succ j ih =>
        rw [← ih, h _ .h, h (_, _) .d]
        rfl

/-! ## Protocol variables -/

theorem read_diag (l : Leg) (x : A) : l.read (diag x) = x := by cases l <;> rfl

theorem Leg.read_sub [Sub A] (l : Leg) (x y : Tri A) :
    l.read (x - y) = l.read x - l.read y := by cases l <;> rfl

theorem Diagonal.diag_fst {t : Tri A} (h : Diagonal t) : diag t.1 = t :=
  Prod.ext rfl (Prod.ext h.1 h.2)

theorem Diagonal.read {t : Tri A} (h : Diagonal t) (l : Leg) :
    l.read t = t.1 :=
  (congrArg l.read h.diag_fst).symm.trans (read_diag l _)

theorem Diagonal.sub [Sub A] {t t' : Tri A} (h : Diagonal t) (h' : Diagonal t') :
    Diagonal (t - t') :=
  ⟨congrArg₂ _ h.1 h'.1, congrArg₂ _ h.2 h'.2⟩

variable [AddCommGroup A] [NeZero R]

namespace Valid

variable {x x' : Input R A} {z z' : Output R A} {a a' : Aux R A}

theorem sub (h : Valid x z a) (h' : Valid x' z' a') :
    Valid (x - x') (z - z') (a - a') := by
  refine ⟨⟨?_, ?_⟩, fun d => (h.2.1 d).sub (h'.2.1 d), fun p =>
    ⟨congrArg₂ _ (h.2.2 p).1 (h'.2.2 p).1, congrArg₂ _ (h.2.2 p).2 (h'.2.2 p).2⟩⟩
  · exact sub_eq_zero.mpr (h.1.1.trans h'.1.1.symm)
  · intro p i b
    have m := h.1.2 p i b
    have m' := h'.1.2 p i b
    unfold Match at *
    simp only [Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Leg.read_sub, m, m']
    abel

theorem step (h : Valid x z a) (hx : Ideal x)
    (p : Line R) (i : Fin p.len) (b : Bool) :
    a.2 p (Line.endpoint i b) =
      (x (p.cell i)).1 - (a.1 (opp (p.cell i) p.side)).1 := by
  have m := h.1.2 p i b
  rw [Match, (hx _).read, (h.2.1 _).read] at m
  exact m

theorem signal (h : Valid x z a) (hx : Ideal x)
    (p : Line R) (j : Fin (p.len + 1)) :
    a.2 p j = (z p.1 p.2).1 :=
  Fin.induction (h.2.2 p).1.symm
    (fun i ih => (h.step hx p i true).trans ((h.step hx p i false).symm.trans ih))
    j

theorem sound (h : Valid x z a) (hx : Ideal x) : Paired z :=
  fun k t => ((h.2.2 (k, t)).2.trans (h.signal hx _ _)).symm

theorem ker (h : Valid x 0 a) (hx : Ideal x) : x = 0 ∧ a = 0 := by
  obtain ⟨hu, hv⟩ := rigid (fun c => (x c).1) (fun d => (a.1 d).1) fun p i =>
    sub_eq_zero.mp ((h.step hx p i false).symm.trans (h.signal hx p _))
  refine ⟨?_, Prod.ext ?_ (funext fun p => funext fun j => h.signal hx p j)⟩
  · funext c
    rw [← (hx c).diag_fst, hu, h.1.1]
    rfl
  · funext d
    rw [← (h.2.1 d).diag_fst, hv, h.1.1]
    rfl

theorem complete (hz : Paired z) : ∃ x a, Ideal x ∧ Valid x z a := by
  let w (p : Line R) := (z p.1 p.2).1
  obtain ⟨u, v, hpin, huv⟩ := integrate w
  refine ⟨fun c => diag (u c), (fun d => diag (v d), fun p _ => w p),
    (fun _ => ⟨rfl, rfl⟩), ⟨hpin, ?_⟩, (fun _ => ⟨rfl, rfl⟩),
    fun p => ⟨rfl, (hz p.1 p.2).symm⟩⟩
  intro p i b
  simp only [Match, read_diag, huv]

end Valid
end OAI.NumberTheory.Transcendence.Tensor.Robust.Grid

end
end
end

-- OAI.NumberTheory.Transcendence.Tensor.Robust.Final
section
/-!
# Robust label pricing

We finish the proof by pricing the triangular grid protocol.

## Roadmap

* `Spec`: theorem interface `RobustPrice`, for targets built from
  wire and triangle labels.
* `BlockSpec`: the upstream wire obstruction we use. This rules
  out modular approximation at unbounded precision (with arbitrarily
  small entropy) and with a saving in price.
* `AmplifierSpec`: the geometric interface. We use R times as
  many tiles as output copies; each tile is scaled down by R. We want
  to pass any price saving on tiles to the outputs, and meanwhile
  amplify both error exponents.
* `Table`, `TablePush`, `AmplifyPrice`: the error and price analysis.
  The row/column estimates let us use linear charges for the two
  exponents. This reduces the problem entirely to the geometric interface.
* `Labels`: packs single-label grid constructions into full amplifiers.
* `Grid`: triangular grid routing by discrete integration (and
  reference for the inspiration).
* Here: an R-by-R grid transmits along R wires in each of four families.
  The grid lies in a bounded patch; the output wires are much longer,
  extending out far in both directions. We pay for connector wires
  between grid and outside endpoints, and for the protocol's auxiliary
  triangles. Per output copy, the connectors save twice the triangle
  cost and the auxiliaries cost once the triangle cost, up to errors.
  Hence the output wire price allows paying for everything including
  the tile (up to an arbitrarily small error).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor
namespace Robust.Label

open Grid

/-! ## Lattice geometry -/

variable (t : Label) {R : ℕ}

theorem perim :
    perim3 t.x t.y t.z = (‖t.u‖ + ‖t.v‖ + ‖t.u + t.v‖) / 2 := by
  rw [show t.u + t.v = t.z - t.x by unfold u v; abel,
    perim3, dist_comm t.x, dist_comm t.y t.z]
  simp only [dist_eq_norm, u, v]

theorem cost_nn : 0 ≤ t.cost := by
  rw [cost, perim]
  have := bits_nonneg t.A
  positivity

variable (o : Plane)

theorem site_up (c : Cell R) (l : Leg) :
    t.site R o (up c l) = t.place o c (t.corner l) := by
  cases l <;> simp only [site, up, place, offset, corner, u, v] <;>
    push_cast <;> module

theorem perim_down (d : Down R) :
    perim3 (t.downSite o d .a) (t.downSite o d .b) (t.downSite o d .c) =
      (R : ℝ)⁻¹ * perim3 t.x t.y t.z := by
  let p := t.downSite o d
  have e₁ : p .b - p .a = (R : ℝ)⁻¹ • t.v := by
    simp only [p, downSite, down, site, offset]
    push_cast
    module
  have e₂ : p .c - p .b = (R : ℝ)⁻¹ • t.u := by
    simp only [p, downSite, down, site, offset]
    push_cast
    module
  have e₃ : p .c - p .a = (R : ℝ)⁻¹ • (t.u + t.v) := by
    rw [smul_add, ← e₁, ← e₂]
    abel
  change perim3 (p .a) (p .b) (p .c) = _
  rw [perim, perim3, dist_comm (p .a), dist_comm (p .b) (p .c)]
  have hn : 0 ≤ (R : ℝ)⁻¹ := by positivity
  simp only [dist_eq_norm, e₁, e₂, e₃, norm_smul, Real.norm_of_nonneg hn]
  ring

theorem site_shift (R : ℕ) (p : Point) :
    t.site R o (shift p) = t.offset R p.1 p.2 + o + (R : ℝ)⁻¹ • t.x := by
  simp only [site, shift, offset]
  push_cast
  module

theorem displacement (p : Line R) (i : ℕ) :
    t.track o p i - t.track o p 0 =
      ((R : ℝ)⁻¹ * i) • t.dir p.side := by
  simp only [track, site_shift, add_sub_add_right_eq_sub]
  rcases p with ⟨k, _|_|_|_⟩ <;>
    simp only [Line.coord, offset, Line.side, Tag.side, dir] <;>
    push_cast <;> module

theorem track_le {C : ℝ} (ho : ‖o‖ ≤ C) (hR : 0 < R) (p : Line R)
    {i : ℕ} (hi : i ≤ p.len) :
    ‖t.track o p i‖ ≤ t.bound C := by
  obtain ⟨h₁, h₂⟩ := p.bounds hi
  rw [track, site_shift, bound]
  apply (norm_add_le ..).trans
  refine add_le_add ((norm_add_le ..).trans
    (add_le_add (t.norm_offset_le hR h₁ h₂) ho)) ?_
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (by exact_mod_cast hR))

/-! ## Pricing the protocol -/

theorem diag_support (x : Tri t.A) : t.tensor x ≠ 0 ↔ Diagonal x := by
  simp [tensor, triple, Diagonal]

theorem in_good (x : Input R t.A) :
    (∀ c, t.tensor (x c) ≠ 0) ↔ Ideal x :=
  forall_congr' fun _ => t.diag_support _

variable (f : Side → Plane)

theorem out_good (z : Output R t.A) :
    (∀ k, (t.wires f).tensor ℂ (z k) ≠ 0) ↔ Paired z := by
  constructor
  · intro h k i
    have hi := tpi_ne_zero.mp (h k) i
    change wire t.A ℂ (z k i) ≠ 0 at hi
    simpa [wire] using hi
  · intro h k
    apply tpi_ne_zero.mpr
    intro i
    change wire t.A ℂ (z k i) ≠ 0
    simpa [wire] using h k i

theorem at_signal (p : Line R) (j : Fin (p.len + 1)) :
    (t.protocol R o f).At (t.track o p j) (fun x => x.2.2 p j) :=
  fun _ _ h => h.2.2 p j rfl

theorem at_up (c : Cell R) (l : Leg) :
    (t.protocol R o f).At (t.site R o (up c l))
      (fun x => l.read (x.1.1 c)) := by
  rw [site_up]
  intro _ _ h
  have he := h.1.1 c _ rfl
  cases l
  · exact he.1 rfl
  · exact he.2.1 rfl
  · exact he.2.2 rfl

theorem at_down (d : Down R) (l : Leg) :
    (t.protocol R o f).At (t.site R o (down d l))
      (fun x => l.read (x.2.1 d)) := by
  intro _ _ h
  have he := h.2.1 d
  cases l
  · exact he.1 rfl
  · exact he.2.1 rfl
  · exact he.2.2 rfl

theorem pays_match (p : Line R) (i : Fin p.len) (b : Bool) :
    Pays (t.protocol R o f) (fun x => Match x.1.1 x.2 p i b) 0 := by
  apply Pays.site (t.track o p (Line.endpoint i b))
  intro x y h
  have hs := t.at_signal o f p _ x y h
  rw [track, p.step] at h
  have hu := t.at_up o f _ _ x y h
  rw [edge] at h
  have hd := t.at_down o f _ _ x y h
  simp only [Match, hs, hu, hd]

theorem pays_down (d : Down R) :
    Pays (t.protocol R o f) (fun x => Diagonal (x.2.1 d)) ((R : ℝ)⁻¹ * t.cost) := by
  have h : Pays (t.downLayout o d) Diagonal ((R : ℝ)⁻¹ * t.cost) := by
    rw [cost, ← mul_assoc, ← t.perim_down o d]
    unfold Pays downLayout
    apply (tp_triple _ _ _ t.A).congr
    intro x
    unfold triple ind
    by_cases hx : Diagonal x
    · exact (if_pos hx).trans (if_pos hx).symm
    · exact (if_neg hx).trans (if_neg hx).symm
  exact h.pull fun _ _ _ he => he.2.1 d

theorem pays_connect (p : Line R) :
    Pays (t.protocol R o f) (fun x =>
      (x.1.2 p.1 p.2).1 = x.2.2 p 0 ∧
      (x.1.2 p.1 p.2).2 = x.2.2 p (Fin.last _)) (t.connector o f p * bits t.A) := by
  rw [connector, add_mul]
  apply Pays.both
  · exact Pays.eq (fun _ _ h => (h.1.2 p.1 p.2).1 rfl) (t.at_signal o f p 0)
  · exact Pays.eq (fun _ _ h => (h.1.2 p.1 p.2).2 rfl) (t.at_signal o f p (Fin.last _))

theorem pays_all_down :
    Pays (t.protocol R o f) (fun x => ∀ d, Diagonal (x.2.1 d)) (t.auxCost R) := by
  classical
  refine (Pays.all (t.pays_down o f)).mono ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, auxCost]
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg (by positivity) t.cost_nn)
  have hd : Fintype.card (Down R) ≤ Fintype.card (Cell (R + 1)) :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  simp only [Cell, Fintype.card_prod, Fintype.card_fin] at hd
  rw [sq]
  exact_mod_cast hd

theorem pays_protocol [NeZero R] :
    Pays (t.protocol R o f) (fun x => Valid x.1.1 x.1.2 x.2) (t.totalCost R o f) := by
  rw [totalCost, ← zero_add (t.auxCost R + _)]
  apply Pays.both
  · apply Pays.both_zero
    · apply Pays.site
      exact (t.at_up o f (R := R) origin .a).then_apply (· = 0)
    · exact Pays.all_zero fun p => Pays.all_zero fun i =>
        Pays.all_zero fun b => t.pays_match o f p i b
  · exact (t.pays_all_down o f).both (Pays.all (t.pays_connect o f))

theorem extract [NeZero R] {δ : ℝ}
    (hc : t.totalCost R o f ≤ ((t.wires f).cost - t.cost + δ) * R) :
    t.Extract (t.wires f) δ (t.place (R := R) o) (Fin R) := by
  unfold Extract
  rw [Fintype.card_fin]
  refine CanRoute.mono ?_ hc
  change CanRoute (t.inLayout R o) (fun x => ∀ c, t.tensor (x c) ≠ 0)
    (fun x y => ∀ c, t.tensor ((x - y) c) ≠ 0)
    (t.outLayout R f) (fun z => ∀ k, (t.wires f).tensor ℂ (z k) ≠ 0) _
  simp only [in_good, out_good]
  refine CanRoute.additive (N := t.auxLayout R o)
    (fun x => Valid x.1.1 x.1.2 x.2) (t.pays_protocol o f)
    (fun _ _ => Valid.sub)
    (fun _ _ _ hx h => h.sound hx)
    (fun _ => Valid.complete)
    (fun _ _ hx h => h.ker hx)
    (fun _ => ⟨rfl, rfl⟩)
    (fun _ _ => id)

/-! ## The wire length estimate -/

/-- With endpoints far away in direction ±d, the connectors
save the length traversed along d up to an arbitrarily small
error, uniformly on bounded patches. -/
theorem extend_far (d : Plane) (B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : Plane, ∀ (x y : Plane) (s : ℝ),
      ‖x‖ ≤ B → ‖y‖ ≤ B → y - x = s • d →
      dist (-p) x + dist p y ≤ dist (-p) p - s * ‖d‖ + ε := by
  obtain ⟨M, hM, hB⟩ : ∃ M : ℝ, 0 < M ∧ B^2 ≤ M * ε :=
    ⟨_, show 0 < B^2 / ε + 1 by positivity, (div_le_iff₀ hε).mp (by linarith)⟩
  obtain ⟨p, hp, hpd⟩ : ∃ p : Plane, ‖p‖ = M ∧ inner ℝ p d = M * ‖d‖ := by
    by_cases hd : d = 0
    · simpa [hd] using exists_norm_eq Plane hM.le
    refine ⟨(M / ‖d‖) • d, ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (by positivity),
        div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hd)]
    · rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
        div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hd)]
  refine ⟨p, ?_⟩
  intro x y s hx hy he
  have len : dist (-p) p = 2 * M := by
    rw [dist_comm, dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ, norm_smul, hp]
    norm_num
  have proj : inner ℝ p y - inner ℝ p x = s * (M * ‖d‖) := by
    rw [← inner_sub_right, he, real_inner_smul_right, hpd]
  rw [len, dist_comm (-p) x, dist_eq_norm, dist_eq_norm, sub_neg_eq_add, add_comm x p]
  apply le_of_mul_le_mul_left _ hM
  have add := norm_add_sq_real p x
  have sub := norm_sub_sq_real p y
  rw [hp] at add sub
  linarith only [add, sub, proj, hB,
    pow_le_pow_left₀ (norm_nonneg _) hx 2,
    pow_le_pow_left₀ (norm_nonneg _) hy 2,
    sq_nonneg (M - ‖p + x‖), sq_nonneg (M - ‖p - y‖)]

private theorem sum_tag (g : Tag → ℝ) :
    ∑ i, g i = g .h + g .v + g .upper + g .lower := by
  rw [show (Finset.univ : Finset Tag) = {.h, .v, .upper, .lower} by
    ext i; cases i <;> simp]
  simp [add_assoc]

theorem sum_run (k : Fin R) :
    ∑ i, t.run (k, i) = 2 * perim3 t.x t.y t.z := by
  have hR : 0 < (R : ℝ) := by exact_mod_cast (Nat.zero_le _).trans_lt k.isLt
  rw [sum_tag, perim]
  simp only [run, Line.len, Line.side, Tag.side, dir]
  rw [Nat.cast_sub k.isLt.le]
  field_simp
  ring

theorem connector_budget {ε : ℝ}
    (h : ∀ p : Line R, t.connector o f p ≤ length f p.2 - t.run p + ε) :
    ∑ p : Line R, t.connector o f p * bits t.A ≤
      ((t.wires f).cost - 2 * t.cost + 4 * ε * bits t.A) * R := by
  have he : ∑ _ : Tag, ε = 4 * ε := by rw [sum_tag]; ring
  have hw : (∑ i, length f i) * bits t.A = (t.wires f).cost := by
    rw [Finset.sum_mul]
    rfl
  rw [Fintype.sum_prod_type, mul_comm _ (R : ℝ)]
  conv_rhs =>
    rw [← Fintype.card_fin R, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_le_sum fun k _ => ?_
  apply (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (h (k, i)) (bits_nonneg _)).trans
  dsimp only
  rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    sum_run, he, ← hw, cost]
  exact le_of_eq (by ring)

/-! ## Finishing -/

open Filter

theorem aux_budget {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ R in atTop, t.auxCost R ≤ (t.cost + δ) * R := by
  obtain ⟨k, hk⟩ := exists_nat_gt (3 * t.cost / δ)
  filter_upwards [eventually_ge_atTop k, eventually_ge_atTop 1] with R hR h1
  have h : 3 * t.cost ≤ R * δ := (div_le_iff₀ hδ).mp
    (hk.le.trans (by exact_mod_cast hR))
  have h1' : 1 ≤ (R : ℝ) := by exact_mod_cast h1
  have hpos : 0 < (R : ℝ) := zero_lt_one.trans_le h1'
  rw [auxCost]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right h hpos.le,
    mul_le_mul_of_nonneg_right h1' t.cost_nn]

theorem hasGrid : t.HasGrid := by
  intro δ hδ C _
  let ε := (δ / 2) / (4 * bits t.A + 1)
  have hn := bits_nonneg t.A
  have hε : 0 < ε := by unfold ε; positivity
  have he : 4 * ε * bits t.A ≤ δ / 2 := by
    have e : ε * (4 * bits t.A + 1) = δ / 2 := div_mul_cancel₀ _ (by positivity)
    linarith only [e, hε]
  choose f hf using fun s => extend_far (t.dir s) (t.bound C) hε
  refine ⟨t.wires f, ?_⟩
  filter_upwards [t.aux_budget (half_pos hδ), eventually_gt_atTop 0] with R haux hR
  intro o ho
  have : NeZero R := ⟨hR.ne'⟩
  apply extract
  have hconn (p : Line R) : t.connector o f p ≤ length f p.2 - t.run p + ε :=
    hf p.side _ _ _
      (t.track_le o ho hR p (Nat.zero_le _))
      (t.track_le o ho hR p le_rfl)
      (t.displacement o p p.len)
  apply (add_le_add haux (t.connector_budget o f hconn)).trans
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith only [he]) (by positivity)

end Robust.Label

open Robust

/-- Amplification with separation in each support coset. -/
theorem Robust.Book.amplifies (b : Book) :
    Amplifies b.layout b.tensor b.Similar b.cost :=
  b.amplifies_of_hasGrid Label.hasGrid

end OAI.NumberTheory.Transcendence.Tensor

end
end
end

-- OAI.NumberTheory.Transcendence.Tensor.Robust.NoisyPrice
section
/-! # Robust pricing around noisy targets

Convert a constant-error approximation into an exponentially
good one in powers via signed permutations and sparse averaging.
The same operation upgrades any alleged modular approximation,
provided (as in our application) we are allowed an initial
scaling. We take the real part to work with ordinary integers.

See `Twirl` for background and references.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Robust

open scoped Classical BigOperators ComplexConjugate
open Filter

variable {X : Type} [Fintype X]

section Sample

variable {S : Type} [Fintype S] [Nonempty S]
  {f : S → X → ℂ} {m : X → ℂ}

theorem energy_translate (hm : ∀ x, 𝔼 s, f s x = m x) (U : X → ℂ) :
    𝔼 s, energy (f s + U) =
      energy (m + U) + (𝔼 s, energy (f s)) - energy m := by
  simp only [energy, Finset.expect_sum_comm, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  simp only [Pi.add_apply, Complex.sq_norm, Complex.normSq_add, Finset.expect_add_distrib,
    Fintype.expect_const, ← Finset.mul_expect, ← Complex.re_expect, ← Finset.expect_mul, hm]
  ring

theorem energy_expect_le (hm : ∀ x, 𝔼 s, f s x = m x) :
    energy m ≤ 𝔼 s, energy (f s) := by
  rw [← sub_nonneg, ← zero_add (𝔼 s, energy (f s))]
  nth_rw 2 [show 0 = energy (m + -m) by simp [energy]]
  rw [← energy_translate hm]
  exact Finset.expect_nonneg (fun (_ : S) _ => energy_nonneg _)

/-- Mean-square approximation to the mean, in unnormalized form. -/
theorem exists_sample (hm : ∀ x, 𝔼 s, f s x = m x) (k : ℕ) :
    ∃ v : Fin k → S,
      energy ((∑ i, f (v i)) - k • m) ≤ k * 𝔼 s, energy (f s) := by
  induction k with
  | zero => exact ⟨Fin.elim0, by simp [energy]⟩
  | succ k ih =>
    obtain ⟨v, hv⟩ := ih
    let U := (∑ i, f (v i)) - k • m - m
    have hs : 𝔼 s, energy (f s + U) ≤ ((k+1 : ℕ) : ℝ) * 𝔼 s, energy (f s) := by
      rw [energy_translate hm, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      simp only [U, add_sub_cancel]
      linarith only [hv, energy_nonneg m]
    obtain ⟨s, _, hs⟩ := Finset.exists_le_of_expect_le Finset.univ_nonempty hs
    refine ⟨Fin.cons s v, ?_⟩
    rw [Fin.sum_univ_succ, add_smul, one_smul]
    simpa [U, ← sub_sub, add_sub_assoc] using hs

end Sample

/-! ## Scaling a noisy target

Take the n-th power, normalizing by its (large enough) projection
coefficient and also scaling down by the sample count. Use the real
part, which doesn't hurt the error bound.
-/

def realPart (T : X → ℂ) : X → ℂ := fun x => (T x).re

theorem energy_realPart (T : X → ℂ) : energy (realPart T) ≤ energy T :=
  Finset.sum_le_sum fun x _ => by
    rw [realPart, Complex.norm_real]
    exact pow_le_pow_left₀ (norm_nonneg _) (Complex.abs_re_le_norm _) _

namespace Twirl

variable [AddCommGroup X] (H : AddSubgroup X)
  {U Y : X → ℂ}

theorem coeff_target (hind : Y = fun x => ind (x ∈ H)) : coeff H Y = 1 := by
  simp [coeff, hind, ind]

theorem coeff_sub (T U : X → ℂ) : coeff H (T-U) = coeff H T - coeff H U :=
  Finset.expect_sub_distrib ..

theorem coeff_realPart (T : X → ℂ) :
    coeff H (realPart T) = (coeff H T).re := by
  simp [coeff, realPart, Complex.re_expect, Complex.ofReal_expect]

theorem coeff_smul (c : ℂ) (T : X → ℂ) :
    coeff H (c • T) = c * coeff H T :=
  (Finset.mul_expect ..).symm

theorem coeff_pow (T : X → ℂ) (n : ℕ) :
    coeff (many H (Fin n)) (tpow T n) = (coeff H T)^n := by
  unfold coeff
  rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card]
  rw [Finset.card_univ, many_card, Fintype.card_fin, Nat.cast_pow, Finset.card_univ, div_pow]
  congr 1
  let f := fun (_ : Fin n) (x : H) => T x
  have e : (∑ x : many H (Fin n), tpow T n x.val) = ∏ i, ∑ x, f i x := by
    rw [Fintype.prod_sum f]
    exact Fintype.sum_equiv (manyEquiv ..) _ _ (fun _ => rfl)
  simpa [f] using e

theorem one_le_energy (hind : Y = fun x => ind (x ∈ H)) :
    1 ≤ energy Y := by
  rw [hind, energy_ind]
  exact_mod_cast Fintype.card_pos (α := H)

theorem energy_projection (hind : Y = fun x => ind (x ∈ H)) (T : X → ℂ) :
    ‖coeff H T‖ ^ 2 * energy Y ≤ energy T := by
  have hm (x : X) :
      𝔼 s : Seed H, run H s T x = (coeff H T • Y) x := by
    rw [hind, expect_run]; rfl
  simpa only [energy_smul, energy_run, Fintype.expect_const] using energy_expect_le hm

theorem coeff_lower (hind : Y = fun x => ind (x ∈ H))
    (herr : 4 * energy (U - Y) ≤ energy Y) : 1/2 ≤ ‖coeff H U‖ := by
  have hy : 0 < energy Y := zero_lt_one.trans_le (one_le_energy H hind)
  have hp := energy_projection H hind (U - Y)
  rw [coeff_sub, coeff_target H hind] at hp
  have hd : ‖coeff H U - 1‖ ≤ 1/2 := by
    apply le_of_sq_le_sq _ (by norm_num)
    apply (mul_le_mul_iff_left₀ hy).mp
    linarith only [hp, herr]
  linarith [norm_sub_norm_le (1 : ℂ) (coeff H U), norm_sub_rev (1 : ℂ) (coeff H U),
    norm_one (α := ℂ)]

/-- A rough energy bound after normalization. -/
theorem energy_normalized (hind : Y = fun x => ind (x ∈ H))
    (herr : 4 * energy (U - Y) ≤ energy Y) :
    ‖coeff H U‖⁻¹ ^ 2 * energy U ≤ 16 * energy Y := by
  have hi : ‖coeff H U‖⁻¹ ≤ 2 := by
    simpa using one_div_le_one_div_of_le (by norm_num) (coeff_lower H hind herr)
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hi 2) (energy_nonneg U)).trans
  have ha := energy_add (U - Y) Y
  rw [sub_add_cancel] at ha
  linarith only [ha, herr, energy_nonneg Y]

def samples (n : ℕ) : ℕ := 2^(10*n)

theorem samples_pos (n : ℕ) : 0 < samples n := pow_pos (by decide) _

structure Scaled (V Y : X → ℂ) (n : ℕ) : Prop where
  mass : (samples n : ℂ) * coeff H V = 1
  bound : samples n * energy V ≤ ((2 : ℝ)^(6*n))⁻¹ * energy Y

theorem exists_scale (hind : Y = fun x => ind (x ∈ H))
    (herr : 4 * energy (U - Y) ≤ energy Y) (n : ℕ) :
    ∃ c : ℂ, Scaled (many H (Fin n)) (realPart (c • tpow U n)) (tpow Y n) n := by
  have hk : 0 < (samples n : ℝ) := by exact_mod_cast samples_pos n
  have hp : 0 < ‖coeff H U‖ := (by norm_num : (0 : ℝ) < 1/2).trans_le
    (coeff_lower H hind herr)
  refine ⟨(samples n : ℂ)⁻¹ * (coeff H U)⁻¹ ^ n, ?_, ?_⟩
  · rw [coeff_realPart, coeff_smul, coeff_pow, mul_assoc, ← mul_pow,
      inv_mul_cancel₀ (norm_pos_iff.mp hp), one_pow, mul_one]
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_re,
      ← Complex.ofReal_mul, mul_inv_cancel₀ hk.ne', Complex.ofReal_one]
  · apply (mul_le_mul_of_nonneg_left (energy_realPart _) hk.le).trans
    rw [energy_smul, norm_mul, norm_inv, Complex.norm_natCast, norm_pow, norm_inv,
      energy_pow, energy_pow]
    calc
      _ = (samples n : ℝ)⁻¹ * (‖coeff H U‖⁻¹ ^ 2 * energy U)^n := by
        rw [mul_pow, mul_pow _ _ n, pow_right_comm _ 2 n]
        field_simp
      _ ≤ (samples n : ℝ)⁻¹ * (16 * energy Y)^n := by
        gcongr 2
        · exact mul_nonneg (sq_nonneg _) (energy_nonneg _)
        · exact energy_normalized H hind herr
      _ = _ := by
        simp only [samples, pow_mul, Nat.cast_pow, Nat.cast_ofNat, ← inv_pow, ← mul_pow]
        congr 1
        ring

/-- Sparse twirl sum close to the target. -/
theorem Scaled.sparse (hind : Y = fun x => ind (x ∈ H))
    {V : X → ℂ} {n : ℕ} (h : Scaled H V Y n) :
    ∃ v : Fin (samples n) → Seed H,
      energy ((∑ i, run H (v i) V) - Y) ≤ ((2 : ℝ)^(6*n))⁻¹ * energy Y := by
  have hm (x : X) :
      𝔼 s : Seed H, run H s V x = (coeff H V • Y) x := by
    rw [hind, expect_run]; rfl
  obtain ⟨v, he⟩ := exists_sample hm (samples n)
  simp only [energy_run, Fintype.expect_const] at he
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, h.mass, one_smul] at he
  exact ⟨v, he.trans h.bound⟩

/-! ## Transport modular approximations through twirling -/

def packet {n : ℕ} (v : Fin (samples n) → Seed H) :
    (X → ℂ) →ₗ[ℂ] (X → ℂ) :=
  ∑ i, run H (v i)

omit [Fintype X] in
theorem packet_apply {n : ℕ} (v : Fin (samples n) → Seed H) (T : X → ℂ) (x : X) :
    packet H v T x = ∑ i, run H (v i) T x := by
  rw [packet, LinearMap.sum_apply, Finset.sum_apply]

variable {n : ℕ} (v : Fin (samples n) → Seed H)

theorem packet_energy (T : X → ℂ) :
    energy (packet H v T) ≤ ((samples n : ℝ) * ∑ x, ‖T x‖)^2 := by
  have he : (∑ x, ‖packet H v T x‖) ≤ (samples n : ℝ) * ∑ x, ‖T x‖ := by
    simp_rw [packet_apply]
    apply (Finset.sum_le_sum (fun _ _ => norm_sum_le ..)).trans
    rw [Finset.sum_comm]
    simp only [run_apply, norm_mul, AddChar.norm_apply, mul_one]
    conv_rhs =>
      rw [← nsmul_eq_mul, ← Fintype.card_fin (samples n), ← Finset.card_univ, ← Finset.sum_const]
    exact le_of_eq <| Finset.sum_congr rfl fun i _ =>
      Equiv.sum_comp (Equiv.addRight (v i).1.val) (fun x => ‖T x‖)
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) he 2)
  rw [sq, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro x hx
  rw [sq]
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun _ _ => norm_nonneg _) hx)
    (norm_nonneg _)

theorem packet_approx (hind : Y = fun x => ind (x ∈ H))
    (hn : 0 < n)
    {V : X → ℂ} (h : Scaled H V Y n)
    {Z D : X → ℂ} (he : ∑ x, ‖V x - Z x - D x‖ ≤ ((2 : ℝ)^(20*n))⁻¹) :
    ∃ v : Fin (samples n) → Seed H,
      energy (Y - packet H v Z - packet H v D) ≤ (((2 : ℝ)^n)⁻¹)^2 * energy Y := by
  obtain ⟨v, hv⟩ := h.sparse H hind
  refine ⟨v, ?_⟩
  rw [← LinearMap.sum_apply] at hv
  change energy (packet H v V - Y) ≤ _ at hv
  have hd : energy (packet H v (V-Z-D)) ≤ ((2 : ℝ)^(6*n))⁻¹ * energy Y := by
    apply (packet_energy ..).trans
    apply (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left he (by positivity)) 2).trans
    apply le_trans _ (le_mul_of_one_le_right (by positivity) (one_le_energy H hind))
    rw [samples, Nat.cast_pow, Nat.cast_ofNat]
    simp only [pow_mul, ← inv_pow, ← mul_pow]
    rw [pow_right_comm _ n 2]
    exact pow_le_pow_left₀ (by positivity) (by norm_num) _
  rw [show Y - packet H v Z - packet H v D =
        packet H v (V-Z-D) - (packet H v V - Y) by rw [map_sub, map_sub]; abel]
  apply (energy_sub ..).trans
  apply (mul_le_mul_of_nonneg_left (add_le_add hd hv) (by norm_num)).trans
  rw [← two_mul, ← mul_assoc, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (energy_nonneg _)
  calc
    _ ≤ (2*2 : ℝ)^n * (2^(6*n))⁻¹ :=
      mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) hn.ne') (by positivity)
    _ ≤ _ := by
      rw [pow_mul, ← inv_pow, ← mul_pow, ← inv_pow (2:ℝ) n, pow_right_comm _ n 2]
      exact pow_le_pow_left₀ (by positivity) (by norm_num) _

omit [Fintype X] in
theorem packet_divisible {L : Layout Plane X} (hb : Binary L)
    {T : X → ℂ} {d : ℤ} (h : ∀ x, DivBy (T x) d) (x : X) :
    DivBy (packet H v T x) d := by
  rw [packet_apply]
  exact DivBy.sum fun _ _ => divisible H hb _ h _

/-- Transportation costs sampling entropy times width. -/
theorem packet_tp {L : Layout Plane X} (hb : Binary L)
    (hw : Width L.supp 100) {T : X → ℂ} {p : ℝ} (h : TP L T (p * n)) :
    TP L (packet H v T) ((p + 1000) * n) := by
  refine ((TP.sum hw (fun i => tp H hb (v i) h)).congr
    (fun x => (packet_apply H v T x).symm)).mono ?_
  rw [bits_eq, Fintype.card_fin, samples, Nat.cast_pow, Nat.cast_ofNat,
    Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
  push_cast
  exact le_of_eq (by ring)

end Twirl

/-! ## Application to books -/

theorem Noisy.isBinary {b : Book} {U : b.Index → ℂ} (h : Noisy b U) :
    Binary b.layout where
  double x := funext fun i =>
    Prod.ext (h.binary i _) (Prod.ext (h.binary i _) (h.binary i _))
  translate x s y z e i := by
    simpa [Label.layout, Layout.triple, Layout.wire] using e i

private theorem book_ind (b : Book) (h : IsTarget b.layout b.tensor b.cost) :
    b.tensor = fun x => ind (x ∈ b.diag) := by
  funext x
  rcases h.zero_or_one x with e | e <;> simp [b.mem_diag, e]

/-- Noisy mesh robustness. -/
theorem NoisyPrice.assemblyStep [BlockObstruction] : NoisyPrice := by
  constructor
  intro b U hU u v g h hg hh hgap
  have hb := hU.isBinary
  have ht : IsTarget b.layout b.tensor b.cost :=
    IsTarget.pi (fun _ => .triple ..)
  have hi := book_ind b ht
  -- Still enough gap after sampling cost.
  have hgap' : u * (h + 1000) < v * (g - 1000) := by
    have a : (h + 1000) ≤ 2 * h := by linarith only [hg, hh]
    have d : g ≤ 2 * (g - 1000) := by linarith only [hg]
    have nn : 0 ≤ (u : ℝ) * h := mul_nonneg (by positivity) (by linarith only [hg, hh])
    linarith only [hgap, nn, mul_le_mul_of_nonneg_left a (Nat.cast_nonneg u),
      mul_le_mul_of_nonneg_left d (Nat.cast_nonneg v)]
  filter_upwards [energy_obstruction b.diag hb ht ht.tp hi b.amplifies
    (by linarith only [hg]) (by linarith only [hg, hh]) hgap',
    eventually_gt_atTop 0] with n hno hn
  obtain ⟨c, hc⟩ := Twirl.exists_scale b.diag hi hU.error n
  refine ⟨c, ?_⟩
  rintro ⟨Z, D, hZ, hD, hdZ, hdD, he⟩
  let K := many b.diag (Fin n)
  have hb' : Binary (b.layout.pow n) := Binary.array fun _ => hb
  have hw := hU.width.subset (b.layout.supp_pow n)
  obtain ⟨s, hs⟩ := Twirl.packet_approx K (ind_pow b.diag n hi) hn hc (Z := Z) (D := D) he
  refine hno _ _ ?_ ?_ (Twirl.packet_divisible K s hb' ?_)
    (Twirl.packet_divisible K s hb' ?_) hs
  · rw [sub_sub_eq_add_sub, add_sub_right_comm]
    exact Twirl.packet_tp K s hb' hw hZ
  · rw [← add_assoc]
    exact Twirl.packet_tp K s hb' hw hD
  · intro x
    obtain ⟨k, hk⟩ := hdZ x
    exact ⟨k, by rw [hk, zpow_neg, zpow_natCast, div_eq_mul_inv, mul_comm]⟩
  · intro x
    rw [DivBy, ← Nat.cast_mul, zpow_natCast]
    exact hdD x

end OAI.NumberTheory.Transcendence.Tensor.Robust

end
end
end

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Robust
open scoped BigOperators ComplexConjugate
open Filter

variable {X : Type} [Fintype X]

private theorem tensor_mass (V : X → ℂ) (n : ℕ) :
    ∑ x, ‖tpow V n x‖ = (∑ x, ‖V x‖) ^ n := by
  simp only [tpow_apply, norm_prod]
  rw [← Fintype.prod_sum (κ := fun _ : Fin n => X) (fun _ x => ‖V x‖)]
  simp

private theorem dyadic_scalar (a : ℝ) (m : ℕ) :
    ∃ k : ℤ, ‖(a : ℂ) - (k : ℂ) / 2^m‖ ≤ ((2:ℝ)^m)⁻¹ := by
  let b := (2:ℝ)^m
  have hb : 0 < b := by unfold b; positivity
  refine ⟨⌊a*b⌋, ?_⟩
  rw [← Complex.ofReal_intCast, ← Complex.ofReal_ofNat (n := 2), ← Complex.ofReal_pow,
    ← Complex.ofReal_div, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  change |a - ↑⌊a*b⌋/b| ≤ b⁻¹
  have hl : (⌊a*b⌋ : ℝ) / b ≤ a := (div_le_iff₀ hb).mpr (Int.floor_le _)
  rw [abs_of_nonneg (sub_nonneg.mpr hl), ← one_div, sub_div' hb.ne', div_le_div_iff_of_pos_right hb]
  linarith [Int.lt_floor_add_one (a*b)]

private theorem mesh_scalar (V : X → ℂ) (hV : ∀ x, ∃ k : ℤ, V x = k)
    {u : ℕ} (hu : (∑ x, ‖V x‖) * 2^20 ≤ 2^u)
    (n : ℕ) (c : ℂ) :
    ∃ d : ℂ, (∀ x, ∃ k : ℤ, (d • tpow V n) x = (k : ℂ) / 2^(u*n)) ∧
      ∑ x, ‖((c * tpow V n x).re : ℂ) - (d • tpow V n) x - 0‖ ≤ ((2:ℝ)^(20*n))⁻¹ := by
  classical
  choose f hf using hV
  have hf' (x : Fin n → X) : tpow V n x = ↑(∏ i, f (x i)) := by
    simp only [tpow_apply, hf, Int.cast_prod]
  obtain ⟨k,hk⟩ := dyadic_scalar c.re (u*n)
  let d : ℂ := (k : ℂ) / 2^(u*n)
  refine ⟨d, fun x => ⟨k*(∏ i, f (x i)), ?_⟩, ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, d, hf', Int.cast_mul, div_mul_eq_mul_div]
  have hr (x : Fin n → X) : ((c * tpow V n x).re : ℂ) = (c.re : ℂ) * tpow V n x := by
    rw [hf', ← Complex.ofReal_intCast]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.ofReal_mul]
  calc
    _ = ‖(c.re : ℂ) - d‖ * (∑ x, ‖V x‖) ^ n := by
      rw [← tensor_mass, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hr, Pi.smul_apply, smul_eq_mul, sub_zero, ← sub_mul, norm_mul]
    _ ≤ ((2:ℝ)^(u*n))⁻¹ * (∑ x, ‖V x‖)^n :=
      mul_le_mul_of_nonneg_right hk (by positivity)
    _ ≤ _ := by
      rw [inv_mul_eq_div, ← one_div, div_le_div_iff₀ (by positivity) (by positivity),
        one_mul, pow_mul, pow_mul, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hu n

/-- A small real-error approximation that is proportional to an integer tensor
cannot save 10000 bits of price. The additive constant is independent of the
sizes of the labels. -/
theorem integral_book_bound [NoisyPrice] {b : Book} {U : b.Index → ℂ}
    (hU : Noisy b U) {V : b.Index → ℂ}
    (hV : ∀ x, ∃ k : ℤ, V x = k) (a : ℂ) (ha : U = a • V)
    {p : ℝ} (h : TP b.layout V p) : b.cost - 10000 < p := by
  classical
  by_contra! hp
  obtain ⟨u, hu⟩ := pow_unbounded_of_one_lt ((∑ x, ‖V x‖) * 2^20) (show (1:ℝ) < 2 by norm_num)
  have gap : 10*(u:ℝ)*10000 < ((10*u+1:ℕ):ℝ)*10000 := by push_cast; linarith
  obtain ⟨n,c,hc⟩ := (NoisyPrice.obstruction hU (le_refl 10000) (le_refl _) gap).exists
  obtain ⟨d,hd,he⟩ := mesh_scalar V hV hu.le n (c * a^n)
  refine hc ⟨d • tpow V n, 0, ?_, TP.zero _ _, hd, fun x => ⟨0, by simp⟩, ?_⟩
  · refine ((h.tpow n).smul d).mono ?_
    rw [mul_comm (n:ℝ)]
    exact mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg _)
  · have hs (x : Fin n → b.Index) : c * tpow U n x = c * a ^ n * tpow V n x := by
      simp [ha, Finset.prod_mul_distrib, mul_assoc]
    simp only [hs, Pi.zero_apply]
    exact he

end OAI.NumberTheory.Transcendence.Tensor.Robust
end

open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Tensor.Robust
open scoped Classical

theorem solution {b : Book} {U : b.Index → ℂ}
    (binary : ∀ (i : b.I) (a : (b.lab i).A), a + a = 0)
    (width : Width b.layout.supp 100)
    (error : 4 * ∑ x, ‖U x - b.tensor x‖ ^ 2 ≤ ∑ x, ‖b.tensor x‖ ^ 2)
    {V : b.Index → ℂ} (integer : ∀ x, ∃ k : ℤ, V x = k)
    (a : ℂ) (scale : U = a • V)
    {p : ℝ} (price : TP b.layout V p) : b.cost - 10000 < p := by
  let := ATG.modular_wire_obstruction
  let := NoisyPrice.assemblyStep
  exact integral_book_bound ⟨binary, width, error⟩ integer a scale price

/-
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/
