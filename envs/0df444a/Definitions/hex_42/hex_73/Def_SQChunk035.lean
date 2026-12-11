-- Prove2me | Definitions.hex_42.hex_73.Def_SQChunk035
-- name    : SQChunk035
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-10T23:22:51.866653+00:00
-- url     : https://prove2.me/theorems/42733e6e-33f4-5937-a0a3-179455fd0830
-- title:
--   SQ chunk 035
-- statement:
--   SQChunk035 after SQ034. Predecessor SQ034 job 0a0d77da PUBLISHED theorem 1c6020a9-52c0-5f08-9675-55322c1be130 this run (COMPILING run111); staged handoffs/squareexp/chunk_35.lean; metadata STAGED-READY sandbox lake build OK wall 25.8s; L1 import Definitions.Def_SQChunk010, L4 Def_SQChunk034 (gate verified); 0 bans; stripped name SQChunk035.
-- source:
--   Local v4.33.1 port; see /work/problems/scout/solve/handoffs/squareexp/chunk_35.lean (gate run112).

import Definitions.hex_30.hex_5d.Def_SQChunk010
import Definitions.hex_89.hex_ed.Def_SQChunk011
import Definitions.hex_49.hex_48.Def_SQChunk020
import Definitions.hex_1c.hex_60.Def_SQChunk034
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-! unit 0: OAI.LinearAlgebra.MatrixExponent.Spectral.Place -/
/-!
# Grouping local coordinates by a map of sites

The grouped substitutions preserve membership in any fixed subring.
The ordinary restriction statements specialize to the full field.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Spectral.Raw

variable {K S T : Type} [Field K] [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T]

abbrev Fiber (f : T → S) (s : S) := {t // f t = s}

def group (f : T → S) (A : Raw K T) : Raw K S where
  term := A.term
  leg s := ∀ t : Fiber f s, A.leg t
  factor i s x := ∏ t : Fiber f s, A.factor i t (x t)

omit [DecidableEq T] in
private theorem fiber_prod (f : T → S) (v : ∀ s, Fiber f s → K) :
    (∏ s, ∏ t, v s t) = ∏ t, v (f t) ⟨t, rfl⟩ := by
  rw [← Fintype.prod_fiberwise f (fun t => v (f t) ⟨t, rfl⟩)]
  refine Finset.prod_congr rfl fun s _ => Finset.prod_congr rfl fun t _ => ?_
  rcases t with ⟨t, rfl⟩
  rfl

theorem coeff_group (f : T → S) (A : Raw K T) (x : ∀ s, (A.group f).leg s) :
    (A.group f).coeff x = A.coeff (fun t => x (f t) ⟨t, rfl⟩) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  exact fiber_prod f (fun s t => A.factor i t (x s t))

theorem _root_.OAI.LinearAlgebra.MatrixExponent.Valued.Restricts.group {O : Subring K} {A B : Raw K T}
    (h : Valued.Restricts O A B) (f : T → S) :
    Valued.Restricts O (A.group f) (B.group f) := by
  obtain ⟨L, hL, h⟩ := h
  let M (s : S) (x : (B.group f).leg s) (y : (A.group f).leg s) :=
    ∏ t : Fiber f s, L t (x t) (y t)
  refine ⟨M, fun _ _ _ => O.prod_mem fun t _ => hL t _ _, fun x => ?_⟩
  have hw (i : A.term) (s : S) :
      (∑ y, M s (x s) y * (A.group f).factor i s y) =
        ∏ t : Fiber f s, ∑ y, L t (x s t) y * A.factor i t y := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    exact Finset.prod_mul_distrib.symm
  rw [coeff_group, h]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (fiber_prod f (fun s t => ∑ y, L t (x s t) y * A.factor i t y)).symm.trans
    (Finset.prod_congr rfl fun s _ => (hw i s).symm)

theorem Restricts.group {A B : Raw K T} (h : A.Restricts B) (f : T → S) :
    (A.group f).Restricts (B.group f) :=
  ((Valued.top_restricts h).group f).forget

omit [DecidableEq S] in
/-- A local coordinate may be copied from the source or set to zero. -/
theorem _root_.OAI.LinearAlgebra.MatrixExponent.Valued.Restricts.rows {O : Subring K} {A B : Raw K S} (e : B.term ≃ A.term)
    (h : ∀ s x, (∃ y, ∀ i, B.factor i s x = A.factor (e i) s y) ∨
      (∀ i, B.factor i s x = 0)) : Valued.Restricts O A B := by
  classical
  have each s x : ∃ v : A.leg s → K, (∀ y, v y ∈ O) ∧
      ∀ i, B.factor i s x = ∑ y, v y * A.factor (e i) s y := by
    rcases h s x with ⟨y, hy⟩ | hz
    · exact ⟨fun z => if z = y then 1 else 0, fun z => by by_cases e : z = y <;> simp [e],
        fun i => by simp [hy, ite_mul]⟩
    · exact ⟨fun _ => 0, fun _ => O.zero_mem, fun i => by simp [hz]⟩
  choose v hi hv using each
  refine ⟨v, hi, fun x => ?_⟩
  rw [← e.sum_comp]
  simp only [coeff, hv]

omit [DecidableEq S] in
theorem Restricts.rows {A B : Raw K S} (e : B.term ≃ A.term)
    (h : ∀ s x, (∃ y, ∀ i, B.factor i s x = A.factor (e i) s y) ∨
      (∀ i, B.factor i s x = 0)) : A.Restricts B :=
  (Valued.Restricts.rows (O := ⊤) e h).forget

theorem integral_group_zero {O : Subring K} (f : T → S) :
    (Valued.equiv O).r ((0 : Raw K T).group f) 0 :=
  ⟨.rows (Equiv.refl _) fun _ _ => Or.inr (fun i => Empty.elim i),
    .rows (Equiv.refl _) fun _ _ => Or.inr (fun i => Empty.elim i)⟩

theorem group_zero (f : T → S) : (0 : Raw K T).group f ≈ 0 :=
  Valued.forget_equiv (integral_group_zero (O := ⊤) f)

theorem integral_group_one {O : Subring K} (f : T → S) :
    (Valued.equiv O).r ((1 : Raw K T).group f) 1 := by
  refine Valued.relabel (Equiv.refl _) (fun s => Equiv.ofUnique (Fiber f s → Unit) Unit) ?_
  exact fun i s x => Finset.prod_const_one

theorem group_one (f : T → S) : (1 : Raw K T).group f ≈ 1 :=
  Valued.forget_equiv (integral_group_one (O := ⊤) f)

theorem integral_group_mul {O : Subring K} (f : T → S) (A B : Raw K T) :
    (Valued.equiv O).r ((A * B).group f) (A.group f * B.group f) := by
  let g (s : S) : ((A * B).group f).leg s ≃ (A.group f * B.group f).leg s :=
    { toFun := fun x => (fun t => (x t).1, fun t => (x t).2)
      invFun := fun x t => (x.1 t, x.2 t)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Valued.relabel (Equiv.refl _) g fun _ _ _ => Finset.prod_mul_distrib

theorem group_mul (f : T → S) (A B : Raw K T) :
    (A * B).group f ≈ A.group f * B.group f :=
  Valued.forget_equiv (integral_group_mul (O := ⊤) f A B)

/-- On each nonempty fiber, mixed blocks give zero rows. -/
theorem integral_group_add {O : Subring K} (f : T → S) (hf : Function.Surjective f) (A B : Raw K T) :
    (Valued.equiv O).r ((A + B).group f) (A.group f + B.group f) := by
  classical
  let X := (A + B).group f
  let Y := A.group f + B.group f
  let inc (s : S) : Y.leg s → X.leg s :=
    Sum.elim (fun x t => .inl (x t)) (fun x t => .inr (x t))
  have matchRows (s : S) (x : Y.leg s) (i : Y.term) :
      Y.factor i s x = X.factor i s (inc s x) := by
    obtain ⟨t, ht⟩ := hf s
    rcases i with i | i <;> rcases x with x | x
    · rfl
    · exact (Finset.prod_eq_zero (Finset.mem_univ (⟨t, ht⟩ : Fiber f s)) rfl).symm
    · exact (Finset.prod_eq_zero (Finset.mem_univ (⟨t, ht⟩ : Fiber f s)) rfl).symm
    · rfl
  change (Valued.equiv O).r X Y
  refine ⟨.rows (Equiv.refl _) (fun s x => .inl ⟨inc s x, matchRows s x⟩),
    .rows (Equiv.refl _) fun s x => ?_⟩
  by_cases hz : ∀ i, X.factor i s x = 0
  · exact Or.inr hz
  obtain ⟨i, hi⟩ := not_forall.mp hz
  suffices ∃ y, inc s y = x by
    obtain ⟨y, rfl⟩ := this
    exact Or.inl ⟨y, fun j => (matchRows s y j).symm⟩
  have each (t : Fiber f s) : (A + B).factor i t (x t) ≠ 0 :=
    fun h => hi (Finset.prod_eq_zero (Finset.mem_univ t) h)
  rcases i with i | i
  · have h (t : Fiber f s) : ∃ y, Sum.inl y = x t := by
      have hh := each t
      cases hx : x t with
      | inl y => exact ⟨y, rfl⟩
      | inr y => exact False.elim (hh (by rw [hx]; rfl))
    choose y hy using h
    exact ⟨.inl y, funext hy⟩
  · have h (t : Fiber f s) : ∃ y, Sum.inr y = x t := by
      have hh := each t
      cases hx : x t with
      | inl y => exact False.elim (hh (by rw [hx]; rfl))
      | inr y => exact ⟨y, rfl⟩
    choose y hy using h
    exact ⟨.inr y, funext hy⟩

theorem group_add (f : T → S) (hf : Function.Surjective f) (A B : Raw K T) :
    (A + B).group f ≈ A.group f + B.group f :=
  Valued.forget_equiv (integral_group_add (O := ⊤) f hf A B)

end OAI.LinearAlgebra.MatrixExponent.Spectral.Raw

namespace OAI.LinearAlgebra.MatrixExponent.Spectral.Tensor

variable {K S T : Type} [Field K] [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T]

def group (f : T → S) (hf : Function.Surjective f) : Tensor K T →+* Tensor K S where
  toFun := Quotient.map (Raw.group f) fun _ _ h => ⟨h.1.group f, h.2.group f⟩
  map_zero' := ofRaw_eq (Raw.group_zero f)
  map_one' := ofRaw_eq (Raw.group_one f)
  map_mul' A B := Quotient.inductionOn₂ A B fun a b => ofRaw_eq (Raw.group_mul f a b)
  map_add' A B := Quotient.inductionOn₂ A B fun a b => ofRaw_eq (Raw.group_add f hf a b)

theorem group_ofRaw (f : T → S) (hf : Function.Surjective f) (A : Raw K T) :
    group f hf (ofRaw A) = ofRaw (A.group f) := rfl

theorem group_mono (f : T → S) (hf : Function.Surjective f) :
    Monotone (group (K := K) f hf) :=
  fun A B => Quotient.inductionOn₂ A B fun _ _ h => Raw.Restricts.group h f

end OAI.LinearAlgebra.MatrixExponent.Spectral.Tensor
end

/-!
# Averaging quadrilateral inequalities on a binary cube

Apply the square bound at every translate and sum. Each side and each
diagonal then occurs twice. Recurse by halving the flipped coordinate set.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Spectral

abbrev Cube (n : ℕ) := Fin n → Bool

namespace Cube

variable {n : ℕ}

def flip (J : Finset (Fin n)) (x : Cube n) : Cube n :=
  fun i => if i ∈ J then !(x i) else x i

@[simp] theorem flip_flip (J : Finset (Fin n)) (x : Cube n) : flip J (flip J x) = x := by
  funext i
  by_cases h : i ∈ J <;> simp [flip, h]

theorem flip_union {I J : Finset (Fin n)} (h : Disjoint I J) (x : Cube n) :
    flip (I ∪ J) x = flip I (flip J x) := by
  funext i
  by_cases hi : i ∈ I
  · simp [flip, hi, Finset.disjoint_left.mp h hi]
  · simp [flip, hi]

private theorem sum_flip (J : Finset (Fin n)) (f : Cube n → ℝ) :
    ∑ x, f (flip J x) = ∑ x, f x :=
  Equiv.sum_comp (⟨flip J, flip J, flip_flip J, flip_flip J⟩ : Equiv.Perm (Cube n)) f

variable (d : Cube n → Cube n → ℝ) {κ : ℝ}
variable (hs : ∀ a b c e, (d a c) ^ 2 + (d b e) ^ 2 ≤
  κ * ((d a b) ^ 2 + (d b c) ^ 2 + (d c e) ^ 2 + (d e a) ^ 2))

def energy (J : Finset (Fin n)) : ℝ := ∑ x, (d x (flip J x)) ^ 2

include hs in
private theorem energy_split {I J : Finset (Fin n)} (h : Disjoint I J) :
    energy d (I ∪ J) ≤ κ * (energy d I + energy d J) := by
  let f (I : Finset (Fin n)) (x : Cube n) := (d x (flip I x)) ^ 2
  have bound (x : Cube n) :
      f (I ∪ J) x + f (I ∪ J) (flip I x) ≤
        κ * (f I x + f J (flip I x) + f I (flip (I ∪ J) x) + f J (flip J x)) := by
    have hj : flip (I ∪ J) (flip I x) = flip J x := by
      rw [Finset.union_comm, flip_union h.symm, flip_flip]
    have hi : flip I (flip (I ∪ J) x) = flip J x := by rw [flip_union h, flip_flip]
    have hu : flip J (flip I x) = flip (I ∪ J) x := by rw [← flip_union h.symm, Finset.union_comm]
    simp only [f, hj, hi, hu, flip_flip]
    exact hs _ _ _ _
  have H := Finset.sum_le_sum (s := Finset.univ) (fun x _ => bound x)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sum_flip] at H
  change energy d (I ∪ J) + energy d (I ∪ J) ≤
    κ * (energy d I + energy d J + energy d I + energy d J) at H
  linarith

include hs in
theorem energy_bound (hk : 0 ≤ κ) {m : ℝ}
    (he : ∀ x i, (d x (flip {i} x)) ^ 2 ≤ m) (k : ℕ)
    (J : Finset (Fin n)) (hJ : J.card = 2 ^ k) :
    energy d J ≤ (2 * κ) ^ k * Fintype.card (Cube n) * m := by
  induction k generalizing J with
  | zero =>
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hJ
    simpa [energy] using Finset.sum_le_sum (s := Finset.univ) (fun x _ => he x i)
  | succ k ih =>
    rw [pow_succ] at hJ
    obtain ⟨I, hi, hI⟩ := Finset.exists_subset_card_eq (show 2 ^ k ≤ J.card by omega)
    have hr : (J \ I).card = 2 ^ k := by rw [Finset.card_sdiff_of_subset hi]; omega
    calc
      energy d J = energy d (I ∪ (J \ I)) := by rw [Finset.union_sdiff_of_subset hi]
      _ ≤ κ * (energy d I + energy d (J \ I)) := energy_split d hs Finset.disjoint_sdiff
      _ ≤ κ * ((2 * κ) ^ k * Fintype.card (Cube n) * m + (2 * κ) ^ k * Fintype.card (Cube n) * m) :=
        mul_le_mul_of_nonneg_left (add_le_add (ih I hI) (ih _ hr)) hk
      _ = _ := by ring

end Cube
end OAI.LinearAlgebra.MatrixExponent.Spectral
end

/-! # A connected wire graph supplies a common binary label -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Spectral.Tensor

variable (K : Type) [Field K] {S I : Type} [Fintype S] [DecidableEq S] [Nonempty S] [Fintype I]

theorem connected (A B : I → S)
    (h : ∀ U : Finset S, U.Nonempty → U ≠ Finset.univ → ∃ i, A i ∈ U ∧ B i ∉ U) :
    (2 : Tensor K S) ≤ ∏ i, wire K (A i) (B i) 2 := by
  classical
  let P (U : Finset S) := U.Nonempty ∧ ∃ E : Finset I,
    (∀ i ∈ E, B i ∈ U) ∧ shared K U 2 ≤ ∏ i ∈ E, wire K (A i) (B i) 2
  have hi : ∃ U, P U := by
    let a := Classical.arbitrary S
    refine ⟨{a}, by simp, ∅, by simp, ?_⟩
    rw [show shared K {a} 2 = 1 by simpa [wire] using wire_self K a (n := 2) (by decide), Finset.prod_empty]
    exact le_rfl
  obtain ⟨U, ⟨hne, E, hE, hU⟩, hmax⟩ := Set.Finite.exists_maximal (Set.toFinite {U | P U}) hi
  have hu : U = Finset.univ := by
    by_contra hu
    obtain ⟨i, ha, hb⟩ := h U hne hu
    have fresh : i ∉ E := fun hk => hb (hE i hk)
    have ext : P (insert (B i) U) := by
      refine ⟨by simp, insert i E, ?_, ?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · simp
        · exact Finset.mem_insert_of_mem (hE _ hj)
      · rw [Finset.prod_insert fresh]
        have step := shared_join K (U := {A i, B i}) (by simp) ha 2
        rw [show ({A i, B i} : Finset S) ∪ U = insert (B i) U by simp [ha]] at step
        exact step.trans (mul_le_mul_left _ _ _ hU)
    exact hb (hmax ext (Finset.subset_insert _ _) (Finset.mem_insert_self _ _))
  rw [hu, shared_all, Nat.cast_ofNat] at hU
  let : MulLeftMono (Tensor K S) := ⟨fun c a b h => mul_le_mul_left a b c h⟩
  exact hU.trans (Finset.prod_le_prod_of_subset_of_one_le' (Finset.subset_univ _)
    (fun _ _ _ => one_le_wire K _ _ (by decide)))

theorem cube_connected (n : ℕ) :
    (2 : Tensor K (Cube n)) ≤ ∏ i : Cube n × Fin n, wire K i.1 (Cube.flip {i.2} i.1) 2 := by
  apply connected
  intro U ⟨x, hx⟩ hU
  by_contra! bad
  have closed (J : Finset (Fin n)) : Cube.flip J x ∈ U := by
    induction J using Finset.induction_on with
    | empty => rw [show Cube.flip ∅ x = x by funext i; simp [Cube.flip]]; exact hx
    | insert i J hi ih =>
      rw [← Finset.singleton_union, Cube.flip_union (by simp [hi])]
      exact bad (Cube.flip J x, i) ih
  apply hU
  apply Finset.eq_univ_of_forall
  intro y
  let J := Finset.univ.filter (fun i => x i ≠ y i)
  have he : Cube.flip J x = y := by
    funext i
    cases h₁ : x i <;> cases h₂ : y i <;> simp [J, Cube.flip, h₁, h₂]
  exact he ▸ closed J

end OAI.LinearAlgebra.MatrixExponent.Spectral.Tensor
end

/-!
# Grouping trivial sites and shared labels
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Spectral

variable {K S T : Type} [Field K] [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T]

namespace Raw

theorem group_pad (f : S ⊕ T → S) (h : ∀ s, f (.inl s) = s) (A : Raw K S) :
    (pad T A).group f ≈ A := by
  let src (s : S) : Fiber f s := ⟨.inl s, h s⟩
  let B := (pad T A).group f
  let get (s : S) (x : B.leg s) : A.leg s := x (src s)
  have hg (s : S) : Function.Surjective (get s) := by
    intro x
    let y : B.leg s := fun t => match t with
      | ⟨.inl u, hu⟩ => ((h u).symm.trans hu).symm ▸ x
      | ⟨.inr _, _⟩ => ()
    exact ⟨y, rfl⟩
  have he (s : S) (x : B.leg s) (i : A.term) : B.factor i s x = A.factor i s (get s x) := by
    change (∏ t : Fiber f s, (pad T A).factor i t (x t)) = _
    rw [Fintype.prod_eq_single (src s)]
    · rfl
    · rintro ⟨u | u, hu⟩ hn
      · exact False.elim (hn (Subtype.ext (congrArg Sum.inl ((h u).symm.trans hu))))
      · rfl
  change B ≈ A
  refine ⟨.rows (Equiv.refl _) (fun s x => ?_), .rows (Equiv.refl _) fun s x => .inl ⟨_, he s x⟩⟩
  obtain ⟨y, rfl⟩ := hg s x
  exact .inl ⟨y, fun i => (he s y i).symm⟩

omit [DecidableEq S] in
private theorem label_rows {A B : Raw K S} [∀ s, DecidableEq (A.leg s)]
    [∀ s, DecidableEq (B.leg s)] (e : B.term ≃ A.term)
    (a : ∀ s, A.term → A.leg s) (b : ∀ s, B.term → B.leg s)
    (ha : ∀ i s x, A.factor i s x = if x = a s i then 1 else 0)
    (hb : ∀ i s x, B.factor i s x = if x = b s i then 1 else 0)
    (h : ∀ s i j, b s i = b s j ↔ a s (e i) = a s (e j)) : A.Restricts B := by
  refine Restricts.rows e fun s x => ?_
  by_cases hx : ∃ i, x = b s i
  · obtain ⟨i, rfl⟩ := hx
    exact .inl ⟨a s (e i), fun j => by simp only [ha, hb, h]⟩
  · exact .inr (fun i => by rw [hb, if_neg (fun hi => hx ⟨i, hi⟩)])

theorem group_shared (f : T → S) (U : Finset T) (n : ℕ) :
    (shared K U n).group f ≈ shared K (U.image f) n := by
  classical
  let A := (shared K U n).group f
  let B := shared K (U.image f) n
  let a (s : S) (i : Fin n) (t : Fiber f s) := port U t.val i
  let b (s : S) (i : Fin n) := port (U.image f) s i
  have ha (i : Fin n) (s : S) (x : Fiber f s → Fin n) :
      A.factor i s x = if x = a s i then 1 else 0 := by
    change (∏ t, if x t = a s i t then (1 : K) else 0) = _
    by_cases e : x = a s i
    · simp [e]
    · obtain ⟨t, ht⟩ := Function.ne_iff.mp e
      rw [if_neg e]
      exact Finset.prod_eq_zero (Finset.mem_univ t) (if_neg ht)
  have hb (i : Fin n) (s : S) (x : Fin n) :
      B.factor i s x = if x = b s i then 1 else 0 := rfl
  have hl (s : S) (i j : Fin n) : b s i = b s j ↔ a s i = a s j := by
    by_cases hs : s ∈ U.image f
    · obtain ⟨t, ht, he⟩ := Finset.mem_image.mp hs
      simp only [b, port, if_pos hs]
      refine ⟨fun h => congrArg _ h, fun h => ?_⟩
      simpa [a, port, ht] using congrFun h ⟨t, he⟩
    · have hz (t : Fiber f s) : t.val ∉ U :=
        fun h => hs (Finset.mem_image.mpr ⟨t, h, t.property⟩)
      exact iff_of_true (by simp only [b, port, if_neg hs]) (by funext t; simp [a, port, hz])
  let _ : ∀ s, DecidableEq (A.leg s) := fun s => (inferInstance : DecidableEq (Fiber f s → Fin n))
  let _ : ∀ s, DecidableEq (B.leg s) := fun _ => (inferInstance : DecidableEq (Fin n))
  change A ≈ B
  exact ⟨label_rows (Equiv.refl _) a b ha hb hl,
    label_rows (Equiv.refl _) b a hb ha (fun s i j => (hl s i j).symm)⟩

end Raw

namespace Tensor

theorem group_pad [Nonempty S] (f : S ⊕ T → S) (hf : Function.Surjective f)
    (h : ∀ s, f (.inl s) = s) (A : Tensor K S) :
    group f hf (pad T A) = A :=
  Quotient.inductionOn A fun a => ofRaw_eq (Raw.group_pad f h a)

theorem group_shared (f : T → S) (hf : Function.Surjective f) (U : Finset T) (n : ℕ) :
    group f hf (shared K U n) = shared K (U.image f) n :=
  ofRaw_eq (Raw.group_shared f U n)

theorem group_wire (f : T → S) (hf : Function.Surjective f) (a b : T) (n : ℕ) :
    group f hf (wire K a b n) = wire K (f a) (f b) n := by
  simpa [wire] using group_shared (K := K) f hf {a, b} n

end Tensor
end OAI.LinearAlgebra.MatrixExponent.Spectral
end

/-!
# Arbitrary placements

Sites outside the image have trivial legs. Placement is multiplicative
and functorial. Additivity is only used for surjective site maps.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Spectral

variable {K S T R : Type} [Field K] [Fintype S] [Fintype T] [Fintype R]
  [DecidableEq S] [DecidableEq T] [DecidableEq R]

namespace Raw

theorem integral_group_id {O : Subring K} (A : Raw K S) :
    (Valued.equiv O).r (A.group id) A := by
  constructor
  · refine .pullback (fun s x t => cast (congrArg A.leg t.property.symm) x) fun x => ?_
    erw [coeff_group]
    rfl
  · exact .pullback (fun s x => x ⟨s, rfl⟩) (coeff_group id A)

theorem group_id (A : Raw K S) : A.group id ≈ A :=
  Valued.forget_equiv (integral_group_id (O := ⊤) A)

theorem integral_group_comp {O : Subring K} (f : T → S) (g : R → T) (A : Raw K R) :
    (Valued.equiv O).r (A.group (f ∘ g)) ((A.group g).group f) := by
  constructor
  · refine .pullback (fun s x t => x ⟨g t, t.property⟩ ⟨t, rfl⟩) fun x => ?_
    erw [coeff_group, coeff_group, coeff_group]
    rfl
  · refine .pullback (fun s x t r => x ⟨r, (congrArg f r.property).trans t.property⟩)
      fun x => ?_
    erw [coeff_group, coeff_group, coeff_group]
    rfl

theorem group_comp (f : T → S) (g : R → T) (A : Raw K R) :
    A.group (f ∘ g) ≈ (A.group g).group f :=
  Valued.forget_equiv (integral_group_comp (O := ⊤) f g A)

theorem integral_group_inl {O : Subring K} (A : Raw K S) :
    (Valued.equiv O).r (A.group (Sum.inl : S → S ⊕ T)) (A.pad T) := by
  let f : S → S ⊕ T := Sum.inl
  let F (s : S ⊕ T) (x : (A.pad T).leg s) : (A.group f).leg s :=
    fun t => cast (congrArg (pad T A).leg t.property.symm) x
  let G (s : S ⊕ T) : (A.group f).leg s → (A.pad T).leg s :=
    match s with
    | .inl a => fun x => x ⟨a, rfl⟩
    | .inr _ => fun _ => ()
  constructor
  · refine .pullback F fun x => ?_
    rw [pad_coeff, coeff_group]
    rfl
  · refine .pullback G fun x => ?_
    rw [coeff_group, pad_coeff]

theorem group_inl (A : Raw K S) : A.group (Sum.inl : S → S ⊕ T) ≈ A.pad T :=
  Valued.forget_equiv (integral_group_inl (O := ⊤) A)

end Raw

namespace Tensor

def place (f : T → S) : Tensor K T → Tensor K S :=
  Quotient.map (Raw.group f) fun _ _ h => ⟨h.1.group f, h.2.group f⟩

theorem place_ofRaw (f : T → S) (A : Raw K T) :
    place f (ofRaw A) = ofRaw (A.group f) := rfl

theorem place_eq_group (f : T → S) (hf : Function.Surjective f) (A : Tensor K T) :
    place f A = group f hf A := rfl

theorem place_mono (f : T → S) : Monotone (place (K := K) f) :=
  fun A B => Quotient.inductionOn₂ A B fun _ _ h => Raw.Restricts.group h f

theorem place_zero (f : T → S) : place f (0 : Tensor K T) = 0 := ofRaw_eq (Raw.group_zero f)
theorem place_one (f : T → S) : place f (1 : Tensor K T) = 1 := ofRaw_eq (Raw.group_one f)

theorem place_mul (f : T → S) (A B : Tensor K T) :
    place f (A * B) = place f A * place f B :=
  Quotient.inductionOn₂ A B fun a b => ofRaw_eq (Raw.group_mul f a b)

theorem place_id (A : Tensor K S) : place id A = A :=
  Quotient.inductionOn A fun a => ofRaw_eq (Raw.group_id a)

theorem place_comp (f : T → S) (g : R → T) (A : Tensor K R) :
    place (f ∘ g) A = place f (place g A) :=
  Quotient.inductionOn A fun a => ofRaw_eq (Raw.group_comp f g a)

theorem place_inl [Nonempty S] (A : Tensor K S) :
    place (Sum.inl : S → S ⊕ T) A = pad T A :=
  Quotient.inductionOn A fun a => ofRaw_eq (Raw.group_inl a)

theorem place_add_le [Nonempty T] (f : T → S) (A B : Tensor K T) :
    place f (A + B) ≤ place f A + place f B := by
  let g : T ⊕ S → S := Sum.elim f id
  have hg : Function.Surjective g := fun s => ⟨.inr s, rfl⟩
  have he (X : Tensor K T) : place f X = group g hg (pad S X) := by
    rw [← place_eq_group, ← place_inl, ← place_comp]
    rfl
  rw [he, he, he, ← (group g hg).map_add]
  exact group_mono g hg ((padding S).add_le A B)

theorem place_shared (f : T → S) (U : Finset T) (n : ℕ) :
    place f (shared K U n) = shared K (U.image f) n :=
  ofRaw_eq (Raw.group_shared f U n)

theorem place_wire (f : T → S) (a b : T) (n : ℕ) :
    place f (wire K a b n) = wire K (f a) (f b) n := by
  simpa [wire] using place_shared (K := K) f {a, b} n

end Tensor
end OAI.LinearAlgebra.MatrixExponent.Spectral
end

/-! unit 1: OAI.LinearAlgebra.MatrixExponent.Diagonal.Cuts -/
section
/-!
# Balancing finitely many weight classes

The squared discrepancies are summed over every color and class.
At each vertex some color makes the total cross term nonpositive.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Diagonal

open Finset
variable {X Z I : Type*} [Fintype Z] [Nonempty Z] [DecidableEq Z]

private noncomputable def dev (s : Finset X) (f : X → Z) (w : X → ℝ) (z : Z) : ℝ :=
  ∑ x ∈ s, ((if f x = z then w x else 0) - w x / Fintype.card Z)

private theorem sum_dev (s : Finset X) (f : X → Z) (w : X → ℝ) :
    ∑ z, dev s f w z = 0 := by
  unfold dev
  rw [sum_comm]
  apply sum_eq_zero
  intro x _
  simp [sum_sub_distrib, mul_div_cancel₀, Fintype.card_ne_zero]

private theorem step (d : Z → ℝ) (hd : ∑ z, d z = 0) (u : ℝ) (c : Z) :
    ∑ z, (d z + ((if c = z then u else 0) - u / Fintype.card Z)) ^ 2 ≤
      (∑ z, (d z) ^ 2) + 2 * u * d c + u ^ 2 := by
  let k : ℝ := Fintype.card Z
  have hk : 0 < k := by unfold k; exact_mod_cast Fintype.card_pos (α := Z)
  have expand (z : Z) : (d z + ((if c = z then u else 0) - u / k)) ^ 2 =
      (d z) ^ 2 + (if c = z then 2 * u * d z + u ^ 2 - 2 * u * (u / k) else 0) +
        (u / k) ^ 2 - 2 * (u / k) * d z := by split <;> ring
  change (∑ z, (d z + ((if c = z then u else 0) - u / k)) ^ 2) ≤ _
  simp only [expand, sum_sub_distrib, sum_add_distrib, sum_ite_eq, mem_univ, ite_true,
    sum_const, card_univ, nsmul_eq_mul, ← mul_sum, hd, mul_zero, sub_zero]
  have he : k * (u / k) ^ 2 - 2 * u * (u / k) = -(u ^ 2 / k) := by field_simp; ring
  dsimp only [k] at he hk ⊢
  linarith [div_nonneg (sq_nonneg u) hk.le]

variable [Fintype I]

private theorem energy (w : I → X → ℝ) (s : Finset X) :
    ∃ f : X → Z, ∑ i, ∑ z, (dev s f (w i) z) ^ 2 ≤ ∑ i, ∑ x ∈ s, (w i x) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => Classical.choice inferInstance, by simp [dev]⟩
  | @insert x s hx ih =>
    obtain ⟨f, hf⟩ := ih
    have hsum : ∑ z, (∑ i, 2 * w i x * dev s f (w i) z) ≤ ∑ _z : Z, (0 : ℝ) := by
      rw [sum_comm]
      simp [← mul_sum, sum_dev]
    obtain ⟨c, _, hc⟩ := exists_le_of_sum_le univ_nonempty hsum
    let g (y : X) := if y = x then c else f y
    have hg (i : I) (z : Z) : dev (insert x s) g (w i) z =
        dev s f (w i) z + ((if c = z then w i x else 0) - w i x / Fintype.card Z) := by
      unfold dev
      rw [sum_insert hx, add_comm, show g x = c by simp [g]]
      congr 1
      apply sum_congr rfl
      intro y hy
      rw [show g y = f y by simp [g, show y ≠ x by rintro rfl; exact hx hy]]
    refine ⟨g, ?_⟩
    simp only [hg, sum_insert hx]
    have hb := sum_le_sum (s := univ) (fun i _ => step _ (sum_dev s f (w i)) (w i x) c)
    simp only [sum_add_distrib] at hb ⊢
    linarith

/-- Every class and color has squared discrepancy at most the sum of
squared weights across all classes. Weights may have either sign. -/
theorem color [Fintype X] (w : I → X → ℝ) :
    ∃ f : X → Z, ∀ i z,
      ((∑ x, if f x = z then w i x else 0) - (∑ x, w i x) / Fintype.card Z) ^ 2 ≤
        ∑ j, ∑ x, (w j x) ^ 2 := by
  obtain ⟨f, hf⟩ := energy (Z := Z) w univ
  refine ⟨f, fun i z => ?_⟩
  rw [sum_div, ← sum_sub_distrib]
  calc
    _ ≤ ∑ y, (dev univ f (w i) y) ^ 2 := single_le_sum (fun _ _ => sq_nonneg _) (mem_univ z)
    _ ≤ _ := (single_le_sum (fun _ _ => sum_nonneg (fun _ _ => sq_nonneg _)) (mem_univ i)).trans hf

end OAI.LinearAlgebra.MatrixExponent.Diagonal
end

section
/-!
# Coloring one side of a bipartite graph

Group edges by the prescribed color of their far endpoint. The load of
a vertex in any class is at most its degree, so the sum of squared
loads is at most the maximum degree times the number of edges.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Diagonal

open Finset
variable {V E Z : Type*} [Fintype V] [Fintype E] [Fintype Z] [DecidableEq V] [DecidableEq Z]

private def load (src : E → V) (col : E → Z) (y : Z) (v : V) : ℝ :=
  Fintype.card {e // src e = v ∧ col e = y}

omit [Fintype Z] in
private theorem load_sum (src : E → V) (col : E → Z) (y : Z) (p : V → Prop) [DecidablePred p] :
    ∑ v, (if p v then load src col y v else 0) = Fintype.card {e // p (src e) ∧ col e = y} := by
  rw [← sum_filter]
  have h := sum_card_fiberwise_eq_card_filter (univ.filter (fun e => col e = y))
    (univ.filter p) src
  simp only [load, Fintype.card_subtype, ← Nat.cast_sum]
  congr 1
  simpa only [filter_filter, mem_filter, mem_univ, true_and, and_comm] using h

omit [Fintype Z] in
private theorem load_total (src : E → V) (col : E → Z) (y : Z) :
    ∑ v, load src col y v = Fintype.card {e // col e = y} := by
  simpa using load_sum src col y (fun _ => True)

private theorem load_sq (src : E → V) (col : E → Z) {D : ℕ}
    (hd : ∀ v, Fintype.card {e // src e = v} ≤ D) :
    ∑ y, ∑ v, (load src col y v) ^ 2 ≤ (D : ℝ) * Fintype.card E := by
  calc
    _ ≤ ∑ y, ∑ v, (D : ℝ) * load src col y v := by
      apply sum_le_sum
      intro y _
      apply sum_le_sum
      intro v _
      have h := (Fintype.card_subtype_mono (fun e => src e = v ∧ col e = y)
        (fun e => src e = v) (fun _ h => h.1)).trans (hd v)
      rw [pow_two, load]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (Nat.cast_nonneg _)
    _ = _ := by
      simp only [← mul_sum, load_total, Fintype.card_subtype, ← Nat.cast_sum]
      rw [sum_card_fiberwise_eq_card_filter]
      simp

private theorem scaled {x y d k m : ℝ} (hm : 0 ≤ m) (hk : 0 < k)
    (h : (x - y / k) ^ 2 ≤ (d + 1) * m) (hsize : (d + 1) * k ^ 4 ≤ m) :
    x * k ^ 2 ≤ y * k + m := by
  have hsq : (x * k ^ 2 - y * k) ^ 2 ≤ m ^ 2 := calc
    _ = (x - y / k) ^ 2 * k ^ 4 := by field_simp
    _ ≤ (d + 1) * m * k ^ 4 := mul_le_mul_of_nonneg_right h (by positivity)
    _ = ((d + 1) * k ^ 4) * m := by ring
    _ ≤ m ^ 2 := by rw [pow_two]; exact mul_le_mul_of_nonneg_right hsize hm
  linarith only [le_of_sq_le_sq hsq hm]

/-- Color the free endpoints, controlling both the number of vertices
in each color and the number of edges of each ordered color pair. -/
theorem bipartite [Nonempty Z] (src : E → V) (col : E → Z) {M D : ℕ}
    (hv : Fintype.card V ≤ M) (he : Fintype.card E ≤ M)
    (hd : ∀ v, Fintype.card {e // src e = v} ≤ D)
    (hc : ∀ y, Fintype.card {e // col e = y} * Fintype.card Z ≤ M)
    (hsize : (D + 1) * (Fintype.card Z) ^ 4 ≤ M) :
    ∃ f : V → Z,
      (∀ z, Fintype.card {v // f v = z} * Fintype.card Z ≤ 2 * M) ∧
      (∀ z y, Fintype.card {e // f (src e) = z ∧ col e = y} * (Fintype.card Z) ^ 2 ≤ 2 * M) := by
  let w : Option Z → V → ℝ
    | none, _ => 1
    | some y, v => load src col y v
  have hsq : ∑ i, ∑ v, (w i v) ^ 2 ≤ ((D : ℝ) + 1) * M := by
    rw [Fintype.sum_option]
    simp only [w, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one]
    calc
      _ ≤ (Fintype.card V : ℝ) + D * Fintype.card E := add_le_add_right (load_sq src col hd) _
      _ ≤ (M : ℝ) + D * M := by gcongr
      _ = _ := by ring
  obtain ⟨f, hf⟩ := color (Z := Z) w
  have hk : 0 < Fintype.card Z := Fintype.card_pos
  have h (i : Option Z) (z : Z) :
      (∑ v, if f v = z then w i v else 0) * (Fintype.card Z : ℝ) ^ 2 ≤
        (∑ v, w i v) * Fintype.card Z + M :=
    scaled (by positivity) (by exact_mod_cast hk) ((hf i z).trans hsq) (by exact_mod_cast hsize)
  refine ⟨f, ?_, ?_⟩
  · intro z
    have hh := h none z
    simp only [w, sum_boole, sum_const, card_univ, nsmul_eq_mul, mul_one,
      ← Fintype.card_subtype] at hh
    have hh' : Fintype.card {v // f v = z} * (Fintype.card Z) ^ 2 ≤
        Fintype.card V * Fintype.card Z + M := by exact_mod_cast hh
    apply Nat.le_of_mul_le_mul_right _ hk
    rw [mul_assoc, ← pow_two]
    exact hh'.trans (by nlinarith)
  · intro z y
    have hh := h (some y) z
    simp only [w, load_sum, load_total] at hh
    have hh' : Fintype.card {e // f (src e) = z ∧ col e = y} * (Fintype.card Z) ^ 2 ≤
        Fintype.card {e // col e = y} * Fintype.card Z + M := by exact_mod_cast hh
    have := hc y
    omega

end OAI.LinearAlgebra.MatrixExponent.Diagonal
end

section
/-! # Distributing wires among finitely many labels -/

namespace OAI.LinearAlgebra.MatrixExponent.Diagonal

variable {A B Z : Type} [Fintype A] [Fintype B] [Fintype Z] [DecidableEq Z]

/-- Count sites carrying the specified label. -/
def multiplicity (f : A → Z) (z : Z) := Fintype.card {a // f a = z}

omit [Fintype Z] in
theorem multiplicity_sum (f : A ⊕ B → Z) (z : Z) :
    multiplicity f z = multiplicity (f ∘ Sum.inl) z + multiplicity (f ∘ Sum.inr) z := by
  unfold multiplicity
  rw [Fintype.card_congr Equiv.subtypeSum, Fintype.card_sum]
  rfl

omit [Fintype Z] in
theorem multiplicity_elim (f : A → Z) (g : B → Z) (z : Z) :
    multiplicity (Sum.elim f g) z = multiplicity f z + multiplicity g z :=
  multiplicity_sum _ z

theorem even_labels [Nonempty Z] :
    ∃ f : A → Z, ∀ z, multiplicity f z * Fintype.card Z ≤ Fintype.card A + Fintype.card Z := by
  let r := Fintype.card Z
  let n := Fintype.card A
  let m := n / r + 1
  have h : n ≤ r * m ∧ r * m ≤ n + r := by
    have : n % r < r := Nat.mod_lt n (Fintype.card_pos (α := Z))
    have := Nat.mod_add_div n r
    simp only [m, Nat.mul_add, mul_one]
    omega
  obtain ⟨e⟩ : Nonempty (A ↪ Z × Fin m) := Function.Embedding.nonempty_of_card_le
    (by rw [Fintype.card_prod, Fintype.card_fin]; exact h.1)
  refine ⟨fun x => (e x).1, fun z => ?_⟩
  have hinj : Function.Injective (fun x : {x // (e x).1 = z} => (e x.val).2) :=
    fun x y he => Subtype.ext (e.injective (Prod.ext (x.2.trans y.2.symm) he))
  have hm := Fintype.card_le_of_injective _ hinj
  rw [Fintype.card_fin] at hm
  exact (Nat.mul_le_mul_right r hm).trans (by rw [mul_comm]; exact h.2)

end OAI.LinearAlgebra.MatrixExponent.Diagonal
end

section
/-!
# Packing directed wires into binary cubes

Use every ordered pair of labels as a template, allowing coincidences
in individual coordinates. The corners are labelled by choosing one
symbol or the other in each coordinate. For a fixed corner, the
map from templates to opposite pairs of labels is an involution.
Consequently every demand occurs equally often, even if some of the
corner labels coincide.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Diagonal

open Spectral
variable {n r d h : ℕ}

abbrev Label (n r : ℕ) := Fin n → Fin r
abbrev Template (n r : ℕ) := Label n r × Label n r
abbrev Packet (n r d : ℕ) := Template n r × Fin d
abbrev Position (n r d h : ℕ) := Packet n r d × Cube n × Fin h

def corner (p : Template n r) (x : Cube n) : Label n r :=
  fun i => if x i then p.2 i else p.1 i

def opposite (x : Cube n) (p : Template n r) : Template n r :=
  (corner p x, corner p (Cube.flip Finset.univ x))

theorem opposite_opposite (x : Cube n) (p : Template n r) :
    opposite x (opposite x p) = p := by
  apply Prod.ext <;> funext i <;> cases hx : x i <;> simp [opposite, corner, Cube.flip, hx]

theorem corner_flip (p : Template n r) (x : Cube n) {i j : Fin n} (hij : i ≠ j) :
    corner p (Cube.flip {j} x) i = corner p x i := by
  simp [corner, Cube.flip, hij]

/-- The ordered pair served by a particular wire in a packet. -/
def endpoints (s : Position n r d h) : Template n r :=
  opposite s.2.1 s.1.1

def positions (n r d h : ℕ) :
    Template n r × (Fin d × Cube n × Fin h) ≃ Position n r d h where
  toFun s := ((opposite s.2.2.1 s.1, s.2.1), s.2.2)
  invFun s := (endpoints s, s.1.2, s.2)
  left_inv _ := by simp [endpoints, opposite_opposite]
  right_inv _ := by simp [endpoints, opposite_opposite]

theorem endpoints_positions (s : Template n r × (Fin d × Cube n × Fin h)) :
    endpoints (positions n r d h s) = s.1 :=
  opposite_opposite _ _

private theorem place {E Z Y : Type} [Fintype E] [Fintype Y] [DecidableEq Z]
    (f : E → Z) (hf : ∀ z, multiplicity f z ≤ Fintype.card Y) :
    ∃ g : E ↪ Z × Y, ∀ e, (g e).1 = f e := by
  let a (z : Z) : {e // f e = z} ↪ Y :=
    Classical.choice (Function.Embedding.nonempty_of_card_le (hf z))
  let g : (Σ z, {e // f e = z}) → Z × Y := fun p => (p.1, a p.1 p.2)
  have hi : Function.Injective g := by
    rintro ⟨z, e⟩ ⟨y, k⟩ he
    have : z = y := congrArg Prod.fst he
    subst y
    have : e = k := (a z).injective (congrArg Prod.snd he)
    rw [this]
  exact ⟨(Equiv.sigmaFiberEquiv f).symm.toEmbedding.trans ⟨g, hi⟩, fun _ => rfl⟩

/-- Repetition count fixed from the capacity before laying out any diagram. -/
def rounds (n r h M : ℕ) :=
  M / (Fintype.card (Label n r) ^ 2 * Fintype.card (Cube n) * h) + 1

/-- A uniform supply of cube packets suffices. The rounding error
costs at most one full packet for every ordered pair of labels. -/
theorem pack {E : Type} [Fintype E] {M : ℕ} (f : E → Template n r) (hr : 0 < r) (hh : 0 < h)
    (hb : ∀ p, multiplicity f p * Fintype.card (Label n r) ^ 2 ≤ M) :
    let d := rounds n r h M
    Fintype.card (Position n r d h) ≤
        M + Fintype.card (Label n r) ^ 2 * Fintype.card (Cube n) * h ∧
      ∃ g : E ↪ Position n r d h, ∀ e, endpoints (g e) = f e := by
  let z := Fintype.card (Label n r)
  let B := z ^ 2 * Fintype.card (Cube n) * h
  let d := M / B + 1
  have hz : 0 < z := by simpa [z, Label] using pow_pos hr n
  have hB : 0 < B := mul_pos (mul_pos (pow_pos hz 2) Fintype.card_pos) hh
  have hsize : M ≤ d * B ∧ d * B ≤ M + B := by
    have := Nat.mod_lt M hB
    have := Nat.mod_add_div M B
    rw [mul_comm d, show d = M / B + 1 from rfl, mul_add, mul_one]
    omega
  have hc : Fintype.card (Position n r d h) = d * B := by
    simp only [Position, Packet, Template, Fintype.card_prod, Fintype.card_fin, B, z]
    ring
  refine ⟨hc.le.trans hsize.2, ?_⟩
  obtain ⟨g, hg⟩ := place (Y := Fin d × Cube n × Fin h) f (fun p => by
    apply (Nat.mul_le_mul_right_iff (pow_pos hz 2)).1
    calc
      _ ≤ M := hb p
      _ ≤ d * B := hsize.1
      _ = _ := by simp only [Fintype.card_prod, Fintype.card_fin, B]; ring)
  refine ⟨g.trans (positions n r d h).toEmbedding, fun e => ?_⟩
  exact (endpoints_positions (g e)).trans (hg e)

end OAI.LinearAlgebra.MatrixExponent.Diagonal
end

section
/-!
# Assigning labels to a subdivided batch

Exterior slots may have prescribed labels. Place the remaining junctions
first, then simultaneously balance all incidence counts at the stations.
This avoids any independence assumption about repeated edges or loops.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Diagonal

variable {F : Type} {a b : Wire} (G : Diagram F a b) {Z : Type}
  [Fintype Z] [DecidableEq Z] [Nonempty Z] (fa : slots a → Z) (fb : slots b → Z)

omit [Fintype Z] [Nonempty Z] in
private theorem count_ends (fe : G.E → Z) (z : Z) :
    multiplicity ((Sum.elim fa (Sum.elim fb fe)) ∘ G.junction) z =
      multiplicity fa z + multiplicity fb z + 2 * multiplicity fe z := by
  have he : (Sum.elim fa (Sum.elim fb fe)) ∘ G.junction =
      Sum.elim (Sum.elim fa fe) (Sum.elim fb fe) := by
    funext x
    rcases x with (i|e)|(j|e) <;> rfl
  rw [he, multiplicity_elim, multiplicity_elim, multiplicity_elim]
  omega

/-- Orient each subdivided edge from its junction to its original station.
Every ordered pair of labels has bounded edge multiplicity. -/
theorem label_diagram [Field F] {M D : ℕ} (hm : G.cost ≤ M)
    (hd : ∀ v, G.arity v ≤ D) (hz : Fintype.card Z ≤ M)
    (ha : ∀ z, multiplicity fa z * Fintype.card Z ≤ M)
    (hb : ∀ z, multiplicity fb z * Fintype.card Z ≤ M)
    (hsize : (D + 1) * Fintype.card Z ^ 4 ≤ M) :
    ∃ f : G.normalized.V → Z,
      (∀ i, f (.inr (.inl i)) = fa i) ∧
      (∀ j, f (.inr (.inr (.inl j))) = fb j) ∧
      (∀ z, multiplicity f z * Fintype.card Z ≤ 16 * M) ∧
      (∀ z y, Fintype.card {e : G.End //
        f (.inl (G.station e)) = z ∧ f (.inr (G.junction e)) = y} *
        Fintype.card Z ^ 2 ≤ 12 * M) := by
  classical
  rw [Diagram.cost_eq] at hm
  obtain ⟨fe, hfe⟩ := even_labels (A := G.E) (Z := Z)
  let g : G.Joint → Z := Sum.elim fa (Sum.elim fb fe)
  have hg (z : Z) : multiplicity g z * Fintype.card Z ≤ 4 * M := by
    unfold g
    rw [multiplicity_elim, multiplicity_elim, add_mul, add_mul]
    have := ha z
    have := hb z
    have := hfe z
    omega
  have hge (z : Z) : multiplicity (g ∘ G.junction) z * Fintype.card Z ≤ 6 * M := by
    unfold g
    rw [count_ends, add_mul, add_mul, mul_assoc]
    have := ha z
    have := hb z
    have := hfe z
    omega
  obtain ⟨f, hf, hp⟩ := bipartite G.station (g ∘ G.junction) (M := 6 * M) (D := D)
    (by omega) (by rw [Diagram.card_end]; omega) (fun v => (G.degree v).le.trans (hd v))
    hge (by omega)
  refine ⟨Sum.elim f g, fun _ => rfl, fun _ => rfl, ?_, ?_⟩
  · intro z
    rw [multiplicity_elim, add_mul]
    have h : multiplicity f z * Fintype.card Z ≤ 2 * (6 * M) := hf z
    have := hg z
    omega
  · intro z y
    exact (hp z y).trans (by omega)

end OAI.LinearAlgebra.MatrixExponent.Diagonal
end

section
/-! # A bounded cube layout for every network of small maximum arity -/

namespace OAI.LinearAlgebra.MatrixExponent.Diagonal

open Spectral
variable {F : Type} [Field F] {a b : Wire} (G : Diagram F a b) {n r h : ℕ}

/-- Each wire of the normalized diagram occupies its own directed
position. The orientation convention is independent of the local tables. -/
structure Layout (n r h : ℕ) where
  d : ℕ
  color : G.normalized.V → Label n r
  assign : G.End ↪ Position n r d h
  follows : ∀ e, endpoints (assign e) = (color (.inl (G.station e)), color (.inr (G.junction e)))

theorem layout {M D : ℕ} (fa : slots a → Label n r) (fb : slots b → Label n r)
    (hm : G.cost ≤ M) (hd : ∀ v, G.arity v ≤ D) (hr : 0 < r) (hh : 0 < h)
    (ha : ∀ z, multiplicity fa z * r ^ n ≤ M) (hb : ∀ z, multiplicity fb z * r ^ n ≤ M)
    (hsize : (D + 1) * (r ^ n) ^ 4 ≤ M) (hpad : (r ^ n) ^ 2 * 2 ^ n * h ≤ M) :
    ∃ L : Layout G n r h, L.d = rounds n r h (12 * M) ∧ Fintype.card (Position n r L.d h) ≤ 13 * M ∧
      (∀ i, L.color (.inr (.inl i)) = fa i) ∧
      (∀ j, L.color (.inr (.inr (.inl j))) = fb j) ∧
      (∀ z, multiplicity L.color z * r ^ n ≤ 16 * M) := by
  let _ : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  have hz : Fintype.card (Label n r) = r ^ n := by simp [Label]
  have hc : Fintype.card (Cube n) = 2 ^ n := by simp [Cube]
  have hN : Fintype.card (Label n r) ≤ M := by
    rw [hz]
    exact (Nat.le_pow (by decide : 0 < 4)).trans
      ((Nat.le_mul_of_pos_left _ (Nat.succ_pos D)).trans hsize)
  obtain ⟨f, hfa, hfb, hf, hg⟩ := label_diagram G fa fb hm hd hN
    (by rwa [hz]) (by rwa [hz]) (by rwa [hz])
  let g : G.End → Template n r := fun e => (f (.inl (G.station e)), f (.inr (G.junction e)))
  obtain ⟨hcost, v, hv⟩ := pack (M := 12 * M) g hr hh (by
    rintro ⟨x, y⟩
    simpa [multiplicity, g, Fintype.card_subtype] using hg x y)
  refine ⟨⟨_, f, v, hv⟩, rfl, ?_, hfa, hfb, ?_⟩
  · rw [hz, hc] at hcost
    exact hcost.trans (by omega)
  · rwa [hz] at hf

end OAI.LinearAlgebra.MatrixExponent.Diagonal
end

section
/-! # Exact wire identities with a cut along every cube coordinate -/

namespace OAI.LinearAlgebra.MatrixExponent.Diagonal

abbrev Block (n h : ℕ) := Spectral.Cube n × Fin h → Bool

/-- Each corner sends a word to the opposite corner. Index both words
by the sending corner. At any cut the sending and receiving positions
belong to opposite sides. -/
structure Expansion (F : Type) [Field F] (n h : ℕ) where
  I : Type
  [fi : Fintype I]
  weight : I → Block n h → Block n h → F
  cross : I → Fin n → ℕ
  side : (s : I) → (i : Fin n) → Bool → Block n h → Block n h → (Fin (cross s i) → Bool) → F
  full : ∀ x y, (∑ s, weight s x y) = if x = y then 1 else 0
  split : ∀ s i x y, weight s x y = ∑ z, side s i false x y z * side s i true x y z
  depends : ∀ s i b x x' y y' z, (∀ p, p.1 i = b → x p = x' p) →
    (∀ p, p.1 i ≠ b → y p = y' p) → side s i b x y z = side s i b x' y' z

attribute [instance] Expansion.fi

end OAI.LinearAlgebra.MatrixExponent.Diagonal
end

/-!
# Expanding an exact contraction by packets

Unoccupied positions are pinned to zero on both sides. Summing freely
over them instead could change the scalar in positive characteristic.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Diagonal

open Spectral
variable {F : Type} [Field F] {a b : Wire} {G : Diagram F a b} {n r h : ℕ}

namespace Layout

variable (L : Layout G n r h)

def load (x : G.End → Bool) (p : Packet n r L.d) : Block n h :=
  fun i => Function.extend L.assign x (fun _ => false) (p, i)

theorem load_assign (x : G.End → Bool) (e : G.End) :
    L.load x (L.assign e).1 (L.assign e).2 = x e :=
  L.assign.injective.extend_apply _ _ _

theorem load_injective : Function.Injective L.load := by
  intro x y he
  funext e
  rw [← L.load_assign x e, ← L.load_assign y e, he]

theorem load_local (x y : G.End → Bool) (p : Packet n r L.d) (i : Cube n × Fin h)
    (he : ∀ e, L.assign e = (p, i) → x e = y e) : L.load x p i = L.load y p i := by
  by_cases ho : ∃ e, L.assign e = (p, i)
  · obtain ⟨e, h⟩ := ho
    simpa [load, ← h, L.assign.injective.extend_apply] using he e h
  · simp [load, Function.extend_apply' _ _ _ ho]

end Layout

theorem Expansion.full_product {P : Type} [Fintype P] [DecidableEq P]
    (A : Expansion F n h) (x y : P → Block n h) :
    (∑ s : P → A.I, ∏ p, A.weight (s p) (x p) (y p)) = if x = y then 1 else 0 := by
  rw [← Fintype.prod_sum (fun p j => A.weight j (x p) (y p))]
  simp_rw [A.full]
  by_cases he : x = y
  · simp [he]
  · rw [if_neg he]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp he
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

open Classical in
/-- A network with independent slot bits on the two sides of every edge.
The full sum over packet selectors restores all the wire equalities. -/
theorem Layout.eval (L : Layout G n r h) (A : Expansion F n h) (x : Val a) (y : Val b) :
    G.eval x y =
      ∑ u : G.End → Bool, ∑ v : G.End → Bool,
        (∏ i : G.V, G.normalized.vertex x y u (.inl i)) *
        (∏ i : G.Joint, G.normalized.vertex x y v (.inr i)) *
        ∑ s : Packet n r L.d → A.I, ∏ p, A.weight (s p) (L.load u p) (L.load v p) := by
  simp only [A.full_product, L.load_injective.eq_iff, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [← G.eval_normalized]
  unfold Diagram.eval
  apply Finset.sum_congr
  · ext; simp
  · exact fun _ _ => Fintype.prod_sum_type _

end OAI.LinearAlgebra.MatrixExponent.Diagonal
end

section
/-! # Locality and cost of a coordinate cut -/

namespace OAI.LinearAlgebra.MatrixExponent.Diagonal

open Spectral
variable {F : Type} [Field F] {a b : Wire} {G : Diagram F a b} {n r h : ℕ}

/-- A template meets at most two groups at a fixed coordinate. -/
def group (p : Template n r) (i : Fin n) (s : Bool) : Fin r :=
  if s then p.2 i else p.1 i

theorem Layout.end_groups (L : Layout G n r h) (e : G.End) (i : Fin n) :
    let p := L.assign e
    L.color (.inl (G.station e)) i = group p.1.1 i (p.2.1 i) ∧
    L.color (.inr (G.junction e)) i = group p.1.1 i (!(p.2.1 i)) := by
  have h := L.follows e
  exact ⟨(congrArg (fun x => x.1 i) h).symm, by
    simpa [endpoints, opposite, corner, group, Cube.flip] using
      (congrArg (fun x => x.2 i) h).symm⟩

/-- A side table needs no slot bits from other groups. -/
theorem Layout.side_local (L : Layout G n r h) (A : Expansion F n h)
    (p : Packet n r L.d) (s : A.I) (i : Fin n) (b : Bool)
    (u u' v v' : G.End → Bool) (z : Fin (A.cross s i) → Bool)
    (hu : ∀ e, L.color (.inl (G.station e)) i = group p.1 i b → u e = u' e)
    (hv : ∀ e, L.color (.inr (G.junction e)) i = group p.1 i b → v e = v' e) :
    A.side s i b (L.load u p) (L.load v p) z = A.side s i b (L.load u' p) (L.load v' p) z := by
  apply A.depends
  · intro q hq
    apply L.load_local
    intro e he
    apply hu
    rw [(L.end_groups e i).1, he, hq]
  · intro q hq
    apply L.load_local
    intro e he
    apply hv
    have heq : (!(q.1 i)) = b := by cases ha : q.1 i <;> cases b <;> simp_all
    rw [(L.end_groups e i).2, he, heq]

variable {P : Type} [Fintype P]

/-- The cut may depend on the complete selector tuple. The cost is
bounded uniformly over all such tuples. -/
theorem Expansion.coordinate (A : Expansion F n h) (hn : 0 < n) (L : ℕ)
    (hc : ∀ s, L * ∑ i, A.cross s i ≤ n * Fintype.card (Cube n) * h)
    (hl : L * Nat.clog 2 (Fintype.card A.I) ≤ h) (s : P → A.I) :
    ∃ i : Fin n, (∀ j, ∑ p, A.cross (s p) i ≤ ∑ p, A.cross (s p) j) ∧
      L * (∑ p, (A.cross (s p) i + Nat.clog 2 (Fintype.card A.I))) ≤
        2 * Fintype.card P * Fintype.card (Cube n) * h := by
  let c (i : Fin n) := ∑ p, A.cross (s p) i
  obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ c ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hsum : n * (L * c i) ≤ n * (Fintype.card P * Fintype.card (Cube n) * h) := by
    calc
      _ = ∑ _ : Fin n, L * c i := by simp
      _ ≤ ∑ j : Fin n, L * c j :=
        Finset.sum_le_sum (fun j hj => Nat.mul_le_mul_left _ (hi j hj))
      _ = ∑ p, L * ∑ j, A.cross (s p) j := by
        simp only [c, Finset.mul_sum]
        rw [Finset.sum_comm]
      _ ≤ ∑ _p : P, n * Fintype.card (Cube n) * h := Finset.sum_le_sum (fun p _ => hc (s p))
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]; ring
  have hcross := (Nat.mul_le_mul_left_iff hn).1 hsum
  refine ⟨i, fun j => hi j (Finset.mem_univ j), ?_⟩
  have hbits := Nat.mul_le_mul_left (Fintype.card P)
    (hl.trans (Nat.le_mul_of_pos_left h (Fintype.card_pos (α := Cube n))))
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_add]
  exact (Nat.add_le_add hcross (by simpa only [mul_left_comm, mul_assoc] using hbits)).trans_eq
    (by ring)

end OAI.LinearAlgebra.MatrixExponent.Diagonal
end

section
/-! # Choosing which packets to cut after their selectors are known -/

namespace OAI.LinearAlgebra.MatrixExponent.Diagonal.Expansion

variable {F : Type} [Field F] {n h : ℕ} (A : Expansion F n h)

def width (s : A.I) (i : Fin n) (b : Bool) : ℕ :=
  if b then A.cross s i else 0

def value (s : A.I) (i : Fin n) (x y : Block n h) :
    (b : Bool) → (Fin (A.width s i b) → Bool) → F
  | false, _ => A.weight s x y
  | true, z => A.side s i false x y z * A.side s i true x y z

/-- An uncut packet has exactly one assignment of zero bits, avoiding
an extra multiplicity in the field. -/
theorem sum_value (s : A.I) (i : Fin n) (x y : Block n h) (b : Bool) :
    ∑ z, A.value s i x y b z = A.weight s x y := by
  cases b
  · change (∑ _z : Fin 0 → Bool, A.weight s x y) = _
    simp
  · exact (A.split s i x y).symm

variable {P : Type}

abbrev Wires (s : P → A.I) (i : Fin n) (b : P → Bool) :=
  (p : P) → Fin (A.width (s p) i (b p)) → Bool

variable [Fintype P] [DecidableEq P]

theorem sum_wires (x y : P → Block n h) (s : P → A.I) (i : Fin n) (b : P → Bool) :
    (∑ z : A.Wires s i b, ∏ p, A.value (s p) i (x p) (y p) (b p) (z p)) =
      ∏ p, A.weight (s p) (x p) (y p) := by
  rw [← Fintype.prod_sum (fun p z => A.value (s p) i (x p) (y p) (b p) z)]
  simp only [sum_value]

/-- Both the coordinate and the subset of packets to split may depend
on the entire selector tuple. -/
theorem adaptive (x y : P → Block n h) (cut : (P → A.I) → Fin n)
    (split : (P → A.I) → P → Bool) :
    (∑ s, ∑ z : A.Wires s (cut s) (split s),
      ∏ p, A.value (s p) (cut s) (x p) (y p) (split s p) (z p)) =
      if x = y then 1 else 0 := by
  simp only [sum_wires, A.full_product]

end OAI.LinearAlgebra.MatrixExponent.Diagonal.Expansion
end

/-! unit 2: OAI.LinearAlgebra.MatrixExponent.Spectral.Extra -/
/-!
# Closing sites in the presence of additional trivial legs

A closure uses one covector on each removed leg. An additional site
with a trivial source leg remains trivial until the final restriction.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Spectral

variable {K S U V : Type} [Field K] [Fintype S] [Fintype U] [Fintype V]

namespace Raw

/-- Insert trivial legs in the middle, preserving the last set of legs. -/
def extra (V : Type) (A : Raw K (S ⊕ U)) : Raw K ((S ⊕ V) ⊕ U) where
  leg := Sum.elim (Sum.elim (fun s => A.leg (.inl s)) (fun _ => Unit)) (fun u => A.leg (.inr u))
  fleg := Sum.rec (Sum.rec (fun s => A.fleg (.inl s)) (fun _ => inferInstanceAs (Fintype Unit)))
    (fun u => A.fleg (.inr u))
  term := A.term
  factor i := Sum.rec (Sum.rec (fun s => A.factor i (.inl s)) (fun _ _ => 1))
    (fun u => A.factor i (.inr u))

private theorem coeff_extra (A : Raw K (S ⊕ U)) (x : ∀ s, (extra V A).leg s) :
    (extra V A).coeff x =
      A.coeff (Sum.rec (fun s => x (.inl (.inl s))) (fun u => x (.inr u))) := by
  simp only [coeff, Fintype.prod_sum_type]
  change (∑ i : A.term, ((∏ s, A.factor i (.inl s) (x (.inl (.inl s)))) * ∏ _ : V, (1 : K)) *
    ∏ u, A.factor i (.inr u) (x (.inr u))) = _
  simp only [Finset.prod_const_one, mul_one]

theorem group_extra {O : Subring K} [DecidableEq S] [DecidableEq U] [DecidableEq V] (A : Raw K (S ⊕ U)) :
    (Valued.equiv O).r (A.group (Sum.map (Sum.inl : S → S ⊕ V) id)) (extra V A) := by
  let f : S ⊕ U → (S ⊕ V) ⊕ U := Sum.map Sum.inl id
  let E := extra V A
  let F (s : (S ⊕ V) ⊕ U) (x : E.leg s) : (A.group f).leg s :=
    fun t => match t with
      | ⟨.inl _, h⟩ => cast (congrArg E.leg h.symm) x
      | ⟨.inr _, h⟩ => cast (congrArg E.leg h.symm) x
  let G (s : (S ⊕ V) ⊕ U) : (A.group f).leg s → E.leg s :=
    match s with
    | .inl (.inl a) => fun x => x ⟨.inl a, rfl⟩
    | .inl (.inr _) => fun _ => ()
    | .inr u => fun x => x ⟨.inr u, rfl⟩
  constructor
  · refine .pullback F fun x => ?_
    erw [coeff_extra, coeff_group]
    exact congrArg A.coeff (funext fun t => by cases t <;> rfl)
  · refine .pullback G fun x => ?_
    erw [coeff_group, coeff_extra]
    exact congrArg A.coeff (funext fun t => by cases t <;> rfl)

variable [Nonempty S]

private theorem coeff_close (A : Raw K (S ⊕ U)) (v : A.Covectors) (x : ∀ s, (A.close v).leg s) :
    (A.close v).coeff x = ∑ i : A.term, (∏ s, A.factor i (.inl s) (x s)) * A.scalar v i := by
  classical
  change (∑ i : A.term, ∏ s, A.factor i (.inl s) (x s) * weight (A.scalar v i) s) = _
  simp only [Finset.prod_mul_distrib]
  simp [weight]

theorem close_extra {O : Subring K} (A : Raw K (S ⊕ U)) (v : (extra V A).Covectors) :
    (Valued.equiv O).r ((extra V A).close v) (pad V (A.close v)) := by
  refine Valued.equiv_coeff (fun _ => Equiv.refl _) fun x => ?_
  erw [coeff_close, pad_coeff, coeff_close]
  simp only [Fintype.prod_sum_type]
  change (∑ i : A.term, ((∏ s, A.factor i (.inl s) (x (.inl s))) * ∏ _ : V, (1 : K)) *
    A.scalar v i) = _
  simp only [Finset.prod_const_one, mul_one]
  rfl

end Raw

namespace Tensor

theorem close_extra [Nonempty S] [DecidableEq S] [DecidableEq V] [DecidableEq U]
    {A : Tensor K (S ⊕ U)} {B : Tensor K (S ⊕ V)}
    (h : pad U B ≤ place (Sum.map Sum.inl id) A) :
    ∃ C : Tensor K S, B ≤ pad V C ∧ pad U C ≤ A := by
  revert h
  refine Quotient.inductionOn A fun a h => ?_
  change pad U B ≤ ofRaw (a.group _) at h
  rw [ofRaw_eq (Valued.forget_equiv (Raw.group_extra (O := ⊤) a)), pad_le_ofRaw_iff] at h
  obtain ⟨v, hv⟩ := h
  rw [ofRaw_eq (Valued.forget_equiv (Raw.close_extra (O := ⊤) a v))] at hv
  exact ⟨ofRaw (a.close v), hv, pad_close_le U a v⟩

end Tensor
end OAI.LinearAlgebra.MatrixExponent.Spectral

/-! unit 3: OAI.LinearAlgebra.MatrixExponent.Spectral.Span -/
/-!
# Ordinary linear combinations and bipartite decompositions
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Spectral.Tensor

variable {K S J U : Type} [Field K] [Fintype S] [Nonempty S] [Fintype J]
  (X : S → Type) [∀ s, Fintype (X s)] (T : (∀ s, X s) → K)

theorem span_le (V : J → (∀ s, X s) → K) (a : J → K) (h : ∀ x, T x = ∑ j, a j * V j x) :
    ofRaw (Raw.ofTable X T) ≤ ∑ j, ofRaw (Raw.ofTable X (V j)) := by
  classical
  let A j := Raw.ofTable X (V j)
  let w j s := if s = Classical.arbitrary S then a j else 1
  let M j (s : S) (x y : X s) := if y = x then w j s else 0
  refine (Raw.restriction_sum_iff A (Raw.ofTable X T) Finset.univ).mpr ⟨M, fun x => ?_⟩
  change (∀ s, X s) at x
  rw [Raw.coeff_ofTable, h]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Raw.coeff_ofTable X (V j) x]
  change a j * (∑ i : (A j).term, ∏ s, (A j).factor i s (x s)) =
    ∑ i : (A j).term, ∏ s, ∑ y : X s, M j s (x s) y * (A j).factor i s y
  simp only [M, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.prod_mul_distrib, Finset.mul_sum]
  simp [w]

variable [DecidableEq S] [Fintype U] [DecidableEq U]

/-- Transport two groups of sites to two endpoints. A separated-variable
expansion costs no more than one wire indexed by the summands. -/
theorem separated_le (B : S → Prop) [DecidablePred B] (L R : J → (∀ s, X s) → K)
    (h : ∀ x, T x = ∑ j, L j x * R j x)
    (hL : ∀ j x y, (∀ s, B s → x s = y s) → L j x = L j y)
    (hR : ∀ j x y, (∀ s, ¬ B s → x s = y s) → R j x = R j y) (m o : U) :
    place (fun s => if B s then m else o) (ofRaw (Raw.ofTable X T)) ≤
      wire K m o (Fintype.card J) := by
  classical
  let f s := decide (B s)
  let g (b : Bool) := if b then m else o
  let A := Raw.ofTable X T
  by_cases hx : Nonempty (∀ s, X s)
  swap
  · have hz : ofRaw A = 0 := (ofRaw_eq_zero A).mpr (fun x => False.elim (hx ⟨x⟩))
    let _ : Nonempty U := ⟨m⟩
    rw [show ofRaw (Raw.ofTable X T) = 0 from hz, place_zero]
    exact zero_le _
  let fill (b : Bool) (x : (A.group f).leg b) (s : S) : X s :=
    if hs : f s = b then x ⟨s, hs⟩ else hx.some s
  let D : Raw K Bool :=
    ⟨(A.group f).leg, J, fun j b x => if b then L j (fill b x) else R j (fill b x)⟩
  have he : A.group f ≈ D := by
    refine Raw.equiv_coeff (fun _ => Equiv.refl _) fun x => ?_
    let v (s : S) : X s := x (f s) ⟨s, rfl⟩
    have hv (b : Bool) (s : S) (hs : f s = b) : v s = fill b (x b) s := by
      subst b
      unfold fill
      erw [dif_pos (show f s = f s from rfl)]
    rw [Raw.coeff_group]
    change A.coeff v = D.coeff x
    rw [show A.coeff v = T v from Raw.coeff_ofTable _ _ _, h]
    refine Finset.sum_congr rfl fun j _ => ?_
    change _ = ∏ b : Bool, if b then L j (fill b (x b)) else R j (fill b (x b))
    rw [Fintype.prod_bool]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact congrArg₂ (· * ·) (hL _ _ _ (fun s hs => hv _ _ (by simp [f, hs])))
      (hR _ _ _ (fun s hs => hv _ _ (by simp [f, hs])))
  have hd : place f (ofRaw A) ≤ wire K true false (Fintype.card J) := by
    rw [place_ofRaw, ofRaw_eq he, wire, show ({true, false} : Finset Bool) = Finset.univ by decide,
      shared_all]
    exact le_term_count D
  have hg := place_mono g hd
  rw [← place_comp, place_wire] at hg
  have e : g ∘ f = fun s => if B s then m else o := by ext s; simp [g, f]
  rw [e] at hg
  exact hg

end OAI.LinearAlgebra.MatrixExponent.Spectral.Tensor

/-! unit 4: OAI.LinearAlgebra.TensorSpectrum.Growth -/
/-!
# Exact scalar growth from the diagonal inequalities

The auxiliary sequence is indexed from zero: `growthFactor n` is the paper's
`G_(n+1)`.  Cubing its recurrence gives the exact estimate `n + 1 ≤ G_(n+1)^3`.
Thus no logarithmic asymptotic estimate is needed for this component.

This module proves only the scalar consequence of the two diagonal inequalities.
It does not assume or assert that a tensor character supplies those inequalities.
-/

namespace OAI.LinearAlgebra.TensorSpectrum

noncomputable def growthFactor : ℕ → ℝ
  | 0 => 1
  | n + 1 => (1 + 1 / (3 * ((n : ℝ) + 1))) * growthFactor n

theorem growthFactor_pos (n : ℕ) : 0 < growthFactor n := by
  induction n with
  | zero => norm_num [growthFactor]
  | succ n ih =>
      rw [growthFactor]
      positivity

theorem growthFactor_cube (n : ℕ) : (n : ℝ) + 1 ≤ growthFactor n ^ 3 := by
  induction n with
  | zero => norm_num [growthFactor]
  | succ n ih =>
      let a : ℝ := (n : ℝ) + 1
      let u : ℝ := 1 / (3 * a)
      have ha : 0 < a := by dsimp [a]; positivity
      have hu : 0 ≤ u := by dsimp [u]; positivity
      have hau : 3 * a * u = 1 := by
        dsimp [u]
        field_simp
      have hstep : a + 1 ≤ (1 + u) ^ 3 * a := by
        have h₂ : 0 ≤ a * u ^ 2 := mul_nonneg ha.le (sq_nonneg u)
        have h₃ : 0 ≤ a * u ^ 3 := mul_nonneg ha.le (pow_nonneg hu 3)
        nlinarith
      have ih' : a ≤ growthFactor n ^ 3 := ih
      have hfactor : 0 ≤ (1 + u) ^ 3 := by positivity
      have hmul := mul_le_mul_of_nonneg_left ih' hfactor
      change ((n + 1 : ℕ) : ℝ) + 1 ≤
        ((1 + 1 / (3 * ((n : ℝ) + 1))) * growthFactor n) ^ 3
      rw [mul_pow]
      push_cast
      exact hstep.trans hmul

theorem diagonal_lower_bounds
    (D g : ℕ → ℝ)
    (hD : D 1 = 1) (hg : g 1 = 1)
    (hupper : ∀ a : ℕ, 1 ≤ a →
      D a ≤ ((3 * (a : ℝ) - 1) / 2) * g a)
    (hstep : ∀ a : ℕ, 1 ≤ a →
      D a + g a + g (a + 1) ≤ D (a + 1))
    (n : ℕ) :
    growthFactor n ≤ g (n + 1) ∧
      ((3 * ((n : ℝ) + 1) - 1) / 2) * growthFactor n ≤ D (n + 1) := by
  induction n with
  | zero => norm_num [growthFactor, hD, hg]
  | succ n ih =>
      let a : ℝ := (n : ℝ) + 1
      let u : ℝ := 1 / (3 * a)
      let G : ℝ := growthFactor n
      have ha : 0 < a := by dsimp [a]; positivity
      have hden : 3 * a ≠ 0 := ne_of_gt (by positivity)
      have hupper' := hupper (n + 1 + 1) (by omega)
      have hstep' := hstep (n + 1) (by omega)
      have hgprev : G ≤ g (n + 1) := ih.1
      have hDprev : ((3 * a - 1) / 2) * G ≤ D (n + 1) := ih.2
      have hupper'' : D (n + 1 + 1) ≤
          ((3 * (a + 1) - 1) / 2) * g (n + 1 + 1) := by
        simpa [a, Nat.cast_add, Nat.cast_one] using hupper'
      have hidentity : 3 * a * ((1 + u) * G) = (3 * a + 1) * G := by
        dsimp [u]
        field_simp
      have hgnext : (1 + u) * G ≤ g (n + 1 + 1) := by
        apply (mul_le_mul_iff_right₀ (show 0 < 3 * a by positivity)).mp
        rw [hidentity]
        nlinarith [hupper'', hstep', hgprev, hDprev]
      have hDidentity :
          ((3 * (a + 1) - 1) / 2) * ((1 + u) * G) =
            ((3 * a - 1) / 2) * G + G + (1 + u) * G := by
        dsimp [u]
        field_simp; ring
      have hDnext : ((3 * (a + 1) - 1) / 2) * ((1 + u) * G) ≤
          D (n + 1 + 1) := by
        rw [hDidentity]
        exact (add_le_add (add_le_add hDprev hgprev) hgnext).trans hstep'
      constructor
      · simpa [growthFactor, a, u, G] using hgnext
      · simpa [growthFactor, a, u, G, Nat.cast_add, Nat.cast_one] using hDnext

theorem diagonalCubicGrowth
    (D g : ℕ → ℝ)
    (hD : D 1 = 1) (hg : g 1 = 1)
    (_hgnonneg : ∀ a : ℕ, 1 ≤ a → 0 ≤ g a)
    (hupper : ∀ a : ℕ, 1 ≤ a →
      D a ≤ ((3 * (a : ℝ) - 1) / 2) * g a)
    (hstep : ∀ a : ℕ, 1 ≤ a →
      D a + g a + g (a + 1) ≤ D (a + 1)) :
    ∀ a : ℕ, 1 ≤ a → (a : ℝ) ^ 4 ≤ (D a) ^ 3 := by
  intro a ha
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
  have hlow := (diagonal_lower_bounds D g hD hg hupper hstep n).2
  have hG : 0 ≤ growthFactor n := (growthFactor_pos n).le
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hcoef : (n : ℝ) + 1 ≤ (3 * ((n : ℝ) + 1) - 1) / 2 := by
    linarith
  have hprod : ((n : ℝ) + 1) * growthFactor n ≤ D (n + 1) :=
    (mul_le_mul_of_nonneg_right hcoef hG).trans hlow
  have hprodnonneg : 0 ≤ ((n : ℝ) + 1) * growthFactor n := by positivity
  have hcube := pow_le_pow_left₀ hprodnonneg hprod 3
  have hGc := growthFactor_cube n
  have hmult := mul_le_mul_of_nonneg_left hGc
    (show 0 ≤ ((n : ℝ) + 1) ^ 3 by positivity)
  push_cast
  calc
    ((n : ℝ) + 1) ^ 4 = ((n : ℝ) + 1) ^ 3 * ((n : ℝ) + 1) := by ring
    _ ≤ ((n : ℝ) + 1) ^ 3 * growthFactor n ^ 3 := hmult
    _ = (((n : ℝ) + 1) * growthFactor n) ^ 3 := (mul_pow _ _ _).symm
    _ ≤ (D (n + 1)) ^ 3 := hcube

end OAI.LinearAlgebra.TensorSpectrum

/-! unit 5: OAI.LinearAlgebra.TensorSpectrum.GrowthRow -/
/-!
# Finite row bounds

For a concave positive row, one application of tripling bounds the row value
by a shifted index times the current increment.  Finite secant inequalities
then give the same bound for every increment.  Taking the infimum supplies
the slope required by the diagonal argument, without an asymptotic limit.
-/

namespace OAI.LinearAlgebra.TensorSpectrum

def rowDifference (x : ℕ → ℝ) (n : ℕ) : ℝ := x (n + 1) - x n

theorem row_secant_bounds
    (x : ℕ → ℝ) (hdec : Antitone (rowDifference x)) (n k : ℕ) :
    x (n + k) ≤ x n + (k : ℝ) * rowDifference x n ∧
      x n + (k : ℝ) * rowDifference x (n + k) ≤ x (n + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hdn := hdec (show n ≤ n + k by omega)
      have hdk := hdec (show n + k ≤ n + (k + 1) by omega)
      have hscaled := mul_le_mul_of_nonneg_left hdk (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
      have hdelta : x (n + (k + 1)) = x (n + k) + rowDifference x (n + k) := by
        dsimp [rowDifference]
        simp only [Nat.add_assoc]
        ring
      constructor
      · push_cast
        linarith [ih.1]
      · push_cast
        linarith [ih.2]

theorem row_local_bound
    (x : ℕ → ℝ) (a : ℕ)
    (hdec : Antitone (rowDifference x))
    (htrip : ∀ n : ℕ, 3 * x n ≤ x (3 * n + a + 1))
    (n : ℕ) :
    x n ≤ ((n : ℝ) + ((a : ℝ) + 1) / 2) * rowDifference x n := by
  have hsec := (row_secant_bounds x hdec n (2 * n + a + 1)).1
  have hindex : n + (2 * n + a + 1) = 3 * n + a + 1 := by omega
  rw [hindex] at hsec
  push_cast at hsec
  have ht := htrip n
  nlinarith

theorem row_bound_by_every_increment
    (x : ℕ → ℝ) (a : ℕ)
    (hdec : Antitone (rowDifference x))
    (htrip : ∀ n : ℕ, 3 * x n ≤ x (3 * n + a + 1))
    (n m : ℕ) :
    x n ≤ ((n : ℝ) + ((a : ℝ) + 1) / 2) * rowDifference x m := by
  rcases le_total n m with hnm | hmn
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
    have hlo := (row_secant_bounds x hdec n k).2
    have hup := row_local_bound x a hdec htrip (n + k)
    push_cast at hup
    linarith
  · have hd := hdec hmn
    have hc : 0 ≤ (n : ℝ) + ((a : ℝ) + 1) / 2 := by positivity
    exact (row_local_bound x a hdec htrip n).trans
      (mul_le_mul_of_nonneg_left hd hc)

noncomputable def rowSlope (x : ℕ → ℝ) : ℝ := sInf (Set.range (rowDifference x))

theorem row_slope_properties
    (x : ℕ → ℝ) (a : ℕ)
    (hpos : ∀ n : ℕ, 0 < x n)
    (hdec : Antitone (rowDifference x))
    (htrip : ∀ n : ℕ, 3 * x n ≤ x (3 * n + a + 1)) :
    0 ≤ rowSlope x ∧
      (∀ n : ℕ, rowSlope x ≤ rowDifference x n) ∧
      (∀ n : ℕ, x n ≤ ((n : ℝ) + ((a : ℝ) + 1) / 2) * rowSlope x) := by
  have hdnonneg : ∀ n : ℕ, 0 ≤ rowDifference x n := by
    intro n
    have hlocal := row_local_bound x a hdec htrip n
    have hc : 0 ≤ (n : ℝ) + ((a : ℝ) + 1) / 2 := by positivity
    by_contra! hneg
    have hm := mul_nonpos_of_nonneg_of_nonpos hc hneg.le
    linarith [hpos n]
  have hne : (Set.range (rowDifference x)).Nonempty := ⟨rowDifference x 0, 0, rfl⟩
  have hbounded : BddBelow (Set.range (rowDifference x)) := by
    refine ⟨0, ?_⟩
    rintro y ⟨n, rfl⟩
    exact hdnonneg n
  refine ⟨?_, ?_, ?_⟩
  · apply le_csInf hne
    rintro y ⟨n, rfl⟩
    exact hdnonneg n
  · intro n
    exact csInf_le hbounded ⟨n, rfl⟩
  · intro n
    have hc : 0 < (n : ℝ) + ((a : ℝ) + 1) / 2 := by positivity
    have hratio : x n / ((n : ℝ) + ((a : ℝ) + 1) / 2) ≤ rowSlope x := by
      apply le_csInf hne
      rintro y ⟨m, rfl⟩
      apply (div_le_iff₀ hc).mpr
      simpa [mul_comm] using row_bound_by_every_increment x a hdec htrip n m
    have hout := (div_le_iff₀ hc).mp hratio
    simpa [mul_comm] using hout

end OAI.LinearAlgebra.TensorSpectrum


