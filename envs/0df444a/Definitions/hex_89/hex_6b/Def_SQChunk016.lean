-- Prove2me | Definitions.hex_89.hex_6b.Def_SQChunk016
-- name    : SQChunk016
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-10T20:24:10.202655+00:00
-- url     : https://prove2.me/theorems/896b6486-b410-5032-84b5-114457c0e264
-- title:
--   Square exponentiation chunk 16
-- statement:
--   Chunk 16 of the modular Lean proof of the square-exponentiation spectral problem, in topo order after SQChunk015.
-- source:
--   Local v4.33.1 port; see handoffs/squareexp/chunk_16.metadata.json.

import Definitions.hex_7a.hex_b2.Def_SQChunk003
import Definitions.hex_c7.hex_c8.Def_SQChunk013
import Definitions.hex_da.hex_47.Def_SQChunk014
import Definitions.hex_a4.hex_b5.Def_SQChunk015
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Logic.Equiv.Fin.Basic

set_option autoImplicit false

/-! unit 0: OAI.LinearAlgebra.MatrixExponent.Coloring.Matching -/
/-!
# A perfect matching at arbitrary positive degree

Enlarge the edge array by one bit. Its second half contains a fixed
dummy matching of the supported vertices. Give each real and dummy
edge the quotient and remainder, respectively, when a power of two
is divided by the degree. Repeated halving deletes every dummy edge.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Coloring

variable {h k : ℕ}

def degree (f : Fin (2 ^ h) → Fin (2 ^ k)) (x : Fin (2 ^ h) → Bool) (j : Fin (2 ^ k)) :=
  (Finset.univ.filter fun i => x i = true ∧ f i = j).card

def Regular (S : Finset (Fin (2 ^ k))) (d : ℕ) (L R : Fin (2 ^ h) → Fin (2 ^ k))
    (x : Fin (2 ^ h) → Bool) : Prop :=
  (∀ j, degree L x j = if j ∈ S then d else 0) ∧
  (∀ j, degree R x j = if j ∈ S then d else 0)

def halves (h : ℕ) : Fin (2 ^ h) ⊕ Fin (2 ^ h) ≃ Fin (2 ^ (h + 1)) :=
  finSumFinEquiv.trans (finCongr (by rw [pow_succ, mul_two]))

def join {α : Type} (f g : Fin (2 ^ h) → α) := Sum.elim f g ∘ (halves h).symm

def dummyLabel (S : Finset (Fin (2 ^ k))) (i : Fin (2 ^ h)) : Fin (2 ^ k) :=
  if ha : i.val < S.card then (S.equivFin.symm ⟨i.val, ha⟩).val else 0

def dummy (h : ℕ) : Fin (2 ^ (h + 1)) → Bool := join (fun _ => false) (fun _ => true)

def weights (S : Finset (Fin (2 ^ k))) (d : ℕ) (x : Fin (2 ^ h) → Bool) :=
  join (fun i => if x i then 2 ^ (h + 1) / d else 0)
    (fun i => if i.val < S.card then 2 ^ (h + 1) % d else 0)

def matching (S : Finset (Fin (2 ^ k))) (d : ℕ) (L R : Fin (2 ^ h) → Fin (2 ^ k))
    (x : Fin (2 ^ h) → Bool) (i : Fin (2 ^ h)) : Bool :=
  let y := (halve (join L (dummyLabel S)) (join R (dummyLabel S)) (dummy h))^[h + 1]
    (weights S d x)
  decide (y (halves h (.inl i)) = 1)

private theorem sum_halves (m : Fin (2 ^ (h + 1)) → ℕ) :
    ∑ i, m i = ∑ i, m (halves h (.inl i)) + ∑ i, m (halves h (.inr i)) := by
  rw [← (halves h).sum_comp, Fintype.sum_sum_type]

private theorem stock_join (f g : Fin (2 ^ h) → Fin (2 ^ k)) (m : Fin (2 ^ (h + 1)) → ℕ)
    (j : Fin (2 ^ k)) :
    stock (join f g) m j = stock f (fun i => m (halves h (.inl i))) j +
      stock g (fun i => m (halves h (.inr i))) j := by
  simp only [stock, Finset.sum_filter]
  rw [sum_halves]
  simp only [join, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]

private theorem stock_uniform (f : Fin (2 ^ h) → Fin (2 ^ k)) (x : Fin (2 ^ h) → Bool)
    (a : ℕ) (j : Fin (2 ^ k)) :
    stock f (fun i => if x i then a else 0) j = degree f x j * a := by
  unfold stock degree
  rw [← Finset.sum_filter, Finset.sum_const, Finset.filter_filter]
  simp only [and_comm, nsmul_eq_mul, Nat.cast_id]

private theorem dummy_degree (S : Finset (Fin (2 ^ k))) (hs : S.card ≤ 2 ^ h) (j : Fin (2 ^ k)) :
    degree (dummyLabel (h := h) S) (fun i => decide (i.val < S.card)) j =
      if j ∈ S then 1 else 0 := by
  let P := Finset.univ.filter (fun i : Fin (2 ^ h) => i.val < S.card ∧ dummyLabel S i = j)
  suffices P.card = if j ∈ S then 1 else 0 by simpa [P, degree] using this
  by_cases hj : j ∈ S
  · let i := (S.equivFin ⟨j, hj⟩).castLE hs
    have h : P = {i} := by
      ext t
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨ht, he⟩
        rw [dummyLabel, dif_pos ht] at he
        have hh : S.equivFin.symm ⟨t.val, ht⟩ = ⟨j, hj⟩ := Subtype.ext he
        exact Fin.ext (congrArg (fun t : Fin S.card => t.val) (S.equivFin.symm_apply_eq.mp hh))
      · rintro rfl
        simp [dummyLabel, i]
    simp [h, hj]
  · have h : P = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨ht, he⟩ := (Finset.mem_filter.mp hi).2
      rw [dummyLabel, dif_pos ht] at he
      exact hj (he ▸ (S.equivFin.symm ⟨i.val, ht⟩).property)
    simp [h, hj]

variable {S : Finset (Fin (2 ^ k))} {d : ℕ} {L R : Fin (2 ^ h) → Fin (2 ^ k)} {x : Fin (2 ^ h) → Bool}

private theorem regular_stock (hs : S.card ≤ 2 ^ h)
    (he : ∀ j, degree L x j = if j ∈ S then d else 0) (j : Fin (2 ^ k)) :
    stock (join L (dummyLabel S)) (weights S d x) j = if j ∈ S then 2 ^ (h + 1) else 0 := by
  rw [stock_join]
  simp only [weights, join, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
  have hg := stock_uniform (dummyLabel (h := h) S) (fun i => decide (i.val < S.card))
    (2 ^ (h + 1) % d) j
  simp only [decide_eq_true_eq, dummy_degree S hs] at hg
  rw [stock_uniform, he, hg]
  by_cases hj : j ∈ S
  · simp only [hj, ite_true, one_mul, Nat.div_add_mod]
  · simp [hj]

private theorem few_dummies (hd : 1 ≤ d) (hs : S.card * d ≤ 2 ^ h) :
    dummyStock (dummy h) (weights S d x) < 2 ^ (h + 1) := by
  rw [dummyStock, Finset.sum_filter, sum_halves]
  simp only [dummy, weights, join, Function.comp_apply, Equiv.symm_apply_apply,
    Sum.elim_inl, Sum.elim_inr, Bool.false_eq_true, ite_false, ite_true, Finset.sum_const_zero, zero_add]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
  have hb : (Finset.univ.filter fun i : Fin (2 ^ h) => i.val < S.card).card ≤ S.card := by
    refine le_trans (Finset.card_le_card_of_injOn (t := Finset.range S.card)
      Fin.val ?_ Fin.val_injective.injOn) (Finset.card_range _).le
    exact fun _ hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
  exact ((Nat.mul_le_mul hb (Nat.mod_lt _ hd).le).trans hs).trans_lt
    (by rw [pow_succ]; have := Nat.two_pow_pos h; omega)

theorem Regular.matching (he : Regular S d L R x) (hd : 1 ≤ d) (hs : S.card * d ≤ 2 ^ h) :
    Regular S 1 L R (matching S d L R x) ∧ ∀ i, matching S d L R x i = true → x i = true := by
  have sz := (Nat.le_mul_of_pos_right _ hd).trans hs
  let y := (halve (join L (dummyLabel S)) (join R (dummyLabel S)) (dummy h))^[h + 1] (weights S d x)
  obtain ⟨hl, hr, hm, hz⟩ := perfect S (regular_stock sz he.1) (regular_stock sz he.2) (few_dummies hd hs)
  have hz' (i : Fin (2 ^ h)) : y (halves h (.inr i)) = 0 := hz _ (by simp [dummy, join])
  let Y := MatrixExponent.Coloring.matching S d L R x
  have hy (i) : Y i = true ↔ y (halves h (.inl i)) = 1 := decide_eq_true_iff
  have aux (p : Fin (2 ^ h) → Fin (2 ^ k))
      (hp : ∀ j, stock (join p (dummyLabel S)) y j = if j ∈ S then 1 else 0) (j : Fin (2 ^ k)) :
      degree p Y j = if j ∈ S then 1 else 0 := by
    let m (i) := y (halves h (.inl i))
    have hv (k) : stock p m k = if k ∈ S then 1 else 0 := by
      rw [← hp, stock_join]
      simp [stock, hz', m]
    have hunit : m = (fun i => if Y i then 1 else 0) := by
      funext i
      have hh : m i ≤ stock p m (p i) := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (by simp)
      rw [hv] at hh
      simp only [hy]
      change m i = if m i = 1 then 1 else 0
      split_ifs at * <;> omega
    simpa [hunit, stock_uniform] using hv j
  refine ⟨⟨aux L hl, aux R hr⟩, fun i hi => ?_⟩
  have hc : y (halves h (.inl i)) ≤ weights S d x (halves h (.inl i)) := hm _
  rw [(hy i).mp hi] at hc
  by_contra e
  simp [weights, join, e] at hc

end OAI.LinearAlgebra.MatrixExponent.Coloring

/-! unit 1: OAI.LinearAlgebra.MatrixExponent.Coloring.Edges -/
/-!
# Parallel bisection of a regular bipartite graph

At odd degree a perfect matching takes the last colour. In the even
remainder, append the split bit to both endpoints. This encodes *both*
subproblems on the original edge array. One recursive call suffices.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Coloring

variable {h k : ℕ}

def retired (S : Finset (B k)) (d : ℕ) (L R : B h → B k)
    (x : B h → Bool) : B h → Bool :=
  if d % 2 = 0 then fun _ => false else matching S d L R x

def rest (x y : B h → Bool) (i : B h) := x i && !y i

def enlarge (S : Finset (B k)) : Finset (B (k + 1)) :=
  (S ×ˢ Finset.univ).image (Function.uncurry double)

def nextEnd (L : B h → B k) (b : B h → Bool) (i : B h) :=
  double (L i) (b i)

def combine (d : ℕ) (z b : Bool) (j : B h) : B h :=
  ⟨(if z then d - 1 else 2 * j.val + b.toNat) % 2 ^ h, Nat.mod_lt _ (Nat.two_pow_pos h)⟩

def recurse {k : ℕ} (fuel : ℕ) (S : Finset (B k)) (d : ℕ) (L R : B h → B k)
    (x : B h → Bool) : B h → B h :=
  match fuel with
  | 0 => fun _ => 0
  | n + 1 =>
    let y := retired S d L R x
    let a := rest x y
    let b := split L R a
    let c := recurse n (enlarge S) (d / 2) (nextEnd L b) (nextEnd R b) a
    fun i => combine d (y i) (b i) (c i)

def colours (S : Finset (B k)) (d : ℕ) (L R : B h → B k)
    (x : B h → Bool) : B h → B h :=
  recurse (h + 1) S d L R x

variable {S : Finset (B k)} {d : ℕ} {L R : B h → B k}
variable {x y : B h → Bool} {i j : B h}

private theorem degree_pos (hi : x i = true) : 0 < degree L x (L i) :=
  Finset.card_pos.mpr ⟨i, by simp [hi]⟩

private theorem Regular.degree_pos (he : Regular S d L R x) (hi : x i = true) : 0 < d := by
  have hp := Coloring.degree_pos (L := L) hi
  rw [he.1] at hp
  split_ifs at hp <;> omega

private theorem Regular.unique (he : Regular S d L R x) (hd : d ≤ 1)
    (hi : x i = true) (hj : x j = true) (hp : L i = L j ∨ R i = R j) : i = j := by
  have aux (f : B h → B k) (hf : ∀ u, degree f x u = if u ∈ S then d else 0)
      (eq : f i = f j) : i = j := by
    have hn : degree f x (f i) ≤ 1 := by rw [hf]; split <;> omega
    exact Finset.card_le_one.mp hn i (by simp [hi]) j (by simp [hj, eq])
  exact hp.elim (aux L he.1) (aux R he.2)

private theorem outgoing (he : Regular S d L R x) (hs : S.card * d ≤ 2 ^ h) :
    Regular S (d % 2) L R (retired S d L R x) ∧ ∀ i, retired S d L R x i = true → x i = true := by
  by_cases hd : d % 2 = 0
  · simp [retired, hd, Regular, degree]
  · rw [retired, if_neg hd, show d % 2 = 1 by omega]
    exact he.matching (by omega) hs

private theorem remaining (he : Regular S d L R x) (hy : Regular S (d % 2) L R y)
    (hsub : ∀ i, y i = true → x i = true) :
    Regular S (2 * (d / 2)) L R (rest x y) := by
  have aux (f : B h → B k) (j : B k) :
      degree f (rest x y) j + degree f y j = degree f x j := by
    let U := Finset.univ.filter (fun i => x i = true ∧ f i = j)
    let V := Finset.univ.filter (fun i => y i = true ∧ f i = j)
    have h : V ⊆ U := by
      intro i hi
      obtain ⟨hi, he⟩ := (Finset.mem_filter.mp hi).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub i hi, he⟩
    have hz : Finset.univ.filter (fun i => rest x y i = true ∧ f i = j) = U \ V := by
      ext i
      cases e : y i <;> simp [U, V, rest, e]
    unfold degree
    rw [hz]
    exact Finset.card_sdiff_add_card_eq_card h
  constructor
  · intro j
    have := aux L j
    rw [he.1, hy.1] at this
    split_ifs at * <;> omega
  · intro j
    have := aux R j
    rw [he.2, hy.2] at this
    split_ifs at * <;> omega


private theorem double_eq {i j : B k} {a b : Bool} :
    double i a = double j b ↔ i = j ∧ a = b := by
  rw [Fin.ext_iff]
  cases a <;> cases b <;> simp [double, Fin.ext_iff] <;> omega

private theorem double_surj (i : B (k + 1)) : ∃ j : B k, ∃ b, double j b = i := by
  have hi := i.isLt
  simp only [pow_succ] at hi
  refine ⟨⟨i.val / 2, by omega⟩, decide (i.val % 2 = 1), Fin.ext ?_⟩
  by_cases e : i.val % 2 = 1 <;> simp [double, e] <;> omega

private theorem mem_enlarge (u : B k) (b : Bool) : double u b ∈ enlarge S ↔ u ∈ S := by
  simp only [enlarge, Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true]
  constructor
  · rintro ⟨⟨i, z⟩, hi, he⟩
    exact (double_eq.mp he).1 ▸ hi
  · exact fun h => ⟨(u, b), h, rfl⟩

private theorem enlarge_cost (hs : S.card * d ≤ 2 ^ h) : (enlarge S).card * (d / 2) ≤ 2 ^ h := by
  have he : (enlarge S).card ≤ S.card * 2 :=
    Finset.card_image_le.trans_eq (by simp)
  calc
    _ ≤ S.card * 2 * (d / 2) := Nat.mul_le_mul_right _ he
    _ ≤ S.card * d := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (by omega)
    _ ≤ _ := hs

private theorem bisect (he : Regular S (2 * d) L R x) :
    Regular (enlarge S) d (nextEnd L (split L R x)) (nextEnd R (split L R x)) x := by
  have even (f : B h → B k) (hf : ∀ j, degree f x j = if j ∈ S then 2 * d else 0) :
      EvenFibers f x := by
    intro j
    change Even (degree f x j)
    rw [hf]
    split
    · exact ⟨d, two_mul d⟩
    · exact ⟨0, rfl⟩
  have eq (u : B (k + 1)) :
      degree (nextEnd L (split L R x)) x u = (if u ∈ enlarge S then d else 0) ∧
      degree (nextEnd R (split L R x)) x u = (if u ∈ enlarge S then d else 0) := by
    obtain ⟨j, b, rfl⟩ := double_surj u
    obtain ⟨hl, hr⟩ := split_balanced (even L he.1) (even R he.2) j b
    change _ = degree L x j at hl
    change _ = degree R x j at hr
    rw [he.1] at hl
    rw [he.2] at hr
    simp only [degree, nextEnd, mem_enlarge, double_eq]
    split_ifs at * <;> omega
  exact ⟨fun u => (eq u).1, fun u => (eq u).2⟩

private def Proper (d : ℕ) (L R : B h → B k) (x : B h → Bool) (c : B h → B h) :=
  ∀ i, x i = true → (c i).val < d ∧
    ∀ j, x j = true → c i = c j → (L i = L j ∨ R i = R j) → i = j

private theorem merge_proper {b : B h → Bool} {c : B h → B h} (hd : d ≤ 2 ^ h)
    (hy : Regular S (d % 2) L R y)
    (hc : Proper (d / 2) (nextEnd L b) (nextEnd R b) (rest x y) c) :
    Proper d L R x (fun i => combine d (y i) (b i) (c i)) := by
  let out i := combine d (y i) (b i) (c i)
  have literal (i : B h) (hi : x i = true) :
      (y i = true ∧ d % 2 = 1 ∧ (out i).val = d - 1) ∨
      (rest x y i = true ∧ (out i).val = 2 * (c i).val + (b i).toNat ∧
        (out i).val < 2 * (d / 2)) := by
    cases ey : y i
    · have hi' : rest x y i = true := by simp [rest, hi, ey]
      have hb : (b i).toNat < 2 := by cases b i <;> decide
      have ht := (hc i hi').1
      have he : (out i).val = 2 * (c i).val + (b i).toNat := by
        simp only [out, combine, ey, Bool.false_eq_true, ite_false]
        exact Nat.mod_eq_of_lt (by omega)
      exact .inr ⟨hi', he, by omega⟩
    · have ht := hy.degree_pos ey
      refine .inl ⟨rfl, by omega, ?_⟩
      simp only [out, combine, ey, ite_true]
      exact Nat.mod_eq_of_lt (by omega)
  intro i hi
  change (out i).val < d ∧ _
  refine ⟨by rcases literal i hi with h | h <;> omega, ?_⟩
  intro j hj he eq
  change out i = out j at he
  have hv := congrArg Fin.val he
  rcases literal i hi with ⟨hi, hdi, ei⟩ | ⟨hi, ei, hdi⟩ <;>
    rcases literal j hj with ⟨hj, hdj, ej⟩ | ⟨hj, ej, hdj⟩
  · exact hy.unique (by omega) hi hj eq
  · omega
  · omega
  · have ee : double (c i) (b i) = double (c j) (b j) :=
      Fin.ext (ei.symm.trans (hv.trans ej))
    obtain ⟨ec, eb⟩ := double_eq.mp ee
    apply (hc i hi).2 j hj ec
    exact eq.imp (fun h => double_eq.mpr ⟨h, eb⟩) (fun h => double_eq.mpr ⟨h, eb⟩)

private theorem proper (fuel : ℕ) (hd : d ≤ 2 ^ h) (hf : d < 2 ^ fuel)
    (hs : S.card * d ≤ 2 ^ h) (he : Regular S d L R x) :
    Proper d L R x (recurse fuel S d L R x) := by
  induction fuel generalizing k d x with
  | zero =>
    intro i hi
    have := he.degree_pos hi
    simp only [pow_zero] at hf
    omega
  | succ fuel ih =>
    obtain ⟨hy, hsub⟩ := outgoing he hs
    have hr := bisect (remaining he hy hsub)
    rw [pow_succ] at hf
    have hp := ih (d := d / 2) (by omega) (by omega) (enlarge_cost hs) hr
    rw [recurse]
    exact merge_proper hd hy hp

theorem edge_coloring {h k : ℕ} (S : Finset (B k)) (d : ℕ) (hd : d ≤ 2 ^ h)
    (hs : S.card * d ≤ 2 ^ h) (L R : B h → B k) (x : B h → Bool) (he : Regular S d L R x) :
    ∀ i, x i = true → (colours S d L R x i).val < d ∧
      ∀ j, x j = true → colours S d L R x i = colours S d L R x j →
        (L i = L j ∨ R i = R j) → i = j :=
  proper (h + 1) hd (by rw [pow_succ]; have := Nat.two_pow_pos h; omega) hs he

end OAI.LinearAlgebra.MatrixExponent.Coloring

/-! unit 2: OAI.LinearAlgebra.MatrixExponent.Coloring.Formula -/
noncomputable section

/-! # Indexing the three stages of a product permutation -/

namespace OAI.LinearAlgebra.MatrixExponent.Coloring

structure Chart (h : ℕ) where
  base : B h → B h
  location : B h → B h
  mask : B h → Bool
  support : Finset (B h)
  degree : ℕ

namespace Chart

variable {h : ℕ} (p : Chart h)

def label (y : B h → B h) := colours p.support p.degree p.base (p.base ∘ y) p.mask

def route (b c : B h → B h) (i : B h) : B h :=
  if p.mask i then p.location (b i + c i) else i

def left (y : B h → B h) := p.route p.base (p.label y)
def right (y : B h → B h) := p.route (p.base ∘ y) (p.label y)

def run (inv : (B h → B h) → (B h → B h)) (y : B h → B h) :=
  (y ∘ inv (p.right y), p.right y ∘ inv (p.left y), p.left y)

end Chart
end OAI.LinearAlgebra.MatrixExponent.Coloring
end

/-!
# Checking relations on a finite alphabet in parallel

Reject malformed encodings. The relation can be an arbitrary finite
table. Only the address inputs have unbounded width.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Coloring

open scoped Classical
variable {V : Type*} {t q : ℕ} (e : V ↪ B q) (R : V → (B t → V) → Prop)

def encode (V : Type*) [Fintype V] : V ↪ B (Fintype.card V) :=
  (Fintype.equivFin V).toEmbedding.trans (Fin.castLEEmb Nat.lt_two_pow_self.le)

def test (x : B q × (B t → B q)) : Bool :=
  decide (∃ y z, e y = x.1 ∧ e ∘ z = x.2 ∧ R y z)

def check (h : ℕ) (x : (B h → B q) × (B t → B h → B h)) (i : B h) : Bool :=
  test e R (x.1 i, fun j => x.1 (x.2 j i))

theorem check_iff (h : ℕ) (x : B h → B q) (g : B t → B h → B h) :
    (∀ i, check e R h (x, g) i = true) ↔
      ∃! y : B h → V, e ∘ y = x ∧ ∀ i, R (y i) (fun j => y (g j i)) := by
  simp only [check, test, decide_eq_true_eq]
  constructor
  · intro H
    choose y z hy hz he using H
    refine ⟨y, ⟨funext hy, fun i => ?_⟩, fun w hw => funext fun i => ?_⟩
    · have hh : z i = fun j => y (g j i) :=
        funext fun j => e.injective ((congrFun (hz i) j).trans (hy _).symm)
      rw [← hh]
      exact he i
    · exact e.injective ((congrFun hw.1 i).trans (hy i).symm)
  · rintro ⟨y, ⟨rfl, hy⟩, _⟩ i
    exact ⟨y i, fun j => y (g j i), rfl, rfl, hy i⟩

theorem cheap_check (F : Type) [Field F] :
    ∃ k₀, ∀ h k : ℕ, h ≤ k → k₀ ≤ k →
      Cheap F h k (.pair (.vec h (.addr q)) (.vec t (Perm h))) (.vec h .bit)
        (check e R h) 17 := by
  let A := Format.addr q
  let Y := Format.pair A (.vec t A)
  let k₀ := 2 * Y.width + Format.bit.width + Install.localCost Y.width * Format.bit.width
  refine ⟨max k₀ (max A.width (2 ^ t)), fun h k hh hk => ?_⟩
  obtain ⟨hl, ht⟩ := max_le_iff.mp hk
  obtain ⟨ha, ht⟩ := max_le_iff.mp ht
  let X := Format.pair (.vec h A) (.vec t (Perm h))
  have g := Cheap.neighbors F A h k t hh ha ht
  have hx : X.width ≤ 2 ^ h * (100 + k) ^ 12 := by
    obtain ⟨m, _, hm⟩ := g
    exact (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans hm)
  have hf : Cheap F 0 k Y .bit (test e R) 1 := Cheap.fixed F _ hl
  have hv := Cheap.map (A := Y) (D := .bit) (h := h) (fun _ => test e R) (fun _ => hf)
  have ans := (((Cheap.id F hx).fst.pair g).zip).comp hv
  simp only [Function.comp_def, id_eq] at ans
  exact ans

end OAI.LinearAlgebra.MatrixExponent.Coloring
end

/-! unit 3: OAI.LinearAlgebra.MatrixExponent.Coloring.Chart -/
/-!
# Three-stage routing on a packed product

At each end of an edge, add the edge colour to the fixed offset of
its fiber. Proper colouring makes both assignments permutations.
Composing one with the inverse of the other moves between fibers
while preserving colour.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Coloring

variable {h d : ℕ} {X A : Type} [Fintype X] [Fintype A]

private def pack (hs : Fintype.card A * d ≤ 2 ^ h) : A × Fin d ↪ B h :=
  (((Fintype.equivFin A).prodCongr (.refl _)).trans finProdFinEquiv).toEmbedding.trans
    (Fin.castLEEmb hs)

private def offset (hs : Fintype.card A * d ≤ 2 ^ h) (hd : 0 < d) : A ↪ B h :=
  ⟨fun i => pack hs (i, ⟨0, hd⟩), fun _ _ he => congrArg Prod.fst ((pack hs).injective he)⟩

private theorem offset_add (hs : Fintype.card A * d ≤ 2 ^ h) (hd : 0 < d)
    (i : A) (j : B h) (hj : j.val < d) :
    offset hs hd i + j = pack hs (i, ⟨j.val, hj⟩) := by
  apply Fin.ext
  change ((finProdFinEquiv (Fintype.equivFin A i, ⟨0, hd⟩)).val + j.val) % 2 ^ h =
    (finProdFinEquiv (Fintype.equivFin A i, ⟨j.val, hj⟩)).val
  have hl := (finProdFinEquiv (Fintype.equivFin A i, ⟨j.val, hj⟩)).isLt.trans_le hs
  simp only [finProdFinEquiv_apply_val, zero_add] at hl ⊢
  rw [Nat.add_comm, Nat.mod_eq_of_lt hl]

private theorem degree_packed (t : X ≃ A × Fin d) (e : X ↪ B h) (o : A ↪ B h)
    (mask : B h → Bool) (hm : ∀ i, mask i = true ↔ ∃ z, e z = i)
    (f : B h → B h) (hf : ∀ i, f (e i) = o (t i).1) (j : B h) :
    degree f mask j = if j ∈ Finset.univ.image o then d else 0 := by
  classical
  unfold degree
  by_cases hi : j ∈ Finset.univ.image o
  · rw [if_pos hi]
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hi
    let z (a : Fin d) := e (t.symm (u, a))
    have hz : Function.Injective z := fun _ _ hh =>
      congrArg Prod.snd (t.symm.injective (e.injective hh))
    have he : (Finset.univ.filter (fun i => mask i = true ∧ f i = o u)) = Finset.univ.image z := by
      ext i
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, hm]
      constructor
      · rintro ⟨⟨v, rfl⟩, hv⟩
        rw [hf] at hv
        refine ⟨(t v).2, ?_⟩
        simp [z, ← o.injective hv]
      · rintro ⟨a, rfl⟩
        exact ⟨⟨t.symm (u, a), rfl⟩, by simp [z, hf]⟩
    rw [he, Finset.card_image_of_injective _ hz, Finset.card_fin]
  · rw [if_neg hi, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro i hit
    obtain ⟨⟨v, rfl⟩, hv⟩ := And.imp_left (hm i).mp (Finset.mem_filter.mp hit).2
    exact hi (Finset.mem_image.mpr ⟨(t v).1, Finset.mem_univ _, (hf v).symm.trans hv⟩)

omit [Fintype X] in
private theorem inverse_agrees (e : X ↪ B h) (v : Equiv.Perm X) (f : B h → B h)
    (hf : ∀ i, f (e i) = e (v i)) (hout : ∀ i, (¬∃ z, e z = i) → f i = i)
    (inv : (B h → B h) → (B h → B h)) (hi : ∀ g : Equiv.Perm (B h), inv g = ⇑g.symm) :
    ∀ i, inv f (e (v i)) = e i := by
  have surj : Function.Surjective f := by
    intro j
    by_cases hh : ∃ i, e i = j
    · obtain ⟨i, rfl⟩ := hh
      exact ⟨e (v.symm i), by simp [hf]⟩
    · exact ⟨j, hout _ hh⟩
  let g := Equiv.ofBijective f (Finite.surjective_iff_bijective.mp surj)
  intro i
  rw [← hf]
  change inv g (g (e i)) = e i
  rw [hi, Equiv.symm_apply_apply]

private theorem product_routes [Nonempty X] (t : X ≃ A × Fin d) (e : X ↪ B h)
    (inv : (B h → B h) → (B h → B h)) (hi : ∀ g : Equiv.Perm (B h), inv g = ⇑g.symm) :
    ∃ p : Chart h, ∀ (g : Equiv.Perm X) (y : B h → B h), (∀ i, y (e i) = e (g i)) →
      ∃ w v : Equiv.Perm X, (∀ i, (t (w i)).1 = (t i).1 ∧
        (t (v i)).1 = (t (g i)).1 ∧ (t (w i)).2 = (t (v i)).2) ∧
        (∀ i, (p.run inv y).1 (e (v i)) = e (g i)) ∧
        (∀ i, (p.run inv y).2.1 (e (w i)) = e (v i)) ∧
        (∀ i, (p.run inv y).2.2 (e i) = e (w i)) := by
  classical
  let z := t (Classical.arbitrary X)
  let _ : Nonempty (A × Fin d) := ⟨z⟩
  have hd : 0 < d := Nat.zero_lt_of_lt z.2.isLt
  have hs : Fintype.card A * d ≤ 2 ^ h := by
    simpa [Fintype.card_congr t] using Fintype.card_le_of_injective _ e.injective
  have hd' : d ≤ 2 ^ h :=
    (Nat.le_mul_of_pos_left _ (Fintype.card_pos_iff.mpr ⟨z.1⟩)).trans hs
  let o := offset hs hd
  let p : Chart h :=
    { base := fun i => o (t (Function.invFun e i)).1
      location := fun i => e (t.symm (Function.invFun (pack hs) i))
      support := Finset.univ.image o
      mask := fun i => decide (∃ j, e j = i)
      degree := d }
  have hmask (i) : p.mask i = true ↔ ∃ j, e j = i := decide_eq_true_iff
  have live (i) : p.mask (e i) = true := (hmask _).mpr ⟨i, rfl⟩
  have base (i) : p.base (e i) = o (t i).1 := by
    simp only [p, Function.leftInverse_invFun e.injective i]
  have loc (a : A) (i : B h) (hi : i.val < d) :
      p.location (o a + i) = e (t.symm (a, ⟨i.val, hi⟩)) := by
    rw [offset_add hs hd a i hi]
    exact congrArg (e ∘ t.symm) (Function.leftInverse_invFun (pack hs).injective _)
  refine ⟨p, fun g y hy => ?_⟩
  have target (i) : (p.base ∘ y) (e i) = o (t (g i)).1 := by simp only [Function.comp_apply, hy, base]
  have reg : Regular p.support d p.base (p.base ∘ y) p.mask :=
    ⟨degree_packed t e o p.mask hmask _ base,
     degree_packed (g.trans t) e o p.mask hmask _ target⟩
  have bound : p.support.card * d ≤ 2 ^ h := by
    simpa only [p, Finset.card_image_of_injective _ o.injective, Finset.card_univ] using hs
  have col := edge_coloring p.support d hd' bound p.base (p.base ∘ y) p.mask reg
  let c (i : X) : Fin d := ⟨(p.label y (e i)).val, (col _ (live i)).1⟩
  have route (f : B h → B h) (u : X → A) (hu : ∀ i, f (e i) = o (u i))
      (hf : f = p.base ∨ f = p.base ∘ y) :
      ∃ v : Equiv.Perm X, (∀ i, t (v i) = (u i, c i)) ∧
        (∀ i, p.route f (p.label y) (e i) = e (v i)) ∧
        (∀ i, inv (p.route f (p.label y)) (e (v i)) = e i) := by
    let move i := t.symm (u i, c i)
    have inject : Function.Injective move := by
      intro i j he
      obtain ⟨hl, hr⟩ := Prod.mk.inj (t.symm.injective he)
      have ends : f (e i) = f (e j) := by rw [hu, hu, hl]
      apply e.injective
      apply (col _ (live i)).2 _ (live j) (Fin.ext (congrArg (fun z : Fin d => z.val) hr))
      rcases hf with rfl | rfl
      · exact .inl ends
      · exact .inr ends
    let v := Equiv.ofBijective move inject.bijective_of_finite
    have hv (i) : p.route f (p.label y) (e i) = e (v i) := by
      rw [Chart.route, if_pos (live i), hu, loc _ _ (c i).isLt]
      rfl
    exact ⟨v, fun _ => t.apply_symm_apply _, hv,
      inverse_agrees e v _ hv (fun i h => if_neg (mt (hmask i).mp h)) inv hi⟩
  obtain ⟨w, hw, hl, hil⟩ := route _ (fun i => (t i).1) base (.inl rfl)
  obtain ⟨v, hv, hr, hir⟩ := route _ (fun i => (t (g i)).1) target (.inr rfl)
  refine ⟨w, v, fun i => by simp only [hw, hv, and_self], ?_, ?_, hl⟩
  · intro i
    exact (congrArg y (hir i)).trans (hy i)
  · intro i
    exact (congrArg (p.right y) (hil i)).trans (hr i)

theorem chart_exists (h : ℕ) (X C A D : Type) [Fintype X] [Fintype C] [Fintype A] [Fintype D]
    (s : X ≃ C × (A × D)) (e : X ↪ B h) (inv : (B h → B h) → (B h → B h))
    (hi : ∀ g : Equiv.Perm (B h), inv g = ⇑g.symm) :
    ∃ p : Chart h, ∀ (g : Equiv.Perm X), (∀ i, (s (g i)).1 = (s i).1) →
      ∀ y : (Perm h).obj, (∀ i, y (e i) = e (g i)) →
      ∃ u v w : Equiv.Perm X, g = u * v * w ∧
        (∀ i, (s (u i)).1 = (s i).1 ∧ (s (u i)).2.1 = (s i).2.1) ∧
        (∀ i, (s (v i)).1 = (s i).1 ∧ (s (v i)).2.2 = (s i).2.2) ∧
        (∀ i, (s (w i)).1 = (s i).1 ∧ (s (w i)).2.1 = (s i).2.1) ∧
        (∀ i, (p.run inv y).1 (e i) = e (u i)) ∧ (∀ i, (p.run inv y).2.1 (e i) = e (v i)) ∧
        (∀ i, (p.run inv y).2.2 (e i) = e (w i)) := by
  classical
  rcases isEmpty_or_nonempty X with _ | _
  · refine ⟨⟨id, id, fun _ => false, ∅, 0⟩, fun g _ _ _ => ⟨g, 1, 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · simp
    all_goals exact fun i => isEmptyElim i
  let t := (s.trans (Equiv.prodAssoc C A D).symm).trans
    ((Equiv.refl (C × A)).prodCongr (Fintype.equivFin D))
  obtain ⟨p, hp⟩ := product_routes t e inv hi
  refine ⟨p, fun g hg y hy => ?_⟩
  obtain ⟨w, z, hz, hu, hv, hw⟩ := hp g y hy
  have first (i) : (s (w i)).1 = (s i).1 ∧ (s (w i)).2.1 = (s i).2.1 :=
    Prod.mk.inj (hz i).1
  have last (i) : (s (g i)).1 = (s (z i)).1 ∧ (s (g i)).2.1 = (s (z i)).2.1 :=
    Prod.mk.inj (hz i).2.1.symm
  have middle (i) : (s (z i)).1 = (s (w i)).1 ∧ (s (z i)).2.2 = (s (w i)).2.2 :=
    ⟨(last i).1.symm.trans ((hg i).trans (first i).1.symm),
      (Fintype.equivFin D).injective (hz i).2.2.symm⟩
  refine ⟨g * z⁻¹, z * w⁻¹, w, by simp [mul_assoc], ?_, ?_, first, ?_, ?_, hw⟩
  · intro i
    simpa using last (z.symm i)
  · intro i
    simpa using middle (w.symm i)
  · intro i
    simpa using hu (z.symm i)
  · intro i
    simpa using hv (w.symm i)

end OAI.LinearAlgebra.MatrixExponent.Coloring

/-! unit 4: OAI.LinearAlgebra.MatrixExponent.Control.Ranks -/
section
/-!
# Histograms and occurrence ranks for fixed alphabets

Run one prefix counter per symbol. At each position select the counter
for its own symbol. The alphabet and its bit encoding enter only the
constant in the bound.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Control
open Install

def letters {I A : Type} {n : ℕ} (D : (I → Bool) → A) (x : Fin n × I → Bool) (i : Fin n) : A :=
  D (fun j => x (i, j))

def ranks {I A : Type} [DecidableEq A] (D : (I → Bool) → A) (h : ℕ)
    (x : Fin (2 ^ h) × I → Bool) (ij : (A ⊕ Fin (2 ^ h)) × slots (word (h + 1))) : Bool :=
  bits (word (h + 1)) (Lookup.bits (h + 1) (Sum.elim
    (fun z => histogram (letters D x) z none) (rank (letters D x)) ij.1)) ij.2

def rankCost (I A : Type) [Fintype I] [Fintype A] :=
  7 * Fintype.card I + 2 ^ (Nat.clog 2 (Fintype.card A)) *
    (4 * Fintype.card I + localCost (Fintype.card I) + 1002) +
    localCost (1 + Fintype.card A + Fintype.card I) * (Fintype.card A + 1)

theorem predicate_bnet (F I : Type) [Field F] [Fintype I] (P : (I → Bool) → Bool) (n : ℕ) :
    BNet F (letters (n := n) P) (n * Fintype.card I + localCost (Fintype.card I) * n) := by
  classical
  have h : Depends (letters (n := n) P) (Fintype.card I) := by
    intro i
    refine ⟨Finset.univ.image (i, ·), Finset.card_image_le, fun x y h => ?_⟩
    exact congrArg P (funext fun j => h (i, j) (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
  simpa using h.bnet F

variable {I A : Type} {h t : ℕ}

private abbrev Source (I : Type) (h t : ℕ) :=
  (Fin (2 ^ h) × I) ⊕ (Fin (2 ^ t) × Option (Fin (2 ^ h)) × slots (word (h + 1)))

private def pick (D : (I → Bool) → A) (e : A ↪ Fin (2 ^ t)) (x : Source I h t → Bool)
    (ij : (A ⊕ Fin (2 ^ h)) × slots (word (h + 1))) : Bool :=
  match ij.1 with
  | .inl z => x (.inr (e z, none, ij.2))
  | .inr i => x (.inr (e (letters D (x ∘ Sum.inl) i), some i, ij.2))

private theorem pick_depends [Fintype I] [Fintype A] (D : (I → Bool) → A) (e : A ↪ Fin (2 ^ t)) :
    Depends (pick (h := h) D e) (1 + Fintype.card A + Fintype.card I) := by
  classical
  rintro ⟨z | i, k⟩
  · exact ⟨{.inr (e z, none, k)}, by simp; omega, fun x y h => h _ (by simp)⟩
  · let s : Finset (Source I h t) := Finset.univ.image (fun z => Sum.inr (e z, some i, k))
    let r : Finset (Source I h t) := Finset.univ.image (fun j => Sum.inl (i, j))
    refine ⟨s ∪ r, ?_, fun x y H => ?_⟩
    · have hs : s.card ≤ Fintype.card A := Finset.card_image_le
      have hr : r.card ≤ Fintype.card I := Finset.card_image_le
      exact (Finset.card_union_le s r).trans (by omega)
    · have he : letters D (x ∘ Sum.inl) i = letters D (y ∘ Sum.inl) i :=
        congrArg D (funext fun j => H (.inl (i, j))
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))))
      simp only [pick, he]
      exact H _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))

private theorem cost_bound (N R T I A L M : ℕ) (hN : 0 < N) (hR : 0 < R) :
    5 * (N * I) + N * I + T * (3 * (N * I) + (N * I + L * N + 1000 * N * R)) +
      (N * I + T * ((N + 1) * R) + M * ((A + N) * R)) ≤
      (7 * I + T * (4 * I + L + 1002) + M * (A + 1)) * N * R := by
  have h : A + N ≤ (A + 1) * N := by nlinarith
  calc
    _ ≤ 5 * (N * I * R) + N * I * R + T * (3 * (N * I * R) + (N * I * R + L * N * R + 1000 * N * R)) +
        (N * I * R + T * ((2 * N) * R) + M * (((A + 1) * N) * R)) := by
      have hi := Nat.le_mul_of_pos_right (N * I) hR
      have hl := Nat.le_mul_of_pos_right (L * N) hR
      gcongr
      omega
    _ = _ := by ring

theorem ranks_bnet (F I A : Type) [Field F] [Fintype I] [Fintype A] [DecidableEq A]
    (D : (I → Bool) → A) (h : ℕ) :
    BNet F (ranks D h) (rankCost I A * 2 ^ h * (h + 1)) := by
  let t := Nat.clog 2 (Fintype.card A)
  have he : Fintype.card A ≤ Fintype.card (Fin (2 ^ t)) := by
    rw [Fintype.card_fin]
    exact Nat.le_pow_clog (by decide) _
  let e := Classical.choice (Function.Embedding.nonempty_of_card_le he)
  let P (z : Fin (2 ^ t)) (x : I → Bool) := decide (e (D x) = z)
  have hc := BNet.share t _ (fun z => (predicate_bnet F I (P z) (2 ^ h)).comp (prefix_bnet F h))
  have hh := ((BNet.id F (Fin (2 ^ h) × I)).pair hc).comp ((pick_depends (h := h) D e).bnet F)
  have ht := hh.mono (n := rankCost I A * 2 ^ h * (h + 1)) (by
    simp only [Source, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_option,
      card_slots, wd_word, rankCost, show Fintype.card (slots .bit) = 1 from rfl, Nat.add_comm 1 h]
    exact cost_bound (2 ^ h) (h + 1) (2 ^ t) _ _ _ _ (by positivity) (by omega))
  convert ht using 1
  funext x p
  have hz (z : A) (j : Option (Fin (2 ^ h))) :
      histogram (letters (P (e z)) x) true j = histogram (letters D x) z j := by
    unfold histogram
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    simp only [letters, P, decide_eq_true_eq, e.injective.eq_iff]
  rcases p with ⟨z | i, k⟩
  · change _ = bits (word (h + 1)) (Lookup.bits _ (histogram (letters (P (e z)) x) true none)) k
    rw [hz]; rfl
  · change _ = bits (word (h + 1))
      (Lookup.bits _ (histogram (letters (P (e (letters D x i))) x) true (some i))) k
    rw [hz]; rfl

end OAI.LinearAlgebra.MatrixExponent.Control
end

section
/-! # Comparing an encoded count to fixed thresholds -/

namespace OAI.LinearAlgebra.MatrixExponent.Control
open Install

variable (F : Type) [Field F]

private theorem threshold_test (h n : ℕ) :
    DNet F (word h) .bit (fun x => decide (Lookup.value h x ≤ n)) (1000 * (h + 1)) := by
  by_cases hn : n + 1 < 2 ^ h
  · have k := ((DNet.id F (word h)).par (Lookup.const_net F (word h) (Lookup.bits h (n + 1)))).pre
      (.unit' _)
    have t := k.comp (Coloring.lt_net F h)
    simpa only [Lookup.value_bits hn, Nat.lt_succ_iff] using t.mono (n := 1000 * (h + 1))
      (by simp; omega)
  · have e (x) : Lookup.value h x ≤ n := by have := value_lt h x; omega
    have t := (DNet.discard F (word h)).comp (Lookup.const_net F .bit true)
    simpa only [e, decide_true] using t.mono (n := 1000 * (h + 1)) (by simp [wd])

theorem threshold_one (h n : ℕ) :
    BNet F (fun (x : slots (word h) → Bool) (_ : Unit) => decide ((decode h x).val ≤ n))
      (1000 * (h + 1)) := by
  apply BNet.of_layout (a := word h) (b := .bit) (.refl _) (.refl _)
  convert threshold_test F h n using 1
  funext x
  change decide (Lookup.value h ((bits (word h)).symm (bits (word h) x)) ≤ n) = _
  rw [Equiv.symm_apply_apply]

theorem threshold_bnet (h : ℕ) :
    BNet F (fun (x : slots (word h) → Bool) (i : Fin (2 ^ h)) => decide ((decode h x).val ≤ i.val))
      (2000 * 2 ^ h * (h + 1)) := by
  have t := BNet.share h _ fun i => threshold_one F h i.val
  apply (t.rename (.refl _) (Equiv.prodUnique _ Unit)).mono
  rw [card_slots, wd_word]
  ring_nf
  omega

end OAI.LinearAlgebra.MatrixExponent.Control
end

/-! unit 5: OAI.LinearAlgebra.MatrixExponent.Install.Close -/
section
/-!
# Packing a mask into batches

A marked slot's zero-based rank determines both its batch and its
position within the batch. Hence each batch has at most `2^q` slots
and the total capacity of the used batches wastes at most one batch.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Install

variable {b : ℕ}

def bucket (q z : ℕ) (x : Fin (2 ^ b) → Bool) (i : Fin (2 ^ b)) : Bool :=
  x i && decide (Control.histogram x true (some i) / 2 ^ q = z)

private abbrev rank (x : Fin (2 ^ b) → Bool) (i : Fin (2 ^ b)) := Control.histogram x true (some i)

private theorem rank_lt {x : Fin (2 ^ b) → Bool} {i : Fin (2 ^ b)} (hi : x i = true) :
    rank x i < (Finset.univ.filter fun j => x j).card := by
  simpa only [Control.rank, hi, Control.histogram_none] using Control.rank_lt x i

theorem bucket_card (q z : ℕ) (x : Fin (2 ^ b) → Bool) :
    (Finset.univ.filter fun i => bucket q z x i).card ≤ 2 ^ q := by
  rw [← Finset.card_range (2 ^ q)]
  apply Finset.card_le_card_of_injOn (fun i => rank x i % 2 ^ q)
  · exact fun _ _ => Finset.mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos q))
  intro i hi j hj eq
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, bucket,
    Bool.and_eq_true, decide_eq_true_eq] at hi hj
  have he : rank x i = rank x j := by
    rw [← Nat.mod_add_div (rank x i) (2 ^ q), ← Nat.mod_add_div (rank x j) (2 ^ q)]
    exact congrArg₂ (fun r d => r + 2 ^ q * d) eq (hi.2.trans hj.2.symm)
  apply Control.rank_injective x
  exact Prod.ext (hi.1.trans hj.1.symm) (by simpa only [Control.rank, hi.1, hj.1] using he)

theorem buckets_card (c q : ℕ) (x : Fin (2 ^ b) → Bool) :
    (Finset.univ.filter fun z : Fin (2 ^ c) => ∃ i, bucket q z.val x i = true).card * 2 ^ q ≤
      (Finset.univ.filter fun i => x i).card + 2 ^ q := by
  let n := (Finset.univ.filter fun i => x i).card
  have hc : (Finset.univ.filter fun z : Fin (2 ^ c) => ∃ i, bucket q z.val x i = true).card ≤
      n / 2 ^ q + 1 := by
    rw [← Finset.card_range (n / 2 ^ q + 1)]
    refine Finset.card_le_card_of_injOn Fin.val ?_ Fin.val_injective.injOn
    intro z hz
    obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hz).2
    simp only [bucket, Bool.and_eq_true, decide_eq_true_eq] at hi
    apply Finset.mem_range.mpr
    rw [← hi.2]
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (rank_lt hi.1).le)
  calc
    _ ≤ (n / 2 ^ q + 1) * 2 ^ q := Nat.mul_le_mul_right _ hc
    _ ≤ n + 2 ^ q := by
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _

theorem mem_bucket {c q : ℕ} (h : b ≤ c + q) {x : Fin (2 ^ b) → Bool} {i : Fin (2 ^ b)}
    (hi : x i = true) : ∃! z : Fin (2 ^ c), bucket q z.val x i = true := by
  have hr : rank x i / 2 ^ q < 2 ^ c := by
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos q)).mpr
    rw [← Nat.pow_add]
    calc
      rank x i < (Finset.univ.filter fun j => x j).card := rank_lt hi
      _ ≤ 2 ^ b := by simpa using Finset.card_le_univ (Finset.univ.filter fun j => x j)
      _ ≤ 2 ^ (c + q) := Nat.pow_le_pow_right (by decide) h
  refine ⟨⟨_, hr⟩, by simp [bucket, hi], fun z hz => ?_⟩
  simp only [bucket, Bool.and_eq_true, decide_eq_true_eq] at hz
  exact Fin.ext hz.2.symm

end OAI.LinearAlgebra.MatrixExponent.Install
end

section
/-!
# A six-choice graph for sparse routing

Count all functions assigning six neighbors per source, allowing repetitions.
For r sources and 4r candidate destinations the fraction trapped in those
destinations is (4r/n)^(6r). Summing over both sets and then over r leaves
a graph with the required expansion.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Install
open Finset

private theorem choose_bound (n r : ℕ) (hr : 0 < r) :
    (n.choose r : ℝ) ≤ (3 * n / r : ℝ) ^ r := by
  have h : (r : ℝ) ^ r / r.factorial ≤ (3 : ℝ) ^ r := calc
    _ ≤ Real.exp (r : ℝ) := Real.pow_div_factorial_le_exp _ (by positivity) _
    _ = (Real.exp 1) ^ r := by rw [← Real.exp_nat_mul, mul_one]
    _ ≤ 3 ^ r := pow_le_pow_left₀ (Real.exp_nonneg _) Real.exp_one_lt_three.le _
  calc
    _ ≤ (n : ℝ) ^ r / r.factorial := Nat.choose_le_pow_div r n
    _ = ((n : ℝ) / r) ^ r * ((r : ℝ) ^ r / r.factorial) := by
      rw [div_pow, div_mul_div_cancel₀ (by positivity)]
    _ ≤ ((n : ℝ) / r) ^ r * 3 ^ r := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by rw [← mul_pow]; ring

private theorem failure_bound {n r : ℕ} (hr : 0 < r) (hn : 0 < n) (hs : r * 65536 ≤ n) :
    ((2 * (2 * n)).choose r : ℝ) * n.choose (4 * r) * (4 * r / n : ℝ) ^ (6 * r) ≤ (1 / 2 : ℝ) ^ r := by
  have h₁ := choose_bound (2 * (2 * n)) r hr
  have h₂ := choose_bound n (4 * r) (by omega)
  push_cast at h₁ h₂
  calc
    _ ≤ (3 * (2 * (2 * n)) / r : ℝ) ^ r * (3 * n / (4 * r) : ℝ) ^ (4 * r) * (4 * r / n : ℝ) ^ (6 * r) := by gcongr
    _ = (15552 * r / n : ℝ) ^ r := by
      rw [pow_mul, pow_mul, ← mul_pow, ← mul_pow]
      congr 1
      field_simp
      ring
    _ ≤ _ := by
      apply pow_le_pow_left₀ (by positivity)
      rw [div_le_iff₀ (by positivity)]
      have : (r : ℝ) * 65536 ≤ n := by exact_mod_cast hs
      linarith

private abbrev Raw (n : ℕ) := Candidate (2 * n) → Fin 6 → Fin n

private def trapped {n : ℕ} (S : Finset (Candidate (2 * n))) (T : Finset (Fin n)) : Finset (Raw n) :=
  Fintype.piFinset fun i => Fintype.piFinset fun _ => if i ∈ S then T else univ

private theorem trapped_count {n : ℕ} (hn : 0 < n) (S : Finset (Candidate (2 * n))) (T : Finset (Fin n)) :
    ((trapped S T).card : ℝ) =
      Fintype.card (Raw n) * (T.card / n : ℝ) ^ (6 * S.card) := by
  rw [trapped, Fintype.card_piFinset, Nat.cast_prod]
  calc
    _ = ∏ i : Candidate (2 * n), ((n : ℝ) ^ 6 * (if i ∈ S then (T.card / n : ℝ) ^ 6 else 1)) := by
      apply prod_congr rfl
      intro i _
      rw [Fintype.card_piFinset_const]
      by_cases h : i ∈ S
      · rw [if_pos h, if_pos h, Nat.cast_pow, ← mul_pow, mul_div_cancel₀ _ (by positivity)]
      · simp [h]
    _ = _ := by
      rw [prod_mul_distrib, prod_ite_mem, univ_inter, prod_const, prod_const, pow_mul]
      simp [Raw]

private def failures (n r : ℕ) : Finset (Raw n) :=
  ((univ.powersetCard r) ×ˢ (univ.powersetCard (4 * r))).biUnion fun st => trapped st.1 st.2

private theorem failures_count {n r : ℕ} (hn : 0 < n) (hr : 0 < r) (hs : r * 65536 ≤ n) :
    ((failures n r).card : ℝ) ≤ Fintype.card (Raw n) * (1 / 2 : ℝ) ^ r := by
  let st := (univ : Finset (Candidate (2 * n))).powersetCard r ×ˢ
    (univ : Finset (Fin n)).powersetCard (4 * r)
  calc
    _ ≤ ∑ p ∈ st, ((trapped p.1 p.2).card : ℝ) := by
      rw [← Nat.cast_sum, Nat.cast_le]
      exact card_biUnion_le
    _ = st.card * (Fintype.card (Raw n) * (4 * r / n : ℝ) ^ (6 * r)) := by
      rw [← nsmul_eq_mul, ← sum_const]
      apply sum_congr rfl
      intro p hp
      obtain ⟨h₁, h₂⟩ := mem_product.mp hp
      rw [trapped_count hn, (mem_powersetCard.mp h₁).2, (mem_powersetCard.mp h₂).2]
      push_cast
      rfl
    _ = Fintype.card (Raw n) * (((2 * (2 * n)).choose r : ℝ) * n.choose (4 * r) * (4 * r / n : ℝ) ^ (6 * r)) := by
      simp only [st, card_product, card_powersetCard, card_univ, Fintype.card_fin, Nat.cast_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (failure_bound hr hn hs) (by positivity)

private theorem half_sum (k : ℕ) :
    (∑ i ∈ range k, (1 / 2 : ℝ) ^ (i + 1)) = 1 - (1 / 2 : ℝ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ, ih, pow_succ]; ring

private theorem raw_exists (n : ℕ) (hn : 0 < n) :
    ∃ g : Raw n, ∀ S : Finset (Candidate (2 * n)), S.card * 65536 ≤ n →
      4 * S.card ≤ (S.biUnion (fun i => univ.image (g i))).card := by
  let k := n / 65536
  let bad := (range k).biUnion fun i => failures n (i + 1)
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hb : (bad.card : ℝ) < Fintype.card (Raw n) := calc
    _ ≤ ∑ i ∈ range k, ((failures n (i + 1)).card : ℝ) := by
      rw [← Nat.cast_sum, Nat.cast_le]
      exact card_biUnion_le
    _ ≤ ∑ i ∈ range k, Fintype.card (Raw n) * (1 / 2 : ℝ) ^ (i + 1) := by
      apply sum_le_sum
      intro i hi
      have := mem_range.mp hi
      exact failures_count hn (by omega) (by omega)
    _ = Fintype.card (Raw n) * (1 - (1 / 2 : ℝ) ^ k) := by rw [← mul_sum, half_sum]
    _ < _ := mul_lt_of_lt_one_right (by exact_mod_cast Fintype.card_pos (α := Raw n))
      (sub_lt_self _ (by positivity))
  obtain ⟨g, _, hg⟩ := exists_mem_notMem_of_card_lt_card
    (show bad.card < (univ : Finset (Raw n)).card from Nat.cast_lt.mp hb)
  refine ⟨g, fun S hS => ?_⟩
  by_contra! hlt
  obtain ⟨T, hT, hc⟩ := exists_superset_card_eq hlt.le
    (by simpa using (show 4 * S.card ≤ n by omega))
  apply hg
  refine mem_biUnion.mpr ⟨S.card - 1, mem_range.mpr (by omega), ?_⟩
  rw [show S.card - 1 + 1 = S.card by omega, failures]
  refine mem_biUnion.mpr ⟨(S, T), by simp [hc], ?_⟩
  refine Fintype.mem_piFinset.mpr (fun i => Fintype.mem_piFinset.mpr (fun j => ?_))
  by_cases hi : i ∈ S
  · simpa only [if_pos hi] using hT (mem_biUnion.mpr ⟨i, hi, mem_image_of_mem _ (mem_univ j)⟩)
  · simp [hi]

/-- Split each target into groups of at most 24 links. At most one
partially filled group per old target is charged in addition to the
total number of links divided by 24. -/
private theorem split_links (n : ℕ) (hn : 0 < n) (f : Link (2 * n) → Fin n) :
    ∃ (e : Link (2 * n) → Fin (2 * n) × Fin 24) (old : Fin (2 * n) → Fin n),
      Function.Injective e ∧ ∀ x, old (e x).1 = f x := by
  classical
  let fiber := fun j => {x // f x = j}
  let block := fun j => Fin (Fintype.card (fiber j) / 24 + 1)
  have hl : (∑ j, Fintype.card (fiber j)) = 24 * n := by
    rw [← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv f)]
    simp [Link, Candidate]
    omega
  have hb : Fintype.card (Sigma block) ≤ Fintype.card (Fin (2 * n)) := by
    have he : (∑ j, Fintype.card (fiber j) / 24) * 24 ≤ 24 * n := by
      rw [sum_mul, ← hl]
      exact sum_le_sum (fun j _ => Nat.div_mul_le_self _ _)
    simp only [Fintype.card_sigma, block, Fintype.card_fin, sum_add_distrib, sum_const,
      card_univ, nsmul_eq_mul, Nat.cast_id, mul_one]
    omega
  let enc := Classical.choice (Function.Embedding.nonempty_of_card_le hb)
  have : Nonempty (Sigma block) := ⟨⟨⟨0, hn⟩, ⟨0, by omega⟩⟩⟩
  obtain ⟨dec, hdec⟩ := enc.injective.hasLeftInverse
  have hsize (j) : Fintype.card (fiber j) ≤ Fintype.card (block j × Fin 24) := by
    simp only [block, Fintype.card_prod, Fintype.card_fin]
    omega
  let spot (j) := Classical.choice (Function.Embedding.nonempty_of_card_le (hsize j))
  let route (x : Sigma fiber) : Fin (2 * n) × Fin 24 :=
    (enc ⟨x.1, (spot x.1 x.2).1⟩, (spot x.1 x.2).2)
  have hi : Function.Injective route := by
    rintro ⟨i, x⟩ ⟨j, y⟩ h
    have he := enc.injective (congrArg Prod.fst h)
    have hij : i = j := congrArg Sigma.fst he
    subst j
    have hs := congrArg Prod.snd h
    have hxy : spot i x = spot i y :=
      Prod.ext (eq_of_heq (Sigma.mk.inj he).2) hs
    rw [(spot i).injective hxy]
  refine ⟨route ∘ (Equiv.sigmaFiberEquiv f).symm, fun j => (dec j).1,
    hi.comp (Equiv.sigmaFiberEquiv f).symm.injective, ?_⟩
  intro x
  exact congrArg Sigma.fst (hdec _)

theorem graph_exists (n : ℕ) (hn : 0 < n) :
    ∃ g : Graph (2 * n), Expands g ∧ ∀ j, degree g univ j ≤ 24 := by
  obtain ⟨f, hf⟩ := raw_exists n hn
  obtain ⟨e, old, he, hold⟩ := split_links n hn (Function.uncurry f)
  let g : Graph (2 * n) := fun i j => (e (i, j)).1
  refine ⟨g, ?_, fun j => ?_⟩
  · intro S hS
    have hS' : S.card * 65536 ≤ n := by linarith only [hS]
    refine (hf S hS').trans (card_le_card_of_surjOn old ?_)
    intro y hy
    obtain ⟨i, hi, hj⟩ := mem_biUnion.mp hy
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hj
    exact ⟨g i k, mem_biUnion.mpr ⟨i, hi, mem_image_of_mem _ hk⟩, hold (i, k)⟩
  · unfold degree
    rw [← card_fin 24]
    apply card_le_card_of_injOn (fun x => (e x).2) (fun _ _ => mem_univ _)
    intro x hx y hy hxy
    exact he (Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) hxy)

end OAI.LinearAlgebra.MatrixExponent.Install
end

section
/-! # Implementing the peeling rounds by bounded local updates -/

namespace OAI.LinearAlgebra.MatrixExponent.Install

variable {n : ℕ} {g : Graph n}

theorem depends_init (n : ℕ) : Depends (init (n := n)) 1 := by
  rintro ⟨i, k⟩
  refine ⟨{i}, by simp, fun x y h => ?_⟩
  cases k
  · exact h _ (by simp)
  · rfl

/-- Six lists of at most 24 incident links suffice to compute the current
degrees. The previous value of the output and its activity bit are also read. -/
theorem depends_step (h : ∀ j, degree g Finset.univ j ≤ 24) : Depends (step g) 200 := by
  rintro ⟨i, r⟩
  let links (j : Fin n) : Finset (Link n) :=
    (Finset.univ ×ˢ Finset.univ).filter (fun e => g e.1 e.2 = j)
  let neighbors (k : Fin 6) : Finset (Status n) :=
    (links (g i k)).image (fun e => (e.1, none))
  let U := Finset.univ.biUnion neighbors
  refine ⟨insert (i, r) (insert (i, none) U), ?_, fun x y he => ?_⟩
  · have hu : U.card ≤ 144 := calc
      U.card ≤ ∑ k, (neighbors k).card := Finset.card_biUnion_le
      _ ≤ ∑ _ : Fin 6, 24 := Finset.sum_le_sum (fun k _ => Finset.card_image_le.trans (h (g i k)))
      _ = _ := by simp
    have := Finset.card_insert_le (i, r) (insert (i, none) U)
    have := Finset.card_insert_le (i, none) U
    omega
  have hd (k : Fin 6) : degree g (active x) (g i k) = degree g (active y) (g i k) := by
    unfold degree
    apply congrArg Finset.card
    ext e
    simp only [Finset.mem_filter, Finset.mem_product, mem_active, Finset.mem_univ, and_true]
    by_cases hj : g e.1 e.2 = g i k
    · have hm : (e.1, none) ∈ U := Finset.mem_biUnion.mpr
        ⟨k, Finset.mem_univ _, Finset.mem_image.mpr ⟨e, by simp [links, hj], rfl⟩⟩
      rw [he _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))]
    · simp only [hj, and_false]
  have hf : first g (active x) i = first g (active y) i := by simp only [first, hd]
  have ha := he (i, none) (by simp)
  have hb := he (i, r) (by simp)
  cases r <;> simp only [step, hf, ha, hb]

private def readLinks (x : Status n → Bool) (e : Link n) := x (e.1, some e.2)

private theorem depends_read (n : ℕ) : Depends (readLinks (n := n)) 1 :=
  fun e => ⟨{(e.1, some e.2)}, by simp, fun _ _ h => h _ (by simp)⟩

def assignCost := 100 * (1 + localCost 1 + localCost 200)

theorem assign_net (F : Type) [Field F] (h : ∀ j, degree g Finset.univ j ≤ 24) :
    BNet F (fun mask (e : Link n) => assign g mask e.1 e.2) (assignCost * n * (1 + rounds n)) := by
  let M := 14 * (1 + localCost 1 + localCost 200) * n
  have seed : BNet F (init (n := n)) M := by
    apply ((depends_init n).bnet F).mono
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_option, M]
    ring_nf
    omega
  have next : BNet F (step g) M := by
    apply ((depends_step h).bnet F).mono
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_option, M]
    ring_nf
    omega
  have last : BNet F (readLinks (n := n)) M := by
    apply ((depends_read n).bnet F).mono
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_option, M]
    ring_nf
    omega
  have run (r : ℕ) : BNet F (fun mask => (step g)^[r] (init mask)) (M + r * M) := by
    induction r with
    | zero => simpa using seed
    | succ r ih =>
      simpa only [Function.comp_def, Function.iterate_succ_apply', Nat.succ_mul, Nat.add_assoc] using
        ih.comp next
  apply ((run (rounds n)).comp last).mono
  unfold M assignCost
  ring_nf
  omega

end OAI.LinearAlgebra.MatrixExponent.Install
end

section
/-!
# Sparse compaction into a fixed dyadic capacity

The costs of successive halvings sum to a geometric series. In
particular there is no logarithmic factor multiplying the payload.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Install

def switchCost := 20 * (assignCost + localCost 48 + 1)

variable (F J : Type) [Field F] [Fintype J]

private theorem half_net (l : ℕ) (hl : 1 ≤ l) :
    ∃ f : Records (Fin (2 * 2 ^ l)) J → Records (Fin (2 ^ l)) J,
      BNet F f (switchCost * 2 ^ l * (1 + l + Fintype.card J)) ∧
      ∀ x, (marked x).card * 131072 ≤ 2 ^ l → Carries x (f x) := by
  have hex : ∃ g : Graph (2 ^ l), Expands g ∧ ∀ j, degree g Finset.univ j ≤ 24 := by
    cases l with
    | zero => omega
    | succ l =>
      rw [pow_succ']
      exact graph_exists (2 ^ l) (by positivity)
  obtain ⟨g, he, hd⟩ := hex
  have sig := (assign_net F hd).parallel (BNet.id F (Candidate (2 ^ l) × J))
  have sw := (depends_switch (J := J) g hd).bnet F
  refine ⟨switch g ∘ signal g, (sig.comp sw).mono ?_, switch_carries g (by positivity) he⟩
  simp only [rounds, Nat.clog_pow _ _ (by decide : 1 < 2), switchCost,
    Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring_nf
  omega

/-- Compact the marked records from `2^(h+k)` candidate slots to `2^h` slots. -/
theorem compact (h k : ℕ) (hh : 1 ≤ h) :
    ∃ f : Records (Fin (2 ^ (h + k))) J → Records (Fin (2 ^ h)) J,
      BNet F f ((switchCost + 1) * 2 ^ (h + k) * (1 + h + k + Fintype.card J)) ∧
      ∀ x, (marked x).card * 131072 ≤ 2 ^ h → Carries x (f x) := by
  induction k with
  | zero =>
    refine ⟨id, (BNet.id F _).mono ?_, fun _ _ => ⟨.refl _, fun _ _ => rfl⟩⟩
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Nat.add_zero]
    ring_nf
    omega
  | succ k ih =>
    rw [← Nat.add_assoc h k, pow_succ']
    obtain ⟨f, hf, ef⟩ := half_net F J (h + k) (by omega)
    obtain ⟨g, hg, eg⟩ := ih
    refine ⟨_, (hf.comp hg).mono ?_, fun x hx => ?_⟩
    · ring_nf
      omega
    · have ht := ef x (hx.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right h k)))
      exact ht.trans (eg _ (by rwa [ht.card]))

end OAI.LinearAlgebra.MatrixExponent.Install
end

section
/-!
# Pooling queries to the same scalar table

Only marked arguments contribute. Compact them into the smaller bank of
table calls and fill unused positions with an argument of weight one.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Install

variable {F I J K : Type} [Field F]

theorem Carries.prod [Fintype I] [Fintype K] {x : Records I J} {y : Records K J}
    (h : Carries x y) (f : (J → Bool) → F) :
    (∏ i ∈ marked y, f (payload y i)) = ∏ i ∈ marked x, f (payload x i) := by
  rw [← Finset.prod_coe_sort (marked y), ← Finset.prod_coe_sort (marked x)]
  symm
  exact Fintype.prod_equiv h.choose _ _ (fun i => congrArg f (funext (h.choose_spec i)).symm)

private def fill (dummy : J → Bool) (x : Records I J) (ij : I × J) : Bool :=
  if x (.inl ij.1) then x (.inr ij) else dummy ij.2

private theorem fill_depends (dummy : J → Bool) : Depends (fill (I := I) dummy) 2 := by
  classical
  intro ij
  refine ⟨{.inl ij.1, .inr ij}, by simp, fun x y h => ?_⟩
  simp only [fill, h (.inl ij.1) (by simp), h (.inr ij) (by simp)]

private theorem filled_prod [Fintype I] {f : (J → Bool) → F} {dummy : J → Bool}
    (he : f dummy = 1) (x : Records I J) :
    (∏ i, f (fun j => fill dummy x (i, j))) = ∏ i ∈ marked x, f (payload x i) := by
  rw [marked, Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro i _
  by_cases h : x (.inl i) = true
  · simp [h, fill]; rfl
  · simp [h, fill, he]

def poolCost := switchCost + 2 + localCost 2

theorem pool [Fintype J] {h k m : ℕ} {f : (J → Bool) → F}
    (hh : 1 ≤ h) (hf : Weight F f m) (dummy : J → Bool) (he : f dummy = 1) :
    ∃ g : Records (Fin (2 ^ (h + k))) J → F,
      Weight F g (2 ^ h * m + poolCost * 2 ^ (h + k) * (1 + h + k + Fintype.card J)) ∧
      ∀ x, (marked x).card * 131072 ≤ 2 ^ h → g x = ∏ i ∈ marked x, f (payload x i) := by
  obtain ⟨c, hc, heq⟩ := compact F J h k hh
  have ht := (fill_depends (I := Fin (2 ^ h)) dummy).bnet F
  have hw := (hc.comp ht).weight (hf.prod h)
  refine ⟨_, hw.mono ?_, fun x hx => (filled_prod he (c x)).trans ((heq x hx).prod f)⟩
  have hk : 2 ^ h ≤ 2 ^ (h + k) := Nat.pow_le_pow_right (by decide) (by omega)
  simp only [Bus, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  have hu : 2 ^ h + 2 ^ h * Fintype.card J + localCost 2 * (2 ^ h * Fintype.card J) ≤
      (1 + localCost 2) * 2 ^ (h + k) * (1 + h + k + Fintype.card J) := by
    calc
      _ ≤ (1 + localCost 2) * 2 ^ h * (1 + Fintype.card J) := by ring_nf; omega
      _ ≤ _ := by gcongr; omega
  unfold poolCost
  grw [hu]
  exact le_of_eq (by ring)

end OAI.LinearAlgebra.MatrixExponent.Install
end

section
/-!
# Dividing one group of transports into batches

Each marked endpoint identifies the physical slot of its source. Both
endpoints consult the same source slot to determine their batch.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Install

abbrev Idx (s : ℕ) := Fin (2 ^ s)

variable {s r : ℕ}

def Aligned (o : Fin r) (idOf : (Fin r → Bool) → Idx s)
    (x : Records (Idx s) (Fin r)) : Prop :=
  (∀ i ∈ marked x, idOf (payload x i) ∈ marked x) ∧
    Set.InjOn (fun i => (idOf (payload x i), payload x i o)) (marked x)

def select (idOf : (Fin r → Bool) → Idx s) (q j : ℕ)
    (x : Records (Idx s) (Fin r)) : Records (Idx s) (Fin r) :=
  Sum.elim (fun i => x (.inl i) && bucket q j (x ∘ Sum.inl) (idOf (payload x i))) (x ∘ Sum.inr)

def batches (idOf : (Fin r → Bool) → Idx s) (q c : ℕ)
    (x : Records (Idx s) (Fin r)) : Records (Idx c) (Bus (Idx s) (Fin r)) :=
  Sum.elim (fun j => decide (∃ i, bucket q j.val (x ∘ Sum.inl) i = true))
    (fun z => select idOf q z.1.val x z.2)

end OAI.LinearAlgebra.MatrixExponent.Install
end

section
/-!
# Dividing a group preserves oriented pairing

Both orientations consult the same identifier. Injectivity of
(identifier, orientation) bounds the selected endpoints by twice the
number of identifiers in the batch.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Install

variable {s r q c : ℕ} {idOf : (Fin r → Bool) → Idx s}
variable {x : Records (Idx s) (Fin r)} {o : Fin r}

private theorem mem_select {z : ℕ} {i : Idx s} : i ∈ marked (select idOf q z x) ↔
    i ∈ marked x ∧ bucket q z (x ∘ Sum.inl) (idOf (payload x i)) = true := by
  simp [select]

private theorem selected (hx : Aligned o idOf x) (q z : ℕ) :
    (marked (select idOf q z x)).card ≤ 2 * 2 ^ q ∧ Unambiguous (select idOf q z x) := by
  let f (i) := (idOf (payload x i), payload x i o)
  let S := Finset.univ.filter (fun i => bucket q z (x ∘ Sum.inl) i)
  have inj : Set.InjOn f (marked (select idOf q z x)) :=
    fun _ hi _ hj => hx.2 (mem_select.mp hi).1 (mem_select.mp hj).1
  constructor
  · calc
      _ ≤ (S ×ˢ (Finset.univ : Finset Bool)).card := by
        refine Finset.card_le_card_of_injOn f ?_ inj
        intro i hi
        exact Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_select.mp hi).2⟩, Finset.mem_univ _⟩
      _ = 2 * S.card := by simp [mul_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ (bucket_card q z _)
  · intro i hi j hj h
    apply inj hi hj
    exact congrArg (fun p => (idOf p, p o)) h

theorem divide {s r q c : ℕ} (o : Fin r) (idOf : (Fin r → Bool) → Idx s)
    (hf : ∀ p, idOf (flip o p) = idOf p) (hc : s ≤ c + q)
    (x : Records (Idx s) (Fin r)) (hx : Aligned o idOf x) :
    let y := batches idOf q c x
    (marked y).card * 2 ^ q ≤ (marked x).card + 2 ^ q ∧
    (∀ j ∈ marked y, (marked (payload y j)).card ≤ 2 * 2 ^ q ∧ Unambiguous (payload y j)) ∧
    ((∀ j ∈ marked y, Closed o (payload y j)) ↔ Closed o x) := by
  let y := batches idOf q c x
  have hy : marked y = Finset.univ.filter (fun z : Idx c => ∃ i, bucket q z.val (x ∘ Sum.inl) i = true) :=
    by ext; simp [y, batches]
  refine ⟨?_, fun j _ => selected hx q j.val, ?_, ?_⟩
  · rw [hy]
    exact buckets_card c q (x ∘ Sum.inl)
  · intro h i hi
    obtain ⟨z, hz, _⟩ := mem_bucket hc (x := x ∘ Sum.inl) (mem_marked.mp (hx.1 i hi))
    have hzy : z ∈ marked y := by
      rw [hy]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, hz⟩
    have hh : Closed o (select idOf q z.val x) := h z hzy
    obtain ⟨j, hj, he⟩ := hh i (mem_select.mpr ⟨hi, hz⟩)
    exact ⟨j, (mem_select.mp hj).1, he⟩
  · intro h z _
    change Closed o (select idOf q z.val x)
    intro i hi
    obtain ⟨hi, hb⟩ := mem_select.mp hi
    obtain ⟨j, hj, he⟩ := h i hi
    exact ⟨j, mem_select.mpr ⟨hj, by rw [he, hf]; exact hb⟩, he⟩

end OAI.LinearAlgebra.MatrixExponent.Install
end

section
/-!
# A layer of shorter permutation calls

A candidate module lists oriented ends of chunk transports. Its closure
tests that opposite ends have matching identifiers and payloads. Both
the set of modules in use and the set of endpoints within each module
may depend on the selector and the input.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Install

structure Layer where
  /-- Height of a shorter call. -/
  l : ℕ
  /-- Width of a shorter call. -/
  u : ℕ
  /-- The installation reserves `2^o` physical modules. -/
  o : ℕ
  /-- Excess log count of candidate modules. -/
  c : ℕ
  /-- Excess log count of candidate endpoints per module. -/
  d : ℕ
  /-- Endpoint width including the orientation bit. -/
  r : ℕ
  orientation : Fin r
  l_pos : 1 ≤ l
  o_pos : 1 ≤ o
  fits : 1 + l + r ≤ u

namespace Layer

variable (p : Layer)

abbrev Footprint := Bus (Fin (2 ^ (p.l + p.d))) (Fin p.r)
abbrev Ports := Bus (Fin (2 ^ (p.o + p.c))) p.Footprint

def Valid (x : p.Ports → Bool) : Prop :=
  (marked x).card * 131072 ≤ 2 ^ p.o ∧ ∀ i ∈ marked x,
    (marked (payload x i)).card * 131072 ≤ 2 ^ p.l ∧ Unambiguous (payload x i)

open Classical in
noncomputable def close (F : Type) [Field F] (x : p.Ports → Bool) : F :=
  ∏ i ∈ marked x, if Closed p.orientation (payload x i) then 1 else 0

/-- The cost of handling candidate endpoints and the module masks. -/
def work : ℕ :=
  2 ^ (p.o + p.c) * (1 + p.o + p.c + 2 ^ (p.l + p.d) * (1 + p.l + p.d + p.u))

/-- The network up to the point where the chunk transports must be wired.
Invalid configurations have coefficient zero before any transports are checked. -/
def Open (F : Type) [Field F] (h v m : ℕ) : Prop :=
  ∃ (b : Wire) (e : p.Ports ≃ slots b) (f : Val (Tagged.inputs h (word v)) → Val b → F),
    Net F (Tagged.inputs h (word v)) b f m ∧
    (∀ x y, f x y ≠ 0 → p.Valid (bits b y ∘ e)) ∧
    ∀ x, Tagged.tag F h (word v) x () = ∑ y, f x y * p.close F (bits b y ∘ e)

end Layer

/-- Protocol construction before installing the recursive calls. -/
def OpenProtocol (F : Type) [Field F] : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ τ : ℝ, 0 < τ → ∃ Y : ℝ, 0 < Y ∧ ∃ J : ℕ,
    ∀ A : ℕ, J ≤ A → ∀ ζ : ℝ, 0 < ζ → ∀ᶠ h : ℕ in Filter.atTop,
      ∃ (p : Layer) (m : ℕ), (p.l : ℝ) ≤ τ * h ∧ Y * (h : ℝ) ^ A ≤ p.u ∧
        (2 : ℝ) ^ p.o * (2 : ℝ) ^ p.l * p.u ≤ C * (2 : ℝ) ^ h * (h : ℝ) ^ A ∧
        (m + p.work : ℕ) ≤ (2 : ℝ) ^ h * (h : ℝ) ^ A * (h : ℝ) ^ ζ ∧ p.Open F h (h ^ A) m

end OAI.LinearAlgebra.MatrixExponent.Install
end

section
/-!
# Installing the transport modules

First compact endpoints inside a candidate module, then compact the
selected modules as whole records. Only physical module slots invoke
the smaller tagged permutation verifier.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Install

open Classical
variable {F : Type} [Field F] {m : ℕ}

private def cost := poolCost + switchCost + 1002

private theorem Layer.bill (p : Layer) (m : ℕ) :
    2 ^ p.o * ((switchCost + 1) * 2 ^ (p.l + p.d) * (1 + p.l + p.d + p.r) + (m + 1000 * 2 ^ p.l * p.u)) +
        poolCost * 2 ^ (p.o + p.c) * (1 + p.o + p.c + Fintype.card p.Footprint) ≤
      2 ^ p.o * m + cost * p.work := by
  have hr := p.fits
  have ho : 2 ^ p.o ≤ 2 ^ (p.o + p.c) := Nat.pow_le_pow_right (by decide) (by omega)
  have hl : 2 ^ p.l ≤ 2 ^ (p.l + p.d) := Nat.pow_le_pow_right (by decide) (by omega)
  have a : 2 ^ p.o * 2 ^ (p.l + p.d) * (1 + p.l + p.d + p.r) ≤ p.work := by
    unfold work
    rw [mul_assoc]
    apply Nat.mul_le_mul ho
    exact (Nat.mul_le_mul_left _ (show 1 + p.l + p.d + p.r ≤ 1 + p.l + p.d + p.u by omega)).trans
      (Nat.le_add_left ..)
  have b : 2 ^ p.o * 2 ^ p.l * p.u ≤ p.work := by
    unfold work
    rw [mul_assoc]
    apply Nat.mul_le_mul ho
    exact (Nat.mul_le_mul hl (Nat.le_add_left ..)).trans (Nat.le_add_left ..)
  have c : 2 ^ (p.o + p.c) * (1 + p.o + p.c + Fintype.card p.Footprint) ≤ p.work := by
    unfold work
    gcongr
    simp only [Footprint, Bus, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    rw [← mul_one_add]
    exact Nat.mul_le_mul_left _ (by omega)
  have h₁ := Nat.mul_le_mul_left (switchCost + 1) a
  have h₂ := Nat.mul_le_mul_left 1000 b
  have h₃ := Nat.mul_le_mul_left poolCost c
  unfold cost
  ring_nf at h₁ h₂ h₃ ⊢
  omega

private theorem Layer.install (p : Layer) (ht : Radix.Tag F p.l p.u m) :
    ∃ f : (p.Ports → Bool) → F, Weight F f (2 ^ p.o * m + cost * p.work) ∧
      ∀ x, p.Valid x → f x = p.close F x := by
  obtain ⟨s, hs, es⟩ := compact F (Fin p.r) p.l p.d p.l_pos
  obtain ⟨g, hg, eg⟩ := check_turns p.orientation (by simpa using p.fits) ht
  have verify (x : p.Footprint → Bool) (hx : (marked x).card * 131072 ≤ 2 ^ p.l)
      (hy : Unambiguous x) : (g ∘ s) x = if Closed p.orientation x then 1 else 0 := by
    have he := es x hx
    simp only [Function.comp_apply, eg _ (he.unambiguous hy), he.closed_iff]
  let dummy : p.Footprint → Bool := fun _ => false
  have hd : marked dummy = ∅ := by simp [marked, dummy]
  have he : (g ∘ s) dummy = 1 := by
    rw [verify dummy (by simp [hd]) (by simp [Unambiguous, hd])]
    simp [Closed, hd]
  obtain ⟨f, hf, ef⟩ := pool (k := p.c) p.o_pos (hs.weight hg) dummy he
  refine ⟨f, hf.mono ?_, fun x hx => ?_⟩
  · simpa only [Fintype.card_fin] using p.bill m
  · rw [ef x hx.1]
    exact Finset.prod_congr rfl fun i hi => verify _ (hx.2 i hi).1 (hx.2 i hi).2

private theorem Layer.contract (p : Layer) {h v s : ℕ} (ho : p.Open F h v m)
    (ht : Radix.Tag F p.l p.u s) :
    ∃ n ≤ (m + cost * p.work) + 2 ^ p.o * s, Radix.Tag F h v n := by
  obtain ⟨g, hg, he⟩ := p.install ht
  obtain ⟨b, e, f, hf, hv, hsum⟩ := ho
  obtain ⟨u, hu, hk⟩ := hg b e
  refine ⟨m + u, by omega, ?_⟩
  unfold Radix.Tag
  convert hf.comp hk using 1
  funext x _
  rw [hsum x]
  apply Finset.sum_congr rfl
  intro y _
  by_cases hy : f x y = 0
  · simp only [hy, zero_mul]
  · rw [he _ (hv x y hy)]

/-- Uniformly bounded installed width suffices for the inductive
protocol. Control, switching and padding cost subpolynomial overhead. -/
theorem protocol_of_open (ho : OpenProtocol F) : Radix.Protocol F := by
  obtain ⟨C, hC, hh⟩ := ho
  refine ⟨C, hC, fun τ hτ => ?_⟩
  obtain ⟨Y, hY, J, hJ⟩ := hh τ hτ
  refine ⟨Y, hY, J, fun A hA ζ hζ => ?_⟩
  have grow := ((tendsto_rpow_atTop (half_pos hζ)).comp tendsto_natCast_atTop_atTop)
  filter_upwards [hJ A hA _ (half_pos hζ), grow.eventually_ge_atTop (cost + 1 : ℕ),
    Filter.eventually_gt_atTop 0] with h H hb hp
  obtain ⟨p, m, hl, hu, hL, hm, hg⟩ := H
  refine ⟨p.l, p.u, m + cost * p.work, 2 ^ p.o, p.l_pos, hl, hu, by simpa using hL, ?_,
    fun s ht => p.contract hg ht⟩
  calc
    (↑(m + cost * p.work) : ℝ) ≤ (↑(m + p.work) : ℝ) * (cost + 1 : ℕ) := by
      exact_mod_cast (show m + cost * p.work ≤ (m + p.work) * (cost + 1) by ring_nf; omega)
    _ ≤ ((2 : ℝ) ^ h * (h : ℝ) ^ A * (h : ℝ) ^ (ζ / 2)) * (h : ℝ) ^ (ζ / 2) :=
      mul_le_mul hm hb (by positivity) (by positivity)
    _ = _ := by rw [mul_assoc, ← Real.rpow_add (by positivity), add_halves]

end OAI.LinearAlgebra.MatrixExponent.Install
end

section
/-!
# A fixed partition of the available transport slots

The local circuits supply endpoints in groups. Which slots are used,
their matching, and their payload may depend on the input and selector.
A group needs only a bound on total capacity. The circuit itself finds
the active batches within each group.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Install

structure Plan where
  layer : Layer
  /-- Number of groups, in log scale. -/
  g : ℕ
  /-- Number of batches per group, in log scale. -/
  t : ℕ
  /-- Number of identifiers in a batch, in log scale. -/
  q : ℕ
  partition : Idx g × Idx t ≃ Idx (layer.o + layer.c)
  enough : layer.l + layer.d ≤ t + q
  fits : q + 18 ≤ layer.l
  ids : slots (word (layer.l + layer.d)) → Fin layer.r
  disjoint : ∀ i, ids i ≠ layer.orientation

namespace Plan

variable (p : Plan)

abbrev width := p.layer.l + p.layer.d
abbrev Ports := Idx p.g × p.layer.Footprint

def block (x : p.Ports → Bool) (i : Idx p.g) (j : p.layer.Footprint) : Bool := x (i, j)

noncomputable def idOf (v : Fin p.layer.r → Bool) : Idx p.width :=
  Control.decode p.width (v ∘ p.ids)

def Valid (x : p.Ports → Bool) : Prop :=
  (∀ i, Aligned p.layer.orientation p.idOf (p.block x i)) ∧
  ((∑ i, (marked (p.block x i)).card) + 2 ^ p.g * 2 ^ p.q) * 131072 ≤ 2 ^ p.layer.o * 2 ^ p.q

open Classical in
noncomputable def close (F : Type) [Field F] (x : p.Ports → Bool) : F :=
  if ∀ i, Closed p.layer.orientation (p.block x i) then 1 else 0

def layout : Idx p.g × Bus (Idx p.t) p.layer.Footprint ≃ p.layer.Ports :=
  (Equiv.prodSumDistrib _ _ _).trans
    (p.partition.sumCongr ((Equiv.prodAssoc _ _ _).symm.trans
      (p.partition.prodCongr (.refl _))))

noncomputable def distribute (x : p.Ports → Bool) (j : p.layer.Ports) : Bool :=
  let z := p.layout.symm j
  batches p.idOf p.q p.t (p.block x z.1) z.2

end Plan
end OAI.LinearAlgebra.MatrixExponent.Install
end

section
/-! # Distributing groups of endpoint pairs among the candidate modules -/

namespace OAI.LinearAlgebra.MatrixExponent.Install.Plan

variable (p : Plan) (x : p.Ports → Bool)

private noncomputable abbrev split (i : Idx p.g) := batches p.idOf p.q p.t (p.block x i)

private theorem flags (i : Idx p.g) (j : Idx p.t) :
    p.distribute x (.inl (p.partition (i, j))) = p.split x i (.inl j) := by
  change p.distribute x (p.layout (i, .inl j)) = _
  simp only [distribute, Equiv.symm_apply_apply]

private theorem values (i : Idx p.g) (j : Idx p.t) :
    payload (p.distribute x) (p.partition (i, j)) = payload (p.split x i) j := by
  funext k
  change p.distribute x (p.layout (i, .inr (j, k))) = _
  simp only [distribute, Equiv.symm_apply_apply]
  rfl

private theorem in_partition (i : Idx p.g) (j : Idx p.t) :
    p.partition (i, j) ∈ marked (p.distribute x) ↔ j ∈ marked (p.split x i) := by
  rw [mem_marked, flags, mem_marked]

private theorem count_distributed :
    (marked (p.distribute x)).card = ∑ i, (marked (p.split x i)).card := by
  simp only [marked, Finset.card_filter]
  rw [← p.partition.sum_comp, Fintype.sum_prod_type]
  simp only [flags]

private theorem idOf_flip (y : Fin p.layer.r → Bool) :
    p.idOf (flip p.layer.orientation y) = p.idOf y := by
  unfold idOf
  apply congrArg
  funext j
  simp [flip, p.disjoint j]

theorem distributed (p : Plan) (F : Type) [Field F] (x : p.Ports → Bool) (h : p.Valid x) :
    p.layer.Valid (p.distribute x) ∧ p.layer.close F (p.distribute x) = p.close F x := by
  have hd (i : Idx p.g) := divide _ _ p.idOf_flip p.enough (p.block x i) (h.1 i)
  have hc : (marked (p.distribute x)).card * 2 ^ p.q ≤
      (∑ i, (marked (p.block x i)).card) + 2 ^ p.g * 2 ^ p.q := by
    rw [count_distributed, Finset.sum_mul]
    calc
      _ ≤ ∑ i, ((marked (p.block x i)).card + 2 ^ p.q) :=
        Finset.sum_le_sum fun i _ => (hd i).1
      _ = _ := by simp [Finset.sum_add_distrib]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos p.q)
    rw [Nat.mul_right_comm]
    exact (Nat.mul_le_mul_right 131072 hc).trans h.2
  · intro k hk
    obtain ⟨⟨i, j⟩, rfl⟩ := p.partition.surjective k
    rw [values]
    obtain ⟨hb, hu⟩ := (hd i).2.1 j ((p.in_partition x i j).mp hk)
    refine ⟨(Nat.mul_le_mul_right _ hb).trans ?_, hu⟩
    calc
      2 * 2 ^ p.q * 131072 = 2 ^ (p.q + 18) := by rw [pow_add]; ring
      _ ≤ _ := Nat.pow_le_pow_right (by decide) p.fits
  · have iffClosed : (∀ k ∈ marked (p.distribute x),
        Closed p.layer.orientation (payload (p.distribute x) k)) ↔
        ∀ i, Closed p.layer.orientation (p.block x i) := by
      constructor
      · intro H i
        apply (hd i).2.2.mp
        intro j hj
        have hm := H _ ((p.in_partition x i j).mpr hj)
        rw [values] at hm
        exact hm
      · intro H k hk
        obtain ⟨⟨i, j⟩, rfl⟩ := p.partition.surjective k
        rw [values]
        exact (hd i).2.2.mpr (H i) j ((p.in_partition x i j).mp hk)
    classical
    rw [Layer.close, Finset.prod_boole, close]
    congr 1
    exact propext iffClosed

end OAI.LinearAlgebra.MatrixExponent.Install.Plan
end


