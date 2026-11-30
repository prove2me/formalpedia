-- Prove2me | Definitions.hex_d3.hex_40.Def_PropTSP_Math1
-- name    : PropTSP_Math1
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T09:31:26.999459+00:00
-- url     : https://prove2.me/theorems/d340bda1-1653-40f1-bc56-c5a1c5ad5907
-- title:
--   Proportional TSP: mathematical lemmas (lollipop parity, perturbation, counting, tour blocks)
-- statement:
--   Proofs of the mathematical ingredients of Theorem 1.1 of Fang–Guo–Lu–Yao, in five groups.
--
--   1. The lollipop parity lemma (Lemma 2.7): in a bipartite graph whose left vertices have degree 3, every edge lies in an even number of Hamiltonian cycles, so no Hamiltonian cycle is unique.
--   2. The symbolic perturbation (Lemma 5.1): realizing the lexicographic costs $(x_0,x_1,x_2)\mapsto x_0+\varepsilon x_1+\varepsilon^2x_2$ for small $\varepsilon$ gives a generic cost matrix and preserves the canonical assignments and the optimal tours.
--   3. Lexicographic minimizers equal the canonical assignment.
--   4. The counting bound for the generated family, $N\le 2m\,2^{k-m}z^{-k}(2+z+z^2)^m$, and the properties of the base $\gamma(\alpha)$.
--   5. The block decomposition of a tour containing a balanced assignment, and the nonexistence of tours when an independent set exceeds half of the vertices.
-- source:
--   Fang, Guo, Lu, Yao, Traveling Salesman Problem on Graphs with Proportional Independent Set (STOC'27 #481); formalization library for Theorem 1.1

import Definitions.hex_85.hex_11.Def_PropTSP_Base
import Mathlib.Combinatorics.Colex
section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace PTSP.A1
open ProportionalTSP.Exact
section general
variable {V : Type} [DecidableEq V]
theorem len_rot1 (xs : List V) : (xs.drop 1 ++ xs.take 1).length = xs.length := by
  rcases xs with _ | ⟨a, t⟩ <;> simp
theorem getD_rot1 (xs : List V) (d : V) (i : ℕ) (hi : i < xs.length) :
    (xs.drop 1 ++ xs.take 1).getD i d = xs.getD ((i + 1) % xs.length) d := by
  have hL : 1 ≤ xs.length := by omega
  rw [← List.rotate_eq_drop_append_take hL]
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_rotate,
    List.getD_eq_getElem]
theorem mem_cycleEdges (xs : List V) (d : V) (e : Sym2 V) :
    e ∈ cycleEdges xs ↔
      ∃ i < xs.length, e = s(xs.getD i d, xs.getD ((i + 1) % xs.length) d) := by
  unfold cycleEdges
  simp only [Finset.mem_image, List.mem_toFinset]
  constructor
  · rintro ⟨⟨a, b⟩, hab, rfl⟩
    rw [List.mem_iff_getElem] at hab
    obtain ⟨i, hi, hget⟩ := hab
    have hi' : i < xs.length := by simp [len_rot1] at hi; omega
    refine ⟨i, hi', ?_⟩
    rw [List.getElem_zip] at hget
    simp only [Prod.mk.injEq] at hget
    obtain ⟨h1, h2⟩ := hget
    rw [← h1, ← h2, ← getD_rot1 xs d i hi', List.getD_eq_getElem, List.getD_eq_getElem]
  · rintro ⟨i, hi, rfl⟩
    refine ⟨(xs.getD i d, xs.getD ((i + 1) % xs.length) d), ?_, rfl⟩
    rw [List.mem_iff_getElem]
    refine ⟨i, by simp [len_rot1]; omega, ?_⟩
    rw [List.getElem_zip, ← getD_rot1 xs d i hi, List.getD_eq_getElem, List.getD_eq_getElem]
theorem mod_succ_add (i j L : ℕ) : ((i + 1) % L + j) % L = ((i + j) % L + 1) % L := by
  rw [Nat.mod_add_mod, Nat.mod_add_mod]; ring_nf
theorem exists_mod_preimage (i' j L : ℕ) (hi' : i' < L) : ∃ i < L, (i + j) % L = i' := by
  have hL : 0 < L := by omega
  refine ⟨(i' + (L - j % L)) % L, Nat.mod_lt _ hL, ?_⟩
  rw [Nat.mod_add_mod]
  have hr : j % L < L := Nat.mod_lt _ hL
  have : i' + (L - j % L) + j = i' + L * (j / L + 1) := by
    have := Nat.mod_add_div j L
    rw [Nat.mul_add, Nat.mul_one]; omega
  rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi']
theorem cycleEdges_rotate (xs : List V) (j : ℕ) : cycleEdges (xs.rotate j) = cycleEdges xs := by
  rcases xs with _ | ⟨d, t⟩
  · simp
  set xs := d :: t with hxs
  have hL : 0 < xs.length := by simp [xs]
  ext e
  rw [mem_cycleEdges _ d, mem_cycleEdges _ d, List.length_rotate]
  have key : ∀ i < xs.length, (xs.rotate j).getD i d = xs.getD ((i + j) % xs.length) d := by
    intro i hi
    rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_rotate, List.getD_eq_getElem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    refine ⟨(i + j) % xs.length, Nat.mod_lt _ hL, ?_⟩
    rw [key i hi, key _ (Nat.mod_lt _ hL), mod_succ_add]
  · rintro ⟨i', hi', rfl⟩
    obtain ⟨i, hi, hij⟩ := exists_mod_preimage i' j xs.length hi'
    refine ⟨i, hi, ?_⟩
    rw [key i hi, key _ (Nat.mod_lt _ hL), mod_succ_add, hij]
theorem cycleEdges_reverse (xs : List V) : cycleEdges xs.reverse = cycleEdges xs := by
  rcases xs with _ | ⟨d, t⟩
  · simp
  set xs := d :: t with hxs
  have hL : 0 < xs.length := by simp [xs]
  ext e
  rw [mem_cycleEdges _ d, mem_cycleEdges _ d, List.length_reverse]
  have key : ∀ i < xs.length, xs.reverse.getD i d = xs.getD (xs.length - 1 - i) d := by
    intro i hi
    rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_reverse, List.getD_eq_getElem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [key i hi, key _ (Nat.mod_lt _ hL)]
    by_cases h : i + 1 < xs.length
    · refine ⟨xs.length - 2 - i, by omega, ?_⟩
      rw [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (by omega : xs.length - 2 - i + 1 < xs.length),
        Sym2.eq_swap]
      congr 2 <;> omega
    · have : i = xs.length - 1 := by omega
      subst this
      refine ⟨xs.length - 1, by omega, ?_⟩
      rw [Nat.sub_add_cancel hL, Nat.mod_self, Sym2.eq_swap]
      congr 2; omega
  · rintro ⟨i, hi, rfl⟩
    by_cases h : i + 1 < xs.length
    · refine ⟨xs.length - 2 - i, by omega, ?_⟩
      rw [key _ (by omega), key _ (Nat.mod_lt _ hL),
        Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (by omega : xs.length - 2 - i + 1 < xs.length),
        Sym2.eq_swap]
      congr 2 <;> omega
    · have : i = xs.length - 1 := by omega
      subst this
      refine ⟨xs.length - 1, by omega, ?_⟩
      rw [key _ (by omega), key _ (Nat.mod_lt _ hL), Nat.sub_add_cancel hL, Nat.mod_self,
        Sym2.eq_swap]
      congr 2; omega
theorem nbr_of_mem_cycleEdges (xs : List V) (d : V) (hnd : xs.Nodup) (i : ℕ) (hi : i < xs.length)
    (b : V) (hb : s(xs.getD i d, b) ∈ cycleEdges xs) :
    b = xs.getD ((i + 1) % xs.length) d ∨
      b = xs.getD ((i + xs.length - 1) % xs.length) d := by
  have hL : 0 < xs.length := by omega
  have inj : ∀ a < xs.length, ∀ c < xs.length, xs.getD a d = xs.getD c d → a = c := by
    intro a ha c hc h
    rw [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hc] at h
    exact (List.Nodup.getElem_inj_iff hnd).1 h
  rw [mem_cycleEdges _ d] at hb
  obtain ⟨j, hj, hj'⟩ := hb
  rcases Sym2.eq_iff.1 hj' with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left; rw [inj _ hi _ hj h1]; exact h2
  · right
    have := inj _ hi _ (Nat.mod_lt _ hL) h1
    rw [h2]; congr 1
    by_cases hj1 : j + 1 < xs.length
    · rw [Nat.mod_eq_of_lt hj1] at this
      rw [this, show j + 1 + xs.length - 1 = j + xs.length by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hj]
    · have hj2 : j = xs.length - 1 := by omega
      rw [hj2, Nat.sub_add_cancel hL, Nat.mod_self] at this
      rw [this, hj2, show 0 + xs.length - 1 = xs.length - 1 by omega,
        Nat.mod_eq_of_lt (by omega)]
end general
section rotation
variable {V : Type}
def rot (p : List V) (i : ℕ) : List V := p.take (i + 1) ++ (p.drop (i + 1)).reverse
theorem rot_length (p : List V) (i : ℕ) (hi : i < p.length) : (rot p i).length = p.length := by
  simp [rot]; omega
theorem rot_perm (p : List V) (i : ℕ) : (rot p i).Perm p := by
  unfold rot
  calc (p.take (i + 1) ++ (p.drop (i + 1)).reverse).Perm (p.take (i + 1) ++ p.drop (i + 1)) :=
        (List.perm_append_left_iff _).2 (List.reverse_perm _)
    _ = p := List.take_append_drop _ _
theorem getD_rot (p : List V) (d : V) (i j : ℕ) (hi : i < p.length) (hj : j < p.length) :
    (rot p i).getD j d = p.getD (if j ≤ i then j else p.length + i - j) d := by
  have hl := rot_length p i hi
  rw [List.getD_eq_getElem _ _ (by omega)]
  unfold rot
  split_ifs with h
  · rw [List.getElem_append_left (by simp; omega), List.getElem_take, List.getD_eq_getElem]
  · rw [List.getElem_append_right (by simp; omega), List.getElem_reverse, List.getElem_drop,
      List.getD_eq_getElem _ _ (by omega)]
    congr 1
    simp only [List.length_drop, List.length_take]
    omega
theorem rot_rot (p : List V) (i : ℕ) (hi : i < p.length) : rot (rot p i) i = p := by
  have hl := rot_length p i hi
  have hl2 : (rot (rot p i) i).length = p.length := by
    rw [rot_length _ i (by omega), hl]
  rcases p with _ | ⟨d, t⟩
  · simp at hi
  apply List.ext_getElem hl2
  intro j h1 h2
  rw [← List.getD_eq_getElem _ d h1, ← List.getD_eq_getElem _ d h2,
    getD_rot _ d i j (by omega) (by omega)]
  split_ifs with hj
  · rw [getD_rot _ d i j hi h2, if_pos hj]
  · rw [hl, getD_rot _ d i _ hi (by omega), if_neg (by omega)]
    congr 1; omega
end rotation
section main
open scoped Classical
variable {h : ℕ} (K : SimpleGraph (Vertex h h))
def IsHP (y0 x0 : Vertex h h) (p : List (Vertex h h)) : Prop :=
  p.Nodup ∧ p.length = 2 * h ∧
    (∀ i, i + 1 < p.length → K.Adj (p.getD i y0) (p.getD (i + 1) y0)) ∧
    p.getD 0 y0 = y0 ∧ p.getD 1 y0 = x0
def lastV (y0 : Vertex h h) (p : List (Vertex h h)) : Vertex h h := p.getD (p.length - 1) y0
def Valid (y0 : Vertex h h) (p : List (Vertex h h)) (i : ℕ) : Prop :=
  1 ≤ i ∧ i + 3 ≤ p.length ∧ K.Adj (lastV y0 p) (p.getD i y0)
variable {K}
theorem getD_inj {p : List (Vertex h h)} (d : Vertex h h) (hnd : p.Nodup) {a c : ℕ}
    (ha : a < p.length) (hc : c < p.length) (h : p.getD a d = p.getD c d) : a = c := by
  rw [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hc] at h
  exact (List.Nodup.getElem_inj_iff hnd).1 h
theorem isHP_rot {y0 x0 : Vertex h h} {p : List (Vertex h h)} (hp : IsHP K y0 x0 p) {i : ℕ}
    (hv : Valid K y0 p i) : IsHP K y0 x0 (rot p i) := by
  obtain ⟨hnd, hlen, hadj, h0, h1⟩ := hp
  obtain ⟨hi1, hi3, hiv⟩ := hv
  have hiL : i < p.length := by omega
  have hl := rot_length p i hiL
  refine ⟨(rot_perm p i).nodup_iff.2 hnd, by omega, ?_, ?_, ?_⟩
  · intro j hj
    rw [getD_rot p y0 i j hiL (by omega), getD_rot p y0 i (j + 1) hiL (by omega)]
    by_cases hji : j + 1 ≤ i
    · rw [if_pos (by omega), if_pos hji]; exact hadj j (by omega)
    · by_cases hji' : j = i
      · subst hji'
        rw [if_pos le_rfl, if_neg (by omega)]
        unfold lastV at hiv
        rw [show p.length + j - (j + 1) = p.length - 1 by omega]
        exact hiv.symm
      · rw [if_neg (by omega), if_neg (by omega)]
        have := hadj (p.length + i - (j + 1)) (by omega)
        rw [show p.length + i - (j + 1) + 1 = p.length + i - j by omega] at this
        exact this.symm
  · rw [getD_rot p y0 i 0 hiL (by omega), if_pos (by omega)]; exact h0
  · rw [getD_rot p y0 i 1 hiL (by omega), if_pos (by omega)]; exact h1
theorem lastV_rot {y0 : Vertex h h} {p : List (Vertex h h)} {i : ℕ} (hi : i + 3 ≤ p.length) :
    lastV y0 (rot p i) = p.getD (i + 1) y0 := by
  unfold lastV
  rw [rot_length p i (by omega), getD_rot p y0 i _ (by omega) (by omega), if_neg (by omega)]
  congr 1; omega
theorem valid_rot {y0 x0 : Vertex h h} {p : List (Vertex h h)} (hp : IsHP K y0 x0 p) {i : ℕ}
    (hv : Valid K y0 p i) : Valid K y0 (rot p i) i := by
  obtain ⟨hi1, hi3, hiv⟩ := hv
  have hiL : i < p.length := by omega
  refine ⟨hi1, by rw [rot_length p i hiL]; exact hi3, ?_⟩
  rw [lastV_rot hi3, getD_rot p y0 i i hiL hiL, if_pos le_rfl]
  exact (hp.2.2.1 i (by omega)).symm
variable (K)
abbrev PT (y0 x0 : Vertex h h) := {p : List (Vertex h h) // IsHP K y0 x0 p}
instance PT_finite (y0 x0 : Vertex h h) : Finite (PT K y0 x0) := by
  apply Finite.of_injective (fun p : PT K y0 x0 => (fun i : Fin (2 * h) => p.1.getD i y0))
  intro p q hpq
  apply Subtype.ext
  apply List.ext_getElem (by rw [p.2.2.1, q.2.2.1])
  intro j h1 h2
  have := congrFun hpq ⟨j, by rw [← p.2.2.1]; exact h1⟩
  simp only at this
  rwa [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at this
noncomputable instance PT_fintype (y0 x0 : Vertex h h) : Fintype (PT K y0 x0) := Fintype.ofFinite _
def RG (y0 x0 : Vertex h h) : SimpleGraph (PT K y0 x0) where
  Adj p q := p ≠ q ∧ ∃ i, Valid K y0 p.1 i ∧ rot p.1 i = q.1
  symm := ⟨by
    rintro p q ⟨hne, i, hv, hr⟩
    refine ⟨hne.symm, i, ?_, ?_⟩
    · rw [← hr]; exact valid_rot p.2 hv
    · rw [← hr]; exact rot_rot _ _ (by have := hv.2.1; omega)⟩
  loopless := ⟨fun p h => h.1 rfl⟩
noncomputable def validSet (y0 : Vertex h h) (p : List (Vertex h h)) : Finset ℕ :=
  (Finset.range p.length).filter (Valid K y0 p)
variable {K}
theorem degree_RG {y0 x0 : Vertex h h} (p : PT K y0 x0) :
    (RG K y0 x0).degree p = (validSet K y0 p.1).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  symm
  have hnd := p.2.1
  apply Finset.card_bij
    (fun i hi => (⟨rot p.1 i, isHP_rot p.2 (Finset.mem_filter.1 hi).2⟩ : PT K y0 x0))
  · intro i hi
    have hv := (Finset.mem_filter.1 hi).2
    rw [SimpleGraph.mem_neighborFinset]
    refine ⟨?_, i, hv, rfl⟩
    intro heq
    have := congrArg (fun q : PT K y0 x0 => lastV y0 q.1) heq
    simp only at this
    rw [lastV_rot hv.2.1] at this
    unfold lastV at this
    have := getD_inj y0 hnd (by have := hv.2.1; omega) (by have := hv.2.1; omega) this
    have := hv.2.1; omega
  · intro i hi j hj heq
    have hvi := (Finset.mem_filter.1 hi).2
    have hvj := (Finset.mem_filter.1 hj).2
    have := congrArg (fun q : PT K y0 x0 => lastV y0 q.1) heq
    simp only at this
    rw [lastV_rot hvi.2.1, lastV_rot hvj.2.1] at this
    have := getD_inj y0 hnd (by have := hvi.2.1; omega) (by have := hvj.2.1; omega) this
    omega
  · intro q hq
    rw [SimpleGraph.mem_neighborFinset] at hq
    obtain ⟨_, i, hv, hr⟩ := hq
    exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by have := hv.2.1; omega), hv⟩,
      Subtype.ext hr⟩
section counting
variable (hbip : ∀ x y, K.Adj x y →
      (∃ l r, x = Sum.inl l ∧ y = Sum.inr r) ∨ (∃ l r, y = Sum.inl l ∧ x = Sum.inr r))
include hbip
theorem adj_side {a b : Vertex h h} (hab : K.Adj a b) : a.isLeft = !b.isLeft := by
  rcases hbip a b hab with ⟨l, r, rfl, rfl⟩ | ⟨l, r, rfl, rfl⟩ <;> rfl
theorem side_HP {y0 x0 : Vertex h h} (hy0 : y0.isLeft = false) {p : List (Vertex h h)}
    (hp : IsHP K y0 x0 p) : ∀ i < p.length, (p.getD i y0).isLeft = decide (i % 2 = 1) := by
  intro i
  induction i with
  | zero => intro _; rw [hp.2.2.2.1, hy0]; rfl
  | succ i ih =>
    intro hi
    have := adj_side hbip (hp.2.2.1 i hi)
    rw [ih (by omega)] at this
    rcases Nat.mod_two_eq_zero_or_one i with h0 | h1
    · have : (i + 1) % 2 = 1 := by omega
      simp_all
    · have : (i + 1) % 2 = 0 := by omega
      simp_all
theorem validSet_card (hdeg : ∀ x : Fin h, K.degree (.inl x) = 3) (hh : 3 ≤ h)
    {y0 x0 : Vertex h h} (hy0 : y0.isLeft = false) {p : List (Vertex h h)}
    (hp : IsHP K y0 x0 p) :
    (validSet K y0 p).card = if K.Adj (lastV y0 p) y0 then 1 else 2 := by
  obtain ⟨hnd, hlen, hadj, h0, h1⟩ := hp
  set L := p.length with hL
  set v := lastV y0 p with hv
  have hvl : v.isLeft = true := by
    have := side_HP hbip hy0 ⟨hnd, hlen, hadj, h0, h1⟩ (L - 1) (by omega)
    show (p.getD (L - 1) y0).isLeft = true
    rw [this]; simp; omega
  obtain ⟨x, hx⟩ : ∃ x, v = Sum.inl x := by
    rcases hvv : v with x | y
    · exact ⟨x, rfl⟩
    · rw [hvv] at hvl; simp at hvl
  set J := (Finset.range L).filter (fun j => K.Adj v (p.getD j y0)) with hJ
  have hJcard : J.card = 3 := by
    rw [← hdeg x, ← hx, ← SimpleGraph.card_neighborFinset_eq_degree]
    apply Finset.card_bij (fun j _ => p.getD j y0)
    · intro j hj
      rw [SimpleGraph.mem_neighborFinset]; exact (Finset.mem_filter.1 hj).2
    · intro a ha c hc heq
      exact getD_inj y0 hnd (Finset.mem_range.1 (Finset.mem_filter.1 ha).1)
        (Finset.mem_range.1 (Finset.mem_filter.1 hc).1) heq
    · intro u hu
      rw [SimpleGraph.mem_neighborFinset] at hu
      have hcard : p.toFinset.card = Fintype.card (Vertex h h) := by
        rw [List.toFinset_card_of_nodup hnd]; simp; omega
      have hmem : u ∈ p := by
        rw [← List.mem_toFinset, Finset.eq_univ_of_card _ hcard]; exact Finset.mem_univ _
      obtain ⟨j, hj, hju⟩ := List.mem_iff_getElem.1 hmem
      refine ⟨j, Finset.mem_filter.2 ⟨Finset.mem_range.2 hj, ?_⟩, ?_⟩
      · rw [List.getD_eq_getElem _ _ hj, hju]; exact hu
      · rw [List.getD_eq_getElem _ _ hj, hju]
  have hpred : L - 2 ∈ J := by
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), ?_⟩
    have := hadj (L - 2) (by omega)
    rw [show L - 2 + 1 = L - 1 by omega] at this
    exact this.symm
  have hset : validSet K y0 p = (J.erase (L - 2)).erase 0 := by
    ext j
    simp only [validSet, Valid, Finset.mem_filter, Finset.mem_range, Finset.mem_erase, hJ]
    constructor
    · rintro ⟨hj, hj1, hj3, ha⟩
      exact ⟨by omega, by omega, hj, ha⟩
    · rintro ⟨hj0, hj2, hj, ha⟩
      refine ⟨hj, by omega, ?_, ha⟩
      by_contra hc
      have : j = L - 1 := by omega
      rw [this] at ha
      exact K.irrefl ha
  rw [hset, Finset.card_erase_eq_ite, Finset.card_erase_of_mem hpred, hJcard]
  have h0J : (0 ∈ J.erase (L - 2)) ↔ K.Adj v y0 := by
    simp only [Finset.mem_erase, hJ, Finset.mem_filter, Finset.mem_range, h0]
    constructor
    · rintro ⟨_, _, h⟩; exact h
    · intro h; exact ⟨by omega, by omega, h⟩
  by_cases hA : K.Adj v y0
  · rw [if_pos (h0J.2 hA), if_pos hA]
  · rw [if_neg (fun h => hA (h0J.1 h)), if_neg hA]
end counting
section tours
theorem toFinset_univ_of_nodup {p : List (Vertex h h)} (hnd : p.Nodup) (hlen : p.length = 2 * h) :
    p.toFinset = Finset.univ := by
  apply Finset.eq_univ_of_card
  rw [List.toFinset_card_of_nodup hnd]; simp; omega
theorem length_of_univ {p : List (Vertex h h)} (hnd : p.Nodup) (hu : p.toFinset = Finset.univ) :
    p.length = 2 * h := by
  rw [← List.toFinset_card_of_nodup hnd, hu, Finset.card_univ]; simp; omega
theorem tour_of_HP (hh : 3 ≤ h) {y0 x0 : Vertex h h} {p : List (Vertex h h)}
    (hp : IsHP K y0 x0 p) (hl : K.Adj (lastV y0 p) y0) :
    IsTour K (cycleEdges p) ∧ s(y0, x0) ∈ cycleEdges p := by
  obtain ⟨hnd, hlen, hadj, h0, h1⟩ := hp
  refine ⟨⟨p, by omega, hnd, toFinset_univ_of_nodup hnd hlen, rfl, ?_⟩, ?_⟩
  · intro e he
    rw [mem_cycleEdges p y0] at he
    obtain ⟨i, hi, rfl⟩ := he
    rw [SimpleGraph.mem_edgeSet]
    by_cases hi1 : i + 1 < p.length
    · rw [Nat.mod_eq_of_lt hi1]; exact hadj i hi1
    · have : i = p.length - 1 := by omega
      subst this
      rw [Nat.sub_add_cancel (by omega), Nat.mod_self, h0]; exact hl
  · rw [mem_cycleEdges p y0]
    refine ⟨0, by omega, ?_⟩
    rw [Nat.mod_eq_of_lt (by omega), h0, zero_add, h1]
theorem HP_eq_of_cycleEdges {y0 x0 : Vertex h h} {p q : List (Vertex h h)}
    (hp : IsHP K y0 x0 p) (hq : IsHP K y0 x0 q) (he : cycleEdges p = cycleEdges q) : p = q := by
  have hlen : q.length = p.length := by rw [hp.2.1, hq.2.1]
  have key : ∀ i, i < p.length → q.getD i y0 = p.getD i y0 := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi
      match i, ih, hi with
      | 0, _, _ => rw [hp.2.2.2.1, hq.2.2.2.1]
      | 1, _, _ => rw [hp.2.2.2.2, hq.2.2.2.2]
      | j + 2, ih, hi =>
        have hm : s(q.getD (j + 1) y0, q.getD (j + 2) y0) ∈ cycleEdges p := by
          rw [he, mem_cycleEdges q y0]
          exact ⟨j + 1, by omega, by rw [Nat.mod_eq_of_lt (by omega)]⟩
        rw [ih (j + 1) (by omega) (by omega)] at hm
        rcases nbr_of_mem_cycleEdges p y0 hp.1 (j + 1) (by omega) _ hm with h1 | h1
        · rw [h1, Nat.mod_eq_of_lt (by omega)]
        · rw [show (j + 1 + p.length - 1) % p.length = j by
            rw [show j + 1 + p.length - 1 = j + p.length by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]] at h1
          rw [← ih j (by omega) (by omega)] at h1
          have := getD_inj y0 hq.1 (by omega) (by omega) h1
          omega
  apply List.ext_getElem hlen.symm
  intro i h1 h2
  rw [← List.getD_eq_getElem _ y0 h1, ← List.getD_eq_getElem _ y0 h2, key i h1]
theorem HP_of_list (hh : 3 ≤ h) {y0 x0 : Vertex h h} {ys : List (Vertex h h)} (hnd : ys.Nodup)
    (hlen : ys.length = 2 * h) (hH : ∀ e ∈ cycleEdges ys, e ∈ K.edgeSet) {j : ℕ} (hj : j < 2 * h)
    (hy : ys.getD j y0 = y0) (hx : ys.getD ((j + 1) % (2 * h)) y0 = x0) :
    IsHP K y0 x0 (ys.rotate j) ∧ K.Adj (lastV y0 (ys.rotate j)) y0 := by
  have hql : (ys.rotate j).length = 2 * h := by rw [List.length_rotate, hlen]
  have key : ∀ i < 2 * h, (ys.rotate j).getD i y0 = ys.getD ((i + j) % (2 * h)) y0 := by
    intro i hi
    rw [List.getD_eq_getElem _ _ (by omega), List.getElem_rotate, List.getD_eq_getElem _ _ (by
      rw [hlen]; exact Nat.mod_lt _ (by omega))]
    simp [hlen]
  have hE : ∀ e ∈ cycleEdges (ys.rotate j), e ∈ K.edgeSet := by
    rw [cycleEdges_rotate]; exact hH
  have h0 : (ys.rotate j).getD 0 y0 = y0 := by
    rw [key 0 (by omega), zero_add, Nat.mod_eq_of_lt hj, hy]
  refine ⟨⟨(List.nodup_rotate).2 hnd, hql, ?_, h0, ?_⟩, ?_⟩
  · intro i hi
    have := hE s((ys.rotate j).getD i y0, (ys.rotate j).getD (i + 1) y0) (by
      rw [mem_cycleEdges _ y0]; exact ⟨i, by omega, by rw [Nat.mod_eq_of_lt hi]⟩)
    exact this
  · rw [key 1 (by omega), add_comm, hx]
  · have := hE s(lastV y0 (ys.rotate j), (ys.rotate j).getD 0 y0) (by
      rw [mem_cycleEdges _ y0]
      refine ⟨(ys.rotate j).length - 1, by omega, ?_⟩
      rw [Nat.sub_add_cancel (by omega), Nat.mod_self]; rfl)
    rw [h0] at this; exact this
end tours
end main
end PTSP.A1
namespace PTSP
open ProportionalTSP.Exact
open scoped Classical
noncomputable section
open A1 in
theorem lemma_2_7_i_pf (h : ℕ) (K : SimpleGraph (Vertex h h))
    (hbip : ∀ x y, K.Adj x y →
      (∃ l r, x = Sum.inl l ∧ y = Sum.inr r) ∨ (∃ l r, y = Sum.inl l ∧ x = Sum.inr r))
    (hdeg : ∀ x : Fin h, K.degree (.inl x) = 3) :
    (∀ e ∈ K.edgeSet, Even ((Finset.univ.filter (fun H : Finset (Sym2 (Vertex h h)) =>
      IsTour K H ∧ e ∈ H)).card)) ∧
    (∀ H, IsTour K H → ∃ H', IsTour K H' ∧ H' ≠ H) := by
  have parity : ∀ e ∈ K.edgeSet, Even ((Finset.univ.filter (fun H : Finset (Sym2 (Vertex h h)) =>
      IsTour K H ∧ e ∈ H)).card) := by
    intro e he
    induction e using Sym2.ind with
    | h a b =>
    rw [SimpleGraph.mem_edgeSet] at he
    obtain ⟨l, r, hlr, hadj⟩ : ∃ l r, s(a, b) = s(Sum.inr r, Sum.inl l) ∧
        K.Adj (Sum.inr r) (Sum.inl l) := by
      rcases hbip a b he with ⟨l, r, rfl, rfl⟩ | ⟨l, r, rfl, rfl⟩
      · exact ⟨l, r, Sym2.eq_swap, he.symm⟩
      · exact ⟨l, r, rfl, he⟩
    rw [hlr]
    set y0 : Vertex h h := Sum.inr r
    set x0 : Vertex h h := Sum.inl l
    have hy0 : y0.isLeft = false := rfl
    have hh : 3 ≤ h := by
      rw [← hdeg l, ← SimpleGraph.card_neighborFinset_eq_degree]
      calc (K.neighborFinset (Sum.inl l)).card ≤ (Finset.univ.image (Sum.inr : Fin h → Vertex h h)).card := by
            apply Finset.card_le_card
            intro u hu
            rw [SimpleGraph.mem_neighborFinset] at hu
            rcases hbip _ _ hu with ⟨l', r', h1, rfl⟩ | ⟨l', r', rfl, h2⟩
            · exact Finset.mem_image.2 ⟨r', Finset.mem_univ _, rfl⟩
            · cases h2
        _ ≤ h := by
            refine (Finset.card_image_le).trans ?_; simp
    have hcard : (Finset.univ.filter (fun H : Finset (Sym2 (Vertex h h)) =>
        IsTour K H ∧ s(y0, x0) ∈ H)).card =
        (Finset.univ.filter (fun p : PT K y0 x0 => K.Adj (lastV y0 p.1) y0)).card := by
      symm
      apply Finset.card_bij (fun p _ => cycleEdges p.1)
      · intro p hp
        have hp' := (Finset.mem_filter.1 hp).2
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, tour_of_HP hh p.2 hp'⟩
      · intro p _ q _ he
        exact Subtype.ext (HP_eq_of_cycleEdges p.2 q.2 he)
      · intro H hH
        obtain ⟨⟨xs, h3, hnd, hu, rfl, hedges⟩, hmem⟩ := (Finset.mem_filter.1 hH).2
        have hlen := length_of_univ hnd hu
        rw [mem_cycleEdges xs y0] at hmem
        obtain ⟨j, hj, hjeq⟩ := hmem
        rcases Sym2.eq_iff.1 hjeq with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · rw [hlen] at hj e2
          obtain ⟨hHP, hlast⟩ := HP_of_list hh hnd hlen hedges hj e1.symm e2.symm
          refine ⟨⟨xs.rotate j, hHP⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hlast⟩, ?_⟩
          exact cycleEdges_rotate xs j
        · 
          set L := xs.length
          have hrev : ∀ i < L, xs.reverse.getD i y0 = xs.getD (L - 1 - i) y0 := by
            intro i hi
            rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_reverse,
              List.getD_eq_getElem]
          have hE' : ∀ e ∈ cycleEdges xs.reverse, e ∈ K.edgeSet := by
            rw [cycleEdges_reverse]; exact hedges
          have hlen' : xs.reverse.length = 2 * h := by rw [List.length_reverse]; exact hlen
          set j' := L - 1 - (j + 1) % L with hj'
          have hjL : j' < 2 * h := by omega
          have hm : (j + 1) % L < L := Nat.mod_lt _ (by omega)
          have hy : xs.reverse.getD j' y0 = y0 := by
            rw [hrev j' (by omega), show L - 1 - j' = (j + 1) % L by omega]; exact e1.symm
          have hidx : (j' + 1) % (2 * h) < L ∧ L - 1 - (j' + 1) % (2 * h) = j := by
            rw [← hlen]
            by_cases hj1 : j + 1 < L
            · rw [Nat.mod_eq_of_lt hj1] at hj'
              rw [hj', Nat.mod_eq_of_lt (by omega)]; omega
            · have hjj : j = L - 1 := by omega
              rw [hjj, Nat.sub_add_cancel (by omega), Nat.mod_self] at hj'
              rw [hj', Nat.sub_zero, Nat.sub_add_cancel (by omega), Nat.mod_self]; omega
          have hx : xs.reverse.getD ((j' + 1) % (2 * h)) y0 = x0 := by
            rw [hrev _ hidx.1, hidx.2]; exact e2.symm
          obtain ⟨hHP, hlast⟩ := HP_of_list hh (List.nodup_reverse.2 hnd) hlen' hE' hjL hy hx
          refine ⟨⟨xs.reverse.rotate j', hHP⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hlast⟩, ?_⟩
          show cycleEdges (xs.reverse.rotate j') = cycleEdges xs
          rw [cycleEdges_rotate, cycleEdges_reverse]
    rw [hcard]
    have hev := (RG K y0 x0).even_card_odd_degree_vertices
    convert hev using 3 with p
    rw [degree_RG, validSet_card hbip hdeg hh hy0 p.2]
    split_ifs with hA
    · simp [hA]
    · simp [hA]
  refine ⟨parity, ?_⟩
  intro H hH
  obtain ⟨xs, h3, hnd, hu, rfl, hedges⟩ := hH
  set d := xs[0]'(by omega)
  have hmem : s(xs.getD 0 d, xs.getD 1 d) ∈ cycleEdges xs := by
    rw [mem_cycleEdges xs d]; exact ⟨0, by omega, by rw [Nat.mod_eq_of_lt (by omega)]⟩
  have hev := parity _ (hedges _ hmem)
  set S := Finset.univ.filter (fun H : Finset (Sym2 (Vertex h h)) =>
      IsTour K H ∧ s(xs.getD 0 d, xs.getD 1 d) ∈ H)
  have hin : cycleEdges xs ∈ S :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨xs, h3, hnd, hu, rfl, hedges⟩, hmem⟩
  have h2 : 1 < S.card := by
    have h1 : 0 < S.card := Finset.card_pos.2 ⟨_, hin⟩
    rcases hev with ⟨t, ht⟩; omega
  obtain ⟨H', hH', hne⟩ := Finset.exists_mem_ne h2 (cycleEdges xs)
  exact ⟨H', (Finset.mem_filter.1 hH').2.1, hne⟩
end
end PTSP

end
section
namespace PTSP
open ProportionalTSP.Exact
open scoped Classical
namespace E
variable {V : Type} [DecidableEq V]
set_option linter.unusedSectionVars false
theorem gidx {l : List V} {i j : ℕ} (hi : i < l.length) (hj : j < l.length) (h : i = j) :
    l[i] = l[j] := by subst h; rfl
theorem mem_cycleEdges {l : List V} (hl : 0 < l.length) (e : Sym2 V) :
    e ∈ cycleEdges l ↔ ∃ i, ∃ h : i < l.length,
      e = s(l[i], l[(i + 1) % l.length]'(Nat.mod_lt _ hl)) := by
  have hrot : l.drop 1 ++ l.take 1 = l.rotate 1 := (List.rotate_eq_drop_append_take (by omega)).symm
  unfold cycleEdges
  rw [hrot, Finset.mem_image]
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [List.mem_toFinset, List.mem_iff_getElem] at hp
    obtain ⟨i, hi, hpi⟩ := hp
    have hi' : i < l.length := by simpa using hi
    refine ⟨i, hi', ?_⟩
    rw [← hpi, List.getElem_zip, List.getElem_rotate]
  · rintro ⟨i, hi, rfl⟩
    refine ⟨(l.zip (l.rotate 1))[i]'(by simpa using hi), ?_, ?_⟩
    · rw [List.mem_toFinset]; exact List.getElem_mem _
    · rw [List.getElem_zip, List.getElem_rotate]
theorem mem_cycleEdges_of_idx {l : List V} (i : ℕ) (hi : i < l.length) :
    s(l[i], l[(i + 1) % l.length]'(Nat.mod_lt _ (by omega))) ∈ cycleEdges l :=
  (mem_cycleEdges (by omega) _).2 ⟨i, hi, rfl⟩
theorem cycleEdges_rotate_sub (l : List V) (n : ℕ) : cycleEdges (l.rotate n) ⊆ cycleEdges l := by
  intro e he
  rcases Nat.eq_zero_or_pos l.length with h0 | hl
  · have : l = [] := List.eq_nil_of_length_eq_zero h0
    subst this; simpa using he
  have hl' : 0 < (l.rotate n).length := by simpa using hl
  rw [mem_cycleEdges hl'] at he
  obtain ⟨i, hi, rfl⟩ := he
  have hL : (l.rotate n).length = l.length := List.length_rotate _ _
  have hi2 : i < l.length := by omega
  rw [mem_cycleEdges hl]
  refine ⟨(i + n) % l.length, Nat.mod_lt _ hl, ?_⟩
  rw [List.getElem_rotate, List.getElem_rotate]
  congr 1
  apply gidx
  rw [hL, Nat.mod_add_mod, Nat.mod_add_mod]
  ring_nf
theorem cycleEdges_rotate (l : List V) (n : ℕ) : cycleEdges (l.rotate n) = cycleEdges l := by
  apply Finset.Subset.antisymm (cycleEdges_rotate_sub l n)
  rw [← List.rotate_mod]
  have h : (l.rotate (n % l.length)).rotate (l.length - n % l.length) = l := by
    rw [List.rotate_rotate]
    rcases Nat.eq_zero_or_pos l.length with h0 | hl
    · have : l = [] := List.eq_nil_of_length_eq_zero h0
      subst this; simp
    · rw [show n % l.length + (l.length - n % l.length) = l.length by
        have := Nat.mod_lt n hl; omega]
      exact List.rotate_length l
  conv_lhs => rw [← h]
  exact cycleEdges_rotate_sub _ _
theorem succ_mod (i L : ℕ) (hi : i < L) : (i + 1) % L = if i + 1 = L then 0 else i + 1 := by
  split_ifs with h
  · rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)
theorem cycleEdges_reverse_sub (l : List V) : cycleEdges l.reverse ⊆ cycleEdges l := by
  intro e he
  rcases Nat.eq_zero_or_pos l.length with h0 | hl
  · have : l = [] := List.eq_nil_of_length_eq_zero h0
    subst this; simpa using he
  have hl' : 0 < l.reverse.length := by simpa using hl
  rw [mem_cycleEdges hl'] at he
  obtain ⟨i, hi, rfl⟩ := he
  have hL : l.reverse.length = l.length := List.length_reverse
  have hi2 : i < l.length := by omega
  rw [mem_cycleEdges hl, List.getElem_reverse, List.getElem_reverse]
  by_cases hlast : i + 1 = l.length
  · refine ⟨l.length - 1, by omega, ?_⟩
    have e1 : (i + 1) % l.reverse.length = 0 := by rw [hL, hlast, Nat.mod_self]
    have e2 : (l.length - 1 + 1) % l.length = 0 := by
      rw [show l.length - 1 + 1 = l.length by omega, Nat.mod_self]
    rw [Sym2.eq_iff]; right
    exact ⟨gidx _ _ (by rw [e2]; omega), gidx _ _ (by rw [e1]; omega)⟩
  · refine ⟨l.length - 2 - i, by omega, ?_⟩
    have e1 : (i + 1) % l.reverse.length = i + 1 := by rw [hL]; exact Nat.mod_eq_of_lt (by omega)
    have e2 : (l.length - 2 - i + 1) % l.length = l.length - 2 - i + 1 :=
      Nat.mod_eq_of_lt (by omega)
    rw [Sym2.eq_iff]; right
    exact ⟨gidx _ _ (by rw [e2]; omega), gidx _ _ (by rw [e1]; omega)⟩
theorem cycleEdges_reverse (l : List V) : cycleEdges l.reverse = cycleEdges l :=
  Finset.Subset.antisymm (cycleEdges_reverse_sub l) (by
    conv_lhs => rw [← List.reverse_reverse l]
    exact cycleEdges_reverse_sub _)
theorem mem_take_nodup {l : List V} (hnd : l.Nodup) (p : ℕ) (hp : p < l.length) (c : ℕ) :
    l[p] ∈ l.take c ↔ p < c := by
  rw [List.mem_take_iff_getElem]
  constructor
  · rintro ⟨j, hj, hjp⟩
    have hj' : j < l.length := by omega
    have := (hnd.getElem_inj_iff (hi := hj') (hj := hp)).1 hjp
    omega
  · intro h; exact ⟨p, by omega, rfl⟩
theorem no_tour_pf {n : ℕ} (G : SimpleGraph (Fin n)) (R : Finset (Fin n))
    (hR : Independent G R) (h : n < 2 * R.card) : ¬ ∃ H, IsTour G H := by
  rintro ⟨H, xs, hlen, hnd, hfin, rfl, hG⟩
  have hLn : xs.length = n := by
    have := List.toFinset_card_of_nodup hnd
    rw [hfin, Finset.card_univ, Fintype.card_fin] at this; omega
  have hl : 0 < xs.length := by omega
  let P : Finset (Fin xs.length) := Finset.univ.filter (fun i => xs[(i : ℕ)] ∈ R)
  let f : Fin xs.length → Fin xs.length := fun i => ⟨((i : ℕ) + 1) % xs.length, Nat.mod_lt _ hl⟩
  have hRP : R.card ≤ P.card := by
    have hsub : R ⊆ P.image (fun i : Fin xs.length => xs[(i : ℕ)]) := by
      intro v hv
      have : v ∈ xs := by rw [← List.mem_toFinset, hfin]; exact Finset.mem_univ _
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 this
      exact Finset.mem_image.2 ⟨⟨i, hi⟩, by simpa [P] using hv, rfl⟩
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  have hPc : P.card ≤ Pᶜ.card := by
    apply Finset.card_le_card_of_injOn f
    · intro i hi
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, P,
        Finset.coe_compl, Set.mem_compl_iff] at hi ⊢
      intro hfi
      have he := mem_cycleEdges_of_idx (l := xs) i i.2
      have hadj := hG _ he
      rw [SimpleGraph.mem_edgeSet] at hadj
      exact hR _ hi _ hfi hadj
    · intro i _ j _ hij
      simp only [f, Fin.mk.injEq] at hij
      rw [succ_mod _ _ i.2, succ_mod _ _ j.2] at hij
      ext; split_ifs at hij <;> omega
  have := Finset.card_compl P
  simp only [Fintype.card_fin] at this
  omega
section blocks
variable {m k : ℕ} (A : Assignment m k)
def AE (x y : Vertex m k) : Prop :=
  ∃ r, (x = .inr r ∧ y = .inl (A r)) ∨ (x = .inl (A r) ∧ y = .inr r)
theorem ae3 (x0 x1 x2 x3 : Vertex m k) (h1 : AE A x0 x1) (h2 : AE A x1 x2) (h3 : AE A x2 x3)
    (h02 : x0 ≠ x2) (h13 : x1 ≠ x3) : False := by
  rcases h1 with ⟨r1, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
  rcases h2 with ⟨r2, ⟨h, rfl⟩ | ⟨h, rfl⟩⟩ <;> simp at h
  · rcases h3 with ⟨r3, ⟨h', rfl⟩ | ⟨h', rfl⟩⟩ <;> simp at h'
    subst h'; exact h13 (by rw [h])
  · subst h; exact h02 rfl
theorem head_of_get0 {α : Type} (xs : List α) (h : 0 < xs.length) (x : α) (h0 : xs[0] = x) :
    xs.head? = some x := by
  cases xs with
  | nil => simp at h
  | cons a t => simp at h0 ⊢; exact h0
variable (s : Fin k) (xs : List (Vertex m k)) (hlen : 3 ≤ xs.length) (hnd : xs.Nodup)
  (hfin : xs.toFinset = Finset.univ) (h0 : xs[0]'(by omega) = .inr s)
  (h1 : xs[1]'(by omega) = .inl (A s)) (hA : ∀ r, s(Sum.inl (A r), Sum.inr r) ∈ cycleEdges xs)
include hlen hnd h0 h1 hA
theorem compat_of_not_bad (j : ℕ) (hj : j + 1 < xs.length)
    (hnb : ¬ AE A (xs[j]'(by omega)) (xs[j + 1]'hj)) :
    Compatible A (xs.take (j + 1)).toFinset := by
  intro r
  have hl : 0 < xs.length := by omega
  obtain ⟨i, hi, he⟩ := (mem_cycleEdges hl _).1 (hA r)
  simp only [List.mem_toFinset]
  rw [Sym2.eq_iff] at he
  by_cases hlast : i + 1 = xs.length
  · have e0 : xs[(i + 1) % xs.length]'(Nat.mod_lt _ hl) = xs[0] :=
      gidx _ _ (by rw [hlast, Nat.mod_self])
    rw [e0, h0] at he
    rcases he with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · cases hb
      have : xs[i] = xs[1] := by rw [← ha, h1]
      have := (hnd.getElem_inj_iff).1 this
      omega
    · cases ha
  · have e0 : xs[(i + 1) % xs.length]'(Nat.mod_lt _ hl) = xs[i + 1]'(by omega) :=
      gidx _ _ (Nat.mod_eq_of_lt (by omega))
    rw [e0] at he
    rcases he with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [ha, hb, mem_take_nodup hnd, mem_take_nodup hnd]
      by_cases hij : i = j
      · subst hij; exact absurd ⟨r, Or.inr ⟨ha.symm, hb.symm⟩⟩ hnb
      · omega
    · rw [ha, hb, mem_take_nodup hnd, mem_take_nodup hnd]
      by_cases hij : i = j
      · subst hij; exact absurd ⟨r, Or.inl ⟨hb.symm, ha.symm⟩⟩ hnb
      · omega
include hfin in
theorem compat_full : Compatible A (xs.take xs.length).toFinset := by
  rw [List.take_of_length_le (le_refl _), hfin]
  intro r; simp
include hfin in
theorem next_cut (c : ℕ) (hcL : c < xs.length) :
    ∃ c', c < c' ∧ c' ≤ c + 3 ∧ c' ≤ xs.length ∧ Compatible A (xs.take c').toFinset := by
  have full := compat_full A s xs hlen hnd hfin h0 h1 hA
  by_cases e1 : c + 1 = xs.length
  · exact ⟨xs.length, by omega, by omega, le_refl _, full⟩
  by_cases a1 : AE A (xs[c]) (xs[c + 1]'(by omega))
  swap
  · exact ⟨c + 1, by omega, by omega, by omega,
      compat_of_not_bad A s xs hlen hnd h0 h1 hA c (by omega) a1⟩
  by_cases e2 : c + 2 = xs.length
  · exact ⟨xs.length, by omega, by omega, le_refl _, full⟩
  by_cases a2 : AE A (xs[c + 1]'(by omega)) (xs[c + 2]'(by omega))
  swap
  · exact ⟨c + 2, by omega, by omega, by omega,
      compat_of_not_bad A s xs hlen hnd h0 h1 hA (c + 1) (by omega) a2⟩
  by_cases e3 : c + 3 = xs.length
  · exact ⟨xs.length, by omega, by omega, le_refl _, full⟩
  by_cases a3 : AE A (xs[c + 2]'(by omega)) (xs[c + 3]'(by omega))
  swap
  · exact ⟨c + 3, by omega, by omega, by omega,
      compat_of_not_bad A s xs hlen hnd h0 h1 hA (c + 2) (by omega) a3⟩
  exfalso
  refine ae3 A _ _ _ _ a1 a2 a3 ?_ ?_
  · intro h; have := (hnd.getElem_inj_iff).1 h; omega
  · intro h; have := (hnd.getElem_inj_iff).1 h; omega
include hfin in
theorem build (c : ℕ) (hc : c ≤ xs.length) :
    ∃ bl : List ℕ, (∀ b ∈ bl, 1 ≤ b ∧ b ≤ 3) ∧ c + bl.sum = xs.length ∧
      ∀ j, 1 ≤ j → j ≤ bl.length → Compatible A (xs.take (c + (bl.take j).sum)).toFinset := by
  induction hd : xs.length - c using Nat.strong_induction_on generalizing c with
  | _ D ih =>
    by_cases hcL : c = xs.length
    · exact ⟨[], by simp, by simp [hcL], fun j hj hj' => by simp at hj'; omega⟩
    obtain ⟨c', hc1, hc2, hc3, hcomp⟩ := next_cut A s xs hlen hnd hfin h0 h1 hA c (by omega)
    obtain ⟨bl, hb1, hb2, hb3⟩ := ih (xs.length - c') (by omega) c' hc3 rfl
    refine ⟨(c' - c) :: bl, ?_, ?_, ?_⟩
    · intro b hb
      rcases List.mem_cons.1 hb with rfl | hb
      · omega
      · exact hb1 b hb
    · simp; omega
    · intro j hj hj'
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      rw [List.take_succ_cons, List.sum_cons]
      rcases Nat.eq_zero_or_pos j' with rfl | hj0
      · simp; rwa [show c + (c' - c) = c' by omega]
      · rw [show c + (c' - c + (List.take j' bl).sum) = c' + (List.take j' bl).sum by omega]
        exact hb3 j' hj0 (by simpa using hj')
end blocks
theorem block_chain_pf_aux {m k : ℕ} (G : SimpleGraph (Vertex m k))
    (H : Finset (Sym2 (Vertex m k))) (hH : IsTour G H)
    (A : Assignment m k) (hA : ∀ r, s(Sum.inl (A r), Sum.inr r) ∈ H) (s : Fin k) :
    ∃ xs : List (Vertex m k), cycleEdges xs = H ∧ 3 ≤ xs.length ∧ xs.Nodup ∧
      xs.toFinset = Finset.univ ∧ xs.head? = some (.inr s) ∧
      ∃ bl : List ℕ, (∀ b ∈ bl, 1 ≤ b ∧ b ≤ 3) ∧ 1 + bl.sum = xs.length ∧
        ∀ j, 1 ≤ j → j ≤ bl.length → Compatible A (xs.take (1 + (bl.take j).sum)).toFinset := by
  obtain ⟨ys, hlen, hnd, hfin, rfl, -⟩ := hH
  have fin : ∀ xs : List (Vertex m k), cycleEdges xs = cycleEdges ys → ∀ (hl : xs.length = ys.length),
      xs.Nodup → xs.toFinset = Finset.univ → ∀ (h0 : xs[0]'(by omega) = .inr s)
      (h1 : xs[1]'(by omega) = .inl (A s)),
      ∃ xs : List (Vertex m k), cycleEdges xs = cycleEdges ys ∧ 3 ≤ xs.length ∧ xs.Nodup ∧
      xs.toFinset = Finset.univ ∧ xs.head? = some (.inr s) ∧
      ∃ bl : List ℕ, (∀ b ∈ bl, 1 ≤ b ∧ b ≤ 3) ∧ 1 + bl.sum = xs.length ∧
        ∀ j, 1 ≤ j → j ≤ bl.length → Compatible A (xs.take (1 + (bl.take j).sum)).toFinset :=
      fun xs hc hl hn hf h0 h1 => by
    have hA' : ∀ r, s(Sum.inl (A r), Sum.inr r) ∈ cycleEdges xs := fun r => hc ▸ hA r
    obtain ⟨bl, hb⟩ := build A s xs (by omega) hn hf h0 h1 hA' 1 (by omega)
    exact ⟨xs, hc, by omega, hn, hf, head_of_get0 xs (by omega) _ h0, bl, hb⟩
  have hmem : (Sum.inr s : Vertex m k) ∈ ys := by
    rw [← List.mem_toFinset, hfin]; exact Finset.mem_univ _
  obtain ⟨i0, hi0, hys⟩ := List.mem_iff_getElem.1 hmem
  have z0 : (ys.rotate i0)[0]'(by simp; omega) = .inr s := by
    rw [List.getElem_rotate]; rw [← hys]; exact gidx _ _ (by simp [Nat.mod_eq_of_lt hi0])
  set zs := ys.rotate i0 with hzs
  have zl : zs.length = ys.length := List.length_rotate _ _
  have zc : cycleEdges zs = cycleEdges ys := cycleEdges_rotate _ _
  have zn : zs.Nodup := List.nodup_rotate.2 hnd
  have zf : zs.toFinset = Finset.univ := by
    rw [List.toFinset_eq_of_perm _ _ (List.rotate_perm _ _), hfin]
  have hl : 0 < zs.length := by omega
  have hpos : ∀ p (hp : p < zs.length), zs[p] = .inr s → p = 0 := fun p hp h =>
    (zn.getElem_inj_iff).1 (h.trans z0.symm)
  obtain ⟨i, hi, he⟩ := (mem_cycleEdges hl _).1 (zc ▸ hA s)
  rw [Sym2.eq_iff] at he
  have key : zs[1]'(by omega) = .inl (A s) ∨ zs[zs.length - 1]'(by omega) = .inl (A s) := by
    by_cases hlast : i + 1 = zs.length
    · have e0 : zs[(i + 1) % zs.length]'(Nat.mod_lt _ hl) = zs[0] :=
        gidx _ _ (by rw [hlast, Nat.mod_self])
      rw [e0] at he
      rcases he with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · right; rw [ha]; exact gidx _ _ (by omega)
      · have := hpos i hi hb.symm; omega
    · have e0 : zs[(i + 1) % zs.length]'(Nat.mod_lt _ hl) = zs[i + 1]'(by omega) :=
        gidx _ _ (Nat.mod_eq_of_lt (by omega))
      rw [e0] at he
      rcases he with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have := hpos (i + 1) (by omega) hb.symm; omega
      · have := hpos i hi hb.symm; subst this; left; rw [ha]
  rcases key with k1 | k1
  · exact fin zs zc zl zn zf z0 k1
  · have u0 : (zs.reverse.rotate (zs.length - 1))[0]'(by simp; omega) = .inr s := by
      rw [List.getElem_rotate, List.getElem_reverse, ← z0]
      exact gidx _ _ (by simp)
    have u1 : (zs.reverse.rotate (zs.length - 1))[1]'(by simp; omega) = .inl (A s) := by
      rw [List.getElem_rotate, List.getElem_reverse, ← k1]
      exact gidx _ _ (by
        simp; rw [show 1 + (zs.length - 1) = zs.length by omega, Nat.mod_self]; omega)
    set us := zs.reverse.rotate (zs.length - 1) with hus
    have ul : us.length = ys.length := by simp [hus, zl]
    have uc : cycleEdges us = cycleEdges ys := by
      rw [hus, cycleEdges_rotate, cycleEdges_reverse, zc]
    have un : us.Nodup := List.nodup_rotate.2 (List.nodup_reverse.2 zn)
    have uf : us.toFinset = Finset.univ := by
      rw [List.toFinset_eq_of_perm _ _ (List.rotate_perm _ _), List.toFinset_reverse, zf]
    exact fin us uc ul un uf u0 u1
end E
theorem block_chain_pf {m k : ℕ} (G : SimpleGraph (Vertex m k))
    (_hR : ∀ r s, ¬ G.Adj (.inr r) (.inr s))
    (H : Finset (Sym2 (Vertex m k))) (hH : IsTour G H) (A : Assignment m k)
    (hA : ∀ r, s(Sum.inl (A r), Sum.inr r) ∈ H) (_hbal : ∀ l, load A l ≤ 2) (s : Fin k) :
    ∃ xs : List (Vertex m k), cycleEdges xs = H ∧ 3 ≤ xs.length ∧ xs.Nodup ∧
      xs.toFinset = Finset.univ ∧ xs.head? = some (.inr s) ∧
      ∃ bl : List ℕ, (∀ b ∈ bl, 1 ≤ b ∧ b ≤ 3) ∧ 1 + bl.sum = xs.length ∧
        ∀ j, 1 ≤ j → j ≤ bl.length → Compatible A (xs.take (1 + (bl.take j).sum)).toFinset :=
  E.block_chain_pf_aux G H hH A hA s
theorem no_tour_of_large_indep_pf {n : ℕ} (G : SimpleGraph (Fin n)) (R : Finset (Fin n))
    (hR : Independent G R) (h : n < 2 * R.card) : ¬ ∃ H, IsTour G H :=
  E.no_tour_pf G R hR h
end PTSP

end
section

end
section
namespace PTSP.C
open ProportionalTSP.Exact
open scoped Classical
noncomputable section
theorem lexLE_total (x y : SymbolicCost) : lexLE x y ∨ lexLE y x := by
  unfold lexLE
  rcases lt_trichotomy x.1 y.1 with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases lt_trichotomy x.2.1 y.2.1 with h2 | h2 | h2
    · exact Or.inl (Or.inr ⟨h, Or.inl h2⟩)
    · rcases le_total x.2.2 y.2.2 with h3 | h3
      · exact Or.inl (Or.inr ⟨h, Or.inr ⟨h2, h3⟩⟩)
      · exact Or.inr (Or.inr ⟨h.symm, Or.inr ⟨h2.symm, h3⟩⟩)
    · exact Or.inr (Or.inr ⟨h.symm, Or.inl h2⟩)
  · exact Or.inr (Or.inl h)
theorem lexLE_antisymm {x y : SymbolicCost} (h1 : lexLE x y) (h2 : lexLE y x) : x = y := by
  unfold lexLE at h1 h2
  obtain ⟨a, b, c⟩ := x
  obtain ⟨a', b', c'⟩ := y
  simp only at h1 h2
  rcases h1 with h | ⟨rfl, h | ⟨rfl, h⟩⟩
  · rcases h2 with h' | ⟨h', _⟩ <;> omega
  · rcases h2 with h' | ⟨_, h' | ⟨h', _⟩⟩
    · omega
    · linarith
    · linarith
  · rcases h2 with h' | ⟨_, h' | ⟨_, h'⟩⟩
    · omega
    · linarith
    · have : c = c' := le_antisymm h h'
      subst this; rfl
theorem lexLE_iff_sub (x y : SymbolicCost) : lexLE x y ↔ lexLE 0 (y - x) := by
  unfold lexLE
  simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_zero, Prod.snd_zero]
  constructor
  · rintro (h | ⟨h, h' | ⟨h', h''⟩⟩)
    · left; linarith
    · right; refine ⟨by linarith, Or.inl (by linarith)⟩
    · right; refine ⟨by linarith, Or.inr ⟨by linarith, by linarith⟩⟩
  · rintro (h | ⟨h, h' | ⟨h', h''⟩⟩)
    · left; linarith
    · right; refine ⟨by linarith, Or.inl (by linarith)⟩
    · right; refine ⟨by linarith, Or.inr ⟨by linarith, by linarith⟩⟩
theorem argminList_fold {X K : Type} (le : K → K → Prop) [DecidableRel le]
    (htot : ∀ a b, le a b ∨ le b a) (htrans : ∀ a b c, le a b → le b c → le a c)
    (cost : X → K) : ∀ (xs ys : List X) (best : Option X),
    (best = none → ys = []) →
    (∀ y, best = some y → y ∈ ys ∧ ∀ x ∈ ys, le (cost y) (cost x)) →
    let r := xs.foldl (fun best x => match best with
      | none => some x
      | some y => if le (cost y) (cost x) then some y else some x) best
    (r = none → ys ++ xs = []) ∧ ∀ y, r = some y → y ∈ ys ++ xs ∧ ∀ x ∈ ys ++ xs, le (cost y) (cost x)
  | [], ys, best, h1, h2 => by simpa using ⟨h1, h2⟩
  | x :: xs, ys, best, h1, h2 => by
    simp only [List.foldl_cons]
    have key := argminList_fold le htot htrans cost xs (ys ++ [x])
    have e : ys ++ x :: xs = ys ++ [x] ++ xs := by simp
    rw [e]
    apply key
    · intro h; cases best <;> simp at h
      split_ifs at h
    · intro y hy
      cases best with
      | none =>
        have hyx : y = x := by simpa using hy.symm
        subst hyx
        rw [h1 rfl]; simp
        rcases htot (cost y) (cost y) with h | h <;> exact h
      | some b =>
        obtain ⟨hb1, hb2⟩ := h2 b rfl
        simp only at hy
        split_ifs at hy with hle
        · have hyx : y = b := by simpa using hy.symm
          subst hyx
          refine ⟨by simp [hb1], ?_⟩
          intro z hz
          simp at hz
          rcases hz with hz | rfl
          · exact hb2 z hz
          · exact hle
        · have hyx : y = x := by simpa using hy.symm
          subst hyx
          have hxb : le (cost y) (cost b) := (htot (cost b) (cost y)).resolve_left hle
          refine ⟨by simp, ?_⟩
          intro z hz
          simp at hz
          rcases hz with hz | rfl
          · exact htrans _ _ _ hxb (hb2 z hz)
          · rcases htot (cost z) (cost z) with h | h <;> exact h
theorem argminList_spec {X K : Type} (le : K → K → Prop) [DecidableRel le]
    (htot : ∀ a b, le a b ∨ le b a) (htrans : ∀ a b c, le a b → le b c → le a c)
    (cost : X → K) (xs : List X) (hne : xs ≠ []) :
    ∃ y, argminList le cost xs = some y ∧ y ∈ xs ∧ ∀ x ∈ xs, le (cost y) (cost x) := by
  have := argminList_fold le htot htrans cost xs [] none (fun _ => rfl) (by simp)
  simp only [List.nil_append] at this
  unfold argminList
  cases h : xs.foldl _ none with
  | none => exact absurd (this.1 h) hne
  | some y => exact ⟨y, rfl, this.2 y h⟩
theorem argminList_congr {X K K' : Type} (le : K → K → Prop) [DecidableRel le]
    (le' : K' → K' → Prop) [DecidableRel le'] (c : X → K) (c' : X → K')
    (h : ∀ a b, le (c a) (c b) ↔ le' (c' a) (c' b)) (xs : List X) :
    argminList le c xs = argminList le' c' xs := by
  unfold argminList
  congr 1
  funext best x
  cases best with
  | none => rfl
  | some y =>
    by_cases hh : le (c y) (c x)
    · simp [hh, (h y x).mp hh]
    · have : ¬ le' (c' y) (c' x) := fun h' => hh ((h y x).mpr h')
      simp [hh, this]
theorem sum_two_pow_inj (s t : Finset ℕ) (h : ∑ i ∈ s, (2 : ℤ) ^ i = ∑ i ∈ t, (2 : ℤ) ^ i) :
    s = t := by
  apply Finset.geomSum_injective (n := 2) le_rfl
  have : ((∑ i ∈ s, 2 ^ i : ℕ) : ℤ) = ((∑ i ∈ t, 2 ^ i : ℕ) : ℤ) := by push_cast; exact h
  exact_mod_cast this
def g (m k : ℕ) (l : Fin m) (r : Fin k) : ℕ := l * (m + k) + (m + r)
theorem g_inj {m k : ℕ} {l l' : Fin m} {r r' : Fin k} (h : g m k l r = g m k l' r') :
    l = l' ∧ r = r' := by
  unfold g at h
  have hr : (m + (r : ℕ)) < m + k := by omega
  have hr' : (m + (r' : ℕ)) < m + k := by omega
  have e1 : (l * (m + k) + (m + r)) / (m + k) = l := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hr, zero_add]
  have e2 : (l' * (m + k) + (m + r')) / (m + k) = l' := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hr', zero_add]
  have e3 : (l * (m + k) + (m + r)) % (m + k) = m + r := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
  have e4 : (l' * (m + k) + (m + r')) % (m + k) = m + r' := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr']
  rw [h] at e1 e3
  exact ⟨Fin.ext (e1.symm.trans e2), Fin.ext (by omega)⟩
theorem edgeId_cross {m k : ℕ} (l : Fin m) (r : Fin k) :
    edgeId (s(Sum.inl l, Sum.inr r) : Sym2 (Vertex m k)) = g m k l r := by
  simp only [edgeId, Sym2.lift_mk, vertexIndex, g]
  rw [min_eq_left (by omega), max_eq_right (by omega)]
theorem third_sym {m k : ℕ} (G : SimpleGraph (Vertex m k)) (w : Sym2 (Vertex m k) → ℝ)
    (e : Sym2 (Vertex m k)) : (symbolicCosts G w e).2.2 = (2 : ℤ) ^ edgeId e := by
  unfold symbolicCosts; split_ifs <;> rfl
theorem third_cost {m k : ℕ} (G : SimpleGraph (Vertex m k)) (w : Sym2 (Vertex m k) → ℝ)
    (A : Assignment m k) :
    (assignmentCost (cross (symbolicCosts G w)) A).2.2 =
      ∑ i ∈ Finset.univ.image (fun r => g m k (A r) r), (2 : ℤ) ^ i := by
  unfold assignmentCost
  rw [Prod.snd_sum, Prod.snd_sum, Finset.sum_image]
  · apply Finset.sum_congr rfl; intro r _
    simp only [cross, third_sym, edgeId_cross]
  · intro r _ r' _ h; exact (g_inj h).2
theorem assign_eq_of_third {m k : ℕ} (G : SimpleGraph (Vertex m k)) (w : Sym2 (Vertex m k) → ℝ)
    (A B : Assignment m k)
    (h : (assignmentCost (cross (symbolicCosts G w)) A).2.2 =
      (assignmentCost (cross (symbolicCosts G w)) B).2.2) : A = B := by
  rw [third_cost, third_cost] at h
  have hs := sum_two_pow_inj _ _ h
  funext r
  have : g m k (A r) r ∈ Finset.univ.image (fun r => g m k (B r) r) := by
    rw [← hs]; exact Finset.mem_image_of_mem _ (Finset.mem_univ r)
  obtain ⟨r', _, hr'⟩ := Finset.mem_image.mp this
  obtain ⟨h1, h2⟩ := g_inj hr'
  subst h2; exact h1.symm
theorem mem_assignmentList {m k : ℕ} (A : Assignment m k) : A ∈ assignmentList m k := by
  unfold assignmentList
  rw [(List.mergeSort_perm _ _).mem_iff]
  exact Finset.mem_toList.mpr (Finset.mem_univ _)
end
end PTSP.C
namespace PTSP
open ProportionalTSP.Exact
open scoped Classical
theorem canonBy_eq_of_lexmin_pf {m k : ℕ} [NeZero m] (G : SimpleGraph (Vertex m k))
    (w : Sym2 (Vertex m k) → ℝ) (d : Load m) (A : Assignment m k) (hA : load A = d)
    (hmin : ∀ B : Assignment m k, load B = d →
      lexLE (assignmentCost (cross (symbolicCosts G w)) A)
            (assignmentCost (cross (symbolicCosts G w)) B)) :
    A = canonicalBy lexLE (cross (symbolicCosts G w)) d := by
  set xs := (assignmentList m k).filter (fun B => decide (load B = d)) with hxs
  have hAx : A ∈ xs := by
    rw [hxs, List.mem_filter]; exact ⟨C.mem_assignmentList A, by simp [hA]⟩
  obtain ⟨y, hy, hyx, hymin⟩ := C.argminList_spec lexLE C.lexLE_total
    (fun a b c h1 h2 => by
      rw [C.lexLE_iff_sub] at h1 h2 ⊢
      unfold lexLE at h1 h2 ⊢
      simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_zero, Prod.snd_zero] at h1 h2 ⊢
      rcases h1 with h1 | ⟨h1, h1' | ⟨h1', h1''⟩⟩ <;>
        rcases h2 with h2 | ⟨h2, h2' | ⟨h2', h2''⟩⟩
      all_goals first
        | (left; linarith)
        | (right; exact ⟨by linarith, Or.inl (by linarith)⟩)
        | (right; exact ⟨by linarith, Or.inr ⟨by linarith, by linarith⟩⟩))
    (assignmentCost (cross (symbolicCosts G w))) xs (List.ne_nil_of_mem hAx)
  have hyd : load y = d := by
    rw [hxs, List.mem_filter] at hyx; simpa using hyx.2
  have hc : canonicalBy lexLE (cross (symbolicCosts G w)) d = y := by
    unfold canonicalBy; rw [← hxs, hy]; rfl
  rw [hc]
  apply C.assign_eq_of_third G w
  rw [C.lexLE_antisymm (hmin y hyd) (hymin A hAx)]
end PTSP

end
section
namespace PTSP.C
open ProportionalTSP.Exact
open scoped Classical
noncomputable section
def rh (ε : ℝ) : SymbolicCost →+ ℝ where
  toFun := realize ε
  map_zero' := by simp [realize]
  map_add' := by
    intro x y
    simp only [realize, Prod.fst_add, Prod.snd_add]
    push_cast; ring
theorem rh_apply (ε : ℝ) (x : SymbolicCost) : rh ε x = realize ε x := rfl
theorem realize_mk (ε : ℝ) (a : ℤ) (b : ℝ) (c : ℤ) :
    realize ε (a, b, c) = (a : ℝ) + ε * b + ε ^ 2 * (c : ℝ) := rfl
theorem small_pert (b c ε : ℝ) (hε : 0 < ε) (hle : ε ≤ 1 / (1 + |b| + |c|)) :
    |ε * b + ε ^ 2 * c| < 1 := by
  have hpos : 0 < 1 + |b| + |c| := by positivity
  have h1 : ε * (1 + |b| + |c|) ≤ 1 := by rwa [le_div_iff₀ hpos] at hle
  have hb := abs_nonneg b
  have hc := abs_nonneg c
  have hε1 : ε ≤ 1 := by nlinarith
  have hsq : ε ^ 2 ≤ ε := by nlinarith
  calc |ε * b + ε ^ 2 * c| ≤ |ε * b| + |ε ^ 2 * c| := abs_add_le _ _
    _ = ε * |b| + ε ^ 2 * |c| := by
        rw [abs_mul, abs_mul, abs_of_pos hε, abs_of_nonneg (sq_nonneg ε)]
    _ ≤ ε * |b| + ε * |c| := by nlinarith
    _ < 1 := by nlinarith
theorem sign_eps (x : SymbolicCost) : ∃ e > 0, ∀ ε, 0 < ε → ε ≤ e →
    (lexLE 0 x ↔ 0 ≤ realize ε x) ∧ (x ≠ 0 → realize ε x ≠ 0) := by
  obtain ⟨a, b, c⟩ := x
  simp only [lexLE, Prod.fst_zero, Prod.snd_zero, realize_mk]
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · refine ⟨1 / (1 + |b| + |(c:ℝ)|), by positivity, fun ε hε hle => ?_⟩
    have hs := small_pert b c ε hε hle
    have ha' : (a : ℝ) ≤ -1 := by exact_mod_cast (show a ≤ -1 by omega)
    have hneg : (a : ℝ) + ε * b + ε ^ 2 * c < 0 := by
      have := (abs_lt.mp hs).2; linarith
    refine ⟨⟨fun h => ?_, fun h => absurd h (not_le.mpr hneg)⟩, fun _ => hneg.ne⟩
    rcases h with h | ⟨h, _⟩ <;> omega
  · rcases lt_trichotomy b 0 with hb | rfl | hb
    · refine ⟨|b| / (1 + |(c:ℝ)|), div_pos (abs_pos.mpr hb.ne) (by positivity), fun ε hε hle => ?_⟩
      have hpos : (0:ℝ) < 1 + |(c:ℝ)| := by positivity
      have h1 : ε * (1 + |(c:ℝ)|) ≤ |b| := by rwa [le_div_iff₀ hpos] at hle
      have hab : |b| = -b := abs_of_neg hb
      have hc1 : -(ε * |(c:ℝ)|) ≤ ε * c := by
        have := neg_abs_le (c:ℝ); nlinarith
      have hc2 : ε * c ≤ ε * |(c:ℝ)| := by have := le_abs_self (c:ℝ); nlinarith
      have hin : b + ε * c < 0 := by nlinarith
      have hneg : ((0 : ℤ) : ℝ) + ε * b + ε ^ 2 * c < 0 := by
        have : ((0 : ℤ) : ℝ) + ε * b + ε ^ 2 * c = ε * (b + ε * c) := by push_cast; ring
        rw [this]; exact mul_neg_of_pos_of_neg hε hin
      refine ⟨⟨fun h => ?_, fun h => absurd h (not_le.mpr hneg)⟩, fun _ => hneg.ne⟩
      rcases h with h | ⟨_, h | ⟨h, _⟩⟩
      · exact absurd h (lt_irrefl _)
      · linarith
      · linarith
    · refine ⟨1, one_pos, fun ε hε _ => ?_⟩
      have e : ((0 : ℤ) : ℝ) + ε * 0 + ε ^ 2 * (c : ℝ) = ε ^ 2 * c := by push_cast; ring
      rw [e]
      have hε2 : 0 < ε ^ 2 := by positivity
      refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun hne => ?_⟩
      · rcases h with h | ⟨_, h | ⟨_, h⟩⟩
        · exact absurd h (lt_irrefl _)
        · exact absurd h (lt_irrefl _)
        · have : (0 : ℝ) ≤ c := by exact_mod_cast h
          positivity
      · have : (0 : ℝ) ≤ c := by
          by_contra hc; push Not at hc; nlinarith
        exact Or.inr ⟨rfl, Or.inr ⟨rfl, by exact_mod_cast this⟩⟩
      · have hc : c ≠ 0 := by intro hc; exact hne (by subst hc; rfl)
        have : (c : ℝ) ≠ 0 := by exact_mod_cast hc
        exact mul_ne_zero hε2.ne' this
    · refine ⟨|b| / (1 + |(c:ℝ)|), div_pos (abs_pos.mpr hb.ne') (by positivity), fun ε hε hle => ?_⟩
      have hpos : (0:ℝ) < 1 + |(c:ℝ)| := by positivity
      have h1 : ε * (1 + |(c:ℝ)|) ≤ |b| := by rwa [le_div_iff₀ hpos] at hle
      have hab : |b| = b := abs_of_pos hb
      have hc1 : -(ε * |(c:ℝ)|) ≤ ε * c := by
        have := neg_abs_le (c:ℝ); nlinarith
      have hin : 0 < b + ε * c := by nlinarith
      have hposr : 0 < ((0 : ℤ) : ℝ) + ε * b + ε ^ 2 * c := by
        have : ((0 : ℤ) : ℝ) + ε * b + ε ^ 2 * c = ε * (b + ε * c) := by push_cast; ring
        rw [this]; exact mul_pos hε hin
      exact ⟨⟨fun _ => hposr.le, fun _ => Or.inr ⟨rfl, Or.inl hb⟩⟩, fun _ => hposr.ne'⟩
  · refine ⟨1 / (1 + |b| + |(c:ℝ)|), by positivity, fun ε hε hle => ?_⟩
    have hs := small_pert b c ε hε hle
    have ha' : (1 : ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
    have hposr : 0 < (a : ℝ) + ε * b + ε ^ 2 * c := by
      have := (abs_lt.mp hs).1; linarith
    exact ⟨⟨fun _ => hposr.le, fun _ => Or.inl ha⟩, fun _ => hposr.ne'⟩
theorem finite_eps {α : Type} (S : Finset α) (P : α → ℝ → Prop)
    (h : ∀ x ∈ S, ∃ e > 0, ∀ ε, 0 < ε → ε ≤ e → P x ε) :
    ∃ e > 0, ∀ x ∈ S, ∀ ε, 0 < ε → ε ≤ e → P x ε := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a S ha ih =>
    obtain ⟨e1, he1, h1⟩ := h a (Finset.mem_insert_self _ _)
    obtain ⟨e2, he2, h2⟩ := ih (fun x hx => h x (Finset.mem_insert_of_mem hx))
    refine ⟨min e1 e2, lt_min he1 he2, ?_⟩
    intro x hx ε hε hle
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact h1 ε hε (hle.trans (min_le_left _ _))
    · exact h2 x hx ε hε (hle.trans (min_le_right _ _))
def altSym {m k : ℕ} (sw : Sym2 (Vertex m k) → SymbolicCost) (t : ℕ)
    (ls : Fin t → Fin m) (rs : Fin t → Fin k) : SymbolicCost :=
  ∑ i : Fin t, (cross sw (ls i) (rs i) - cross sw (ls (finRotate t i)) (rs i))
theorem finRotate_ne (t : ℕ) (ht : 2 ≤ t) (i : Fin t) : finRotate t i ≠ i := by
  obtain ⟨n, rfl⟩ : ∃ n, t = n + 2 := ⟨t - 2, by omega⟩
  rw [finRotate_succ_apply]
  intro h
  have h' := congrArg Fin.val h
  rw [Fin.val_add] at h'
  have h1 : ((1 : Fin (n + 2)) : ℕ) = 1 := by simp
  rw [h1] at h'
  by_cases hi : (i : ℕ) + 1 < n + 2
  · rw [Nat.mod_eq_of_lt hi] at h'; omega
  · have : (i : ℕ) + 1 = n + 2 := by omega
    rw [this, Nat.mod_self] at h'; omega
theorem altSym_ne_zero {m k : ℕ} (G : SimpleGraph (Vertex m k)) (w : Sym2 (Vertex m k) → ℝ)
    (t : ℕ) (ht : 2 ≤ t) (ls : Fin t → Fin m) (rs : Fin t → Fin k)
    (hls : Function.Injective ls) (hrs : Function.Injective rs) :
    altSym (symbolicCosts G w) t ls rs ≠ 0 := by
  intro h0
  have h3 := congrArg (fun x => x.2.2) h0
  simp only [altSym, Prod.snd_sum, Prod.snd_sub, Prod.snd_zero] at h3
  rw [Finset.sum_sub_distrib] at h3
  simp only [cross, third_sym, edgeId_cross] at h3
  have hP : ∑ i : Fin t, (2 : ℤ) ^ (g m k (ls i) (rs i)) =
      ∑ e ∈ Finset.univ.image (fun i => g m k (ls i) (rs i)), (2 : ℤ) ^ e := by
    rw [Finset.sum_image]; intro i _ j _ h; exact hrs (g_inj h).2
  have hN : ∑ i : Fin t, (2 : ℤ) ^ (g m k (ls (finRotate t i)) (rs i)) =
      ∑ e ∈ Finset.univ.image (fun i => g m k (ls (finRotate t i)) (rs i)), (2 : ℤ) ^ e := by
    rw [Finset.sum_image]; intro i _ j _ h; exact hrs (g_inj h).2
  have hs := sum_two_pow_inj (Finset.univ.image fun i => g m k (ls i) (rs i))
    (Finset.univ.image fun i => g m k (ls (finRotate t i)) (rs i)) (by rw [← hP, ← hN]; linarith)
  have i0 : Fin t := ⟨0, by omega⟩
  have hm : g m k (ls i0) (rs i0) ∈ Finset.univ.image
      (fun i => g m k (ls (finRotate t i)) (rs i)) := by
    rw [← hs]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hm
  obtain ⟨h1, h2⟩ := g_inj hj
  have hji : j = i0 := hrs h2
  subst hji
  exact finRotate_ne t ht j (hls h1)
end
end PTSP.C
namespace PTSP
open ProportionalTSP.Exact
open scoped Classical
theorem C.core {m k : ℕ} (G : SimpleGraph (Vertex m k)) (w : Sym2 (Vertex m k) → ℝ) :
    ∃ ε : ℝ, 0 < ε ∧
      Generic (cross (fun e => realize ε (symbolicCosts G w e))) ∧
      (∀ A B : Assignment m k,
        assignmentCost (cross (fun e => realize ε (symbolicCosts G w e))) A ≤
          assignmentCost (cross (fun e => realize ε (symbolicCosts G w e))) B ↔
        lexLE (assignmentCost (cross (symbolicCosts G w)) A)
          (assignmentCost (cross (symbolicCosts G w)) B)) ∧
      (∀ H : Finset (Sym2 (Vertex m k)),
        OptimalTour (completedGraph G) (fun e => realize ε (symbolicCosts G w e)) H ↔
          SymbolicOptimal (completedGraph G) (symbolicCosts G w) H) := by
  classical
  set sw := symbolicCosts G w with hsw
  let S1 : Finset SymbolicCost :=
    (Finset.univ : Finset (Assignment m k × Assignment m k)).image
      (fun p => assignmentCost (cross sw) p.2 - assignmentCost (cross sw) p.1)
  let S2 : Finset SymbolicCost :=
    (Finset.univ : Finset (Finset (Sym2 (Vertex m k)) × Finset (Sym2 (Vertex m k)))).image
      (fun p => tourCost sw p.2 - tourCost sw p.1)
  let S3 : Finset SymbolicCost := (Finset.range (k + 1)).biUnion (fun t =>
    (Finset.univ : Finset ((Fin t → Fin m) × (Fin t → Fin k))).image
      (fun p => C.altSym sw t p.1 p.2))
  obtain ⟨ε, hε, hP⟩ := C.finite_eps (S1 ∪ S2 ∪ S3)
    (fun x ε => (lexLE 0 x ↔ 0 ≤ realize ε x) ∧ (x ≠ 0 → realize ε x ≠ 0))
    (fun x _ => C.sign_eps x)
  have hP' := fun x hx => hP x hx ε hε le_rfl
  have hac : ∀ A : Assignment m k, assignmentCost (cross (fun e => realize ε (sw e))) A =
      realize ε (assignmentCost (cross sw) A) := by
    intro A; rw [← C.rh_apply]; unfold assignmentCost; rw [map_sum]; rfl
  have htc : ∀ H : Finset (Sym2 (Vertex m k)), tourCost (fun e => realize ε (sw e)) H =
      realize ε (tourCost sw H) := by
    intro H; rw [← C.rh_apply]; unfold tourCost; rw [map_sum]; rfl
  have hle : ∀ x y : SymbolicCost, x - y ∈ S1 ∪ S2 ∪ S3 →
      (realize ε y ≤ realize ε x ↔ lexLE y x) := by
    intro x y hxy
    rw [C.lexLE_iff_sub, (hP' _ hxy).1,
      show realize ε (x - y) = realize ε x - realize ε y from map_sub (C.rh ε) x y, sub_nonneg]
  refine ⟨ε, hε, ?_, ?_, ?_⟩
  · intro t ht ls rs hls hrs
    have hmem : C.altSym sw t ls rs ∈ S1 ∪ S2 ∪ S3 := by
      apply Finset.mem_union_right; rw [Finset.mem_biUnion]
      refine ⟨t, ?_, Finset.mem_image.mpr ⟨(ls, rs), Finset.mem_univ _, rfl⟩⟩
      have := Fintype.card_le_of_injective rs hrs
      simp only [Fintype.card_fin] at this
      exact Finset.mem_range.mpr (by omega)
    have hne := (hP' _ hmem).2 (C.altSym_ne_zero G w t ht ls rs hls hrs)
    convert hne using 1
    rw [← C.rh_apply, C.altSym, map_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [map_sub]; rfl
  · intro a b
    rw [hac, hac]
    apply hle
    apply Finset.mem_union_left; apply Finset.mem_union_left
    exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_univ _, rfl⟩
  · intro H
    unfold OptimalTour SymbolicOptimal
    apply and_congr_right; intro _
    apply forall_congr'; intro H'
    apply imp_congr_right; intro _
    rw [htc, htc]
    apply hle
    apply Finset.mem_union_left; apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨(H, H'), Finset.mem_univ _, rfl⟩
theorem realization_pf {m k : ℕ} [NeZero m] (hk : 1 ≤ k) (hkm : k ≤ m)
    (G : SimpleGraph (Vertex m k)) (hR : ∀ r s, ¬ G.Adj (.inr r) (.inr s))
    (w : Sym2 (Vertex m k) → ℝ) :
    ∃ ε : ℝ, 0 < ε ∧
      Generic (cross (fun e => realize ε (symbolicCosts G w e))) ∧
      (∀ d : Load m, ∑ l, d l = k →
        canonical (cross (fun e => realize ε (symbolicCosts G w e))) d =
          canonicalBy lexLE (cross (symbolicCosts G w)) d) ∧
      (∀ H : Finset (Sym2 (Vertex m k)),
        OptimalTour (completedGraph G) (fun e => realize ε (symbolicCosts G w e)) H ↔
          SymbolicOptimal (completedGraph G) (symbolicCosts G w) H) := by
  obtain ⟨ε, hε, hg, ha, ht⟩ := C.core G w
  refine ⟨ε, hε, hg, fun d _ => ?_, ht⟩
  unfold canonical canonicalBy
  rw [C.argminList_congr _ _ _ _ (fun a b => ha a b)]
end PTSP

end
section
namespace PTSP
open ProportionalTSP.Exact
open scoped Classical
theorem lemma_5_1_pf {m k : ℕ} (hkm : k ≤ m)
    (G : SimpleGraph (Vertex m k)) (hR : ∀ r s, ¬ G.Adj (.inr r) (.inr s))
    (w : Sym2 (Vertex m k) → ℝ) :
    ∃ ε : ℝ, 0 < ε ∧
      let sw := symbolicCosts G w
      let rw := fun e => realize ε (sw e)
      Generic (cross rw) ∧
      (∀ (d : Load m) (A : Assignment m k),
        MinimumAssignment (cross rw) d A ↔
          (load A = d ∧ ∀ B : Assignment m k, load B = d →
            lexLE (assignmentCost (cross sw) A) (assignmentCost (cross sw) B))) ∧
      (∀ [NeZero m] [NeZero k], ∀ d : Load m, feasible k d → balanced d →
        coloringForest (cross rw) d = coloringForestBy (canonicalBy lexLE (cross sw)) d) ∧
      (∀ H : Finset (Sym2 (Vertex m k)),
        OptimalTour (completedGraph G) rw H ↔ SymbolicOptimal (completedGraph G) sw H) := by
  obtain ⟨ε, hε, hg, ha, ht⟩ := C.core G w
  refine ⟨ε, hε, ?_⟩
  intro sw rw
  refine ⟨hg, ?_, ?_, ht⟩
  · intro d A
    unfold MinimumAssignment
    apply and_congr_right; intro _
    apply forall_congr'; intro B
    apply imp_congr_right; intro _
    exact ha A B
  · intro _ _ d _ _
    unfold coloringForest
    have : canonical (cross rw) = canonicalBy lexLE (cross sw) := by
      funext d'
      unfold canonical canonicalBy
      rw [C.argminList_congr _ _ _ _ (fun a b => ha a b)]
    rw [this]
end PTSP

end
section
namespace PTSP
namespace D
open ProportionalTSP.Exact
open scoped Classical
noncomputable section
def cnt2 {m : ℕ} (d : Fin m → ℕ) : ℕ := ((List.finRange m).filter (fun l => decide (1 < d l))).length
def B : (m : ℕ) → (Fin m → ℕ) → ℕ
  | 0, _ => 0
  | m + 1, d => if d 0 = 0 then B m (Fin.tail d) + 1 else 1 + cnt2 (Fin.tail d)
lemma fp_zero {m : ℕ} (d : Fin (m + 1) → ℕ) (h : 0 < d 0) : firstPositive d = 0 := by
  unfold firstPositive
  rw [List.finRange_succ, List.find?_cons]
  simp [h]
lemma fp_succ {m : ℕ} (d : Fin (m + 2) → ℕ) (h : d 0 = 0) (hx : ∃ l, 0 < d (Fin.succ l)) :
    firstPositive d = (firstPositive (Fin.tail d)).succ := by
  unfold firstPositive
  rw [List.finRange_succ (n := m + 1), List.find?_cons]
  simp only [h, lt_self_iff_false, decide_false, List.find?_map]
  obtain ⟨l, hl⟩ := hx
  have : ∃ q, (List.finRange (m + 1)).find? ((fun l => decide (0 < d l)) ∘ Fin.succ) = some q := by
    apply Option.isSome_iff_exists.1
    rw [List.find?_isSome]
    exact ⟨l, List.mem_finRange l, by simpa using hl⟩
  obtain ⟨q, hq⟩ := this
  rw [hq]
  have : (List.finRange (m + 1)).find? (fun l => decide (0 < Fin.tail d l)) = some q := by
    rw [← hq]; rfl
  rw [this]; rfl
lemma length_filter_cons_map {m : ℕ} (P : Fin (m + 1) → Bool) :
    ((List.finRange (m + 1)).filter P).length =
      (if P 0 then 1 else 0) + ((List.finRange m).filter (P ∘ Fin.succ)).length := by
  rw [List.finRange_succ, List.filter_cons, List.filter_map]
  split <;> simp [Nat.add_comm]
lemma rootList_len (m : ℕ) (d : Fin (m + 1) → ℕ) (hx : ∃ l, 0 < d l) :
    (rootList d).length = B (m + 1) d := by
  induction m with
  | zero =>
    have h0 : 0 < d 0 := by
      obtain ⟨l, hl⟩ := hx; rwa [Fin.fin_one_eq_zero l] at hl
    unfold rootList
    rw [length_filter_cons_map]
    simp [B, Nat.pos_iff_ne_zero.1 h0, inJ, fp_zero d h0, cnt2]
  | succ m ih =>
    unfold rootList
    rw [length_filter_cons_map]
    by_cases h0 : d 0 = 0
    · have hx' : ∃ l, 0 < d (Fin.succ l) := by
        obtain ⟨l, hl⟩ := hx
        refine Fin.cases (fun h => ?_) (fun i h => ⟨i, h⟩) l hl
        rw [h0] at h; exact absurd h (lt_irrefl 0)
      have hfp := fp_succ d h0 hx'
      have := ih (Fin.tail d) (by obtain ⟨l, hl⟩ := hx'; exact ⟨l, hl⟩)
      unfold rootList at this
      have hinj0 : ¬ inJ d 0 := by simp [inJ, hfp]
      have hcongr : ((List.finRange (m + 1)).filter
          ((fun l => decide ¬ inJ d l) ∘ Fin.succ)) =
          (List.finRange (m + 1)).filter (fun l => decide ¬ inJ (Fin.tail d) l) := by
        apply List.filter_congr
        intro l _
        simp [inJ, hfp, Fin.succ_lt_succ_iff, Fin.tail]
      have hB : B (m + 1 + 1) d = if d 0 = 0 then B (m + 1) (Fin.tail d) + 1
          else 1 + cnt2 (Fin.tail d) := rfl
      simp only [hinj0, decide_true, not_false_eq_true, if_true]
      rw [hcongr, this, hB, if_pos h0]
      ring
    · have h0' : 0 < d 0 := Nat.pos_of_ne_zero h0
      have hfp := fp_zero d h0'
      have hinj0 : ¬ inJ d 0 := by simp [inJ, hfp]
      have hcongr : ((List.finRange (m + 1)).filter
          ((fun l => decide ¬ inJ d l) ∘ Fin.succ)) =
          (List.finRange (m + 1)).filter (fun l => decide (1 < Fin.tail d l)) := by
        apply List.filter_congr
        intro l _
        simp [inJ, hfp, Fin.tail, Fin.succ_pos]
        exact decide_eq_decide.2 Iff.rfl
      have hB : B (m + 1 + 1) d = if d 0 = 0 then B (m + 1) (Fin.tail d) + 1
          else 1 + cnt2 (Fin.tail d) := rfl
      simp only [hinj0, decide_true, not_false_eq_true, if_true]
      rw [hcongr, hB, if_neg h0]
      rfl
lemma B_zero (m : ℕ) : B m (fun _ => 0) = m := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [B, if_true]; rw [show Fin.tail (fun _ : Fin (m+1) => (0:ℕ)) = fun _ => 0 from rfl, ih]
section sums
variable (y : ℝ)
def fT (m : ℕ) (e : Fin m → Fin 3) : ℝ := (2 : ℝ) ^ (B m (toLoad e)) * y ^ (∑ l, (e l : ℕ))
def fP (m : ℕ) (e : Fin m → Fin 3) : ℝ := (2 : ℝ) ^ (cnt2 (toLoad e)) * y ^ (∑ l, (e l : ℕ))
lemma sum_cons {m : ℕ} (F : (Fin (m + 1) → Fin 3) → ℝ) :
    ∑ e, F e = ∑ a : Fin 3, ∑ e' : Fin m → Fin 3, F (Fin.cons a e') := by
  rw [← (Fin.consEquiv (fun _ : Fin (m+1) => Fin 3)).sum_comp, Fintype.sum_prod_type]
  rfl
lemma cnt2_cons {m : ℕ} (a : Fin 3) (e' : Fin m → Fin 3) :
    cnt2 (toLoad (Fin.cons a e' : Fin (m + 1) → Fin 3)) =
      (if 1 < (a : ℕ) then 1 else 0) + cnt2 (toLoad e') := by
  unfold cnt2
  rw [length_filter_cons_map]
  simp only [toLoad, Fin.cons_zero, decide_eq_true_eq]
  congr 2
lemma tail_cons {m : ℕ} (a : Fin 3) (e' : Fin m → Fin 3) :
    Fin.tail (toLoad (Fin.cons a e' : Fin (m + 1) → Fin 3)) = toLoad e' := by
  funext i; simp [Fin.tail, toLoad]
lemma wsum_cons {m : ℕ} (a : Fin 3) (e' : Fin m → Fin 3) :
    ∑ l, ((Fin.cons a e' : Fin (m + 1) → Fin 3) l : ℕ) = (a : ℕ) + ∑ l, (e' l : ℕ) := by
  rw [Fin.sum_univ_succ]; simp
lemma fP_cons {m : ℕ} (a : Fin 3) (e' : Fin m → Fin 3) :
    fP y (m + 1) (Fin.cons a e') = (if 1 < (a : ℕ) then 2 else 1) * y ^ (a : ℕ) * fP y m e' := by
  simp only [fP, cnt2_cons, wsum_cons, pow_add]
  split <;> simp <;> ring
lemma fT_cons {m : ℕ} (a : Fin 3) (e' : Fin m → Fin 3) :
    fT y (m + 1) (Fin.cons a e') =
      if (a : ℕ) = 0 then 2 * fT y m e' else 2 * y ^ (a : ℕ) * fP y m e' := by
  have hB : B (m + 1) (toLoad (Fin.cons a e' : Fin (m + 1) → Fin 3)) =
      if (a : ℕ) = 0 then B m (toLoad e') + 1 else 1 + cnt2 (toLoad e') := by
    show (if toLoad (Fin.cons a e' : Fin (m + 1) → Fin 3) 0 = 0 then _ else _) = _
    rw [tail_cons]; rfl
  simp only [fT, fP, hB, wsum_cons]
  split <;> simp_all [pow_add, pow_succ] <;> ring
lemma fP_sum (m : ℕ) : ∑ e, fP y m e = (1 + y + 2 * y ^ 2) ^ m := by
  induction m with
  | zero => simp [fP, cnt2]
  | succ m ih =>
    rw [sum_cons, pow_succ, Fin.sum_univ_three]
    simp only [fP_cons, ← Finset.mul_sum, ih]
    norm_num
    ring
lemma fT_succ (m : ℕ) : ∑ e, fT y (m + 1) e =
    2 * ∑ e, fT y m e + 2 * (y + y ^ 2) * ∑ e, fP y m e := by
  rw [sum_cons, Fin.sum_univ_three]
  simp only [fT_cons, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num
  simp only [← Finset.mul_sum]
  ring
lemma fT_bound (m : ℕ) (hy : 1 / 2 ≤ y) :
    ∑ e, fT y m e ≤ 2 ^ m + 2 * m * (1 + y + 2 * y ^ 2) ^ m := by
  induction m with
  | zero => simp [fT, B]
  | succ m ih =>
    rw [fT_succ, fP_sum]
    set Q := 1 + y + 2 * y ^ 2 with hQdef
    have hQ2 : 2 ≤ Q := by rw [hQdef]; nlinarith
    have hQ0 : 0 ≤ Q := by linarith
    have hyQ : y + y ^ 2 ≤ Q := by rw [hQdef]; nlinarith
    have hp : 0 ≤ Q ^ m := pow_nonneg hQ0 m
    have h1 : (m : ℝ) * Q ^ m * (Q - 2) ≥ 0 := by
      apply mul_nonneg (mul_nonneg (by positivity) hp); linarith
    have h2 : (y + y ^ 2) * Q ^ m ≤ Q * Q ^ m := mul_le_mul_of_nonneg_right hyQ hp
    rw [show Q ^ (m + 1) = Q ^ m * Q from pow_succ Q m,
      show (2:ℝ) ^ (m + 1) = 2 ^ m * 2 from pow_succ 2 m]
    push_cast
    nlinarith
end sums
lemma famBound_le_aux {m k : ℕ} [NeZero m] (hk : 1 ≤ k) (y : ℝ) (hy : 1 / 2 ≤ y) :
    (famBound m k : ℝ) * y ^ k ≤ 2 * m * (1 + y + 2 * y ^ 2) ^ m := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by have := NeZero.pos m; omega⟩
  have hne : ∀ e ∈ balLoads (m' + 1) k, e ≠ 0 := by
    intro e he h0
    simp only [balLoads, Finset.mem_filter, h0] at he
    simp at he; omega
  have hterm : ∀ e ∈ balLoads (m' + 1) k,
      ((2 ^ (rootList (toLoad e)).length : ℕ) : ℝ) * y ^ k = fT y (m' + 1) e := by
    intro e he
    have hsum : ∑ l, (e l : ℕ) = k := (Finset.mem_filter.1 he).2
    have hx : ∃ l, 0 < toLoad e l := by
      by_contra hc
      push Not at hc
      have : ∀ l, (e l : ℕ) = 0 := fun l => Nat.le_zero.1 (hc l)
      have : ∑ l, (e l : ℕ) = 0 := Finset.sum_eq_zero (fun l _ => this l)
      omega
    rw [rootList_len m' (toLoad e) hx]
    simp [fT, hsum]
  unfold famBound
  push_cast
  rw [Finset.sum_mul]
  rw [Finset.sum_congr rfl (fun e he => by exact_mod_cast hterm e he)]
  have hsub : balLoads (m' + 1) k ⊆ Finset.univ.erase 0 := by
    intro e he; exact Finset.mem_erase.2 ⟨hne e he, Finset.mem_univ _⟩
  have hnn : ∀ e, 0 ≤ fT y (m' + 1) e := fun e => by
    have : 0 < y := (by linarith)
    unfold fT; positivity
  calc ∑ e ∈ balLoads (m' + 1) k, fT y (m' + 1) e
      ≤ ∑ e ∈ Finset.univ.erase 0, fT y (m' + 1) e :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun e _ _ => hnn e)
    _ = ∑ e, fT y (m' + 1) e - fT y (m' + 1) 0 := Finset.sum_erase_eq_sub (Finset.mem_univ _)
    _ ≤ 2 ^ (m' + 1) + 2 * ((m' + 1 : ℕ) : ℝ) * (1 + y + 2 * y ^ 2) ^ (m' + 1) - 2 ^ (m' + 1) := by
        have h0 : fT y (m' + 1) 0 = 2 ^ (m' + 1) := by
          unfold fT
          have : toLoad (0 : Fin (m' + 1) → Fin 3) = fun _ => 0 := by funext l; simp [toLoad]
          rw [this, B_zero]; simp
        rw [h0]; linarith [fT_bound y (m' + 1) hy]
    _ = 2 * ((m' + 1 : ℕ) : ℝ) * (1 + y + 2 * y ^ 2) ^ (m' + 1) := by ring
    _ = 2 * ((m' : ℝ) + 1) * (1 + y + 2 * y ^ 2) ^ (m' + 1) := by push_cast; ring
theorem famBound_le_pf {m k : ℕ} [NeZero m] (hk : 1 ≤ k) (z : ℝ) (hz : 1 ≤ z) :
    (famBound m k : ℝ) ≤
      2 * m * (2 : ℝ) ^ ((k : ℤ) - (m : ℤ)) * z ^ (-(k : ℤ)) * (2 + z + z ^ 2) ^ m := by
  have h := famBound_le_aux (m := m) hk (z / 2) (by linarith)
  have hz0 : 0 < z := by linarith
  have hyk : 0 < (z / 2) ^ k := by positivity
  have hQ : 1 + z / 2 + 2 * (z / 2) ^ 2 = (2 + z + z ^ 2) / 2 := by ring
  rw [hQ] at h
  have hf : (famBound m k : ℝ) ≤ 2 * m * ((2 + z + z ^ 2) / 2) ^ m / (z / 2) ^ k := by
    rw [le_div_iff₀ hyk]; exact h
  refine hf.trans (le_of_eq ?_)
  rw [zpow_sub₀ (by norm_num), zpow_neg, zpow_natCast, zpow_natCast, zpow_natCast, div_pow, div_pow]
  field_simp
end
end D
theorem famBound_le_pf {m k : ℕ} [NeZero m] (hk : 1 ≤ k) (z : ℝ) (hz : 1 ≤ z) :
    (famBound m k : ℝ) ≤
      2 * m * (2 : ℝ) ^ ((k : ℤ) - (m : ℤ)) * z ^ (-(k : ℤ)) * (2 + z + z ^ 2) ^ m :=
  D.famBound_le_pf hk z hz
end PTSP

end
section
namespace PTSP
namespace D
open ProportionalTSP.Exact Real
noncomputable section
lemma lpow (c : ℕ) (x : ℝ) : (c : ℝ) * Real.log x = Real.log (x ^ c) := by rw [Real.log_pow]
lemma S_pos (z : ℝ) (hz : 0 < z) : 0 < 2 + z + z ^ 2 := by positivity
lemma gamma_pos (α z : ℝ) (hz : 0 < z) : 0 < gammaExpr α z := by
  unfold gammaExpr
  have := S_pos z hz
  simp only [Real.rpow_eq_pow]
  positivity
lemma glog (α z : ℝ) (hz : 0 < z) :
    Real.log (gammaExpr α z) =
      (2 * α - 1) * Real.log 2 + (1 - α) * Real.log (2 + z + z ^ 2) - α * Real.log z := by
  unfold gammaExpr
  have hS := S_pos z hz
  simp only [Real.rpow_eq_pow]
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_rpow (by norm_num), Real.log_rpow hS, Real.log_rpow hz]
  ring
lemma g_one (α : ℝ) : gammaExpr α 1 = 2 := by
  have h := glog α 1 one_pos
  have h4 : Real.log (2 + 1 + (1:ℝ) ^ 2) = 2 * Real.log 2 := by
    rw [show (2 + 1 + (1:ℝ) ^ 2) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  rw [h4, Real.log_one] at h
  have h2 : Real.log (gammaExpr α 1) = Real.log 2 := by rw [h]; ring
  exact Real.log_injOn_pos (gamma_pos α 1 one_pos) (by norm_num : (2:ℝ) ∈ Set.Ioi 0) h2
lemma g_big (α : ℝ) (h2 : α ≤ 1 / 2) (z : ℝ) (hz : 16 ≤ z) : 2 ≤ gammaExpr α z := by
  have hz0 : 0 < z := by linarith
  rw [← Real.log_le_log_iff (by norm_num) (gamma_pos α z hz0), glog α z hz0]
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hS : 2 * Real.log z ≤ Real.log (2 + z + z ^ 2) := by
    rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, lpow]; exact Real.log_le_log (by positivity) (by nlinarith)
  have hz16 : 4 * Real.log 2 ≤ Real.log z := by
    rw [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, lpow]; exact Real.log_le_log (by positivity) (by norm_num; linarith)
  have hlz : 0 ≤ Real.log z := by linarith
  nlinarith
lemma g_lower3 (α : ℝ) (h1 : 3 / 7 ≤ α) (h2 : α ≤ 1 / 2) (z : ℝ) (hz : 1 ≤ z) :
    (3 : ℝ) ^ (1 - α) ≤ gammaExpr α z := by
  have hz0 : 0 < z := by linarith
  rw [← Real.log_le_log_iff (by positivity) (gamma_pos α z hz0), glog α z hz0,
    Real.log_rpow (by norm_num)]
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hS4 : 2 * Real.log 2 ≤ Real.log (2 + z + z ^ 2) := by
    rw [show (2:ℝ) * Real.log 2 = ((2:ℕ):ℝ) * Real.log 2 by norm_num, lpow]; exact Real.log_le_log (by positivity) (by nlinarith)
  have hq : Real.log (15 / 4) ≤ Real.log (2 + z + z ^ 2) - Real.log z := by
    rw [← Real.log_div (by positivity) (by positivity)]
    apply Real.log_le_log (by norm_num)
    rw [le_div_iff₀ hz0]; nlinarith [sq_nonneg (z - 11 / 8)]
  have hnum : 7 * Real.log (3 / 2) ≤ 3 * Real.log (45 / 16) := by
    rw [show (7:ℝ) = ((7:ℕ):ℝ) by norm_num, show (3:ℝ) * Real.log (45/16) = ((3:ℕ):ℝ) * Real.log (45/16) by norm_num, lpow, lpow]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have h45 : Real.log (45 / 16) = Real.log 3 + Real.log (15 / 4) - 2 * Real.log 2 := by
    rw [show (45 / 16 : ℝ) = 3 * (15 / 4) / 2 ^ 2 by norm_num, Real.log_div (by norm_num)
      (by norm_num), Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; push_cast; ring
  have h32 : Real.log (3 / 2) = Real.log 3 - Real.log 2 := Real.log_div (by norm_num) (by norm_num)
  have hpos45 : 0 ≤ Real.log (45 / 16) := Real.log_nonneg (by norm_num)
  have hα : Real.log (3 / 2) ≤ α * Real.log (45 / 16) := by nlinarith
  have hS' : (1 - 2 * α) * (2 * Real.log 2) ≤ (1 - 2 * α) * Real.log (2 + z + z ^ 2) :=
    mul_le_mul_of_nonneg_left hS4 (by linarith)
  have hq' : α * Real.log (15 / 4) ≤ α * (Real.log (2 + z + z ^ 2) - Real.log z) :=
    mul_le_mul_of_nonneg_left hq (by linarith)
  nlinarith
lemma g_small (α : ℝ) (h1 : 3 / 7 < α) (h2 : α ≤ 1 / 2) : ∃ t : ℝ, 1 ≤ t ∧ gammaExpr α t < 2 := by
  set δ := (7 * α - 3) / 4 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hδ1 : δ ≤ 1 / 8 := by rw [hδ]; linarith
  refine ⟨1 + δ, by linarith, ?_⟩
  have ht0 : 0 < 1 + δ := by linarith
  rw [← Real.log_lt_log_iff (gamma_pos α _ ht0) (by norm_num), glog α _ ht0]
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlt : δ - δ ^ 2 ≤ Real.log (1 + δ) := by
    have := Real.one_sub_inv_le_log_of_pos ht0
    have h' : δ - δ ^ 2 ≤ 1 - (1 + δ)⁻¹ := by
      rw [show 1 - (1 + δ)⁻¹ = δ / (1 + δ) by field_simp; ring, le_div_iff₀ ht0]; nlinarith
    linarith
  have hS : Real.log (2 + (1 + δ) + (1 + δ) ^ 2) ≤ 2 * Real.log 2 + (3 * δ + δ ^ 2) / 4 := by
    have hpos : 0 < (2 + (1 + δ) + (1 + δ) ^ 2) / 4 := by positivity
    have := Real.log_le_sub_one_of_pos hpos
    rw [Real.log_div (by positivity) (by norm_num),
      show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at this
    push_cast at this
    nlinarith
  have hA : (1 - α) * Real.log (2 + (1 + δ) + (1 + δ) ^ 2) ≤
      (1 - α) * (2 * Real.log 2 + (3 * δ + δ ^ 2) / 4) := mul_le_mul_of_nonneg_left hS (by linarith)
  have hB : α * (δ - δ ^ 2) ≤ α * Real.log (1 + δ) := mul_le_mul_of_nonneg_left hlt (by linarith)
  have key : (1 - α) * ((3 * δ + δ ^ 2) / 4) < α * (δ - δ ^ 2) := by
    rw [hδ]; nlinarith
  nlinarith
lemma g_cont (α : ℝ) : ContinuousOn (gammaExpr α) (Set.Icc 1 16) := by
  unfold gammaExpr
  simp only [Real.rpow_eq_pow]
  apply ContinuousOn.mul
  · apply ContinuousOn.mul continuousOn_const
    apply ContinuousOn.rpow_const (by fun_prop)
    intro x hx; left; have := hx.1; positivity
  · apply ContinuousOn.rpow_const continuousOn_id
    intro x hx; left; exact ne_of_gt (by have := hx.1; simp; linarith)
lemma exists_min (α : ℝ) (h2 : α ≤ 1 / 2) :
    ∃ z, 1 ≤ z ∧ ∀ t : ℝ, 1 ≤ t → gammaExpr α z ≤ gammaExpr α t := by
  obtain ⟨z, hz, hmin⟩ := (isCompact_Icc : IsCompact (Set.Icc (1:ℝ) 16)).exists_isMinOn
    (Set.nonempty_Icc.2 (by norm_num)) (g_cont α)
  refine ⟨z, hz.1, fun t ht => ?_⟩
  by_cases h16 : t ≤ 16
  · exact hmin ⟨ht, h16⟩
  · have h1 : gammaExpr α z ≤ gammaExpr α 1 := hmin ⟨le_refl _, by norm_num⟩
    rw [g_one] at h1
    exact h1.trans (g_big α h2 t (by linarith))
theorem gamma_facts_pf (α : ℝ) (h1 : 3 / 7 < α) (h2 : α ≤ 1 / 2) :
    ∃ γ z : ℝ, 1 ≤ z ∧ GammaValue α γ ∧ γ = gammaExpr α z ∧ 0 < γ ∧ γ < 2 ∧ 2 ≤ γ ^ 2 ∧
      (∀ n k : ℕ, α * n ≤ k → k ≤ n →
        (2 : ℝ) ^ ((k : ℤ) - ((n - k : ℕ) : ℤ)) * z ^ (-(k : ℤ)) * (2 + z + z ^ 2) ^ (n - k) ≤ γ ^ n) ∧
      (∀ n k : ℕ, α * n ≤ k → k ≤ n → (3 : ℝ) ^ (n - k) ≤ γ ^ n) := by
  obtain ⟨z, hz1, hmin⟩ := exists_min α h2
  have hz0 : 0 < z := by linarith
  have hγ0 := gamma_pos α z hz0
  have h3 := g_lower3 α h1.le h2 z hz1
  refine ⟨gammaExpr α z, z, hz1, ⟨z, hz1, rfl, hmin⟩, rfl, hγ0, ?_, ?_, ?_, ?_⟩
  · obtain ⟨t, ht1, ht⟩ := g_small α h1 h2
    exact (hmin t ht1).trans_lt ht
  · have h33 : (3:ℝ) ≤ ((3:ℝ) ^ (1 - α)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      calc (3:ℝ) = 3 ^ (1:ℝ) := by simp
        _ ≤ 3 ^ ((1 - α) * ((2:ℕ):ℝ)) := by
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num); push_cast; linarith
    have : ((3:ℝ) ^ (1 - α)) ^ 2 ≤ (gammaExpr α z) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h3 2
    linarith
  · intro n k hk hkn
    have hX : 0 < (2 : ℝ) ^ ((k : ℤ) - ((n - k : ℕ) : ℤ)) * z ^ (-(k : ℤ)) * (2 + z + z ^ 2) ^ (n - k) := by
      have := S_pos z hz0; positivity
    rw [← Real.log_le_log_iff hX (by positivity), Real.log_pow, glog α z hz0,
      Real.log_mul (by positivity) (by have := S_pos z hz0; positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_zpow, Real.log_zpow, Real.log_pow]
    have hkn' : ((n - k : ℕ) : ℝ) = (n : ℝ) - k := by rw [Nat.cast_sub hkn]
    push_cast
    rw [hkn']
    have hSz : 2 * Real.log 2 ≤ Real.log (2 + z + z ^ 2) + Real.log z := by
      rw [← Real.log_mul (by have := S_pos z hz0; positivity) (by positivity),
        show (2:ℝ) * Real.log 2 = ((2:ℕ):ℝ) * Real.log 2 by norm_num, lpow]
      exact Real.log_le_log (by norm_num) (by nlinarith)
    have hd : 0 ≤ (k : ℝ) - α * n := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hSz hd]
  · intro n k hk hkn
    have hkn' : ((n - k : ℕ) : ℝ) ≤ (1 - α) * n := by rw [Nat.cast_sub hkn]; linarith
    calc (3 : ℝ) ^ (n - k) = (3:ℝ) ^ (((n - k : ℕ) : ℝ)) := by rw [Real.rpow_natCast]
      _ ≤ (3:ℝ) ^ ((1 - α) * n) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hkn'
      _ = ((3:ℝ) ^ (1 - α)) ^ n := by rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
      _ ≤ (gammaExpr α z) ^ n := pow_le_pow_left₀ (by positivity) h3 n
end
end D
open ProportionalTSP.Exact in
theorem gamma_facts_pf (α : ℝ) (h1 : 3 / 7 < α) (h2 : α ≤ 1 / 2) :
    ∃ γ z : ℝ, 1 ≤ z ∧ GammaValue α γ ∧ γ = gammaExpr α z ∧ 0 < γ ∧ γ < 2 ∧ 2 ≤ γ ^ 2 ∧
      (∀ n k : ℕ, α * n ≤ k → k ≤ n →
        (2 : ℝ) ^ ((k : ℤ) - ((n - k : ℕ) : ℤ)) * z ^ (-(k : ℤ)) * (2 + z + z ^ 2) ^ (n - k) ≤ γ ^ n) ∧
      (∀ n k : ℕ, α * n ≤ k → k ≤ n → (3 : ℝ) ^ (n - k) ≤ γ ^ n) :=
  D.gamma_facts_pf α h1 h2
end PTSP

end


