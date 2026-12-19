-- Prove2me | Definitions.hex_d5.hex_29.Def_KrennGu_NoGo64_Bridge
-- name    : KrennGu_NoGo64_Bridge
-- status  : Definition
-- author  : @labuka
-- created : 2026-12-18T20:37:17.810989+00:00
-- url     : https://prove2.me/theorems/d529a4a5-679b-50fc-a410-0896c3728ce6
-- title:
--   Orbit coverage for the $(6,4)$ pure-core classes
-- statement:
--   Let $N$ be the number of vertices and $D$ the number of colours. A weighting $W$ assigns to every edge $\{u,v\}$ of $K_N$ and every pair of endpoint colours $(a,b)$ a scalar $W_{uv}^{ab}\in F$, with $W_{uv}^{ab}=W_{vu}^{ba}$. The Krenn--Gu equation system $\mathcal E(N,D)$ requires, for every vertex colouring $\iota:V\to\{0,\dots,D-1\}$,
--
--   $$\sum_{P\in\mathrm{PM}(K_N)}\ \prod_{\{u,v\}\in P}W_{uv}^{\iota(u)\iota(v)}=\begin{cases}1&\iota\text{ constant},\\0&\text{otherwise.}\end{cases}$$
--
--   This file specializes to $N=6$, $D=4$. It defines the 32 canonical assignments $S:\{0,\dots,5\}\to\binom{\{0,1,2,3\}}{2}$, their action by vertex and colour permutations, and a certificate format for covering all compatible pure matchings. Its supporting lemmas prove that
--
--   $$\text{every }S\text{ is equivalent, under }S_6\times S_4,\text{ to one of the 32 representatives,}$$
--
--   and that a valid certificate excludes the corresponding class.
-- source:
--   Krenn--Gu formalization notes (November 2026), PROOF_6_4_NO_GO.md, orbit coverage. Equation system as in arXiv:2611.26300.

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finsupp.Lex
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Definitions.hex_26.hex_05.Def_KrennGu_NoGo64_Core

set_option autoImplicit false

/-!
# Case 1 Bridge: S_6 × S_4 Canonicalization & Orbit-Coverage Soundness for (N = 6, D = 4)

This module proves:
1. `exists_perm_canonS`: Every `S : Fin 6 → Fin 6` is `S_6 × S_4`-equivalent to one of the
   32 canonical representatives in `canonSList`.
2. `relabel_pureCore`: Pure-Core structure is preserved under `relabelW W pv pc`.
3. `checkClass_sound`: If a BST-indexed list of `(M, trace)` certificates passes `checkTrace`
   and covers every disjoint `(M0, M1, M2, M3)` (up to `Aut_{v,c}(S)` or Depth-0 dead),
   then no solution `W` of `EqSystemN 6 4 W` can have Pure-Core `S`.
-/

namespace KrennGu.NoGo64

/-! ## Section 1: Explicit Permutations on Fin 6 and Fin 4 -/

/-- Apply a color permutation `pc : Equiv.Perm (Fin 4)` to a color pair `p : Fin 6`. -/
def permPair (pc : Equiv.Perm (Fin 4)) (p : Fin 6) : Fin 6 :=
  let (a, b) := pairOf p
  let a' := pc a; let b' := pc b
  let lo := min a' b'; let hi := max a' b'
  if lo = 0 then
    if hi = 1 then 0 else if hi = 2 then 1 else 2
  else if lo = 1 then
    if hi = 2 then 3 else 4
  else 5

lemma inPair_permPair (pc : Equiv.Perm (Fin 4)) (p : Fin 6) (c : Fin 4) :
    inPair (permPair pc p) (pc c) = inPair p c := by
  dsimp [permPair, inPair]
  rcases hp : pairOf p with ⟨a, b⟩
  have hab : a ≠ b := by
    have : ∀ q : Fin 6, (pairOf q).1 ≠ (pairOf q).2 := by decide
    have := this p; rw [hp] at this; exact this
  have hne : pc a ≠ pc b := fun h => hab (pc.injective h)
  have hcheck : ∀ x y z : Fin 4, x ≠ y →
      (let lo := min x y; let hi := max x y
       let q : Fin 6 := if lo = 0 then (if hi = 1 then 0 else if hi = 2 then 1 else 2)
                        else if lo = 1 then (if hi = 2 then 3 else 4) else 5
       decide (z = (pairOf q).1 ∨ z = (pairOf q).2)) = decide (z = x ∨ z = y) := by decide
  rw [hcheck (pc a) (pc b) (pc c) hne]
  apply Bool.eq_iff_iff.mpr
  simp [pc.injective.eq_iff]

/-- Relabel `S : Fin 6 → Fin 6` by `(pv, pc)` so that `relabelW W pv pc` has Pure-Core `relabelS S pv pc`. -/
def relabelS (S : Fin 6 → Fin 6) (pv : Equiv.Perm (Fin 6)) (pc : Equiv.Perm (Fin 4)) : Fin 6 → Fin 6 :=
  fun u => permPair pc.symm (S (pv u))

/-- Pure-Core structure is preserved by `relabelW W pv pc`! -/
lemma relabel_pureCore {F : Type*} [Field F]
    (W : WeightsN 6 4 F) (pv : Equiv.Perm (Fin 6)) (pc : Equiv.Perm (Fin 4))
    (S : Fin 6 → Fin 6) (v_of : Fin 6 → Fin 4 → Fin 6)
    (hpure : ∀ u c, inPair (S u) c = false →
      v_of u c ≠ u ∧
      W (mkEdge u (v_of u c) c c) ≠ 0 ∧
      (∀ a b, (a, b) ≠ (c, c) → W (mkEdge u (v_of u c) a b) = 0) ∧
      (∀ x ≠ u, x ≠ v_of u c → ∀ b, W (mkEdge u x c b) = 0)) :
    ∀ u c, inPair (relabelS S pv pc u) c = false →
      let v' := pv.symm (v_of (pv u) (pc c))
      v' ≠ u ∧
      relabelW W pv pc (mkEdge u v' c c) ≠ 0 ∧
      (∀ a b, (a, b) ≠ (c, c) → relabelW W pv pc (mkEdge u v' a b) = 0) ∧
      (∀ x ≠ u, x ≠ v' → ∀ b, relabelW W pv pc (mkEdge u x c b) = 0) := by
  intro u c hc
  dsimp [relabelS] at hc
  have hc' : inPair (S (pv u)) (pc c) = false := by
    have h1 := inPair_permPair pc.symm (S (pv u)) (pc c)
    rw [Equiv.symm_apply_apply] at h1
    rw [← h1]; exact hc
  have hspec := hpure (pv u) (pc c) hc'
  have hvne : pv.symm (v_of (pv u) (pc c)) ≠ u := by
    intro h
    have h1 := congrArg pv h
    rw [Equiv.apply_symm_apply] at h1
    exact hspec.1 h1
  refine ⟨hvne, ?_, ?_, ?_⟩
  · rw [relabelW_mkEdge W pv pc u _ c c hvne.symm, Equiv.apply_symm_apply]
    exact hspec.2.1
  · intro a b hab
    rw [relabelW_mkEdge W pv pc u _ a b hvne.symm, Equiv.apply_symm_apply]
    exact hspec.2.2.1 (pc a) (pc b) (fun h => hab (Prod.ext (pc.injective (congrArg Prod.fst h)) (pc.injective (congrArg Prod.snd h))))
  · intro x hxu hxv b
    rw [relabelW_mkEdge W pv pc u x c b hxu.symm]
    have hpxu : pv x ≠ pv u := fun h => hxu (pv.injective h)
    have hpxv : pv x ≠ v_of (pv u) (pc c) := fun h => hxv (by rw [← h, Equiv.symm_apply_apply])
    exact hspec.2.2.2 (pv x) hpxu hpxv (pc b)

/-! ## Section 2: Concrete List-Backed Permutations & 32-Class Canonicalization -/

def mkS (a b c d e f : Fin 6) : Fin 6 → Fin 6
  | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨2, _⟩ => c | ⟨3, _⟩ => d | ⟨4, _⟩ => e | ⟨5, _⟩ => f

def mkM (m0 m1 m2 m3 : Nat) : Fin 4 → Nat
  | ⟨0, _⟩ => m0 | ⟨1, _⟩ => m1 | ⟨2, _⟩ => m2 | ⟨3, _⟩ => m3

abbrev P6 := Fin 6 × Fin 6 × Fin 6 × Fin 6 × Fin 6 × Fin 6
abbrev P4 := Fin 4 × Fin 4 × Fin 4 × Fin 4

def applyP6 (p : P6) : Fin 6 → Fin 6
  | ⟨0, _⟩ => p.1 | ⟨1, _⟩ => p.2.1 | ⟨2, _⟩ => p.2.2.1
  | ⟨3, _⟩ => p.2.2.2.1 | ⟨4, _⟩ => p.2.2.2.2.1 | ⟨5, _⟩ => p.2.2.2.2.2

def applyP4 (p : P4) : Fin 4 → Fin 4
  | ⟨0, _⟩ => p.1 | ⟨1, _⟩ => p.2.1 | ⟨2, _⟩ => p.2.2.1 | ⟨3, _⟩ => p.2.2.2

def isBijective6 (p : P6) : Bool :=
  (List.finRange 6).all (fun y => (List.finRange 6).any (fun x => decide (applyP6 p x = y)))

def isBijective4 (p : P4) : Bool :=
  (List.finRange 4).all (fun y => (List.finRange 4).any (fun x => decide (applyP4 p x = y)))

noncomputable def toPerm6 (p : P6) (hp : isBijective6 p = true) : Equiv.Perm (Fin 6) :=
  Equiv.ofBijective (applyP6 p) (by
    have hsurj : Function.Surjective (applyP6 p) := by
      intro y
      simp only [isBijective6, List.all_eq_true, List.any_eq_true, decide_eq_true_eq] at hp
      obtain ⟨x, _, hx⟩ := hp y (List.mem_finRange y)
      exact ⟨x, hx⟩
    exact ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩)

noncomputable def toPerm4 (p : P4) (hp : isBijective4 p = true) : Equiv.Perm (Fin 4) :=
  Equiv.ofBijective (applyP4 p) (by
    have hsurj : Function.Surjective (applyP4 p) := by
      intro y
      simp only [isBijective4, List.all_eq_true, List.any_eq_true, decide_eq_true_eq] at hp
      obtain ⟨x, _, hx⟩ := hp y (List.mem_finRange y)
      exact ⟨x, hx⟩
    exact ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩)

def permPair4 (pc : P4) (p : Fin 6) : Fin 6 :=
  let (a, b) := pairOf p
  let a' := (applyP4 pc a).1; let b' := (applyP4 pc b).1
  let lo := if a' ≤ b' then a' else b'
  let hi := if a' ≤ b' then b' else a'
  if lo = 0 then
    if hi = 1 then 0 else if hi = 2 then 1 else 2
  else if lo = 1 then
    if hi = 2 then 3 else 4
  else 5

/-- The 32 canonical `S_6 × S_4` representatives of `S : Fin 6 → Fin 6`. -/
def canonSList : List (Fin 6 × Fin 6 × Fin 6 × Fin 6 × Fin 6 × Fin 6) := [
  (0,0,0,0,0,0), (0,0,0,0,0,1), (0,0,0,0,0,5), (0,0,0,0,1,1),
  (0,0,0,0,1,2), (0,0,0,0,1,3), (0,0,0,0,1,4), (0,0,0,0,1,5),
  (0,0,0,0,5,5), (0,0,0,1,1,1), (0,0,0,1,1,2), (0,0,0,1,1,3),
  (0,0,0,1,1,4), (0,0,0,1,1,5), (0,0,0,1,2,3), (0,0,0,1,2,5),
  (0,0,0,1,3,5), (0,0,0,1,4,5), (0,0,0,1,5,5), (0,0,0,5,5,5),
  (0,0,1,1,2,2), (0,0,1,1,2,3), (0,0,1,1,2,4), (0,0,1,1,3,3),
  (0,0,1,1,3,4), (0,0,1,1,4,4), (0,0,1,1,4,5), (0,0,1,2,3,4),
  (0,0,1,2,3,5), (0,0,1,2,5,5), (0,0,1,4,5,5), (0,1,2,3,4,5)
]

def allP4 : List P4 := [
  (0,1,2,3), (0,1,3,2), (0,2,1,3), (0,2,3,1), (0,3,1,2), (0,3,2,1),
  (1,0,2,3), (1,0,3,2), (1,2,0,3), (1,2,3,0), (1,3,0,2), (1,3,2,0),
  (2,0,1,3), (2,0,3,1), (2,1,0,3), (2,1,3,0), (2,3,0,1), (2,3,1,0),
  (3,0,1,2), (3,0,2,1), (3,1,0,2), (3,1,2,0), (3,2,0,1), (3,2,1,0)
]

lemma allP4_bijective : allP4.all isBijective4 = true := by decide

def insertSorted (x : Fin 6) : List (Fin 6) → List (Fin 6)
  | [] => [x]
  | y :: ys => if x.1 ≤ y.1 then x :: y :: ys else y :: insertSorted x ys

def sort6 (a b c d e f : Fin 6) : List (Fin 6) :=
  insertSorted a (insertSorted b (insertSorted c (insertSorted d (insertSorted e [f]))))

lemma insertSorted_perm (x : Fin 6) (L : List (Fin 6)) : (insertSorted x L).Perm (x :: L) := by
  induction L with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
    dsimp [insertSorted]
    split_ifs
    · exact List.Perm.refl _
    · exact (List.Perm.cons y ih).trans (List.Perm.swap x y ys)

lemma insertSorted_pairwise (x : Fin 6) (L : List (Fin 6)) (hL : L.Pairwise (· ≤ ·)) :
    (insertSorted x L).Pairwise (· ≤ ·) := by
  induction L with
  | nil => simp [insertSorted]
  | cons y ys ih =>
    dsimp [insertSorted]
    split_ifs with hxy
    · rw [List.pairwise_cons] at hL ⊢
      refine ⟨?_, List.pairwise_cons.mpr hL⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hzy
      · exact hxy
      · exact le_trans hxy (hL.1 z hzy)
    · rw [List.pairwise_cons] at hL ⊢
      refine ⟨?_, ih hL.2⟩
      intro z hz
      have hmem : z ∈ x :: ys := (insertSorted_perm x ys).subset hz
      rcases List.mem_cons.mp hmem with rfl | hzy
      · exact Nat.le_of_not_le hxy
      · exact hL.1 z hzy

lemma sort6_perm (a b c d e f : Fin 6) : (sort6 a b c d e f).Perm [a, b, c, d, e, f] := by
  dsimp [sort6]
  refine (insertSorted_perm a _).trans (List.Perm.cons a ?_)
  refine (insertSorted_perm b _).trans (List.Perm.cons b ?_)
  refine (insertSorted_perm c _).trans (List.Perm.cons c ?_)
  refine (insertSorted_perm d _).trans (List.Perm.cons d ?_)
  exact insertSorted_perm e [f]

lemma sort6_pairwise (a b c d e f : Fin 6) : (sort6 a b c d e f).Pairwise (· ≤ ·) := by
  dsimp [sort6]
  exact insertSorted_pairwise a _ (insertSorted_pairwise b _ (insertSorted_pairwise c _
    (insertSorted_pairwise d _ (insertSorted_pairwise e [f] (by simp)))))

def tupleOfList6 : List (Fin 6) → Fin 6 × Fin 6 × Fin 6 × Fin 6 × Fin 6 × Fin 6
  | [a, b, c, d, e, f] => (a, b, c, d, e, f)
  | _ => (0, 0, 0, 0, 0, 0)

def tailFin6 : Fin 6 → List (Fin 6)
  | ⟨0, _⟩ => [0, 1, 2, 3, 4, 5]
  | ⟨1, _⟩ => [1, 2, 3, 4, 5]
  | ⟨2, _⟩ => [2, 3, 4, 5]
  | ⟨3, _⟩ => [3, 4, 5]
  | ⟨4, _⟩ => [4, 5]
  | ⟨5, _⟩ => [5]

lemma mem_tailFin6 (a b : Fin 6) (h : a.1 ≤ b.1) : b ∈ tailFin6 a := by
  revert a b h; decide

def packS (t : Fin 6 × Fin 6 × Fin 6 × Fin 6 × Fin 6 × Fin 6) : Nat :=
  t.1.1 + t.2.1.1 * 6 + t.2.2.1.1 * 36 + t.2.2.2.1.1 * 216 + t.2.2.2.2.1.1 * 1296 + t.2.2.2.2.2.1 * 7776

def canonSPacked : List Nat := [
  0, 7776, 38880, 9072, 16848, 24624, 32400, 40176,
  45360, 9288, 17064, 24840, 32616, 40392, 26136, 41688,
  42984, 44280, 45576, 46440, 18396, 26172, 33948, 27468,
  35244, 36540, 44316, 35460, 43236, 45828, 46260, 44790
]

set_option maxRecDepth 20000 in
lemma canonSPacked_eq : canonSList.map packS = canonSPacked := by rfl

lemma mem_canonSList_of_packS (t : Fin 6 × Fin 6 × Fin 6 × Fin 6 × Fin 6 × Fin 6)
    (h : canonSPacked.contains (packS t) = true) : t ∈ canonSList := by
  have hmem : packS t ∈ canonSList.map packS := by
    rw [canonSPacked_eq]; exact List.mem_of_elem_eq_true h
  rcases List.mem_map.mp hmem with ⟨s, hs, heq⟩
  have hts : s = t := by
    rcases s with ⟨s0, s1, s2, s3, s4, s5⟩
    rcases t with ⟨t0, t1, t2, t3, t4, t5⟩
    dsimp [packS] at heq
    have h0 : s0 = t0 := Fin.ext (by omega)
    have h1 : s1 = t1 := Fin.ext (by omega)
    have h2 : s2 = t2 := Fin.ext (by omega)
    have h3 : s3 = t3 := Fin.ext (by omega)
    have h4 : s4 = t4 := Fin.ext (by omega)
    have h5 : s5 = t5 := Fin.ext (by omega)
    subst h0 h1 h2 h3 h4 h5; rfl
  exact hts ▸ hs

inductive KeyTree where
  | leaf : KeyTree
  | node (k : Nat) (l r : KeyTree) : KeyTree
  deriving Repr

def KeyTree.mem (x : Nat) : KeyTree → Bool
  | KeyTree.leaf => false
  | KeyTree.node k l r =>
    if x == k then true
    else if x < k then l.mem x
    else r.mem x

def KeyTree.allIn (L : List Nat) : KeyTree → Bool
  | KeyTree.leaf => true
  | KeyTree.node k l r => L.contains k && l.allIn L && r.allIn L

lemma KeyTree.mem_imp_contains (L : List Nat) (t : KeyTree) (hall : t.allIn L = true) (x : Nat)
    (hx : t.mem x = true) : L.contains x = true := by
  induction t with
  | leaf => simp [KeyTree.mem] at hx
  | node k l r ihl ihr =>
    simp only [KeyTree.allIn, Bool.and_eq_true] at hall
    dsimp [KeyTree.mem] at hx
    split_ifs at hx with h1 h2
    · rw [beq_iff_eq.mp h1]; exact hall.1.1
    · exact ihl hall.1.2 hx
    · exact ihr hall.2 hx

inductive ValTree where
  | leaf : ValTree
  | node (k : Nat) (v : Nat) (l r : ValTree) : ValTree

def ValTree.find (x : Nat) : ValTree → Nat
  | ValTree.leaf => 0
  | ValTree.node k v l r => if x == k then v else if x < k then l.find x else r.find x

def canonSTree : KeyTree :=
  KeyTree.node 35460 (KeyTree.node 24840 (KeyTree.node 16848 (KeyTree.node 9072 (KeyTree.node 7776 (KeyTree.node 0 (KeyTree.leaf) (KeyTree.leaf)) (KeyTree.leaf)) (KeyTree.node 9288 (KeyTree.leaf) (KeyTree.leaf))) (KeyTree.node 18396 (KeyTree.node 17064 (KeyTree.leaf) (KeyTree.leaf)) (KeyTree.node 24624 (KeyTree.leaf) (KeyTree.leaf)))) (KeyTree.node 32400 (KeyTree.node 26172 (KeyTree.node 26136 (KeyTree.leaf) (KeyTree.leaf)) (KeyTree.node 27468 (KeyTree.leaf) (KeyTree.leaf))) (KeyTree.node 33948 (KeyTree.node 32616 (KeyTree.leaf) (KeyTree.leaf)) (KeyTree.node 35244 (KeyTree.leaf) (KeyTree.leaf))))) (KeyTree.node 44280 (KeyTree.node 40392 (KeyTree.node 38880 (KeyTree.node 36540 (KeyTree.leaf) (KeyTree.leaf)) (KeyTree.node 40176 (KeyTree.leaf) (KeyTree.leaf))) (KeyTree.node 42984 (KeyTree.node 41688 (KeyTree.leaf) (KeyTree.leaf)) (KeyTree.node 43236 (KeyTree.leaf) (KeyTree.leaf)))) (KeyTree.node 45576 (KeyTree.node 44790 (KeyTree.node 44316 (KeyTree.leaf) (KeyTree.leaf)) (KeyTree.node 45360 (KeyTree.leaf) (KeyTree.leaf))) (KeyTree.node 46260 (KeyTree.node 45828 (KeyTree.leaf) (KeyTree.leaf)) (KeyTree.node 46440 (KeyTree.leaf) (KeyTree.leaf)))))

set_option maxRecDepth 20000 in
lemma canonSTree_allIn : canonSTree.allIn canonSPacked = true := by rfl

def witnessSTree : ValTree := ValTree.node 42768 6 (ValTree.node 35502 3 (ValTree.node 27691 8 (ValTree.node 23328 6 (ValTree.node 18360 1 (ValTree.node 15552 1 (ValTree.node 9288 0 (ValTree.node 7776 0 (ValTree.node 0 0 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 9072 0 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 9330 2 (ValTree.node 9324 2 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 9331 2 (ValTree.leaf) (ValTree.leaf)))) (ValTree.node 17106 2 (ValTree.node 17064 0 (ValTree.node 16848 0 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 17100 2 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 18144 1 (ValTree.node 17107 4 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf)))) (ValTree.node 18619 4 (ValTree.node 18576 1 (ValTree.node 18402 4 (ValTree.node 18396 0 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 18403 4 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 18618 5 (ValTree.node 18612 3 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf))) (ValTree.node 18660 3 (ValTree.node 18654 3 (ValTree.node 18648 3 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 18655 5 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 18662 3 (ValTree.node 18661 5 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf))))) (ValTree.node 26424 3 (ValTree.node 26172 0 (ValTree.node 24882 2 (ValTree.node 24840 0 (ValTree.node 24624 0 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 24876 2 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 25920 1 (ValTree.node 24883 8 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 26136 0 (ValTree.leaf) (ValTree.leaf)))) (ValTree.node 26388 1 (ValTree.node 26179 4 (ValTree.node 26178 2 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 26352 1 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 26395 4 (ValTree.node 26394 4 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf)))) (ValTree.node 27432 6 (ValTree.node 26437 5 (ValTree.node 26431 5 (ValTree.node 26430 3 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 26436 3 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 27216 6 (ValTree.node 26438 3 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf))) (ValTree.node 27648 6 (ValTree.node 27474 8 (ValTree.node 27468 0 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 27475 8 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 27690 8 (ValTree.node 27684 6 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf)))))) (ValTree.node 32616 0 (ValTree.node 27949 14 (ValTree.node 27900 12 (ValTree.node 27732 3 (ValTree.node 27726 3 (ValTree.node 27720 1 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 27727 4 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 27734 3 (ValTree.node 27733 5 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 27864 6 (ValTree.leaf) (ValTree.leaf)))) (ValTree.node 27942 12 (ValTree.node 27907 8 (ValTree.node 27906 14 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 27936 12 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 27948 12 (ValTree.node 27943 14 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf)))) (ValTree.node 27986 12 (ValTree.node 27979 14 (ValTree.node 27972 12 (ValTree.node 27950 3 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 27978 12 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 27985 14 (ValTree.node 27984 12 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf))) (ValTree.node 27993 12 (ValTree.node 27991 14 (ValTree.node 27990 12 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 27992 12 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 32400 0 (ValTree.node 31104 7 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf))))) (ValTree.node 34207 5 (ValTree.node 33955 4 (ValTree.node 33696 1 (ValTree.node 32658 2 (ValTree.node 32652 2 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 32659 2 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 33948 0 (ValTree.node 33912 1 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 33954 2 (ValTree.leaf) (ValTree.leaf)))) (ValTree.node 34171 4 (ValTree.node 34164 1 (ValTree.node 34128 1 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 34170 5 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 34206 3 (ValTree.node 34200 3 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf)))) (ValTree.node 35250 2 (ValTree.node 34992 6 (ValTree.node 34213 5 (ValTree.node 34212 3 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 34214 9 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 35244 0 (ValTree.node 35208 6 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf))) (ValTree.node 35466 2 (ValTree.node 35424 7 (ValTree.node 35251 8 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 35460 0 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 35496 1 (ValTree.node 35467 4 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf))))))) (ValTree.node 37064 18 (ValTree.node 36547 2 (ValTree.node 35748 12 (ValTree.node 35683 8 (ValTree.node 35510 9 (ValTree.node 35508 3 (ValTree.node 35503 4 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 35509 5 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 35676 6 (ValTree.node 35640 6 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 35682 14 (ValTree.leaf) (ValTree.leaf)))) (ValTree.node 35724 12 (ValTree.node 35718 12 (ValTree.node 35712 6 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 35719 8 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 35726 9 (ValTree.node 35725 5 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf)))) (ValTree.node 35767 14 (ValTree.node 35761 14 (ValTree.node 35755 14 (ValTree.node 35754 12 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 35760 12 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 35766 12 (ValTree.node 35762 18 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf))) (ValTree.node 36504 7 (ValTree.node 35769 18 (ValTree.node 35768 18 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 36288 7 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 36546 2 (ValTree.node 36540 0 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf))))) (ValTree.node 37008 7 (ValTree.node 36804 9 (ValTree.node 36763 4 (ValTree.node 36756 7 (ValTree.node 36720 7 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 36762 2 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 36798 9 (ValTree.node 36792 1 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 36799 5 (ValTree.leaf) (ValTree.leaf)))) (ValTree.node 36972 7 (ValTree.node 36806 9 (ValTree.node 36805 9 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 36936 7 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 36979 8 (ValTree.node 36978 13 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf)))) (ValTree.node 37050 18 (ValTree.node 37021 9 (ValTree.node 37015 4 (ValTree.node 37014 13 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 37020 15 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 37044 6 (ValTree.node 37022 9 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf))) (ValTree.node 37058 15 (ValTree.node 37056 19 (ValTree.node 37051 14 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 37057 18 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 37063 18 (ValTree.node 37062 18 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf)))))) (ValTree.node 37315 19 (ValTree.node 37272 13 (ValTree.node 37231 15 (ValTree.node 37194 13 (ValTree.node 37152 7 (ValTree.node 37065 18 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 37188 13 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 37224 13 (ValTree.node 37195 2 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 37230 13 (ValTree.leaf) (ValTree.leaf)))) (ValTree.node 37260 13 (ValTree.node 37237 15 (ValTree.node 37236 15 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 37238 9 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 37267 19 (ValTree.node 37266 13 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf)))) (ValTree.node 37296 13 (ValTree.node 37279 19 (ValTree.node 37274 15 (ValTree.node 37273 15 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 37278 19 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 37281 18 (ValTree.node 37280 19 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf))) (ValTree.node 37309 15 (ValTree.node 37303 13 (ValTree.node 37302 13 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 37308 13 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 37314 13 (ValTree.node 37310 15 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf))))) (ValTree.node 41688 0 (ValTree.node 38880 0 (ValTree.node 37321 13 (ValTree.node 37317 19 (ValTree.node 37316 15 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 37320 13 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 37323 19 (ValTree.node 37322 15 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 37324 13 (ValTree.leaf) (ValTree.leaf)))) (ValTree.node 40434 2 (ValTree.node 40392 0 (ValTree.node 40176 0 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 40428 2 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 41472 1 (ValTree.node 40435 10 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf)))) (ValTree.node 41947 4 (ValTree.node 41904 1 (ValTree.node 41730 4 (ValTree.node 41724 2 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 41731 4 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 41946 4 (ValTree.node 41940 3 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf))) (ValTree.node 41988 3 (ValTree.node 41982 5 (ValTree.node 41976 3 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 41983 5 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 41990 11 (ValTree.node 41989 5 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf)))))))) (ValTree.node 45871 4 (ValTree.node 44797 11 (ValTree.node 43537 14 (ValTree.node 43416 6 (ValTree.node 43243 10 (ValTree.node 43027 8 (ValTree.node 43020 2 (ValTree.node 42984 0 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 43026 8 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 43236 0 (ValTree.node 43200 1 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 43242 2 (ValTree.leaf) (ValTree.leaf)))) (ValTree.node 43284 3 (ValTree.node 43278 5 (ValTree.node 43272 1 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 43279 4 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 43286 11 (ValTree.node 43285 5 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf)))) (ValTree.node 43500 3 (ValTree.node 43488 6 (ValTree.node 43458 8 (ValTree.node 43452 12 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 43459 8 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 43495 8 (ValTree.node 43494 14 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf))) (ValTree.node 43530 14 (ValTree.node 43502 11 (ValTree.node 43501 14 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 43524 12 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 43536 12 (ValTree.node 43531 14 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf))))) (ValTree.node 44568 3 (ValTree.node 44316 0 (ValTree.node 43544 20 (ValTree.node 43542 12 (ValTree.node 43538 20 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 43543 14 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 44064 7 (ValTree.node 43545 20 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 44280 0 (ValTree.leaf) (ValTree.leaf)))) (ValTree.node 44532 1 (ValTree.node 44323 10 (ValTree.node 44322 2 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 44496 1 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 44539 4 (ValTree.node 44538 4 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf)))) (ValTree.node 44748 6 (ValTree.node 44581 11 (ValTree.node 44575 5 (ValTree.node 44574 3 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 44580 9 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 44712 6 (ValTree.node 44582 9 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf))) (ValTree.node 44790 0 (ValTree.node 44755 8 (ValTree.node 44754 8 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 44784 7 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 44796 9 (ValTree.node 44791 10 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf)))))) (ValTree.node 45055 18 (ValTree.node 44971 10 (ValTree.node 44838 18 (ValTree.node 44827 14 (ValTree.node 44820 12 (ValTree.node 44798 9 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 44826 12 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 44833 20 (ValTree.node 44832 18 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 44834 9 (ValTree.leaf) (ValTree.leaf)))) (ValTree.node 44928 7 (ValTree.node 44840 18 (ValTree.node 44839 20 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 44841 18 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 44970 2 (ValTree.node 44964 7 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf)))) (ValTree.node 45036 13 (ValTree.node 45012 9 (ValTree.node 45006 15 (ValTree.node 45000 13 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 45007 15 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 45014 9 (ValTree.node 45013 9 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf))) (ValTree.node 45049 21 (ValTree.node 45043 8 (ValTree.node 45042 19 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 45048 13 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 45054 18 (ValTree.node 45050 15 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf))))) (ValTree.node 45098 15 (ValTree.node 45086 15 (ValTree.node 45078 13 (ValTree.node 45057 18 (ValTree.node 45056 19 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 45072 13 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 45084 15 (ValTree.node 45079 21 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 45085 15 (ValTree.leaf) (ValTree.leaf)))) (ValTree.node 45093 19 (ValTree.node 45091 19 (ValTree.node 45090 19 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 45092 21 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 45097 21 (ValTree.node 45096 13 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf)))) (ValTree.node 45619 10 (ValTree.node 45576 0 (ValTree.node 45100 21 (ValTree.node 45099 19 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 45360 0 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 45618 10 (ValTree.node 45612 2 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf))) (ValTree.node 45835 10 (ValTree.node 45828 0 (ValTree.node 45792 1 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 45834 10 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 45870 11 (ValTree.node 45864 3 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf))))))) (ValTree.node 46396 21 (ValTree.node 46302 17 (ValTree.node 46122 20 (ValTree.node 46080 1 (ValTree.node 46008 6 (ValTree.node 45877 11 (ValTree.node 45876 11 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 45878 11 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 46050 10 (ValTree.node 46044 16 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 46051 10 (ValTree.leaf) (ValTree.leaf)))) (ValTree.node 46093 17 (ValTree.node 46087 10 (ValTree.node 46086 16 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 46092 11 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 46116 12 (ValTree.node 46094 11 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf)))) (ValTree.node 46136 20 (ValTree.node 46130 17 (ValTree.node 46128 20 (ValTree.node 46123 8 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 46129 22 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 46135 20 (ValTree.node 46134 20 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf))) (ValTree.node 46266 10 (ValTree.node 46224 7 (ValTree.node 46137 20 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 46260 0 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 46296 17 (ValTree.node 46267 10 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf))))) (ValTree.node 46368 13 (ValTree.node 46344 23 (ValTree.node 46310 11 (ValTree.node 46308 11 (ValTree.node 46303 16 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 46309 11 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 46338 22 (ValTree.node 46332 6 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 46339 16 (ValTree.leaf) (ValTree.leaf)))) (ValTree.node 46351 20 (ValTree.node 46346 17 (ValTree.node 46345 16 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 46350 20 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 46353 20 (ValTree.node 46352 22 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf)))) (ValTree.node 46387 23 (ValTree.node 46381 23 (ValTree.node 46375 16 (ValTree.node 46374 21 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 46380 21 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 46386 21 (ValTree.node 46382 9 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf))) (ValTree.node 46393 21 (ValTree.node 46389 18 (ValTree.node 46388 21 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 46392 21 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 46395 21 (ValTree.node 46394 21 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf)))))) (ValTree.node 46604 23 (ValTree.node 46561 16 (ValTree.node 46524 17 (ValTree.node 46483 10 (ValTree.node 46476 16 (ValTree.node 46440 0 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 46482 16 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 46518 16 (ValTree.node 46512 17 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 46519 16 (ValTree.leaf) (ValTree.leaf)))) (ValTree.node 46554 16 (ValTree.node 46526 11 (ValTree.node 46525 17 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 46548 22 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 46560 17 (ValTree.node 46555 16 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf)))) (ValTree.node 46590 16 (ValTree.node 46568 22 (ValTree.node 46566 22 (ValTree.node 46562 17 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 46567 22 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 46584 23 (ValTree.node 46569 20 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf))) (ValTree.node 46598 17 (ValTree.node 46596 17 (ValTree.node 46591 16 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 46597 17 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 46603 22 (ValTree.node 46602 22 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf))))) (ValTree.node 46639 16 (ValTree.node 46620 16 (ValTree.node 46610 23 (ValTree.node 46608 23 (ValTree.node 46605 22 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 46609 23 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 46612 21 (ValTree.node 46611 23 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf))) (ValTree.node 46633 16 (ValTree.node 46627 16 (ValTree.node 46626 16 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 46632 17 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 46638 22 (ValTree.node 46634 17 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf)))) (ValTree.node 46648 23 (ValTree.node 46645 16 (ValTree.node 46641 22 (ValTree.node 46640 17 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 46644 23 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 46647 22 (ValTree.node 46646 17 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf))) (ValTree.node 46653 22 (ValTree.node 46651 16 (ValTree.node 46650 16 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 46652 17 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 46655 16 (ValTree.node 46654 23 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf))))))))

def getP4 (i : Nat) : P4 := (allP4[i]?).getD (0, 1, 2, 3)

lemma getP4_mem (i : Nat) : getP4 i ∈ allP4 := by
  dsimp [getP4]
  cases h : allP4[i]? with
  | none => decide
  | some p => exact List.mem_of_getElem? h

def checkAllSortedS : Bool :=
  (tailFin6 0).all fun a =>
  (tailFin6 a).all fun b =>
  (tailFin6 b).all fun c =>
  (tailFin6 c).all fun d =>
  (tailFin6 d).all fun e =>
  (tailFin6 e).all fun f =>
    let pc := getP4 (witnessSTree.find (packS (a, b, c, d, e, f)))
    let t := tupleOfList6 (sort6 (permPair4 pc a) (permPair4 pc b) (permPair4 pc c)
                                  (permPair4 pc d) (permPair4 pc e) (permPair4 pc f))
    canonSTree.mem (packS t)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma checkAllSortedS_true : checkAllSortedS = true := by rfl

/-- Every `S : Fin 6 → Fin 6` is `S_6 × S_4`-equivalent to one of the 32 canonical `S` in `canonSList`! -/
theorem exists_perm_canonS (S : Fin 6 → Fin 6) :
    ∃ (pv : Equiv.Perm (Fin 6)) (pc : Equiv.Perm (Fin 4))
      (t : Fin 6 × Fin 6 × Fin 6 × Fin 6 × Fin 6 × Fin 6),
      t ∈ canonSList ∧
      relabelS S pv pc = mkS t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2 := by
  let σ1 := Tuple.sort S
  let S1 := S ∘ σ1
  have hmono : Monotone S1 := Tuple.monotone_sort S
  have h01 : (S1 0).1 ≤ (S1 1).1 := hmono (by decide)
  have h12 : (S1 1).1 ≤ (S1 2).1 := hmono (by decide)
  have h23 : (S1 2).1 ≤ (S1 3).1 := hmono (by decide)
  have h34 : (S1 3).1 ≤ (S1 4).1 := hmono (by decide)
  have h45 : (S1 4).1 ≤ (S1 5).1 := hmono (by decide)
  have hchk := checkAllSortedS_true
  dsimp [checkAllSortedS] at hchk
  have hhex := List.all_eq_true.mp hchk (S1 0) (mem_tailFin6 0 (S1 0) (Nat.zero_le _))
  have hhex := List.all_eq_true.mp hhex (S1 1) (mem_tailFin6 (S1 0) (S1 1) h01)
  have hhex := List.all_eq_true.mp hhex (S1 2) (mem_tailFin6 (S1 1) (S1 2) h12)
  have hhex := List.all_eq_true.mp hhex (S1 3) (mem_tailFin6 (S1 2) (S1 3) h23)
  have hhex := List.all_eq_true.mp hhex (S1 4) (mem_tailFin6 (S1 3) (S1 4) h34)
  have hhex := List.all_eq_true.mp hhex (S1 5) (mem_tailFin6 (S1 4) (S1 5) h45)
  let pc4 := getP4 (witnessSTree.find (packS (S1 0, S1 1, S1 2, S1 3, S1 4, S1 5)))
  have hpc4_mem : pc4 ∈ allP4 := getP4_mem _
  have ht_mem := mem_canonSList_of_packS _ (KeyTree.mem_imp_contains canonSPacked canonSTree canonSTree_allIn _ hhex)
  have hpc4_bij : isBijective4 pc4 = true :=
    (List.all_eq_true.mp allP4_bijective) pc4 hpc4_mem
  let pc_inv : Equiv.Perm (Fin 4) := toPerm4 pc4 hpc4_bij
  let pc : Equiv.Perm (Fin 4) := pc_inv.symm
  have hpp : ∀ q : Fin 6, permPair pc.symm q = permPair4 pc4 q := by
    intro q
    dsimp [pc, pc_inv, permPair, permPair4, toPerm4]
    rcases pairOf q with ⟨a, b⟩
    dsimp only
    have hdec : ∀ x y : Fin 4,
        (let lo := min x y; let hi := max x y
         (if lo = 0 then if hi = 1 then (0 : Fin 6) else if hi = 2 then 1 else 2
          else if lo = 1 then if hi = 2 then 3 else 4 else 5)) =
        (let lo := if x.1 ≤ y.1 then x.1 else y.1; let hi := if x.1 ≤ y.1 then y.1 else x.1
         (if lo = 0 then if hi = 1 then (0 : Fin 6) else if hi = 2 then 1 else 2
          else if lo = 1 then if hi = 2 then 3 else 4 else 5)) := by decide
    exact hdec (applyP4 pc4 a) (applyP4 pc4 b)
  let S2 : Fin 6 → Fin 6 := fun u => permPair pc.symm (S1 u)
  let σ2 := Tuple.sort S2
  refine ⟨σ2.trans σ1, pc, tupleOfList6 (sort6 (S2 0) (S2 1) (S2 2) (S2 3) (S2 4) (S2 5)), ?_, ?_⟩
  · simpa [S2, hpp] using ht_mem
  · have hperm_sort := sort6_perm (S2 0) (S2 1) (S2 2) (S2 3) (S2 4) (S2 5)
    have hlen_sort : (sort6 (S2 0) (S2 1) (S2 2) (S2 3) (S2 4) (S2 5)).length = 6 := by
      rw [hperm_sort.length_eq]; rfl
    have hpair_sort := sort6_pairwise (S2 0) (S2 1) (S2 2) (S2 3) (S2 4) (S2 5)
    rcases hL : sort6 (S2 0) (S2 1) (S2 2) (S2 3) (S2 4) (S2 5) with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, tl⟩⟩⟩⟩⟩⟩
    · simp [hL] at hlen_sort
    · simp [hL] at hlen_sort
    · simp [hL] at hlen_sort
    · simp [hL] at hlen_sort
    · simp [hL] at hlen_sort
    · simp [hL] at hlen_sort
    · have htl : tl = [] := by
        simp [hL] at hlen_sort; exact hlen_sort
      subst htl
      dsimp only [tupleOfList6]
      have hLHS_eq : relabelS S (σ2.trans σ1) pc = S2 ∘ σ2 := by ext u; rfl
      rw [hLHS_eq]
      let g := mkS x0 x1 x2 x3 x4 x5
      have hg_mono : Monotone g := by
        rw [hL] at hpair_sort
        simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq] at hpair_sort
        rcases hpair_sort with ⟨⟨h01', h02', h03', h04', h05'⟩, ⟨h12', h13', h14', h15'⟩,
          ⟨h23', h24', h25'⟩, ⟨h34', h35'⟩, h45', _⟩
        intro i j hij
        fin_cases i <;> fin_cases j <;> dsimp only [g, mkS] <;>
          first | exact le_rfl | assumption | (exfalso; revert hij; decide)
      have hList_eq : (List.finRange 6).map (S2 ∘ σ2) = (List.finRange 6).map g := by
        apply List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
        · have hfr : (List.finRange 6).Pairwise (· ≤ ·) := by decide
          exact List.pairwise_map.mpr (hfr.imp (fun h => Tuple.monotone_sort S2 h))
        · have hfr : (List.finRange 6).Pairwise (· ≤ ·) := by decide
          exact List.pairwise_map.mpr (hfr.imp (fun h => hg_mono h))
        · have hp1 : ((List.finRange 6).map (S2 ∘ σ2)).Perm ((List.finRange 6).map S2) := by
            rw [← List.map_map]
            apply List.Perm.map S2
            rw [List.perm_iff_count]
            intro x
            have hnd1 : ((List.finRange 6).map σ2).Nodup := (List.nodup_finRange 6).map σ2.injective
            have hnd2 : (List.finRange 6).Nodup := List.nodup_finRange 6
            have hm1 : x ∈ (List.finRange 6).map σ2 :=
              List.mem_map.mpr ⟨σ2.symm x, List.mem_finRange _, σ2.apply_symm_apply x⟩
            rw [List.count_eq_one_of_mem hnd1 hm1, List.count_eq_one_of_mem hnd2 (List.mem_finRange x)]
          have hfr6 : List.finRange 6 = [0, 1, 2, 3, 4, 5] := by decide
          have hp2 : (List.finRange 6).map S2 = [S2 0, S2 1, S2 2, S2 3, S2 4, S2 5] := by rw [hfr6]; rfl
          have hp3 : (List.finRange 6).map g = [x0, x1, x2, x3, x4, x5] := by rw [hfr6]; rfl
          rw [hp2] at hp1; rw [hp3]; rw [hL] at hperm_sort
          exact hp1.trans hperm_sort.symm
      have hfr6 : List.finRange 6 = [0, 1, 2, 3, 4, 5] := by decide
      rw [hfr6] at hList_eq
      funext u
      have hu := congrArg (fun L => L[u.1]?) hList_eq
      fin_cases u <;> (simp only [List.map_cons, List.map_nil, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.some.injEq] at hu; exact hu)

/-! ## Section 3: BST Key Lookup, `pullEdgeMask`, and Orbit-Coverage Soundness -/

-- KeyTree defined above

def packM (m0 m1 m2 m3 : Nat) : Nat :=
  m0 + 32768 * m1 + 1073741824 * m2 + 35184372088832 * m3

def edgeIdxNat (u v : Nat) : Nat :=
  let lo := if u < v then u else v
  let hi := if u < v then v else u
  if lo == 0 then hi - 1
  else if lo == 1 then hi + 3
  else if lo == 2 then hi + 6
  else if lo == 3 then hi + 8
  else 14

lemma edgeIdxNat_lt (u v : Fin 6) : edgeIdxNat u.1 v.1 < 15 := by
  revert u v; decide

def edgeIdxOf (u v : Fin 6) : Fin 15 := ⟨edgeIdxNat u.1 v.1, edgeIdxNat_lt u v⟩

lemma edgeOf_edgeIdxOf (u v : Fin 6) (h : u ≠ v) :
    edgeOf (edgeIdxOf u v) = (u, v) ∨ edgeOf (edgeIdxOf u v) = (v, u) := by
  revert u v h; decide

def tbFast (m k : Nat) : Bool := (m / (2 ^ k)) % 2 == 1

lemma tbFast_eq_testBit (m k : Nat) : tbFast m k = Nat.testBit m k := by
  dsimp [tbFast]
  rw [Nat.testBit_eq_decide_div_mod_eq]
  by_cases h : m / 2 ^ k % 2 = 1 <;> simp [h]

/-- Ultra-fast unrolled pullback of a 15-bit edge mask `m` along `pv : P6`:
    uses ONLY C++ GMP kernel primitives (`Nat.pow`, `Nat.div`, `Nat.mod`, `Nat.beq`, `Nat.add`),
    ZERO `Nat.bitwise` and ZERO `Nat.brecOn`! -/
def pullEdgeMask (pv : P6) (m : Nat) : Nat :=
  let (p0, p1, p2, p3, p4, p5) := pv
  let n0 := p0.1; let n1 := p1.1; let n2 := p2.1; let n3 := p3.1; let n4 := p4.1; let n5 := p5.1
  (if tbFast m (edgeIdxNat n0 n1) then 1 else 0) +
  (if tbFast m (edgeIdxNat n0 n2) then 2 else 0) +
  (if tbFast m (edgeIdxNat n0 n3) then 4 else 0) +
  (if tbFast m (edgeIdxNat n0 n4) then 8 else 0) +
  (if tbFast m (edgeIdxNat n0 n5) then 16 else 0) +
  (if tbFast m (edgeIdxNat n1 n2) then 32 else 0) +
  (if tbFast m (edgeIdxNat n1 n3) then 64 else 0) +
  (if tbFast m (edgeIdxNat n1 n4) then 128 else 0) +
  (if tbFast m (edgeIdxNat n1 n5) then 256 else 0) +
  (if tbFast m (edgeIdxNat n2 n3) then 512 else 0) +
  (if tbFast m (edgeIdxNat n2 n4) then 1024 else 0) +
  (if tbFast m (edgeIdxNat n2 n5) then 2048 else 0) +
  (if tbFast m (edgeIdxNat n3 n4) then 4096 else 0) +
  (if tbFast m (edgeIdxNat n3 n5) then 8192 else 0) +
  (if tbFast m (edgeIdxNat n4 n5) then 16384 else 0)

private lemma testBit_add_ite_pow (a : Nat) (b : Bool) (k i : Nat) (ha : a < 2 ^ k) :
    Nat.testBit (a + (if b then 2 ^ k else 0)) i = (Nat.testBit a i || (b && decide (k = i))) := by
  cases b
  · simp
  · simp only [↓reduceIte, Bool.true_and]
    rcases lt_trichotomy i k with hik | rfl | hki
    · have hne : decide (k = i) = false := by simp; omega
      rw [hne, Bool.or_false]
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
      have hk : 2 ^ k = 2 ^ i * (2 * 2 ^ (k - i - 1)) := by
        rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
      rw [hk, Nat.add_mul_div_left _ _ (Nat.two_pow_pos i)]
      simp [Nat.add_mod]
    · simp only [decide_true, Bool.or_true]
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have hdiv : (a + 2 ^ i) / 2 ^ i = 1 := by
        rw [Nat.add_div_right _ (Nat.two_pow_pos i), Nat.div_eq_of_lt ha]
      simp [hdiv]
    · have hne : decide (k = i) = false := by simp; omega
      rw [hne, Bool.or_false]
      have hlt2 : a + 2 ^ k < 2 ^ i := by
        have h1 : 2 ^ (k + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega)
        have h2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
        omega
      rw [Nat.testBit_lt_two_pow hlt2, Nat.testBit_lt_two_pow (by omega : a < 2 ^ i)]

lemma testBit_pullEdgeMask (pv : P6) (m : Nat) (ei : Fin 15) :
    Nat.testBit (pullEdgeMask pv m) ei.1 =
      Nat.testBit m (edgeIdxOf (applyP6 pv (edgeOf ei).1) (applyP6 pv (edgeOf ei).2)).1 := by
  rcases pv with ⟨p0, p1, p2, p3, p4, p5⟩
  dsimp only [pullEdgeMask]
  let b0 := tbFast m (edgeIdxNat p0.1 p1.1)
  let b1 := tbFast m (edgeIdxNat p0.1 p2.1)
  let b2 := tbFast m (edgeIdxNat p0.1 p3.1)
  let b3 := tbFast m (edgeIdxNat p0.1 p4.1)
  let b4 := tbFast m (edgeIdxNat p0.1 p5.1)
  let b5 := tbFast m (edgeIdxNat p1.1 p2.1)
  let b6 := tbFast m (edgeIdxNat p1.1 p3.1)
  let b7 := tbFast m (edgeIdxNat p1.1 p4.1)
  let b8 := tbFast m (edgeIdxNat p1.1 p5.1)
  let b9 := tbFast m (edgeIdxNat p2.1 p3.1)
  let b10 := tbFast m (edgeIdxNat p2.1 p4.1)
  let b11 := tbFast m (edgeIdxNat p2.1 p5.1)
  let b12 := tbFast m (edgeIdxNat p3.1 p4.1)
  let b13 := tbFast m (edgeIdxNat p3.1 p5.1)
  let b14 := tbFast m (edgeIdxNat p4.1 p5.1)
  have hstep : ∀ (a : Nat) (b : Bool) (v k i : Nat), v = 2 ^ k → a < 2 ^ k →
      Nat.testBit (a + (if b then v else 0)) i = (Nat.testBit a i || (b && decide (k = i))) := by
    intro a b v k i hv ha; subst hv; exact testBit_add_ite_pow a b k i ha
  have hlt : ∀ (a : Nat) (b : Bool) (v k : Nat), v = 2 ^ k → a < 2 ^ k →
      a + (if b then v else 0) < 2 ^ (k + 1) := by
    intro a b v k hv ha; subst hv
    have h2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    cases b <;> simp <;> omega
  have h0 : (if b0 then 1 else 0) < 2 ^ 1 := by split_ifs <;> decide
  have h1 := hlt _ b1 2 1 rfl h0
  have h2 := hlt _ b2 4 2 rfl h1
  have h3 := hlt _ b3 8 3 rfl h2
  have h4 := hlt _ b4 16 4 rfl h3
  have h5 := hlt _ b5 32 5 rfl h4
  have h6 := hlt _ b6 64 6 rfl h5
  have h7 := hlt _ b7 128 7 rfl h6
  have h8 := hlt _ b8 256 8 rfl h7
  have h9 := hlt _ b9 512 9 rfl h8
  have h10 := hlt _ b10 1024 10 rfl h9
  have h11 := hlt _ b11 2048 11 rfl h10
  have h12 := hlt _ b12 4096 12 rfl h11
  have h13 := hlt _ b13 8192 13 rfl h12
  change Nat.testBit
    (((((((((((((((if b0 then 1 else 0) + (if b1 then 2 else 0)) + (if b2 then 4 else 0)) +
      (if b3 then 8 else 0)) + (if b4 then 16 else 0)) + (if b5 then 32 else 0)) +
      (if b6 then 64 else 0)) + (if b7 then 128 else 0)) + (if b8 then 256 else 0)) +
      (if b9 then 512 else 0)) + (if b10 then 1024 else 0)) + (if b11 then 2048 else 0)) +
      (if b12 then 4096 else 0)) + (if b13 then 8192 else 0)) + (if b14 then 16384 else 0)) ei.1 = _
  rw [hstep _ b14 16384 14 _ rfl h13, hstep _ b13 8192 13 _ rfl h12, hstep _ b12 4096 12 _ rfl h11,
      hstep _ b11 2048 11 _ rfl h10, hstep _ b10 1024 10 _ rfl h9, hstep _ b9 512 9 _ rfl h8,
      hstep _ b8 256 8 _ rfl h7, hstep _ b7 128 7 _ rfl h6, hstep _ b6 64 6 _ rfl h5,
      hstep _ b5 32 5 _ rfl h4, hstep _ b4 16 4 _ rfl h3, hstep _ b3 8 3 _ rfl h2,
      hstep _ b2 4 2 _ rfl h1, hstep _ b1 2 1 _ rfl h0]
  have h0_tb : ∀ (b : Bool) (i : Nat), Nat.testBit (if b then 1 else 0) i = (b && decide (0 = i)) := by
    intro b i; cases b
    · simp
    · cases i with
      | zero => decide
      | succ n =>
        have hlt1 : 1 < 2 ^ (n + 1) := by have := Nat.two_pow_pos n; rw [Nat.pow_succ]; omega
        simp [Nat.testBit_lt_two_pow hlt1]
  rw [h0_tb]
  fin_cases ei <;> simp [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14,
    edgeOf, applyP6, edgeIdxOf, tbFast_eq_testBit]

/-- The 15 constant 15-bit PM masks of K_6 (bit `ei` set iff edge `ei` is in PM `p`). -/
def pmMask15 : Fin 15 → Nat
  | ⟨0, _⟩  => 16897 -- (0, 9, 14)
  | ⟨1, _⟩  => 9217  -- (0, 10, 13)
  | ⟨2, _⟩  => 6145  -- (0, 11, 12)
  | ⟨3, _⟩  => 16450 -- (1, 6, 14)
  | ⟨4, _⟩  => 8322  -- (1, 7, 13)
  | ⟨5, _⟩  => 4354  -- (1, 8, 12)
  | ⟨6, _⟩  => 16420 -- (2, 5, 14)
  | ⟨7, _⟩  => 2180  -- (2, 7, 11)
  | ⟨8, _⟩  => 1284  -- (2, 8, 10)
  | ⟨9, _⟩  => 8232  -- (3, 5, 13)
  | ⟨10, _⟩ => 2120  -- (3, 6, 11)
  | ⟨11, _⟩ => 776   -- (3, 8, 9)
  | ⟨12, _⟩ => 4144  -- (4, 5, 12)
  | ⟨13, _⟩ => 1104  -- (4, 6, 10)
  | ⟨14, _⟩ => 656   -- (4, 7, 9)

/-- Fast 15-bit check: does 15-bit edge mask `avail` contain at least one PM of K_6? -/
def hasPM15 (avail : Nat) : Bool :=
  (avail &&& 16897 == 16897) || (avail &&& 9217 == 9217) || (avail &&& 6145 == 6145) ||
  (avail &&& 16450 == 16450) || (avail &&& 8322 == 8322) || (avail &&& 4354 == 4354) ||
  (avail &&& 16420 == 16420) || (avail &&& 2180 == 2180) || (avail &&& 1284 == 1284) ||
  (avail &&& 8232 == 8232) || (avail &&& 2120 == 2120) || (avail &&& 776 == 776) ||
  (avail &&& 4144 == 4144) || (avail &&& 1104 == 1104) || (avail &&& 656 == 656)

/-- 15-bit mask of edges `(r, s)` where `c ∈ S r ∧ c ∈ S s`. -/
def monoAvailMask (S : Fin 6 → Fin 6) (c : Fin 4) : Nat :=
  (List.finRange 15).foldl (fun acc ei =>
    let rs := edgeOf ei
    if inPair (S rs.1) c && inPair (S rs.2) c then setBit acc ei.1 else acc) 0

lemma testBit_monoAvailMask (S : Fin 6 → Fin 6) (c : Fin 4) (ei : Fin 15) :
    Nat.testBit (monoAvailMask S c) ei.1 = (inPair (S (edgeOf ei).1) c && inPair (S (edgeOf ei).2) c) := by
  have hfold : ∀ (L : List (Fin 15)) (init : Nat) (k : Nat),
      Nat.testBit (L.foldl (fun acc e =>
        if inPair (S (edgeOf e).1) c && inPair (S (edgeOf e).2) c then setBit acc e.1 else acc) init) k =
      (Nat.testBit init k || L.any (fun e =>
        (inPair (S (edgeOf e).1) c && inPair (S (edgeOf e).2) c) && decide (k = e.1))) := by
    intro L
    induction L with
    | nil => intro init k; simp
    | cons x xs ih =>
      intro init k
      simp only [List.foldl_cons, List.any_cons]
      rw [ih]
      by_cases hpx : (inPair (S (edgeOf x).1) c && inPair (S (edgeOf x).2) c) = true
      · rw [if_pos hpx, testBit_setBit]; simp [hpx, Bool.or_assoc]
      · simp only [Bool.not_eq_true] at hpx
        rw [if_neg (by simp [hpx])]; simp [hpx]
  dsimp [monoAvailMask]
  rw [hfold, Nat.zero_testBit, Bool.false_or]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨e', _, h1, heq⟩; have : e' = ei := Fin.ext heq.symm; subst this; exact h1
  · intro h1; exact ⟨ei, List.mem_finRange _, h1, rfl⟩

lemma hasPM15_false_imp_not_active (avail mask : Nat) (c : Fin 4)
    (hsub : ∀ ei : Fin 15, Nat.testBit mask (bitPos ei c c) = true → Nat.testBit avail ei.1 = true)
    (hfalse : hasPM15 avail = false) :
    ∀ p : Fin 15, pmActive mask (fun _ => c) p = false := by
  intro p
  by_contra hact
  simp only [Bool.not_eq_false] at hact
  dsimp [pmActive, pmBitPos] at hact
  simp only [Bool.and_eq_true] at hact
  have h0 := hsub (pmEdges p).1 hact.1.1
  have h1 := hsub (pmEdges p).2.1 hact.1.2
  have h2 := hsub (pmEdges p).2.2 hact.2
  have hcheck : ∀ (q : Fin 15),
      Nat.testBit avail (pmEdges q).1.1 = true →
      Nat.testBit avail (pmEdges q).2.1.1 = true →
      Nat.testBit avail (pmEdges q).2.2.1 = true →
      (avail &&& pmMask15 q == pmMask15 q) = true := by
    intro q ha hb hc
    rw [beq_iff_eq]
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and]
    by_cases hm : Nat.testBit (pmMask15 q) i = true
    · rw [hm, Bool.and_true]
      have hmem : i = (pmEdges q).1.1 ∨ i = (pmEdges q).2.1.1 ∨ i = (pmEdges q).2.2.1 := by
        have hlt : pmMask15 q < 2 ^ 15 := (by decide : ∀ x : Fin 15, pmMask15 x < 2 ^ 15) q
        have hi15 : i < 15 := by
          by_contra hge
          have hpow : 2 ^ 15 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega)
          rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt hpow)] at hm
          exact Bool.noConfusion hm
        let fi : Fin 15 := ⟨i, hi15⟩
        have hdec : ∀ (q : Fin 15) (fi : Fin 15),
            Nat.testBit (pmMask15 q) fi.1 = true →
            fi.1 = (pmEdges q).1.1 ∨ fi.1 = (pmEdges q).2.1.1 ∨ fi.1 = (pmEdges q).2.2.1 := by decide
        exact hdec q fi hm
      rcases hmem with rfl | rfl | rfl <;> assumption
    · simp only [Bool.not_eq_true] at hm; rw [hm, Bool.and_false]
  have hhit := hcheck p h0 h1 h2
  dsimp [hasPM15] at hfalse
  fin_cases p <;> simp_all [pmMask15]

/-- Check if all 4 monochromatic colors have at least one active PM in `mask`. -/
def hasAllMonoPMs (mask : Nat) : Bool :=
  (List.finRange 4).all fun c =>
    (List.finRange 15).any fun p => pmActive mask (fun _ => c) p

/-- Deduplicated list of matching masks `matchingOfPM S c p` over `p : Fin 15`. -/
def mOpts (S : Fin 6 → Fin 6) (c : Fin 4) : List Nat :=
  ((List.finRange 15).map (matchingOfPM S c)).eraseDups

/-- Ultra-fast orbit coverage check using pre-evaluated literal `a0..a3`, `o0..o3`,
    15-bit `hasPM15`, and O(1) witness `ValTree` lookup! -/
def checkOrbitCoverage (S : Fin 6 → Fin 6)
    (a0 a1 a2 a3 : Nat) (o0 o1 o2 o3 : List Nat)
    (aut : List (P6 × P4)) (wit : ValTree) (tree : KeyTree) : Bool :=
  (a0 == monoAvailMask S 0) && (a1 == monoAvailMask S 1) &&
  (a2 == monoAvailMask S 2) && (a3 == monoAvailMask S 3) &&
  (o0 == mOpts S 0) && (o1 == mOpts S 1) && (o2 == mOpts S 2) && (o3 == mOpts S 3) &&
  aut.all (fun (pv, pc) =>
    isBijective6 pv && isBijective4 pc &&
    (List.finRange 6).all (fun u =>
      (List.finRange 4).all (fun c => decide (inPair (S (applyP6 pv u)) (applyP4 pc c) = inPair (S u) c)))) &&
  o0.all fun m0 =>
  o1.all fun m1 => if (m0 &&& m1) != 0 then true else
  let m01 := m0 ||| m1
  o2.all fun m2 => if (m01 &&& m2) != 0 then true else
  let m012 := m01 ||| m2
  o3.all fun m3 => if (m012 &&& m3) != 0 then true else
    let used := m012 ||| m3
    let free := 32767 ^^^ used
    if !(hasPM15 (m0 ||| (a0 &&& free)) &&
         hasPM15 (m1 ||| (a1 &&& free)) &&
         hasPM15 (m2 ||| (a2 &&& free)) &&
         hasPM15 (m3 ||| (a3 &&& free))) then true
    else
      match aut[wit.find (packM m0 m1 m2 m3)]? with
      | none => false
      | some (pv, pc) =>
        let M := mkM m0 m1 m2 m3
        let m'0 := pullEdgeMask pv (M (applyP4 pc 0))
        let m'1 := pullEdgeMask pv (M (applyP4 pc 1))
        let m'2 := pullEdgeMask pv (M (applyP4 pc 2))
        let m'3 := pullEdgeMask pv (M (applyP4 pc 3))
        tree.mem (packM m'0 m'1 m'2 m'3)

/-- Verify that every key in `tree` is present in `certs` AND passes `checkTrace`! -/
def treeSubsetOf (t : KeyTree) (keys : KeyTree) : Bool :=
  match t with
  | KeyTree.leaf => true
  | KeyTree.node k l r => keys.mem k && treeSubsetOf l keys && treeSubsetOf r keys

def buildTreeFromList : List (Nat × Nat × Nat × Nat × List Step) → KeyTree
  | [] => KeyTree.leaf
  | (m0, m1, m2, m3, _) :: rest =>
    let rec ins (x : Nat) : KeyTree → KeyTree
      | KeyTree.leaf => KeyTree.node x KeyTree.leaf KeyTree.leaf
      | KeyTree.node k l r =>
        if x == k then KeyTree.node k l r
        else if x < k then KeyTree.node k (ins x l) r
        else KeyTree.node k l (ins x r)
    ins (packM m0 m1 m2 m3) (buildTreeFromList rest)

lemma keyTree_mem_of_mem_certs (certs : List (Nat × Nat × Nat × Nat × List Step))
    (k : Nat) (hmem : (buildTreeFromList certs).mem k = true) :
    ∃ m0 m1 m2 m3 tr, (m0, m1, m2, m3, tr) ∈ certs ∧ packM m0 m1 m2 m3 = k := by
  have hins : ∀ (x : Nat) (t : KeyTree) (y : Nat),
      (buildTreeFromList.ins x t).mem y = true → y = x ∨ t.mem y = true := by
    intro x t
    induction t with
    | leaf =>
      intro y hy
      dsimp [buildTreeFromList.ins, KeyTree.mem] at hy
      split_ifs at hy with h1
      · left; exact beq_iff_eq.mp h1
    | node v l r ihl ihr =>
      intro y hy
      dsimp [buildTreeFromList.ins] at hy
      split_ifs at hy with hxv hlt
      · right; exact hy
      · dsimp [KeyTree.mem] at hy
        split_ifs at hy with hyv hyl
        · right; dsimp [KeyTree.mem]; rw [if_pos hyv]
        · rcases ihl y hy with rfl | hl
          · left; rfl
          · right; dsimp [KeyTree.mem]; rw [if_neg hyv, if_pos hyl]; exact hl
        · right; dsimp [KeyTree.mem]; rw [if_neg hyv, if_neg hyl]; exact hy
      · dsimp [KeyTree.mem] at hy
        split_ifs at hy with hyv hyl
        · right; dsimp [KeyTree.mem]; rw [if_pos hyv]
        · right; dsimp [KeyTree.mem]; rw [if_neg hyv, if_pos hyl]; exact hy
        · rcases ihr y hy with rfl | hr
          · left; rfl
          · right; dsimp [KeyTree.mem]; rw [if_neg hyv, if_neg hyl]; exact hr
  induction certs with
  | nil => simp [buildTreeFromList, KeyTree.mem] at hmem
  | cons hd tl ih =>
    rcases hd with ⟨m0, m1, m2, m3, tr⟩
    dsimp [buildTreeFromList] at hmem
    rcases hins _ _ _ hmem with rfl | htl
    · exact ⟨m0, m1, m2, m3, tr, List.mem_cons_self, rfl⟩
    · rcases ih htl with ⟨a, b, c, d, t, hmem', heq⟩
      exact ⟨a, b, c, d, t, List.mem_cons_of_mem _ hmem', heq⟩

lemma packM_inj {a0 a1 a2 a3 b0 b1 b2 b3 : Nat}
    (ha0 : a0 < 32768) (ha1 : a1 < 32768) (ha2 : a2 < 32768)
    (hb0 : b0 < 32768) (hb1 : b1 < 32768) (hb2 : b2 < 32768)
    (h : packM a0 a1 a2 a3 = packM b0 b1 b2 b3) :
    a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3 := by
  dsimp [packM] at h; omega

lemma pullEdgeMask_lt (pv : P6) (m : Nat) : pullEdgeMask pv m < 32768 := by
  rcases pv with ⟨p0, p1, p2, p3, p4, p5⟩
  dsimp only [pullEdgeMask]
  have hle : ∀ (b : Bool) (v : Nat), (if b then v else 0) ≤ v := by
    intro b v; split_ifs <;> omega
  have := hle (tbFast m (edgeIdxNat p0.1 p1.1)) 1
  have := hle (tbFast m (edgeIdxNat p0.1 p2.1)) 2
  have := hle (tbFast m (edgeIdxNat p0.1 p3.1)) 4
  have := hle (tbFast m (edgeIdxNat p0.1 p4.1)) 8
  have := hle (tbFast m (edgeIdxNat p0.1 p5.1)) 16
  have := hle (tbFast m (edgeIdxNat p1.1 p2.1)) 32
  have := hle (tbFast m (edgeIdxNat p1.1 p3.1)) 64
  have := hle (tbFast m (edgeIdxNat p1.1 p4.1)) 128
  have := hle (tbFast m (edgeIdxNat p1.1 p5.1)) 256
  have := hle (tbFast m (edgeIdxNat p2.1 p3.1)) 512
  have := hle (tbFast m (edgeIdxNat p2.1 p4.1)) 1024
  have := hle (tbFast m (edgeIdxNat p2.1 p5.1)) 2048
  have := hle (tbFast m (edgeIdxNat p3.1 p4.1)) 4096
  have := hle (tbFast m (edgeIdxNat p3.1 p5.1)) 8192
  have := hle (tbFast m (edgeIdxNat p4.1 p5.1)) 16384
  omega

lemma stateSound_pullback {F : Type*} [Field F]
    (W : WeightsN 6 4 F) (S : Fin 6 → Fin 6) (M : Fin 4 → Nat)
    (hs : StateSound W (fastInitMask S M) (fastInitForced M))
    (pv4 : P6) (pc4 : P4) (hpv : isBijective6 pv4 = true) (hpc : isBijective4 pc4 = true)
    (hS_inv : ∀ u c, inPair (S (applyP6 pv4 u)) (applyP4 pc4 c) = inPair (S u) c)
    (hdisj : ∀ c1 c2 : Fin 4, c1 ≠ c2 → (M c1 &&& M c2) = 0) :
    let pv := toPerm6 pv4 hpv
    let pc := toPerm4 pc4 hpc
    let M' : Fin 4 → Nat := fun c => pullEdgeMask pv4 (M (applyP4 pc4 c))
    StateSound (relabelW W pv pc) (fastInitMask S M') (fastInitForced M') := by
  intro pv pc M'
  -- Helper: pull back StateSound entry by entry using edgeOf_edgeIdxOf!
  have hbit_M : ∀ (c : Fin 4) (ei : Fin 15),
      Nat.testBit (M' c) ei.1 = Nat.testBit (M (pc c)) (edgeIdxOf (pv (edgeOf ei).1) (pv (edgeOf ei).2)).1 := by
    intro c ei; exact testBit_pullEdgeMask pv4 (M (applyP4 pc4 c)) ei
  have hW_eq : ∀ (ei : Fin 15) (a b : Fin 4),
      let ej := edgeIdxOf (pv (edgeOf ei).1) (pv (edgeOf ei).2)
      (relabelW W pv pc (mkEdge (edgeOf ei).1 (edgeOf ei).2 a b) =
        W (mkEdge (edgeOf ej).1 (edgeOf ej).2 (pc a) (pc b)) ∧ edgeOf ej = (pv (edgeOf ei).1, pv (edgeOf ei).2)) ∨
      (relabelW W pv pc (mkEdge (edgeOf ei).1 (edgeOf ei).2 a b) =
        W (mkEdge (edgeOf ej).1 (edgeOf ej).2 (pc b) (pc a)) ∧ edgeOf ej = (pv (edgeOf ei).2, pv (edgeOf ei).1)) := by
    intro ei a b
    have hne : pv (edgeOf ei).1 ≠ pv (edgeOf ei).2 := fun h => edgeOf_ne ei (pv.injective h)
    rw [relabelW_mkEdge W pv pc _ _ a b (edgeOf_ne ei)]
    rcases edgeOf_edgeIdxOf (pv (edgeOf ei).1) (pv (edgeOf ei).2) hne with h1 | h2
    · left; refine ⟨?_, h1⟩; rw [h1]
    · right; refine ⟨?_, h2⟩; rw [h2, KrennGu.mkEdge_symm _ _ _ _ hne]
  -- Helper: M' c1 and M' c2 are also disjoint!
  have hM'_disj : ∀ (c1 c2 : Fin 4) (ei : Fin 15), c1 ≠ c2 →
      Nat.testBit (M' c1) ei.1 = true → Nat.testBit (M' c2) ei.1 = false := by
    intro c1 c2 ei h12 h1
    rw [hbit_M] at h1 ⊢
    have hpc12 : pc c1 ≠ pc c2 := fun h => h12 (pc.injective h)
    have hd := congrArg (fun n => Nat.testBit n (edgeIdxOf (pv (edgeOf ei).1) (pv (edgeOf ei).2)).1)
      (hdisj (pc c1) (pc c2) hpc12)
    rw [Nat.testBit_and, Nat.zero_testBit, h1, Bool.true_and] at hd
    exact hd
  constructor
  · -- mask = false → relabelW = 0
    intro ei a b htb
    rw [testBit_fastInitMask, initMask, testBit_packBits] at htb
    dsimp [initMaskBit] at htb
    let ej := edgeIdxOf (pv (edgeOf ei).1) (pv (edgeOf ei).2)
    -- Case split on whether ej is in M (pc c) for some c
    have hfrom : ∀ (c : Fin 4), Nat.testBit (M' c) ei.1 = true → (a, b) ≠ (c, c) →
        relabelW W pv pc (mkEdge (edgeOf ei).1 (edgeOf ei).2 a b) = 0 := by
      intro c hc hab
      rw [hbit_M] at hc
      have hpc_ne : (pc a, pc b) ≠ (pc c, pc c) := fun h =>
        hab (Prod.ext (pc.injective (congrArg Prod.fst h)) (pc.injective (congrArg Prod.snd h)))
      have hpc_ne' : (pc b, pc a) ≠ (pc c, pc c) := fun h =>
        hab (Prod.ext (pc.injective (congrArg Prod.snd h)) (pc.injective (congrArg Prod.fst h)))
      have hzero : ∀ x y : Fin 4, (x, y) ≠ (pc c, pc c) → W (mkEdge (edgeOf ej).1 (edgeOf ej).2 x y) = 0 := by
        intro x y hxy
        apply hs.1 ej x y
        rw [testBit_fastInitMask, initMask, testBit_packBits]
        dsimp [initMaskBit]
        have hdisj_ej : ∀ d : Fin 4, d ≠ pc c → Nat.testBit (M d) ej.1 = false := by
          intro d hd
          have h0 := congrArg (fun n => Nat.testBit n ej.1) (hdisj d (pc c) hd)
          rw [Nat.testBit_and, Nat.zero_testBit, hc, Bool.and_true] at h0; exact h0
        generalize hpc_c : pc c = d
        rw [hpc_c] at hc hxy hdisj_ej
        fin_cases d <;> dsimp only at hc hxy hdisj_ej
        · have hc' : Nat.testBit (M 0) ej.1 = true := hc
          rw [if_pos hc']; exact decide_eq_false (fun ⟨h1, h2⟩ => hxy (Prod.ext h1 h2))
        · have hc' : Nat.testBit (M 1) ej.1 = true := hc
          rw [if_neg (by rw [hdisj_ej 0 (by decide)]; decide),
              if_pos hc']; exact decide_eq_false (fun ⟨h1, h2⟩ => hxy (Prod.ext h1 h2))
        · have hc' : Nat.testBit (M 2) ej.1 = true := hc
          rw [if_neg (by rw [hdisj_ej 0 (by decide)]; decide),
              if_neg (by rw [hdisj_ej 1 (by decide)]; decide),
              if_pos hc']; exact decide_eq_false (fun ⟨h1, h2⟩ => hxy (Prod.ext h1 h2))
        · have hc' : Nat.testBit (M 3) ej.1 = true := hc
          rw [if_neg (by rw [hdisj_ej 0 (by decide)]; decide),
              if_neg (by rw [hdisj_ej 1 (by decide)]; decide),
              if_neg (by rw [hdisj_ej 2 (by decide)]; decide),
              if_pos hc']; exact decide_eq_false (fun ⟨h1, h2⟩ => hxy (Prod.ext h1 h2))
      rcases hW_eq ei a b with ⟨heq, _⟩ | ⟨heq, _⟩
      · rw [heq]; exact hzero (pc a) (pc b) hpc_ne
      · rw [heq]; exact hzero (pc b) (pc a) hpc_ne'
    split at htb
    · rename_i h0; simp only [decide_eq_false_iff_not] at htb
      exact hfrom 0 h0 (fun h => htb ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩)
    · split at htb
      · rename_i h1; simp only [decide_eq_false_iff_not] at htb
        exact hfrom 1 h1 (fun h => htb ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩)
      · split at htb
        · rename_i h2; simp only [decide_eq_false_iff_not] at htb
          exact hfrom 2 h2 (fun h => htb ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩)
        · split at htb
          · rename_i h3; simp only [decide_eq_false_iff_not] at htb
            exact hfrom 3 h3 (fun h => htb ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩)
          · rename_i h0 h1 h2 h3
            -- Not in any M' c, hence ej is not in any M d!
            have hnotM : ∀ d : Fin 4, Nat.testBit (M d) ej.1 = false := by
              intro d
              have hinv : d = pc (pc.symm d) := (pc.apply_symm_apply d).symm
              rw [hinv, ← hbit_M]
              generalize hsd : pc.symm d = s
              fin_cases s
              · exact Bool.eq_false_iff.mpr h0
              · exact Bool.eq_false_iff.mpr h1
              · exact Bool.eq_false_iff.mpr h2
              · exact Bool.eq_false_iff.mpr h3
            rcases hW_eq ei a b with ⟨heq, hej⟩ | ⟨heq, hej⟩
            · rw [heq]
              apply hs.1 ej (pc a) (pc b)
              rw [testBit_fastInitMask, initMask, testBit_packBits]
              dsimp [initMaskBit]
              rw [if_neg (by rw [hnotM 0]; decide), if_neg (by rw [hnotM 1]; decide),
                  if_neg (by rw [hnotM 2]; decide), if_neg (by rw [hnotM 3]; decide), hej]
              change (inPair (S (applyP6 pv4 (edgeOf ei).1)) (applyP4 pc4 a) &&
                      inPair (S (applyP6 pv4 (edgeOf ei).2)) (applyP4 pc4 b)) = false
              rw [hS_inv, hS_inv]; exact htb
            · rw [heq]
              apply hs.1 ej (pc b) (pc a)
              rw [testBit_fastInitMask, initMask, testBit_packBits]
              dsimp [initMaskBit]
              rw [if_neg (by rw [hnotM 0]; decide), if_neg (by rw [hnotM 1]; decide),
                  if_neg (by rw [hnotM 2]; decide), if_neg (by rw [hnotM 3]; decide), hej]
              change (inPair (S (applyP6 pv4 (edgeOf ei).2)) (applyP4 pc4 b) &&
                      inPair (S (applyP6 pv4 (edgeOf ei).1)) (applyP4 pc4 a)) = false
              rw [hS_inv, hS_inv, Bool.and_comm]; exact htb
  · -- forced = true → relabelW ≠ 0
    intro ei a b htb
    rw [testBit_fastInitForced, initForced, testBit_packBits] at htb
    dsimp [initForcedBit] at htb
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at htb
    have hnz : ∀ c : Fin 4, Nat.testBit (M' c) ei.1 = true →
        relabelW W pv pc (mkEdge (edgeOf ei).1 (edgeOf ei).2 c c) ≠ 0 := by
      intro c hc
      rw [hbit_M] at hc
      let ej := edgeIdxOf (pv (edgeOf ei).1) (pv (edgeOf ei).2)
      have hw_nz : W (mkEdge (edgeOf ej).1 (edgeOf ej).2 (pc c) (pc c)) ≠ 0 := by
        apply hs.2 ej (pc c) (pc c)
        rw [testBit_fastInitForced, initForced, testBit_packBits]
        dsimp [initForcedBit]
        generalize hpc_c : pc c = d
        rw [hpc_c] at hc
        fin_cases d <;> (dsimp only at hc; simp; exact hc)
      rcases hW_eq ei c c with ⟨heq, _⟩ | ⟨heq, _⟩ <;> rwa [heq]
    rcases htb with ((⟨h0, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩) | ⟨h2, rfl, rfl⟩) | ⟨h3, rfl, rfl⟩
    · exact hnz 0 h0
    · exact hnz 1 h1
    · exact hnz 2 h2
    · exact hnz 3 h3

/-- **Class Refutation Soundness Theorem**:
    If `checkOrbitCoverage S aut (buildTreeFromList certs) = true` AND every `(m0, m1, m2, m3, tr) ∈ certs`
    passes `checkTrace (fastInitMask S (mkM m0 m1 m2 m3)) (fastInitForced (mkM m0 m1 m2 m3)) tr = true`
    (with `m_i < 32768`), then NO solution `W` of `EqSystemN 6 4 W` can have Pure-Core `S`! -/
theorem checkClass_sound {F : Type*} [Field F]
    (W : WeightsN 6 4 F) (hW : EqSystemN 6 4 W)
    (S : Fin 6 → Fin 6) (v_of : Fin 6 → Fin 4 → Fin 6)
    (hpure : ∀ u c, inPair (S u) c = false →
      v_of u c ≠ u ∧
      W (mkEdge u (v_of u c) c c) ≠ 0 ∧
      (∀ a b, (a, b) ≠ (c, c) → W (mkEdge u (v_of u c) a b) = 0) ∧
      (∀ x ≠ u, x ≠ v_of u c → ∀ b, W (mkEdge u x c b) = 0))
    (a0 a1 a2 a3 : Nat) (o0 o1 o2 o3 : List Nat)
    (aut : List (P6 × P4))
    (wit : ValTree)
    (certs : List (Nat × Nat × Nat × Nat × List Step))
    (hcov : checkOrbitCoverage S a0 a1 a2 a3 o0 o1 o2 o3 aut wit (buildTreeFromList certs) = true)
    (hcerts : certs.all (fun ⟨m0, m1, m2, m3, tr⟩ =>
      decide (m0 < 32768 ∧ m1 < 32768 ∧ m2 < 32768) &&
      checkTrace (fastInitMask S (mkM m0 m1 m2 m3)) (fastInitForced (mkM m0 m1 m2 m3)) tr) = true) :
    False := by
  obtain ⟨P, hdisj, hs_init⟩ := pureCore_stateSound W hW S v_of hpure
  let M : Fin 4 → Nat := fun c => matchingOfPM S c (P c)
  have hs : StateSound W (fastInitMask S M) (fastInitForced M) := stateSound_fastInit W S M hs_init
  -- Unpack hcov
  dsimp [checkOrbitCoverage] at hcov
  simp only [Bool.and_eq_true, beq_iff_eq] at hcov
  rcases hcov with ⟨⟨⟨⟨⟨⟨⟨⟨⟨ha0, ha1⟩, ha2⟩, ha3⟩, ho0⟩, ho1⟩, ho2⟩, ho3⟩, haut_ok⟩, hloop⟩
  subst ha0; subst ha1; subst ha2; subst ha3; subst ho0; subst ho1; subst ho2; subst ho3
  -- M c ∈ mOpts S c for all c
  have hM_mem : ∀ c : Fin 4, M c ∈ mOpts S c := by
    intro c; dsimp [mOpts, M]
    rw [List.mem_eraseDups]
    exact List.mem_map.mpr ⟨P c, List.mem_finRange _, rfl⟩
  have hstep := List.all_eq_true.mp (List.all_eq_true.mp hloop (M 0) (hM_mem 0)) (M 1) (hM_mem 1)
  have hd01 : ((M 0 &&& M 1) != 0) = false := by
    dsimp only [M]; rw [hdisj 0 1 (by decide)]; rfl
  rw [if_neg (by simp [hd01])] at hstep
  have hstep := List.all_eq_true.mp hstep (M 2) (hM_mem 2)
  have hd012 : (((M 0 ||| M 1) &&& M 2) != 0) = false := by
    have : (M 0 ||| M 1) &&& M 2 = 0 := by
      apply Nat.eq_of_testBit_eq; intro i
      simp only [Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit]
      have h02 := congrArg (fun n => Nat.testBit n i) (hdisj 0 2 (by decide))
      have h12 := congrArg (fun n => Nat.testBit n i) (hdisj 1 2 (by decide))
      simp only [Nat.testBit_and, Nat.zero_testBit] at h02 h12
      dsimp only [M]
      cases h2 : Nat.testBit (matchingOfPM S 2 (P 2)) i
      · simp
      · simp [h2] at h02 h12; simp [h02, h12]
    simp [this]
  rw [if_neg (by simp [hd012])] at hstep
  have hstep := List.all_eq_true.mp hstep (M 3) (hM_mem 3)
  have hd0123 : (((M 0 ||| M 1 ||| M 2) &&& M 3) != 0) = false := by
    have : (M 0 ||| M 1 ||| M 2) &&& M 3 = 0 := by
      apply Nat.eq_of_testBit_eq; intro i
      simp only [Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit]
      have h03 := congrArg (fun n => Nat.testBit n i) (hdisj 0 3 (by decide))
      have h13 := congrArg (fun n => Nat.testBit n i) (hdisj 1 3 (by decide))
      have h23 := congrArg (fun n => Nat.testBit n i) (hdisj 2 3 (by decide))
      simp only [Nat.testBit_and, Nat.zero_testBit] at h03 h13 h23
      dsimp only [M]
      cases h3 : Nat.testBit (matchingOfPM S 3 (P 3)) i
      · simp
      · simp [h3] at h03 h13 h23; simp [h03, h13, h23]
    simp [this]
  rw [if_neg (by simp [hd0123])] at hstep
  -- Case 1: Depth-0 dead via fast 15-bit hasPM15!
  let used := M 0 ||| M 1 ||| M 2 ||| M 3
  let free := 32767 ^^^ used
  have hsub_avail : ∀ (c : Fin 4) (ei : Fin 15),
      Nat.testBit (fastInitMask S M) (bitPos ei c c) = true →
      Nat.testBit (M c ||| (monoAvailMask S c &&& free)) ei.1 = true := by
    intro c ei htb
    rw [testBit_fastInitMask, initMask, testBit_packBits] at htb
    dsimp [initMaskBit] at htb
    rw [Nat.testBit_or, Nat.testBit_and, testBit_monoAvailMask]
    have hfree_bit : Nat.testBit free ei.1 =
        !(Nat.testBit (M 0) ei.1 || Nat.testBit (M 1) ei.1 || Nat.testBit (M 2) ei.1 || Nat.testBit (M 3) ei.1) := by
      dsimp [free, used]
      have h32 : Nat.testBit 32767 ei.1 = true := (by decide : ∀ x : Fin 15, Nat.testBit 32767 x.1 = true) ei
      simp [Nat.testBit_xor, Nat.testBit_or, h32]
    rw [hfree_bit]
    split at htb
    · rename_i h0; simp only [decide_eq_true_eq] at htb; rcases htb with ⟨rfl, _⟩; simp [h0]
    · split at htb
      · rename_i h1; simp only [decide_eq_true_eq] at htb; rcases htb with ⟨rfl, _⟩; simp [h1]
      · split at htb
        · rename_i h2; simp only [decide_eq_true_eq] at htb; rcases htb with ⟨rfl, _⟩; simp [h2]
        · split at htb
          · rename_i h3; simp only [decide_eq_true_eq] at htb; rcases htb with ⟨rfl, _⟩; simp [h3]
          · rename_i h0 h1 h2 h3
            simp only [Bool.not_eq_true] at h0 h1 h2 h3
            simp [h0, h1, h2, h3, htb]
  by_cases hmono : (hasPM15 (M 0 ||| (monoAvailMask S 0 &&& free)) &&
                    hasPM15 (M 1 ||| (monoAvailMask S 1 &&& free)) &&
                    hasPM15 (M 2 ||| (monoAvailMask S 2 &&& free)) &&
                    hasPM15 (M 3 ||| (monoAvailMask S 3 &&& free))) = false
  · simp only [Bool.and_eq_false_iff] at hmono
    have hcontra : ∀ c : Fin 4, hasPM15 (M c ||| (monoAvailMask S c &&& free)) = false → False := by
      intro c hc_false
      have htr : checkTrace (fastInitMask S M) (fastInitForced M) [Step.contraMono c] = true := by
        simp only [checkTrace, List.all_eq_true, Bool.not_eq_true']
        intro p _
        exact hasPM15_false_imp_not_active _ (fastInitMask S M) c (hsub_avail c) hc_false p
      exact checkTrace_sound W hW [Step.contraMono c] (fastInitMask S M) (fastInitForced M) hs htr
    rcases hmono with ((h0 | h1) | h2) | h3
    · exact hcontra 0 h0
    · exact hcontra 1 h1
    · exact hcontra 2 h2
    · exact hcontra 3 h3
  · -- Case 2: Mapped by witness (pv4, pc4) ∈ aut into buildTreeFromList certs!
    simp only [Bool.not_eq_false] at hmono
    dsimp only [free, used] at hmono
    rw [if_neg (by simp [hmono])] at hstep
    cases hget : aut[wit.find (packM (M 0) (M 1) (M 2) (M 3))]? with
    | none => simp [hget] at hstep
    | some p =>
      rcases p with ⟨pv4, pc4⟩
      simp only [hget] at hstep
      have hMeq : mkM (M 0) (M 1) (M 2) (M 3) = M := by ext c; fin_cases c <;> rfl
      rw [hMeq] at hstep
      have haut_mem : (pv4, pc4) ∈ aut := List.mem_of_getElem? hget
      have htree_mem := hstep
      have hok := (List.all_eq_true.mp haut_ok) (pv4, pc4) haut_mem
      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hok
      rcases hok with ⟨⟨hpv, hpc⟩, hS_inv⟩
      have hS_inv' : ∀ u c, inPair (S (applyP6 pv4 u)) (applyP4 pc4 c) = inPair (S u) c :=
        fun u c => hS_inv u (List.mem_finRange u) c (List.mem_finRange c)
      -- Obtain the matching certificate in certs!
      obtain ⟨c0, c1, c2, c3, tr, hcert_mem, hpack_eq⟩ :=
        keyTree_mem_of_mem_certs certs _ htree_mem
      have hcert_ok := (List.all_eq_true.mp hcerts) (c0, c1, c2, c3, tr) hcert_mem
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcert_ok
      rcases hcert_ok with ⟨⟨hc0, hc1, hc2⟩, htr_ok⟩
      have hEq4 := packM_inj hc0 hc1 hc2
        (pullEdgeMask_lt pv4 _) (pullEdgeMask_lt pv4 _) (pullEdgeMask_lt pv4 _) hpack_eq
      rcases hEq4 with ⟨e0, e1, e2, e3⟩
      let pv := toPerm6 pv4 hpv
      let pc := toPerm4 pc4 hpc
      let M' : Fin 4 → Nat := fun c => pullEdgeMask pv4 (M (applyP4 pc4 c))
      have hM'_eq : mkM c0 c1 c2 c3 = M' := by
        ext c; fin_cases c
        · exact e0
        · exact e1
        · exact e2
        · exact e3
      rw [hM'_eq] at htr_ok
      have hW' : EqSystemN 6 4 (relabelW W pv pc) := eqSystemN_6_4_relabel W pv pc hW
      have hs' : StateSound (relabelW W pv pc) (fastInitMask S M') (fastInitForced M') :=
        stateSound_pullback W S M hs pv4 pc4 hpv hpc hS_inv' hdisj
      exact checkTrace_sound (relabelW W pv pc) hW' tr (fastInitMask S M') (fastInitForced M') hs' htr_ok


end KrennGu.NoGo64


