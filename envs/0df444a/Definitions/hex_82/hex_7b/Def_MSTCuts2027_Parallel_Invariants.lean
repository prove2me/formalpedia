-- Prove2me | Definitions.hex_82.hex_7b.Def_MSTCuts2027_Parallel_Invariants
-- name    : MSTCuts2027_Parallel_Invariants
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T17:57:30.544901+00:00
-- url     : https://prove2.me/theorems/827b0aa9-f191-470c-b903-4a648de51abc
-- title:
--   Memory regions, owners, the invariant of Appendix D, and recursion-tree facts for Algorithm 4
-- statement:
--   Vocabulary and structural facts for the analysis of the programs of Algorithms 1, 2, 4 and 8 of Baswana–Roy.
--
--   1. **Address expressions.** Each address expression of the programs (table entry $M(u,v)$, vertex array, recursion-tree cell, cut slot, rounds cell, real value cell) evaluates to the intended address, reading only cell $0$, whenever its arguments are at most $n$ and the word size is at least $(n+2)^6$.
--   2. **Regions and owners.** The regions of the memory layout are disjoint, each address map is injective, and every table, tree, cut, rounds and value cell has an owner vertex (its first index). Cell $0$ and the vertex array have no owner.
--   3. **The invariant of Appendix D, strengthened.** `GoodEntry F σ T u v` says that $M(u,v)$ and $M(v,u)$ hold the same pointer to the cut slot of a pair of $T$, that the cut there is a $(u,v)$-mincut, and that both real cells of the pair hold $\lambda_1(u,v)$. `Good F σ S` asks this for all distinct $u,v\in S$ with $T=S$. The invariant depends only on cells owned by $S$.
--   4. **Cuts.** $\lambda_1(u,v)=F(C)$ for any $(u,v)$-mincut $C$, mincuts exist for $u\ne v$, and being a mincut is symmetric in $u,v$.
--   5. **Rounds.** Round $j$ of $T(x)$ has $\lceil s/2^j\rceil$ entries; it has one entry exactly when $j\ge\lceil\log_2 s\rceil$.
--   6. **Recursion trees.** In a tree built up to round $J\le\lceil\log_2 s\rceil$, entry $i$ of round $j$ is the vertex of a leaf with index in $[i2^j,(i+1)2^j)$, so entries of one round are distinct. A built tree stays built in any memory that agrees on its tree cells, the table and the cut store.
--
--   The definitions are used to state exclusive-write (footprint) conditions of the program's procedures.
-- source:
--   Baswana–Roy, Using MSTs to Compute All-Pairs Mincuts and Beyond ..., STOC 2027 submission #21, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/21.pdf, Appendix D (printed p. 22: array M, invariant, recursion tree T(x)) and Appendix E (printed pp. 24–25)

import Mathlib
import Definitions.hex_0c.hex_ab.Def_MSTCuts2027_Parallel_ProgramLogic
import Definitions.hex_c6.hex_0f.Def_MSTCuts2027_Parallel_Algorithms

/-!
# Invariants and memory regions for the programs of Algorithms 1, 2, 4 and 8

Baswana–Roy, *Using MSTs to Compute All-Pairs Mincuts and Beyond ...*, STOC 2027 submission #21,
Appendix D (printed p. 22) and Appendix E (printed pp. 24–25). This file provides:
evaluation of the address expressions of the programs; the memory regions (table, vertex array,
recursion trees, cut store, rounds) with their injectivity and the owner vertex of each location;
the strengthened invariant `Good` of Appendix D (symmetric pointers into cut slots of the block);
basic facts on mincuts; the round sizes of the recursion tree `T(x)`; blocks of positions; the
footprint sets used to state exclusive-write conditions; and structural facts on `TreeUpTo`.
-/

namespace MSTCuts2027.Parallel

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

section
variable {R : Type} [LinearOrder R] {n : ℕ} {M : Machine R n} {σ : Store R} {vars : ℕ → ℤ}
  {S : Finset Loc}

theorem evalTo_natAdd {a b : Expr} {x y : ℕ} (ha : EvalTo M σ vars a (x : ℤ) S)
    (hb : EvalTo M σ vars b (y : ℤ) S) (h : x + y ≤ M.wordMax) :
    EvalTo M σ vars (.add a b) ((x + y : ℕ) : ℤ) S := by
  have := evalTo_add ha hb (by rw [← Nat.cast_add, Int.natAbs_natCast]; exact h); push_cast; exact this

theorem evalTo_natMul {a b : Expr} {x y : ℕ} (ha : EvalTo M σ vars a (x : ℤ) S)
    (hb : EvalTo M σ vars b (y : ℤ) S) (h : x * y ≤ M.wordMax) :
    EvalTo M σ vars (.mul a b) ((x * y : ℕ) : ℤ) S := by
  have := evalTo_mul ha hb (by rw [← Nat.cast_mul]; omega); push_cast; exact this

theorem evalTo_natSub {a b : Expr} {x y : ℕ} (ha : EvalTo M σ vars a (x : ℤ) S)
    (hb : EvalTo M σ vars b (y : ℤ) S) (hxy : y ≤ x) (h : x ≤ M.wordMax) :
    EvalTo M σ vars (.sub a b) ((x - y : ℕ) : ℤ) S := by
  have := evalTo_sub ha hb (by omega); rw [Nat.cast_sub hxy]; exact this

theorem evalTo_natDiv {a b : Expr} {x y : ℕ} (ha : EvalTo M σ vars a (x : ℤ) S)
    (hb : EvalTo M σ vars b (y : ℤ) S) (h : x ≤ M.wordMax) :
    EvalTo M σ vars (.div a b) ((x / y : ℕ) : ℤ) S := by
  have := evalTo_div ha hb (by
    rw [← Int.natCast_div, Int.natAbs_natCast]; exact le_trans (Nat.div_le_self x y) h)
  rw [Int.natCast_div]; exact this

theorem evalTo_natConst (k : ℕ) (h : k ≤ M.wordMax) :
    EvalTo M σ vars (.const (k : ℤ)) (k : ℤ) S :=
  evalTo_const _ (by simpa using h)

theorem evalTo_natVar {i k : ℕ} (hv : vars i = (k : ℤ)) (h : k ≤ M.wordMax) :
    EvalTo M σ vars (.var i) (k : ℤ) S := by
  rw [← hv]; exact evalTo_var i (by rw [hv]; simpa using h)

theorem evalTo_natRead {a : Expr} {k m : ℕ} (ha : EvalTo M σ vars a (k : ℤ) S) (hk : k ≤ M.wordMax)
    (hS : Loc.word k ∈ S) (hm : σ.mem k = (m : ℤ)) (hmW : m ≤ M.wordMax) :
    EvalTo M σ vars (.read a) (m : ℤ) S := by
  rw [← hm]; exact evalTo_read ha hk hS (by rw [hm]; simpa using hmW)

end

/-! ## Address expressions -/

section addr
variable {R : Type} [LinearOrder R] {n : ℕ} {M : Machine R n} {σ : Store R} {vars : ℕ → ℤ}
  {S : Finset Loc}

open Prog

theorem pow6_bound {t : ℕ} (h : t ≤ 9 * (n + 1) ^ 4) : t ≤ (n + 2) ^ 6 := by
  nlinarith [Nat.zero_le n, pow_le_pow_left₀ (Nat.zero_le n) (Nat.le_succ n) 4,
    pow_le_pow_left₀ (Nat.zero_le (n+1)) (Nat.le_succ (n+1)) 4]

theorem evalTo_N (h0 : σ.mem 0 = n) (hS : Loc.word 0 ∈ S) (hW : (n + 2) ^ 6 ≤ M.wordMax) :
    EvalTo M σ vars N (n : ℤ) S := by
  have hq : (n+1)^4 = n*n*n*n + 4*(n*n*n) + 6*(n*n) + 4*n + 1 := by ring
  have h1 : n ≤ M.wordMax := le_trans (pow6_bound (by nlinarith [hq])) hW
  exact evalTo_natRead (evalTo_natConst 0 (Nat.zero_le _)) (Nat.zero_le _) hS h0 h1

variable (h0 : σ.mem 0 = n) (hS : Loc.word 0 ∈ S) (hW : (n + 2) ^ 6 ≤ M.wordMax)
include h0 hS hW

theorem evalTo_eTable {eu ev : Expr} {u v : ℕ} (hu : EvalTo M σ vars eu (u : ℤ) S)
    (hv : EvalTo M σ vars ev (v : ℤ) S) (hu' : u ≤ n) (hv' : v ≤ n) :
    EvalTo M σ vars (eTable eu ev) (tableAddr n u v : ℤ) S := by
  have hN := evalTo_N h0 hS hW (vars := vars)
  have b1 : u * n ≤ n * n := Nat.mul_le_mul_right _ hu'
  have bW : ∀ t, t ≤ 9 * (n+1)^4 → t ≤ M.wordMax := fun t ht => le_trans (pow6_bound ht) hW
  have hq : (n+1)^4 = n*n*n*n + 4*(n*n*n) + 6*(n*n) + 4*n + 1 := by ring
  have e1 := evalTo_natMul hu hN (bW _ (by nlinarith [hq]))
  have e2 := evalTo_natAdd (evalTo_natConst 1 (bW _ (by nlinarith [hq]))) e1 (bW _ (by nlinarith [hq]))
  have e3 := evalTo_natAdd e2 hv (bW _ (by nlinarith [hq]))
  exact e3

theorem evalTo_eLam {eu ev : Expr} {u v : ℕ} (hu : EvalTo M σ vars eu (u : ℤ) S)
    (hv : EvalTo M σ vars ev (v : ℤ) S) (hu' : u ≤ n) (hv' : v ≤ n) :
    EvalTo M σ vars (eLam eu ev) (lamAddr n u v : ℤ) S := by
  have hN := evalTo_N h0 hS hW (vars := vars)
  have b1 : u * n ≤ n * n := Nat.mul_le_mul_right _ hu'
  have bW : ∀ t, t ≤ 9 * (n+1)^4 → t ≤ M.wordMax := fun t ht => le_trans (pow6_bound ht) hW
  have hq : (n+1)^4 = n*n*n*n + 4*(n*n*n) + 6*(n*n) + 4*n + 1 := by ring
  have e1 := evalTo_natMul hu hN (bW _ (by nlinarith [hq]))
  exact evalTo_natAdd e1 hv (bW _ (by nlinarith [hq]))

theorem evalTo_eOrd {ei : Expr} {i : ℕ} (hi : EvalTo M σ vars ei (i : ℤ) S) (hi' : i ≤ n) :
    EvalTo M σ vars (eOrd ei) (ordAddr n i : ℤ) S := by
  have hN := evalTo_N h0 hS hW (vars := vars)
  have bW : ∀ t, t ≤ 9 * (n+1)^4 → t ≤ M.wordMax := fun t ht => le_trans (pow6_bound ht) hW
  have hq : (n+1)^4 = n*n*n*n + 4*(n*n*n) + 6*(n*n) + 4*n + 1 := by ring
  have e1 := evalTo_natMul hN hN (bW _ (by nlinarith [hq]))
  have e2 := evalTo_natAdd e1 (evalTo_natConst 1 (bW _ (by nlinarith [hq]))) (bW _ (by nlinarith [hq]))
  exact evalTo_natAdd e2 hi (bW _ (by nlinarith [hq]))

theorem evalTo_eTreeBase : EvalTo M σ vars eTreeBase (treeBase n : ℤ) S := by
  have hN := evalTo_N h0 hS hW (vars := vars)
  have bW : ∀ t, t ≤ 9 * (n+1)^4 → t ≤ M.wordMax := fun t ht => le_trans (pow6_bound ht) hW
  have hq : (n+1)^4 = n*n*n*n + 4*(n*n*n) + 6*(n*n) + 4*n + 1 := by ring
  have e1 := evalTo_natMul hN hN (bW _ (by nlinarith [hq]))
  have e2 := evalTo_natAdd e1 hN (bW _ (by nlinarith [hq]))
  exact evalTo_natAdd e2 (evalTo_natConst 1 (bW _ (by nlinarith [hq]))) (bW _ (by nlinarith [hq]))

theorem evalTo_eTree {ex el ej ei : Expr} {x l j i : ℕ} (hx : EvalTo M σ vars ex (x : ℤ) S)
    (hl : EvalTo M σ vars el (l : ℤ) S) (hj : EvalTo M σ vars ej (j : ℤ) S)
    (hi : EvalTo M σ vars ei (i : ℤ) S) (hx' : x ≤ n) (hl' : l ≤ n) (hj' : j ≤ n) (hi' : i ≤ n) :
    EvalTo M σ vars (eTree ex el ej ei) (treeAddr n x l j i : ℤ) S := by
  have hN := evalTo_N h0 hS hW (vars := vars)
  have bW : ∀ t, t ≤ 9 * (n+1)^4 → t ≤ M.wordMax := fun t ht => le_trans (pow6_bound ht) hW
  have hq : (n+1)^4 = n*n*n*n + 4*(n*n*n) + 6*(n*n) + 4*n + 1 := by ring
  have hb := evalTo_eTreeBase h0 hS hW (vars := vars)
  have b1 : x * n ≤ n * n := Nat.mul_le_mul_right _ hx'
  have b2 : (x * n + l) * n ≤ (n * n + n) * n := Nat.mul_le_mul_right _ (by omega)
  have b3 : ((x * n + l) * n + j) * n ≤ ((n * n + n) * n + n) * n := Nat.mul_le_mul_right _ (by omega)
  have e1 := evalTo_natMul hx hN (bW _ (by nlinarith [hq]))
  have e2 := evalTo_natAdd e1 hl (bW _ (by nlinarith [hq]))
  have e3 := evalTo_natMul e2 hN (bW _ (by nlinarith [hq]))
  have e4 := evalTo_natAdd e3 hj (bW _ (by nlinarith [hq]))
  have e5 := evalTo_natMul e4 hN (bW _ (by nlinarith [hq]))
  have e6 := evalTo_natAdd hb e5 (bW _ (by unfold treeBase; nlinarith [hq]))
  have e7 := evalTo_natAdd e6 hi (bW _ (by unfold treeBase; nlinarith [hq]))
  exact e7

theorem evalTo_eCutBase : EvalTo M σ vars eCutBase (cutBase n : ℤ) S := by
  have hN := evalTo_N h0 hS hW (vars := vars)
  have bW : ∀ t, t ≤ 9 * (n+1)^4 → t ≤ M.wordMax := fun t ht => le_trans (pow6_bound ht) hW
  have hq : (n+1)^4 = n*n*n*n + 4*(n*n*n) + 6*(n*n) + 4*n + 1 := by ring
  have hb := evalTo_eTreeBase h0 hS hW (vars := vars)
  have e1 := evalTo_natMul hN hN (bW _ (by nlinarith [hq]))
  have e2 := evalTo_natMul e1 hN (bW _ (by nlinarith [hq]))
  have e3 := evalTo_natMul e2 hN (bW _ (by nlinarith [hq]))
  exact evalTo_natAdd hb e3 (bW _ (by unfold treeBase; nlinarith [hq]))

theorem evalTo_eCut {ex ey : Expr} {x y : ℕ} (hx : EvalTo M σ vars ex (x : ℤ) S)
    (hy : EvalTo M σ vars ey (y : ℤ) S) (hx' : x ≤ n) (hy' : y ≤ n) :
    EvalTo M σ vars (eCut ex ey) (cutAddr n x y : ℤ) S := by
  have hN := evalTo_N h0 hS hW (vars := vars)
  have bW : ∀ t, t ≤ 9 * (n+1)^4 → t ≤ M.wordMax := fun t ht => le_trans (pow6_bound ht) hW
  have hq : (n+1)^4 = n*n*n*n + 4*(n*n*n) + 6*(n*n) + 4*n + 1 := by ring
  have hb := evalTo_eCutBase h0 hS hW (vars := vars)
  have b1 : x * n ≤ n * n := Nat.mul_le_mul_right _ hx'
  have b2 : (x * n + y) * n ≤ (n * n + n) * n := Nat.mul_le_mul_right _ (by omega)
  have e1 := evalTo_natMul hx hN (bW _ (by nlinarith [hq]))
  have e2 := evalTo_natAdd e1 hy (bW _ (by nlinarith [hq]))
  have e3 := evalTo_natMul e2 hN (bW _ (by nlinarith [hq]))
  exact evalTo_natAdd hb e3 (bW _ (by unfold cutBase treeBase; nlinarith [hq]))

theorem evalTo_eRoundsBase : EvalTo M σ vars eRoundsBase (roundsBase n : ℤ) S := by
  have hN := evalTo_N h0 hS hW (vars := vars)
  have bW : ∀ t, t ≤ 9 * (n+1)^4 → t ≤ M.wordMax := fun t ht => le_trans (pow6_bound ht) hW
  have hq : (n+1)^4 = n*n*n*n + 4*(n*n*n) + 6*(n*n) + 4*n + 1 := by ring
  have hb := evalTo_eCutBase h0 hS hW (vars := vars)
  have e1 := evalTo_natMul hN hN (bW _ (by nlinarith [hq]))
  have e2 := evalTo_natMul e1 hN (bW _ (by nlinarith [hq]))
  exact evalTo_natAdd hb e2 (bW _ (by unfold cutBase treeBase; nlinarith [hq]))

theorem evalTo_eRounds {ex el : Expr} {x l : ℕ} (hx : EvalTo M σ vars ex (x : ℤ) S)
    (hl : EvalTo M σ vars el (l : ℤ) S) (hx' : x ≤ n) (hl' : l ≤ n) :
    EvalTo M σ vars (eRounds ex el) (roundsAddr n x l : ℤ) S := by
  have hN := evalTo_N h0 hS hW (vars := vars)
  have bW : ∀ t, t ≤ 9 * (n+1)^4 → t ≤ M.wordMax := fun t ht => le_trans (pow6_bound ht) hW
  have hq : (n+1)^4 = n*n*n*n + 4*(n*n*n) + 6*(n*n) + 4*n + 1 := by ring
  have hb := evalTo_eRoundsBase h0 hS hW (vars := vars)
  have b1 : x * n ≤ n * n := Nat.mul_le_mul_right _ hx'
  have e1 := evalTo_natMul hx hN (bW _ (by nlinarith [hq]))
  have e2 := evalTo_natAdd hb e1 (bW _ (by unfold roundsBase cutBase treeBase; nlinarith [hq]))
  exact evalTo_natAdd e2 hl (bW _ (by unfold roundsBase cutBase treeBase; nlinarith [hq]))

end addr
end MSTCuts2027.Parallel

namespace MSTCuts2027.Parallel

set_option linter.unusedSectionVars false

/-! ## Memory regions -/

section regions
variable {n : ℕ}

theorem tableAddr_lt {u v : ℕ} (hu : u < n) (hv : v < n) : tableAddr n u v < 1 + n * n := by
  unfold tableAddr; nlinarith

theorem one_le_tableAddr (u v : ℕ) : 1 ≤ tableAddr n u v := by unfold tableAddr; omega

theorem tableAddr_inj {u v u' v' : ℕ} (hv : v < n) (hv' : v' < n)
    (h : tableAddr n u v = tableAddr n u' v') : u = u' ∧ v = v' := by
  unfold tableAddr at h
  have h1 : u * n + v = u' * n + v' := by omega
  have hn : 0 < n := by omega
  have e1 : (u * n + v) / n = u := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hv, zero_add]
  have e2 : (u' * n + v') / n = u' := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hv', zero_add]
  have hu : u = u' := by rw [← e1, ← e2, h1]
  subst hu; exact ⟨rfl, by omega⟩

theorem lamAddr_inj {u v u' v' : ℕ} (hv : v < n) (hv' : v' < n)
    (h : lamAddr n u v = lamAddr n u' v') : u = u' ∧ v = v' := by
  have := tableAddr_inj (n := n) (u := u) (v := v) (u' := u') (v' := v') hv hv'
    (by unfold tableAddr; unfold lamAddr at h; omega)
  exact this

theorem lamAddr_lt {u v : ℕ} (hu : u < n) (hv : v < n) : lamAddr n u v < n * n := by
  unfold lamAddr; nlinarith

theorem ordAddr_ge (i : ℕ) : n * n + 1 ≤ ordAddr n i := by unfold ordAddr; omega

theorem ordAddr_lt {i : ℕ} (hi : i < n) : ordAddr n i < treeBase n := by
  unfold ordAddr treeBase; omega

theorem treeAddr_ge (x l j i : ℕ) : treeBase n ≤ treeAddr n x l j i := by unfold treeAddr; omega

theorem treeAddr_lt {x l j i : ℕ} (hx : x < n) (hl : l < n) (hj : j < n) (hi : i < n) :
    treeAddr n x l j i < cutBase n := by
  unfold treeAddr cutBase
  have h1 : x * n + l < n * n := by nlinarith
  have h2 : (x * n + l) * n + j < n * n * n := by nlinarith
  have h3 : ((x * n + l) * n + j) * n + i < n * n * n * n := by nlinarith
  omega

theorem treeAddr_inj {x l j i x' l' j' i' : ℕ} (hl : l < n) (hj : j < n) (hi : i < n)
    (hl' : l' < n) (hj' : j' < n) (hi' : i' < n)
    (h : treeAddr n x l j i = treeAddr n x' l' j' i') :
    x = x' ∧ l = l' ∧ j = j' ∧ i = i' := by
  unfold treeAddr at h
  have h0 : ((x * n + l) * n + j) * n + i = ((x' * n + l') * n + j') * n + i' := by omega
  have hn : 0 < n := by omega
  have key : ∀ a b a' b' : ℕ, b < n → b' < n → a * n + b = a' * n + b' → a = a' ∧ b = b' := by
    intro a b a' b' hb hb' hab
    have e1 : (a * n + b) / n = a := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hb, zero_add]
    have e2 : (a' * n + b') / n = a' := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hb', zero_add]
    have : a = a' := by rw [← e1, ← e2, hab]
    subst this; exact ⟨rfl, by omega⟩
  obtain ⟨h1, rfl⟩ := key _ _ _ _ hi hi' h0
  obtain ⟨h2, rfl⟩ := key _ _ _ _ hj hj' h1
  obtain ⟨rfl, rfl⟩ := key _ _ _ _ hl hl' h2
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem cutAddr_ge (y z w : ℕ) : cutBase n ≤ cutAddr n y z + w := by unfold cutAddr; omega

theorem cutAddr_lt {y z w : ℕ} (hy : y < n) (hz : z < n) (hw : w < n) :
    cutAddr n y z + w < roundsBase n := by
  unfold cutAddr roundsBase
  have h1 : y * n + z < n * n := by nlinarith
  have h2 : (y * n + z) * n + w < n * n * n := by nlinarith
  omega

theorem cutAddr_add_le {y z : ℕ} (hy : y < n) (hz : z < n) : cutAddr n y z + n ≤ roundsBase n := by
  unfold cutAddr roundsBase
  have h1 : y * n + z < n * n := by nlinarith
  have h2 : (y * n + z) * n + n ≤ n * n * n := by nlinarith
  omega

theorem cutAddr_inj {y z w y' z' w' : ℕ} (hz : z < n) (hw : w < n) (hz' : z' < n) (hw' : w' < n)
    (h : cutAddr n y z + w = cutAddr n y' z' + w') : y = y' ∧ z = z' ∧ w = w' := by
  unfold cutAddr at h
  have h0 : (y * n + z) * n + w = (y' * n + z') * n + w' := by omega
  have hn : 0 < n := by omega
  have key : ∀ a b a' b' : ℕ, b < n → b' < n → a * n + b = a' * n + b' → a = a' ∧ b = b' := by
    intro a b a' b' hb hb' hab
    have e1 : (a * n + b) / n = a := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hb, zero_add]
    have e2 : (a' * n + b') / n = a' := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hb', zero_add]
    have : a = a' := by rw [← e1, ← e2, hab]
    subst this; exact ⟨rfl, by omega⟩
  obtain ⟨h1, rfl⟩ := key _ _ _ _ hw hw' h0
  obtain ⟨rfl, rfl⟩ := key _ _ _ _ hz hz' h1
  exact ⟨rfl, rfl, rfl⟩

theorem roundsAddr_ge (x l : ℕ) : roundsBase n ≤ roundsAddr n x l := by unfold roundsAddr; omega

theorem roundsAddr_lt {x l : ℕ} (hx : x < n) (hl : l < n) : roundsAddr n x l < roundsBase n + n * n := by
  unfold roundsAddr; nlinarith

theorem roundsAddr_inj {x l x' l' : ℕ} (hl : l < n) (hl' : l' < n)
    (h : roundsAddr n x l = roundsAddr n x' l') : x = x' ∧ l = l' := by
  have := tableAddr_inj (n := n) (u := x) (v := l) (u' := x') (v' := l') hl hl'
    (by unfold tableAddr; unfold roundsAddr at h; omega)
  exact this

theorem treeBase_le_cutBase : treeBase n ≤ cutBase n := by unfold cutBase; omega
theorem cutBase_le_roundsBase : cutBase n ≤ roundsBase n := by unfold roundsBase; omega
theorem table_lt_treeBase : 1 + n * n ≤ treeBase n := by unfold treeBase; omega

/-- The vertex owning a location: the first vertex of the table entry, recursion-tree cell, cut
slot, rounds cell or real value cell it lies in. Cell `0` and the vertex array have no owner. -/
def locOwner (n : ℕ) : Loc → Option ℕ
  | .word a =>
    if 1 ≤ a ∧ a < 1 + n * n then some ((a - 1) / n)
    else if treeBase n ≤ a ∧ a < cutBase n then some ((a - treeBase n) / (n * n * n))
    else if cutBase n ≤ a ∧ a < roundsBase n then some ((a - cutBase n) / (n * n))
    else if roundsBase n ≤ a ∧ a < roundsBase n + n * n then some ((a - roundsBase n) / n)
    else none
  | .real a => if a < n * n then some (a / n) else none

/-- The locations owned by the vertices of `S`. -/
def Owned (n : ℕ) (S : Finset (Fin n)) : Set Loc :=
  {l | ∃ x ∈ S, locOwner n l = some (x : ℕ)}

/-- Cell `0` and the vertex array: read-only after the start of Algorithm 4. -/
def SharedLoc (n : ℕ) : Set Loc :=
  {l | l = Loc.word 0 ∨ ∃ i < n, l = Loc.word (ordAddr n i)}

theorem mul_add_div_self {a b : ℕ} (hb : b < n) : (a * n + b) / n = a := by
  have hn : 0 < n := by omega
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hb, zero_add]

theorem locOwner_table {u v : ℕ} (hu : u < n) (hv : v < n) :
    locOwner n (.word (tableAddr n u v)) = some u := by
  have h1 := tableAddr_lt hu hv
  simp only [locOwner, one_le_tableAddr, h1, and_self, if_true]
  congr 1
  unfold tableAddr
  rw [show 1 + u * n + v - 1 = u * n + v by omega]
  exact mul_add_div_self hv

theorem locOwner_lam {u v : ℕ} (hu : u < n) (hv : v < n) :
    locOwner n (.real (lamAddr n u v)) = some u := by
  simp only [locOwner, lamAddr_lt hu hv, if_true]
  exact congrArg some (mul_add_div_self hv)

theorem locOwner_tree {x l j i : ℕ} (hx : x < n) (hl : l < n) (hj : j < n) (hi : i < n) :
    locOwner n (.word (treeAddr n x l j i)) = some x := by
  have h1 := treeAddr_lt hx hl hj hi
  have h2 := treeAddr_ge (n := n) x l j i
  have h3 : ¬ (1 ≤ treeAddr n x l j i ∧ treeAddr n x l j i < 1 + n * n) := by
    have := table_lt_treeBase (n := n); omega
  simp only [locOwner, h3, if_false, h1, h2, and_self, if_true]
  congr 1
  unfold treeAddr
  rw [show treeBase n + ((x * n + l) * n + j) * n + i - treeBase n =
    x * (n * n * n) + ((l * n + j) * n + i) by ring_nf; omega]
  have hlt : (l * n + j) * n + i < n * n * n := by nlinarith
  have hn0 : 0 < n := by omega
  have hn : 0 < n * n * n := by positivity
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hlt, zero_add]

theorem locOwner_cut {y z w : ℕ} (hy : y < n) (hz : z < n) (hw : w < n) :
    locOwner n (.word (cutAddr n y z + w)) = some y := by
  have h1 := cutAddr_lt hy hz hw
  have h2 := cutAddr_ge (n := n) y z w
  have h3 : ¬ (1 ≤ cutAddr n y z + w ∧ cutAddr n y z + w < 1 + n * n) := by
    have := table_lt_treeBase (n := n); have := treeBase_le_cutBase (n := n); omega
  have h4 : ¬ (treeBase n ≤ cutAddr n y z + w ∧ cutAddr n y z + w < cutBase n) := by omega
  simp only [locOwner, h3, h4, if_false, h1, h2, and_self, if_true]
  congr 1
  unfold cutAddr
  rw [show cutBase n + (y * n + z) * n + w - cutBase n = y * (n * n) + (z * n + w) by ring_nf; omega]
  have hlt : z * n + w < n * n := by nlinarith
  have hn0 : 0 < n := by omega
  have hn : 0 < n * n := by positivity
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hlt, zero_add]

theorem locOwner_rounds {x l : ℕ} (hx : x < n) (hl : l < n) :
    locOwner n (.word (roundsAddr n x l)) = some x := by
  have h1 := roundsAddr_lt hx hl
  have h2 := roundsAddr_ge (n := n) x l
  have h3 : ¬ (1 ≤ roundsAddr n x l ∧ roundsAddr n x l < 1 + n * n) := by
    have := table_lt_treeBase (n := n); have := treeBase_le_cutBase (n := n)
    have := cutBase_le_roundsBase (n := n); omega
  have h4 : ¬ (treeBase n ≤ roundsAddr n x l ∧ roundsAddr n x l < cutBase n) := by
    have := cutBase_le_roundsBase (n := n); omega
  have h5 : ¬ (cutBase n ≤ roundsAddr n x l ∧ roundsAddr n x l < roundsBase n) := by omega
  simp only [locOwner, h3, h4, h5, if_false, h1, h2, and_self, if_true]
  congr 1
  unfold roundsAddr
  rw [show roundsBase n + x * n + l - roundsBase n = x * n + l by omega]
  exact mul_add_div_self hl

theorem locOwner_zero : locOwner n (.word 0) = none := by
  have := table_lt_treeBase (n := n); have := treeBase_le_cutBase (n := n)
  have := cutBase_le_roundsBase (n := n)
  simp only [locOwner]
  split_ifs <;> first | rfl | omega

theorem locOwner_ord {i : ℕ} (hi : i < n) : locOwner n (.word (ordAddr n i)) = none := by
  have := table_lt_treeBase (n := n); have := treeBase_le_cutBase (n := n)
  have := cutBase_le_roundsBase (n := n); have := ordAddr_ge (n := n) i
  have := ordAddr_lt hi
  simp only [locOwner]
  split_ifs <;> first | rfl | omega

theorem not_owned_of_shared {S : Finset (Fin n)} {l : Loc} (h : l ∈ SharedLoc n) :
    l ∉ Owned n S := by
  rintro ⟨x, -, hx⟩
  rcases h with rfl | ⟨i, hi, rfl⟩
  · rw [locOwner_zero] at hx; cases hx
  · rw [locOwner_ord hi] at hx; cases hx

theorem owned_disjoint {S T : Finset (Fin n)} (h : Disjoint S T) {l : Loc} (hS : l ∈ Owned n S)
    (hT : l ∈ Owned n T) : False := by
  obtain ⟨x, hx, h1⟩ := hS
  obtain ⟨y, hy, h2⟩ := hT
  rw [h1] at h2
  have : x = y := Fin.ext (Option.some.inj h2)
  subst this
  exact Finset.disjoint_left.1 h hx hy

theorem owned_mono {S T : Finset (Fin n)} (h : S ⊆ T) : Owned n S ⊆ Owned n T := by
  rintro l ⟨x, hx, h1⟩; exact ⟨x, h hx, h1⟩

end regions

/-! ## The invariant of Appendix D, strengthened -/

section good
variable {n : ℕ}

/-- `M(u, v)` and `M(v, u)` both hold the pointer `cutAddr y z` of a cut slot of a pair of `T`, the
cut there is a `(u, v)`-mincut, and both real cells of the pair hold `λ₁(u, v)`. -/
def GoodEntry (F : Finset (Fin n) → ℝ) (σ : Store ℝ) (T : Finset (Fin n)) (u v : Fin n) : Prop :=
  ∃ y ∈ T, ∃ z ∈ T, σ.mem (tableAddr n u v) = (cutAddr n y z : ℤ) ∧
    σ.mem (tableAddr n v u) = (cutAddr n y z : ℤ) ∧
    IsMincut F u v (cutAt n σ.mem (cutAddr n y z)) ∧
    σ.rmem (lamAddr n u v) = lam F u v ∧ σ.rmem (lamAddr n v u) = lam F u v

/-- The invariant for the vertex set `S`: every pair of distinct vertices of `S` is good, with
pointers into slots of pairs of `S`. -/
def Good (F : Finset (Fin n) → ℝ) (σ : Store ℝ) (S : Finset (Fin n)) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, u ≠ v → GoodEntry F σ S u v

/-- `σ'` agrees with `σ` on the locations of `X`. -/
def AgreeOn (σ σ' : Store ℝ) (X : Set Loc) : Prop :=
  ∀ a, (Loc.word a ∈ X → σ'.mem a = σ.mem a) ∧ (Loc.real a ∈ X → σ'.rmem a = σ.rmem a)

theorem GoodEntry.mono {F : Finset (Fin n) → ℝ} {σ : Store ℝ} {T T' : Finset (Fin n)} {u v : Fin n}
    (h : GoodEntry F σ T u v) (hT : T ⊆ T') : GoodEntry F σ T' u v := by
  obtain ⟨y, hy, z, hz, h⟩ := h
  exact ⟨y, hT hy, z, hT hz, h⟩

theorem cutAt_congr {mem mem' : ℕ → ℤ} {p : ℕ} (h : ∀ w < n, mem' (p + w) = mem (p + w)) :
    cutAt n mem' p = cutAt n mem p := by
  ext w; simp [cutAt, h w w.2]

theorem GoodEntry.transfer {F : Finset (Fin n) → ℝ} {σ σ' : Store ℝ} {T : Finset (Fin n)}
    {u v : Fin n} (h : GoodEntry F σ T u v) (hu : u ∈ T) (hv : v ∈ T)
    (hag : AgreeOn σ σ' (Owned n T)) : GoodEntry F σ' T u v := by
  obtain ⟨y, hy, z, hz, h1, h2, h3, h4, h5⟩ := h
  refine ⟨y, hy, z, hz, ?_, ?_, ?_, ?_, ?_⟩
  · rw [(hag _).1 ⟨u, hu, locOwner_table u.2 v.2⟩, h1]
  · rw [(hag _).1 ⟨v, hv, locOwner_table v.2 u.2⟩, h2]
  · rw [cutAt_congr (fun w hw => (hag _).1 ⟨y, hy, locOwner_cut y.2 z.2 hw⟩)]; exact h3
  · rw [(hag _).2 ⟨u, hu, locOwner_lam u.2 v.2⟩, h4]
  · rw [(hag _).2 ⟨v, hv, locOwner_lam v.2 u.2⟩, h5]

theorem Good.transfer {F : Finset (Fin n) → ℝ} {σ σ' : Store ℝ} {S : Finset (Fin n)}
    (h : Good F σ S) (hag : AgreeOn σ σ' (Owned n S)) : Good F σ' S :=
  fun u hu v hv huv => (h u hu v hv huv).transfer hu hv hag

theorem GoodEntry.entryOK {F : Finset (Fin n) → ℝ} {σ : Store ℝ} {T : Finset (Fin n)} {u v : Fin n}
    (h : GoodEntry F σ T u v) : EntryOK F σ u v := by
  obtain ⟨y, -, z, -, h1, -, h3, h4, -⟩ := h
  exact ⟨_, h1, cutAddr_ge y z 0, cutAddr_add_le y.2 z.2, h3, h4⟩

theorem Good.tableOK {F : Finset (Fin n) → ℝ} {σ : Store ℝ} {S : Finset (Fin n)} (h : Good F σ S) :
    TableOK F σ S := fun u hu v hv huv => (h u hu v hv huv).entryOK

end good

end MSTCuts2027.Parallel

namespace MSTCuts2027.Parallel

/-! ## Cuts -/

section cuts
variable {V : Type} [Fintype V] [DecidableEq V]

theorem lam_eq_of_isMincut (F : Finset V → ℝ) {u v : V} {C : Finset V} (hC : IsMincut F u v C) :
    lam F u v = F C := by
  unfold lam
  apply le_antisymm
  · exact csInf_le ((Set.toFinite _).image F).bddBelow ⟨C, hC.1, rfl⟩
  · apply le_csInf (s := F '' {D : Finset V | Separates D u v}) ⟨F C, C, hC.1, rfl⟩
    rintro y ⟨D, hD, rfl⟩
    exact hC.2 D hD

theorem exists_isMincut (F : Finset V → ℝ) {u v : V} (h : u ≠ v) : ∃ C, IsMincut F u v C := by
  classical
  have hs : ({C : Finset V | Separates C u v} : Set (Finset V)).Nonempty := by
    refine ⟨{u}, Or.inl ⟨by simp, by simpa using Ne.symm h⟩⟩
  obtain ⟨C, hC, hm⟩ := Set.exists_min_image _ F (Set.toFinite _) hs
  exact ⟨C, hC, hm⟩

theorem lam_le_of_separates (F : Finset V → ℝ) {u v : V} {C : Finset V} (h : Separates C u v) :
    lam F u v ≤ F C :=
  csInf_le ((Set.toFinite _).image F).bddBelow ⟨C, h, rfl⟩

theorem isMincut_comm (F : Finset V → ℝ) (u v : V) (C : Finset V) :
    IsMincut F u v C ↔ IsMincut F v u C := by
  unfold IsMincut
  simp only [separates_comm C u v]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun C' h => h2 C' ((separates_comm C' v u).1 h |>.symm |> fun _ =>
      (separates_comm C' u v).2 h)⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun C' h => h2 C' ((separates_comm C' u v).1 h)⟩

/-- A cut is a `(u, v)`-mincut iff it separates `u, v` and has value `λ₁(u, v)`. -/
theorem isMincut_iff_lam (F : Finset V → ℝ) {u v : V} (huv : u ≠ v) (C : Finset V) :
    IsMincut F u v C ↔ Separates C u v ∧ F C = lam F u v := by
  constructor
  · intro h; exact ⟨h.1, (lam_eq_of_isMincut F h).symm⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun C' h' => ?_⟩
    rw [h2]; exact lam_le_of_separates F h'

end cuts

theorem mem_cutAt {n : ℕ} (mem : ℕ → ℤ) (p : ℕ) (w : Fin n) : w ∈ cutAt n mem p ↔ mem (p + w) ≠ 0 := by
  simp [cutAt]

/-! ## Rounds of the recursion tree -/

theorem roundSize_eq (s : ℕ) : ∀ j, roundSize s j = (s + 2 ^ j - 1) / 2 ^ j := by
  intro j
  induction j with
  | zero => simp [roundSize]
  | succ j ih =>
    simp only [roundSize, ih]
    have hb : 0 < 2 ^ j := by positivity
    rw [show (s + 2 ^ j - 1) / 2 ^ j + 1 = (s + 2 ^ j - 1 + 2 ^ j) / 2 ^ j by
      rw [Nat.add_div_right _ hb]]
    rw [Nat.div_div_eq_div_mul, pow_succ]
    congr 1
    omega

theorem roundSize_pos {s : ℕ} (hs : 1 ≤ s) (j : ℕ) : 1 ≤ roundSize s j := by
  rw [roundSize_eq]
  apply Nat.le_div_iff_mul_le (by positivity) |>.2
  omega

theorem roundSize_le_self (s : ℕ) : ∀ j, roundSize s j ≤ s := by
  intro j
  induction j with
  | zero => simp [roundSize]
  | succ j ih => simp only [roundSize]; omega

theorem roundSize_succ_le (s j : ℕ) : roundSize s (j + 1) ≤ roundSize s j := by
  simp only [roundSize]; omega

theorem roundSize_eq_one_iff {s : ℕ} (hs : 1 ≤ s) (j : ℕ) : roundSize s j = 1 ↔ Nat.clog 2 s ≤ j := by
  rw [Nat.clog_le_iff_le_pow (by norm_num), roundSize_eq]
  have hb : 0 < 2 ^ j := by positivity
  constructor
  · intro h
    by_contra hc
    push Not at hc
    have : 2 ≤ (s + 2 ^ j - 1) / 2 ^ j := (Nat.le_div_iff_mul_le hb).2 (by omega)
    omega
  · intro h
    apply le_antisymm
    · exact (Nat.div_le_iff_le_mul_add_pred hb).2 (by omega)
    · exact (Nat.le_div_iff_mul_le hb).2 (by omega)

theorem roundSize_clog {s : ℕ} (hs : 1 ≤ s) : roundSize s (Nat.clog 2 s) = 1 :=
  (roundSize_eq_one_iff hs _).2 le_rfl

theorem one_lt_roundSize {s j : ℕ} (hs : 1 ≤ s) (hj : j < Nat.clog 2 s) : 1 < roundSize s j := by
  have h1 := roundSize_pos hs j
  have h2 : roundSize s j ≠ 1 := fun h => by
    have := (roundSize_eq_one_iff hs j).1 h; omega
  omega

theorem clog_lt_self {s : ℕ} (hs : 1 ≤ s) : Nat.clog 2 s < s ∨ s = 1 := by
  rcases Nat.lt_or_ge 1 s with h | h
  · left
    have : s ≤ 2 ^ (s - 1) := by
      have := Nat.lt_two_pow_self (n := s - 1)
      omega
    have := (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).2 this
    omega
  · right; omega

theorem clog_lt_of_le {s n : ℕ} (hs : s ≤ n) (hn : 1 ≤ n) : Nat.clog 2 s < n := by
  have := Nat.clog_mono_right 2 hs
  rcases clog_lt_self hn with h | h
  · omega
  · subst h; simp at this; omega

/-! ## Blocks of positions -/

/-- The vertices `l, l + 1, …, l + s - 1`, in order (those below `n`). -/
def blockList (n l s : ℕ) : List (Fin n) :=
  List.ofFn fun i : Fin (min s (n - l)) => (⟨l + i, by have := i.2; omega⟩ : Fin n)

theorem blockList_length {n l s : ℕ} (h : l + s ≤ n) : (blockList n l s).length = s := by
  simp [blockList]; omega

theorem blockList_getElem {n l s : ℕ} (i : ℕ) (hi : i < (blockList n l s).length) :
    (((blockList n l s)[i] : Fin n) : ℕ) = l + i := by
  simp [blockList]

theorem blockList_nodup (n l s : ℕ) : (blockList n l s).Nodup := by
  unfold blockList
  rw [List.nodup_ofFn]
  intro i j h
  simp only [Fin.mk.injEq] at h
  exact Fin.ext (by omega)

theorem mem_blockList {n l s : ℕ} (v : Fin n) : v ∈ blockList n l s ↔ l ≤ v ∧ (v : ℕ) < l + s := by
  unfold blockList
  rw [List.mem_ofFn]
  constructor
  · rintro ⟨i, rfl⟩; have := i.2; simp; omega
  · rintro ⟨h1, h2⟩
    refine ⟨⟨v - l, by have := v.2; omega⟩, Fin.ext ?_⟩
    simp; omega

/-- The vertex array lists the vertices in order. -/
def IdOrd {n : ℕ} (σ : Store ℝ) : Prop := ∀ i < n, σ.mem (ordAddr n i) = (i : ℤ)

theorem IdOrd.ordOK {n : ℕ} {σ : Store ℝ} (h : IdOrd (n := n) σ) {l s : ℕ} (hls : l + s ≤ n) :
    OrdOK σ l (blockList n l s) := by
  refine ⟨blockList_nodup n l s, by rw [blockList_length hls]; exact hls, fun i hi => ?_⟩
  rw [blockList_getElem]
  rw [blockList_length hls] at hi
  exact_mod_cast h (l + i) (by omega)

end MSTCuts2027.Parallel

namespace MSTCuts2027.Parallel

/-! ## Footprint sets -/

/-- All cells of the recursion trees of `x` towards the block at position `l`. -/
def treeCells (n x l : ℕ) : Set Loc :=
  {ℓ | ∃ j < n, ∃ i < n, ℓ = Loc.word (treeAddr n x l j i)}

/-- The table cells `M(u, v)` for `u ∈ A`, `v ∈ B`. -/
def tableCells (n : ℕ) (A B : Finset (Fin n)) : Set Loc :=
  {ℓ | ∃ u ∈ A, ∃ v ∈ B, ℓ = Loc.word (tableAddr n u v)}

/-- The real value cells of the pairs `(u, v)` for `u ∈ A`, `v ∈ B`. -/
def lamCells (n : ℕ) (A B : Finset (Fin n)) : Set Loc :=
  {ℓ | ∃ u ∈ A, ∃ v ∈ B, ℓ = Loc.real (lamAddr n u v)}

/-- The cells of the cut arrays that the table entries of distinct pairs of `A` point to in `mem`. -/
def ptrCells (n : ℕ) (mem : ℕ → ℤ) (A : Finset (Fin n)) : Set Loc :=
  {ℓ | ∃ u ∈ A, ∃ v ∈ A, u ≠ v ∧ ∃ w < n, ℓ = Loc.word ((mem (tableAddr n u v)).toNat + w)}

/-- The cut slot of the pair `(x, y)`. -/
def slotCells (n x y : ℕ) : Set Loc :=
  {ℓ | ∃ w < n, ℓ = Loc.word (cutAddr n x y + w)}

/-- The cells a `DACAssignMincut` run for `x` towards `B` writes: both table entries and both real
cells of every pair `(x, e)`, `e ∈ B`. -/
def assignCells (n : ℕ) (x : ℕ) (B : Finset (Fin n)) : Set Loc :=
  {ℓ | ∃ e ∈ B, ℓ = Loc.word (tableAddr n x e) ∨ ℓ = Loc.word (tableAddr n e x) ∨
    ℓ = Loc.real (lamAddr n x e) ∨ ℓ = Loc.real (lamAddr n e x)}

/-- The vertices at positions `lo, …, hi - 1`. -/
def blockSet (n lo hi : ℕ) : Finset (Fin n) := (blockList n lo (hi - lo)).toFinset

theorem isReady_of_halts {n : ℕ} {P : Oracle ℝ n} {f : ℕ} {args : List ℤ} {σ : Store ℝ}
    {o : Outcome ℝ} (hσ : IsReady n σ) (h : Halts (machine P) algorithms f args σ o)
    (h0 : Loc.word 0 ∉ o.writes) : IsReady n o.store := by
  refine ⟨by rw [h.frame_mem h0]; exact hσ.1, ?_⟩
  obtain ⟨fuel, b, _, hr⟩ := h
  have hW : 1 ≤ (machine P).wordMax := by
    show 1 ≤ wordBound n; unfold wordBound; exact Nat.one_le_pow _ _ (by omega)
  exact run_wordsOK hW fuel _ σ _ o hr hσ.2

end MSTCuts2027.Parallel

namespace MSTCuts2027.Parallel

/-! ## Recursion trees -/

theorem survivor_cases (mem : ℕ → ℤ) (p x u v : ℕ) :
    survivor mem p x u v = (u : ℤ) ∨ survivor mem p x u v = (v : ℤ) := by
  unfold survivor; split_ifs <;> simp

/-- Every entry of round `j ≤ J` of a tree built up to round `J ≤ ⌈log₂ |L|⌉` is the vertex of a
leaf in its range `[i 2^j, (i + 1) 2^j)`. -/
theorem tree_entries {n : ℕ} {mem : ℕ → ℤ} {x : Fin n} {l : ℕ} {L : List (Fin n)} {J : ℕ}
    (h : TreeUpTo mem x l L J) (hJ : J ≤ Nat.clog 2 L.length) :
    ∀ j ≤ J, ∀ i < roundSize L.length j,
      ∃ k, ∃ hk : k < L.length, i * 2 ^ j ≤ k ∧ k < (i + 1) * 2 ^ j ∧
        mem (treeAddr n x l j i) = ((L[k] : Fin n) : ℕ) := by
  intro j
  induction j with
  | zero =>
    intro _ i hi
    exact ⟨i, hi, by simp, by simp, h.1 i hi⟩
  | succ j ih =>
    intro hj i hi
    have hjJ : j < J := by omega
    have hs : 1 ≤ L.length := by
      rcases Nat.eq_zero_or_pos L.length with h0 | h0
      · rw [h0] at hJ; simp at hJ; omega
      · exact h0
    have hc1 : 1 < roundSize L.length j := one_lt_roundSize hs (by omega)
    set c := roundSize L.length j with hc
    have hi' : i < (c + 1) / 2 := hi
    obtain ⟨hpair, hodd⟩ := h.2 j hjJ
    by_cases h2 : 2 * i + 1 < c
    · obtain ⟨u, v, p, hu, hv, -, hw⟩ := hpair i h2
      obtain ⟨k1, hk1, a1, b1, e1⟩ := ih (by omega) (2 * i) (by omega)
      obtain ⟨k2, hk2, a2, b2, e2⟩ := ih (by omega) (2 * i + 1) h2
      have hp : (2 : ℕ) ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ]; ring
      rcases survivor_cases mem p x u v with hs' | hs'
      · refine ⟨k1, hk1, ?_, ?_, ?_⟩
        · rw [hp]; nlinarith
        · rw [hp]; nlinarith
        · rw [hw, hs', ← hu, e1]
      · refine ⟨k2, hk2, ?_, ?_, ?_⟩
        · rw [hp]; nlinarith
        · rw [hp]; nlinarith
        · rw [hw, hs', ← hv, e2]
    · have hci : 2 * i + 1 = c := by omega
      have hodd' : c % 2 = 1 := by omega
      have hie : i = c / 2 := by omega
      obtain ⟨k, hk, a, b, e⟩ := ih (by omega) (c - 1) (by omega)
      have hp : (2 : ℕ) ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ]; ring
      refine ⟨k, hk, ?_, ?_, ?_⟩
      · rw [hp]; have : c - 1 = 2 * i := by omega
        rw [this] at a; nlinarith
      · rw [hp]; have : c - 1 = 2 * i := by omega
        rw [this] at b; nlinarith
      · rw [hie, hodd hodd' hc1, e]


theorem tree_entry_mem {n : ℕ} {mem : ℕ → ℤ} {x : Fin n} {l : ℕ} {L : List (Fin n)} {J : ℕ}
    (h : TreeUpTo mem x l L J) (hJ : J ≤ Nat.clog 2 L.length) {j i : ℕ} (hj : j ≤ J)
    (hi : i < roundSize L.length j) : ∃ w ∈ L, mem (treeAddr n x l j i) = ((w : ℕ) : ℤ) := by
  obtain ⟨k, hk, -, -, e⟩ := tree_entries h hJ j hj i hi
  exact ⟨L[k], List.getElem_mem hk, e⟩

theorem tree_entries_ne {n : ℕ} {mem : ℕ → ℤ} {x : Fin n} {l : ℕ} {L : List (Fin n)} {J : ℕ}
    (h : TreeUpTo mem x l L J) (hJ : J ≤ Nat.clog 2 L.length) (hL : L.Nodup) {j i i' : ℕ}
    (hj : j ≤ J) (hi : i < roundSize L.length j) (hi' : i' < roundSize L.length j) (hii : i ≠ i') :
    mem (treeAddr n x l j i) ≠ mem (treeAddr n x l j i') := by
  obtain ⟨k, hk, a, b, e⟩ := tree_entries h hJ j hj i hi
  obtain ⟨k', hk', a', b', e'⟩ := tree_entries h hJ j hj i' hi'
  rw [e, e']
  intro heq
  have h1 : L[k] = L[k'] := Fin.ext (by exact_mod_cast heq)
  have h2 : k = k' := (List.Nodup.getElem_inj_iff hL).1 h1
  subst h2
  rcases Nat.lt_or_gt_of_ne hii with hlt | hlt
  · have : (i + 1) * 2 ^ j ≤ i' * 2 ^ j := Nat.mul_le_mul_right _ hlt
    omega
  · have : (i' + 1) * 2 ^ j ≤ i * 2 ^ j := Nat.mul_le_mul_right _ hlt
    omega

theorem TreeUpTo.congr {n : ℕ} {mem mem' : ℕ → ℤ} {x : Fin n} {l : ℕ} {L : List (Fin n)} {J : ℕ}
    (h : TreeUpTo mem x l L J) (hJ : J ≤ Nat.clog 2 L.length) (hL : L.Nodup)
    (hl : l + L.length ≤ n)
    (hptr : ∀ u ∈ L, ∀ v ∈ L, u ≠ v → ∃ p : ℕ, mem (tableAddr n u v) = (p : ℤ) ∧
      cutBase n ≤ p ∧ p + n ≤ roundsBase n)
    (hag : ∀ a, (Loc.word a ∈ treeCells n x l ∨ (1 ≤ a ∧ a < 1 + n * n) ∨
      (cutBase n ≤ a ∧ a < roundsBase n)) → mem' a = mem a) :
    TreeUpTo mem' x l L J := by
  rcases Nat.eq_zero_or_pos L.length with h0 | hs
  · have hJ0 : J = 0 := by rw [h0] at hJ; simpa using hJ
    subst hJ0
    refine ⟨fun i hi => by rw [h0] at hi; omega, fun j hj => by omega⟩
  have hn : 1 ≤ n := by omega
  have hJn : J < n := lt_of_le_of_lt hJ (clog_lt_of_le (by omega) hn)
  have hsz : ∀ j, roundSize L.length j ≤ n := fun j => le_trans (roundSize_le_self _ j) (by omega)
  have htree : ∀ j i, j < n → i < n → mem' (treeAddr n x l j i) = mem (treeAddr n x l j i) :=
    fun j i hj hi => hag _ (Or.inl ⟨j, hj, i, hi, rfl⟩)
  refine ⟨fun i hi => by rw [htree 0 i (by omega) (by omega)]; exact h.1 i hi, fun j hj => ?_⟩
  obtain ⟨hpair, hodd⟩ := h.2 j hj
  refine ⟨fun i hi => ?_, fun h1 h2 => ?_⟩
  · obtain ⟨u, v, p, hu, hv, hp, hw⟩ := hpair i hi
    have hszj := hsz j
    have hszj1 := hsz (j + 1)
    have hrs : roundSize L.length (j + 1) = (roundSize L.length j + 1) / 2 := rfl
    have hne : u ≠ v := by
      intro huv
      have := tree_entries_ne h hJ hL (j := j) (i := 2 * i) (i' := 2 * i + 1) (by omega)
        (by omega) hi (by omega)
      rw [hu, hv, huv] at this; exact this rfl
    have hu' := u.2; have hv' := v.2
    obtain ⟨u0, hu0, hu0e⟩ := tree_entry_mem h hJ (j := j) (i := 2 * i) (by omega) (by omega)
    obtain ⟨v0, hv0, hv0e⟩ := tree_entry_mem h hJ (j := j) (i := 2 * i + 1) (by omega) hi
    have hu0u : u0 = u := Fin.ext (by rw [hu] at hu0e; exact_mod_cast hu0e.symm)
    have hv0v : v0 = v := Fin.ext (by rw [hv] at hv0e; exact_mod_cast hv0e.symm)
    subst hu0u hv0v
    obtain ⟨q, hq, hq1, hq2⟩ := hptr u0 hu0 v0 hv0 hne
    have hpq : p = q := by rw [hp] at hq; exact_mod_cast hq
    subst hpq
    refine ⟨u0, v0, p, ?_, ?_, ?_, ?_⟩
    · rw [htree j (2 * i) (by omega) (by omega)]; exact hu
    · rw [htree j (2 * i + 1) (by omega) (by omega)]; exact hv
    · rw [hag _ (Or.inr (Or.inl ⟨one_le_tableAddr _ _, tableAddr_lt u0.2 v0.2⟩))]; exact hp
    · rw [htree (j + 1) i (by omega) (by omega), hw]
      unfold survivor
      rw [hag (p + x) (Or.inr (Or.inr ⟨by omega, by have := x.2; omega⟩)),
        hag (p + u0) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  · rw [htree (j + 1) _ (by omega) (by have := hsz j; omega),
      htree j _ (by omega) (by have := hsz j; omega)]
    exact hodd h1 h2

theorem GoodEntry.symm {n : ℕ} {F : Finset (Fin n) → ℝ} {σ : Store ℝ} {T : Finset (Fin n)}
    {u v : Fin n} (h : GoodEntry F σ T u v) : GoodEntry F σ T v u := by
  obtain ⟨y, hy, z, hz, h1, h2, h3, h4, h5⟩ := h
  refine ⟨y, hy, z, hz, h2, h1, (isMincut_comm F u v _).1 h3, ?_, ?_⟩
  · rw [h5, lam_comm]
  · rw [h4, lam_comm]

/-- The cells the invariant `Good F σ S` depends on. -/
def goodCells (n : ℕ) (S : Finset (Fin n)) : Set Loc :=
  tableCells n S S ∪ lamCells n S S ∪ {ℓ | ∃ y ∈ S, ∃ z ∈ S, ℓ ∈ slotCells n y z}

theorem GoodEntry.transfer' {n : ℕ} {F : Finset (Fin n) → ℝ} {σ σ' : Store ℝ} {T : Finset (Fin n)}
    {u v : Fin n} (h : GoodEntry F σ T u v) (hu : u ∈ T) (hv : v ∈ T)
    (hag : AgreeOn σ σ' (goodCells n T)) : GoodEntry F σ' T u v := by
  obtain ⟨y, hy, z, hz, h1, h2, h3, h4, h5⟩ := h
  refine ⟨y, hy, z, hz, ?_, ?_, ?_, ?_, ?_⟩
  · rw [(hag _).1 (Or.inl (Or.inl ⟨u, hu, v, hv, rfl⟩)), h1]
  · rw [(hag _).1 (Or.inl (Or.inl ⟨v, hv, u, hu, rfl⟩)), h2]
  · rw [cutAt_congr (fun w hw => (hag _).1 (Or.inr ⟨y, hy, z, hz, w, hw, rfl⟩))]; exact h3
  · rw [(hag _).2 (Or.inl (Or.inr ⟨u, hu, v, hv, rfl⟩)), h4]
  · rw [(hag _).2 (Or.inl (Or.inr ⟨v, hv, u, hu, rfl⟩)), h5]

theorem Good.transfer' {n : ℕ} {F : Finset (Fin n) → ℝ} {σ σ' : Store ℝ} {S : Finset (Fin n)}
    (h : Good F σ S) (hag : AgreeOn σ σ' (goodCells n S)) : Good F σ' S :=
  fun u hu v hv huv => (h u hu v hv huv).transfer' hu hv hag

theorem goodCells_subset_owned {n : ℕ} (S : Finset (Fin n)) : goodCells n S ⊆ Owned n S := by
  rintro ℓ ((⟨u, hu, v, hv, rfl⟩ | ⟨u, hu, v, hv, rfl⟩) | ⟨y, hy, z, hz, w, hw, rfl⟩)
  · exact ⟨u, hu, locOwner_table u.2 v.2⟩
  · exact ⟨u, hu, locOwner_lam u.2 v.2⟩
  · exact ⟨y, hy, locOwner_cut y.2 z.2 hw⟩

end MSTCuts2027.Parallel


