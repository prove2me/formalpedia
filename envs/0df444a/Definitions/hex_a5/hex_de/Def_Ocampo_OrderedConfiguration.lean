-- Prove2me | Definitions.hex_a5.hex_de.Def_Ocampo_OrderedConfiguration
-- name    : Ocampo_OrderedConfiguration
-- status  : Definition
-- author  : @LG
-- created : 2026-12-06T09:42:47.376463+00:00
-- url     : https://prove2.me/theorems/a5debffa-08d2-54d8-a791-56467a02e1de
-- title:
--   Ordered configuration spaces $F_n(M)$ and the strand-deleting maps
-- statement:
--   For a topological space $M$, the ordered configuration space of $n$ distinct ordered points,
--   $$F_n(M) = \{(x_0,\dots,x_{n-1}) \in M^n \mid x_i \neq x_j \text{ for } i \neq j\},$$
--   with the subspace topology of $M^n$ (thesis, Example 1.3.2, pp. 26–27), together with the strand-deleting maps:
--
--   1. `insertIdx` / `insertIdxVal`: the index embedding that re-indexes an $(n-1)$-tuple as an $n$-tuple when a position is inserted at index $j$ (0-based): indices below $j$ are kept, indices $\ge j$ are shifted up by one. `insertIdx_injective` records its injectivity.
--   2. `forgetPoint` / `forgetPointMap`: the map $d_j$ forgetting the $j$-th point of a configuration,
--      $$d_j(x_0,\dots,x_{n-1}) = (x_0,\dots,x_{j-1},x_{j+1},\dots,x_{n-1})$$
--      (thesis equation (1.10), p. 27); `forgetPointMap` packages it as a **continuous** map $F_n(M) \to F_{n-1}(M)$.
--   3. `dropIndex`, `dropMap`, `dropBase`: deleting the first $k$ points of an $m$-point configuration at once, as a **continuous** map $F_m(M) \to F_{m-k}(M)$ — the map that induces the homomorphism $\eta_k$ forgetting the first $k$ strands (thesis, Proposition 2.2.2 and Definition 2.2.4); `dropBase k m p₀` is the image of the base configuration $p_0$.
--
--   **Formalization Note.** Injectivity of both index translations is proved explicitly (`insertIdx_injective`, `dropIndex_injective`); continuity of both deleting maps is proved by `Continuous.subtype_mk` together with `continuous_pi` over the coordinate projections.
-- source:
--   Oscar Eduardo Ocampo Uribe, "Grupos de tranças Brunnianas e grupos de homotopia da esfera S²", PhD thesis, Universidade de São Paulo, 2013, https://scholar.archive.org/work/nil2gnhwfjgflnhznhmtfgjbsa/access/wayback/http://www.teses.usp.br/teses/disponiveis/45/45131/tde-27092013-115220/publico/Oscar_Ocampo_Tese_Doutorado.pdf — Example 1.3.2, pp. 26–27 (definition of $F_{n+1}M$); equation (1.10), p. 27 ($d_j$); Proposition 2.2.2 and Definition 2.2.4 ($\eta_k$, deleting the first $k$ strands).

import Mathlib

/-!
# Ocampo — ordered configuration spaces and the strand-forgetting maps

The ordered configuration space $F_n(M)$ of $n$ distinct, ordered points of a
topological space $M$ (Ocampo's thesis, Example 1.3.2, p. 26–27:
$F_{n+1}M = \{(x_0,\dots,x_n) \in M^{n+1} \mid x_i \neq x_j \text{ for } i \neq j\}$),
together with the geometric maps that delete strands:

* `forgetPoint j` deletes the `j`-th point (0-based):
  $d_i(x_0,\dots,x_n) = (x_0,\dots,x_{i-1},x_{i+1},\dots,x_n)$
  (thesis equation (1.10), p. 27);
* `dropMap k` deletes the first $k$ points at once — the map that induces the
  homomorphism $\eta_k$ forgetting the first $k$ strands.
-/

namespace Ocampo

/-- The ordered configuration space of `n` distinct ordered points of `M`:
the subspace of $M^n$ cut out by the pairwise-distinctness condition. -/
def OrderedConfiguration (n : ℕ) (M : Type) [TopologicalSpace M] : Type _ :=
  {p : Fin n → M // Function.Injective p}

instance instTopologicalSpaceOrderedConfiguration (n : ℕ) (M : Type) [TopologicalSpace M] :
    TopologicalSpace (OrderedConfiguration n M) :=
  inferInstanceAs (TopologicalSpace {p : Fin n → M // Function.Injective p})

/-- The value of the index obtained by inserting a position at index `j` (0-based):
indices below `j` are fixed, indices `≥ j` are shifted up by one. -/
def insertIdxVal {n : ℕ} (j : Fin n) (k : Fin (n - 1)) : ℕ :=
  if (k : ℕ) < (j : ℕ) then (k : ℕ) else (k : ℕ) + 1

/-- The index embedding inserting a position at index `j` (0-based):
indices below `j` are fixed, indices `≥ j` are shifted up by one. -/
def insertIdx {n : ℕ} (j : Fin n) (k : Fin (n - 1)) : Fin n :=
  ⟨insertIdxVal j k, by
    have hk := k.isLt
    have hj := j.isLt
    unfold insertIdxVal
    split_ifs <;> omega⟩

@[simp] theorem insertIdx_val {n : ℕ} (j : Fin n) (k : Fin (n - 1)) :
    ((insertIdx (n := n) j k : Fin n) : ℕ) = insertIdxVal j k := rfl

theorem insertIdx_injective {n : ℕ} (j : Fin n) :
    Function.Injective (insertIdx (n := n) j) := by
  intro a b hab
  have hval : insertIdxVal j a = insertIdxVal j b := by
    simpa using congrArg Fin.val hab
  unfold insertIdxVal at hval
  split_ifs at hval
  all_goals exact Fin.ext (by omega)

/-- Forgetting the `j`-th point (0-based) of a configuration:
$d_j(x_0,\dots,x_{n-1}) = (x_0,\dots,x_{j-1},x_{j+1},\dots,x_{n-1})$
(thesis equation (1.10), p. 27). -/
def forgetPoint {n : ℕ} {M : Type} [TopologicalSpace M] (j : Fin n) :
    OrderedConfiguration n M → OrderedConfiguration (n - 1) M := fun p =>
  ⟨fun k => p.val (insertIdx j k), p.2.comp (insertIdx_injective j)⟩

/-- The strand-forgetting map $d_j$ on configuration spaces, as a continuous map. -/
def forgetPointMap {n : ℕ} {M : Type} [TopologicalSpace M] (j : Fin n) :
    C(OrderedConfiguration n M, OrderedConfiguration (n - 1) M) :=
  ⟨forgetPoint j, by
    refine Continuous.subtype_mk ?_ (fun p => p.2.comp (insertIdx_injective j))
    exact continuous_pi fun k =>
      (continuous_apply (insertIdx j k)).comp continuous_subtype_val⟩

/-- The index translation deleting the first `k` points: the index `i` of a point
of the shortened configuration is sent to the index `k + i` in the original one. -/
def dropIndex (k m : ℕ) : Fin (m - k) → Fin m := fun i =>
  ⟨(i : ℕ) + k, by have := i.isLt; omega⟩

@[simp] theorem dropIndex_val (k m : ℕ) (i : Fin (m - k)) :
    ((dropIndex k m i : Fin m) : ℕ) = (i : ℕ) + k := rfl

theorem dropIndex_injective (k m : ℕ) : Function.Injective (dropIndex k m) := by
  intro i j hij
  have hval : (i : ℕ) + k = (j : ℕ) + k := by
    simpa using congrArg Fin.val hij
  exact Fin.ext (by omega)

/-- Deleting the first `k` points of a configuration of `m` points at once:
the map inducing $\eta_k$, which forgets the first $k$ strands
(thesis, Definition 2.2.4 and Proposition 2.2.2:
$\eta_k = d_1 \circ \cdots \circ d_k$). -/
def dropMap (k m : ℕ) {M : Type} [TopologicalSpace M] :
    C(OrderedConfiguration m M, OrderedConfiguration (m - k) M) where
  toFun p := ⟨fun i => p.val (dropIndex k m i), p.2.comp (dropIndex_injective k m)⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_
      (fun p => p.2.comp (dropIndex_injective k m))
    exact continuous_pi fun i =>
      (continuous_apply (dropIndex k m i)).comp continuous_subtype_val

/-- The base configuration obtained by deleting the first `k` points of `p₀`. -/
def dropBase (k m : ℕ) {M : Type} [TopologicalSpace M] (p₀ : OrderedConfiguration m M) :
    OrderedConfiguration (m - k) M :=
  dropMap k m p₀

end Ocampo


