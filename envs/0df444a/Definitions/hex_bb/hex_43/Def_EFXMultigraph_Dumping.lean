-- Prove2me | Definitions.hex_bb.hex_43.Def_EFXMultigraph_Dumping
-- name    : EFXMultigraph_Dumping
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T20:57:31.933017+00:00
-- url     : https://prove2.me/theorems/bb4345b7-3525-50af-8da1-06278acd36f4
-- title:
--   Definitions 5.1–5.5, 7.1–7.2 — dumping properties and structure, support pairs, update rules U1 and U2, weak resent
-- statement:
--   **Dumping properties (Def. 5.1).** $X$ is height-one and $p\to q$ implies $X_q=a_{q,p}\succeq_q b_{q,p}\cup A_q(X)$. **Support pair (Def. 5.2).** $(s,t)$ with $s,t$ non-resented and $X_s\in\{a_{s,t},b_{t,s}\}$.
--
--   **Dumping structure (Def. 5.3).** $X'$ is a complete allocation obtained from $X$ by a dumping phase using a set of support pairs, such that: (1) for non-resented $p\ne r$ one partition of $E_{p,r}$ is selected and its bundles go to $p$ and $r$; (2) for a used support pair $(s,t)$, $t$ receives $E_{s,t}\setminus X_s$, $X'_s\cap E_t=X_s\cap E_t$, and every other non-resented $p\notin\{s,t\}$ gets $a_{p,s}$ while $s$ gets $b_{p,s}$; (3) for non-resented $p$: $a_{p,q}\subseteq X_p\Rightarrow a_{p,q}\subseteq X'_p$; $b_{q,p}\subseteq X_p\Rightarrow a_{p,q}\subseteq X'_p$ or $b_{q,p}\subseteq X'_p$; for resented $q$: if $p\to q$ then $X'_p\cap E_{p,q}=b_{q,p}$, and if $r\to q$ with $r\ne p$ then $X'_p\cap E_{p,q}=a_{p,q}$; (4) for every pair $i\ne j$ one partition of $E_{i,j}$ is used and every agent holds nothing or one of its bundles from $E_{i,j}$; goods unallocated in $X$ go to non-resented agents; (5) resented agents keep their bundles.
--
--   **U1 (Def. 5.5).** If $X$ is height-one, $i\to j$ and $b_{j,i}\cup A_j(X)\succ_jX_j=a_{j,i}$: $X'_j=b_{i,j}\cup A_j(X)$, $X'_i=a_{i,j}$. **Weak resent (Def. 7.1).** $p$ weak most-resents $q$ if $p$ is non-resented, $q$ resents nobody, $X_q=a_{q,p}$ and $a_{p,q}\succeq_pa_{p,j}$ for all $j$. **U2 (Def. 7.2).** For height-one $X$, support pair $(s,t)$, distinct $p,q\notin\{s,t\}$ with every agent but $t$ holding one unit bundle, $p$ weak most-resenting $q$ and $a_{t,p}\cup(B_t\setminus E_{t,p})\succ_tX_t$: $X'_t=a_{t,p}\cup(B_t\setminus E_{t,p})$, $X'_p=a_{p,q}$, every $j\notin\{p,t\}$ with $X_j\subseteq E_{j,t}$ gets $a_{j,t}$, $X'_q=Choose(q)$, then Reduce Trees$(X',q)$.
--
--   **Formalization Note.** "$p\leftarrow B$" and "$p\leftarrow^*B$" for $B$ from $E_{p,q}$ are both encoded as $X'_p\cap E_{p,q}=B$. In U2 the rule "$j\notin\{p,t\}$ with $X_j\subseteq E_{j,t}$" is applied to $j\notin\{p,t,q\}$, since $q$'s bundle is $Choose(q)$, computed after the other assignments with $q$ holding nothing. `Possesses Γ X k j B` ($B\ne\emptyset$ and $X_k\cap E_{k,j}=B$) is the paper's "$k$ possesses/has/holds $B$"; an empty unit bundle is never possessed.
-- source:
--   arXiv:2606.18665v1, Definitions 5.1–5.5 (pp. 14–16) and 7.1–7.2 (pp. 17–18)

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph

set_option autoImplicit false

open Classical

namespace EFXMultigraph

/-! # Dumping phase, support pairs and the update rules U1, U2

arXiv:2606.18665v1, Definitions 5.1–5.5 (pp. 14–16) and 7.1–7.2 (pp. 17–18). -/

variable {n m : ℕ} {I : MultigraphInstance n m}

section Dumping

variable (U : UnitBundles I)

/-- Agent `i` possesses the unit bundle `B` from `E_{i,j}`: `B` is nonempty and
`X_i ∩ E_{i,j} = B`. (An empty unit bundle, e.g. `a_{i,j}` for non-adjacent `i, j`, is never
possessed.) -/
def Possesses (Γ : Multigraph n m) (X : Alloc n m) (i j : Fin n) (B : Finset (Fin m)) : Prop :=
  B.Nonempty ∧ Holds Γ X i j B

/-- **Definition 5.1 (Global dumping properties).** `X` is height-one, and whenever `p` resents
`q`, `X_q = a_{q,p} ⪰_q b_{q,p} ∪ A_q(X)`. -/
def DumpingProperties (X : Alloc n m) : Prop :=
  IsHeightOne U X ∧
  ∀ p q, Resents U X p q → X q = U.a q p ∧ I.v q (U.b q p ∪ Aset U X q) ≤ I.v q (X q)

/-- **Definition 5.2 (Support pair).** In a (height-one) allocation, `(s, t)` is a support pair if
both `s` and `t` are non-resented and `X_s ⊆ E_{s,t}`, i.e. `X_s ∈ {a_{s,t}, b_{t,s}}`. -/
def IsSupportPair (X : Alloc n m) (s t : Fin n) : Prop :=
  s ≠ t ∧ ¬ IsResented U X s ∧ ¬ IsResented U X t ∧ (X s = U.a s t ∨ X s = U.b t s)

/-- **Definition 5.3 (General structure of a dumping phase).** `X'` is the allocation after a
dumping phase applied to `X`, and `used` is the set of support pairs `(s, t)` of `X` used by the
phase. The phase allocates all remaining goods (`X'` is a complete allocation) and:
1. for every two non-resented agents `p ≠ r`, one of the partitions of `E_{p,r}` is selected and
   its two bundles go to `p` and `r`;
2. for a used support pair `(s, t)`: `t` receives the other bundle `E_{s,t} \ X_s` of the partition
   containing `X_s`; `s` gets no further good incident to `t` (`X'_s ∩ E_t = X_s ∩ E_t`); for every
   non-resented `p ∉ {s, t}`, `p ←* a_{p,s}` and `s ← b_{p,s}`;
3. for a non-resented agent `p`: (a) `a_{p,q} ⊆ X_p` implies `a_{p,q} ⊆ X'_p`; (b) `b_{q,p} ⊆ X_p`
   implies `a_{p,q} ⊆ X'_p` or `b_{q,p} ⊆ X'_p`; (c) for a resented agent `q`: if `p → q` then
   `p ← b_{q,p}`; if `r → q` with `r ≠ p` then `p ←* a_{p,q}`;
4. for every two distinct agents `i, j`, one partition of `E_{i,j}` is used: every agent holds
   from `E_{i,j}` nothing or exactly one bundle of that partition; the goods unallocated in `X`
   go to non-resented agents;
5. a resented agent's bundle does not change.
Here `p ← B` and `p ←* B` both mean that `X'_p ∩ E_{p,q} = B` for the pair `(p, q)` of `B`. -/
def DumpingStructure (X X' : Alloc n m) (used : Finset (Fin n × Fin n)) : Prop :=
  IsAllocation X' ∧ IsComplete X' ∧
  (∀ st ∈ used, IsSupportPair U X st.1 st.2) ∧
  -- 1.
  (∀ p r, p ≠ r → ¬ IsResented U X p → ¬ IsResented U X r →
    ∃ A B : Finset (Fin m), ((A = U.a p r ∧ B = U.b p r) ∨ (A = U.a r p ∧ B = U.b r p)) ∧
      ((Holds I.graph X' p r A ∧ Holds I.graph X' r p B) ∨
        (Holds I.graph X' p r B ∧ Holds I.graph X' r p A))) ∧
  -- 2.
  (∀ st ∈ used,
    Holds I.graph X' st.2 st.1 (I.graph.Eij st.1 st.2 \ X st.1) ∧
    X' st.1 ∩ I.graph.E st.2 = X st.1 ∩ I.graph.E st.2 ∧
    ∀ p, ¬ IsResented U X p → p ≠ st.1 → p ≠ st.2 →
      Holds I.graph X' p st.1 (U.a p st.1) ∧ Holds I.graph X' st.1 p (U.b p st.1)) ∧
  -- 3.
  (∀ p, ¬ IsResented U X p →
    (∀ q, U.a p q ⊆ X p → U.a p q ⊆ X' p) ∧
    (∀ q, U.b q p ⊆ X p → U.a p q ⊆ X' p ∨ U.b q p ⊆ X' p) ∧
    (∀ q, IsResented U X q →
      (Resents U X p q → Holds I.graph X' p q (U.b q p)) ∧
      (∀ r, Resents U X r q → r ≠ p → Holds I.graph X' p q (U.a p q)))) ∧
  -- 4.
  (∀ i j, i ≠ j →
    ∃ A B : Finset (Fin m), ((A = U.a i j ∧ B = U.b i j) ∨ (A = U.a j i ∧ B = U.b j i)) ∧
      ∀ l, X' l ∩ I.graph.Eij i j = ∅ ∨ X' l ∩ I.graph.Eij i j = A ∨
        X' l ∩ I.graph.Eij i j = B) ∧
  (∀ g, g ∉ allocated X → ∀ l, g ∈ X' l → ¬ IsResented U X l) ∧
  -- 5.
  (∀ q, IsResented U X q → X' q = X q)

/-- **Definition 5.5 (Update rule U1)**, the allocation after the update:
`X'_j = b_{i,j} ∪ A_j(X)`, `X'_i = a_{i,j}`, other bundles unchanged. -/
noncomputable def updateU1 (X : Alloc n m) (i j : Fin n) : Alloc n m :=
  Function.update (Function.update X j (U.b i j ∪ Aset U X j)) i (U.a i j)

/-- The precondition of U1 (Definition 5.5): in the height-one allocation `X`, `i → j` and
`b_{j,i} ∪ A_j(X) ≻_j X_j = a_{j,i}`. -/
def U1Applicable (X : Alloc n m) (i j : Fin n) : Prop :=
  IsHeightOne U X ∧ Resents U X i j ∧ X j = U.a j i ∧ I.v j (X j) < I.v j (U.b j i ∪ Aset U X j)

/-- One execution of U1 on some applicable pair. -/
def U1Step (X X' : Alloc n m) : Prop :=
  ∃ i j, U1Applicable U X i j ∧ X' = updateU1 U X i j

/-- **Definition 7.1 (Weak resent).** In a height-one allocation, `p` weak most-resents `q`: `p` is
non-resented, `q` resents nobody, `X_q = a_{q,p}`, and `a_{p,q} ⪰_p a_{p,j}` for every agent
`j`. -/
def WeakMostResents (X : Alloc n m) (p q : Fin n) : Prop :=
  ¬ IsResented U X p ∧ (∀ w, ¬ Resents U X q w) ∧ X q = U.a q p ∧
  ∀ j, I.v p (U.a p j) ≤ I.v p (U.a p q)

/-- The preconditions of **Definition 7.2 (Update rule U2)**: `X` is height-one, `(s, t)` is a
support pair, `p ≠ q` are agents outside `{s, t}`, every agent except `t` has exactly one unit
bundle, `p` weak most-resents `q`, and `a_{t,p} ∪ (B_t \ E_{t,p}) ≻_t X_t`. -/
def U2Pre (X : Alloc n m) (s t p q : Fin n) : Prop :=
  IsHeightOne U X ∧ IsSupportPair U X s t ∧ p ≠ q ∧ p ≠ s ∧ p ≠ t ∧ q ≠ s ∧ q ≠ t ∧
  (∀ x, x ≠ t → HoldsExactlyOneUnit U X x) ∧ WeakMostResents U X p q ∧
  I.v t (X t) < I.v t (U.a t p ∪ (Bset U t \ I.graph.Eij t p))

/-- The assignments of U2 before `Choose(q)` (Definition 7.2): `t, p, q` drop their bundles;
`X'_t = a_{t,p} ∪ (B_t \ E_{t,p})`, `X'_p = a_{p,q}`, every other `j` (`j ∉ {p, t, q}`) with
`X_j ⊆ E_{j,t}` gets `a_{j,t}`, and `q` holds nothing yet. -/
noncomputable def u2Assign (X : Alloc n m) (t p q : Fin n) : Alloc n m :=
  fun j =>
    if j = t then U.a t p ∪ (Bset U t \ I.graph.Eij t p)
    else if j = p then U.a p q
    else if j = q then ∅
    else if X j ⊆ I.graph.Eij j t then U.a j t
    else X j

/-- An execution of **U2** on `(X, s, t, p, q)`: the preconditions hold, `B` is a value of
`Choose(q)` in `u2Assign`, `X'` is the allocation right before Reduce Trees (`u2Assign` with
`X'_q = B`) and `X''` is returned by `Reduce Trees(X', q)`. -/
def U2Exec (X : Alloc n m) (s t p q : Fin n) (B : Finset (Fin m)) (X' X'' : Alloc n m) : Prop :=
  U2Pre U X s t p q ∧ IsChoose U (u2Assign U X t p q) q B ∧
  X' = Function.update (u2Assign U X t p q) q B ∧ ∃ len, ReduceTreesRun U X' q X'' len

end Dumping

end EFXMultigraph


