-- Prove2me | Definitions.hex_3c.hex_47.Def_EFXMultigraph_MainCases
-- name    : EFXMultigraph_MainCases
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:00:15.529667+00:00
-- url     : https://prove2.me/theorems/3c4725f2-20d0-5971-aeac-753f328577fb
-- title:
--   Definition 3.3 and Appendices E, G — main cases A–H, the case-D labelling, Update D, MinimalGreater, properties FP1–FP9 and updates F1, F2
-- statement:
--   **Main cases (Def. 3.3)** for a simple height-one allocation, each applying only if no preceding case applies:
--   A: distinct $i,j,k,\ell$ with $k\to i$, $\ell\to j$, $D_j(X)\cup a_{j,k}\succ_jX_j$ and $D_i(X)\cup a_{i,\ell}\succ_iX_i$;
--   B: $j\to i$ with $A_j(X)\cup X_j\succeq_ja_{j,i}$;
--   C: distinct $i,j,k,\ell$ with $k\to i$, $\ell\to j$, $D_j(X)\cup a_{j,k}\succ_jX_j$;
--   D: at most one resent tree of non-zero height;
--   E: $j\to i$ with $A_i(X)\cup b_{j,i}\succ_iX_i$;
--   F: distinct $i,j,k$ with $j\to i$, $k$ non-resented, $k$ not having $a_{k,j}$, and $a_{k,j}\cup D_k(X)\succ_kX_k$;
--   G: distinct $i,j,k,\ell$ with $k\to i$, $\ell\to j$, $[C_j(X)\cap E_{j,R_k}]\cup[D_j(X)\setminus E_{j,R_k}]\cup a_{j,k}\succ_jX_j$ and the same for $i$ with $\ell$;
--   H: none of A–G.
--
--   **Case D (Appendix E).** The single non-trivial tree has root $p$ resenting $q_1,\dots,q_k$ sorted increasingly by $v_p(a_{p,q_i})$; the other agents $r_1,\dots,r_\ell$ (non-resented, resenting nobody) are sorted increasingly by $v_q(a_{q,r_j})$, $q=q_k$, $d=k-1$. **Update D (Def. E.2):** $X_p=a_{p,q_k}$, $X_{q_k}=Choose(q_k)$. **MinimalGreater$_i(S,T)$ (Def. E.11)**, for $S\succ_iT$: while some $g\in S$ has $S\setminus g\succ_iT$, remove it.
--
--   **Case F (Appendix G)**, relative to agents $k,u,v$: FP1 $X$ height-one; FP2 $k$ non-resented and only $k$ may hold several unit bundles; FP3 $k$ possesses no $a_{k,p}$, $p\ne u$; FP4 $v$ weak most-resents $u$ and $a_{v,u}$ is a most valuable unit bundle for $v$; FP5 $X_u\succeq_u(A_u(X)\setminus(E_{u,v}\cup E_{u,k}))\cup b_{v,u}\cup a_{u,k}$; FP6 $k\to r\Rightarrow X_r\succeq_rA_r(X)\cup b_{k,r}$; FP7 $j\to i$, $j\ne k\Rightarrow a_{j,k}\cup D_k(X)\preceq_kX_k$ or $k$ possesses $a_{k,j}$; FP8 $k\to r$ and $j$ weak most-resenting some $i$ $\Rightarrow a_{j,r}\cup D_r(X)\preceq_rX_r$; FP9 $p\to q\Rightarrow A_q(X)\cup b_{p,q}\preceq_qX_q$. **F1 (Def. G.2):** for height-one $X$, $j\to i$ with $i$ most-resented by $j$, $k$ non-resented with $a_{j,k}\cup D_k(X)\succ_kX_k$, $k$ not possessing $a_{k,j}$, only $k$ possibly holding several unit bundles: $\hat X_k=a_{k,j}\cup(B_k\setminus E_{k,j})$, $\hat X_r=a_{r,k}$ for $r\notin\{i,j,k\}$ with $X_r\subseteq E_{r,k}$, $\hat X_j=a_{j,i}$, $\hat X_i=choose(i)$, then Reduce Trees$(\hat X,i)$. **F2 (Def. G.7):** for $p\to q$ with $A_q(X)\cup b_{p,q}\succ_qX_q$, $q$ most-resented by $p$ among such: $X'_q=A_q(X)\cup b_{p,q}$, $X'_p=(X_p\setminus b_{p,q})\cup a_{p,q}$.
--
--   **Formalization Note.** The four (three) agents of conditions A, C, G (F) are distinct, as in Lemma 6.1, the "Not Case A" paragraph (p. 17) and Definition 8.1; F1 needs $k\ne j$. In a height-one allocation the roots of non-trivial trees are the agents that resent somebody, so condition D says at most one agent resents anybody. `CaseDSetup` encodes the case-D labelling with $q:\mathrm{Fin}(d+1)\to$ agents (paper $q_i=q(i-1)$, $q=q(\mathrm{last})$) and $r:\mathrm{Fin}\,\ell\to$ agents; ties in the sortings are allowed. Definitions 6.3 ($R(i,j)$) and 8.1 ($U(i,j)$) appear only inside proofs and are not formalized; the printed second branch of Definition 8.1 ($D_i(X)\cap E_{i,R_\ell}$, where the first branch, main case G and the proof of Lemma 8.2 use $\setminus$) therefore does not reach any statement. F1 and FP7 use $a_{j,k}$ while main case F uses $a_{k,j}$, as printed.
-- source:
--   arXiv:2606.18665v1, Definition 3.3 (p. 11), Definitions E.2, E.11 (pp. 46, 54), FP1–FP9 and Definitions G.2, G.7 (pp. 59–62)

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph
import Definitions.hex_bb.hex_43.Def_EFXMultigraph_Dumping

set_option autoImplicit false

open Classical

namespace EFXMultigraph

/-! # The main cases A–H and the machinery of cases D and F

arXiv:2606.18665v1, Definition 3.3 (p. 11), Appendix E (Definitions E.2, E.11, pp. 46, 54) and
Appendix G (FP1–FP9, Definitions G.2, G.7, pp. 59–62). -/

variable {n m : ℕ} {I : MultigraphInstance n m}

section MainCases

variable (U : UnitBundles I)

/-- Main case A condition (Definition 3.3): four distinct agents `i, j, k, ℓ` with `k → i`,
`ℓ → j`, `D_j(X) ∪ a_{j,k} ≻_j X_j` and `D_i(X) ∪ a_{i,ℓ} ≻_i X_i`. ("Four agents" are distinct, as
in Lemma 6.1 and the "Not Case A" paragraph, p. 17.) -/
def CondA (X : Alloc n m) : Prop :=
  ∃ i j k l : Fin n, [i, j, k, l].Nodup ∧ Resents U X k i ∧ Resents U X l j ∧
    I.v j (X j) < I.v j (Dset U X j ∪ U.a j k) ∧ I.v i (X i) < I.v i (Dset U X i ∪ U.a i l)

/-- Main case B condition: agents `i, j` with `j → i` and `A_j(X) ∪ X_j ⪰_j a_{j,i}`. -/
def CondB (X : Alloc n m) : Prop :=
  ∃ i j : Fin n, Resents U X j i ∧ I.v j (U.a j i) ≤ I.v j (Aset U X j ∪ X j)

/-- Main case C condition: four distinct agents with `k → i`, `ℓ → j` and
`D_j(X) ∪ a_{j,k} ≻_j X_j`. -/
def CondC (X : Alloc n m) : Prop :=
  ∃ i j k l : Fin n, [i, j, k, l].Nodup ∧ Resents U X k i ∧ Resents U X l j ∧
    I.v j (X j) < I.v j (Dset U X j ∪ U.a j k)

/-- Main case D condition: at most one resent tree has non-zero height. In a height-one
allocation the roots of such trees are exactly the agents that resent somebody, so: at most one
agent resents anybody. -/
def CondD (X : Alloc n m) : Prop :=
  ∀ p p' : Fin n, (∃ x, Resents U X p x) → (∃ y, Resents U X p' y) → p = p'

/-- Main case E condition: agents `i, j` with `j → i` and `A_i(X) ∪ b_{j,i} ≻_i X_i`. -/
def CondE (X : Alloc n m) : Prop :=
  ∃ i j : Fin n, Resents U X j i ∧ I.v i (X i) < I.v i (Aset U X i ∪ U.b j i)

/-- Main case F condition: three distinct agents `i, j, k` with `j → i`, `k` non-resented, `k`
not possessing `a_{k,j}`, and `a_{k,j} ∪ D_k(X) ≻_k X_k`. -/
def CondF (X : Alloc n m) : Prop :=
  ∃ i j k : Fin n, [i, j, k].Nodup ∧ Resents U X j i ∧ ¬ IsResented U X k ∧
    ¬ Possesses I.graph X k j (U.a k j) ∧ I.v k (X k) < I.v k (U.a k j ∪ Dset U X k)

/-- Main case G condition: four distinct agents with `k → i`, `ℓ → j`,
`[C_j(X) ∩ E_{j,R_k}] ∪ [D_j(X) \ E_{j,R_k}] ∪ a_{j,k} ≻_j X_j` and
`[C_i(X) ∩ E_{i,R_ℓ}] ∪ [D_i(X) \ E_{i,R_ℓ}] ∪ a_{i,ℓ} ≻_i X_i`, where `R_k = R_k(X)`. -/
def CondG (X : Alloc n m) : Prop :=
  ∃ i j k l : Fin n, [i, j, k, l].Nodup ∧ Resents U X k i ∧ Resents U X l j ∧
    I.v j (X j) < I.v j ((Cset U X j ∩ I.graph.EiA j (resentedBy U X k)) ∪
      (Dset U X j \ I.graph.EiA j (resentedBy U X k)) ∪ U.a j k) ∧
    I.v i (X i) < I.v i ((Cset U X i ∩ I.graph.EiA i (resentedBy U X l)) ∪
      (Dset U X i \ I.graph.EiA i (resentedBy U X l)) ∪ U.a i l)

/-- **Definition 3.3.** The simple height-one allocation `X` is in main case A. -/
def InMainCaseA (X : Alloc n m) : Prop :=
  IsSimpleHeightOne U X ∧ CondA U X

/-- **Definition 3.3.** Main case B: simple height-one, not case A, condition B. (A case applies
only if none of the preceding cases applies.) -/
def InMainCaseB (X : Alloc n m) : Prop :=
  IsSimpleHeightOne U X ∧ ¬ CondA U X ∧ CondB U X

/-- **Definition 3.3.** Main case C. -/
def InMainCaseC (X : Alloc n m) : Prop :=
  IsSimpleHeightOne U X ∧ ¬ CondA U X ∧ ¬ CondB U X ∧ CondC U X

/-- **Definition 3.3.** Main case D. -/
def InMainCaseD (X : Alloc n m) : Prop :=
  IsSimpleHeightOne U X ∧ ¬ CondA U X ∧ ¬ CondB U X ∧ ¬ CondC U X ∧ CondD U X

/-- **Definition 3.3.** Main case E. -/
def InMainCaseE (X : Alloc n m) : Prop :=
  IsSimpleHeightOne U X ∧ ¬ CondA U X ∧ ¬ CondB U X ∧ ¬ CondC U X ∧ ¬ CondD U X ∧ CondE U X

/-- **Definition 3.3.** Main case F. -/
def InMainCaseF (X : Alloc n m) : Prop :=
  IsSimpleHeightOne U X ∧ ¬ CondA U X ∧ ¬ CondB U X ∧ ¬ CondC U X ∧ ¬ CondD U X ∧
    ¬ CondE U X ∧ CondF U X

/-- **Definition 3.3.** Main case G. -/
def InMainCaseG (X : Alloc n m) : Prop :=
  IsSimpleHeightOne U X ∧ ¬ CondA U X ∧ ¬ CondB U X ∧ ¬ CondC U X ∧ ¬ CondD U X ∧
    ¬ CondE U X ∧ ¬ CondF U X ∧ CondG U X

/-- **Definition 3.3.** Main case H: none of the main cases A to G applies. -/
def InMainCaseH (X : Alloc n m) : Prop :=
  IsSimpleHeightOne U X ∧ ¬ CondA U X ∧ ¬ CondB U X ∧ ¬ CondC U X ∧ ¬ CondD U X ∧
    ¬ CondE U X ∧ ¬ CondF U X ∧ ¬ CondG U X

end MainCases

/-! ## Main case D: notation, Update D (Appendix E, p. 46) -/

section CaseD

variable (U : UnitBundles I)

/-- The notation of Appendix E (p. 46) for an allocation `X` with a single non-trivial resent
tree: its root `p` resents exactly the agents `q 0, …, q d` (the paper's `q_1, …, q_k`, `k = d + 1`,
`q_i = q (i-1)`), sorted increasingly by `v_p(a_{p,q_i})`; `q (Fin.last d)` is the paper's
`q = q_k = q_{d+1}`; the other agents are `r 0, …, r (ℓ-1)` (the paper's `r_1, …, r_ℓ`), sorted
increasingly by `v_q(a_{q,r_j})`; they are non-resented and resent nobody (only `p` resents
anybody). -/
def CaseDSetup (X : Alloc n m) (p : Fin n) (d : ℕ) (q : Fin (d + 1) → Fin n) (l : ℕ)
    (r : Fin l → Fin n) : Prop :=
  Function.Injective q ∧ Function.Injective r ∧ (∀ i, q i ≠ p) ∧ (∀ j, r j ≠ p) ∧
  (∀ i j, q i ≠ r j) ∧ (∀ x, x = p ∨ (∃ i, x = q i) ∨ ∃ j, x = r j) ∧
  (∀ x y, Resents U X x y ↔ x = p ∧ ∃ i, y = q i) ∧
  Monotone (fun i => I.v p (U.a p (q i))) ∧
  Monotone (fun j => I.v (q (Fin.last d)) (U.a (q (Fin.last d)) (r j)))

/-- **Definition E.2 (Update D)**, before `Choose`: `p` and `q_k` drop their bundles and
`X_p = a_{p,q_k}`. -/
noncomputable def updateDAssign (X : Alloc n m) (p qk : Fin n) : Alloc n m :=
  Function.update (Function.update X p (U.a p qk)) qk ∅

/-- **Definition E.2 (Update D).** `X̂` is a result of Update D: `X_p = a_{p,q_k}` and
`X_{q_k} = Choose(q_k)`. -/
def UpdateDResult (X : Alloc n m) (p qk : Fin n) (Xhat : Alloc n m) : Prop :=
  ∃ B, IsChoose U (updateDAssign U X p qk) qk B ∧
    Xhat = Function.update (updateDAssign U X p qk) qk B

end CaseD

/-! ## MinimalGreater (Definition E.11, p. 54) -/

section MinimalGreater

variable {G : Type*} [DecidableEq G]

/-- One step of the computation of `MinimalGreater_i(S, T)`: remove a good `g ∈ S` with
`S \ {g} ≻_i T`. -/
def MinimalGreaterStep (v : Finset G → ℝ) (T S S' : Finset G) : Prop :=
  ∃ g ∈ S, v T < v (S.erase g) ∧ S' = S.erase g

/-- **Definition E.11.** `Y` is a value of `MinimalGreater_i(S, T)` (for `v = v_i`): the final set
of the removal process started at `S`, when no good can be removed any more. -/
def IsMinimalGreater (v : Finset G → ℝ) (S T Y : Finset G) : Prop :=
  Relation.ReflTransGen (MinimalGreaterStep v T) S Y ∧ ∀ g ∈ Y, ¬ v T < v (Y.erase g)

end MinimalGreater

/-! ## Main case F: properties FP1–FP9 and the updates F1, F2 (Appendix G, pp. 59–62)

All properties are relative to agents `k, u, v` (the paper's `(k, u, v)`). -/

section CaseF

variable (U : UnitBundles I)

/-- FP1: `X` is height-one. -/
def FP1 (X : Alloc n m) : Prop := IsHeightOne U X

/-- FP2: `k` is non-resented and only `k` may have multiple unit bundles. -/
def FP2 (X : Alloc n m) (k : Fin n) : Prop :=
  ¬ IsResented U X k ∧ ∀ x, x ≠ k → HoldsAtMostOneUnit U X x

/-- FP3: for every agent `p ≠ u`, agent `k` does not possess `a_{k,p}`. -/
def FP3 (X : Alloc n m) (k u : Fin n) : Prop :=
  ∀ p, p ≠ u → ¬ Possesses I.graph X k p (U.a k p)

/-- FP4: `v` weak most-resents `u`, and `a_{v,u}` is a most valuable unit bundle for `v`. -/
def FP4 (X : Alloc n m) (u v : Fin n) : Prop :=
  WeakMostResents U X v u ∧ ∀ B, U.IsUnit B → I.v v B ≤ I.v v (U.a v u)

/-- FP5: `X_u ⪰_u (A_u(X) \ (E_{u,v} ∪ E_{u,k})) ∪ b_{v,u} ∪ a_{u,k}`. -/
def FP5 (X : Alloc n m) (k u v : Fin n) : Prop :=
  I.v u ((Aset U X u \ (I.graph.Eij u v ∪ I.graph.Eij u k)) ∪ U.b v u ∪ U.a u k) ≤ I.v u (X u)

/-- FP6: for all `k → r`, `X_r ⪰_r A_r(X) ∪ b_{k,r}`. -/
def FP6 (X : Alloc n m) (k : Fin n) : Prop :=
  ∀ r, Resents U X k r → I.v r (Aset U X r ∪ U.b k r) ≤ I.v r (X r)

/-- FP7: for all `j → i` with `j ≠ k`, either `a_{j,k} ∪ D_k(X) ⪯_k X_k` or `k` possesses
`a_{k,j}`. -/
def FP7 (X : Alloc n m) (k : Fin n) : Prop :=
  ∀ j i, Resents U X j i → j ≠ k →
    I.v k (U.a j k ∪ Dset U X k) ≤ I.v k (X k) ∨ Possesses I.graph X k j (U.a k j)

/-- FP8: for all `k → r` and every `j` weak most-resenting some `i`,
`a_{j,r} ∪ D_r(X) ⪯_r X_r`. -/
def FP8 (X : Alloc n m) (k : Fin n) : Prop :=
  ∀ r j i, Resents U X k r → WeakMostResents U X j i →
    I.v r (U.a j r ∪ Dset U X r) ≤ I.v r (X r)

/-- FP9: for all `p → q`, `A_q(X) ∪ b_{p,q} ⪯_q X_q`. -/
def FP9 (X : Alloc n m) : Prop :=
  ∀ p q, Resents U X p q → I.v q (Aset U X q ∪ U.b p q) ≤ I.v q (X q)

/-- FP1–FP5 with respect to `(k, u, v)`. -/
def FP1to5 (X : Alloc n m) (k u v : Fin n) : Prop :=
  FP1 U X ∧ FP2 U X k ∧ FP3 U X k u ∧ FP4 U X u v ∧ FP5 U X k u v

/-- FP1 and FP3–FP8 with respect to `(k, u, v)`. -/
def FP1and3to8 (X : Alloc n m) (k u v : Fin n) : Prop :=
  FP1 U X ∧ FP3 U X k u ∧ FP4 U X u v ∧ FP5 U X k u v ∧ FP6 U X k ∧ FP7 U X k ∧ FP8 U X k

/-- The preconditions of **Definition G.2 (Update rule F1)**: `X` is height-one, `j → i`, `k` is
non-resented, `a_{j,k} ∪ D_k(X) ≻_k X_k`, `k` does not possess `a_{k,j}`, only `k` may hold more
than one unit bundle, and `i` is a most-resented agent of `j`. (The three agents are distinct.) -/
def F1Pre (X : Alloc n m) (i j k : Fin n) : Prop :=
  IsHeightOne U X ∧ k ≠ j ∧ Resents U X j i ∧ ¬ IsResented U X k ∧
  I.v k (X k) < I.v k (U.a j k ∪ Dset U X k) ∧ ¬ Possesses I.graph X k j (U.a k j) ∧
  (∀ x, x ≠ k → HoldsAtMostOneUnit U X x) ∧ MostResents U X j i

/-- The assignments of F1 before `choose(i)`: `k, j, i` drop their bundles;
`X̂_k = a_{k,j} ∪ (B_k \ E_{k,j})`; every `r ∉ {j, i, k}` with `X_r ⊆ E_{r,k}` gets `a_{r,k}`;
`X̂_j = a_{j,i}`; `i` holds nothing yet. -/
noncomputable def f1Assign (X : Alloc n m) (i j k : Fin n) : Alloc n m :=
  fun r =>
    if r = k then U.a k j ∪ (Bset U k \ I.graph.Eij k j)
    else if r = j then U.a j i
    else if r = i then ∅
    else if X r ⊆ I.graph.Eij r k then U.a r k
    else X r

/-- An execution of **F1** on `(X, i, j, k)` returning `X'`: the preconditions hold,
`X̂_i = choose(i)`, and `X'` is returned by `Reduce Trees(X̂, i)`. -/
def F1Result (X : Alloc n m) (i j k : Fin n) (X' : Alloc n m) : Prop :=
  F1Pre U X i j k ∧ ∃ B, IsChoose U (f1Assign U X i j k) i B ∧
    ∃ len, ReduceTreesRun U (Function.update (f1Assign U X i j k) i B) i X' len

/-- The preconditions of **Definition G.7 (Update rule F2)**: `X` is height-one, `p → q`,
`A_q(X) ∪ b_{p,q} ≻_q X_q`, and `q` is a most-resented agent of `p` among those with this
property. -/
def F2Pre (X : Alloc n m) (p q : Fin n) : Prop :=
  IsHeightOne U X ∧ Resents U X p q ∧ I.v q (X q) < I.v q (Aset U X q ∪ U.b p q) ∧
  ∀ q', Resents U X p q' → I.v q' (X q') < I.v q' (Aset U X q' ∪ U.b p q') →
    I.v p (U.a p q') ≤ I.v p (U.a p q)

/-- **Definition G.7 (Update rule F2)**: `X'_q = A_q(X) ∪ b_{p,q}`,
`X'_p = (X_p \ b_{p,q}) ∪ a_{p,q}`. -/
noncomputable def updateF2 (X : Alloc n m) (p q : Fin n) : Alloc n m :=
  Function.update (Function.update X q (Aset U X q ∪ U.b p q)) p ((X p \ U.b p q) ∪ U.a p q)

end CaseF

end EFXMultigraph


