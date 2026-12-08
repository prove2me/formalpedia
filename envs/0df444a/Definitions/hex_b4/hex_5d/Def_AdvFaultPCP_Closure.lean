-- Prove2me | Definitions.hex_b4.hex_5d.Def_AdvFaultPCP_Closure
-- name    : AdvFaultPCP_Closure
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T10:39:44.921596+00:00
-- url     : https://prove2.me/theorems/b45d3d19-5178-52b8-86f2-4c0d04577872
-- title:
--   $\lambda$-closed sets, the $\lambda$-closure $[E]_\lambda$, the sets $S^\lambda_i[F](E)$ and $F'$ of the proof of Lemma 3.5
-- statement:
--   Definition 3.6 (p. 26) and the sets of the proof of Lemma 3.5 (p. 27), on $[n]^u$.
--
--   - $E$ is $\lambda$-closed if every direction-$i$ column $L$ has $|E\cap L|<\lambda$ or $L\subseteq E$; $[E]_\lambda$ is the minimal $\lambda$-closed superset (the intersection of all $\lambda$-closed supersets).
--   - $S^\lambda_0[F](E)=E$; $S^\lambda_i[F](E)$ is the union of the direction-$i$ columns $L$ with $|S^\lambda_{i-1}[F](E)\cap L|\ge\lambda$ or $|F\cap L|>0$; $S^\lambda_i(E)=S^\lambda_i[\emptyset](E)$.
--   - $F'$: the union over all directions of the columns meeting $F$.
--
--   **Formalization Note** Directions are numbered $0,\dots,u-1$ in Lean (the paper's $1,\dots,u$).
-- source:
--   A. Anshu, N. P. Breuckmann, L. Golowich, Q. T. Nguyen, U. Vazirani, Classical Adversarial Fault-Tolerance and PCPs, arXiv:2608.16860v1, Definition 3.6 and proof of Lemma 3.5, pp. 26-27

import Mathlib
import Definitions.hex_7c.hex_cc.Def_AdvFaultPCP_Codes

set_option autoImplicit false

/-!
# λ-closed sets, the λ-closure and the sets `S^λ_i[F](E)` of the proof of Lemma 3.5

A. Anshu, N. P. Breuckmann, L. Golowich, Q. T. Nguyen, U. Vazirani, *Classical Adversarial
Fault-Tolerance and PCPs*, arXiv:2608.16860v1, Definition 3.6 (p. 26) and the proof of
Lemma 3.5 (p. 27).

Points of `[n]^u` are `Fin u → Fin n`; directions are `Fin u` (the paper's `i ∈ [u]` is `i - 1`
here), and `line i j` is the direction-`i` column through `j` (`AdvFaultPCP.line`).

* `IsLamClosed λ E`: every direction-`i` column `L` has `|E ∩ L| < λ` or `L ⊆ E`.
* `lamClosure λ E = [E]_λ`: the minimal `λ`-closed superset of `E`, i.e. the intersection of
  all `λ`-closed supersets (an intersection of `λ`-closed sets is `λ`-closed).
* `Sset λ F E i = S^λ_i[F](E)`: `S_0 = E` and `S_i` is the union of the direction-`i` columns
  `L` with `|S_{i-1} ∩ L| ≥ λ` or `|F ∩ L| > 0` (the paper's directions `1, …, u` in order).
  `Sset λ ∅ E i = S^λ_i(E)`; for `i > u` it is `∅` (never used).
* `colNbhd F = F'`: the union over all directions of the columns meeting `F`.
-/

noncomputable section

open Classical

namespace AdvFaultPCP

variable {u n : ℕ}

/-- `E ⊆ [n]^u` is `λ`-closed (Definition 3.6). -/
def IsLamClosed (lam : ℝ) (E : Finset (Fin u → Fin n)) : Prop :=
  ∀ (i : Fin u) (j : Fin u → Fin n),
    ((E ∩ line (n := fun _ => n) i j).card : ℝ) < lam ∨ line (n := fun _ => n) i j ⊆ E

/-- The `λ`-closure `[E]_λ`: the minimal `λ`-closed superset of `E` (Definition 3.6). -/
def lamClosure (lam : ℝ) (E : Finset (Fin u → Fin n)) : Finset (Fin u → Fin n) :=
  Finset.univ.filter (fun p => ∀ S : Finset (Fin u → Fin n), E ⊆ S → IsLamClosed lam S → p ∈ S)

/-- `S^λ_i[F](E)` (proof of Lemma 3.5, p. 27). -/
def Sset (lam : ℝ) (F E : Finset (Fin u → Fin n)) : ℕ → Finset (Fin u → Fin n)
  | 0 => E
  | i + 1 =>
    if h : i < u then
      Finset.univ.filter (fun j =>
        lam ≤ ((Sset lam F E i ∩ line (n := fun _ => n) ⟨i, h⟩ j).card : ℝ) ∨
          (F ∩ line (n := fun _ => n) ⟨i, h⟩ j).Nonempty)
    else ∅

/-- `F'`: the union over all directions `i` of the direction-`i` columns meeting `F`
(proof of Lemma 3.5, p. 27). -/
def colNbhd (F : Finset (Fin u → Fin n)) : Finset (Fin u → Fin n) :=
  Finset.univ.filter (fun p => ∃ i : Fin u, (F ∩ line (n := fun _ => n) i p).Nonempty)

end AdvFaultPCP


