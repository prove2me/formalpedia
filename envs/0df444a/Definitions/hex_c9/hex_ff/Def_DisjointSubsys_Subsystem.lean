-- Prove2me | Definitions.hex_c9.hex_ff.Def_DisjointSubsys_Subsystem
-- name    : DisjointSubsys_Subsystem
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:04:21.983648+00:00
-- url     : https://prove2.me/theorems/c9ff36a1-7df1-5f59-9ad0-212ac1e63285
-- title:
--   Subsystems of $m$ disjoint intervals alternating with the $m$ intervals of their complement on a ring
-- statement:
--   On a ring of $n$ qudits, fix a base site $r$ and interval lengths $\ell_0,\ell_1,\dots,\ell_{2m-1}$. Going around the ring from $r$, the sites are cut into $2m$ consecutive intervals: the $k$-th interval consists of the sites $r+\sum_{j<k}\ell_j+s \pmod n$ for $0\le s<\ell_k$. The intervals of even index are $A_1,\dots,A_m$ and those of odd index are $B_1,\dots,B_m$, so that the pattern around the ring is $A_1B_1A_2B_2\cdots A_mB_m$; the **subsystem** is $A=A_1\cup\cdots\cup A_m$ and $B$ is its complement.
--
--   For **equal intervals**, $\ell_k=n_a$ for even $k$ and $\ell_k=n_b$ for odd $k$, on a ring of $n=m(n_a+n_b)$ qudits; then $n_A=mn_a$, $n_B=mn_b$, $D_a=q^{n_a}$, $D_b=q^{n_b}$, $D_A=D_a^m$, $D_B=D_b^m$ (Lemma 3).
--
--   **Formalization Note** The base point $r$ is arbitrary, so the pattern may start at any site and at either parity relative to the brickwork layers. Every subset $A$ made of $m$ disjoint contiguous intervals whose complement also consists of $m$ intervals arises this way (take $r$ the first site of one of its intervals).
-- source:
--   Fan, Hunter-Jones, Karch, Kum, Mittal, Quantum Complexity Dynamics for Disjoint Subsystems, arXiv:2609.00126v1, pp. 21-22 (bipartition into m disjoint parts), p. 23 (A_1, A_2 separated by B_1, B_2), p. 26 (Lemma 3: n_a = n_A/m, n_b = n_B/m)

import Mathlib

/-!
# Subsystems made of `m` disjoint intervals on a ring of `n` qudits

Fan, Hunter-Jones, Karch, Kum, Mittal, arXiv:2609.00126v1, Section 3, pp. 22–24 and 26.

Going around the ring from site `r`, the sites are cut into `2m` consecutive intervals of lengths
`ℓ 0, ℓ 1, …, ℓ (2m − 1)`; the intervals with even index are `A_1, A_2, …, A_m` and those with odd
index are `B_1, …, B_m`, so `A` and `B` alternate `A_1 B_1 A_2 B_2 ⋯ A_m B_m`. The interval with
index `k` consists of the sites `r + Σ_{j<k} ℓ j + s (mod n)` for `0 ≤ s < ℓ k`.
-/

noncomputable section

namespace DisjointSubsys

/-- Start (offset from the base point `r`) of the `k`-th interval: `Σ_{j<k} ℓ j`. -/
def intervalStart {m : ℕ} (ℓ : Fin (2 * m) → ℕ) (k : Fin (2 * m)) : ℕ :=
  ∑ j : Fin (2 * m), if j < k then ℓ j else 0

/-- The subsystem `A = A_1 ∪ ⋯ ∪ A_m`: the sites whose offset `(p − r) mod n` from the base point
`r` lies in an interval of even index. -/
def altSubsystem {n m : ℕ} (ℓ : Fin (2 * m) → ℕ) (r : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun p : Fin n => ∃ k : Fin (2 * m), k.val % 2 = 0 ∧
    intervalStart ℓ k ≤ (p.val + n - r.val) % n ∧ (p.val + n - r.val) % n < intervalStart ℓ k + ℓ k

/-- Interval lengths of the equal-size pattern: `n_a` for the `A`-intervals (even index) and `n_b`
for the `B`-intervals (odd index). -/
def equalLengths (m na nb : ℕ) : Fin (2 * m) → ℕ :=
  fun k => if k.val % 2 = 0 then na else nb

/-- `m` equal `A`-intervals of `n_a` qudits alternating with `m` equal `B`-intervals of `n_b` qudits
on the ring of `n = m (n_a + n_b)` qudits, starting at site `r` (Lemma 3, p. 26). -/
def equalSubsystem (m na nb : ℕ) (r : Fin (m * (na + nb))) : Finset (Fin (m * (na + nb))) :=
  altSubsystem (equalLengths m na nb) r

end DisjointSubsys


