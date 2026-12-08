-- Prove2me | Definitions.hex_33.hex_04.Def_PhotonicLXEB_acClosedBS
-- name    : PhotonicLXEB_acClosedBS
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:10:55.540335+00:00
-- url     : https://prove2.me/theorems/33042664-ab5e-5829-8a81-bbdb4824aedb
-- title:
--   Closed form of $\mathrm{AC}(m,n)$: $\binom{n+m-1}{n}\cdot$(39)
-- statement:
--   `lxeClosedBS m n` is the right-hand side of Eq. (39),
--   $$2^nn!\sum_{r=0}^{\lfloor n/2\rfloor}\frac{2n-4r+1}{2n-2r+1}\,\frac{16^{-r}\binom{2r}r}{\binom{2n-2r}{n-r}\,(\frac m2)_r\,(\frac{m+1}2)_{n-r}},$$
--   and `acClosedBS m n` $=\binom{n+m-1}{n}\cdot$ `lxeClosedBS m n` $=|\mathcal S_{m,n}|\cdot(39)$, defined for every $m\ge1$. By Proposition 3 and Eq. (65) it equals $\mathrm{AC}(m,n)$ when $1\le n\le m$; Lemma 5 and its proof ((D45)–(D46)) use it also for $m<n$.
-- source:
--   arXiv:2604.15258v2, Proposition 3, Eq. (39), p. 12; Eqs. (D45)-(D46), p. 41

import Mathlib
import Definitions.hex_43.hex_86.Def_PhotonicLXEB_poch

namespace PhotonicLXEB

/-!
# The closed form of `AC(m, n)` used in Lemma 5

Kolarovszki, Kaposi, Zimborás, Oszmaniec, arXiv:2604.15258v2, Proposition 3, Eq. (39), p. 12;
Appendix D 2, Eqs. (D45)–(D46), p. 41.

`lxeClosedBS m n` is the right-hand side of Eq. (39),
`2^n n! Σ_{r=0}^{⌊n/2⌋} (2n − 4r + 1)/(2n − 2r + 1) · 16^{−r} C(2r, r) / (C(2n − 2r, n − r) (m/2)_r ((m+1)/2)_{n−r})`,
and `acClosedBS m n = |S_{m,n}| · lxeClosedBS m n = C(n + m − 1, n) · lxeClosedBS m n`. By
Proposition 3 and Eq. (65), `acClosedBS m n = AC(m, n)` whenever `1 ≤ n ≤ m`. Lemma 5 (and its proof,
Eqs. (D45)–(D46)) applies it to sequences `m_n` that may be smaller than `n`, where no collision-free
state exists but the closed form is still defined (for `m ≥ 1`).
-/

/-- The right-hand side of Eq. (39). -/
noncomputable def lxeClosedBS (m n : ℕ) : ℝ :=
  (2 : ℝ) ^ n * (Nat.factorial n : ℝ) *
    ∑ r ∈ Finset.range (n / 2 + 1),
      (2 * (n : ℝ) - 4 * r + 1) / (2 * (n : ℝ) - 2 * r + 1) *
        ((Nat.choose (2 * r) r : ℝ) /
          ((16 : ℝ) ^ r * (Nat.choose (2 * n - 2 * r) (n - r) : ℝ) *
            poch ((m : ℝ) / 2) r * poch (((m : ℝ) + 1) / 2) (n - r)))

/-- `C(n + m − 1, n) · (39)`: the closed form `|S_{m,n}| LXE^{(n)}_ref(|n₀⟩⟨n₀|)` of `AC(m, n)`
(Eqs. (D45)–(D46)), defined for every `m ≥ 1`. -/
noncomputable def acClosedBS (m n : ℕ) : ℝ :=
  (Nat.choose (n + m - 1) n : ℝ) * lxeClosedBS m n

end PhotonicLXEB


