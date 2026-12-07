-- Prove2me | Definitions.hex_b6.hex_ea.Def_syracuseAffineCertificate
-- name    : syracuseAffineCertificate
-- status  : Definition
-- author  : @ichxorya
-- created : 2026-12-07T05:02:21.592706+00:00
-- url     : https://prove2.me/theorems/b6ea9fb5-c170-58f9-acb1-f81657db7bf5
-- title:
--   Uniform affine (Terras) descent certificate for a residue class modulo $2^K$
-- statement:
--   Let $T(n)$ be the odd part of $3n+1$ (the Syracuse map `syracuseStep`). For $K\ge 1$ and an odd residue $r<2^K$, consider the residue class
--   $$
--   \mathcal C_{K,r}=\{\,r+2^K j : j\in\mathbb N\,\}.
--   $$
--   The Boolean $\mathrm{cert}(K,r)$ certifies, by a finite computation on $(K,r)$ alone, that **every** member of $\mathcal C_{K,r}$ has a Syracuse iterate strictly below itself.
--
--   The computation follows the class as an affine family $x=a+b\,j$, starting from $(a,b)=(r,2^K)$, so that $3x+1=(3a+1)+3b\,j$. At each state it tries two moves.
--
--   1. **Final step.** Let $G=\gcd(3a+1,\,3b,\,2^K)$, a power of two that divides $3x+1$ for every $j$. Then $T(x)\le \frac{3a+1}{G}+\frac{3b}{G}\,j$. If $\frac{3a+1}{G}<r$ and $\frac{3b}{G}\le 2^K$, the whole class descends, and the certificate succeeds.
--   2. **Exact step.** Let $d=\gcd(3a+1,2^K)$. If $2d\mid 3b$ and $c=\frac{3a+1}{d}$ is odd, then $3x+1=d\,(c+e\,j)$ with $e=\frac{3b}{d}$ even. So $c+e\,j$ is odd, $T(x)=c+e\,j$ for every $j$, and the computation continues from $(c,e)$.
--
--   At most $K+1$ moves are tried. This is the uniform (coefficient) stopping-time criterion of Terras: along the class, the parity vector is forced for as long as the 2-adic valuations are determined modulo $2^K$.
--
--   The definition is designed for sieving residual descent statements. A hypothesis $\mathrm{cert}(K,\,n \bmod 2^K)=\mathrm{false}$ removes, at once, every residue class modulo $2^K$ on which uniform descent is certified. Each check uses only `Nat.gcd`, division and comparisons, so the kernel evaluates it quickly on concrete residues.
--
--   **Formalization Note** `syracuseAffineCertSearch r M f a b` is the search with fuel `f`, and `syracuseAffineCertificate K r` additionally requires $r$ odd and uses $M=2^K$ and fuel $K+1$. The definition is sorry-free and has no imports. Its soundness is the separate theorem `syracuse_descent_of_affine_certificate`.
-- source:
--   R. Terras, A stopping time problem on the positive integers, Acta Arith. 30 (1976) 241-252 (stopping time vs. coefficient stopping time on residue classes mod 2^k); J. C. Lagarias, The 3x+1 problem and its generalizations, Amer. Math. Monthly 92 (1985) 3-23 (survey of the parity-vector / residue-class correspondence), https://websites.umich.edu/~lagarias/3x%2B1.html

/-- Search for a uniform Syracuse descent certificate on an affine family.

The state `(a, b)` stands for the family `x = a + b * j` (`j : Nat`), and `M` is the
modulus `2 ^ K` of the starting residue class `r`. Every member satisfies
`3 * x + 1 = (3 * a + 1) + (3 * b) * j`.

* **Final (loose) step.** `G = gcd (gcd (3 * a + 1) (3 * b)) M` is a power of two dividing
  `3 * x + 1` for every `j`. Hence `T x ≤ (3 * a + 1) / G + (3 * b) / G * j`. If
  `(3 * a + 1) / G < r` and `(3 * b) / G ≤ M`, the image lies strictly below `r + M * j`.
* **Exact step.** Put `d = gcd (3 * a + 1) M`. If `2 * d ∣ 3 * b` and
  `c = (3 * a + 1) / d` is odd, then `3 * x + 1 = d * (c + e * j)` with `e = 3 * b / d`
  even. So `T x = c + e * j` for every `j`, and the search continues from `(c, e)`. -/
def syracuseAffineCertSearch (r M : Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | f + 1, a, b =>
    (decide ((3 * a + 1) / Nat.gcd (Nat.gcd (3 * a + 1) (3 * b)) M < r) &&
        decide ((3 * b) / Nat.gcd (Nat.gcd (3 * a + 1) (3 * b)) M ≤ M)) ||
      (((3 * b) % (2 * Nat.gcd (3 * a + 1) M) == 0) &&
        ((3 * a + 1) / Nat.gcd (3 * a + 1) M % 2 == 1) &&
        syracuseAffineCertSearch r M f ((3 * a + 1) / Nat.gcd (3 * a + 1) M)
          ((3 * b) / Nat.gcd (3 * a + 1) M))

/-- A uniform affine descent certificate for the odd residue class `r` modulo `2 ^ K`. It
returns `true` when following the Syracuse map along the whole class `r + 2 ^ K * j`, with
exact 2-adic valuations and then one final step with at least the known power of two,
reaches a value strictly below `r + 2 ^ K * j` for every `j`. This is Terras' uniform
(coefficient) stopping-time criterion for the class. -/
def syracuseAffineCertificate (K r : Nat) : Bool :=
  (r % 2 == 1) && syracuseAffineCertSearch r (2 ^ K) (K + 1) r (2 ^ K)


