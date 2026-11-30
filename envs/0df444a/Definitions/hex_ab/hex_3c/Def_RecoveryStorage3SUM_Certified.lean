-- Prove2me | Definitions.hex_ab.hex_3c.Def_RecoveryStorage3SUM_Certified
-- name    : RecoveryStorage3SUM_Certified
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T12:09:20.639448+00:00
-- url     : https://prove2.me/theorems/ab3ce76e-58b5-5005-b2fc-c4befa63e404
-- title:
--   Certification quantities for the 3SUM data structure
-- statement:
--   Quantities used by the certification step of Section 5.3, which makes every answer of the data structure correct. Fix integer sets $A,B$, a modulus $p$ and a target $c$, and let $r = c \bmod p$.
--
--   1. The **class** of $r$ is the set of all pairs $(a,b)\in A\times B$ with $a+b\equiv r \pmod p$, marked or unmarked.
--   2. The two check sums are
--   $$\Phi(c)=\sum_{(a,b)\text{ in the class of } r}(a+b-c)^2,\qquad \widehat\Phi(c)=\sum_{(a,b)\in \mathrm{out}}(a+b-c)^2,$$
--   where $\mathrm{out}$ is the output of $\mathrm{Recover}(r)$. The run is **certified** for $c$ if $\Phi(c)=\widehat\Phi(c)$.
--   3. The power sums of the class are $U_e(r)=\sum_{(a,b)\text{ in the class of } r}(a+b)^e$.
--   4. The residue power sums are $S_e[u]=\sum_{a\in A,\ a\equiv u}a^e$ and $T_e[u]=\sum_{b\in B,\ b\equiv u}b^e$; both are written `pw`.
--
--   These quantities let the query procedure decide, for every target and every run, whether the computed value $z_j(c)$ is exact.
-- source:
--   Carmel, Kosoburd, Krauthgamer, STOC 2027 submission #561, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/561.pdf

import Mathlib
import Definitions.hex_59.hex_01.Def_RecoveryStorage3SUM_Adaptive_Construction

set_option autoImplicit false

namespace RecoveryStorage3SUM.Certified

open RecoveryStorage3SUM.Adaptive

/-- The class of `r`: all pairs `(a, b) ∈ A × B` with `a + b ≡ r (mod p)`, marked or unmarked. -/
def resClass (A B : Finset ℤ) (p r : ℕ) : Finset (ℤ × ℤ) :=
  (A ×ˢ B).filter fun x => residue p (x.1 + x.2) = r

/-- `Φ(c) = ∑ (a + b - c)²` over the class of `r = c mod p`. -/
def phi (A B : Finset ℤ) (p : ℕ) (c : ℤ) : ℤ :=
  ∑ x ∈ resClass A B p (residue p c), (x.1 + x.2 - c) ^ 2

/-- `Φ̂(c) = ∑ (a + b - c)²` over all pairs of the output `out` of `Recover(r)`. -/
def phiHat (out : Finset (ℤ × ℤ)) (c : ℤ) : ℤ :=
  ∑ x ∈ out, (x.1 + x.2 - c) ^ 2

/-- The run is certified for `c` when `Φ(c) = Φ̂(c)`. -/
def Certified (A B : Finset ℤ) (p : ℕ) (out : Finset (ℤ × ℤ)) (c : ℤ) : Prop :=
  phi A B p c = phiHat out c

/-- `U_e(r) = ∑ (a + b)^e` over the class of `r`. -/
def U (A B : Finset ℤ) (p e r : ℕ) : ℤ :=
  ∑ x ∈ resClass A B p r, (x.1 + x.2) ^ e

/-- `S_e[u] = ∑_{a ∈ X, a ≡ u (mod p)} a^e`; the paper's `S_e` is `pw A` and its `T_e` is `pw B`. -/
def pw (X : Finset ℤ) (p e u : ℕ) : ℤ :=
  ∑ a ∈ X.filter (fun a => residue p a = u), a ^ e

end RecoveryStorage3SUM.Certified


