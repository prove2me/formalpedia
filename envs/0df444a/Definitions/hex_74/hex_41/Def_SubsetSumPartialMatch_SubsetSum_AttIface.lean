-- Prove2me | Definitions.hex_74.hex_41.Def_SubsetSumPartialMatch_SubsetSum_AttIface
-- name    : SubsetSumPartialMatch_SubsetSum_AttIface
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T18:35:10.448881+00:00
-- url     : https://prove2.me/theorems/744179d4-d0d7-4a71-ae07-bd73283220ce
-- title:
--   One attempt of Theorem 2.2: half-lists, bucket scan counts and caps
-- statement:
--   Objects used by one attempt of the many-sums procedure in the proof of Theorem 2.2, for $6\mid n$, a split point $\ell$ and a layer $w$ (with $s=3w/n$).
--
--   1. **Split point.** For rational $l,r$, the attempt in layer $w$ of an instance of length $n$ uses $\ell=\operatorname{splitPoint}(n',l,r,3w/n')$ with $n'=6\lceil n/6\rceil$.
--   2. **Half-lists.** The left list $\{0,1\}^{n/3+\ell}\times0^{2n/3-\ell}$ is the set of sums $a_1+a_2$ with $a_1$ binary on $[0,m)$ and $a_2$ binary on $[m,n/3+\ell)$, $m=\lfloor(n/3+\ell)/2\rfloor$. The right list $T_{n/3,s}\times0^\ell\times\{0,1\}^{2n/3-\ell}$ is the set of sums $b_1+b_2$ with $b_1\in\{-1,0,1\}$ on $[0,n/6)$ and binary on the first half of $[n/3+\ell,n)$, $b_2\in\{-1,0,1\}$ on $[n/6,n/3)$ and binary on the second half, each with at most $w$ nonzero prefix entries and $w$ in total.
--   3. **Bucket scan.** For a power of two $p$, $q\mid p$, and residues $x_1,x_2\in[0,p)$, the pair is *scanned* when $\lfloor x_1/q\rfloor+\lfloor x_2/q\rfloor\equiv0$ or $-1\pmod{p/q}$; every pair with $(x_1+x_2)\bmod p<q$ is scanned. With $x_1=\alpha\,a_1\cdot z\bmod p$ and $x_2=(\alpha\,a_2\cdot z+\beta)\bmod p$ (and $x_1=-\alpha\,b_1\cdot z$, $x_2=\alpha(\tau-b_2\cdot z)+\beta$ on the right), $\mathrm{scan}_L$ and $\mathrm{scan}_R$ count the scanned pairs.
--   4. **Caps.** With $t=\lfloor\log_2 N\rfloor$,
--   $$\mathrm{cap}_L=\Bigl\lfloor\frac{16n^2\,2^{n/3+\ell}}{2^t}\Bigr\rfloor,\qquad \mathrm{cap}_R=\Bigl\lfloor\frac{16n^2\binom{n/3}{w}2^w2^{2n/3-\ell}}{2^t}\Bigr\rfloor,$$
--   that is $16n^2$ times the expected filtered list sizes $|A|q/p$ and $|B|q/p$; an attempt aborts, with output $[-1]$, when a scan count exceeds its cap.
--
--   These objects make the source's "abort an attempt after $n^2$ times its expected cost" explicit for the bucket form of the meet-in-the-middle enumeration of Lemma 2.7.
-- source:
--   B. Li, L. Ye, Subset Sum via Partial Match, STOC 2027 submission #24, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/24.pdf, proof of Lemma 2.7 (p. 13: split each block into halves, half-lists A1, A2, B1, B2, right half-prefixes with at most sn/3 nonzero entries) and "Putting things together" (p. 14: abort an attempt above a fixed multiple of its expected cost).

import Mathlib
import Definitions.hex_73.hex_93.Def_SubsetSumPartialMatch_SubsetSum_Reduction
import Definitions.hex_28.hex_c1.Def_SubsetSumPartialMatch_SubsetSum_Thm22Iface

namespace SubsetSumPartialMatch.SubsetSum

/-- The split point `ℓ` used by one attempt in layer `w` on the padded length: the
`splitPoint` of Section 2.2 at `n' = padLen n` and `s = 3w/n'`, for rational `l, r`. -/
noncomputable def attSplit (l r : ℚ) (n w : ℕ) : ℕ :=
  splitPoint (padLen n) (l : ℝ) (r : ℝ) (density (padLen n) w)

/-- The number of nonzero entries of `b` in the prefix (the first `n/3` coordinates). -/
def prefixNnz {n : ℕ} (b : Fin n → ℤ) : ℕ :=
  (Finset.univ.filter fun i : Fin n => i.val < n / 3 ∧ b i ≠ 0).card

/-- The cut of the left support `[0, n/3 + ℓ)` into two halves. -/
def leftMid (n ℓ : ℕ) : ℕ := (n / 3 + ℓ) / 2

/-- The cut of the second outside block `[n/3 + ℓ, n)` into two halves. -/
def rightMid (n ℓ : ℕ) : ℕ := n / 3 + ℓ + (n - (n / 3 + ℓ)) / 2

/-- First left half-list: binary vectors supported on `[0, leftMid)`. -/
def leftHalf1 (n ℓ : ℕ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset fun i : Fin n => if i.val < leftMid n ℓ then {0, 1} else {0}

/-- Second left half-list: binary vectors supported on `[leftMid, n/3 + ℓ)`. -/
def leftHalf2 (n ℓ : ℕ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset fun i : Fin n =>
    if leftMid n ℓ ≤ i.val ∧ i.val < n / 3 + ℓ then {0, 1} else {0}

/-- First right half-list: entries in `{-1,0,1}` on the first half `[0, n/6)` of the prefix with
at most `w` nonzero entries, binary on the first half `[n/3+ℓ, rightMid)` of the second outside
block, zero elsewhere. -/
def rightHalf1 (n ℓ w : ℕ) : Finset (Fin n → ℤ) :=
  (Fintype.piFinset fun i : Fin n =>
    if i.val < n / 6 then {-1, 0, 1}
    else if n / 3 + ℓ ≤ i.val ∧ i.val < rightMid n ℓ then {0, 1} else {0}).filter
    fun b => prefixNnz b ≤ w

/-- Second right half-list: entries in `{-1,0,1}` on the second half `[n/6, n/3)` of the prefix
with at most `w` nonzero entries, binary on `[rightMid, n)`, zero elsewhere. -/
def rightHalf2 (n ℓ w : ℕ) : Finset (Fin n → ℤ) :=
  (Fintype.piFinset fun i : Fin n =>
    if n / 6 ≤ i.val ∧ i.val < n / 3 then {-1, 0, 1}
    else if rightMid n ℓ ≤ i.val then {0, 1} else {0}).filter
    fun b => prefixNnz b ≤ w

/-- The bucket test of the bucket meet-in-the-middle enumeration. For residues
`x₁, x₂ ∈ [0, p)` with buckets `⌊x/q⌋ ∈ [0, p/q)`, the pair is scanned when the buckets add up
to `0` or `-1` modulo `p/q`; every pair with `(x₁ + x₂) mod p < q` is scanned. -/
def Scanned (p q : ℕ) (x₁ x₂ : ℤ) : Prop :=
  (x₁ / q + x₂ / q) % ((p / q : ℕ) : ℤ) = 0 ∨
    (x₁ / q + x₂ / q) % ((p / q : ℕ) : ℤ) = ((p / q : ℕ) : ℤ) - 1

open Classical in
/-- The number of scanned left pairs `(a₁, a₂)`, where `a = a₁ + a₂` has left key
`α a·z + β = (α a₁·z) + (α a₂·z + β)`. -/
noncomputable def scanLeft {n : ℕ} (z : Fin n → ℤ) (ℓ p q α β : ℕ) : ℕ :=
  ((leftHalf1 n ℓ ×ˢ leftHalf2 n ℓ).filter fun ab =>
    Scanned p q (((α : ℤ) * dot ab.1 z) % (p : ℤ))
      (((α : ℤ) * dot ab.2 z + β) % (p : ℤ))).card

open Classical in
/-- The number of scanned right pairs `(b₁, b₂)` with `w` nonzero prefix entries in total, where
`b = b₁ + b₂` has right key `τ - b·z` and
`α (τ - b·z) + β = (-α b₁·z) + (α (τ - b₂·z) + β)`. -/
noncomputable def scanRight {n : ℕ} (z : Fin n → ℤ) (τ : ℤ) (ℓ w p q α β : ℕ) : ℕ :=
  ((rightHalf1 n ℓ w ×ˢ rightHalf2 n ℓ w).filter fun bb =>
    prefixNnz bb.1 + prefixNnz bb.2 = w ∧
    Scanned p q ((-((α : ℤ) * dot bb.1 z)) % (p : ℤ))
      (((α : ℤ) * (τ - dot bb.2 z) + β) % (p : ℤ))).card

/-- The cap on scanned left pairs: `16 n² |A| / 2^{⌊log₂ N⌋}` with `|A| = 2^{n/3+ℓ}`. -/
def capLeft (n ℓ N : ℕ) : ℕ := 16 * n ^ 2 * 2 ^ (n / 3 + ℓ) / 2 ^ Nat.log 2 N

/-- The cap on scanned right pairs: `16 n² |B| / 2^{⌊log₂ N⌋}` with
`|B| = C(n/3, w) 2^w 2^{n - n/3 - ℓ}`. -/
def capRight (n ℓ w N : ℕ) : ℕ :=
  16 * n ^ 2 * ((n / 3).choose w * 2 ^ w * 2 ^ (n - n / 3 - ℓ)) / 2 ^ Nat.log 2 N

/-- The output of an aborted enumeration. -/
def abortWords : List ℤ := [-1]

end SubsetSumPartialMatch.SubsetSum


