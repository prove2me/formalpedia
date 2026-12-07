-- Prove2me | Definitions.hex_36.hex_b5.Def_DCPFourierNoGo_SimonStep3
-- name    : DCPFourierNoGo_SimonStep3
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:20:53.831462+00:00
-- url     : https://prove2.me/theorems/36b5149b-23e4-5cad-a7de-acd99fa8bb28
-- title:
--   Simon's Step-3 summaries, digests, $\mathrm{BAD}$ and the states $\rho^{(3)}_d$, $\widehat{\rho}^{(3,\ell)}_d$
-- statement:
--   Split the $m=L\cdot s$ coordinates into $L$ blocks of $s$ coordinates (Simon's $s=c\log n$), so $b=(b^{(1)},\dots,b^{(L)})$ and $y=(y^{(1)},\dots,y^{(L)})$. With summary length $r$ (Simon's $r=\log n$), the **exact summary** of block $i$ is
--
--   $$
--   g_{y^{(i)}}(b^{(i)})=\Big\lfloor\frac{2^r}{N}\big(\langle y^{(i)},b^{(i)}\rangle\bmod N\big)\Big\rfloor\in\{0,\dots,2^r-1\},
--   $$
--
--   the $r$ most significant bits of the block subset sum (Step 3 of [Sim26]).
--
--   **Digests** (Definition 4.2). For a shift $\ell$ (the paper takes $\ell=\lfloor 2n/3\rfloor$), write $y_j=2^\ell q_j+u_j$ with $0\le u_j<2^\ell$, so $0\le q_j<2^{n-\ell}$. The digest of $y_j$ is $q_j$, its $n-\ell$ most significant bits, and the digest range has size $K=2^{n-\ell}$. The **reconstructed summary** is $\big\lfloor\frac{2^r}{N}(\langle 2^\ell q^{(i)},b^{(i)}\rangle\bmod N)\big\rfloor$.
--
--   **BAD** (Definition 4.3) is the set of $y\in\mathbb Z_N^m$ for which some block $i\in[L]$ and some $b^{(i)}\in\{0,1\}^s$ give different exact and reconstructed summaries. $\Pr_{y}[y\in\mathrm{BAD}]$ is taken for $y$ uniform on $\mathbb Z_N^m$.
--
--   **Step-3 states.** With $g(b)=(g_{y^{(1)}}(b^{(1)}),\dots,g_{y^{(L)}}(b^{(L)}))$,
--
--   $$
--   \rho^{(3)}_d=\frac{1}{2^mN^m}\sum_{y}\sum_{z\in\mathbb Z_{N/2}}\sum_{\substack{b,b':\ f^1_y(b)=f^1_y(b')=z}}(-1)^{d(f^0_y(b)-f^0_y(b'))}\,|z\rangle\langle z|\otimes|b,f^0_y(b),g(b)\rangle\langle b',f^0_y(b'),g(b')|
--   $$
--
--   is Simon's exact Step-3 state after the Fourier labels $y$ are discarded. $\widehat{\rho}^{(3,\ell)}_d$ is the same expression with every summary replaced by its reconstruction from the digests, which are then discarded.
--
--   These objects carry Claims 4.4 and 4.5 and Corollary 2.2.
--
--   **Formalization Note** Coordinates are `Fin L × Fin s`, with $(i,t)$ the $t$-th entry of block $i$. Summaries lie in `Fin (2^r)`. The paper's $H_j(y_j)=q_j+1\in[K]$ is encoded as $q_j\in$ `Fin K`. The subset-sum value $z$ stays in the Step-3 state as a classical register: only the labels are discarded. `digestFamily ℓ n` is Definition 4.2's digest family as input to Theorem 2.1, and `digestShift n` $=\lfloor 2n/3\rfloor$.
-- source:
--   Gupte, Ragavan, Zhandry, A Fourier-Label Information-Loss Barrier for Dihedral Coset Algorithms, arXiv:2609.40062v1, Section 2.4 p. 4 (Step 3); Definition 4.2 pp. 9-10; Definition 4.3 p. 10; Claim 4.5 p. 10

import Mathlib
import Definitions.hex_8e.hex_b8.Def_DCPFourierNoGo_RegevState

/-!
Gupte, Ragavan, Zhandry, arXiv:2609.40062v1: Step 3 of Simon's algorithm (Section 2.4, p. 4),
the digest functions and reconstructed summaries (Definition 4.2, pp. 9-10), the set `BAD`
(Definition 4.3, p. 10), and the Step-3 states `ρ^{(3)}_d`, `ρ̂^{(3,ℓ)}_d` of Claim 4.5 (p. 10).

Conventions.
* The `m = L·s` samples are indexed by `Fin L × Fin s`: coordinate `(i, t)` is the `t`-th entry
  of block `i`. The paper's block size is `s = c log n` and its summary length `r = log n`; here
  `L`, `s`, `r` are arbitrary naturals and the statements carry the hypotheses they need.
* A Step-3 summary of a block is an element of `Fin (2^r)` (`r` bits).
* `ℓ` is the digest shift; Definition 4.2 takes `ℓ = ⌊2n/3⌋` (`digestShift n`).
-/

open scoped BigOperators

namespace DCPFourierNoGo

/-- The coordinate set of `m = L·s` samples split into `L` blocks of `s` coordinates. -/
abbrev Coord (L s : ℕ) : Type := Fin L × Fin s

/-- The block inner product `⟨y^{(i)}, b^{(i)}⟩ mod N` of block `i` (Section 2.4, p. 4). -/
def blockIP {n L s : ℕ} (y : Coord L s → ZMod (2 ^ n)) (b : Coord L s → Bool) (i : Fin L) :
    ZMod (2 ^ n) :=
  ∑ t : Fin s, if b (i, t) then y (i, t) else 0

/-- `⌊(2^r / N) · v⌋` for `v ∈ Z_N` (as an integer in `[0, N)`): the `r` most significant bits
of `v` (Section 2.4, p. 4; Definition 4.2, p. 9). -/
def topBits (r n : ℕ) (v : ZMod (2 ^ n)) : Fin (2 ^ r) :=
  ⟨2 ^ r * v.val / 2 ^ n, Nat.div_lt_of_lt_mul (by
    rw [mul_comm]
    exact Nat.mul_lt_mul_of_pos_right (ZMod.val_lt v) (by positivity))⟩

/-- **Simon's exact Step-3 summaries** (Section 2.4, p. 4; p. 9):
`g_{y^{(i)}}(b^{(i)}) = ⌊(2^r/N)(⟨y^{(i)}, b^{(i)}⟩ mod N)⌋` for every block `i`. -/
def exactSummary (r : ℕ) {n L s : ℕ} (y : Coord L s → ZMod (2 ^ n)) (b : Coord L s → Bool) :
    Fin L → Fin (2 ^ r) :=
  fun i => topBits r n (blockIP y b i)

/-- **Digest** (Definition 4.2, p. 9): writing `y_j = 2^ℓ q_j + u_j` with `0 ≤ u_j < 2^ℓ`, the
digest of `y_j` is `q_j = ⌊y_j / 2^ℓ⌋ ∈ [0, 2^{n−ℓ})`, the `n − ℓ` most significant bits of
`y_j`. (The paper's `H_j(y_j) = q_j + 1 ∈ [K]` is `q_j ∈ Fin K` here, `K = 2^{n−ℓ}`.) -/
def digest (ℓ n : ℕ) (yj : ZMod (2 ^ n)) : Fin (2 ^ (n - ℓ)) :=
  ⟨yj.val / 2 ^ ℓ, (Nat.div_lt_iff_lt_mul (by positivity)).2 (by
    calc yj.val < 2 ^ n := ZMod.val_lt yj
      _ ≤ 2 ^ (n - ℓ + ℓ) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 2 ^ (n - ℓ) * 2 ^ ℓ := pow_add 2 (n - ℓ) ℓ)⟩

/-- `ℓ = ⌊2n/3⌋`, the digest shift of Definition 4.2 (p. 9). -/
def digestShift (n : ℕ) : ℕ := 2 * n / 3

/-- The digest functions of Definition 4.2 as a digest family for Theorem 2.1:
`H_j(y_j) = q_j`, the same function for every coordinate `j`, with range `[K]`, `K = 2^{n−ℓ}`. -/
def digestFamily (ℓ n : ℕ) {ι : Type} : ι → ZMod (2 ^ n) → Fin (2 ^ (n - ℓ)) :=
  fun _ yj => digest ℓ n yj

/-- **Reconstructed summaries** (Definition 4.2, pp. 9-10): the summary of block `i` computed
from the digests only, `⌊(2^r/N)(⟨2^ℓ q^{(i)}, b^{(i)}⟩ mod N)⌋`. -/
def reconSummary (r ℓ : ℕ) {n L s : ℕ} (y : Coord L s → ZMod (2 ^ n)) (b : Coord L s → Bool) :
    Fin L → Fin (2 ^ r) :=
  fun i => topBits r n
    (∑ t : Fin s, if b (i, t) then (((2 ^ ℓ * (digest ℓ n (y (i, t))).val : ℕ)) : ZMod (2 ^ n))
      else 0)

/-- **The set `BAD`** (Definition 4.3, p. 10): label vectors `y ∈ Z_N^m` for which some block
`i ∈ [L]` and some string `b^{(i)} ∈ {0,1}^s` give different exact and reconstructed summaries
(inequality (5)). -/
def BAD (r ℓ : ℕ) {n L s : ℕ} : Set (Coord L s → ZMod (2 ^ n)) :=
  {y | ∃ i : Fin L, ∃ bi : Fin s → Bool,
    exactSummary r y (fun c => if c.1 = i then bi c.2 else false) i ≠
      reconSummary r ℓ y (fun c => if c.1 = i then bi c.2 else false) i}

/-- `Pr_{y ← Z_N^m}[y ∈ BAD]` for `y` uniform on `Z_N^m` (Claim 4.4, p. 10). -/
noncomputable def badProb (r ℓ n L s : ℕ) : ℝ := by
  classical
  exact ((Finset.univ.filter fun y : Coord L s → ZMod (2 ^ n) => y ∈ BAD r ℓ).card : ℝ) /
    (Fintype.card (Coord L s → ZMod (2 ^ n)) : ℝ)

/-- Computational basis of the Step-3 system after the Fourier labels are discarded: the
classical subset-sum register `z ∈ Z_{N/2}` and the quantum register
`(b, h, g^{(1)}, …, g^{(L)})`. -/
abbrev Step3Space (r L s n : ℕ) : Type :=
  ZMod (2 ^ (n - 1)) × ((Coord L s → Bool) × Bool × (Fin L → Fin (2 ^ r)))

/-- The Step-3 state with summaries computed by `g` and the labels `y` discarded:
`(1/(2^m N^m)) Σ_y Σ_z Σ_{b,b′ : f¹_y(b) = f¹_y(b′) = z} (-1)^{d(f⁰_y(b) − f⁰_y(b′))}
|z⟩⟨z| ⊗ |b, f⁰_y(b), g_y(b)⟩⟨b′, f⁰_y(b′), g_y(b′)|`. -/
noncomputable def rho3Of {r L s n : ℕ}
    (g : (Coord L s → ZMod (2 ^ n)) → (Coord L s → Bool) → Fin L → Fin (2 ^ r))
    (d : ZMod (2 ^ n)) : Matrix (Step3Space r L s n) (Step3Space r L s n) ℂ :=
  ((2 : ℂ) ^ (L * s) * ((2 : ℂ) ^ n) ^ (L * s))⁻¹ •
    ∑ y : Coord L s → ZMod (2 ^ n), ∑ z : ZMod (2 ^ (n - 1)),
      ∑ b : Coord L s → Bool, ∑ b' : Coord L s → Bool,
      if f1 n y b = z ∧ f1 n y b' = z then
        (phase n d (f0 n y b) * phase n d (f0 n y b')) •
          Matrix.single ((z, (b, f0 n y b, g y b)) : Step3Space r L s n)
            (z, (b', f0 n y b', g y b')) (1 : ℂ)
      else 0

/-- **`ρ^{(3)}_d`** (Section 2.4, p. 4; Claim 4.5, p. 10): Simon's exact Step-3 state
(summaries `g_{y^{(i)}}(b^{(i)})` computed from the labels) after discarding the Fourier labels
`y`; the subset-sum value `z` is kept as a classical register. -/
noncomputable def rho3 (r : ℕ) {L s n : ℕ} (d : ZMod (2 ^ n)) :
    Matrix (Step3Space r L s n) (Step3Space r L s n) ℂ :=
  rho3Of (fun y b => exactSummary r y b) d

/-- **`ρ̂^{(3,ℓ)}_d`** (Claim 4.5, p. 10): the Step-3 state with the summaries computed from the
digests `q_1, …, q_m` (Definition 4.2), after discarding the digests (and the labels); `z` is
kept as a classical register. -/
noncomputable def rho3hat (r ℓ : ℕ) {L s n : ℕ} (d : ZMod (2 ^ n)) :
    Matrix (Step3Space r L s n) (Step3Space r L s n) ℂ :=
  rho3Of (fun y b => reconSummary r ℓ y b) d

end DCPFourierNoGo


