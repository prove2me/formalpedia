-- Prove2me | Definitions.hex_89.hex_c4.Def_CityLyu
-- name    : CityLyu
-- status  : Definition
-- author  : @axhoover
-- created : 2026-12-07T22:26:50.046638+00:00
-- url     : https://prove2.me/theorems/89c4ebfe-1490-55b4-8100-82b1764d8455
-- title:
--   Fiat–Shamir with aborts: Lyubashevsky's lattice identification scheme (definitions)
-- statement:
--   The model shared by every statement of the mission: the matrix-SIS identification scheme of Lyubashevsky with uniform-interval masking. `prob s p` is the probability of the event `p` under the uniform distribution on the finite set `s` ($0$ if `s` is empty). `box m b` is the integer box $[-b,b]^m$ and `InBox b z` means $\|z\|_\infty\le b$. `chal k κ` is the challenge space $\{c\in\{-1,0,1\}^k:\sum_i|c_i|\le\kappa\}$ and `keys m k d` the set of $m\times k$ integer matrices with entries in $[-d,d]$ (as entry functions). For a public matrix $A\in\mathbb{Z}_q^{n\times m}$ and a secret $S\in\mathbb{Z}^{m\times k}$: `red q` reduces an integer vector mod $q$; `pk A S` is the public key $T=AS \bmod q$; `com A y` is the commitment $w=Ay \bmod q$; `resp S y c` is the response $z=y+Sc$ over $\mathbb{Z}$; `Verify A T b w c z` is the verifier's predicate $Az=w+Tc \pmod q$ and $\|z\|_\infty\le b$; `Masks S κ β` is the masking condition $\|Sc\|_\infty\le\beta$ for every challenge. `honest A S b y c` is the released transcript $(w,c,z)$ of an honest run, or `none` if the rejection test $\|y+Sc\|_\infty\le b$ fails; `view A S b y c` is the full view $(w,c,z\text{ or }\bot)$, with the commitment visible on abort. `sim A T z c` is the simulator output $(Az-Tc,\,c,\,z)$. `extract S c c' z z'` is $(z-z')-S(c-c')$. `IsSIS A b u` says $u\ne0$, $\|u\|_\infty\le b$ and $Au=0 \pmod q$ (a homogeneous SIS solution; a meaningful target only when $b<q$). `accRate B β` is $\rho=\frac{2(B-\beta)+1}{2B+1}$.
-- source:
--   V. Lyubashevsky, Fiat–Shamir with Aborts: Applications to Lattice and Factoring-Based Signatures, ASIACRYPT 2009, https://doi.org/10.1007/978-3-642-10366-7_35; V. Lyubashevsky, Lattice Signatures Without Trapdoors, EUROCRYPT 2012, https://eprint.iacr.org/2011/537 (cited by content; internal numbering not checked)

import Mathlib

/-!
# Fiat–Shamir with aborts: Lyubashevsky's lattice identification scheme

Matrix-SIS version with uniform-interval masking (Lyubashevsky, ASIACRYPT 2009), challenge space
`{c ∈ {-1,0,1}^k : ‖c‖₁ ≤ κ}` (Lyubashevsky, EUROCRYPT 2012).

* public matrix `A : Matrix (Fin n) (Fin m) (ZMod q)`;
* secret `S : Matrix (Fin m) (Fin k) ℤ` (short integer matrix), public key `T = A S mod q`;
* the prover samples `y` uniformly from `[-B, B]^m ⊆ ℤ^m` and sends `w = A y mod q`;
* the verifier sends a uniform challenge `c ∈ chal k κ`;
* the prover computes `z = y + S c` over `ℤ` and sends `z` if `‖z‖∞ ≤ B - β`, otherwise aborts;
* the verifier accepts iff `A z = w + T c (mod q)` and `‖z‖∞ ≤ B - β`.

All probabilities are exact rational numbers: uniform averages over explicit finite sets.
-/

namespace CityLyu

open Finset

noncomputable section

/-- Probability of the event `p` under the uniform distribution on the finite set `s`
(`0` when `s` is empty, by `x / 0 = 0`). -/
def prob {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] : ℚ :=
  ((s.filter p).card : ℚ) / (s.card : ℚ)

/-- The integer box `[-b, b]^m ⊆ ℤ^m` (empty when `b < 0` and `0 < m`). -/
def box (m : ℕ) (b : ℤ) : Finset (Fin m → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-b) b

/-- `‖z‖∞ ≤ b`. -/
def InBox {m : ℕ} (b : ℤ) (z : Fin m → ℤ) : Prop := ∀ i, |z i| ≤ b

instance {m : ℕ} (b : ℤ) : DecidablePred (InBox (m := m) b) := fun _ =>
  inferInstanceAs (Decidable (∀ _, _))

/-- Challenge space: ternary vectors of `ℓ₁`-norm at most `κ`. -/
def chal (k κ : ℕ) : Finset (Fin k → ℤ) :=
  (Fintype.piFinset fun _ => Finset.Icc (-1 : ℤ) 1).filter fun c => ∑ i, |c i| ≤ (κ : ℤ)

/-- Secret-key space, as raw entry functions: all `m × k` integer matrices with entries in
`[-d, d]`. Use `Matrix.of S` to view an element as a matrix. -/
def keys (m k d : ℕ) : Finset (Fin m → Fin k → ℤ) :=
  Fintype.piFinset fun _ => Fintype.piFinset fun _ => Finset.Icc (-(d : ℤ)) d

variable {n m k q : ℕ}

/-- Reduction of an integer vector modulo `q`. -/
def red (q : ℕ) {ι : Type*} (v : ι → ℤ) : ι → ZMod q := fun i => (v i : ZMod q)

/-- Public key `T = A S mod q`. -/
def pk (A : Matrix (Fin n) (Fin m) (ZMod q)) (S : Matrix (Fin m) (Fin k) ℤ) :
    Matrix (Fin n) (Fin k) (ZMod q) :=
  A * S.map (Int.cast : ℤ → ZMod q)

/-- The prover's commitment `w = A y mod q`. -/
def com (A : Matrix (Fin n) (Fin m) (ZMod q)) (y : Fin m → ℤ) : Fin n → ZMod q :=
  A.mulVec (red q y)

/-- The prover's (pre-rejection) response `z = y + S c`, computed over `ℤ`. -/
def resp (S : Matrix (Fin m) (Fin k) ℤ) (y : Fin m → ℤ) (c : Fin k → ℤ) : Fin m → ℤ :=
  y + S.mulVec c

/-- The verifier's predicate: `A z = w + T c (mod q)` and `‖z‖∞ ≤ b`
(the scheme uses `b = B - β`). -/
def Verify (A : Matrix (Fin n) (Fin m) (ZMod q)) (T : Matrix (Fin n) (Fin k) (ZMod q)) (b : ℤ)
    (w : Fin n → ZMod q) (c : Fin k → ℤ) (z : Fin m → ℤ) : Prop :=
  A.mulVec (red q z) = w + T.mulVec (red q c) ∧ InBox b z

/-- The masking condition on the secret: `‖S c‖∞ ≤ β` for every challenge `c`. -/
def Masks (S : Matrix (Fin m) (Fin k) ℤ) (κ : ℕ) (β : ℤ) : Prop :=
  ∀ c ∈ chal k κ, ∀ i, |S.mulVec c i| ≤ β

/-- Transcripts `(w, c, z)`. -/
abbrev Transcript (n m k q : ℕ) : Type := (Fin n → ZMod q) × (Fin k → ℤ) × (Fin m → ℤ)

/-- Views of one protocol run, including aborted runs: `(w, c, some z)` or `(w, c, none)`.
The commitment `w` is visible even when the prover aborts. -/
abbrev View (n m k q : ℕ) : Type := (Fin n → ZMod q) × (Fin k → ℤ) × Option (Fin m → ℤ)

/-- The honest prover's run with masking vector `y` and challenge `c`: the full transcript if the
rejection test `‖y + S c‖∞ ≤ b` passes, and `none` (abort, nothing revealed) otherwise. -/
def honest (A : Matrix (Fin n) (Fin m) (ZMod q)) (S : Matrix (Fin m) (Fin k) ℤ) (b : ℤ)
    (y : Fin m → ℤ) (c : Fin k → ℤ) : Option (Transcript n m k q) :=
  if InBox b (resp S y c) then some (com A y, c, resp S y c) else none

/-- The full view of an honest run (the commitment and challenge are visible even on abort). -/
def view (A : Matrix (Fin n) (Fin m) (ZMod q)) (S : Matrix (Fin m) (Fin k) ℤ) (b : ℤ)
    (y : Fin m → ℤ) (c : Fin k → ℤ) : View n m k q :=
  (com A y, c, if InBox b (resp S y c) then some (resp S y c) else none)

/-- The honest-verifier simulator for non-aborting runs. It sees only the public data `A, T`;
on a challenge `c` and a vector `z` (to be sampled uniformly from `[-(B-β), B-β]^m`) it outputs
`(A z - T c, c, z)`. -/
def sim (A : Matrix (Fin n) (Fin m) (ZMod q)) (T : Matrix (Fin n) (Fin k) (ZMod q))
    (z : Fin m → ℤ) (c : Fin k → ℤ) : Transcript n m k q :=
  (A.mulVec (red q z) - T.mulVec (red q c), c, z)

/-- The special-soundness extractor used in the SIS reduction (which knows a secret key `S`):
from responses `z, z'` to challenges `c, c'` for the same commitment it outputs
`u = (z - z') - S (c - c')`. -/
def extract (S : Matrix (Fin m) (Fin k) ℤ) (c c' : Fin k → ℤ) (z z' : Fin m → ℤ) : Fin m → ℤ :=
  (z - z') - S.mulVec (c - c')

/-- `u` is a solution of the (inhomogeneous-free) SIS instance `A` with `ℓ∞` bound `b`:
`u ≠ 0`, `‖u‖∞ ≤ b` and `A u = 0 (mod q)`. -/
def IsSIS (A : Matrix (Fin n) (Fin m) (ZMod q)) (b : ℤ) (u : Fin m → ℤ) : Prop :=
  u ≠ 0 ∧ InBox b u ∧ A.mulVec (red q u) = 0

/-- The per-coordinate acceptance probability `(2(B-β)+1)/(2B+1)`. -/
def accRate (B β : ℕ) : ℚ := (2 * ((B : ℚ) - β) + 1) / (2 * (B : ℚ) + 1)

end

end CityLyu


