-- Prove2me | Definitions.hex_f0.hex_2c.Def_GMProbEnc_QR
-- name    : GMProbEnc_QR
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:17:05.218754+00:00
-- url     : https://prove2.me/theorems/f02cd8ef-bde7-5b23-aab8-75807a7b6f2b
-- title:
--   Hard composites H_k, Z_n^1, Q_n, the Quadratic Residuosity Assumption and Q*
-- statement:
--   **Number-theoretic objects** (p. 278, pp. 291–292). $H_k=\{p_1p_2\}$ with $p_1\neq p_2$ odd primes of bit length $k$ (Section 6 standing assumption, p. 291). $Z_n^*=\{x:1\le x\le n-1,(x,n)=1\}$; $Z_n^1$ its elements with Jacobi symbol $+1$; $Q_n(x)=1$ if $x$ is a quadratic residue mod $n$ and $0$ otherwise; the quadratic nonresidues of $Z_n^1$.
--
--   **Quadratic Residuosity Assumption** (p. 292): for every polynomial $P_1$ and every polynomial $Q$, for all sufficiently large $k$, every circuit $C$ with two $2k$-bit inputs and one output such that, for at least a fraction $1/P_1(k)$ of the $n\in H_k$, $C[n,x]=Q_n(x)$ for all $x\in Z_n^1$, has more than $Q(k)$ gates. It is a proposition used as a hypothesis.
--
--   **$Q^*$** (p. 278): $N'=\{4k\}$, $S_{4k}=\{n\#y: n\in H_k,\ y\in Z_n^1$ a quadratic nonresidue mod $n\}$ with $n\#y$ the concatenation of $n$ and $y$ written with $2k$ bits each; $\Omega_{n\#y}=Z_n^1$ and $Q_{n\#y}(x)=Q_n(x)$.
--
--   **Lemma 1 inputs** (p. 291): odd, distinct primes $p_1,p_2$ and $q\in Z_n^*$, $n=p_1p_2$, encoded as $(n,p_1,p_2,q)$.
--
--   **Formalization Note** The QRA's "Let $P_1$ be a fixed polynomial" is quantified universally (Corollary 1's proof applies it at an arbitrary $P_1$). Bit strings of $n\#y$ are big-endian.
-- source:
--   Goldwasser and Micali, J. Comput. Syst. Sci. 28 (1984), Section 3.1, p. 278; Section 6, pp. 291–292

import Mathlib
import Definitions.hex_12.hex_2a.Def_GMProbEnc_UTP

set_option autoImplicit false

open Polynomial

noncomputable section

namespace GMProbEnc

/-! # Quadratic residuosity (Goldwasser and Micali, J. Comput. Syst. Sci. 28 (1984), Section 3.1,
pp. 278–279; Section 6, pp. 291–292) -/

open PPADSIS.SubexpSIS

/-- `|p|`, the number of bits of `p` (`|0| = 0`). -/
def bitLen (p : ℕ) : ℕ := Nat.size p

/-- The **hard composite integers** `H_k = {n | n = p₁p₂, |p₁| = |p₂| = k}` (p. 278, p. 292), with
`p₁, p₂` odd, distinct primes (the standing assumption of Section 6, p. 291). -/
def H (k : ℕ) : Finset ℕ :=
  (((Finset.range (2 ^ k)) ×ˢ (Finset.range (2 ^ k))).filter fun pq =>
      pq.1.Prime ∧ pq.2.Prime ∧ pq.1 ≠ pq.2 ∧ pq.1 ≠ 2 ∧ pq.2 ≠ 2 ∧
        bitLen pq.1 = k ∧ bitLen pq.2 = k).image fun pq => pq.1 * pq.2

/-- `Z_n^* = {x | 1 ≤ x ≤ n − 1, (x, n) = 1}` (p. 291). -/
def Zstar (n : ℕ) : Finset ℕ := (Finset.Icc 1 (n - 1)).filter fun x => Nat.Coprime x n

/-- `Z_n^1`, the elements of `Z_n^*` with Jacobi symbol `(x/n) = +1` (p. 278, p. 291; Mathlib's
`jacobiSym`, which for `n = p₁p₂` is `(x/p₁)(x/p₂)`). -/
def Zone (n : ℕ) : Finset ℕ := (Zstar n).filter fun x => jacobiSym (x : ℤ) n = 1

open Classical in
/-- `Q_n(x) = 1` if `x` is a quadratic residue mod `n` (`x ≡ y² mod n` is solvable), `0` if not
(p. 278, p. 292). -/
def Qn (n x : ℕ) : Bool := decide (IsSquare (x : ZMod n))

/-- The quadratic nonresidues of `Z_n^1`. -/
def NonRes (n : ℕ) : Finset ℕ := (Zone n).filter fun x => Qn n x = false

/-- The input of a circuit `C[n, x]` with two `2k`-bit inputs: `n` and then `x`, each written with
`2k` bits (big-endian). -/
def qrInput (k n x : ℕ) : List Bool := bitsBE (2 * k) n ++ bitsBE (2 * k) x

/-- The input of a circuit `C[n, s, x]` with three `2k`-bit inputs. -/
def qrInput3 (k n s x : ℕ) : List Bool := bitsBE (2 * k) n ++ bitsBE (2 * k) s ++ bitsBE (2 * k) x

/-- The **Quadratic Residuosity Assumption (QRA)** (p. 292): for every polynomial `P₁` (the printed
"Let `P₁` be a fixed polynomial" is quantified universally, as its use in Corollary 1 requires) the
minimum size `C_k` of a circuit `C` with two `2k`-bit inputs and one output such that, for (at least)
a fraction `1/P₁(k)` of the `n ∈ H_k`, `C[n, x] = Q_n(x)` for all `x ∈ Z_n^1`, satisfies: for all
polynomials `Q`, for all sufficiently large `k`, `C_k > Q(k)`. A hypothesis, never an axiom. -/
def QRA : Prop :=
  ∀ P₁ : ℕ[X], PosPoly P₁ → ∀ Q : ℕ[X], ∃ K : ℕ, ∀ k ≥ K, ∀ C : Circuit (2 * k + 2 * k) 1,
    AtLeastFraction (H k) (fun n => ∀ x ∈ Zone n, C.bit (qrInput k n x) = Qn n x) (recip P₁ k) →
      Q.eval k < C.size

/-- The modulus `n` of an index `n#y` of `S_{4k}`: the number written by its first half. -/
def qsMod (i : List Bool) : ℕ := valBE (i.take (i.length / 2))

open Classical in
/-- The **predicate collection `Q*`** (p. 278): `N' = {4k | k ∈ ℕ}`;
`S_{4k} = {n#y | n ∈ H_k, y ∈ Z_n^1 a quadratic nonresidue mod n}`, where `n#y` is the
concatenation of `n` and `y`, each written with `2k` bits (big-endian); `Ω_{n#y} = Z_n^1` and
`Q_{n#y}(x) = Q_n(x)`. -/
def QStar : PredFamily where
  idx := {k' | 4 ∣ k'}
  S k' := if 4 ∣ k' then
      ((H (k' / 4)).sigma NonRes).image fun ny => bitsBE (2 * (k' / 4)) ny.1 ++ bitsBE (2 * (k' / 4)) ny.2
    else ∅
  Ω i := Zone (qsMod i)
  B i x := Qn (qsMod i) x

/-- An input of Lemma 1 (Section 6.1, p. 291): odd, distinct primes `p₁, p₂` (the standing
assumption of Section 6) and `q ∈ Z_n^*` for `n = p₁p₂`. -/
structure FactoredInstance where
  p₁ : ℕ
  p₂ : ℕ
  q : ℕ
  prime₁ : p₁.Prime
  prime₂ : p₂.Prime
  distinct : p₁ ≠ p₂
  odd₁ : p₁ ≠ 2
  odd₂ : p₂ ≠ 2
  mem : q ∈ Zstar (p₁ * p₂)

/-- The input string of Lemma 1: `n = p₁p₂`, its factorization `p₁, p₂`, and `q`, each in the
published self-delimiting binary code `encNat`. -/
def FactoredInstance.code (a : FactoredInstance) : List Bool :=
  encNat (a.p₁ * a.p₂) ++ encNat a.p₁ ++ encNat a.p₂ ++ encNat a.q

end GMProbEnc


