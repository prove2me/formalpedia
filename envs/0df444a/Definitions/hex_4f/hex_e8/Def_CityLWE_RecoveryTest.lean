-- Prove2me | Definitions.hex_4f.hex_e8.Def_CityLWE_RecoveryTest
-- name    : CityLWE_RecoveryTest
-- status  : Definition
-- author  : @axhoover
-- created : 2026-11-28T22:50:12.383007+00:00
-- url     : https://prove2.me/theorems/4fe85413-4d32-5491-af7e-370194d9cb6b
-- title:
--   Coordinate-guessing recovery from a distinguisher
-- statement:
--   The coordinate-guessing recovery algorithm, which turns a decision-LWE distinguisher into a search solver.
--
--   Fix a modulus $q$, dimension $n$, block size $m$, a number of runs per test $T$, a shift width $L_b$, a guess-slot count $Q_s\ge q$, a threshold weight $W$, and a distinguisher $D$ with $P_D=p_D(n)$ coins. The input is a transcript $(A,b)$ with $T\cdot m$ samples, split into $T$ consecutive column blocks $(A_j,b_j)$ of $m$ samples each, and a list of fair coins. Every run reads $R=mL_b+P_D$ coins; run number $r$ reads coins $rR,\dots,rR+R-1$. Its first $mL_b$ coins give shift residues $l_1,\dots,l_m\in\mathbb Z_q$, each the value of $L_b$ bits (least significant first) reduced mod $q$, and the remaining $P_D$ coins are the coins of one activation of $D$, exactly as in the decision experiment.
--
--   - **Planted test $(i,k)$** (test number $iQ_s+k$, for a coordinate $i<n$ and a guess $k<q$): run $j<T$ replaces each sample $(a,\beta)$ of block $j$ by $(a+l\,e_i,\ \beta+l\,k)$, using its own shift $l$ for that sample, and records the bit of $D$ on the transformed block.
--   - **Reference test** (test number $nQ_s$): run $j$ replaces each sample by $(a,\beta+l)$.
--
--   Let $c_{i,k}$ and $c_{\mathrm{ref}}$ be the numbers of runs in which $D$ answers $1$. Coordinate $i$ of the output is the least $k<q$ with $T<4W\,|c_{i,k}-c_{\mathrm{ref}}|$, and $0$ if there is none.
--
--   `recoverProb` is the probability that this algorithm, with `Ptot` fair coins, outputs the secret of $T\cdot m$ LWE samples with a uniform secret and errors drawn from $\chi$.
-- source:
--   Oded Regev, On Lattices, Learning with Errors, Random Linear Codes, and Cryptography, JACM 56(6), 2009, Lemma 4.2 (search to decision for prime q). https://cims.nyu.edu/~regev/papers/qcrypto.pdf This is the construction for the milestone "Distinguishing advantage yields exact recovery" of the mission Cryptology City I.

import Definitions.hex_ff.hex_05.Def_CityLWE_AgreementTest

set_option autoImplicit false
open QAlgorithms.Complexity PPSLattice

namespace CityLWE

/-- The residue coded by a bit string, least significant bit first, reduced modulo `q`. -/
def bitsZq (q : ℕ) (w : List Bool) : ZMod q := ((bitsVal w : ℕ) : ZMod q)

/-- The `m` shift residues of one run, read from its coins in blocks of `Lb` bits. -/
def runShift (q m Lb : ℕ) (c : List Bool) : Vec q m :=
  fun j => bitsZq q ((c.drop ((j : ℕ) * Lb)).take Lb)

/-- Planting the guess `k` for coordinate `i`: column `j` becomes `(a_j + l_j eᵢ, b_j + l_j k)`. -/
def plant {q n m : ℕ} (i : Fin n) (k : ZMod q) (l : Vec q m) (A : Mat q n m) (b : Vec q m) :
    Mat q n m × Vec q m :=
  (Matrix.of fun i' j => A i' j + (if i' = i then l j else 0), fun j => b j + l j * k)

/-- The reference transformation: column `j` becomes `(a_j, b_j + l_j)`. -/
def smear {q n m : ℕ} (l : Vec q m) (A : Mat q n m) (b : Vec q m) : Mat q n m × Vec q m :=
  (A, fun j => b j + l j)

/-- The bit returned by one activation of `D` on the transcript `(A, b)` with coins `dc`. -/
def distBit (q n : ℕ) {m : ℕ} (D : RestrictedDec.Adversary) (A : Mat q n m) (b : Vec q m)
    (dc : List Bool) : Bool :=
  (((BeyondDS.untup (D.f (BeyondDS.tup [encNat n, [], BeyondDS.tup [encMat q A, encVec q b],
    dc]))).getD 1 []).take (D.p.eval n)).headD false

/-- Column block `j` of a matrix with `T·m` columns. -/
def blockA {q n T m : ℕ} (A : Mat q n (T * m)) (j : Fin T) : Mat q n m :=
  Matrix.of fun i c => A i (finProdFinEquiv (j, c))

/-- Block `j` of a vector of length `T·m`. -/
def blockB {q T m : ℕ} (b : Vec q (T * m)) (j : Fin T) : Vec q m :=
  fun c => b (finProdFinEquiv (j, c))

/-- The coins of run `r` when every run reads `R` coins. -/
def runCoins (R r : ℕ) (c : List Bool) : List Bool := (c.drop (r * R)).take R

/-- One run: read the shift from the first `m·Lb` coins, transform, and run `D` on the rest. -/
def runBit (q n m Lb : ℕ) (D : RestrictedDec.Adversary)
    (tr : Vec q m → Mat q n m → Vec q m → Mat q n m × Vec q m)
    (A : Mat q n m) (b : Vec q m) (rc : List Bool) : Bool :=
  distBit q n D (tr (runShift q m Lb rc) A b).1 (tr (runShift q m Lb rc) A b).2 (rc.drop (m * Lb))

/-- The number of accepting runs of test number `u`: run `j` uses sample block `j` and the
coins of run `u·T + j`. -/
def testCount (q n m T Lb : ℕ) (D : RestrictedDec.Adversary)
    (tr : Vec q m → Mat q n m → Vec q m → Mat q n m × Vec q m) (u : ℕ)
    (A : Mat q n (T * m)) (b : Vec q (T * m)) (c : List Bool) : ℕ :=
  (Finset.univ.filter fun j : Fin T =>
    runBit q n m Lb D tr (blockA A j) (blockB b j)
      (runCoins (m * Lb + D.p.eval n) (u * T + (j : ℕ)) c) = true).card

/-- The recovered secret. Test `i·Qs + k` plants the guess `k` in coordinate `i` and test `n·Qs`
is the reference. Coordinate `i` is the least `k < q` whose count differs from the reference by
more than `T / (4W)`, and `0` if there is none. -/
def recoverGuess (q n m T Lb Qs W : ℕ) (D : RestrictedDec.Adversary)
    (A : Mat q n (T * m)) (b : Vec q (T * m)) (c : List Bool) : Vec q n :=
  fun i => ((((List.range q).find? fun k : ℕ =>
    decide (T < 4 * W * Int.natAbs
      ((testCount q n m T Lb D (plant i (k : ZMod q)) ((i : ℕ) * Qs + k) A b c : ℤ) -
        (testCount q n m T Lb D smear (n * Qs) A b c : ℤ)))).getD 0 : ℕ) : ZMod q)

/-- The probability that the recovery algorithm, given `T·m` samples and `Ptot` fair coins,
outputs the secret. -/
noncomputable def recoverProb (q n m T Lb Qs W : ℕ) (D : RestrictedDec.Adversary) (Ptot : ℕ)
    (χ : PMF (ZMod q)) : ℝ :=
  (((joint q n (T * m) χ).bind fun w => (coinLaw Ptot).map fun c =>
    decide (recoverGuess q n m T Lb Qs W D w.2.1 w.2.2 c = w.1)) true).toReal

end CityLWE


