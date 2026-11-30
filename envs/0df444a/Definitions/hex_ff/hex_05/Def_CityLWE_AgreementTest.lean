-- Prove2me | Definitions.hex_ff.hex_05.Def_CityLWE_AgreementTest
-- name    : CityLWE_AgreementTest
-- status  : Definition
-- author  : @axhoover
-- created : 2026-11-28T21:59:55.213587+00:00
-- url     : https://prove2.me/theorems/ff05ae76-89c0-5e99-9acc-fe10687c8cb0
-- title:
--   Two-block masked agreement test
-- statement:
--   The two-block masked agreement test, which turns a search-LWE solver into a distinguisher.
--
--   Fix a modulus $q$, dimension $n$, block size $m$, a solver step function $S_f$ that uses $P$ coins, and a mask length $L$. The input is a transcript $(A,b)$ with $A\in\mathbb Z_q^{n\times 2m}$ and $b\in\mathbb Z_q^{2m}$, split into column blocks $(A_1,b_1)$ and $(A_2,b_2)$ of $m$ samples each. The test reads $2P+2L$ coins $c_1,c_2,R_1,R_2$ (in this order). For $i=1,2$ it forms the mask $r_i\in\mathbb Z_q^n$ whose $k$-th coordinate is the $k$-th base-$q$ digit of the number with binary digits $R_i$ (least significant first), shifts the labels to $b_i+A_i^{\top}r_i$, runs the solver once on parameter $n$ with coins $c_i$ (exactly as in one adversary activation: the input is $\mathrm{tup}[1^n0,\ \varepsilon,\ \mathrm{tup}[\mathrm{code}(A_i),\mathrm{code}(b_i+A_i^\top r_i)],\ c_i]$ and the move is the second output field cut to $P$ bits), decodes the move into a vector $g_i\in\mathbb Z_q^n$ block by block with width $\lceil\log_2 q\rceil$, and sets $h_i=g_i-r_i$. It accepts iff $h_1=h_2$.
--
--   `agreeAccept` is the acceptance probability of this test with $2P+2L$ fair coins on a given law of transcripts.
-- source:
--   Oded Regev, On Lattices, Learning with Errors, Random Linear Codes, and Cryptography, JACM 56(6), 2009, Section 4. https://cims.nyu.edu/~regev/papers/qcrypto.pdf The agreement test is the decision-from-search construction named in the milestone "Secret recovery yields distinguishing advantage" of the mission Cryptology City I.

import Definitions.hex_aa.hex_3e.Def_CityLWE_DecisionExperiment

set_option autoImplicit false
open QAlgorithms.Complexity PPSLattice

namespace CityLWE

/-- The left block of columns `0, …, m - 1` of an `n × (m + m)` matrix. -/
def colL {q n m : ℕ} (A : Mat q n (m + m)) : Mat q n m :=
  Matrix.of fun i j => A i (Fin.castAdd m j)

/-- The right block of columns `m, …, 2m - 1` of an `n × (m + m)` matrix. -/
def colR {q n m : ℕ} (A : Mat q n (m + m)) : Mat q n m :=
  Matrix.of fun i j => A i (Fin.natAdd m j)

/-- The first `m` labels of a vector of length `m + m`. -/
def vecL {q m : ℕ} (b : Vec q (m + m)) : Vec q m := fun j => b (Fin.castAdd m j)

/-- The last `m` labels of a vector of length `m + m`. -/
def vecR {q m : ℕ} (b : Vec q (m + m)) : Vec q m := fun j => b (Fin.natAdd m j)

/-- The number whose binary digits, least significant first, are the given bits. -/
def bitsVal (w : List Bool) : ℕ := w.foldr (fun b acc => b.toNat + 2 * acc) 0

/-- The mask read off coins: the `i`-th coordinate is the `i`-th base-`q` digit of the coin value. -/
def maskOf (q n : ℕ) (c : List Bool) : Vec q n :=
  fun i => ((bitsVal c / q ^ (i : ℕ) : ℕ) : ZMod q)

/-- Decoding a reply into a vector: coordinate `j` is the value of bits `j w, …, j w + w - 1`,
with `w = ⌈log₂ q⌉` the residue width of `encVec`. -/
def decodeVec (q n : ℕ) (o : Str) : Vec q n :=
  fun j => ((bitsVal ((o.drop ((j : ℕ) * Nat.clog 2 q)).take (Nat.clog 2 q)) : ℕ) : ZMod q)

/-- One masked call of a search solver with step function `Sf` and `P` coins: the labels are
shifted to `b + Aᵀ r`, the solver is run once on parameter `n` (as in `Adversary.activate`), its
move is decoded, and the mask is removed. -/
def maskedGuess (q n m P : ℕ) (Sf : Str → Str) (A : Mat q n m) (b : Vec q m) (r : Vec q n)
    (c : List Bool) : Vec q n :=
  decodeVec q n
      (((BeyondDS.untup (Sf (BeyondDS.tup
          [encNat n, [], BeyondDS.tup [encMat q A, encVec q (rhs A r b)], c]))).getD 1 []).take P)
    - r

/-- **The two-block masked agreement test.** The coins are split into the solver's coins for the
two blocks (`P` each) and the coins of the two masks (`L` each). The test accepts when the two
unmasked guesses agree. -/
def agreeBit (q n m P L : ℕ) (Sf : Str → Str) (A : Mat q n (m + m)) (b : Vec q (m + m))
    (c : List Bool) : Bool :=
  decide (maskedGuess q n m P Sf (colL A) (vecL b) (maskOf q n ((c.drop (2 * P)).take L))
      (c.take P) =
    maskedGuess q n m P Sf (colR A) (vecR b) (maskOf q n ((c.drop (2 * P + L)).take L))
      ((c.drop P).take P))

/-- `K` fair coins, as a bit list. -/
noncomputable def coinLaw (K : ℕ) : PMF (List Bool) :=
  (PMF.uniformOfFintype (Fin K → Bool)).map List.ofFn

/-- Acceptance probability of the agreement test with `2P + 2L` fair coins on a law of
transcripts with `m + m` samples. -/
noncomputable def agreeAccept (q n m P L : ℕ) (Sf : Str → Str)
    (views : PMF (Transcript q n (m + m))) : ℝ :=
  ((views.bind fun ab => (coinLaw (2 * P + 2 * L)).map (agreeBit q n m P L Sf ab.1 ab.2))
    true).toReal

end CityLWE


