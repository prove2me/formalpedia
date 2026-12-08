-- Prove2me | Definitions.hex_64.hex_51.Def_GMProbEnc_PKC
-- name    : GMProbEnc_PKC
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:17:05.724979+00:00
-- url     : https://prove2.me/theorems/6451a68d-bbcf-5cad-ab94-036bc509d98d
-- title:
--   Message generators, public key cryptosystems and probabilistic PKCs
-- statement:
--   **Message generator** (p. 280, p. 282): a probabilistic polynomial-time algorithm $MG$ that on input $1^k$ outputs a message; $p_m$ is the probability of output $m$ and $M_k=MG[k]$ its support; all messages of $M_k$ have the same length $l_k=Q(k)$ for a polynomial $Q$.
--
--   **Public key cryptosystem** (p. 280): on inputs $k$ and $MG$ the server $\Pi$ outputs (descriptions of) an encryption algorithm $E$ and a decryption algorithm $D$ such that (1) $\Pi$, $E$ and $D$ run in polynomial time (the probabilistic ones in expected polynomial time) and (2) $D(E(m))=m$ for all $m\in MG[k]$. Here $\Pi$ on input $1^k$ outputs a pair of strings $(e,d)$; fixed machines run the encryption algorithm described by $e$ on a message and the decryption algorithm described by $d$ on a ciphertext. `IsPKCFor Π N' MG` states (1) and (2) for $k\in N'$.
--
--   **Probabilistic public key cryptosystem with UTP $\mathbf B$** (Section 4.3, pp. 280–281; key law as in the proof of Theorem 5.1, p. 284): for $k\in N'$, $\Pi$ outputs $(i,\sigma(i))$ with probability $1/|S_k|$ for each $i\in S_k$, and $E_i$ encrypts an $l$-bit message $m=m_1\cdots m_l$ as $(x_1,\dots,x_l)$ with the $x_j$ independent and uniform on $\Omega_i^{m_j}$ (each $x_j$ written with $k$ bits).
--
--   **Formalization Note** The description of $E$ given to adversaries is the string $e$ (for a PPKC, the index $i$). A server is modelled per message generator (`Pk : MsgGen → PKC`).
-- source:
--   Goldwasser and Micali, J. Comput. Syst. Sci. 28 (1984), Sections 4.2–4.3, pp. 280–281

import Mathlib
import Definitions.hex_12.hex_2a.Def_GMProbEnc_UTP

set_option autoImplicit false

open Polynomial

noncomputable section

namespace GMProbEnc

/-! # Message generators, public key cryptosystems, probabilistic PKCs
(Goldwasser and Micali, J. Comput. Syst. Sci. 28 (1984), Sections 4.2–4.3, pp. 280–281;
Section 5.1, p. 282) -/

open PPADSIS.SubexpSIS

/-- A **message generator** (p. 280): a probabilistic polynomial-time algorithm that on input `1^k`
outputs a message; `len` is the polynomial `l_k = Q(k)` giving the common length of its messages
(p. 282, "Without loss of generality, we assume that all `m ∈ M_k` have the same length
`l_k = Q(k)`"). -/
structure MsgGen where
  alg : CoinAlg unary
  len : ℕ[X]

/-- The law of `MG[k]`: `p_m` is the probability that `MG` outputs `m` on input `k`; `M_k` is its
support. -/
def MsgGen.law (MG : MsgGen) (k : ℕ) : PMF (List Bool) := coinAlgLaw MG.alg k

/-- `MG` is a message generator: probabilistic polynomial time (the published `CoinAlg.IsPPT`), all
messages of `M_k` of length `l_k`. -/
def MsgGen.IsMG (MG : MsgGen) : Prop :=
  MG.alg.IsPPT ∧ ∀ k : ℕ, ∀ m ∈ (MG.law k).support, m.length = MG.len.eval k

/-- A **public key cryptosystem** as output by the server `Π` on inputs `k` and `MG` (p. 280):
`gen` on input `1^k` outputs `encPair e d`, where `e` describes the encryption algorithm `E` and `d`
the decryption algorithm `D`; `enc` runs the encryption algorithm described by `e` on a message
`m`; `dec` runs the decryption algorithm described by `d` on a ciphertext. -/
structure PKC where
  gen : LVAlg unary
  enc : LVAlg (fun a : List Bool × List Bool => encPair a.1 a.2)
  dec : List Bool → List Bool

/-- The law of `(e, d)` output by `Π` on input `k`. -/
def PKC.pairLaw (Pk : PKC) (k : ℕ) : PMF (List Bool × List Bool) :=
  (Pk.gen.law k).map decStr

/-- The law of the description `e` of the encryption algorithm `E ∈ Π(k, MG)`. -/
def PKC.keyLaw (Pk : PKC) (k : ℕ) : PMF (List Bool) := (Pk.pairLaw k).map Prod.fst

/-- The law of the ciphertext `α ∈ E(m)` for the encryption algorithm described by `e`. -/
def PKC.encLaw (Pk : PKC) (e m : List Bool) : PMF (List Bool) := Pk.enc.law (e, m)

/-- `Π` is a **public key cryptosystem for `MG`** on the parameters `k ∈ N'` (p. 280):
* `Π` is a probabilistic machine running in (expected) polynomial time in `k`;
* (1) the encryption algorithms run in (expected) polynomial time and the decryption algorithms in
  polynomial time in the length of their input (the description and the message, resp. ciphertext);
* (2) `D(E(m)) = m` for all `m ∈ MG[k]`: for every possible output `(e, d)` of `Π`, every message `m`
  of `M_k` and every possible ciphertext `α ∈ E(m)`, `D(α) = m`. -/
def PKC.IsPKCFor (Pk : PKC) (N' : Set ℕ) (MG : MsgGen) : Prop :=
  Pk.gen.IsExpPoly ∧ Pk.enc.IsExpPoly ∧
    QAlgorithms.Complexity.PolyTimeComputable Pk.dec ∧
    ∀ k ∈ N', ∀ ed ∈ (Pk.pairLaw k).support, ∀ m ∈ (MG.law k).support,
      ∀ α ∈ (Pk.encLaw ed.1 m).support, Pk.dec (encPair ed.2 α) = m

/-- The probabilistic encryption of a bit string `m = m₁⋯m_l` by the predicate `B_i` written as a bit
string: the `l`-tuple `(x₁, …, x_l)` with `x_j ∈ Ω_i^{m_j}`, each `x_j` written with `k` bits. -/
def ppkcCipher (k : ℕ) (xs : List ℕ) : List Bool := xs.flatMap (bitsBE k)

/-- `Π` is a **probabilistic public key cryptosystem with UTP `B` and secret `σ`** (Section 4.3,
pp. 280–281, with the key law fixed in the proof of Theorem 5.1, p. 284): for every `k ∈ N'`,
* on input `k`, `Π` outputs `(i, σ(i))` with probability `1/|S_k|` for each `i ∈ S_k` (so the
  description of `E` is the index `i` and that of `D` the secret `σ(i)`);
* the encryption algorithm `E` of `i ∈ S_k` maps an `l`-bit message `m = m₁⋯m_l` to `(x₁, …, x_l)`
  with the `x_j` independent and uniform on `Ω_i^{m_j}`: each such tuple has probability
  `∏_j 1/|Ω_i^{m_j}|`. -/
def PKC.IsPPKC (Pk : PKC) (F : PredFamily) (σ : List Bool → List Bool) : Prop :=
  (∀ k ∈ F.idx, ∀ i ∈ F.S k, Pk.gen.law k (encPair i (σ i)) = ((F.S k).card : ENNReal)⁻¹) ∧
  (∀ k ∈ F.idx, ∀ i ∈ F.S k, ∀ (m : List Bool) (xs : List ℕ) (h : xs.length = m.length),
    (∀ j : Fin xs.length, xs.get j ∈ F.Ωv i (m.get (Fin.cast h j))) →
      Pk.encLaw i m (ppkcCipher k xs) =
        ∏ j : Fin m.length, ((F.Ωv i (m.get j)).card : ENNReal)⁻¹)

end GMProbEnc


