-- Prove2me | Definitions.hex_98.hex_24.Def_IOM_GCM
-- name    : IOM_GCM
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-27T10:54:28.111397+00:00
-- url     : https://prove2.me/theorems/98245542-85c7-4ccd-a08f-719948da41f5
-- title:
--   GCM, its privacy and authenticity notions, and the counter-collision combinatorics (Iwata–Ohashi–Minematsu 2012)
-- statement:
--   The objects of Iwata, Ohashi and Minematsu, *Breaking and Repairing GCM Security Proofs* (CRYPTO 2012; full version IACR ePrint 2012/438, whose pages are cited). The block length is fixed at $n = 128$: “Unless otherwise specified, we let $n = 128$.” (p. 2).
--
--   **Bit strings (§2, p. 2).** “Let $\{0,1\}^*$ be the set of all bit strings, and for an integer $\ell \geq 0$, let $\{0,1\}^\ell$ be a set of $\ell$-bit strings.” Bit strings are `Bits`, lists of booleans, leftmost bit first; a block is `Block`, a 128-bit `BitVec` whose leftmost bit is the most significant. “For a bit string $X \in \{0,1\}^*$, $|X|$ is its length in bits, and $|X|_\ell = \lceil |X|/\ell \rceil$ is the length in $\ell$-bit blocks.” (`blockLen`). “The empty string is denoted as $\varepsilon$. Let $0^\ell$ and $1^\ell$ denote the bit strings of $\ell$ zeros and ones, respectively. We use the prefix $\mathtt{0x}$ for the hexadecimal notation, e.g., $\mathtt{0x63}$ is $01100011 \in \{0,1\}^8$. We also write $(\mathtt{0x0})^\ell$ to mean $0^{4\ell}$.” (`[]`, `zeros`; a hexadecimal block is written `0x…#128`). “For $X, Y \in \{0,1\}^*$, we write $X \,\|\, Y$, $(X, Y)$, or simply $XY$ to denote their concatenation. For a bit string $X$ whose length in bits is a multiple of $\ell$, we write its partition into $\ell$-bit strings as $(X[1], \ldots, X[x]) \stackrel{\ell}{\leftarrow} X$, where $X[1], \ldots, X[x] \in \{0,1\}^\ell$ are unique bit strings such that $X[1] \,\|\, \ldots \,\|\, X[x] = X$.” (`++`, `List.toChunks`). “For a finite set $\mathcal{X}$, $\#\mathcal{X}$ denotes its cardinality, and $X \stackrel{\text{\textdollar}}{\leftarrow} \mathcal{X}$ means the uniform sampling of an element from $\mathcal{X}$ and assigning it to $X$.” (`ncard`, `PMF.uniformOfFintype`). “For a bit string $X$ and an integer $\ell$ such that $|X| \geq \ell$, $\mathsf{msb}_\ell(X)$ is the most significant $\ell$ bits (the leftmost $\ell$ bits) of $X$, and $\mathsf{lsb}_\ell(X)$ is the least significant $\ell$ bits (the rightmost $\ell$ bits) of $X$.” (`msb`, `lsb`; for $|X| < \ell$ they return $X$). “For non-negative integers $a$ and $\ell$ with $a \leq 2^\ell - 1$, let $\mathsf{str}_\ell(a)$ be its $\ell$-bit binary representation […]. For a bit string $X = X_{\ell-1} \ldots X_1 X_0 \in \{0,1\}^\ell$, let $\mathsf{int}(X)$ be the integer $X_{\ell-1}2^{\ell-1} + \cdots + X_1 2 + X_0$.” (`str`, which for larger $a$ keeps the low $\ell$ bits, and `int`).
--
--   **The field (§2, pp. 2–3).** “The set of $n$-bit strings, $\{0,1\}^n$, is also regarded as $\mathrm{GF}(2^n)$, the finite field with $2^n$ elements. An $n$-bit string $a_{n-1} \ldots a_1 a_0 \in \{0,1\}^n$ corresponds to a formal polynomial $a(\mathtt{x}) = a_{n-1} + a_{n-2}\mathtt{x} + \cdots + a_1\mathtt{x}^{n-2} + a_0\mathtt{x}^{n-1} \in \mathrm{GF}(2)[\mathtt{x}]$. When $n = 128$, the irreducible polynomial used in GCM is $p(\mathtt{x}) = 1 + \mathtt{x} + \mathtt{x}^2 + \mathtt{x}^7 + \mathtt{x}^{128}$.” `gcmPoly` is $p$, `toPoly` the correspondence (the $i$-th bit from the left is the coefficient of $\mathtt{x}^i$), and `gmul` the product: multiply the polynomials, reduce modulo $p$, convert back. A milestone states that $p$ is irreducible. `gpow L k` is $L^k$.
--
--   **GCM (§3, Figs. 1–2, pp. 3–4).** “GCM is parameterized by a blockcipher $E : \mathcal{K} \times \{0,1\}^n \to \{0,1\}^n$ and a tag length $\tau$, where $64 \leq \tau \leq n$.” (p. 3; the definitions take any $\tau$, and every statement assumes $64 \le \tau \le 128$). “GCM uses the counter mode encryption and the polynomial hash function over $\mathrm{GF}(2^n)$ as its subroutines. They are denoted $\mathsf{CTR}$ and $\mathsf{GHASH}$ and are defined in Fig. 2.” (p. 3). `inc` is p. 3's: “In the definition of $\mathsf{CTR}$, for a bit string $X \in \{0,1\}^n$, $\mathsf{inc}(X)$ treats the least significant 32 bits (the rightmost 32 bits) of $X$ as a non-negative integer, and increments this value modulo $2^{32}$, i.e., $\mathsf{inc}(X) = \mathsf{msb}_{n-32}(X) \,\|\, \mathsf{str}_{32}(\mathsf{int}(\mathsf{lsb}_{32}(X)) + 1 \bmod 2^{32})$.” Its iterates are Lean's `inc^[r]`: “For $r \geq 0$, we write $\mathsf{inc}^r(X)$ to denote the $r$ times iterative applications of $\mathsf{inc}$ on $X$ […]. We use the convention that $\mathsf{inc}^0(X) = X$.” (p. 3; the inverse iterates $\mathsf{inc}^{-r}$ are not needed by any statement); `ghash` is $\mathsf{GHASH}_L(A, C)$ of Fig. 2, `ctr` is $\mathsf{CTR}$, `initCounter` is lines 2–3 of Fig. 1 (“if $|N| = 96$ then $I[0] \leftarrow N \,\|\, 0^{31}1$ else $I[0] \leftarrow \mathsf{GHASH}_L(\varepsilon, N)$”), and `gcmEnc`, `gcmDec` are $\mathrm{GCM}\text{-}\mathcal{E}$ and $\mathrm{GCM}\text{-}\mathcal{D}$ of Fig. 1, for any block function $E$ in place of $E_K$, so that one definition covers a blockcipher, a random permutation and a random function. The domain: “$\mathrm{GCM}\text{-}\mathcal{E}$ takes a key $K \in \mathcal{K}$, a nonce $N \in \{0,1\}^*$, associated data $A \in \{0,1\}^*$, and a plaintext $M \in \{0,1\}^*$ as inputs, and returns a pair of a ciphertext $C \in \{0,1\}^*$ and a tag $T \in \{0,1\}^\tau$ as an output, where $1 \leq |N| \leq 2^{n/2} - 1$, $0 \leq |A| \leq 2^{n/2} - 1$, $0 \leq |M| \leq n(2^{32} - 2)$, and $|C| = |M|$.” (p. 3; `ValidNonce`, `ValidEncInput`). “$\mathrm{GCM}\text{-}\mathcal{D}$ takes a key $K \in \mathcal{K}$, a nonce $N \in \{0,1\}^*$, associated data $A \in \{0,1\}^*$, a ciphertext $C \in \{0,1\}^*$, and a tag $T \in \{0,1\}^\tau$ as inputs, and returns either a plaintext $M \in \{0,1\}^*$ or the symbol $\bot$ indicating that the inputs are invalid.” (p. 3): `gcmDec` returns $\bot$ (`none`) when the tag does not verify, and also, as NIST SP 800-38D's decryption does (Algorithm 5, step 1: “If the bit lengths of IV, A or C are not supported, or if len(T) ≠ t, then return FAIL.”), when $N$, $A$ or $C$ is outside the domain above.
--
--   **Adversaries (§4, pp. 3–5).** “An adversary is a probabilistic algorithm that has access to one or more oracles. Let $\mathcal{A}^{\mathcal{O}_1,\mathcal{O}_2,\ldots}$ denote an adversary $\mathcal{A}$ interacting with oracles $\mathcal{O}_1, \mathcal{O}_2, \ldots$, and $\mathcal{A}^{\mathcal{O}_1,\mathcal{O}_2,\ldots} \Rightarrow 1$ denote the event that $\mathcal{A}$, after interacting with $\mathcal{O}_1, \mathcal{O}_2, \ldots$, outputs 1.” (p. 3; `run` and `prOne`). `OracleAdv Q R` is an interaction tree, every path of which is finite: at each node it outputs a bit, asks a query of type `Q` and continues with the reply, or draws a natural number from a distribution and continues with it. Its running time is not bounded, so the results are information-theoretic. `runState` runs it against a stateful oracle, `run` against a stateless one. Resource bounds are conditions on every path. For privacy (`AllPaths`) the paths range over every reply of the right lengths, which are exactly the replies the random-bits oracle can give. For authenticity (`AllPathsDet`) they are the runs of $\mathcal{A}$ with the oracles $\mathrm{GCM}\text{-}\mathcal{E}_P$ and $\mathrm{GCM}\text{-}\mathcal{D}_P$ (`authReply`), for every permutation $P$ of the blocks, branching only at $\mathcal{A}$'s own draws: `PrivResources` (at most $q$ queries, total plaintext length at most $\sigma$ blocks, nonces at most $\ell_N$ blocks, nonce-respecting, queries in GCM's domain), `PrivResourcesMax` (also plaintexts at most $\ell_M$ blocks, §7.5), `PrivNonces96`, and for authenticity `AuthResources` and `AuthNonces96`.
--
--   **Privacy (p. 4).** “The GCM encryption oracle takes $(N, A, M)$ and returns $(C, T) \leftarrow \mathrm{GCM}\text{-}\mathcal{E}_K^{N,A}(M)$.” (`gcmOracle`). “The random-bits oracle, $\text{\textdollar}$, takes $(N, A, M)$ and returns $(C, T) \stackrel{\text{\textdollar}}{\leftarrow} \{0,1\}^{|M|+\tau}$. We define $\mathbf{Adv}^{\mathrm{priv}}_{\mathrm{GCM}[E,\tau]}(\mathcal{A}) \stackrel{\mathrm{def}}{=} \Pr[K \stackrel{\text{\textdollar}}{\leftarrow} \mathcal{K} : \mathcal{A}^{\mathrm{GCM}\text{-}\mathcal{E}_K} \Rightarrow 1] - \Pr[\mathcal{A}^{\text{\textdollar}} \Rightarrow 1]$, where the first probability is defined over the randomness of $\mathcal{A}$ and the choice of $K$, and the last is over the randomness of $\mathcal{A}$ and the random-bits oracle.” (`randOracle`, `advPriv`; the key distribution is a distribution on block functions). “We assume that $\mathcal{A}$ is nonce-respecting: $\mathcal{A}$ does not make two queries with the same nonce.” (p. 4). “Let $\mathrm{Perm}(n)$ be the set of all permutations on $\{0,1\}^n$. We say that $P$ is a random permutation if $P \stackrel{\text{\textdollar}}{\leftarrow} \mathrm{Perm}(n)$.” and “Let $\mathrm{Rand}(n)$ be the set of all functions from $\{0,1\}^n$ to $\{0,1\}^n$. We say that $F$ is a random function if $F \stackrel{\text{\textdollar}}{\leftarrow} \mathrm{Rand}(n)$” (p. 5; `randPerm`, `randFunc`). “We write $\mathrm{GCM}[\mathrm{Perm}(n), \tau]$ for GCM that uses a random permutation $P$ as a blockcipher $E_K$, and we write the corresponding encryption and decryption algorithms as $\mathrm{GCM}\text{-}\mathcal{E}_P$ and $\mathrm{GCM}\text{-}\mathcal{D}_P$, respectively.” and “write $\mathrm{GCM}[\mathrm{Rand}(n), \tau]$ for GCM that uses $F$ as $E_K$. We write the corresponding encryption and decryption algorithms as $\mathrm{GCM}\text{-}\mathcal{E}_F$ and $\mathrm{GCM}\text{-}\mathcal{D}_F$, respectively.” (p. 5): the key distribution argument of `advPriv` and `advAuth` is `randPerm` or `randFunc`.
--
--   **Authenticity (pp. 4–5).** “The GCM decryption oracle takes $(N, A, C, T)$ and returns $M \leftarrow \mathrm{GCM}\text{-}\mathcal{D}_K^{N,A}(C, T)$ or $\bot \leftarrow \mathrm{GCM}\text{-}\mathcal{D}_K^{N,A}(C, T)$.” (p. 4; `authOracle`). “$\mathbf{Adv}^{\mathrm{auth}}_{\mathrm{GCM}[E,\tau]}(\mathcal{A}) \stackrel{\mathrm{def}}{=} \Pr[K \stackrel{\text{\textdollar}}{\leftarrow} \mathcal{K} : \mathcal{A}^{\mathrm{GCM}\text{-}\mathcal{E}_K, \mathrm{GCM}\text{-}\mathcal{D}_K} \text{ forges}]$, where […] the adversary forges if the GCM decryption oracle returns a bit string (other than $\bot$) for a query $(N, A, C, T)$, but $(C, T)$ was not previously returned to $\mathcal{A}$ from the encryption oracle for a query $(N, A, M)$.” (`authOracle`, `advAuth`). “As in the privacy notion, we assume that $\mathcal{A}$ is nonce-respecting: $\mathcal{A}$ does not make two queries to the encryption oracle with the same nonce. We remark that nonces used for the encryption queries can be used for decryption queries and vice-versa, and that the same nonce can be repeated for decryption queries. Without loss of generality, we assume that $\mathcal{A}$ does not make trivial queries: if the encryption oracle returns $(C, T)$ for a query $(N, A, M)$, then $\mathcal{A}$ does not make a query $(N, A, C, T)$ to the decryption oracle, and $\mathcal{A}$ does not repeat a query to the decryption oracle.” (p. 5): `AuthTranscriptOk` forbids such a decryption query after the encryption reply, and repeated decryption queries.
--
--   **Counter collisions (§5.1, p. 6).** “Let $\mathsf{Coll}_L(r, N_1, N_2)$ denote the event $\mathsf{inc}^r(\mathsf{GHASH}_L(\varepsilon, N_1)) \oplus \mathsf{GHASH}_L(\varepsilon, N_2) = 0^n$.” (`Coll`, for $r \ge 0$). “We need to bound $\Pr[L \stackrel{\text{\textdollar}}{\leftarrow} \{0,1\}^n : \mathsf{Coll}_L(r, N_1, N_2)]$ […], which we write $\Pr_L[\mathsf{Coll}_L(r, N_1, N_2)]$” (`probL`).
--
--   **The combinatorics (§6, pp. 8–10).** “For $0 \leq r \leq 2^{32} - 1$, let $\mathbb{Y}_r \stackrel{\mathrm{def}}{=} \{\mathsf{str}_{32}(\mathsf{int}(Y) + r \bmod 2^{32}) \oplus Y \mid Y \in \{0,1\}^{32}\}$. (9) We also let $\alpha_r \stackrel{\mathrm{def}}{=} \#\mathbb{Y}_r$ and $\alpha_{\max} \stackrel{\mathrm{def}}{=} \max\{\alpha_r \mid 0 \leq r \leq 2^{32} - 1\}$.” (p. 8; `alpha`, `alphaMax`). `carrySetCard v r` is “$A_\ell \stackrel{\mathrm{def}}{=} \#\{\mathsf{str}_{v_\ell}(\mathsf{int}(Y) + r \bmod 2^{v_\ell}) \oplus Y \mid Y \in \{0,1\}^{v_\ell}\}$” (p. 9), `runWord` the run decomposition, “Let $r \geq 0$ be a given integer, $\ell$ be the number of runs of ones in the binary representation of $r$ […], and $v_\ell$ be an integer with $r \leq 2^{v_\ell} - 1$. Suppose $\mathsf{str}_{v_\ell}(r) = 0^{s_\ell}1^{t_\ell} \ldots 0^{s_1}1^{t_1}0^{s_0}$, where $s_{\ell-1}, \ldots, s_1 \geq 1$, $s_\ell, s_0 \geq 0$, $t_\ell, \ldots, t_1 \geq 1$, and $v_\ell = (s_\ell + \cdots + s_1 + s_0) + (t_\ell + \cdots + t_1)$.” (p. 9), and `propOneAB` the recursion of Proposition 1, “where $B_j = t_j A_{j-1} + B_{j-1}$ for $1 \leq j \leq \ell$, $A_j = s_j B_j + A_{j-1}$ for $1 \leq j \leq \ell - 1$, $A_0 = 1$, and $B_0 = 0$.” (p. 9), here computed for every $j$. The paper says “$r_{\max}$ is the upper bound of $r$ and $\beta(r_{\max})$ is the upper bound of $\alpha_r$” (p. 10) and tabulates powers of two; `beta rmax` is taken to be the maximum of $\alpha_r$ over $0 \le r \le r_{\max}$, the least such bound, with $\beta(0) = 1$ as on p. 10.
--
--   **The attack (§5.2–5.3, pp. 6–7).** `exN₁` and `exN₂` are “$N_1 = (\mathtt{0x0})^{17} \,\|\, \mathtt{0x2} = 0^{68} \,\|\, 0010$, and $N_2 = (\mathtt{0x0})^{17} \,\|\, \mathtt{0x6} = 0^{68} \,\|\, 0110$”, and `attackAdv` is the adversary of §5.3: “First, $\mathcal{A}$ makes two queries, $(N_i, A_i, M_i)$ for $i = 1, 2$, and obtains $(C_i, T_i) \leftarrow \mathcal{O}(N_i, A_i, M_i)$. Let $(C_1[1], \ldots, C_1[5]) \stackrel{n}{\leftarrow} C_1$ and output 1 if $C_1[1] = C_2$ or $C_1[2] = C_2$ or $C_1[3] = C_2$ or $C_1[5] = C_2$.”, with “$A_1 = \varepsilon$, $M_1 = 0^{5n}$, $A_2 = \varepsilon$, and $M_2 = 0^n$”.
--
--   **Game $G_0$ (Appendix D, Fig. 6, pp. 22–23).** `g0Oracle` and `g0Run` are Game $G_0$ of Fig. 6 without the boxed statements, with $F$ kept as a list of recorded points: “We maintain a set $\mathcal{I}_F$ in order to keep the record of domain points that have already been used. The set is updated when $F(X) \leftarrow Y$ is executed for some $X$ and $Y$. We also maintain a flag, $\mathsf{bad}$, which is initialized to $\mathsf{false}$.” (p. 22). `prG0` is the probability of an event of the final state; `CaseA` and `CaseB` are Cases (A) and (B) of p. 23, “Case (A). $I_i[j] = 0^n$ holds for some $(i, j)$ such that $1 \leq i \leq q$ and $0 \leq j \leq m_i$. Case (B). $I_i[j] = I_{i'}[j']$ holds for some $(i, j, i', j')$ such that $1 \leq i' < i \leq q$, $0 \leq j' \leq m_{i'}$, and $0 \leq j \leq m_i$.”, read on the counters $I_i[0], \ldots, I_i[m_i]$ that the game records for each query.
-- source:
--   Iwata, T., Ohashi, K., Minematsu, K., Breaking and Repairing GCM Security Proofs, in: Advances in Cryptology – CRYPTO 2012, Lecture Notes in Computer Science 7417, Springer, 2012, 31–49, https://doi.org/10.1007/978-3-642-32009-5_3 (full version: IACR ePrint 2012/438, https://eprint.iacr.org/2012/438, whose page numbers are cited), pp. 2–5, bit strings and GF(2^128) (§2, pp. 2–3), GCM-ℰ, GCM-𝒟, CTR and GHASH (§3, Figs. 1–2, pp. 3–4), adversaries, privacy and authenticity (§4, pp. 3–5), Coll_L (§5.1, p. 6), the attack (§5.3, p. 7), 𝕐_r, α_r, α_max (§6.1, p. 8), A_ℓ and Proposition 1's recursion (§6.3, p. 9), β(r_max) (p. 10), resources (§7, pp. 11–13), Game G₀ (Appendix D, Fig. 6, p. 23)

import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.FinEnum
import Mathlib.Data.Rat.Floor
import Mathlib.Data.BitVec
import Mathlib.Data.Fintype.Pi
import Mathlib.Probability.Distributions.Uniform

/-!
# GCM and its privacy notion (Iwata–Ohashi–Minematsu, CRYPTO 2012)

Definitions for T. Iwata, K. Ohashi, K. Minematsu, *Breaking and Repairing GCM Security Proofs*,
full version, IACR ePrint 2012/438: bit strings (§2, p. 2), GF(2^128) (pp. 2–3), GCM-ℰ, CTR and
GHASH (§3, Figs. 1–2, pp. 3–4), adversaries and the privacy advantage (§4, pp. 3–5), Coll_L
(§5.1, p. 6), the attack of §5.3 (p. 7), 𝕐_r, α_r and α_max (§6.1, p. 8; eq. (9)), A_ℓ (§6.3,
p. 9), β(r_max) (§6.3, p. 10) and Game G₀ (Appendix D, Fig. 6, p. 23). The block length is
n = 128 throughout.
-/

namespace IOM

open Polynomial

/-! ## Bit strings (§2, p. 2) -/

/-- A bit string `X ∈ {0,1}*`, leftmost bit first. -/
abbrev Bits := List Bool

/-- `|X|_ℓ = ⌈|X|/ℓ⌉`, the length of `X` in `ℓ`-bit blocks. -/
def blockLen (ℓ : ℕ) (X : Bits) : ℕ := ⌈(X.length : ℚ) / ℓ⌉₊

/-- `0^ℓ`. -/
def zeros (ℓ : ℕ) : Bits := List.replicate ℓ false

/-- `msb_ℓ(X)`, the leftmost `ℓ` bits of `X`. -/
def msb (ℓ : ℕ) (X : Bits) : Bits := X.take ℓ

/-- `lsb_ℓ(X)`, the rightmost `ℓ` bits of `X`. -/
def lsb (ℓ : ℕ) (X : Bits) : Bits := X.drop (X.length - ℓ)

/-- `str_ℓ(a)`, the `ℓ`-bit binary representation `a_{ℓ−1} … a_1 a_0` of `a`. -/
def str (ℓ a : ℕ) : Bits := List.ofFn fun i : Fin ℓ => a.testBit (ℓ - 1 - i)

/-- `int(X) = X_{ℓ−1} 2^{ℓ−1} + ⋯ + X_1 2 + X_0` for `X = X_{ℓ−1} … X_0`. -/
def int (X : Bits) : ℕ := X.foldl (fun acc b => 2 * acc + b.toNat) 0

/-- Bitwise xor of two bit strings of equal length. -/
def xorBits (X Y : Bits) : Bits := List.zipWith xor X Y

/-! ## Blocks and GF(2^128) (§2, pp. 2–3) -/

/-- An `n`-bit block, `n = 128`; its leftmost bit is the most significant. -/
abbrev Block := BitVec 128

/-- The bit string of a block, leftmost bit first. -/
def Block.toBits (x : Block) : Bits := List.ofFn fun i : Fin 128 => x.getMsbD i

/-- The block of a 128-bit string, leftmost bit first. -/
def Block.ofBits (X : Bits) : Block := BitVec.ofNat 128 (int X)

/-- GCM's polynomial `p(x) = 1 + x + x^2 + x^7 + x^128` over GF(2) (p. 3). -/
noncomputable def gcmPoly : (ZMod 2)[X] := 1 + X + X ^ 2 + X ^ 7 + X ^ 128

/-- The formal polynomial of a block (p. 3): `a_{n−1} … a_1 a_0` corresponds to
`a_{n−1} + a_{n−2} x + ⋯ + a_0 x^{n−1}`, so the `i`-th bit from the left is the coefficient
of `x^i`. -/
noncomputable def toPoly (a : Block) : (ZMod 2)[X] :=
  ∑ i : Fin 128, if a.getMsbD i then X ^ (i : ℕ) else 0

/-- The block whose `i`-th bit from the left is the coefficient of `x^i` in `f`, `i < 128`. -/
noncomputable def ofPoly (f : (ZMod 2)[X]) : Block :=
  BitVec.ofNat 128 (∑ i : Fin 128, if f.coeff i = 1 then 2 ^ (127 - (i : ℕ)) else 0)

/-- Multiplication `a · b` in GF(2^128): the product of the formal polynomials, reduced
modulo `p(x)`. -/
noncomputable def gmul (a b : Block) : Block := ofPoly ((toPoly a * toPoly b) %ₘ gcmPoly)

/-! ## GCM (§3, Figs. 1–2, pp. 3–4) -/

/-- `inc(X) = msb_{n−32}(X) ‖ str_32(int(lsb_32(X)) + 1 mod 2^32)` (p. 3). -/
def inc (X : Block) : Block :=
  Block.ofBits (msb 96 X.toBits ++ str 32 ((int (lsb 32 X.toBits) + 1) % 2 ^ 32))

/-- `GHASH_L(A, C)` (Fig. 2): pad `A` and `C` to whole blocks, append `str_64(|A|) ‖ str_64(|C|)`,
and fold `Y ← L · (Y ⊕ X[j])` over the blocks from `Y = 0^n`. -/
noncomputable def ghash (L : Block) (A C : Bits) : Block :=
  let a := 128 * blockLen 128 A - A.length
  let c := 128 * blockLen 128 C - C.length
  let X := A ++ zeros a ++ C ++ zeros c ++ str 64 A.length ++ str 64 C.length
  (X.toChunks 128).foldl (fun Y Xj => gmul L (Y ^^^ Block.ofBits Xj)) 0

/-- `CTR_E(I[0], m) = (E(I[1]), …, E(I[m]))` with `I[j] = inc(I[j − 1])` (Fig. 2). -/
def ctr (E : Block → Block) (I0 : Block) (m : ℕ) : List Block :=
  (List.range m).map fun j => E (inc^[j + 1] I0)

/-- The initial counter `I[0]` (Fig. 1, lines 2–3): `N ‖ 0^31 1` if `|N| = 96`, and
`GHASH_L(ε, N)` otherwise. -/
noncomputable def initCounter (L : Block) (N : Bits) : Block :=
  if N.length = 96 then Block.ofBits (N ++ zeros 31 ++ [true]) else ghash L [] N

/-- `GCM-ℰ_E^{N,A}(M) = (C, T)` with tag length `τ` (Fig. 1), for a block function `E`. -/
noncomputable def gcmEnc (τ : ℕ) (E : Block → Block) (N A M : Bits) : Bits × Bits :=
  let L := E 0
  let I0 := initCounter L N
  let m := blockLen 128 M
  let S := ((ctr E I0 m).map Block.toBits).flatten
  let C := xorBits M (msb M.length S)
  let Tbar := E I0 ^^^ ghash L A C
  (C, msb τ Tbar.toBits)

/-- `GCM-𝒟_E^{N,A}(C, T)` with tag length `τ` (Fig. 1), returning `none` for `⊥`. Inputs outside GCM's
domain (`1 ≤ |N| ≤ 2^{n/2} − 1`, `|A| ≤ 2^{n/2} − 1`, `|C| ≤ n(2^32 − 2)`, p. 3) are rejected
with `⊥`. -/
noncomputable def gcmDec (τ : ℕ) (E : Block → Block) (N A C T : Bits) : Option Bits :=
  if ¬ (1 ≤ N.length ∧ N.length ≤ 2 ^ 64 - 1 ∧ A.length ≤ 2 ^ 64 - 1 ∧
      C.length ≤ 128 * (2 ^ 32 - 2)) then none else
  let L := E 0
  let I0 := initCounter L N
  let Tstar := msb τ (E I0 ^^^ ghash L A C).toBits
  if T ≠ Tstar then none else
    let S := ((ctr E I0 (blockLen 128 C)).map Block.toBits).flatten
    some (xorBits C (msb C.length S))

/-- The nonce lengths GCM accepts (p. 3): `1 ≤ |N| ≤ 2^{n/2} − 1`. -/
def ValidNonce (N : Bits) : Prop := 1 ≤ N.length ∧ N.length ≤ 2 ^ 64 - 1

/-- The domain of GCM-ℰ (p. 3): `1 ≤ |N| ≤ 2^{n/2} − 1`, `|A| ≤ 2^{n/2} − 1` and
`|M| ≤ n(2^32 − 2)`. -/
def ValidEncInput (N A M : Bits) : Prop :=
  ValidNonce N ∧ A.length ≤ 2 ^ 64 - 1 ∧ M.length ≤ 128 * (2 ^ 32 - 2)

/-- The unit `1` of GF(2^128): the block `10^127`, whose polynomial is `1`. -/
def gone : Block := 1#128 <<< 127

/-- `L^k` in GF(2^128). -/
noncomputable def gpow (L : Block) (k : ℕ) : Block := (gmul L)^[k] gone

/-! ## Adversaries (§4, pp. 3–5) -/

/-- A probabilistic adaptive algorithm with oracle access: queries of type `Q`, replies of
type `R`. It returns a bit, asks a query and continues with the reply, or draws a random
natural number from a distribution and continues with it. -/
inductive OracleAdv (Q R : Type) : Type where
  | ret (b : Bool) : OracleAdv Q R
  | query (x : Q) (k : R → OracleAdv Q R) : OracleAdv Q R
  | sample (p : PMF ℕ) (k : ℕ → OracleAdv Q R) : OracleAdv Q R

namespace OracleAdv

variable {Q R S : Type}

/-- Run an adversary against a stateful oracle from state `s`: the distribution of its output
bit and the final state. -/
noncomputable def runState (O : S → Q → PMF (R × S)) : OracleAdv Q R → S → PMF (Bool × S)
  | ret b, s => PMF.pure (b, s)
  | query x k, s => (O s x).bind fun rs => runState O (k rs.1) rs.2
  | sample p k, s => p.bind fun i => runState O (k i) s

/-- Run an adversary against a stateless (possibly randomized) oracle: the distribution of
its output bit. -/
noncomputable def run (O : Q → PMF R) (A : OracleAdv Q R) : PMF Bool :=
  (A.runState (fun _ x => (O x).map fun r => (r, ())) ()).map Prod.fst

/-- Every path of `A` that the replies allowed by `ok` and the draws in the support can
produce, with transcript of query–reply pairs `h` so far, ends in a transcript satisfying
`P`. -/
def AllPaths (ok : Q → R → Prop) (P : List (Q × R) → Prop) : List (Q × R) → OracleAdv Q R → Prop
  | h, ret _ => P h
  | h, query x k => ∀ r, ok x r → AllPaths ok P (h ++ [(x, r)]) (k r)
  | h, sample p k => ∀ i ∈ p.support, AllPaths ok P h (k i)

/-- Every path of `A` against the deterministic oracle `O`, over the draws in the support, with
transcript of query–reply pairs `h` so far, ends in a transcript satisfying `P`. -/
def AllPathsDet (O : Q → R) (P : List (Q × R) → Prop) : List (Q × R) → OracleAdv Q R → Prop
  | h, ret _ => P h
  | h, query x k => AllPathsDet O P (h ++ [(x, O x)]) (k (O x))
  | h, sample p k => ∀ i ∈ p.support, AllPathsDet O P h (k i)

end OracleAdv

/-- A privacy adversary: queries `(N, A, M)`, replies `(C, T)`. -/
abbrev PrivAdv := OracleAdv (Bits × Bits × Bits) (Bits × Bits)

/-- The replies a privacy oracle can give: `|C| = |M|` and `|T| = τ`. -/
def PrivReplyOk (τ : ℕ) (x : Bits × Bits × Bits) (y : Bits × Bits) : Prop :=
  y.1.length = x.2.2.length ∧ y.2.length = τ

/-- The privacy adversary `A` makes at most `q` queries, the total plaintext length
`m_1 + ⋯ + m_q` is at most `σ` blocks, the maximum nonce length is at most `ℓN` blocks, it is
nonce-respecting, and every query is in GCM's domain; on every path. -/
def PrivResources (τ q σ ℓN : ℕ) (A : PrivAdv) : Prop :=
  A.AllPaths (PrivReplyOk τ) (fun h =>
    let qs := h.map Prod.fst
    qs.length ≤ q ∧ (qs.map fun x => blockLen 128 x.2.2).sum ≤ σ ∧
      (∀ x ∈ qs, blockLen 128 x.1 ≤ ℓN) ∧ (qs.map Prod.fst).Nodup ∧
      ∀ x ∈ qs, ValidEncInput x.1 x.2.1 x.2.2) []

/-- As `PrivResources`, and moreover the maximum plaintext length is at most `ℓM` blocks
(§7.5, p. 13). -/
def PrivResourcesMax (τ q σ ℓN ℓM : ℕ) (A : PrivAdv) : Prop :=
  PrivResources τ q σ ℓN A ∧
    A.AllPaths (PrivReplyOk τ) (fun h => ∀ x ∈ h.map Prod.fst, blockLen 128 x.2.2 ≤ ℓM) []

/-- Every nonce the privacy adversary `A` uses is 96 bits long, on every path. -/
def PrivNonces96 (τ : ℕ) (A : PrivAdv) : Prop :=
  A.AllPaths (PrivReplyOk τ) (fun h => ∀ x ∈ h.map Prod.fst, x.1.length = 96) []

/-- A uniformly random `ℓ`-bit string. -/
noncomputable def randBits (ℓ : ℕ) : PMF Bits := (PMF.uniformOfFintype (Fin ℓ → Bool)).map List.ofFn

/-- The GCM encryption oracle `GCM-ℰ_E` for the block function `E`. -/
noncomputable def gcmOracle (τ : ℕ) (E : Block → Block) (x : Bits × Bits × Bits) : PMF (Bits × Bits) :=
  PMF.pure (gcmEnc τ E x.1 x.2.1 x.2.2)

/-- The random-bits oracle `$`: on `(N, A, M)` it returns `(C, T) ←$ {0,1}^{|M|+τ}`. -/
noncomputable def randOracle (τ : ℕ) (x : Bits × Bits × Bits) : PMF (Bits × Bits) :=
  (randBits (x.2.2.length + τ)).map fun Z => (Z.take x.2.2.length, Z.drop x.2.2.length)

/-- `Pr[A ⇒ 1]` for the output distribution `p` of an adversary. -/
noncomputable def prOne (p : PMF Bool) : ℝ := (p true).toReal

/-- `Adv^priv_{GCM[K,τ]}(A) = Pr[A^{GCM-ℰ_E} ⇒ 1] − Pr[A^$ ⇒ 1]`, the block function `E` drawn
from the distribution `K` (§4, p. 4). -/
noncomputable def advPriv (τ : ℕ) (K : PMF (Block → Block)) (A : PrivAdv) : ℝ :=
  prOne (K.bind fun E => A.run (gcmOracle τ E)) - prOne (A.run (randOracle τ))

/-- `Perm(n)`: a uniformly random permutation of `{0,1}^n` (p. 5). -/
noncomputable def randPerm : PMF (Block → Block) :=
  (PMF.uniformOfFintype (Equiv.Perm Block)).map fun P : Equiv.Perm Block => (P : Block → Block)

/-- `Rand(n)`: a uniformly random function `{0,1}^n → {0,1}^n` (p. 5). -/
noncomputable def randFunc : PMF (Block → Block) := PMF.uniformOfFintype (Block → Block)

/-! ## Counter collisions (§5.1, p. 6; §6, pp. 8–10) -/

/-- `Pr_L[P(L)]` for `L` uniform on `{0,1}^n`. -/
noncomputable def probL (P : Block → Prop) : ℝ := ({L | P L}.ncard : ℝ) / 2 ^ 128

/-- `Coll_L(r, N₁, N₂)`: `inc^r(GHASH_L(ε, N₁)) ⊕ GHASH_L(ε, N₂) = 0^n`. -/
def Coll (L : Block) (r : ℕ) (N₁ N₂ : Bits) : Prop :=
  inc^[r] (ghash L [] N₁) ^^^ ghash L [] N₂ = 0

/-- `A_ℓ` for a `v`-bit word (p. 9): `#{str_v(int(Y) + r mod 2^v) ⊕ Y | Y ∈ {0,1}^v}`. -/
noncomputable def carrySetCard (v r : ℕ) : ℕ :=
  {D : Bits | ∃ Y : Bits, Y.length = v ∧ D = xorBits (str v ((int Y + r) % 2 ^ v)) Y}.ncard

/-- The run decomposition of Proposition 1 (p. 9): `0^{s_ℓ} 1^{t_ℓ} ⋯ 0^{s_1} 1^{t_1} 0^{s_0}`. -/
def runWord (ℓ : ℕ) (s t : ℕ → ℕ) : Bits :=
  zeros (s ℓ) ++ (List.range ℓ).reverse.flatMap fun i => List.replicate (t (i + 1)) true ++ zeros (s i)

/-- The recursion of Proposition 1 (p. 9): `(A_j, B_j)` with `A_0 = 1`, `B_0 = 0`,
`B_j = t_j A_{j−1} + B_{j−1}` and `A_j = s_j B_j + A_{j−1}`. -/
def propOneAB (s t : ℕ → ℕ) : ℕ → ℕ × ℕ
  | 0 => (1, 0)
  | j + 1 =>
    let p := propOneAB s t j
    let B := t (j + 1) * p.1 + p.2
    (s (j + 1) * B + p.1, B)

/-- `α_r = #𝕐_r`, with `𝕐_r = {str_32(int(Y) + r mod 2^32) ⊕ Y | Y ∈ {0,1}^32}` (eq. (9), p. 8). -/
noncomputable def alpha (r : ℕ) : ℕ := carrySetCard 32 r

/-- `α_max = max{α_r | 0 ≤ r ≤ 2^32 − 1}` (p. 8). -/
noncomputable def alphaMax : ℕ := (Finset.range (2 ^ 32)).sup alpha

/-- `β(r_max) = max{α_r | 0 ≤ r ≤ r_max}`, the least upper bound of `α_r` over `r ≤ r_max`. -/
noncomputable def beta (rmax : ℕ) : ℕ := (Finset.range (rmax + 1)).sup alpha

/-! ## The example of §5.2 and the attack of §5.3 (pp. 6–7) -/

/-- `N₁ = (0x0)^17 ‖ 0x2 = 0^68 ‖ 0010`, a 72-bit nonce. -/
def exN₁ : Bits := zeros 68 ++ [false, false, true, false]

/-- `N₂ = (0x0)^17 ‖ 0x6 = 0^68 ‖ 0110`, a 72-bit nonce. -/
def exN₂ : Bits := zeros 68 ++ [false, true, true, false]

/-- The adversary of §5.3: query `(N₁, ε, 0^{5n})` and `(N₂, ε, 0^n)`, split `C₁` into five
blocks, and output 1 iff `C₁[1] = C₂`, `C₁[2] = C₂`, `C₁[3] = C₂` or `C₁[5] = C₂` (eq. (7)). -/
def attackAdv : PrivAdv :=
  .query (exN₁, [], zeros 640) fun y₁ =>
    .query (exN₂, [], zeros 128) fun y₂ =>
      let C₁ := y₁.1.toChunks 128
      .ret (decide (C₁[0]? = some y₂.1 ∨ C₁[1]? = some y₂.1 ∨ C₁[2]? = some y₂.1 ∨
        C₁[4]? = some y₂.1))

/-! ## Game G₀ (Appendix D, Fig. 6, p. 23) -/

/-- The state of Game G₀: the key `L`, the defined points of `F` with their values, the flag
`bad`, and the counters `I_i[0], …, I_i[m_i]` of each query so far. -/
structure G0State where
  L : Block
  F : List (Block × Block)
  bad : Bool
  counters : List (List Block)

/-- A uniformly random block. -/
noncomputable def randBlock : PMF Block := PMF.uniformOfFintype Block

/-- One step of the loop of Game G₀ on counter `I` (lines 4–6 and 9–11): draw `S ←$ {0,1}^n`,
set `bad` if `I ∈ 𝓘_F`, and set `F(I) ← S`. -/
noncomputable def g0Step (st : List (Block × Block) × Bool × List Block) (I : Block) :
    PMF (List (Block × Block) × Bool × List Block) :=
  randBlock.bind fun S =>
    PMF.pure ((I, S) :: st.1, st.2.1 || decide (I ∈ st.1.map Prod.fst), st.2.2 ++ [S])

/-- Game G₀ answering the query `(N, A, M)` (Fig. 6, lines 2–14, without the boxed
statements). -/
noncomputable def g0Oracle (τ : ℕ) (s : G0State) (x : Bits × Bits × Bits) :
    PMF ((Bits × Bits) × G0State) :=
  let I0 := initCounter s.L x.1
  let Is := (List.range (blockLen 128 x.2.2 + 1)).map fun j => inc^[j] I0
  (Is.foldlM g0Step (s.F, s.bad, [])).bind fun st =>
    let C := xorBits x.2.2 (msb x.2.2.length (((st.2.2.drop 1).map Block.toBits).flatten))
    let T := msb τ ((st.2.2.headD 0 ^^^ ghash s.L x.2.1 C).toBits)
    PMF.pure ((C, T), { L := s.L, F := st.1, bad := st.2.1, counters := s.counters ++ [Is] })

/-- The execution of `A` with Game G₀: `L ←$ {0,1}^n`, `F(0^n) ← L` (line 1), then the
queries. -/
noncomputable def g0Run (τ : ℕ) (A : PrivAdv) : PMF (Bool × G0State) :=
  randBlock.bind fun L => A.runState (g0Oracle τ) ⟨L, [(0, L)], false, []⟩

/-- The probability of an event of the final state of `A`'s execution with Game G₀. -/
noncomputable def prG0 (τ : ℕ) (A : PrivAdv) (E : G0State → Prop) : ℝ :=
  ((g0Run τ A).toOuterMeasure {z | E z.2}).toReal

/-- Case (A) (p. 23): `I_i[j] = 0^n` for some query `i` and `0 ≤ j ≤ m_i`. -/
def G0State.CaseA (s : G0State) : Prop := ∃ Is ∈ s.counters, (0 : Block) ∈ Is

/-- Case (B) (p. 23): `I_i[j] = I_{i'}[j']` for some queries `i' < i`. -/
def G0State.CaseB (s : G0State) : Prop :=
  ∃ i i' : ℕ, i' < i ∧ ∃ Is ∈ s.counters[i]?, ∃ Is' ∈ s.counters[i']?, ∃ I ∈ Is, I ∈ Is'

/-! ## Authenticity (§4, pp. 4–5; §7.3, p. 12) -/

/-- A query of an authenticity adversary: an encryption query `(N, A, M)` or a decryption
query `(N, A, C, T)`. -/
abbrev AuthQuery := (Bits × Bits × Bits) ⊕ (Bits × Bits × Bits × Bits)

/-- A reply: `(C, T)` to an encryption query, a plaintext or `⊥` (`none`) to a decryption
query. -/
abbrev AuthReply := (Bits × Bits) ⊕ Option Bits

/-- An authenticity adversary, with access to the encryption and decryption oracles. -/
abbrev AuthAdv := OracleAdv AuthQuery AuthReply

/-- The replies of the oracles `GCM-ℰ_E` and `GCM-𝒟_E` for the block function `E`. -/
noncomputable def authReply (τ : ℕ) (E : Block → Block) : AuthQuery → AuthReply
  | .inl (N, A, M) => .inl (gcmEnc τ E N A M)
  | .inr (N, A, C, T) => .inr (gcmDec τ E N A C T)

/-- The authenticity resources of a transcript (§7.3, p. 12): at most `q` encryption and `q'`
decryption queries, total plaintext length at most `σ` blocks, maximum nonce length (over both
kinds) at most `ℓN` blocks, maximum input length `|A|_n + |M|_n` (resp. `|A|_n + |C|_n`) at most
`ℓA` blocks; encryption nonces distinct and encryption inputs in GCM's domain; tags of
decryption queries `τ` bits; no trivial queries: no decryption query `(N, A, C, T)` after the
encryption oracle returned `(C, T)` for `(N, A, M)`, and no repeated decryption query (p. 5). -/
def AuthTranscriptOk (τ q q' σ ℓN ℓA : ℕ) (h : List (AuthQuery × AuthReply)) : Prop :=
  let encs := h.filterMap fun z => z.1.getLeft?
  let decs := h.filterMap fun z => z.1.getRight?
  encs.length ≤ q ∧ decs.length ≤ q' ∧ (encs.map fun x => blockLen 128 x.2.2).sum ≤ σ ∧
    (∀ x ∈ encs, blockLen 128 x.1 ≤ ℓN ∧ blockLen 128 x.2.1 + blockLen 128 x.2.2 ≤ ℓA) ∧
    (∀ y ∈ decs, blockLen 128 y.1 ≤ ℓN ∧ blockLen 128 y.2.1 + blockLen 128 y.2.2.1 ≤ ℓA) ∧
    (encs.map Prod.fst).Nodup ∧ (∀ x ∈ encs, ValidEncInput x.1 x.2.1 x.2.2) ∧
    (∀ y ∈ decs, y.2.2.2.length = τ) ∧ decs.Nodup ∧
    ∀ i j (hi : i < h.length) (hj : j < h.length), i < j →
      ∀ N A M C T, h[i].1 = .inl (N, A, M) → h[i].2 = .inl (C, T) → h[j].1 ≠ .inr (N, A, C, T)

/-- The authenticity resources of `A` hold on every path of every run of `A` with the oracles
`GCM-ℰ_P` and `GCM-𝒟_P`, for every permutation `P` of the blocks. -/
def AuthResources (τ q q' σ ℓN ℓA : ℕ) (A : AuthAdv) : Prop :=
  ∀ P : Equiv.Perm Block, A.AllPathsDet (authReply τ P) (AuthTranscriptOk τ q q' σ ℓN ℓA) []

/-- Every nonce the authenticity adversary uses, in either kind of query, is 96 bits long, on
every path of every run of `A` with the oracles `GCM-ℰ_P` and `GCM-𝒟_P`, for every permutation
`P` of the blocks. -/
def AuthNonces96 (τ : ℕ) (A : AuthAdv) : Prop :=
  ∀ P : Equiv.Perm Block, A.AllPathsDet (authReply τ P) (fun h => ∀ z ∈ h, z.1.elim (fun x => x.1.length = 96)
    (fun y => y.1.length = 96)) []

/-- The state of the authenticity experiment: the `(N, A, C, T)` returned by the encryption
oracle so far, and whether `A` has forged. -/
structure AuthState where
  returned : List (Bits × Bits × Bits × Bits)
  forged : Bool

/-- The oracles `GCM-ℰ_E` and `GCM-𝒟_E`, recording forgeries: a decryption query
`(N, A, C, T)` forges if it returns a bit string (not `⊥`) and `(C, T)` was not returned by the
encryption oracle for a query `(N, A, M)` (p. 5). -/
noncomputable def authOracle (τ : ℕ) (E : Block → Block) (s : AuthState) :
    AuthQuery → PMF (AuthReply × AuthState)
  | .inl (N, A, M) =>
    let y := gcmEnc τ E N A M
    PMF.pure (.inl y, { s with returned := s.returned ++ [(N, A, y.1, y.2)] })
  | .inr (N, A, C, T) =>
    let z := gcmDec τ E N A C T
    PMF.pure (.inr z, { s with forged := s.forged || (z.isSome && !decide ((N, A, C, T) ∈ s.returned)) })

/-- `Adv^auth_{GCM[K,τ]}(A) = Pr[A^{GCM-ℰ_E, GCM-𝒟_E} forges]`, `E` drawn from `K` (p. 4). -/
noncomputable def advAuth (τ : ℕ) (K : PMF (Block → Block)) (A : AuthAdv) : ℝ :=
  ((K.bind fun E => A.runState (authOracle τ E) ⟨[], false⟩).toOuterMeasure
    {z | z.2.forged = true}).toReal

end IOM


