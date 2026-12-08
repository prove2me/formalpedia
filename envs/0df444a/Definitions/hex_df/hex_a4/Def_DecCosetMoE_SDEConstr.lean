-- Prove2me | Definitions.hex_df.hex_a4.Def_DecCosetMoE_SDEConstr
-- name    : DecCosetMoE_SDEConstr
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T10:53:55.610951+00:00
-- url     : https://prove2.me/theorems/dfa462ba-5554-5aab-970b-60392057260f
-- title:
--   The single-decryptor encryption scheme of Section 9.1
-- statement:
--   $n=2\lambda$, $V=\mathbb F_2^{4\lambda}$, $M=\{0,1\}^{m(\lambda)}$. GenKey: uniform $n$-dimensional $A$, uniform $s,t$; $pk=(\mathrm{iO}(P_{A+s}),\mathrm{iO}(P_{A^\perp+t}))$, $sk=|A_{s,t}\rangle$. Enc: uniform pad $r$, $ct=\mathrm{iO}(P_{m,r})$ where $P_{m,r}(c,v)$ is $m\oplus r$ if $c=0$ and $\hat M_0(v)=1$, $r$ if $c=1$ and $\hat M_1(v)=1$, $\perp$ otherwise. Dec: measure $\hat P(0,\cdot)$ on $sk$ (coherent evaluation and uncomputation), apply $H^{\otimes2n}$, measure $\hat P(1,\cdot)$, apply $H^{\otimes2n}$, output $y_0\oplus y_1$. Program outputs are written $0\|w$ for values and $1\|0^m$ for $\perp$; Dec outputs the value part. $P_{m,r}$ comes from a ciphertext-program builder (deterministic polynomial time, size depending on $\lambda$ and the sizes of $\hat M_0,\hat M_1$).
-- source:
--   Behera, Çakan, Goyal, Decisional Monogamy-of-Entanglement for Coset States and Applications to Unclonable Cryptography with Correlated Challenges, arXiv:2608.18841v2, §9.1 pp. 78–79

import Mathlib
import Definitions.hex_d2.hex_54.Def_DecCosetMoE_CompMoE

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

noncomputable section

namespace DecCosetMoE

open QAlgorithms QAlgorithms.Complexity QiOPoQ QiOPoQ.Supplement QAdvFew.PoQOracle

/-! # The single-decryptor encryption scheme of Section 9.1

arXiv:2608.18841v2, §9.1 (pp. 78–79). `n = 2λ`, `V = 𝔽₂^{2n} = 𝔽₂^{4λ}`, `M = {0,1}^{m(λ)}`.

`GenKey`: uniform `n`-dimensional `A ≤ V`, uniform `s, t`; `pk = (M̂_0, M̂_1) = (iO(M_0), iO(M_1))`
for the membership programs `M_0 = P_{A+s}`, `M_1 = P_{A^⊥+t}`; `sk = |A_{s,t}⟩`.
`Enc(pk, m)`: uniform pad `r ∈ M`, fresh iO coins, `ct = iO(P_{m,r})` where `P_{m,r}(c, v)` is
`m ⊕ r` if `c = 0` and `M̂_0(v) = 1`, `r` if `c = 1` and `M̂_1(v) = 1`, and `⊥` otherwise.
`Dec(sk, ct)`: coherently evaluate `P̂(0, ·)` on `sk` and measure `y_0` (and uncompute), apply
`H^{⊗2n}`, evaluate `P̂(1, ·)` and measure `y_1`, apply `H^{⊗2n}`, output `y_0 ⊕ y_1`.

Outputs of `P_{m,r}` are written `flag ∥ value`: `0 ∥ w` for a value `w ∈ {0,1}^{m(λ)}` and
`1 ∥ 0^{m(λ)}` for `⊥` ("⊥ is represented by a fixed string distinct from the message outputs",
p. 78); `Dec` outputs the value part of `y_0 ⊕ y_1`. The circuits `M_0, M_1` come from a membership
builder and `P_{m,r}` from a ciphertext-program builder: deterministic polynomial-time circuit
constructions with the stated functionality, padded to a size that depends only on `λ` and on the
sizes of the hard-coded circuits ("All circuits compared in an iO hybrid are padded to the same
size", p. 78). -/

variable {G : GateSet}

/-- Bitwise XOR of two strings. -/
def xorStr (a b : Str) : Str := List.zipWith xor a b

/-- The empty circuit, used when a string describes no circuit. -/
def BCirc.empty : BCirc := ⟨0, [], []⟩

/-- Decoding with the empty circuit as default. -/
def decBCd (s : Str) : BCirc := (decBC s).getD BCirc.empty

/-- A builder for the ciphertext programs `P_{m,r}` hard-coding `M̂_0, M̂_1`, with its size
function. -/
structure CtBuilder where
  /-- `(M̂_0, M̂_1, m, r) ↦ P_{m,r}`. -/
  build : BCirc → BCirc → Str → Str → BCirc
  /-- The size of `P_{m,r}` as a function of `λ` and the sizes of `M̂_0, M̂_1`. -/
  size : ℕ → ℕ → ℕ → ℕ

open Classical in
/-- The builder is correct for message length `m(λ)` and `V = 𝔽₂^{4λ}`: `P_{m,r}` is well formed
with inputs `(c, v)` (`1 + 4λ` bits) and size `size λ |M̂_0| |M̂_1|`, computes the function above,
and is computed from `(1^λ, ⟨M̂_0⟩, ⟨M̂_1⟩, m, r)` in deterministic polynomial time. -/
def CtBuilder.Valid (cb : CtBuilder) (msgLen : ℕ → ℕ) : Prop :=
  (∀ lam (M0 M1 : BCirc) (m r : Str), m.length = msgLen lam → r.length = msgLen lam →
      (cb.build M0 M1 m r).WF ∧ (cb.build M0 M1 m r).nIn = 1 + 4 * lam ∧
      (cb.build M0 M1 m r).size = cb.size lam M0.size M1.size ∧
      ∀ (c : Bool) (v : Bits (4 * lam)), (cb.build M0 M1 m r).eval (c :: List.ofFn v) =
        if c = false ∧ M0.eval (List.ofFn v) = [true] then false :: xorStr m r
        else if c = true ∧ M1.eval (List.ofFn v) = [true] then false :: r
        else true :: List.replicate (msgLen lam) false) ∧
    ∃ g : Str → Str, PolyTimeComputable g ∧ ∀ lam (M0 M1 : BCirc) (m r : Str),
      g (tup [unary lam, M0.enc, M1.enc, m, r]) = (cb.build M0 M1 m r).enc

open Classical in
/-- The projector onto the basis vectors `v ∈ 𝔽₂^N` on which the deterministic function `f` takes
the value `y`. -/
def valProj {N : ℕ} (f : F2V N → Str) (y : Str) : Matrix (F2V N) (F2V N) ℂ :=
  Matrix.diagonal fun v => if f v = y then 1 else 0

open Classical in
/-- **The SDE scheme of Section 9.1** for message length `m(λ)`, built from the obfuscator `iO`,
the membership builder `mem` and the ciphertext-program builder `cb`. -/
def sdeConstr (O : Obfuscator) (msgLen : ℕ → ℕ) (mem : MemBuilder) (cb : CtBuilder) :
    SDEScheme where
  msgLen := msgLen
  skLen lam := 4 * lam
  gen lam :=
    ∑ A ∈ subspacesDim (4 * lam) (2 * lam), ∑ s : F2V (4 * lam), ∑ t : F2V (4 * lam),
      (obfDist O lam (mem (4 * lam) A s)).sum fun o0 p0 =>
        (obfDist O lam (mem (4 * lam) (perpF A) t)).sum fun o1 p1 =>
          Finsupp.single (tup [o0, o1])
            (((p0 * p1 / ((subspacesDim (4 * lam) (2 * lam)).card * (2 : ℝ) ^ (4 * lam) *
                (2 : ℝ) ^ (4 * lam)) : ℝ) : ℂ) • ofF2Mat (cosetState A s t))
  enc lam pk m :=
    ∑ r : Bits (msgLen lam), (1 / (2 : ℝ) ^ msgLen lam) •
      obfDist O lam (cb.build (decBCd (comp pk 0)) (decBCd (comp pk 1)) m (List.ofFn r))
  dec lam ct :=
    let f : Bool → F2V (4 * lam) → Str := fun c v => (decBCd ct).eval (c :: f2Str v)
    ∑ y0 ∈ (Finset.univ : Finset (F2V (4 * lam))).image (f false),
      ∑ y1 ∈ (Finset.univ : Finset (F2V (4 * lam))).image (f true),
        Finsupp.single (xorStr y0 y1).tail
          (ofF2Mat (valProj (f false) y0 * hadamardN (4 * lam) * valProj (f true) y1 *
            hadamardN (4 * lam) * valProj (f false) y0))

end DecCosetMoE


