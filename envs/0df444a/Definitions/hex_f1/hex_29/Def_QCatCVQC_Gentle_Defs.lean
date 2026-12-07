-- Prove2me | Definitions.hex_f1.hex_29.Def_QCatCVQC_Gentle_Defs
-- name    : QCatCVQC_Gentle_Defs
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:34:46.044102+00:00
-- url     : https://prove2.me/theorems/f12935a6-3b8e-558d-950d-78a10ab1c937
-- title:
--   The NP language L_NDCVQC and the verifier of Construction 3 (eq. (6))
-- statement:
--   **Eq. (6).**
--
--   $$\mathcal L_{\mathsf{NDCVQC}}=\big\{(st,pp,y[\ell]):\exists(a[\ell],r[\ell])\ \text{s.t.}\ V_2(st,a[\ell])=\mathrm{Accept}\wedge y_i=f_{pp}(a_i;r_i)\ \forall i\big\},$$
--
--   with $st$ the base verifier's coins and the instance also carrying $1^\lambda$ and $x$.
--
--   **Construction 3's verifier.** Coins $(r,\text{setup coins},\text{NP-argument coins})$, the base coins first. It sends $pp$ (recovery mode); then the base queries $q_1,\dots,q_\ell$, receiving $y_1,\dots,y_\ell$; then $st$, receiving the verdict bit $b$; then runs the NP argument's verifier on $(st,pp,y[\ell])$; then releases $td$. It accepts iff $b=1$ and the NP argument accepts.
--
--   **$\Gamma_{\mathrm{NP}}$**: the trace distance between the NP argument's averaged joint output (witness, external register, verdict) and $|\psi\rangle\langle\psi|\otimes|\mathrm{Accept}\rangle\langle\mathrm{Accept}|$, bounded uniformly over valid inputs. A compiled protocol's honest prover receives the base prover's initial memory $|w,0^*\rangle$.
--
--   **Formalization Note** Base answers are padded to the input length of the trapdoor family.
-- source:
--   Kalai, Khurana, Raizes, How to Classically Verify a Quantum Cat without Killing it, arXiv:2602.09282v2, pp. 36-39 (PDF 39-42), Section 6.1, Construction 3 and eq. (6); p. 34 (PDF 37), the quantities of Theorem 10

import Mathlib
import Definitions.hex_e6.hex_98.Def_QCatCVQC_NP_Defs

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

noncomputable section

namespace QCatCVQC

open QAlgorithms.Complexity QiOPoQ QAdvFew.PoQOracle

/-! # The gentle compiler (Section 6): `L_NDCVQC` and the verifier of Construction 3

Kalai, Khurana, Raizes, arXiv:2602.09282v2, Section 6.1 (pp. 36–39, PDF 39–42), eq. (6), and
Theorem 10 (pp. 34–35, PDF 37–38).

The base protocol has a non-adaptive verifier `V = (V_1, V_2)` (Definition 9): its queries are the
values of `vf` with no answers, and `V_2(st, a_1, …, a_ℓ)` is its verdict, with the internal state
`st` = its coins. The compiler uses a dual-mode family `F` at the security parameter `lp(λ, |x|)`
(each base answer `a_i` padded to `F.N` bits is one input of `f_pp`) and a witness-preserving
argument `W` for the NP language `L_NDCVQC`. -/

variable {G : GateSet}

/-- The `i`-th block of `len` bits of a string. -/
def blockAt (s : Str) (i len : ℕ) : Str := sub s (i * len) len

/-- **The NP relation of `L_NDCVQC`, eq. (6)** (p. 39): the instance is
`x' = (1^λ, x, st, pp, y_1, …, y_ℓ, 1^w)` and the witness `(a_1, …, a_ℓ, r_1, …, r_ℓ)` (the first
`ℓ·alen + ℓ·rlen` bits of a `|x'|`-bit string); `R(x', w)` holds iff `V_2(st, a[ℓ]) = Accept`, every
`r_i ∈ R` and `y_i = f_pp(a_i; r_i)` for all `i ∈ [ℓ]`. -/
def ndRel (V : Verifier) (F : DMTF G) (lp : ℕ → ℕ → ℕ) : NPRel where
  rel x' w :=
    let l := unaryVal (comp x' 0)
    let x := comp x' 1
    let sh := V.sh l x
    let L := lp l x.length
    let r : Bits sh.coins := bitsOf _ (comp x' 2)
    let pp : Bits (F.ppLen L) := bitsOf _ (comp x' 3)
    let as := (List.range sh.rounds).map fun i => blockAt w i sh.alen
    let rs := (List.range sh.rounds).map fun i => sub w (sh.rounds * sh.alen + i * F.rlen L) (F.rlen L)
    decide (V.verdict l x r as = true ∧ ∀ i < sh.rounds,
      0 < F.pmass L pp (bitsOf _ (rs.getD i [])) ∧
      strOf (F.f L pp (bitsOf _ (as.getD i [])) (bitsOf _ (rs.getD i []))) = comp x' (4 + i))
  wlen n := n

/-- The `L_NDCVQC` instance `(1^λ, x, st, pp, y_1, …, y_ℓ, 1^w)`, padded with `1^w`,
`w = ℓ·(alen + rlen)`, so that witnesses fit in `|x'|` bits. -/
def ndInst (V : Verifier) (F : DMTF G) (lp : ℕ → ℕ → ℕ) (l : ℕ) (x : Str) (st pp : Str)
    (ys : List Str) : Str :=
  tup ([unary l, x, st, pp] ++ ys ++
    [unary ((V.sh l x).rounds * ((V.sh l x).alen + F.rlen (lp l x.length)))])

/-- **The verifier of Construction 3** (pp. 37–39) for the base non-adaptive verifier `V`, the
dual-mode family `F` (security parameter `lp(λ, |x|)`) and the verifier `W` of the NP argument for
`L_NDCVQC` (security parameter `λ`). Its coins are `(r, setup coins, W's coins)`, the base coins
first. Rounds: (0) send `pp` (`Setup(·, recovery)`); (1 … ℓ) send `q_i = V_1`'s query, receive `y_i`;
(ℓ+1) send `st` (the base coins), receive the verdict bit `b`; (ℓ+2 … ℓ+1+ℓ_W) run `W`'s verifier on
`(st, pp, y[ℓ])`; (ℓ+2+ℓ_W) send `td`. The verdict is `b = 1` and `W` accepts. -/
def c3Verifier (V : Verifier) (F : DMTF G) (lp : ℕ → ℕ → ℕ) (W : Verifier) : Verifier where
  shape l n :=
    let sh := V.shape l n
    let L := lp l n
    let xd : Str := List.replicate n false
    let shW := W.sh l (ndInst V F lp l xd (List.replicate sh.coins false)
      (List.replicate (F.ppLen L) false) (List.replicate sh.rounds (List.replicate (F.ylen L) false)))
    { rounds := sh.rounds + 3 + shW.rounds
      qlen := F.ppLen L + sh.qlen + sh.coins + shW.qlen + F.tdLen L
      alen := F.ylen L + 1 + shW.alen
      coins := sh.coins + F.scoins L + shW.coins }
  vf s :=
    let l := unaryVal (comp s 0)
    let x := comp s 1
    let n := x.length
    let sh := V.shape l n
    let L := lp l n
    let r' := comp s 2
    let i := unaryVal (comp s 3)
    let ans := (untup s).drop 4
    let r := sub r' 0 sh.coins
    let key := F.setup L false (bitsOf _ (sub r' sh.coins (F.scoins L)))
    let ys := (List.range sh.rounds).map fun j => sub (ans.getD (j + 1) []) 0 (F.ylen L)
    let x' := ndInst V F lp l x r (strOf key.1) ys
    let shW := W.sh l x'
    let rW := sub r' (sh.coins + F.scoins L) shW.coins
    let ansW := (List.range shW.rounds).map fun j => sub (ans.getD (sh.rounds + 2 + j) []) 0 shW.alen
    let b := (ans.getD (sh.rounds + 1) []).getD 0 false
    if i = 0 then strOf key.1
    else if i ≤ sh.rounds then V.vf (vIn l x (bitsOf sh.coins r) (i - 1) [])
    else if i = sh.rounds + 1 then r
    else if i < sh.rounds + 2 + shW.rounds then
      W.vf (tup ([unary l, x', rW, unary (i - sh.rounds - 2)] ++ ansW.take (i - sh.rounds - 2)))
    else if i = sh.rounds + 2 + shW.rounds then strOf key.2
    else [b && decide ((W.vf (tup ([unary l, x', rW, unary shW.rounds] ++ ansW))).head? = some true)]

open Classical in
/-- **`Γ_NP`'s quantity**: for the honest execution of an NP argument `Pc` on `x'` with a joint input
`ψ` (witness register ⊗ external register `B`), the trace distance between the averaged joint output
of the witness register, `B` and the verdict, and `|ψ⟩⟨ψ| ⊗ |Accept⟩⟨Accept|`. -/
def npOutErr (Pc : Protocol G) (R : NPRel) (l : ℕ) (x' : Str) {B : Type} [Fintype B] [DecidableEq B]
    (ψ : Bits (R.wlen x'.length) × B → ℂ) : ℝ :=
  traceDist
    (blockBool fun d => (1 / 2 ^ (Pc.V.sh l x').coins : ℝ) • ∑ r, ∑ rec ∈ recSet (Pc.P l x'),
      if Pc.V.verdict l x' r (allAns rec) = d then
        restrictWin (Pc.P l x').mem ((Pc.V.sh l x').inBase + Pc.wOff l x') (R.wlen x'.length)
          (outState Pc.V l x' (Pc.P l x') (Pc.initJoint l x' _ ψ) r rec)
      else 0)
    (blockBool fun d => if d then proj ψ else 0)

/-- `Γ` bounds the NP argument's joint preservation error uniformly over valid witness inputs of
every public instance: `npOutErr ≤ Γ(λ)` (Theorem 10, p. 34). -/
def NPErrBound (Pc : Protocol G) (R : NPRel) (Γ : ℕ → ℝ) : Prop :=
  ∀ l x', x' ∈ R.lang → ∀ (B : Type) [Fintype B] [DecidableEq B]
    (ψ : Bits (R.wlen x'.length) × B → ℂ), IsUnitVec ψ → ValidSupported R x' ψ →
    npOutErr Pc R l x' ψ ≤ Γ l

/-- The input format of a compiled protocol: the compiled honest prover receives the base prover's
initial memory `|w, 0^*⟩` (Definition 12), so its input region is the base memory and the witness
sits where the base prover keeps it. -/
def compiledProtocol (Pb : Protocol G) (V' : Verifier)
    (P' : (l : ℕ) → (x : Str) → Strategy G (V'.sh l x)) : Protocol G where
  V := V'
  P := P'
  inLen l x := (Pb.P l x).mem
  wOff l x := (Pb.V.sh l x).inBase + Pb.wOff l x

end QCatCVQC


