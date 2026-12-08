-- Prove2me | Definitions.hex_b8.hex_48.Def_MayersUSQC_Protocol
-- name    : MayersUSQC_Protocol
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:19:57.628247+00:00
-- url     : https://prove2.me/theorems/b848cf3d-4f0d-58c1-bcad-97164d476fc1
-- title:
--   The protocol of Section 4: public data, code rule, validation $\mathcal P$, Eve's attack, Bob's detector and the law of $(v,k)$
-- statement:
--   **Protocol** (Section 4.1). Alice sends $\Psi(g,a)$, $a\in\{+,\times\}^N$, $g\in\{0,1\}^N$ uniform. Bob measures in uniform bases $b$ and gets $h\in\{0,1,\perp\}^N$; $\mathcal D=\{i\mid h[i]\ne\perp\}$. Bob puts each position in $R$ with probability $p_T$. $\Omega=\{i\in\mathcal D\mid a[i]=b[i]\}$, $T=R\cap\Omega$. Bob announces $R,b$; Alice announces $a,g[R]$; Bob announces $h[R]$ ($\mathcal D$ is public); $d_T$ is the number of $i\in T$ with $g[i]\ne h[i]$. $E=\Omega-R$, $n_E=|E|$, $n_\Omega=|\Omega|$. Alice announces $s=F\bullet g[E]$ for an $r\times n_E$ parity check matrix $F$ and the key is $\hat k=K\bullet g[E]$ for a uniformly random $m\times n_E$ binary matrix $K$; $F$ and $m$ are determined from the public data before Step 5 (a `CodeRule`).
--
--   **Validation** (Section 4.2.1). $p_E=1-p_T$, $d_+(y)=\lceil(\delta+y)p_En_\Omega\rceil$; $\mathcal P_T$: $d_T<\delta p_Tn_\Omega$; $\mathcal X'_2$: $H^{-1}(1-(r+m)/n_E-\tau)\,n_E\ge2d_+(\varepsilon)$; $\mathcal X_3$: $n_E\ge n_E^{\min}$, $n_\Omega\ge n_\Omega^{\min}$, $m\le m^{\max}$; $\mathcal P=\mathcal P_T\wedge\mathcal X_1\wedge\mathcal X'_2\wedge\mathcal X_3$. If $\mathcal P$ fails the final key length is $0$ and the key is the null string (Section 2.4).
--
--   **Attack** (Section 5.2). Eve's transmission is an isometry $V:H^A\to H^B\otimes H^E$ (finite-dimensional), Bob's detector a POVM $E^B_{h|b}$ on $H^B$ for each $b$, Eve's final measurement a POVM on $H^E$ chosen in view of all public data $c=(a,b,R,g[R],\mathcal D,h[R],s,K)$; Eve's view is $v=(c,j)$. The probability of a run is $p(a,b,R,g)\,2^{-mn_E}\langle\psi|E^B_{h|b}\otimes E^E_{j|c}|\psi\rangle$, $\psi=V\Psi(g,a)$ (Eqs. (14), (15)). `origLaw … false` is the joint law of $(v,k)$; `origLaw … true` is the intermediary protocol, in which Bob measures in $\tilde b$ ($b$ on $R$, flipped outside $R$, p. 374).
--
--   **Detector assumption** (p. 372, p. 376): $\sum_{h\mid(\mathcal D(h),h[R])=(\mathcal D,h_R)}E^B_{h|b}=\sum_{\text{same }h}E^B_{h|\tilde b}$ for all $b,R,\mathcal D,h_R$.
--
--   **Formalization Note** (1) $\mathcal X'_2$ is read as "$n_E>0$, the argument $1-(r+m)/n_E-\tau$ of $H^{-1}$ lies in $[0,1]$ (its domain; it is $\le1$ since $\tau>0$), and the inequality holds"; it fails when $n_E=0$, where $(r+m)/n_E$ is undefined. (2) $\mathcal X_1$ ($d'\ge d_+(\beta)$, $d'$ the number of errors $F$ corrects) is an arbitrary predicate of the public data; the paper's is one. (3) $F$, $r$ and $m$ are arbitrary functions of the public data before Step 5 (the paper lets them depend on $d_T$). (4) Eve's unitary on $H^A\otimes H^B\otimes H^E$ with her initial ancilla is an isometry from $H^A$ into the systems passed to Bob and kept by Eve (and every isometry arises this way); Eve keeps $H^A$ inside $H^E$. (5) Publicly announced substrings $x[R]$ are recorded as strings equal to $x$ on $R$ and $\perp$ outside $R$. (6) Step 2 says "If Bob detects a photon at position $i$, the associated outcome is denoted $\perp$"; the list that follows defines $\mathcal D=\{i\mid h[i]\ne\perp\}$, which is used. (7) The detector assumption is in its operator form, equivalent (p. 376) to equality of the distributions of $(\mathcal D,h[R])$ for every state of $H^B$. No published definition is reused (see MODERATION_NOTES.md).
-- source:
--   arXiv:quant-ph/9802025 (J. ACM 48(3) text), Sections 4.1–4.2.1, pp. 367–371; Theorem 1, p. 372; Section 5.2, pp. 374–376

import Mathlib
import Definitions.hex_28.hex_f5.Def_MayersUSQC_BB84
import Definitions.hex_88.hex_0f.Def_MayersUSQC_Codes
import Definitions.hex_cb.hex_a5.Def_MayersUSQC_Privacy

/-!
# The protocol of Section 4, its validation constraints, Eve's attack and Bob's detector

Mayers, *Unconditional Security in Quantum Cryptography*, arXiv:quant-ph/9802025 (J. ACM 48(3)
text), Section 4.1 (Steps 1–6, pp. 367–369), Section 4.2 and 4.2.1 (validation constraints,
pp. 369–371), Theorem 1 (p. 372) and Section 5.2 (Eve's attack and view, intermediary protocol,
pp. 374–376).

Conventions.
* Positions are `Fin N`. A basis is a `Bool` (`false` = `+`, `true` = `×`); `a, b : Fin N → Bool`
  are Alice's and Bob's strings of bases, `g : Fin N → ZMod 2` Alice's bits.
* Bob's outcome string `h ∈ {0,1,⊥}^N` is `h : Fin N → Option (ZMod 2)`, `none` = `⊥`;
  `𝒟 = {i | h[i] ≠ ⊥}` is the set of detected positions (p. 368).
* A substring `x[R]` announced publicly is recorded as the string that equals `x` on `R` and `⊥`
  (`none`) outside `R`; together with `R` it carries exactly the information of `x[R]`.
* The parity check matrix `F` (`r × n_E`) and the planned key length `m` used in the validation
  constraints are functions of the public data available before Step 5 (a `CodeRule`): the paper
  lets `r` and `m` depend on `d_T` (pp. 368–369) and determines `F, K` "in view of `n_E`, `r` and
  `m`" (p. 370). The privacy matrix `K` is chosen uniformly among the `m × n_E` binary matrices
  (p. 370), independently of everything else.
* Eve's attack (p. 374–375): she receives Alice's photons `H^A = (ℂ²)^{⊗N}`, applies a unitary
  together with her ancilla and passes Bob a system `H^B`, keeping `H^E` (and `H^A`). This is an
  isometry `V : H^A → H^B ⊗ H^E'` with `E'` finite (every such `V` comes from a unitary and a fixed
  ancilla state and conversely). At the end she measures her system with a POVM chosen in view of
  every public announcement.
* Bob's detector (p. 375): for each string of bases `b` a POVM `E^B_{h|b}` on `H^B` with outcomes
  `h ∈ {0,1,⊥}^N` (honest but possibly defective). The only assumption (p. 372) is that the
  distribution of `(𝒟, h[R])` does not depend on whether `b` or `b̃` is used (`DetectorAssumption`).
-/

namespace MayersUSQC

open Matrix Finset
open scoped Kronecker ComplexOrder

/-- Bob's outcome string `h ∈ {0, 1, ⊥}^N` (`none` = `⊥`). -/
abbrev Outcome (N : ℕ) : Type := Fin N → Option (ZMod 2)

variable {N : ℕ}

/-- p. 374: `b̃[i] = b[i]` if `i ∈ R` and the opposite basis if `i ∉ R`. -/
def flipOutside (b : Fin N → Bool) (R : Finset (Fin N)) : Fin N → Bool :=
  fun i => if i ∈ R then b i else !b i

/-- p. 368: `𝒟`, the set of detected positions `{i | h[i] ≠ ⊥}`. -/
def detectedSet (h : Outcome N) : Finset (Fin N) := univ.filter fun i => h i ≠ none

/-- The public record of `x[R]`: `x[i]` on `R`, `⊥` outside `R`. -/
def maskOn (R : Finset (Fin N)) (x : Fin N → ZMod 2) : Fin N → Option (ZMod 2) :=
  fun i => if i ∈ R then some (x i) else none

/-- The public record of `h[R]`: `h[i]` on `R`, `⊥` outside `R`. -/
def restrictOutcome (R : Finset (Fin N)) (h : Fin N → Option (ZMod 2)) : Fin N → Option (ZMod 2) :=
  fun i => if i ∈ R then h i else none

/-- The public data available before Step 5 (Step 4, p. 368, and Eve's view, p. 375): the bases
`a` and `b`, the set `R`, the strings `g[R]` and `h[R]`, and the set `𝒟` of detected positions. -/
structure PubPre (N : ℕ) where
  /-- Alice's string of bases. -/
  a : Fin N → Bool
  /-- Bob's (announced) string of bases. -/
  b : Fin N → Bool
  /-- The set `R` of positions picked for the test. -/
  R : Finset (Fin N)
  /-- `g[R]`. -/
  gR : Fin N → Option (ZMod 2)
  /-- `𝒟`. -/
  D : Finset (Fin N)
  /-- `h[R]`. -/
  hR : Fin N → Option (ZMod 2)

namespace PubPre

variable (p : PubPre N)

/-- p. 368: `Ω = {i ∈ 𝒟 | a[i] = b[i]}`. -/
def omega : Finset (Fin N) := p.D.filter fun i => p.a i = p.b i

/-- p. 368: the tested positions `T = R ∩ Ω`. -/
def testSet : Finset (Fin N) := p.R ∩ p.omega

/-- Step 5 (p. 368): the key positions `E = Ω − R`. -/
def keySet : Finset (Fin N) := p.omega \ p.R

/-- `n_Ω = |Ω|`. -/
def nOmega : ℕ := p.omega.card

/-- `n_E = |E|`. -/
def nE : ℕ := p.keySet.card

/-- Step 4 (p. 368): `d_T = d_T(g, h)`, the Hamming distance between `g` and `h` on `T`. -/
def dT : ℕ := (p.testSet.filter fun i => p.gR i ≠ p.hR i).card

end PubPre

/-- The public data before Step 5 of a run with bases `a, b`, test set `R`, Alice's bits `g` and
Bob's outcomes `h`. -/
def pubPre (a b : Fin N → Bool) (R : Finset (Fin N)) (g : Fin N → ZMod 2) (h : Outcome N) :
    PubPre N :=
  ⟨a, b, R, maskOn R g, detectedSet h, restrictOutcome R h⟩

/-- The rule that fixes the error-correcting code and the planned key length from the public data
before Step 5: the number `r` of redundant bits, the `r × n_E` parity check matrix `F` (columns
indexed by the key positions `E`) and the planned key length `m`. -/
structure CodeRule (N : ℕ) where
  /-- `r`. -/
  r : PubPre N → ℕ
  /-- The parity check matrix `F`. -/
  F : (p : PubPre N) → Matrix (Fin (r p)) p.keySet (ZMod 2)
  /-- The planned key length `m` (the length of `K • g[E]`). -/
  m0 : PubPre N → ℕ

/-- The parameters of the protocol: the tolerated error rate `δ`, the test probability `p_T`, the
parameters `ε, τ` of `𝒳′₂` and the bounds `n_E^min, n_Ω^min, m^max` of `𝒳₃`. -/
structure Params where
  δ : ℝ
  pT : ℝ
  ε : ℝ
  τ : ℝ
  nEmin : ℕ
  nOmin : ℕ
  mmax : ℕ

/-- `p_E = 1 − p_T` (p. 370). -/
def Params.pE (P : Params) : ℝ := 1 - P.pT

/-- `𝒫_T` (pp. 369, 371): `d_T < δ p_T n_Ω`. -/
def PT (P : Params) (p : PubPre N) : Prop := (p.dT : ℝ) < P.δ * P.pT * p.nOmega

/-- Eq. (13) (p. 370): `d_+(y) = ⌈(δ + y) p_E n_Ω⌉`. -/
noncomputable def dPlus (P : Params) (y : ℝ) (p : PubPre N) : ℤ :=
  ⌈(P.δ + y) * P.pE * p.nOmega⌉

/-- The argument `1 − (r + m)/n_E − τ` of `H^{−1}` in `𝒳′₂`. -/
noncomputable def x2Arg (P : Params) (rule : CodeRule N) (p : PubPre N) : ℝ :=
  1 - ((rule.r p : ℝ) + rule.m0 p) / p.nE - P.τ

/-- `𝒳′₂` (pp. 370–371): `H^{−1}(1 − (r + m)/n_E − τ) n_E ≥ 2 d_+(ε)`. The constraint is read as
"`n_E > 0`, the argument of `H^{−1}` lies in `[0, 1]` (the domain of `H^{−1}`; it is `≤ 1`
automatically since `τ > 0`) and the inequality holds". -/
def X2' (P : Params) (rule : CodeRule N) (p : PubPre N) : Prop :=
  0 < p.nE ∧ 0 ≤ x2Arg P rule p ∧
    2 * (dPlus P P.ε p : ℝ) ≤ H2inv (x2Arg P rule p) * p.nE

/-- `𝒳₃` (p. 371): `n_E ≥ n_E^min`, `n_Ω ≥ n_Ω^min` and `m ≤ m^max`. -/
def X3 (P : Params) (rule : CodeRule N) (p : PubPre N) : Prop :=
  P.nEmin ≤ p.nE ∧ P.nOmin ≤ p.nOmega ∧ rule.m0 p ≤ P.mmax

/-- Section 4.2.1 (p. 370): the overall validation constraint `𝒫 = 𝒫_T ∧ 𝒳₁ ∧ 𝒳′₂ ∧ 𝒳₃`, with
`𝒳₁` any predicate of the public data (the paper's `d′ ≥ d_+(β)`, with `d′` the number of errors
the code `F` corrects, is one). -/
def Valid (P : Params) (rule : CodeRule N) (X1 : PubPre N → Prop) (p : PubPre N) : Prop :=
  PT P p ∧ X1 p ∧ X2' P rule p ∧ X3 P rule p

/-- The data announced up to the end of the protocol: the public data before Step 5, the syndrome
`s = F • g[E]` and the privacy matrix `K`. Eve's final measurement is chosen in view of it. -/
abbrev EveInput (N : ℕ) (rule : CodeRule N) : Type :=
  Σ p : PubPre N, (Fin (rule.r p) → ZMod 2) × Matrix (Fin (rule.m0 p)) p.keySet (ZMod 2)

/-- Eve's view `v = (c, q)` (p. 375): `c = (a, b, R, g[R], s, K)`, `q = (𝒟, h[R], j)`, with `j` the
outcome of Eve's final measurement. The validation result and the key length are functions of it. -/
abbrev OrigView (N : ℕ) (rule : CodeRule N) (J : Type) : Type := EveInput N rule × J

open Classical in
/-- Section 2.4 (p. 354): the final key length, `m` if the validation test `𝒫` succeeds and `0`
otherwise. -/
noncomputable def finalLen (P : Params) (rule : CodeRule N) (X1 : PubPre N → Prop) {J : Type}
    (v : OrigView N rule J) : ℕ :=
  if Valid P rule X1 v.1.1 then rule.m0 v.1.1 else 0

open Classical in
/-- Step 6 and Section 2.4: the final key, `k̂ = K • g[E]` if the test succeeds and the null string
otherwise. -/
noncomputable def finalKey (P : Params) (rule : CodeRule N) (X1 : PubPre N → Prop) {J : Type}
    (v : OrigView N rule J) (k : Fin (rule.m0 v.1.1) → ZMod 2) : Bits (finalLen P rule X1 v) :=
  fun i => if hv : Valid P rule X1 v.1.1 then
      k ⟨i.1, by have hi := i.2; simp only [finalLen, if_pos hv] at hi; exact hi⟩
    else 0

/-- The prior probability of the classical random choices `(a, b, g, R)` (or `(b̃, a, g, R)`):
`a, b, g` uniform on `{+,×}^N`, `{+,×}^N`, `{0,1}^N`, and each position in `R` independently with
probability `p_T` (Steps 1–3, pp. 367–368). -/
noncomputable def tapePrior (pT : ℝ) (R : Finset (Fin N)) : ℝ :=
  (1 / 2 : ℝ) ^ N * (1 / 2 : ℝ) ^ N * (1 / 2 : ℝ) ^ N * pT ^ R.card * (1 - pT) ^ (N - R.card)

/-- Eve's strategy (Section 5.2): the isometry `V : H^A → H^B ⊗ H^E` of the quantum transmission
(Alice's photons in, Bob's system `H^B` and Eve's system `H^E` out; `H^A` is `(ℂ²)^{⊗N}` with basis
`{0,1}^N`) and Eve's final POVM `E^E_{j|c,𝒟,h[R]}` on `H^E`, chosen in view of all public data. -/
structure EveStrategy (N : ℕ) (rule : CodeRule N) (bS e J : Type) [Fintype bS] [DecidableEq bS]
    [Fintype e] [DecidableEq e] [Fintype J] where
  /-- The transmission isometry. -/
  V : Matrix (bS × e) (Fin N → ZMod 2) ℂ
  isometry : Vᴴ * V = 1
  /-- Eve's final POVM, for each value of the public data. -/
  meas : EveInput N rule → J → Matrix e e ℂ
  meas_povm : ∀ c, IsPOVM (meas c)

/-- Bob's detector (p. 375): for every string of bases `b`, a POVM `E^B_{h|b}` on `H^B` with
outcomes `h ∈ {0,1,⊥}^N`. -/
def IsBobDetector {bS : Type} [Fintype bS] [DecidableEq bS]
    (B : (Fin N → Bool) → Outcome N → Matrix bS bS ℂ) : Prop :=
  ∀ b, IsPOVM (B b)

/-- The detector assumption (p. 372; p. 376): for every state of `H^B` the distribution of
`(𝒟, h[R])` is the same whether Bob measures in the bases `b` or `b̃`. Equivalently (p. 376,
"a fact of linear algebra") the POVM elements `E^B_{𝒟,h[R]|b} = Σ_{h[𝒟−R]} E^B_{𝒟,h|b}` coincide
for `b` and `b̃`, for every `R`. -/
def DetectorAssumption {bS : Type} [Fintype bS] [DecidableEq bS]
    (B : (Fin N → Bool) → Outcome N → Matrix bS bS ℂ) : Prop :=
  ∀ (b : Fin N → Bool) (R D : Finset (Fin N)) (hR : Fin N → Option (ZMod 2)),
    ∑ h ∈ univ.filter (fun h : Outcome N => detectedSet h = D ∧ restrictOutcome R h = hR), B b h =
      ∑ h ∈ univ.filter (fun h : Outcome N => detectedSet h = D ∧ restrictOutcome R h = hR),
        B (flipOutside b R) h

open Classical in
/-- The joint law `p(k, v)` of Eve's view `v` and Alice's final key `k` (Sections 2.4, 4.1, 5.2)
for Eve's strategy `S` and Bob's detector `B`. With `bobFlip = false` this is the protocol of
Section 4; with `bobFlip = true` it is the intermediary protocol of Section 5.2 (p. 374), in which
Bob measures in the bases `b̃` (flipped outside `R`) while `b` is still announced and `E`, `T` and
the key are defined from `b`.

The probability of a run `(a, b, R, g, h, K, j)` is
`p(a, b, R, g) · 2^{−m n_E} · ⟨ψ|E^B_{h|b} ⊗ E^E_{j|c}|ψ⟩` with `ψ = V Ψ(g, a)` (Eqs. (8), (14),
(15)). -/
noncomputable def origLaw (P : Params) (rule : CodeRule N) (X1 : PubPre N → Prop)
    {bS e J : Type} [Fintype bS] [DecidableEq bS] [Fintype e] [DecidableEq e] [Fintype J]
    (B : (Fin N → Bool) → Outcome N → Matrix bS bS ℂ) (S : EveStrategy N rule bS e J)
    (bobFlip : Bool) : KeyView (OrigView N rule J) (finalLen P rule X1) → ℝ :=
  fun x =>
    ∑ a : Fin N → Bool, ∑ b : Fin N → Bool, ∑ R : Finset (Fin N), ∑ g : Fin N → ZMod 2,
      ∑ h : Outcome N,
        let p := pubPre a b R g h
        let gE : p.keySet → ZMod 2 := fun i => g i.1
        let s := rule.F p *ᵥ gE
        let ψ := S.V *ᵥ bb84 g a
        let bB := if bobFlip then flipOutside b R else b
        ∑ K : Matrix (Fin (rule.m0 p)) p.keySet (ZMod 2), ∑ j : J,
          let v : OrigView N rule J := (⟨p, s, K⟩, j)
          if (⟨v, finalKey P rule X1 v (K *ᵥ gE)⟩ : KeyView (OrigView N rule J)
              (finalLen P rule X1)) = x then
            tapePrior P.pT R * ((2 : ℝ) ^ (rule.m0 p * p.nE))⁻¹ *
              (star ψ ⬝ᵥ ((B bB h ⊗ₖ S.meas ⟨p, s, K⟩ j) *ᵥ ψ)).re
          else 0

end MayersUSQC


