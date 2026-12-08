-- Prove2me | Definitions.hex_95.hex_b9.Def_MayersUSQC_Modified
-- name    : MayersUSQC_Modified
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:21:43.837463+00:00
-- url     : https://prove2.me/theorems/95b913c8-316a-54b7-86ea-e0b1e0e8cd30
-- title:
--   The modified protocol (Eve–Bob), its law, $\Pi_0[E,d'']$, $p(c{:}q)\rho_{c|q}$, and the small sphere properties (Definitions 5, 6)
-- statement:
--   In the **modified protocol** (pp. 376–377) one adversary Eve–Bob receives $H^A=(\mathbb C^2)^{\otimes N}$. $\tilde b$ is announced first; Eve–Bob announces $h$ (hence $\mathcal D$) before $R$ and $a$ are known; the box reveals $R$ (and $b=\tilde b$ flipped outside $R$); Alice announces $a$, $g[R]$, $g[\bar E]$, $F$, $s=F\bullet g[E]$, $K$; Eve–Bob obtains a final outcome $j$. The tape is $\hat c=(\tilde b,a,R,g,\hat K)$ ($\tilde b,a,g$ uniform, $R$ with $p_T$, $K$ uniform), $q=(\mathcal D,h,j)$, $c=(\tilde b,a,R,E,g[\bar E],K,F,s)$. The key is $k=K\bullet g[E]$ of length $m$.
--
--   * An **Eve–Bob attack** is a family of positive operators $E_{(h,j)|c}$ on $H^A$ whose $h$-marginal $\sum_jE_{(h,j)|c}$ equals $E_{h|\tilde b}$ for a POVM $\{E_{h|\tilde b}\}_h$ depending only on $\tilde b$.
--   * `modLaw` is the joint law of $(v,k)$: a run has probability $p(\tilde b,a,R,g)\,2^{-mn_E}\langle\Psi(g,a)|E_{(h,j)|c}|\Psi(g,a)\rangle$.
--   * $\Pi_0[X,d'']$ is the projection on $\operatorname{span}\{\Psi(\alpha,\tilde b)\mid d_X(\alpha,h)\ge d''\}$ (p. 384), extended by the identity outside $X$.
--   * $p(c{:}q)\rho_{c|q}=\sum_{\hat c\mid c(\hat c,q)=c}p(\hat c)|\Psi(\hat c)\rangle\langle\Psi(\hat c)|$, the sum over Alice's strings $g$ with the announced $g[\bar E]$ and $F\bullet g[E]=s$; it equals $p(c{:}q)|\Psi_{\bar E}\rangle\langle\Psi_{\bar E}|\otimes\tilde\rho_s$ (Eqs. (17), (18)).
--   * **Small sphere property** $\mathcal S$ with radius $d''$ and precision $\gamma$ (Definition 6, Eq. (25)): $p(c{:}q)\langle\tilde\phi_{c,q}|\Pi_0[E,d'']\tilde\rho_s\Pi_0[E,d'']|\tilde\phi_{c,q}\rangle\le\gamma\,p(v)$, written $\operatorname{Tr}(E_{q|c}\Pi_0\,p(c{:}q)\rho_{c|q}\,\Pi_0)\le\gamma\,p(v)$.
--   * **Strong small sphere property of a view** (Definition 5, p. 382): $E_{q|c}$ annihilates $\Psi_{\bar E}\otimes|\alpha\rangle$ for every $\alpha$ with $d(\alpha,h[E])\ge d''$.
--
--   **Formalization Note** The paper takes $E_{q|c}=|\phi_{c,q}\rangle\langle\phi_{c,q}|$ of rank one "without loss of generality" (p. 377) and defines $\tilde\phi_{c,q}=\langle\Psi_{\bar E}|\phi_{c,q}\rangle$ (19). Here $E_{q|c}$ is any positive operator, and both sphere properties are stated through $E_{q|c}$; for a rank-one $E_{q|c}$ they are exactly Eq. (25) (by Eq. (22)) and Definition 5 for $\tilde\phi_{c,q}$. $F$ and $m$ are given by the same rule as in the original protocol, applied to $(a,b,R,g[R],\mathcal D,h[R])$.
-- source:
--   arXiv:quant-ph/9802025 (J. ACM 48(3) text), Sections 5.2–5.4.3, pp. 376–384

import Mathlib
import Definitions.hex_b8.hex_48.Def_MayersUSQC_Protocol
import Definitions.hex_83.hex_4e.Def_MayersUSQC_KeyStates

/-!
# The modified protocol and the small sphere properties (Sections 5.2–5.4)

Mayers, *Unconditional Security in Quantum Cryptography*, arXiv:quant-ph/9802025 (J. ACM 48(3)
text), Section 5.2 (the modified protocol, pp. 376–377), Section 5.3 (its model, Eqs. (16)–(24),
pp. 377–379), Definition 5 (p. 381), Corollary 1 (p. 382), Section 5.4.3 and Definition 6
(p. 384).

In the modified protocol one adversary Eve–Bob receives Alice's photons `H^A = (ℂ²)^{⊗N}`. The
string `b̃` is announced first; Eve–Bob measures `H^A` and announces `h` (hence `𝒟`) before `R` and
`a` are known; then the box reveals `R` (and `b`, `b̃` flipped outside `R`), Alice announces `a`,
`g[R]`, `g[Ē]` (`Ē = {1, …, N} − E`), `F`, `s = F • g[E]` and `K`, and Eve–Bob obtains a final
outcome `j`. The tape is `ĉ = (b̃, a, R, g, K̂)`, the quantum outcome `q = (𝒟, h, j)` and the
classical part of the view `c = (b̃, a, R, E, g[Ē], K, F, s)` (p. 377).

Eve–Bob's measurement is a POVM `E_{(h,j)|c}` on `H^A` whose `h`-marginal `Σ_j E_{(h,j)|c}`
depends only on `b̃` and `h` (the constraint that `h` is announced before `R` and `a` are known).
The paper takes `E_{q|c} = |φ_{c,q}⟩⟨φ_{c,q}|` of rank one without loss of generality (p. 377);
this model keeps a general positive operator, and the quantities defined from `φ_{c,q}` are stated
for a general operator so that they reduce to the paper's in the rank-one case.

The code `F` and the planned key length `m` are given by the same kind of rule as in the original
protocol (`CodeRule`), applied to the public data `(a, b, R, g[R], 𝒟, h[R])` with `b` the string
`b̃` flipped outside `R`.
-/

namespace MayersUSQC

open Matrix Finset
open scoped Kronecker ComplexOrder

variable {N : ℕ}

/-- The classical public data of the modified protocol other than the syndrome and `K`: `b̃`, `a`,
`R`, Eve–Bob's outcome `h` (with `𝒟`), and `g[Ē]` (recorded as `g[i]` outside `E`, `⊥` on `E`). -/
structure ModPre (N : ℕ) where
  /-- `b̃`. -/
  bt : Fin N → Bool
  /-- Alice's bases. -/
  a : Fin N → Bool
  /-- The test set `R`. -/
  R : Finset (Fin N)
  /-- Eve–Bob's announced outcome `h ∈ {0,1,⊥}^N`. -/
  h : Outcome N
  /-- `g[Ē]`. -/
  gEbar : Fin N → Option (ZMod 2)

/-- The corresponding public data of the original protocol: `(a, b, R, g[R], 𝒟, h[R])` with
`b = b̃` flipped outside `R` (`R ⊆ Ē`, so `g[R]` is part of `g[Ē]`). -/
def ModPre.toPub (q : ModPre N) : PubPre N :=
  ⟨q.a, flipOutside q.bt q.R, q.R, restrictOutcome q.R q.gEbar, detectedSet q.h,
    restrictOutcome q.R q.h⟩

/-- The public data `ModPre` of a run with tape `(b̃, a, R, g)` and outcome `h`. -/
def modPre (bt a : Fin N → Bool) (R : Finset (Fin N)) (g : Fin N → ZMod 2) (h : Outcome N) :
    ModPre N :=
  ⟨bt, a, R, h, fun i =>
    if i ∈ (pubPre a (flipOutside bt R) R g h).keySet then none else some (g i)⟩

/-- The classical part `c = (b̃, a, R, E, g[Ē], K, F, s)` of Eve–Bob's view, together with `h`;
`E` and `F` are determined by the public data and the code rule. -/
abbrev ModInput (N : ℕ) (rule : CodeRule N) : Type :=
  Σ q : ModPre N, (Fin (rule.r q.toPub) → ZMod 2) × Matrix (Fin (rule.m0 q.toPub)) q.toPub.keySet (ZMod 2)

/-- Eve–Bob's view `v = (c, q)`, `q = (𝒟, h, j)` (p. 377). -/
abbrev ModView (N : ℕ) (rule : CodeRule N) (J : Type) : Type := ModInput N rule × J

/-- The length `m` of the key `k = K • g[E]` of the modified protocol. -/
def modLen (rule : CodeRule N) {J : Type} (v : ModView N rule J) : ℕ := rule.m0 v.1.1.toPub

/-- An attack of Eve–Bob in the modified protocol: a family of positive operators
`E_{(h,j)|c}` on `H^A` (indexed by the classical part `c`, which contains `h`, and the final outcome
`j`) whose `h`-marginal `Σ_j E_{(h,j)|c}` is `E_{h|b̃}` for a POVM `{E_{h|b̃}}_h` that depends only
on `b̃` (p. 377: `h` and `b̃` are announced before `R` and `a` are known). For every tape `ĉ` the
operators `E_{(h,j)|c(ĉ,h)}` then form a POVM with outcomes `(h, j)`. -/
structure EveBobAttack (N : ℕ) (rule : CodeRule N) (J : Type) [Fintype J] where
  /-- `E_{(h,j)|c}`. -/
  M : ModInput N rule → J → Matrix (Fin N → ZMod 2) (Fin N → ZMod 2) ℂ
  /-- The first measurement `E_{h|b̃}`. -/
  Mh : (Fin N → Bool) → Outcome N → Matrix (Fin N → ZMod 2) (Fin N → ZMod 2) ℂ
  Mh_povm : ∀ bt, IsPOVM (Mh bt)
  M_psd : ∀ c j, (M c j).PosSemidef
  marginal : ∀ c, ∑ j, M c j = Mh c.1.bt c.1.h

open Classical in
/-- The joint law `p(k, v)` of Eve–Bob's view `v` and the key `k = K • g[E]` (of the planned length
`m`) in the modified protocol (Eqs. (16), (23)): a run `(b̃, a, R, g, h, K, j)` has probability
`p(b̃, a, R, g) · 2^{−m n_E} · ⟨Ψ(g, a)|E_{(h,j)|c}|Ψ(g, a)⟩`. -/
noncomputable def modLaw (P : Params) (rule : CodeRule N) {J : Type} [Fintype J]
    (A : EveBobAttack N rule J) : KeyView (ModView N rule J) (modLen rule) → ℝ :=
  fun x =>
    ∑ bt : Fin N → Bool, ∑ a : Fin N → Bool, ∑ R : Finset (Fin N), ∑ g : Fin N → ZMod 2,
      ∑ h : Outcome N,
        let q := modPre bt a R g h
        let gE : q.toPub.keySet → ZMod 2 := fun i => g i.1
        let s := rule.F q.toPub *ᵥ gE
        let ψ := bb84 g a
        ∑ K : Matrix (Fin (rule.m0 q.toPub)) q.toPub.keySet (ZMod 2), ∑ j : J,
          let v : ModView N rule J := (⟨q, s, K⟩, j)
          if (⟨v, K *ᵥ gE⟩ : KeyView (ModView N rule J) (modLen rule)) = x then
            tapePrior P.pT R * ((2 : ℝ) ^ (rule.m0 q.toPub * q.toPub.nE))⁻¹ *
              (star ψ ⬝ᵥ (A.M ⟨q, s, K⟩ j *ᵥ ψ)).re
          else 0

/-- `d_X(x, h)`: the Hamming distance between `x` and `h` on the positions `X` (a position of `X`
where `h` is `⊥` counts as a difference; on `E ⊆ 𝒟` there is none). -/
def distOn (X : Finset (Fin N)) (x : Fin N → ZMod 2) (h : Outcome N) : ℕ :=
  (X.filter fun i => h i ≠ some (x i)).card

/-- Section 5.4.3 (p. 384): `Π₀[X, d″]`, the projection on the span of
`{Ψ(α, b̃) | d_X(α, h) ≥ d″}`, as an operator on all of `H^A` (identity on the positions outside
`X`): the sum of `|Ψ(x, b̃)⟩⟨Ψ(x, b̃)|` over the strings `x ∈ {0,1}^N` with `d_X(x, h) ≥ d″`. -/
noncomputable def piZero (X : Finset (Fin N)) (bt : Fin N → Bool) (h : Outcome N) (d : ℤ) :
    Matrix (Fin N → ZMod 2) (Fin N → ZMod 2) ℂ :=
  ∑ x ∈ univ.filter (fun x : Fin N → ZMod 2 => d ≤ (distOn X x h : ℤ)), pureState (bb84 x bt)

open Classical in
/-- Eq. (10) and Section 5.3 (pp. 377–378): `p(c:q) ρ_{c|q} = Σ_{ĉ | c(ĉ,q) = c} p(ĉ) |Ψ(ĉ)⟩⟨Ψ(ĉ)|`
for the view `v`, the sum running over Alice's strings `g` with `g[Ē]` as announced and
`F • g[E] = s` (the tape `(b̃, a, R, K)` is fixed by `c`). It equals
`p(c:q) |Ψ_Ē⟩⟨Ψ_Ē| ⊗ ρ̃_s` (Eqs. (17), (18)). -/
noncomputable def rhoCQMod (P : Params) (rule : CodeRule N) {J : Type} (v : ModView N rule J) :
    Matrix (Fin N → ZMod 2) (Fin N → ZMod 2) ℂ :=
  let q := v.1.1
  let p := q.toPub
  ∑ g ∈ univ.filter (fun g : Fin N → ZMod 2 =>
      (∀ i, i ∉ p.keySet → q.gEbar i = some (g i)) ∧
        rule.F p *ᵥ (fun i : p.keySet => g i.1) = v.1.2.1),
    ((tapePrior P.pT q.R * ((2 : ℝ) ^ (rule.m0 p * p.nE))⁻¹ : ℝ) : ℂ) • pureState (bb84 g q.a)

/-- Definition 6 (p. 384), Eq. (25): the view `v` has the small sphere property `𝒮` with radius
`d″` and precision `γ` if `p(c:q) ⟨φ̃_{c,q}|Π₀[E, d″] ρ̃_s Π₀[E, d″]|φ̃_{c,q}⟩ ≤ γ p(v)`. For a
general operator `E_{q|c}` the left side is `Tr(E_{q|c} Π₀ p(c:q)ρ_{c|q} Π₀)` (Eq. (22)), which is
the paper's expression when `E_{q|c} = |φ_{c,q}⟩⟨φ_{c,q}|`. -/
def SmallSphere (P : Params) (rule : CodeRule N) {J : Type} [Fintype J] (A : EveBobAttack N rule J)
    (γ : ℝ) (d : ℤ) (v : ModView N rule J) : Prop :=
  let q := v.1.1
  let P0 := piZero q.toPub.keySet q.bt q.h d
  (Matrix.trace (A.M v.1 v.2 * P0 * rhoCQMod P rule v * P0)).re ≤ γ * probView (modLaw P rule A) v

/-- Definition 5 (p. 381) for a view (p. 382: "the view `v` has the strong small sphere property
with radius `d″`" if `φ̃_{c,q} = ⟨Ψ_Ē|φ_{c,q}⟩` (Eq. (19)) has it): for every string `x` that agrees
with the announced `g[Ē]` outside `E` and has `d_E(x, h) ≥ d″`, the operator `E_{q|c}` annihilates
`Ψ_Ē ⊗ |x[E]⟩ = Ψ(x, θ)`, `θ` = Alice's bases `a` outside `E` and Bob's bases `b̃` on `E`. For
`E_{q|c} = |φ_{c,q}⟩⟨φ_{c,q}|` this says `⟨φ̃_{c,q}|α⟩ = 0` for every `α` outside the open sphere. -/
def ViewStrongSmallSphere (rule : CodeRule N) {J : Type} [Fintype J] (A : EveBobAttack N rule J)
    (v : ModView N rule J) (d : ℝ) : Prop :=
  let q := v.1.1
  let E := q.toPub.keySet
  ∀ x : Fin N → ZMod 2, (∀ i, i ∉ E → q.gEbar i = some (x i)) → d ≤ (distOn E x q.h : ℝ) →
    A.M v.1 v.2 *ᵥ bb84 x (fun i => if i ∈ E then q.bt i else q.a i) = 0

end MayersUSQC


