-- Prove2me | Definitions.hex_6c.hex_5f.Def_QAdviceGoodCodes_Fourier
-- name    : QAdviceGoodCodes_Fourier
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T04:58:40.161484+00:00
-- url     : https://prove2.me/theorems/6c5fdeaa-8a00-5e53-a338-e281d7df2362
-- title:
--   Fourier analysis over $\Sigma^n$, $V$, $W^{H,b}$, $R_{C,H}$, $\mathrm{Bias}_{n,p,\Sigma}$, $\mathcal D_{p,b}$, $(p,\mu,S)$-goodness, and the Yamakawa-Zhandry final state
-- statement:
--   Let $\mathbb F$ be a finite field of characteristic $r$, $\Sigma=\mathbb F^s$.
--
--   - **Trace and character** (Definitions 5.3-5.4): $\mathrm{Tr}:\mathbb F\to\mathbb F_r$ the field trace and $\omega_r^{\mathrm{Tr}(x)}$, $\omega_r=e^{2\pi i/r}$.
--   - **Fourier transform** (Definition 5.5): $\hat f(z)=|\Sigma|^{-n/2}\sum_{x\in\Sigma^n}f(x)\omega_r^{\mathrm{Tr}(x\cdot z)}$, $x\cdot z=\sum_i\sum_jx_{ij}z_{ij}$; its inverse $f(x)=|\Sigma|^{-n/2}\sum_z\hat f(z)\omega_r^{-\mathrm{Tr}(x\cdot z)}$; the one-symbol transform ($n=1$); convolution $(f\star g)(x)=\sum_yf(y)g(x-y)$.
--   - **$V,W$** (Section 5.2): $V(u)=1/\sqrt{|C|}$ on $C$, else $0$; $T_i^{H_i,b}=\{e\in\Sigma:H_i(e)=b\}$; $W_i^{H_i,b_i}(e)=1/\sqrt{|T_i^{H_i,b_i}|}$ on $T_i^{H_i,b_i}$, else $0$; $W^{H,b}(e)=\prod_iW_i^{H_i,b_i}(e_i)$.
--   - **Code intersection relation** (Definition 5.1): $R_{C,H}=\{(x,v):v\in C,\ H(i,v_i)=x_i\ \forall i\}$.
--   - **Decoding sets** (p. 16): $\mathcal G=\{e:\mathrm{Dec}(u+e)=u\ \forall u\in C^\perp\}$, $\mathcal B=\Sigma^n\setminus\mathcal G$, and $B$ the inverse Fourier transform of $\mathbb 1_{\mathcal B}$.
--   - **Biased distributions** (Definition 5.12): $\mathrm{Bias}_{p,\Sigma}(F)=p^{|F^{-1}(1)|}(1-p)^{|F^{-1}(0)|}$, $\mathrm{Bias}_{n,p,\Sigma}(G)=\prod_i\mathrm{Bias}_{p,\Sigma}(G_i)$, with expectations and probabilities as finite weighted sums.
--   - **Error distributions and goodness** (Definitions 5.15-5.16): $\mathcal D_{p,b}$ gives $0$ probability $1-p$ ($b=0$) or $p$ ($b=1$), the rest uniform on $\Sigma\setminus\{0\}$; $\mathcal D_{p,b}=\prod_i\mathcal D_{p,b_i}$; $(C,\mathrm{Dec})$ is $(p,\mu,S)$-good if $\Pr_{e\leftarrow\mathcal D_{p,b}}[e\in\mathcal B]\le\mu(\lambda)$ for all $\lambda\in\mathbb N$, $b\in S$.
--   - **Lemma 5.10 quantities** (p. 14): $\varepsilon$-term $\sum_{(u,e)\in BAD}|\hat V(u)\hat W(e)|^2$, $\delta$-term $\sum_z|\sum_{(u,e)\in BAD,u+e=z}\hat V(u)\hat W(e)|^2$; the final state of $(\mathrm{QFT}^{-1,\otimes n}_\Sigma\otimes\mathrm{id})U_FU_{\mathrm{add}}(\mathrm{QFT}^{\otimes n}_\Sigma\otimes\mathrm{QFT}^{\otimes n}_\Sigma)|\varphi\rangle|\psi\rangle$ with $|\varphi\rangle=\sum W(e)|e\rangle$, $|\psi\rangle=\sum V(u)|u\rangle$, $U_{\mathrm{add}}|e,u\rangle=|u+e,u\rangle$, $U_F|w,u\rangle=|w,u-F(w)\rangle$; the probability of a first-register outcome with property $\mathcal P$; the target $|\Sigma|^{n/2}\sum_zV(z)W(z)|z\rangle|0\rangle$ and its normalized outcome probability.
--
--   **Formalization Note** $H:[n]\times\Sigma\to\{0,1\}$ is written curried ($H_i=H(i,\cdot)$). The trace is Mathlib's `Algebra.trace` of $\mathbb F$ over $\mathbb F_r=$ `ZMod r`, which is $\sum_{i<m}x^{r^i}$. $|\Sigma|^{n/2}=\sqrt{|\Sigma^n|}$.
-- source:
--   arXiv:2602.09385v2, Definitions 5.1, 5.3-5.5, 5.12, 5.15-5.16, pp. 13-16; Section 5.2, pp. 15-16; Lemma 5.10 and Corollary 5.11, p. 14

import Mathlib
import Definitions.hex_96.hex_1f.Def_QAdviceGoodCodes_Codes

set_option autoImplicit false

open scoped ComplexConjugate

/-!
Fourier analysis over `Σ^n`, `Σ = F^s`, and the objects of Section 5 (arXiv:2602.09385v2):
the code intersection relation `R_{C,H}` (Definition 5.1, p. 13), the field trace and the
character `ω_r^{Tr(·)}` (Definitions 5.3–5.4, p. 13), the Fourier transform `f̂` and convolution
`f ⋆ g` (Definition 5.5, p. 13), the functions `V`, `W_i^{H_i,b_i}`, `W^{H,b}` (§5.2, p. 15), the
`p`-biased distributions `Bias_{p,Σ}`, `Bias_{n,p,Σ}` (Definition 5.12, p. 15), the sets `𝒢`, `ℬ`
and the function `B` (p. 16), the error distributions `𝒟_{p,b}` and `(p, μ, S)`-goodness
(Definitions 5.15–5.16, p. 16), the two error terms of Lemma 5.10 and the final state of the
Yamakawa–Zhandry circuit `(QFT^{−1,⊗n}_Σ ⊗ id) · U_F · U_add · (QFT^{⊗n}_Σ ⊗ QFT^{⊗n}_Σ)` (p. 14;
Figure 1, p. 18).
-/

namespace QAdviceGoodCodes

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- The **field trace** `Tr : F → F_r`, `Tr(x) = ∑_{i<m} x^{r^i}` for `|F| = q = r^m`, `r` the
characteristic (Definition 5.3, p. 13), written as the trace of the `F_r`-algebra `F`, with
`F_r = ZMod r`. -/
noncomputable def ftr (x : F) : ZMod (ringChar F) := by
  letI : Algebra (ZMod (ringChar F)) F := ZMod.algebra F (ringChar F)
  exact Algebra.trace (ZMod (ringChar F)) F x

/-- The character `ω_r^{Tr(x)}`, `ω_r = e^{2πi/r}` (Definitions 5.3–5.4, p. 13). -/
noncomputable def chr (x : F) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((ftr x).val : ℂ) / (ringChar F : ℂ))

/-- The dot product `σ · τ = ∑_j σ_j τ_j ∈ F` of two symbols of `Σ = F^s`. -/
def sdot {s : ℕ} (σ τ : Fin s → F) : F := ∑ j, σ j * τ j

/-- The **Fourier transform** over `Σ^n` (Definition 5.5, p. 13):
`f̂(z) = |Σ|^{−n/2} ∑_{x ∈ Σ^n} f(x) ω_r^{Tr(x · z)}`, with `x · z = ∑_i ∑_j x_{ij} z_{ij}` and
`|Σ|^{n/2} = √|Σ^n|`. Then `QFT^{⊗n}_Σ ∑_x f(x)|x⟩ = ∑_z f̂(z)|z⟩`. -/
noncomputable def fourier {n s : ℕ} (f : Word (Fin n) s F → ℂ) (z : Word (Fin n) s F) : ℂ :=
  ((Real.sqrt (Fintype.card (Word (Fin n) s F)) : ℝ) : ℂ)⁻¹ * ∑ x, f x * chr (wdot x z)

/-- The inverse Fourier transform over `Σ^n`:
`f(x) = |Σ|^{−n/2} ∑_z g(z) ω_r^{−Tr(x · z)}`, so that `fourier (invFourier g) = g`. -/
noncomputable def invFourier {n s : ℕ} (g : Word (Fin n) s F → ℂ) (x : Word (Fin n) s F) : ℂ :=
  ((Real.sqrt (Fintype.card (Word (Fin n) s F)) : ℝ) : ℂ)⁻¹ * ∑ z, g z * chr (-(wdot x z))

/-- The one-symbol Fourier transform over `Σ = F^s`:
`f̂(σ) = |Σ|^{−1/2} ∑_{e ∈ Σ} f(e) ω_r^{Tr(σ · e)}` (Definition 5.5 with `n = 1`, used for
`Ŵ_i^{H_i,b_i}` in Claim 5.14). -/
noncomputable def fourierSym {s : ℕ} (f : (Fin s → F) → ℂ) (σ : Fin s → F) : ℂ :=
  ((Real.sqrt (Fintype.card (Fin s → F)) : ℝ) : ℂ)⁻¹ * ∑ e, f e * chr (sdot σ e)

/-- The (unnormalized) **convolution** `(f ⋆ g)(x) = ∑_y f(y) g(x − y)` (Definition 5.5). -/
noncomputable def conv {n s : ℕ} (f g : Word (Fin n) s F → ℂ) (x : Word (Fin n) s F) : ℂ :=
  ∑ y, f y * g (x - y)

/-- The normalized indicator `V(u) = 1/√|C|` if `u ∈ C`, `0` otherwise (§5.2, p. 15; the function
of Lemma 5.7). -/
noncomputable def codeInd {n s : ℕ} (C : Set (Word (Fin n) s F)) (u : Word (Fin n) s F) : ℂ := by
  classical exact if u ∈ C then ((Real.sqrt (C.ncard : ℝ) : ℝ) : ℂ)⁻¹ else 0

/-- The preimage `T_i^{H_i,b} = {e ∈ Σ : H_i(e) = b}` of `b` under `H_i : Σ → {0,1}` (§5.2, p. 15;
the set `S_{i,b}` of Definition 5.21). -/
def preimg {s : ℕ} (Hi : (Fin s → F) → Bool) (b : Bool) : Finset (Fin s → F) :=
  Finset.univ.filter fun e => Hi e = b

/-- `W_i^{H_i,b_i}(e) = 1/√|T_i^{H_i,b_i}|` if `e ∈ T_i^{H_i,b_i}`, `0` otherwise (§5.2, p. 15). -/
noncomputable def Wi {s : ℕ} (Hi : (Fin s → F) → Bool) (b : Bool) (e : Fin s → F) : ℂ :=
  if Hi e = b then ((Real.sqrt ((preimg Hi b).card : ℝ) : ℝ) : ℂ)⁻¹ else 0

/-- `W^{H,b}(e_1, …, e_n) = ∏_i W_i^{H_i,b_i}(e_i)` (§5.2, p. 15), for `H : [n] × Σ → {0,1}`
written curried, `H i = H(i, ·) = H_i`. -/
noncomputable def WHb {n s : ℕ} (H : Fin n → (Fin s → F) → Bool) (b : Fin n → Bool)
    (e : Word (Fin n) s F) : ℂ :=
  ∏ i, Wi (H i) (b i) (e i)

/-- The **code intersection relation** `R_{C,H} = {(x, v) ∈ {0,1}^n × Σ^n : v ∈ C,
H(i, v_i) = x_i ∀ i}` (Definition 5.1, p. 13), for `H : [n] × Σ → {0,1}` written curried. -/
def codeRel {ι : Type} {s : ℕ} {A : Type} (C : Set (ι → Fin s → A)) (H : ι → (Fin s → A) → Bool) :
    Set ((ι → Bool) × (ι → Fin s → A)) :=
  {xv | xv.2 ∈ C ∧ ∀ i, H i (xv.2 i) = xv.1 i}

/-- `𝒢 = {e ∈ Σ^n : Dec(u + e) = u for all u ∈ C^⊥}` (p. 16). -/
def goodSet {n s : ℕ} (C : Set (Word (Fin n) s F)) (Dec : Word (Fin n) s F → Word (Fin n) s F) :
    Set (Word (Fin n) s F) :=
  {e | ∀ u ∈ dual C, Dec (u + e) = u}

/-- `ℬ = Σ^n ∖ 𝒢` (p. 16). -/
def badSet {n s : ℕ} (C : Set (Word (Fin n) s F)) (Dec : Word (Fin n) s F → Word (Fin n) s F) :
    Set (Word (Fin n) s F) :=
  (goodSet C Dec)ᶜ

/-- `B : Σ^n → ℂ`, the inverse Fourier transform of the indicator `B̂(e) = 𝟙_{e ∈ ℬ}` (p. 16). -/
noncomputable def Bfun {n s : ℕ} (C : Set (Word (Fin n) s F))
    (Dec : Word (Fin n) s F → Word (Fin n) s F) : Word (Fin n) s F → ℂ := by
  classical exact invFourier fun e => if e ∈ badSet C Dec then 1 else 0

/-- The probability `Bias_{p,Σ}(G) = p^{|G^{-1}(1)|} (1 − p)^{|G^{-1}(0)|}` of `G : Σ → {0,1}`
(Definition 5.12, p. 15), for any finite set `Σ`. -/
noncomputable def biasW {Sg : Type} [Fintype Sg] (p : ℝ) (G : Sg → Bool) : ℝ :=
  ∏ a, if G a then p else 1 - p

/-- `E_{G ← Bias_{p,Σ}}[g(G)]`. -/
noncomputable def biasExp1 {Sg : Type} [Fintype Sg] [DecidableEq Sg] (p : ℝ) (g : (Sg → Bool) → ℝ) :
    ℝ :=
  ∑ G, biasW p G * g G

/-- The probability `Bias_{n,p,Σ}(G) = ∏_i Bias_{p,Σ}(G_i)` of `G : [n] × Σ → {0,1}` (written
curried, `G i = G_i`) (Definition 5.12, p. 15). -/
noncomputable def biasN {ι Sg : Type} [Fintype ι] [Fintype Sg] (p : ℝ) (G : ι → Sg → Bool) : ℝ :=
  ∏ i, biasW p (G i)

/-- `E_{G ← Bias_{n,p,Σ}}[g(G)]`. -/
noncomputable def biasExp {ι Sg : Type} [Fintype ι] [DecidableEq ι] [Fintype Sg] [DecidableEq Sg]
    (p : ℝ) (g : (ι → Sg → Bool) → ℝ) : ℝ :=
  ∑ G, biasN p G * g G

/-- `Pr_{G ← Bias_{n,p,Σ}}[P(G)]`. -/
noncomputable def biasPr {ι Sg : Type} [Fintype ι] [DecidableEq ι] [Fintype Sg] [DecidableEq Sg]
    (p : ℝ) (P : (ι → Sg → Bool) → Prop) : ℝ := by
  classical exact biasExp p fun G => if P G then 1 else 0

/-- The density of `𝒟_{p,b}` on `Σ` (Definition 5.15, p. 16): `0` has probability `1 − p` if
`b = 0` and `p` if `b = 1`; the remaining mass is uniform on `Σ ∖ {0}`. -/
noncomputable def errDens {s : ℕ} (p : ℝ) (b : Bool) (σ : Fin s → F) : ℝ :=
  if σ = 0 then (if b then p else 1 - p)
  else (if b then 1 - p else p) / ((Fintype.card (Fin s → F) : ℝ) - 1)

/-- `Pr_{e ← 𝒟_{p,b}}[e ∈ A]` for the product distribution `𝒟_{p,b} = ∏_i 𝒟_{p,b_i}` on `Σ^n`
(Definition 5.15, p. 16). -/
noncomputable def errPr {n s : ℕ} (p : ℝ) (b : Fin n → Bool) (A : Set (Word (Fin n) s F)) : ℝ := by
  classical exact ∑ e, if e ∈ A then ∏ i, errDens p (b i) (e i) else 0

/-- `(C, Dec_{C^⊥})` is **`(p, μ, S)`-good** (Definition 5.16, p. 16): for all `λ ∈ ℕ` and
`b ∈ S`, `Pr_{e ← 𝒟_{p,b}}[e ∈ ℬ] ≤ μ(λ)`. -/
def IsGood {n s : ℕ} (C : Set (Word (Fin n) s F)) (Dec : Word (Fin n) s F → Word (Fin n) s F)
    (p : ℝ) (μ : ℕ → ℝ) (S : Set (Fin n → Bool)) : Prop :=
  ∀ lam : ℕ, ∀ b ∈ S, errPr p b (badSet C Dec) ≤ μ lam

/-- The first error term of Lemma 5.10 (p. 14): `∑_{(u,e) ∈ BAD} |V̂(u) Ŵ(e)|²`. -/
noncomputable def errEps {n s : ℕ} (V W : Word (Fin n) s F → ℂ)
    (BAD : Set (Word (Fin n) s F × Word (Fin n) s F)) : ℝ := by
  classical exact ∑ u, ∑ e, if (u, e) ∈ BAD then ‖fourier V u * fourier W e‖ ^ 2 else 0

/-- The second error term of Lemma 5.10 (p. 14):
`∑_z |∑_{(u,e) ∈ BAD : u + e = z} V̂(u) Ŵ(e)|²`. -/
noncomputable def errDelta {n s : ℕ} (V W : Word (Fin n) s F → ℂ)
    (BAD : Set (Word (Fin n) s F × Word (Fin n) s F)) : ℝ := by
  classical exact ∑ z, ‖∑ u, ∑ e, if (u, e) ∈ BAD ∧ u + e = z then fourier V u * fourier W e
    else 0‖ ^ 2

/-- The amplitudes of the final state
`(QFT^{−1,⊗n}_Σ ⊗ id) · U_F · U_add · (QFT^{⊗n}_Σ ⊗ QFT^{⊗n}_Σ) |φ⟩|ψ⟩` of Lemma 5.10 (p. 14),
for `|φ⟩ = ∑_e W(e)|e⟩` (first register), `|ψ⟩ = ∑_u V(u)|u⟩` (second register),
`U_add |e, u⟩ = |u + e, u⟩` and `U_F |w, u⟩ = |w, u − F(w)⟩`: the amplitude of `|v, y⟩` is
`|Σ|^{−n/2} ∑_w Ŵ(w − y − F(w)) V̂(y + F(w)) ω_r^{−Tr(v · w)}`. This is also the state of
steps 2–5 of Figure 1 (p. 18) with registers A (first) and B (second). -/
noncomputable def yzOut {n s : ℕ} (V W : Word (Fin n) s F → ℂ)
    (Fd : Word (Fin n) s F → Word (Fin n) s F) (vy : Word (Fin n) s F × Word (Fin n) s F) : ℂ :=
  ((Real.sqrt (Fintype.card (Word (Fin n) s F)) : ℝ) : ℂ)⁻¹ *
    ∑ w, fourier W (w - (vy.2 + Fd w)) * fourier V (vy.2 + Fd w) * chr (-(wdot vy.1 w))

/-- The probability that measuring the final state `yzOut V W F` in the standard basis gives a
first-register outcome `z` with `𝒫(z)` (Corollary 5.11, p. 14). -/
noncomputable def yzProb {n s : ℕ} (V W : Word (Fin n) s F → ℂ)
    (Fd : Word (Fin n) s F → Word (Fin n) s F) (P : Word (Fin n) s F → Prop) : ℝ := by
  classical exact ∑ v, ∑ y, if P v then ‖yzOut V W Fd (v, y)‖ ^ 2 else 0

/-- The amplitudes `|Σ|^{n/2} V(z) W(z)` of the target vector `|Σ|^{n/2} ∑_z (V(z)·W(z))|z⟩|0⟩`
of Lemma 5.10 (the second register is `|0⟩`). -/
noncomputable def tgt {n s : ℕ} (V W : Word (Fin n) s F → ℂ) (z : Word (Fin n) s F) : ℂ :=
  ((Real.sqrt (Fintype.card (Word (Fin n) s F)) : ℝ) : ℂ) * (V z * W z)

/-- The squared norm `∑_z |tgt(z)|²` of the target vector. -/
noncomputable def tgtNormSq {n s : ℕ} (V W : Word (Fin n) s F → ℂ) : ℝ :=
  ∑ z, ‖tgt V W z‖ ^ 2

/-- The probability that measuring the normalization of the target vector gives an outcome `z`
with `𝒫(z)` (Corollary 5.11, p. 14): `∑_{z : 𝒫(z)} |tgt(z)|² / ∑_z |tgt(z)|²`. -/
noncomputable def tgtProb {n s : ℕ} (V W : Word (Fin n) s F → ℂ) (P : Word (Fin n) s F → Prop) :
    ℝ := by
  classical exact (∑ z, if P z then ‖tgt V W z‖ ^ 2 else 0) / tgtNormSq V W

end QAdviceGoodCodes


