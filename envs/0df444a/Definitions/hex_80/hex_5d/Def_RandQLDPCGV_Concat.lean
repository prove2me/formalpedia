-- Prove2me | Definitions.hex_80.hex_5d.Def_RandQLDPCGV_Concat
-- name    : RandQLDPCGV_Concat
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:37:08.231625+00:00
-- url     : https://prove2.me/theorems/805d437e-6fdf-5361-8768-65c5efcf6e85
-- title:
--   Concatenated stabilizer codes, Random Models 1 and 2, capped entropy $\tilde H_q$ and $\delta_{\rm GV}(p,R)$
-- statement:
--   **Concatenation** (Definition 2.4). Let $L_{\rm out}\le\mathbb F_p^{2mn}$ be an outer code over $q=p^m$. For each $i\in[n]$ an **inner encoding** is a pair $(L_i,\varphi_i)$: $L_i\le\mathbb F_p^{2n_{\rm inn}}$ is an isotropic subspace of dimension $n_{\rm inn}-m$ (an $[[n_{\rm inn},m]]_p$ code) and $\varphi_i:\mathbb F_p^{2m}\to L_i^{\perp_{\rm sym}}$ is a symplectic linear map whose image $W_i$ meets $L_i$ only in $0$, so that $L_i^{\perp_{\rm sym}}=L_i\oplus W_i$ and $\varphi_i:\mathbb F_p^{2m}\xrightarrow{\sim}W_i$. With $\Phi(u_1,\dots,u_n)=(\varphi_1(u_1),\dots,\varphi_n(u_n))$ and $L_{\rm inn}=\bigoplus_iL_i$,
--   $$L_{\rm con}=L_{\rm inn}\oplus\Phi(L_{\rm out})\le\mathbb F_p^{2nn_{\rm inn}} .$$
--
--   **Random Model 1** (Section 3): $L_{\rm inn}=\{0\}$ and $\varphi_1,\dots,\varphi_n$ independent and uniform among the symplectic automorphisms of $\mathbb F_p^{2m}$; $L_{\rm con}=\Phi(L_{\rm out})$.
--
--   **Random Model 2** (Section 4): the inner encodings $(L_i,\varphi_i)$ are independent and uniform.
--
--   **Entropy** (Definition 4.2): $H_q(t)=t\log_q(q-1)-t\log_qt-(1-t)\log_q(1-t)$ with $0\log0=0$, and the capped entropy $\tilde H_q(t)=H_q(t)$ for $t\le1-1/q$, $\tilde H_q(t)=1$ for $t\ge1-1/q$. The stabilizer **Gilbert–Varshamov distance** is
--   $$\delta_{\rm GV}(p,R)=H_{p^2}^{-1}\!\Big(\frac{1-R}{2}\Big),$$
--   with $H_{p^2}^{-1}$ the inverse of the increasing bijection $H_{p^2}:[0,1-1/p^2]\to[0,1]$.
--
--   These are the ensembles whose distance the mission studies.
--
--   **Formalization Note** The paper's Model 2 draws $L_i$ uniformly and then $\varphi_i$ uniformly among the symplectic isomorphisms $\mathbb F_p^{2m}\to L_i^{\perp_{\rm sym}}/L_i$. Drawing the pair $(L_i,\varphi_i)$ uniformly among inner encodings induces exactly that law on the quotient map (every quotient isomorphism has $|L_i|^{2m}$ lifts), and every event of the paper depends on $\varphi_i$ only through the cosets $\varphi_i(y)+L_i$. Symplectic maps of $\mathbb F_p^{2m}$ to itself are automatically bijective. $H_q$ and $H_q^{-1}$ are the published `BeatingGV42.Hq` and `RLCDiscrepancy.Supplement.hqInv`; $\tilde H_q(t)=1$ is used for every $t\ge1-1/q$ (including $t>1$).
-- source:
--   Mittal, Srivastava, Tulsiani, Wootters, Random Quantum LDPC Codes Approaching the Gilbert–Varshamov Bound, arXiv:2610.02648v1, Section 2.2 and Definition 2.4, p. 9 (PDF 11); Random Model 1 p. 10 (PDF 12); Random Model 2 p. 16 (PDF 18); Definition 4.2 p. 17 (PDF 19); δ_GV, Theorem 1.1, p. 1 (PDF 3)

import Mathlib
import Definitions.hex_52.hex_ea.Def_RandQLDPCGV_Symplectic
import Definitions.hex_75.hex_d0.Def_BeatingGV42_Hq
import Definitions.hex_4c.hex_02.Def_RLCDiscrepancy_Supplement_hqInv

/-!
# Concatenation, the two random models, capped entropy and the stabilizer GV distance

Mittal, Srivastava, Tulsiani, Wootters, arXiv:2610.02648v1: Section 2.2 and Definition 2.4
(concatenated stabilizer code, p. 9, PDF 11); Random Model 1 (Section 3, p. 10, PDF 12);
Random Model 2 (Section 4, p. 16, PDF 18, and Lemma 4.1); Definition 4.2 (entropy and capped
entropy, p. 17, PDF 19); the GV distance `δ_GV(p, R) = H_{p²}^{-1}((1 − R)/2)` (Theorem 1.1, p. 1,
PDF 3).

**Formalization Note.**
* Outer vectors live in `QV p (κ × μ)` (`n = |κ|` blocks of `m = |μ|` pairs, `F_p^{2mn}`), inner
  codes in `QV p ν` (`F_p^{2 n_inn}`, `n_inn = |ν|`), the concatenated code in `QV p (κ × ν)`
  (`F_p^{2 n n_inn}`, `p`-ary weight `wt`).
* An inner encoding `(L_i, φ_i)` (Definition 2.4) is an isotropic `L_i` of dimension `n_inn − m`
  together with a symplectic linear map `φ_i : F_p^{2m} → L_i^{⊥sym}` whose image meets `L_i` only
  in `0`; its image is then a complement `W_i` of `L_i` in `L_i^{⊥sym}` and `φ_i : F_p^{2m} ≅ W_i`
  is a symplectic isomorphism, exactly as in Definition 2.4. Conversely every such `W_i, φ_i`
  arises this way.
* Random Model 2 draws `(L_i, φ_i)` independently and uniformly from the inner encodings. Given
  `L_i`, the induced map `F_p^{2m} → L_i^{⊥sym}/L_i` is then a uniformly random symplectic
  isomorphism (each one has the same number `|L_i|^{2m}` of lifts), which is the paper's model;
  every quantity of the paper depends on `φ_i` only through the cosets `φ_i(y) + L_i`.
* Random Model 1 is `L_inn = 0` with `φ_i` independent uniform symplectic maps `F_p^{2m} → F_p^{2m}`
  (these are automatically bijective).
* Probabilities are `unifProb` over the finite sample spaces.
* `H_q` is the published `BeatingGV42.Hq` (with `H_q(0) = 0`), `H_q^{-1}` the published
  `RLCDiscrepancy.Supplement.hqInv` (inverse on `[0, 1 − 1/q]`). The capped entropy is extended by
  `H̃_q(t) = 1` for every `t ≥ 1 − 1/q` (arguments `h/(w n_inn)` may exceed `1`).
-/

namespace RandQLDPCGV

section Concat

variable {p : ℕ} {κ μ ν : Type*} [Fintype κ] [Fintype μ] [Fintype ν]

/-- The block-extraction map `v ↦ v_i`, linear. -/
def blockMap (i : κ) : QV p (κ × μ) →ₗ[ZMod p] QV p μ :=
  LinearMap.funLeft (ZMod p) (ZMod p × ZMod p) (fun ℓ => (i, ℓ))

/-- `Φ(u_1, …, u_n) = (φ_1(u_1), …, φ_n(u_n))` (Section 2.2), as a linear map
`F_p^{2mn} → F_p^{2 n n_inn}`. -/
def PhiMap (φ : κ → (QV p μ →ₗ[ZMod p] QV p ν)) : QV p (κ × μ) →ₗ[ZMod p] QV p (κ × ν) :=
  LinearMap.pi fun ij : κ × ν =>
    (LinearMap.proj ij.2 : QV p ν →ₗ[ZMod p] ZMod p × ZMod p) ∘ₗ φ ij.1 ∘ₗ blockMap ij.1

/-- `L_inn = ⊕_i L_i ⩽ F_p^{2 n n_inn}`: the vectors whose `i`-th block lies in `L_i` for every `i`. -/
def innerSum (L : κ → Submodule (ZMod p) (QV p ν)) : Submodule (ZMod p) (QV p (κ × ν)) :=
  ⨅ i, (L i).comap (blockMap i)

/-- Definition 2.4: `L_con = L_inn ⊕ Φ(L_out) ⩽ F_p^{2 n n_inn}`. -/
def concat (Lout : Submodule (ZMod p) (QV p (κ × μ))) (L : κ → Submodule (ZMod p) (QV p ν))
    (φ : κ → (QV p μ →ₗ[ZMod p] QV p ν)) : Submodule (ZMod p) (QV p (κ × ν)) :=
  innerSum L ⊔ Lout.map (PhiMap φ)

/-- An inner encoding (Definition 2.4): `L` defines an `[[n_inn, m]]_p` code (isotropic, of dimension
`n_inn − m`), and `φ : F_p^{2m} → F_p^{2 n_inn}` is symplectic with image in `L^{⊥sym}` meeting `L`
only in `0`; the image `W = φ(F_p^{2m})` then satisfies `L^{⊥sym} = L ⊕ W` and `φ : F_p^{2m} ≅ W`. -/
def IsInnerEncoding (L : Submodule (ZMod p) (QV p ν)) (φ : QV p μ →ₗ[ZMod p] QV p ν) : Prop :=
  IsIsotropic L ∧ Module.finrank (ZMod p) L + Fintype.card μ = Fintype.card ν ∧
    IsSymplectic φ ∧ (∀ y, φ y ∈ sympPerp L) ∧ (∀ y, φ y ∈ L → y = 0)

/-- The sample space of a single coordinate of Random Model 2 (Lemma 4.1): all inner encodings. -/
def innerEncodings (p : ℕ) (μ ν : Type*) [Fintype μ] [Fintype ν] :
    Set (Submodule (ZMod p) (QV p ν) × (QV p μ →ₗ[ZMod p] QV p ν)) :=
  {x | IsInnerEncoding x.1 x.2}

/-- Random Model 2 (Section 4): `n` independent inner encodings, drawn uniformly. -/
def model2Space (p : ℕ) (κ μ ν : Type*) [Fintype μ] [Fintype ν] :
    Set (κ → Submodule (ZMod p) (QV p ν) × (QV p μ →ₗ[ZMod p] QV p ν)) :=
  {Ψ | ∀ i, IsInnerEncoding (Ψ i).1 (Ψ i).2}

/-- The concatenated code of a sample `Ψ = ((L_i, φ_i))_i` of Random Model 2. -/
def model2Code (Lout : Submodule (ZMod p) (QV p (κ × μ)))
    (Ψ : κ → Submodule (ZMod p) (QV p ν) × (QV p μ →ₗ[ZMod p] QV p ν)) :
    Submodule (ZMod p) (QV p (κ × ν)) :=
  concat Lout (fun i => (Ψ i).1) (fun i => (Ψ i).2)

/-- `L_inn = ⊕_i L_i` of a sample of Random Model 2. -/
def model2Inner (Ψ : κ → Submodule (ZMod p) (QV p ν) × (QV p μ →ₗ[ZMod p] QV p ν)) :
    Submodule (ZMod p) (QV p (κ × ν)) :=
  innerSum fun i => (Ψ i).1

/-- `Φ` of a sample of Random Model 2. -/
def model2Phi (Ψ : κ → Submodule (ZMod p) (QV p ν) × (QV p μ →ₗ[ZMod p] QV p ν)) :
    QV p (κ × μ) →ₗ[ZMod p] QV p (κ × ν) :=
  PhiMap fun i => (Ψ i).2

/-- Random Model 1 (Section 3): `L_inn = {0}` and `φ_1, …, φ_n` independent, uniform among the
symplectic maps (= symplectic automorphisms) of `F_p^{2m}`. -/
def model1Space (p : ℕ) (κ μ : Type*) [Fintype μ] : Set (κ → (QV p μ →ₗ[ZMod p] QV p μ)) :=
  {Φ | ∀ i, IsSymplectic (Φ i)}

/-- The code `L_con = Φ(L_out)` of a sample of Random Model 1. -/
def model1Code (Lout : Submodule (ZMod p) (QV p (κ × μ))) (Φ : κ → (QV p μ →ₗ[ZMod p] QV p μ)) :
    Submodule (ZMod p) (QV p (κ × μ)) :=
  Lout.map (PhiMap Φ)

end Concat

section Entropy

/-- The `q`-ary entropy `H_q` (Definition 4.2), the published `BeatingGV42.Hq`. -/
noncomputable abbrev Hq (q : ℕ) (t : ℝ) : ℝ := BeatingGV42.Hq q t

/-- The capped entropy (Definition 4.2): `H̃_q(t) = H_q(t)` for `t ≤ 1 − 1/q` and `1` for
`t ≥ 1 − 1/q` (extended to every `t ≥ 1 − 1/q`). -/
noncomputable def Htilde (q : ℕ) (t : ℝ) : ℝ :=
  if t ≤ 1 - 1 / (q : ℝ) then BeatingGV42.Hq q t else 1

/-- The stabilizer GV relative distance `δ_GV(p, R) = H_{p²}^{-1}((1 − R)/2)` (Theorem 1.1). -/
noncomputable def deltaGV (p : ℕ) (R : ℝ) : ℝ :=
  RLCDiscrepancy.Supplement.hqInv (p ^ 2) ((1 - R) / 2)

end Entropy

end RandQLDPCGV


