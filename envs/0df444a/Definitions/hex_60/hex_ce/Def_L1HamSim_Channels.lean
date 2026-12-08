-- Prove2me | Definitions.hex_60.hex_ce.Def_L1HamSim_Channels
-- name    : L1HamSim_Channels
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T08:41:53.459997+00:00
-- url     : https://prove2.me/theorems/60cee2e4-02e5-5f4c-9946-00dbe8d87302
-- title:
--   Continuous qDRIFT channels (45), (77), the LCU sampler of Corollary 9′, time-ordered segment composition, average Hamiltonian $H_{\mathrm{av}}$
-- statement:
--   All channels are maps $\mathrm{Mat}\,n\to\mathrm{Mat}\,n$; integrals are Bochner integrals over $[a,b]$.
--
--   - `qdriftChannel H b a` is the continuous qDRIFT channel on $[a,b]$ (Eqs. (45)-(46), (49)):
--   $$\mathcal U(b,a)(\rho)=\int_a^b d\tau\,p(\tau)\,e^{-iH(\tau)/p(\tau)}\rho\,e^{iH(\tau)/p(\tau)},\qquad p(\tau)=\frac{\|H(\tau)\|_\infty}{\int_a^b\|H(\sigma)\|_\infty d\sigma}.$$
--   For $[a,b]=[0,t]$ the normalizer is $\|H\|_{\infty,1}$; for a segment $[t_j,t_{j+1}]$ it is the segment's own $L^1$ norm.
--   - `lcChannel Hs b a` is the LC-model sampler (Eqs. (77)-(78), (86), (95)) for $H=\sum_{l=1}^LH_l$:
--   $$\mathcal U(b,a)(\rho)=\sum_{l=1}^L\int_a^b d\tau\,p_l(\tau)\,e^{-iH_l(\tau)/p_l(\tau)}\rho\,e^{iH_l(\tau)/p_l(\tau)},\qquad p_l(\tau)=\frac{\|H_l(\tau)\|_\infty}{\int_a^b\sum_k\|H_k(\sigma)\|_\infty d\sigma}.$$
--   - `lcuChannel α Hu b a` is the LCU-model sampler of Corollary 9′ for $H(\tau)=\sum_l\alpha_l(\tau)H_l$: with $\theta=\int_a^b\sum_k\alpha_k$, $\rho\mapsto\sum_l\int_a^b d\tau\,\frac{\alpha_l(\tau)}{\theta}\,e^{-i\theta H_l}\rho\,e^{i\theta H_l}$: sample $(l,\tau)$ with density $\alpha_l(\tau)/\theta$ and apply one exponential $e^{-i\theta H_l}$. For unitary $H_l$ (so $\|H_l\|_\infty=1$) this is the LC sampler of $H_l(\tau)=\alpha_l(\tau)H_l$.
--   - `segComp U ts` is the time-ordered composition $\mathcal U(t_r,t_{r-1})\circ\cdots\circ\mathcal U(t_1,t_0)$ over points $t_0,\dots,t_r$ (the product $\prod_{j=0}^{r-1}\mathcal U(t_{j+1},t_j)$ of (71), (96)), the first segment applied first. A built-in check shows `segComp U ts = U t₂ t₁ ∘ U t₁ t₀` for $r=2$.
--   - `avgHam H t` $=H_{\mathrm{av}}=\frac1t\int_0^tH(\tau)\,d\tau$ (Eq. (155)).
--
--   **Formalization Note.** The densities divide by an integral and the exponents by $p(\tau)$; the theorems assume $t>0$ (or $a<b$) and $H(\tau)\ne0$ (resp. $H_l(\tau)\ne0$, $\alpha_l(\tau)>0$), so no division by zero occurs. The exponent $e^{iH/p}$ is written out as printed rather than as $(e^{-iH/p})^\dagger$; the two agree for Hermitian $H$.
-- source:
--   D. W. Berry, A. M. Childs, Y. Su, X. Wang, N. Wiebe, Time-dependent Hamiltonian simulation with L1-norm scaling, arXiv:1906.07115v2, Eqs. (45)-(46), (49), (70)-(71) pp. 14-18; Eqs. (77)-(78), (86), (95)-(96) pp. 19-23; Eqs. (104)-(105) p. 24; Eq. (155) p. 38

import Mathlib
import Definitions.hex_56.hex_8c.Def_L1HamSim_Operators

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator

noncomputable section

/-!
# Continuous qDRIFT channels, segment composition, the average Hamiltonian

Berry, Childs, Su, Wang, Wiebe, arXiv:1906.07115v2: Section 3.1 (p. 14, Eqs. (45)-(46)),
Theorems 5, 7 (pp. 15, 18, Eqs. (49), (70), (71)), Section 3.2 (p. 19, Eqs. (77)-(78)),
Theorems 5′, 7′ (pp. 21-23, Eqs. (86), (95), (96)), Corollary 9′ (p. 24, Eqs. (104)-(105)),
Appendix A.1 (p. 38, Eq. (155)).

All channels are functions `Mat n → Mat n` (linear maps on the space of matrices).

* `qdriftChannel H b a` is the continuous qDRIFT channel on `[a, b]`:
  `U(b, a)(ρ) = ∫_a^b dτ p(τ) e^{−iH(τ)/p(τ)} ρ e^{iH(τ)/p(τ)}`, `p(τ) = ‖H(τ)‖_∞ / ∫_a^b ‖H(σ)‖_∞ dσ`
  (Eqs. (45), (46), (49); for `[a, b] = [t_j, t_{j+1}]` it is the segment channel `U(t_{j+1}, t_j)`
  of Theorem 7, normalized by the segment's own `L1` norm).
* `lcChannel Hs b a` is the LC-model sampler (Eqs. (77)-(78), (86), (95)):
  `U(b, a)(ρ) = Σ_l ∫_a^b dτ p_l(τ) e^{−iH_l(τ)/p_l(τ)} ρ e^{iH_l(τ)/p_l(τ)}`,
  `p_l(τ) = ‖H_l(τ)‖_∞ / ∫_a^b Σ_k ‖H_k(σ)‖_∞ dσ`.
* `lcuChannel α Hu b a` is the LCU-model sampler of Corollary 9′ (`H(τ) = Σ_l α_l(τ) H_l`, sampling
  `p_l(τ) = α_l(τ) / ∫_a^b Σ_k α_k`): `ρ ↦ Σ_l ∫_a^b dτ p_l(τ) e^{−iθH_l} ρ e^{iθH_l}` with
  `θ = ∫_a^b Σ_k α_k`. Each sample applies one exponential `e^{−iθH_l}` of a fixed `H_l`.
* `segComp U ts` is the time-ordered composition `U(t_r, t_{r−1}) ∘ ⋯ ∘ U(t_1, t_0)` of segment
  channels over the points `t_0, …, t_r` (the product `Π_{j=0}^{r−1} U(t_{j+1}, t_j)` of (71), (96),
  segment `0` applied first).
* `avgHam H t = H_av = (1/t) ∫_0^t dτ H(τ)` (Eq. (155)).
-/

namespace L1HamSim

/-- The continuous qDRIFT channel on `[a, b]` (arXiv:1906.07115v2, Eqs. (45)-(46), (49), p. 14-15):
`U(b, a)(ρ) = ∫_a^b dτ p(τ) e^{−iH(τ)/p(τ)} ρ e^{iH(τ)/p(τ)}` with the density
`p(τ) = ‖H(τ)‖_∞ / ∫_a^b ‖H(σ)‖_∞ dσ`. -/
def qdriftChannel {n : ℕ} (H : ℝ → Mat n) (b a : ℝ) (ρ : Mat n) : Mat n :=
  let p : ℝ → ℝ := fun τ => specNorm (H τ) / ∫ σ in a..b, specNorm (H σ)
  ∫ τ in a..b, p τ •
    (NormedSpace.exp (-(Complex.I * ((p τ)⁻¹ : ℝ)) • H τ) * ρ *
      NormedSpace.exp ((Complex.I * ((p τ)⁻¹ : ℝ)) • H τ))

/-- The continuous qDRIFT channel of the LC model on `[a, b]` (Eqs. (77)-(78), (86), (95),
pp. 19-22): `U(b, a)(ρ) = Σ_l ∫_a^b dτ p_l(τ) e^{−iH_l(τ)/p_l(τ)} ρ e^{iH_l(τ)/p_l(τ)}` with
`p_l(τ) = ‖H_l(τ)‖_∞ / ∫_a^b Σ_k ‖H_k(σ)‖_∞ dσ` (the normalizer is `‖H‖_{∞,1,1}` on `[a, b]`). -/
def lcChannel {n L : ℕ} (Hs : Fin L → ℝ → Mat n) (b a : ℝ) (ρ : Mat n) : Mat n :=
  let p : Fin L → ℝ → ℝ := fun l τ =>
    specNorm (Hs l τ) / ∫ σ in a..b, ∑ k, specNorm (Hs k σ)
  ∑ l, ∫ τ in a..b, p l τ •
    (NormedSpace.exp (-(Complex.I * ((p l τ)⁻¹ : ℝ)) • Hs l τ) * ρ *
      NormedSpace.exp ((Complex.I * ((p l τ)⁻¹ : ℝ)) • Hs l τ))

/-- The continuous qDRIFT channel of the LCU model `H(τ) = Σ_l α_l(τ) H_l` on `[a, b]`
(Corollary 9′, Eqs. (104)-(105), p. 24): sample `(l, τ)` with density
`p_l(τ) = α_l(τ) / ∫_a^b Σ_k α_k(σ) dσ` and apply the single exponential `e^{−iθH_l}`,
`θ = ∫_a^b Σ_k α_k(σ) dσ`: `ρ ↦ Σ_l ∫_a^b dτ p_l(τ) e^{−iθH_l} ρ e^{iθH_l}`. -/
def lcuChannel {n L : ℕ} (α : Fin L → ℝ → ℝ) (Hu : Fin L → Mat n) (b a : ℝ) (ρ : Mat n) :
    Mat n :=
  let θ : ℝ := ∫ σ in a..b, ∑ k, α k σ
  ∑ l, ∫ τ in a..b, (α l τ / θ) •
    (NormedSpace.exp (-(Complex.I * (θ : ℂ)) • Hu l) * ρ *
      NormedSpace.exp ((Complex.I * (θ : ℂ)) • Hu l))

/-- The time-ordered composition of segment channels over the points `ts 0, …, ts r`
(the product `Π_{j=0}^{r−1} U(t_{j+1}, t_j)` of Eqs. (71), (96)):
`U(t_r, t_{r−1}) ∘ ⋯ ∘ U(t_1, t_0)`, the segment `[t_0, t_1]` applied first. Here `U b a` is the
channel of the segment `[a, b]`. -/
def segComp {n r : ℕ} (U : ℝ → ℝ → Mat n → Mat n) (ts : Fin (r + 1) → ℝ) : Mat n → Mat n :=
  (List.ofFn fun j : Fin r => U (ts j.succ) (ts j.castSucc)).foldl (fun acc f => f ∘ acc) id

/-- Sanity check of the order: for two segments the first segment acts first. -/
example {n : ℕ} (U : ℝ → ℝ → Mat n → Mat n) (ts : Fin 3 → ℝ) :
    segComp U ts = U (ts 2) (ts 1) ∘ U (ts 1) (ts 0) := by
  simp [segComp, List.ofFn_succ]

/-- The average Hamiltonian `H_av = (1/t) ∫_0^t dτ H(τ)` (Eq. (155), p. 38). -/
def avgHam {n : ℕ} (H : ℝ → Mat n) (t : ℝ) : Mat n :=
  (t⁻¹ : ℝ) • ∫ τ in (0 : ℝ)..t, H τ

end L1HamSim


