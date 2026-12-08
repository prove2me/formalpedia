-- Prove2me | Definitions.hex_76.hex_1e.Def_ModiDiscord_Distance
-- name    : ModiDiscord_Distance
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T11:20:48.487488+00:00
-- url     : https://prove2.me/theorems/761e51da-9f3b-54f5-b0ad-c84f35baef4d
-- title:
--   Geometric discord to CQ and CC states (27), Tsallis $S_2$ (56) and its deficits (57), $E_R$, one-way deficit $\Delta^{\leftarrow}$
-- statement:
--   * **Hilbert-Schmidt norm** $\|X\|^2=\mathrm{tr}(X^\dagger X)$ ($=\mathrm{tr}X^2$ for Hermitian $X$).
--   * **Geometric discord** (Eq. (27)) $D_G=\min_{\chi\in\mathcal C}\|\rho-\chi\|^2$, with $\mathcal C$ the classical-quantum states $\sum_ip_i|i\rangle\langle i|\otimes\sigma_i$ (Eq. (6)), and its classical-classical version with $\mathcal C$ the states $\sum p_{ab}\Pi_a\otimes\Pi_b$ (Eq. (17)).
--   * **Tsallis entropy** of order 2 (Eq. (56)): $S_2(\rho)=\log_2(d)\,\frac{1-\mathrm{tr}\rho^2}{1-d^{-1}}$, $d$ the dimension.
--   * **Tsallis-2 deficits** (Eq. (57)): the one-way deficit $\min_{\{\Pi_a\}}S_2(\rho')-S_2(\rho)$ over rank-one projective measurements of $A$, and the zero-way deficit over $\Pi_a\otimes\Pi_b$, $\rho'$ the dephased state.
--   * **Relative entropy of entanglement** $E_R(\rho)=\min_{\sigma\text{ separable}}S(\rho\|\sigma)$ (p. 8), with $S(X\|Y)=-\mathrm{tr}(X\log_2Y)-S(X)$ ($+\infty$ off support) the published `WildeQIT.QMemory.qRelEntropy`.
--   * **One-way deficit with the measurement on $B$** $\Delta^{\leftarrow}(\rho_{AB})=\min_{\{|b\rangle\}}S(\rho'_{AB})-S(\rho_{AB})$ (Eq. (93); Eq. (18) with the parties exchanged).
--
--   **Formalization Note** Minima are infima: `sInf` of nonempty sets bounded below for the real-valued quantities, and `⨅` in the complete lattice `EReal` for $E_R$, so no junk value enters. Separable states are the published `MadhokDiscord.IsSeparable`. $S_2$ is used only with $d\ge2$.
-- source:
--   Modi, Brodutch, Cable, Paterek, Vedral, The classical-quantum boundary for correlations: discord and related measures, arXiv:1112.6238v3, p. 8 (relative entropy, E_R); Eq. (27), p. 8; Eqs. (56)-(57), p. 18; Eqs. (15), (18), p. 6; Eq. (93), p. 31

import Definitions.hex_95.hex_f3.Def_ModiDiscord_Discord
import Definitions.hex_3e.hex_57.Def_MadhokDiscord_StateClasses
import Definitions.hex_8f.hex_3c.Def_WildeQIT_QMemory_qRelEntropy

open scoped ComplexConjugate Kronecker Matrix

namespace ModiDiscord

/-!
# Geometric discord, Tsallis deficits, relative entropy of entanglement

Modi et al., arXiv:1112.6238v3: `E_R`, p. 8, with the relative entropy
`S(X‖Y) = −tr X log₂ Y − S(X)` (`+∞` off support) the published `WildeQIT.QMemory.qRelEntropy`; geometric discord, Eq. (27),
p. 8; Tsallis entropy, Eq. (56), and the `α = 2` deficits, Eq. (57), p. 18; one-way deficit,
Eq. (18), p. 6, with the measurement on `B` (`Δ^←`, Sec. V.B.2, p. 31).
-/

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- **Squared Hilbert-Schmidt norm** `‖X‖² = tr(X†X)` (`= tr X²` for Hermitian `X`), p. 8. -/
noncomputable def hsNormSq {ι : Type} [Fintype ι] (X : Matrix ι ι ℂ) : ℝ :=
  (Matrix.trace (Xᴴ * X)).re

/-- **Geometric quantum discord** `D_G = min_{χ ∈ C} ‖ρ − χ‖²`, Eq. (27), p. 8, over the set `C` of
classical-quantum states, Eq. (6): density matrices `Σ_i p_i |i⟩⟨i| ⊗ σ_i` with `{|i⟩}`
orthonormal in `A` (the published `NoLocalBroadcast.Broadcast.IsClassicalQuantum`).

**Formalization Note** The minimum is `sInf` (nonempty, bounded below by `0`); attainment is the
goal Sec. II.G, Eq. (28). -/
noncomputable def geomDiscordCQ (ρ : Matrix (A × B) (A × B) ℂ) : ℝ :=
  sInf {x : ℝ | ∃ χ : Matrix (A × B) (A × B) ℂ, QAlgorithms.IsDensityMatrix χ ∧
    NoLocalBroadcast.Broadcast.IsClassicalQuantum χ ∧ x = hsNormSq (ρ - χ)}

/-- **Geometric discord to classical-classical states**, Eq. (27), p. 8, with `C` the set of CC
states `Σ_{ab} p_{ab} Π_a ⊗ Π_b`, Eq. (17), p. 6 (the published
`NoLocalBroadcast.Broadcast.IsClassicalClassical`). -/
noncomputable def geomDiscordCC (ρ : Matrix (A × B) (A × B) ℂ) : ℝ :=
  sInf {x : ℝ | ∃ χ : Matrix (A × B) (A × B) ℂ, QAlgorithms.IsDensityMatrix χ ∧
    NoLocalBroadcast.Broadcast.IsClassicalClassical χ ∧ x = hsNormSq (ρ - χ)}

/-- **Quantum Tsallis entropy** of order `2`, Eq. (56), p. 18:
`S₂(ρ) = log₂(d) (1 − tr ρ²)/(1 − d^{−1})`, `d` the dimension of the system. -/
noncomputable def tsallis2 {ι : Type} [Fintype ι] (ρ : Matrix ι ι ℂ) : ℝ :=
  Real.logb 2 (Fintype.card ι) * (1 - (Matrix.trace (ρ * ρ)).re) /
    (1 - ((Fintype.card ι : ℝ))⁻¹)

/-- **One-way Tsallis-2 information deficit** `Δ̃₂ = min_{Π_a} S₂(ρ') − S₂(ρ)` (Eq. (57), p. 18,
"in analogy to information deficit of Sec. II.B", Eq. (18), p. 6): the minimal increase of `S₂`
under rank-one projective dephasing of `A` (`sInf` over orthonormal bases of `A`). -/
noncomputable def deficit2OneWay (ρ : Matrix (A × B) (A × B) ℂ) : ℝ :=
  sInf {x : ℝ | ∃ e : OrthonormalBasis A ℂ (EuclideanSpace ℂ A),
    x = tsallis2 (dephaseA e ρ) - tsallis2 ρ}

/-- **Zero-way Tsallis-2 information deficit** (Eq. (57), p. 18, by analogy with Eq. (15), p. 6):
the minimal increase of `S₂` under two-sided dephasing `Π_a ⊗ Π_b`. -/
noncomputable def deficit2ZeroWay (ρ : Matrix (A × B) (A × B) ℂ) : ℝ :=
  sInf {x : ℝ | ∃ (e : OrthonormalBasis A ℂ (EuclideanSpace ℂ A))
    (f : OrthonormalBasis B ℂ (EuclideanSpace ℂ B)),
    x = tsallis2 (dephaseAB e f ρ) - tsallis2 ρ}

/-- **Relative entropy of entanglement** `E_R(ρ) = min_{σ ∈ S} S(ρ‖σ)`, p. 8, over the separable
states `S` of the cut `A : B` (the published `MadhokDiscord.IsSeparable`: finite mixtures of
products of density matrices). Infimum in `EReal` (complete lattice; no junk value). -/
noncomputable def relEntEnt (ρ : Matrix (A × B) (A × B) ℂ) : EReal :=
  ⨅ (σ : Matrix (A × B) (A × B) ℂ) (_ : MadhokDiscord.IsSeparable σ), WildeQIT.QMemory.qRelEntropy ρ σ

/-- **One-way deficit with the measurement on `B`**, `Δ^←(ρ_AB) = min_{|b⟩} S(ρ'_AB) − S(ρ_AB)`
(Eq. (93), p. 31; Eq. (18), p. 6, with the parties exchanged): the minimum over orthonormal bases
of `B` of the entropy increase under dephasing of `B` (`sInf`). -/
noncomputable def oneWayDeficitB (ρ : Matrix (A × B) (A × B) ℂ) : ℝ :=
  sInf {x : ℝ | ∃ f : OrthonormalBasis B ℂ (EuclideanSpace ℂ B),
    x = QAlgorithms.vnEntropy (dephaseB f ρ) - QAlgorithms.vnEntropy ρ}

/-! ### Sanity tests -/

example {ι : Type} [Fintype ι] : hsNormSq (0 : Matrix ι ι ℂ) = 0 := by
  simp [hsNormSq]

end ModiDiscord


