-- Prove2me | Definitions.hex_5a.hex_87.Def_QuditUnruh_Tradeoff
-- name    : QuditUnruh_Tradeoff
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:10:13.176828+00:00
-- url     : https://prove2.me/theorems/5a87f05e-7fad-57a0-a616-5c106a4b25db
-- title:
--   The ensembles (45) and (84), the cloner entropies, the points (50)-(51), (71)-(72), the regions (68)-(70), (86)-(88) and the time-sharing regions
-- statement:
--   Let $p\in\Delta_d$ be a probability vector (the paper's $(1-\sum\mu_i,\mu_1,\dots,\mu_{d-1})$) and indices be taken mod $d$.
--
--   1. **Ensemble (45)**: $X$ uniform on $\{0,\dots,d-1\}$, $|\psi_j\rangle=\sum_i\sqrt{p(i-j)}\,|i\rangle_A|i\rangle_{A'}$, so that $\mathrm{Tr}_A\psi_j$ is the $j$-th cyclic shift of $\mathrm{diag}(p)$. **Ensemble (84)**: $X$ uniform; given $X=j$, $Y=y$ with probability $\nu(y-j)$ and input $|y\rangle\langle y|$.
--   2. $H(B)_{\rho_k},H(B|X)_{\rho_k},H(E|X)_{\rho_k}$: entropies of $\mathrm{Cl}_{1\to k}$ and its complement for the ensemble (45).
--   3. $H(\alpha/M_k)=-\sum_{\sum b_i=k}\frac{\alpha(b)}{M_k}\log\frac{\alpha(b)}{M_k}$ with $\alpha(b)=\sum_i\mu_ib_i$, and $H(\gamma/M_k)$ likewise over $\sum b_i=k-1$ with $\gamma(b)=1+\sum_i\mu_ib_i$. The points (50) $\big(\log\binom{k+d-1}{d-1}-H(\alpha/M_k),\,H(\alpha/M_k)-H(\gamma/M_k)\big)$ and (51) $\big(\log\binom{k+d-1}{d-1}+H(\mu)-H(\gamma/M_k),\,H(\mu)\big)$.
--   4. The CQ region bounded by the convex hull of a point set $T$: $\{(C,Q)\ge0:\exists y\in\mathrm{conv}\,T,\ C\le y_1,\ Q\le y_2\}$; the CE region: $\{(C,E):\exists y\in\mathrm{conv}\,T,\ C\le y_1,\ y_2\le E\}$.
--   5. The regions (68)-(70) and points (71), (72) with the series $\sum_{k\ge1}p_k(z)(\cdots)$, and the regions (86)-(88) with (86) sign-corrected: $R+P\le\sum_kp_k(z)\big(H(B)_{\rho_k}+\sum_{b=1}^km_{b,k}\frac b{M_k}\log\frac b{M_k}\big)$, $m_{b,k}=\binom{k-b+d-2}{d-2}$.
--   6. **Time sharing** (p. 14): CQ, $\{(C,Q):\exists t\in[0,1],\ (c,0),(0,q)\in\mathcal C,\ 0\le C\le tc,\ 0\le Q\le(1-t)q\}$. CE, $\{(C,E):\exists t\in[0,1],\ (c_0,0),(c_1,\log d)\in\mathcal C,\ C\le(1-t)c_0+tc_1,\ E\ge t\log d\}$, with one dit $=\log d$ of entanglement per use.
--
--   **Formalization Note.** The purification in (45) is fixed to the canonical one; all quantities used depend only on its marginals. The time-sharing endpoints range over achievable points of the (closed, bounded) capacity region, so the region is the one under the straight line through the capacities named on p. 14.
-- source:
--   Jochym-O'Connor, Brádler, Wilde, Trade-off coding for universal qudit cloners motivated by the Unruh effect, arXiv:1103.0286v2, Theorems 12-16 (pp. 10-19), Eqs. (45), (50)-(51), (68)-(72), (84), (86)-(88), Figures 1-2 (pp. 14, 16)

import Mathlib
import Definitions.hex_44.hex_01.Def_QuditUnruh_Entropy
import Definitions.hex_e0.hex_00.Def_QuditUnruh_Channel
import Definitions.hex_cc.hex_fa.Def_QuditUnruh_UnruhCloner
import Definitions.hex_12.hex_9e.Def_QuditUnruh_Regions

/-!
# The ensembles (45) and (84), the cloner entropies, the trade-off points and regions
# (50)-(51), (68)-(72), (86)-(88), and the time-sharing regions of Figures 1-2

Jochym-O'Connor, Brádler, Wilde, arXiv:1103.0286v2, Theorems 12-16 (pp. 10-19) and
Figures 1-2 (pp. 14, 16).

* (45), p. 10: "`(1/d)(|1⟩⟨1|^X ⊗ ψ_1^{AA'} + ⋯ + |d⟩⟨d|^X ⊗ ψ_d^{AA'})`, where
  `Tr_A(ψ_1^{AA'}) = (1 − μ_1 − ⋯ − μ_{d−1})|1⟩⟨1| + μ_1|2⟩⟨2| + ⋯ + μ_{d−1}|d⟩⟨d|`,
  `Tr_A(ψ_2^{AA'}) = μ_{d−1}|1⟩⟨1| + (1 − μ_1 − ⋯ − μ_{d−1})|2⟩⟨2| + ⋯ + μ_{d−2}|d⟩⟨d|`, …,
  and the states `ψ_i` are pure." With one probability vector `p = (1 − ∑ μ_i, μ_1, …, μ_{d−1})`
  the `j`-th marginal (`j = 0, …, d−1`) is `diag(p(i − j))_i`, the cyclic shift by `j`.
* (84), p. 17: "`ψ_1^{YA'} = (1 − ν_1 − ⋯ − ν_{d−1})|1⟩⟨1|^Y ⊗ |1⟩⟨1|^{A'} + ν_1|2⟩⟨2|^Y ⊗
  |2⟩⟨2|^{A'} + ⋯`, …, `ψ_d^{YA'} = ν_1|1⟩⟨1|^Y ⊗ |1⟩⟨1|^{A'} + ⋯ + (1 − ν_1 − ⋯ − ν_{d−1})
  |d⟩⟨d|^Y ⊗ |d⟩⟨d|^{A'}`": given `X = j` the label `Y = y` has probability `ν(y − j)` (same
  cyclic shift) and the input is `|y⟩⟨y|`.
* `α(b) = ∑_i μ_i b_i` on `∑ b_i = k`, `γ(b) = 1 + ∑_i μ_i b_i` on `∑ b_i = k − 1` (p. 12);
  `m_{b,k} = C((k−b)+d−2, d−2)`, `M_k = C(k+d−1, d)` (Theorem 16).
-/

open scoped ENNReal

namespace QuditUnruh

open PureEnsemble PrivEnsemble

/-! ## The ensembles -/

/-- **The ensemble (45)** with parameter `p ∈ Δ_d`: `X` uniform on `{0, …, d−1}`, reference
`A = ℂ^d`, and `|ψ_j⟩ = ∑_i √(p(i − j)) |i⟩_A |i⟩_{A'}`, a purification of
`Tr_A ψ_j = ∑_i p(i − j)|i⟩⟨i|` (cyclic shifts, indices mod `d`). -/
noncomputable def ens45 (d : ℕ) (p : Fin d → ℝ) : PureEnsemble (Fin d) where
  m := d
  r := d
  p := fun _ => 1 / (d : ℝ)
  φ := fun j ia => if ia.1 = ia.2 then ((Real.sqrt (p (ia.2 - j)) : ℝ) : ℂ) else 0

/-- **The ensemble (84)** with parameter `ν ∈ Δ_d`: `X` uniform on `{0, …, d−1}`; given
`X = j`, `Y = y` with probability `ν(y − j)` (cyclic shift) and the input `|y⟩⟨y|^{A'}`. -/
noncomputable def ens84 (d : ℕ) (ν : Fin d → ℝ) : PrivEnsemble (Fin d) where
  m := d
  l := d
  p := fun j y => (1 / (d : ℝ)) * ν (y - j)
  ρ := fun _ y => Matrix.of fun a a' => if a = y ∧ a' = y then 1 else 0

/-! ## Entropies of the `1 → k` cloner fed the ensemble (45) -/

/-- `H(B)_{ρ_k}`: the output entropy of `Cl_{1→k}` for the ensemble (45) with parameter `p`. -/
noncomputable def clHB (d k : ℕ) (p : Fin d → ℝ) : ℝ :=
  (PureEnsemble.entB (clonerV d k) (ens45 d p)).toReal

/-- `H(B|X)_{ρ_k}` for `Cl_{1→k}` and the ensemble (45). -/
noncomputable def clHBgX (d k : ℕ) (p : Fin d → ℝ) : ℝ :=
  (PureEnsemble.entBgX (clonerV d k) (ens45 d p)).toReal

/-- `H(E|X)_{ρ_k}` for the complement `S_k` of `Cl_{1→k}` and the ensemble (45). -/
noncomputable def clHEgX (d k : ℕ) (p : Fin d → ℝ) : ℝ :=
  (PureEnsemble.entEgX (clonerV d k) (ens45 d p)).toReal

/-! ## Theorem 13: the points (50) and (51) -/

/-- `H(α(b)/C(k+d−1, d))`: the Shannon entropy of the distribution
`b ↦ (∑_i μ_i b_i)/M_k` on `{b ∈ ℕ^d | ∑ b_i = k}` (natural logarithm, `0 log 0 = 0`). -/
noncomputable def alphaEnt (d k : ℕ) (μ : Fin d → ℝ) : ℝ :=
  ∑ b ∈ Finset.Nat.antidiagonalTuple d k,
    Real.negMulLog ((∑ i, μ i * (b i : ℝ)) / (Mk d k : ℝ))

/-- `H(γ(b)/C(k+d−1, d))`: the Shannon entropy of the distribution
`b ↦ (1 + ∑_i μ_i b_i)/M_k` on `{b ∈ ℕ^d | ∑ b_i = k − 1}`. -/
noncomputable def gammaEnt (d k : ℕ) (μ : Fin d → ℝ) : ℝ :=
  ∑ b ∈ Finset.Nat.antidiagonalTuple d (k - 1),
    Real.negMulLog ((1 + ∑ i, μ i * (b i : ℝ)) / (Mk d k : ℝ))

/-- The point (50): `(log C(k+d−1, d−1) − H(α/M_k), H(α/M_k) − H(γ/M_k))`. -/
noncomputable def point50 (d k : ℕ) (μ : Fin d → ℝ) : ℝ × ℝ :=
  (Real.log (Nat.choose (k + d - 1) (d - 1)) - alphaEnt d k μ, alphaEnt d k μ - gammaEnt d k μ)

/-- The point (51): `(log C(k+d−1, d−1) − ∑_i μ_i log μ_i − H(γ/M_k), −∑_i μ_i log μ_i)`. -/
noncomputable def point51 (d k : ℕ) (μ : Fin d → ℝ) : ℝ × ℝ :=
  (Real.log (Nat.choose (k + d - 1) (d - 1)) + shannon μ - gammaEnt d k μ, shannon μ)

/-- The CQ region bounded by the convex hull of a point set `T` (the CQ trade-off curve):
the nonnegative `(C, Q)` dominated coordinatewise by a point of `convexHull T`. -/
def cqRegionOf (T : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  {x | 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ ∃ y ∈ convexHull ℝ T, x.1 ≤ y.1 ∧ x.2 ≤ y.2}

/-- The CE region bounded by the convex hull of a point set `T` (the CE trade-off curve):
the `(C, E)` with `C` at most and the entanglement consumption `E` at least that of a point of
`convexHull T`. -/
def ceRegionOf (T : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  {x | ∃ y ∈ convexHull ℝ T, x.1 ≤ y.1 ∧ y.2 ≤ x.2}

/-! ## Theorem 14: the series and the regions (68)-(72) -/

/-- Term `k` (`k ≥ 1`) of `∑_k p_k(z)(H(B)_{ρ_k} − H(E|X)_{ρ_k})` ((68), (70), (72), (88)). -/
noncomputable def termBE (d : ℕ) (z : ℝ) (p : Fin d → ℝ) (k : ℕ) : ℝ :=
  pk d z k * (clHB d k p - clHEgX d k p)

/-- Term `k` of `∑_k p_k(z)(H(B|X)_{ρ_k} − H(E|X)_{ρ_k})` ((69), (71), (87)). -/
noncomputable def termBXE (d : ℕ) (z : ℝ) (p : Fin d → ℝ) (k : ℕ) : ℝ :=
  pk d z k * (clHBgX d k p - clHEgX d k p)

/-- Term `k` of `∑_k p_k(z)(H(B)_{ρ_k} − H(B|X)_{ρ_k})` ((71)). -/
noncomputable def termBBX (d : ℕ) (z : ℝ) (p : Fin d → ℝ) (k : ℕ) : ℝ :=
  pk d z k * (clHB d k p - clHBgX d k p)

/-- The region (68)-(70) for the parameter `μ = p ∈ Δ_d`:
`C + 2Q ≤ −∑ μ_i log μ_i + ∑_{k≥1} p_k(z)(H(B)_{ρ_k} − H(E|X)_{ρ_k})`,
`Q + E ≤ ∑_{k≥1} p_k(z)(H(B|X)_{ρ_k} − H(E|X)_{ρ_k})`,
`C + Q + E ≤ ∑_{k≥1} p_k(z)(H(B)_{ρ_k} − H(E|X)_{ρ_k})`. -/
noncomputable def unruhRegionCQE (d : ℕ) (z : ℝ) (p : Fin d → ℝ) : Set (ℝ × ℝ × ℝ) :=
  {x | x.1 + 2 * x.2.1 ≤ shannon p + ∑' k : ℕ, termBE d z p (k + 1) ∧
    x.2.1 + x.2.2 ≤ ∑' k : ℕ, termBXE d z p (k + 1) ∧
    x.1 + x.2.1 + x.2.2 ≤ ∑' k : ℕ, termBE d z p (k + 1)}

/-- The point (71): `(∑_k p_k(z)(H(B)_{ρ_k} − H(B|X)_{ρ_k}), ∑_k p_k(z)(H(B|X)_{ρ_k} −
H(E|X)_{ρ_k}))`. -/
noncomputable def point71 (d : ℕ) (z : ℝ) (p : Fin d → ℝ) : ℝ × ℝ :=
  (∑' k : ℕ, termBBX d z p (k + 1), ∑' k : ℕ, termBXE d z p (k + 1))

/-- The point (72): `(∑_k p_k(z)(H(B)_{ρ_k} − H(E|X)_{ρ_k}) − ∑_i μ_i log μ_i,
−∑_i μ_i log μ_i)`. -/
noncomputable def point72 (d : ℕ) (z : ℝ) (p : Fin d → ℝ) : ℝ × ℝ :=
  ((∑' k : ℕ, termBE d z p (k + 1)) + shannon p, shannon p)

/-! ## Theorem 16: the regions (86)-(88), (86) sign-corrected -/

/-- `m_{b,k} = C((k − b) + d − 2, d − 2)` (Theorem 16; Eqs. (31), (34)). -/
def mbk (d k b : ℕ) : ℕ := Nat.choose (k - b + d - 2) (d - 2)

/-- `∑_{b=1}^k m_{b,k} (b/M_k) log(b/M_k)`, the negative of the output entropy
`H(Cl_{1→k}(|1⟩⟨1|)) = −∑_b m_{b,k}(b/M_k) log(b/M_k)` (eigenvalues `b/M_k` with multiplicities
`m_{b,k}`, Eqs. (31)-(34)). -/
noncomputable def pureOutSum (d k : ℕ) : ℝ :=
  ∑ b ∈ Finset.Icc 1 k, (mbk d k b : ℝ) * ((b : ℝ) / Mk d k * Real.log ((b : ℝ) / Mk d k))

/-- Term `k` of the corrected (86): `p_k(z)(H(B)_{ρ_k} + ∑_{b=1}^k m_{b,k}(b/M_k) log(b/M_k))`. -/
noncomputable def termRP (d : ℕ) (z : ℝ) (p : Fin d → ℝ) (k : ℕ) : ℝ :=
  pk d z k * (clHB d k p + pureOutSum d k)

/-- The region (86)-(88) for the parameter `ν = p ∈ Δ_d`, with (86) sign-corrected:
`R + P ≤ ∑_k p_k(z)(H(B)_{ρ_k} + ∑_{b=1}^k m_{b,k}(b/M_k) log(b/M_k))`,
`P + S ≤ ∑_k p_k(z)(H(B|X)_{ρ_k} − H(E|X)_{ρ_k})`,
`R + P + S ≤ ∑_k p_k(z)(H(B)_{ρ_k} − H(E|X)_{ρ_k})`. -/
noncomputable def unruhRegionRPS (d : ℕ) (z : ℝ) (p : Fin d → ℝ) : Set (ℝ × ℝ × ℝ) :=
  {x | x.1 + x.2.1 ≤ ∑' k : ℕ, termRP d z p (k + 1) ∧
    x.2.1 + x.2.2 ≤ ∑' k : ℕ, termBXE d z p (k + 1) ∧
    x.1 + x.2.1 + x.2.2 ≤ ∑' k : ℕ, termBE d z p (k + 1)}

/-! ## Time-sharing regions (Figures 1 and 2, p. 14) -/

/-- **CQ time-sharing region** of a CQ capacity region `C`: sending classical information a
fraction `t` of the time at a rate `c` with `(c, 0) ∈ C` and quantum information the rest of
the time at a rate `q` with `(0, q) ∈ C`, i.e. the region under the straight line joining the
classical and quantum capacities (p. 14). -/
def timeShareCQ (C : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  {x | ∃ t ∈ Set.Icc (0 : ℝ) 1, ∃ c q : ℝ, (c, 0) ∈ C ∧ (0, q) ∈ C ∧
    0 ≤ x.1 ∧ x.1 ≤ t * c ∧ 0 ≤ x.2 ∧ x.2 ≤ (1 - t) * q}

/-- **CE time-sharing region** of a CE capacity region `C` of a qudit-input channel: mixing
purely classical transmission at a rate `c₀` with `(c₀, 0) ∈ C` and entanglement-assisted
transmission at a rate `c₁` with `(c₁, log d) ∈ C` (one dit of entanglement per channel use),
a fraction `t` of the time: `C ≤ (1 − t)c₀ + t c₁`, `E ≥ t log d` (p. 14). -/
noncomputable def timeShareCE (d : ℕ) (C : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  {x | ∃ t ∈ Set.Icc (0 : ℝ) 1, ∃ c₀ c₁ : ℝ, (c₀, 0) ∈ C ∧ (c₁, Real.log d) ∈ C ∧
    x.1 ≤ (1 - t) * c₀ + t * c₁ ∧ t * Real.log d ≤ x.2}

end QuditUnruh


