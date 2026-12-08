-- Prove2me | Definitions.hex_c0.hex_7a.Def_WitnessExpansion_Framework
-- name    : WitnessExpansion_Framework
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T11:44:24.861807+00:00
-- url     : https://prove2.me/theorems/c07a7f01-86e5-5f8e-b6a3-cd4411ba1007
-- title:
--   Witness-expansion framework: Haar measure on compact subgroups of $U(D)$, WE $\alpha$-norms, thresholds, free robustness, probabilistic witness ensembles, permutation operators
-- statement:
--   States are density matrices on a finite system $D$ (positive semidefinite, trace one). For a seed operator $O$ and a subgroup $G$ of the unitary group $U(D)$, $\mu_G$ (`haarProb G`) is the normalized Haar measure of $G$ (of its closure, which is $G$ for every group of the paper), as a probability measure on $U(D)$.
--
--   * `wexp O U ρ` $=\mathrm{Re}\,\mathrm{Tr}(U^\dagger OU\rho)$.
--   * `weMoment O G α ρ` $=\int_G \mathrm{Tr}(U^\dagger OU\rho)^\alpha\,d\mu_G(U)$ for $\alpha\in\mathbb N$, which is $\|\rho\|^\alpha_{O,G,\alpha}=\mathrm{Tr}(\mathbb E_U[U^{\dagger\otimes\alpha}O^{\otimes\alpha}U^{\otimes\alpha}]\rho^{\otimes\alpha})$ of Eq. (9); `weNorm` $=\|\rho\|_{O,G,\alpha}$ is its $1/\alpha$ power.
--   * `weMomentR`, `weNormR`: the same for real $\alpha$ (Eq. (8)), for positive semidefinite seeds; `weNormInf` is the $\alpha=\infty$ value, the essential supremum of $U\mapsto\mathrm{Tr}(U^\dagger OU\rho)$ (Eq. (5)).
--   * `weThreshold O G α F` $=C_{O,G,\alpha}=\sup_{\sigma\in F}\|\sigma\|_{O,G,\alpha}$ (criterion (⋆)); `weThresholdR`, `weThresholdInf` likewise.
--   * `standardize W` $=\tilde W=I-W/\|W\|_\infty$ (Eq. (1), spectral norm); `IsResourceWitness F W`; `IsFreeUnitaryGroup F G` ($U\sigma U^\dagger\in F$).
--   * `robustness F ρ` $=R(\rho)=\inf\{t\ge0\mid\exists\tau\in F,\ (\rho+t\tau)/(1+t)\in F\}$ (Eq. (13)) in $[0,+\infty]$, $\inf\emptyset=+\infty$.
--   * `WitnessEnsemble D F`: a probability space $(\Omega,\mu)$ with a measurable family of resource witnesses $W_m$ (Appendix A); `stdW`, `fval` $=f_\rho(m)=\mathrm{Tr}(\tilde W_m\rho)$, `lpNorm α` $=\|f_\rho\|_{L^\alpha(\mu)}$, `linfNorm` $=\|f_\rho\|_{L^\infty(\mu)}$ (essential supremum), thresholds `threshold α`, `thresholdInf` (A4), detected sets `detected α`, `detectedInf` (A5), `singleDetected m` $=D_m$, `essDetected` $=D_{\rm ess}$ (A14).
--   * `tensorPow A ℓ` $=A^{\otimes\ell}$ on $(\mathrm{Fin}\,\ell\to D)$ and `permOp π` $=P^{(\ell)}_\pi$ with $P_\pi(v_1\otimes\cdots\otimes v_\ell)=v_{\pi^{-1}(1)}\otimes\cdots\otimes v_{\pi^{-1}(\ell)}$ (Eq. (26)/(C14)).
--
--   **Formalization Note.** The $\alpha$-copy form (9) is encoded by the integral of the $\alpha$-th power, equal because $\mathrm{Tr}(A^{\otimes\alpha}B^{\otimes\alpha})=\mathrm{Tr}(AB)^\alpha$. Integrands are continuous on the compact group $U(D)$, hence integrable. Thresholds are real `sSup`s; every use takes a nonempty set of states, on which the norms are bounded by $\|O\|$.
-- source:
--   arXiv:2606.27105v1, Section II, Eqs. (1)-(13), (⋆), pp. 3-5; Appendix A, Eqs. (A1)-(A5), (A14), pp. 20-21; Eq. (26)/(C14)

import Mathlib

set_option autoImplicit false

open Matrix MeasureTheory
open scoped ComplexOrder

noncomputable section

/-!
# Witness expansion: the general framework (Section II and Appendix A)

Tang, Zhu, Zhang, Eisert, Liu, Roth, Gühne, Wang, Liu, *Witness expansion: A unified framework for
analytical and measurable mixed-state resource detection*, arXiv:2606.27105v1, Section II
(pp. 3-6, Eqs. (1)-(16)) and Appendix A (pp. 20-24, Eqs. (A1)-(A39)).

A finite-dimensional system is a finite index type `D`; operators are `Matrix D D ℂ`; states
(density matrices) are positive semidefinite with unit trace.

* **Haar measure.** The unitary group `U(D)` is compact (`instCompactUnitaryGroup`) and carries its
  Borel σ-algebra. For a subgroup `G` of `U(D)`, `haarProb G` is the normalized Haar measure of the
  compact group `Ḡ` (the closure of `G`; every group of the paper is closed, so `Ḡ = G`), pushed
  forward to `U(D)`. It is a probability measure supported on `Ḡ`.
* **WE α-norm.** For a seed operator `O` and `U ∈ G` the witness expectation is
  `wexp O U ρ = Re Tr(U† O U ρ)` (Eq. (8)). For `α ∈ ℕ`:
  `weMoment O G α ρ = ∫_G Tr(U†OUρ)^α dμ_G`, which equals `Tr(E_U[U^{†⊗α} O^{⊗α} U^{⊗α}] ρ^{⊗α})` of
  Eq. (9) because `Tr(A^{⊗α} B^{⊗α}) = Tr(AB)^α`, and `weNorm = weMoment^{1/α}` (‖ρ‖_{O,G,α}).
  For real `α` (Eq. (8), positive semidefinite seeds) `weMomentR`/`weNormR` use `Real.rpow`; the
  base is `≥ 0` for positive semidefinite seeds and states. `weNormInf` is the `α = ∞` value, the
  essential supremum of `U ↦ Tr(U†OUρ)` (Eq. (5)).
* **Threshold.** `weThreshold O G α F = sup_{σ ∈ F} ‖σ‖_{O,G,α}` (criterion (⋆)); `weThresholdR`
  and `weThresholdInf` likewise. In every use `F` is a nonempty set of states, on which the norms
  are bounded (`|Tr(U†OUσ)| ≤ ‖O‖`), so the real `sSup` is the true supremum.
* **Free robustness** `R(ρ)` (Eq. (13)) is valued in `EReal` with `inf ∅ = +∞`.
* **Probabilistic witness ensembles** (Appendix A, Eqs. (A1)-(A5), (A14)): `WitnessEnsemble D F`,
  the standardized witnesses `W̃_m = I − W_m/‖W_m‖_∞` (spectral norm), `f_ρ(m) = Tr(W̃_m ρ)`, its
  `L^α(μ)` norm for real `α ≥ 1` and its `L^∞(μ)` norm (essential supremum), thresholds `C_α`, the
  detected sets `D_α`, the single-witness sets `D_m` and the essential union `D_ess`.
* **Tensor powers and permutation operators** on `ℓ` copies (Eq. (26)/(C14)), shared by
  Sections IV and VI: `tensorPow ρ ℓ` is `ρ^{⊗ℓ}` on `(Fin ℓ → D)` and `permOp π` is `P^{(ℓ)}_π` with
  `P_π(v_1 ⊗ ⋯ ⊗ v_ℓ) = v_{π⁻¹(1)} ⊗ ⋯ ⊗ v_{π⁻¹(ℓ)}`.
-/

namespace WitnessExpansion

variable {D : Type} [Fintype D] [DecidableEq D]

/-! ## States -/

/-- A density matrix: positive semidefinite with unit trace. -/
def IsState (ρ : Matrix D D ℂ) : Prop := ρ.PosSemidef ∧ ρ.trace = 1

/-- The set `D(H)` of density matrices. -/
def States (D : Type) [Fintype D] [DecidableEq D] : Set (Matrix D D ℂ) := {ρ | IsState ρ}

/-- A unit vector `‖ψ‖ = 1`. -/
def IsUnitVec (ψ : D → ℂ) : Prop := star ψ ⬝ᵥ ψ = 1

/-- The rank-one operator `|ψ⟩⟨ψ|`. -/
def proj (ψ : D → ℂ) : Matrix D D ℂ := vecMulVec ψ (star ψ)

/-- `ρ` is a pure state `|ψ⟩⟨ψ|` for a unit vector `ψ`. -/
def IsPureState (ρ : Matrix D D ℂ) : Prop := ∃ ψ : D → ℂ, IsUnitVec ψ ∧ ρ = proj ψ

/-- The expectation value `⟨ψ|X|ψ⟩`. -/
def expect (X : Matrix D D ℂ) (ψ : D → ℂ) : ℂ := star ψ ⬝ᵥ (X *ᵥ ψ)

/-- The spectral (operator) norm `‖W‖_∞` of a matrix, as an operator on `ℓ²(D)`. -/
def specNorm (W : Matrix D D ℂ) : ℝ := ‖Matrix.toEuclideanCLM (n := D) (𝕜 := ℂ) W‖

/-- The standardized witness `W̃ = I − W/‖W‖_∞` (Eq. (1)). -/
def standardize (W : Matrix D D ℂ) : Matrix D D ℂ := 1 - ((specNorm W)⁻¹ : ℂ) • W

/-- `W` is a resource witness for the free set `F` (p. 3): Hermitian, `Tr(Wσ) ≥ 0` for every free
state `σ`, and `Tr(Wρ) < 0` for at least one state `ρ` (which is then resourceful). -/
def IsResourceWitness (F : Set (Matrix D D ℂ)) (W : Matrix D D ℂ) : Prop :=
  W.IsHermitian ∧ (∀ σ ∈ F, 0 ≤ (W * σ).trace.re) ∧ ∃ ρ, IsState ρ ∧ (W * ρ).trace.re < 0

/-! ## The unitary group and its Haar measures -/

/-- The unitary group of a finite-dimensional Hilbert space is compact. -/
instance instCompactUnitaryGroup : CompactSpace (unitaryGroup D ℂ) := by
  refine isCompact_iff_compactSpace.mp ?_
  have hK : IsCompact (Set.univ.pi fun _ : D => Set.univ.pi fun _ : D => Metric.closedBall (0 : ℂ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have hC : IsClosed ((unitaryGroup D ℂ : Set (Matrix D D ℂ))) := by
    have : ((unitaryGroup D ℂ : Set (Matrix D D ℂ))) = {A | star A * A = 1} := by
      ext A; exact Matrix.mem_unitaryGroup_iff'
    rw [this]
    exact isClosed_eq (continuous_star.matrix_mul continuous_id) continuous_const
  refine hK.of_isClosed_subset hC ?_
  intro U hU i _ j _
  simpa using entry_norm_bound_of_unitary hU i j

/-- The Borel σ-algebra on the unitary group. -/
instance instMeasurableUnitaryGroup : MeasurableSpace (unitaryGroup D ℂ) := borel _

instance instBorelUnitaryGroup : BorelSpace (unitaryGroup D ℂ) := ⟨rfl⟩

/-- The closure of a subgroup of `U(D)` is compact. -/
instance instCompactClosure (G : Subgroup (unitaryGroup D ℂ)) : CompactSpace G.topologicalClosure :=
  isCompact_iff_compactSpace.mp G.isClosed_topologicalClosure.isCompact

/-- The normalized Haar measure `μ_G` of a (compact) subgroup `G ≤ U(D)`, as a probability measure
on `U(D)`: Mathlib's Haar measure of the compact group `Ḡ` normalized to total mass one, pushed
forward along the inclusion. For the closed subgroups of the paper `Ḡ = G`; for a finite group it
is the uniform average. -/
def haarProb (G : Subgroup (unitaryGroup D ℂ)) : Measure (unitaryGroup D ℂ) :=
  (Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts G.topologicalClosure)).map Subtype.val

/-! ## The WE α-norm and the threshold (Eqs. (8), (9), (⋆)) -/

/-- The witness expectation `Tr(U† O U ρ)` (real part; it is real for Hermitian `O`, `ρ`). -/
def wexp (O : Matrix D D ℂ) (U : unitaryGroup D ℂ) (ρ : Matrix D D ℂ) : ℝ :=
  (star (U : Matrix D D ℂ) * O * (U : Matrix D D ℂ) * ρ).trace.re

/-- `‖ρ‖^α_{O,G,α} = E_{U∼μ_G}[Tr(U†OUρ)^α]` for `α ∈ ℕ` (Eq. (9), natural power). -/
def weMoment (O : Matrix D D ℂ) (G : Subgroup (unitaryGroup D ℂ)) (α : ℕ)
    (ρ : Matrix D D ℂ) : ℝ :=
  ∫ U, (wexp O U ρ) ^ α ∂(haarProb G)

/-- The WE α-norm `‖ρ‖_{O,G,α} = (E_U[Tr(U†OUρ)^α])^{1/α}`, `α ∈ ℕ₊` (Eq. (9)). The moment is
`≥ 0` for positive semidefinite seeds and for even `α`. -/
def weNorm (O : Matrix D D ℂ) (G : Subgroup (unitaryGroup D ℂ)) (α : ℕ)
    (ρ : Matrix D D ℂ) : ℝ :=
  weMoment O G α ρ ^ ((α : ℝ)⁻¹)

/-- The real-order moment `∫_G Tr(U†OUρ)^α dμ_G` of Eq. (8), `α ∈ ℝ` (positive semidefinite
seeds, so the base is nonnegative on states). -/
def weMomentR (O : Matrix D D ℂ) (G : Subgroup (unitaryGroup D ℂ)) (α : ℝ)
    (ρ : Matrix D D ℂ) : ℝ :=
  ∫ U, (wexp O U ρ) ^ α ∂(haarProb G)

/-- The real-order WE norm `(∫_G Tr(U†OUρ)^α dμ_G)^{1/α}` of Eq. (8). -/
def weNormR (O : Matrix D D ℂ) (G : Subgroup (unitaryGroup D ℂ)) (α : ℝ)
    (ρ : Matrix D D ℂ) : ℝ :=
  weMomentR O G α ρ ^ α⁻¹

/-- The `α = ∞` WE norm: the essential supremum of `U ↦ Tr(U†OUρ)` under `μ_G` (Eq. (5)). -/
def weNormInf (O : Matrix D D ℂ) (G : Subgroup (unitaryGroup D ℂ)) (ρ : Matrix D D ℂ) : ℝ :=
  essSup (fun U => wexp O U ρ) (haarProb G)

/-- The threshold `C_{O,G,α} = sup_{σ ∈ F} ‖σ‖_{O,G,α}` of criterion (⋆), `α ∈ ℕ₊`. -/
def weThreshold (O : Matrix D D ℂ) (G : Subgroup (unitaryGroup D ℂ)) (α : ℕ)
    (F : Set (Matrix D D ℂ)) : ℝ :=
  sSup ((fun σ => weNorm O G α σ) '' F)

/-- The threshold for real `α` (Eq. (8)). -/
def weThresholdR (O : Matrix D D ℂ) (G : Subgroup (unitaryGroup D ℂ)) (α : ℝ)
    (F : Set (Matrix D D ℂ)) : ℝ :=
  sSup ((fun σ => weNormR O G α σ) '' F)

/-- The threshold for `α = ∞`. -/
def weThresholdInf (O : Matrix D D ℂ) (G : Subgroup (unitaryGroup D ℂ))
    (F : Set (Matrix D D ℂ)) : ℝ :=
  sSup ((fun σ => weNormInf O G σ) '' F)

/-- `G` consists of free unitaries: `UσU† ∈ F` for every `U ∈ G` and `σ ∈ F` (p. 4, Eq. (6)). -/
def IsFreeUnitaryGroup (F : Set (Matrix D D ℂ)) (G : Subgroup (unitaryGroup D ℂ)) : Prop :=
  ∀ U ∈ G, ∀ σ ∈ F, (U : Matrix D D ℂ) * σ * star (U : Matrix D D ℂ) ∈ F

/-! ## Free robustness (Eq. (13)) -/

/-- The free robustness `R(ρ) = inf{t ≥ 0 | ∃ τ ∈ F, (ρ + tτ)/(1+t) ∈ F}` (Eq. (13)), in
`EReal` with `inf ∅ = +∞`. -/
def robustness (F : Set (Matrix D D ℂ)) (ρ : Matrix D D ℂ) : EReal :=
  sInf ((fun t : ℝ => (t : EReal)) ''
    {t : ℝ | 0 ≤ t ∧ ∃ τ ∈ F, (((1 + t)⁻¹ : ℝ) : ℂ) • (ρ + (t : ℂ) • τ) ∈ F})

/-! ## Probabilistic witness ensembles (Appendix A) -/

/-- A probabilistic witness ensemble for the free set `F` (p. 20): a probability space `(Ω, μ)` and
a measurable family `m ↦ W_m` of resource witnesses (`Tr(W_mσ) ≥ 0` on `F`, `Tr(W_mρ) < 0` for some
state `ρ ∉ F`). -/
structure WitnessEnsemble (D : Type) [Fintype D] [DecidableEq D] (F : Set (Matrix D D ℂ)) where
  /-- the index space `Ω` -/
  Ω : Type
  /-- its σ-algebra -/
  mΩ : MeasurableSpace Ω
  /-- the probability measure `μ` -/
  μ : @Measure Ω mΩ
  isProb : @IsProbabilityMeasure Ω mΩ μ
  /-- the witnesses `W_m` -/
  W : Ω → Matrix D D ℂ
  measurable_W : ∀ i j, @Measurable Ω ℂ mΩ _ (fun m => W m i j)
  hermitian_W : ∀ m, (W m).IsHermitian
  nonneg_free : ∀ m, ∀ σ ∈ F, 0 ≤ (W m * σ).trace.re
  detects : ∀ m, ∃ ρ, IsState ρ ∧ ρ ∉ F ∧ (W m * ρ).trace.re < 0

namespace WitnessEnsemble

variable {F : Set (Matrix D D ℂ)} (E : WitnessEnsemble D F)

/-- The standardized witness `W̃_m = I − W_m/‖W_m‖_∞`. -/
def stdW (m : E.Ω) : Matrix D D ℂ := standardize (E.W m)

/-- `f_ρ(m) = Tr(W̃_m ρ)` (Eq. (A1)). -/
def fval (ρ : Matrix D D ℂ) (m : E.Ω) : ℝ := (E.stdW m * ρ).trace.re

/-- `‖f_ρ‖_{L^α(μ)} = (∫_Ω Tr(W̃_mρ)^α dμ)^{1/α}` for real `α ≥ 1` (Eq. (A2)). -/
def lpNorm (α : ℝ) (ρ : Matrix D D ℂ) : ℝ :=
  (@integral E.Ω ℝ _ _ E.mΩ E.μ (fun m => (E.fval ρ m) ^ α)) ^ α⁻¹

/-- `‖f_ρ‖_{L^∞(μ)} = esssup_m Tr(W̃_mρ)` (Eq. (A3)). -/
def linfNorm (ρ : Matrix D D ℂ) : ℝ := @essSup E.Ω ℝ _ E.mΩ (E.fval ρ) E.μ

/-- `C_α = sup_{σ ∈ F} ‖f_σ‖_{L^α(μ)}` (Eq. (A4)), real `α ≥ 1`. -/
def threshold (α : ℝ) : ℝ := sSup ((fun σ => E.lpNorm α σ) '' F)

/-- `C_∞ = sup_{σ ∈ F} ‖f_σ‖_{L^∞(μ)}` (Eq. (A4), `α = ∞`). -/
def thresholdInf : ℝ := sSup ((fun σ => E.linfNorm σ) '' F)

/-- `D_α = {ρ | ‖f_ρ‖_{L^α} > C_α}` (Eq. (A5)), over states. -/
def detected (α : ℝ) : Set (Matrix D D ℂ) := {ρ | IsState ρ ∧ E.threshold α < E.lpNorm α ρ}

/-- `D_∞ = {ρ | ‖f_ρ‖_{L^∞} > C_∞}` (Eq. (A5), `α = ∞`), over states. -/
def detectedInf : Set (Matrix D D ℂ) := {ρ | IsState ρ ∧ E.thresholdInf < E.linfNorm ρ}

/-- `D_m = {ρ | Tr(W_mρ) < 0}` (p. 21), over states. -/
def singleDetected (m : E.Ω) : Set (Matrix D D ℂ) := {ρ | IsState ρ ∧ (E.W m * ρ).trace.re < 0}

/-- `D_ess = {ρ | μ({m | ρ ∈ D_m}) > 0}` (Eq. (A14)). -/
def essDetected : Set (Matrix D D ℂ) :=
  {ρ | IsState ρ ∧ 0 < E.μ {m | ρ ∈ E.singleDetected m}}

end WitnessEnsemble

/-! ## Tensor powers and permutation operators (Eq. (26), (C14)) -/

/-- The tensor power `A^{⊗ℓ}` on `(Fin ℓ → D)`, copy `i` in coordinate `i`. -/
def tensorPow (A : Matrix D D ℂ) (ℓ : ℕ) : Matrix (Fin ℓ → D) (Fin ℓ → D) ℂ :=
  fun x y => ∏ i, A (x i) (y i)

/-- The permutation operator `P^{(ℓ)}_π(v_1 ⊗ ⋯ ⊗ v_ℓ) = v_{π⁻¹(1)} ⊗ ⋯ ⊗ v_{π⁻¹(ℓ)}`
(Eq. (26)/(C14)): its matrix entry at `(x, y)` is `1` iff `x i = y (π⁻¹ i)` for all `i`. -/
def permOp {ℓ : ℕ} (π : Equiv.Perm (Fin ℓ)) : Matrix (Fin ℓ → D) (Fin ℓ → D) ℂ :=
  fun x y => if x = y ∘ π.symm then 1 else 0

end WitnessExpansion


