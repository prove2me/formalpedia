-- Prove2me | Definitions.hex_d0.hex_80.Def_SmithSmolinAddExt_Capacities
-- name    : SmithSmolinAddExt_Capacities
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:50:26.109025+00:00
-- url     : https://prove2.me/theorems/d0801334-3d7c-566d-b7fd-2df581092608
-- title:
--   Coherent information $I_c(\mathcal N,\varphi)$, $Q^{(1)}$, the quantum capacity $Q$, $C_p^{(1)}$ and the private capacity $C_p$
-- statement:
--   Channels are finite-dimensional, in Kraus form $\mathcal N(X)=\sum_k K_kXK_k^\dagger$, $\sum_kK_k^\dagger K_k=I$; $\hat{\mathcal N}$ is the complementary channel of the canonical isometric extension $U=\sum_kK_k\otimes|k\rangle_E$, and $S$ is the von Neumann entropy in bits.
--
--   * The **tensor power** $\mathcal N^{\otimes n}$ (Kraus operators $K_{k_1}\otimes\cdots\otimes K_{k_n}$) is the published `WildeQIT.Degradable.tensorPower`.
--   * **Coherent information** $I_c(\mathcal N,\varphi)=S(\mathcal N(\varphi))-S(\hat{\mathcal N}(\varphi))$; for a purification $|\varphi_{AB}\rangle$ this is $S(B)-S(AB)$ of $(I\otimes\mathcal N)(|\varphi_{AB}\rangle\langle\varphi_{AB}|)$, Eq. (2).
--   * $Q^{(1)}(\mathcal N)=\max_\varphi I_c(\mathcal N,\varphi)$ over density operators (Eq. (5)), written as a supremum (bounded by $\log_2|B|$, attained).
--   * **Quantum capacity** $Q(\mathcal N)=\lim_n\frac1nQ^{(1)}(\mathcal N^{\otimes n})$ (Eq. (1)), written as $\sup_{n\ge1}\frac1nQ^{(1)}(\mathcal N^{\otimes n})$, which equals the limit by superadditivity (Fekete).
--   * $C_p^{(1)}(\mathcal N)=\sup\big(I(T;B)_\omega-I(T;E)_\omega\big)$ over finite ensembles $\{p(x),|\phi_x\rangle\}$ of pure states and classical channels $p(t|x)$, with $\omega_{TBE}=\sum_{x,t}p(t|x)p(x)|t\rangle\langle t|\otimes U|\phi_x\rangle\langle\phi_x|U^\dagger$ and $I(T;C)=S(T)+S(C)-S(TC)$ (Eq. (4)); the marginals $\omega_{TB}$, $\omega_{TE}$ are built with $\mathcal N$ and $\hat{\mathcal N}$.
--   * **Private classical capacity** $C_p(\mathcal N)=\lim_n\frac1nC_p^{(1)}(\mathcal N^{\otimes n})$ (Eq. (3)), written as $\sup_{n\ge1}$ (superadditive too).
--
--   **Formalization Note** Builds on the published `WildeQIT.QChannel`, `WildeQIT.Degradable.tensorPower`, `WildeQIT.Degradable.complementaryApply`, `WildeQIT.partialTrace` and `QAlgorithms.vnEntropy`. The published `WildeQIT.Degradable.coherentInfoChannel` is the same quantity as $Q^{(1)}$ in purification form; it is not reused because the paper's results (Lemma 5, Eq. (15), Lemma 8) use $I_c(\mathcal N,\varphi)$ as a function of the input state, in the form $S(\mathcal N(\varphi))-S(\hat{\mathcal N}(\varphi))$ that the referenced Lemma 5 (`theorem_13_5_2`) uses. Every supremum is over a nonempty set bounded above whenever the input space is nonempty; no limit default is used.
-- source:
--   Smith, Smolin, Additive extensions of a quantum channel, arXiv:0712.2471v1, Section I, Eqs. (1)-(5), PDF p. 1

import Mathlib
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel
import Definitions.hex_7d.hex_f7.Def_WildeQIT_Degradable_tensorPower
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_67.hex_19.Def_WildeQIT_partialTrace
import Definitions.hex_ca.hex_f6.Def_WildeQIT_Degradable_complementaryApply
import Definitions.hex_f2.hex_89.Def_QAlgorithms_Defs_Ensemble

/-!
Smith, Smolin, *Additive extensions of a quantum channel*, arXiv:0712.2471v1, Section I,
Eqs. (1)-(5), PDF p. 1: coherent information, `Q^(1)`, the quantum capacity `Q`, the one-shot
private information `C_p^(1)` and the private classical capacity `C_p`.

Channels are the published Kraus-form `WildeQIT.QChannel` (finite types, completeness relation),
complementary channels are the published `WildeQIT.Degradable.complementaryApply` of the canonical
isometric extension, entropies are the published `QAlgorithms.vnEntropy` (bits), tensor powers
are the published `WildeQIT.Degradable.tensorPower` (Kraus operators `K_{k₁} ⊗ ⋯ ⊗ K_{kₙ}`).
-/

open Matrix

namespace SmithSmolinAddExt

open WildeQIT

open Classical in
/-- **Coherent information `I_c(N, φ)`** (Eq. (2), and its form `S(N(φ)) − S(N̂(φ))` used in
Lemma 4's proof, Eq. (17) and Eq. (34)): `S(N(φ)) − S(N̂(φ))`, `N̂` the complementary channel of the
canonical isometric extension, `S` the von Neumann entropy in bits. For a purification `|φ_AB⟩`
of `φ`, `S(N̂(φ)) = S(AB)` of `(I ⊗ N)(|φ_AB⟩⟨φ_AB|)` and `S(N(φ)) = S(B)`, so this is
`I_c((I ⊗ N)(|φ_AB⟩⟨φ_AB|))` of Eq. (2). -/
noncomputable def coherentInfo {a b : Type} [Fintype a] [Fintype b] [DecidableEq a]
    [DecidableEq b] (N : QChannel a b) (φ : Matrix a a ℂ) : ℝ :=
  QAlgorithms.vnEntropy (N.apply φ) -
    QAlgorithms.vnEntropy (WildeQIT.Degradable.complementaryApply N φ)

/-- **`Q^(1)(N) = max_φ I_c(N, φ)`** (Eq. (5)): the supremum of the coherent information over all
density operators `φ` on the input. The values are bounded above by `log₂ |b|` and the maximum is
attained (continuity on the compact set of states), so the supremum is the paper's maximum. -/
noncomputable def Q1 {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (N : QChannel a b) : ℝ :=
  ⨆ φ : {φ : Matrix a a ℂ // IsDensityOperator φ}, coherentInfo N φ.1

/-- **Quantum capacity `Q(N) = lim_n (1/n) Q^(1)(N^{⊗n})`** (Eq. (1)), encoded as
`sup_{n ≥ 1} (1/n) Q^(1)(N^{⊗n})`: the sequence `Q^(1)(N^{⊗n})` is superadditive (product inputs)
and bounded by `n log₂ |b|`, so by Fekete's lemma the limit exists and equals this supremum. -/
noncomputable def Qcap {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (N : QChannel a b) : ℝ :=
  ⨆ n : ℕ, Q1 (WildeQIT.Degradable.tensorPower N (n + 1)) / ((n : ℝ) + 1)

/-- The data of the optimization in Eq. (4): a finite ensemble `{p(x), |ϕ_x⟩}` of pure input states,
`x ∈ X = Fin m`, and a classical channel `p(t|x)` from `X` to `T = Fin k`. Both alphabets have
arbitrary finite size. -/
structure PrivEnsemble (a : Type) [Fintype a] where
  /-- Size of the alphabet `X`. -/
  m : ℕ
  /-- Size of the alphabet `T`. -/
  k : ℕ
  /-- The distribution `p(x)`. -/
  p : Fin m → ℝ
  p_nonneg : ∀ x, 0 ≤ p x
  p_sum : ∑ x, p x = 1
  /-- The pure states `|ϕ_x⟩`. -/
  ϕ : Fin m → EuclideanSpace ℂ a
  ϕ_norm : ∀ x, ‖ϕ x‖ = 1
  /-- The classical channel `p(t|x)`. -/
  W : Fin m → Fin k → ℝ
  W_nonneg : ∀ x t, 0 ≤ W x t
  W_sum : ∀ x, ∑ t, W x t = 1

/-- The rank-one projector `|ϕ⟩⟨ϕ|`. -/
def ketBra {a : Type} (ϕ : EuclideanSpace ℂ a) : Matrix a a ℂ :=
  Matrix.of fun i j => ϕ i * star (ϕ j)

/-- The classical-quantum state `Σ_{x,t} p(t|x) p(x) |t⟩⟨t| ⊗ Φ(|ϕ_x⟩⟨ϕ_x|)` on `T ⊗ C`. With
`Φ = N` it is the marginal `ω_TB` of the state `ω` of Eq. (4) (`Tr_E U|ϕ⟩⟨ϕ|U† = N(|ϕ⟩⟨ϕ|)`), with
`Φ = N̂` the marginal `ω_TE`. -/
noncomputable def cqState {a c : Type} [Fintype a] (e : PrivEnsemble a)
    (Φ : Matrix a a ℂ → Matrix c c ℂ) : Matrix (Fin e.k × c) (Fin e.k × c) ℂ :=
  Matrix.of fun i j =>
    if i.1 = j.1 then ∑ x, ((e.W x i.1 * e.p x : ℝ) : ℂ) * Φ (ketBra (e.ϕ x)) i.2 j.2 else 0

/-- Mutual information `I(T; C)_ω = S(T) + S(C) − S(TC)` of a state on `T ⊗ C` (PDF p. 1). -/
noncomputable def mutualInfo {t c : Type} [Fintype t] [DecidableEq t] [Fintype c] [DecidableEq c]
    (ω : Matrix (t × c) (t × c) ℂ) : ℝ :=
  QAlgorithms.vnEntropy (WildeQIT.partialTraceRight ω) +
    QAlgorithms.vnEntropy (WildeQIT.partialTraceLeft ω) - QAlgorithms.vnEntropy ω

open Classical in
/-- The objective `I(T; B)_ω − I(T; E)_ω` of Eq. (4) for one ensemble and classical channel,
`U` the canonical isometric extension of `N` (environment `N.ι`). -/
noncomputable def privValue {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (N : QChannel a b) (e : PrivEnsemble a) : ℝ :=
  mutualInfo (cqState e N.apply) -
    mutualInfo (cqState e (WildeQIT.Degradable.complementaryApply N))

/-- **`C_p^(1)(N)`** (Eq. (4)): the supremum of `I(T; B)_ω − I(T; E)_ω` over finite ensembles of pure
states and classical channels `X → T`. Bounded above by `log₂ |b|`. -/
noncomputable def Cp1 {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (N : QChannel a b) : ℝ :=
  ⨆ e : PrivEnsemble a, privValue N e

/-- **Private classical capacity `C_p(N) = lim_n (1/n) C_p^(1)(N^{⊗n})`** (Eq. (3)), encoded as
`sup_{n ≥ 1} (1/n) C_p^(1)(N^{⊗n})`: `C_p^(1)(N^{⊗n})` is superadditive (product ensembles) and
bounded by `n log₂ |b|`, so by Fekete's lemma the limit exists and equals this supremum. -/
noncomputable def Cp {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (N : QChannel a b) : ℝ :=
  ⨆ n : ℕ, Cp1 (WildeQIT.Degradable.tensorPower N (n + 1)) / ((n : ℝ) + 1)

end SmithSmolinAddExt


