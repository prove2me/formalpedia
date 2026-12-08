-- Prove2me | Definitions.hex_df.hex_2f.Def_ApproxDegradable_UXi
-- name    : ApproxDegradable_UXi
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:35:02.729438+00:00
-- url     : https://prove2.me/theorems/df2fb86a-ab76-52db-b676-717025939589
-- title:
--   $U_\Xi(\Phi)=\max_\rho H(F|\tilde E)_\omega$, Eq. (5)
-- statement:
--   For a channel $\Phi:A\to B$ with dilation $V:A\to B\otimes E$ and a channel $\Xi:B\to\tilde E\cong E$ with dilation $W:B\to\tilde E\otimes F$ (p. 5, Eq. (5)):
--   $$U_\Xi(\Phi)=\max_{\rho\in D(A)}H(F|\tilde E)_\omega,\qquad\omega_{E\tilde EF}=(W\otimes1)V\rho V^\dagger(W\otimes1)^\dagger,$$
--   with $H(F|\tilde E)=H(\tilde EF)-H(\tilde E)$, entropies in bits.
--
--   **Formalization Note** $W=\sum_fM_f\otimes|f\rangle_F$ is the Kraus dilation of $\Xi$ ($F$ indexed by its Kraus index). $H(F|\tilde E)$ depends only on $\omega_{\tilde EF}=\operatorname{tr}_E\omega_{E\tilde EF}=W\Phi(\rho)W^\dagger$, which is what the definition evaluates. The maximum is a real supremum over density matrices: nonempty for a nonempty input, bounded above by $\log_2|F|$, attained by compactness. On an empty input type the value is the junk $0$ (no state exists).
-- source:
--   D. Sutter, V. B. Scholz, A. Winter, R. Renner, Approximate Degradable Quantum Channels, arXiv:1412.0980v3, p. 5, Eq. (5)

import Mathlib
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel
import Definitions.hex_06.hex_80.Def_ZeroCapacityChannels_Basics
import Definitions.hex_fd.hex_e2.Def_ApproxDegradable_Channels

/-!
Sutter, Scholz, Winter, Renner, *Approximate Degradable Quantum Channels*, arXiv:1412.0980v3,
p. 5, Eq. (5): "For a channel Φ from A to B and a degrading channel Ξ from B to Ẽ ≃ E, choose
Stinespring isometric dilations V : A ↪ B ⊗ E and W : B ↪ Ẽ ⊗ F, respectively. Then, define
U_Ξ(Φ) := max_{ρ∈D(A)} {H(F|Ẽ)_ω : ω_{EẼF} = (W ⊗ 1)VρV†(W ⊗ 1)†}."
-/

open Matrix

namespace ApproxDegradable

open Classical in
/-- `U_Ξ(Φ)` of Eq. (5). `Φ = N` with dilation `V` (environment `E = N.ι`), `Ξ : B → Ẽ` a channel
into a copy of `E` with its Stinespring dilation `W = ∑_f M_f ⊗ |f⟩_F` (environment `F = Ξ.ι`).
`H(F|Ẽ)_ω = H(ẼF)_ω − H(Ẽ)_ω` depends only on the marginal
`ω_{ẼF} = tr_E[(W ⊗ 1)VρV†(W ⊗ 1)†] = W Φ(ρ) W†`, which is `stinespringState Ξ (N.apply ρ)`
(indexed by `Ẽ × F`); `ω_Ẽ` is its partial trace over `F`. The maximum over density operators is
the real supremum (the values are bounded by `log₂ |F|`). Entropies in bits. -/
noncomputable def UXi {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (N : WildeQIT.QChannel a b) (Ξ : WildeQIT.QChannel b N.ι) : ℝ :=
  ⨆ ρ : {ρ : Matrix a a ℂ // ZeroCapacityChannels.IsDensity ρ},
    (ZeroCapacityChannels.vnEntropy (stinespringState Ξ (N.apply ρ.1)) -
      ZeroCapacityChannels.vnEntropy
        (ZeroCapacityChannels.ptraceRight (stinespringState Ξ (N.apply ρ.1))))

end ApproxDegradable


