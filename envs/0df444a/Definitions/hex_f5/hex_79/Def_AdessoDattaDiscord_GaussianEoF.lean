-- Prove2me | Definitions.hex_f5.hex_79.Def_AdessoDattaDiscord_GaussianEoF
-- name    : AdessoDattaDiscord_GaussianEoF
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T08:41:30.014216+00:00
-- url     : https://prove2.me/theorems/f579c6f1-2a5e-5c8d-961c-8a0f3637ef62
-- title:
--   Gaussian entanglement of formation $\mathcal E_G$ across mode $A$ and the remaining modes
-- statement:
--   For a CM $\sigma$ of $n+1$ modes, with party $A$ the mode $0$,
--   $$\mathcal E_G(\sigma)=\inf\{f(\sqrt{\det\alpha'})\ :\ \sigma'\text{ a pure CM},\ \sigma'\le\sigma\},$$
--   where $\sigma'\le\sigma$ means $\sigma-\sigma'$ is positive semidefinite and $\alpha'$ is the block of mode $A$ of $\sigma'$. For two modes this is the formula of p. 3, $\inf_{\sigma'_{AB}\le\sigma_{AB},\ \det\sigma'_{AB}=1}f(\sqrt{\det\alpha'})$. For three modes $(A,S,T)$ it is the Gaussian EoF across $A\,|\,ST$.
--
--   **Formalization Note** The infimum is a real `sInf`; for a physical $\sigma$ the set is nonempty (Williamson: $\sigma\ge SS^T$) and bounded below by $0$.
-- source:
--   G. Adesso, A. Datta, Quantum versus classical correlations in Gaussian states, arXiv:1003.4979v2, Gaussian entanglement of formation, p. 3; p. 4 (bipartition A × (ST))

import Mathlib
import Definitions.hex_c3.hex_24.Def_AdessoDattaDiscord_CovarianceMatrix
import Definitions.hex_55.hex_d2.Def_AdessoDattaDiscord_GaussianDiscord

/-!
# Gaussian entanglement of formation across mode `A` | the other modes

Adesso, Datta, arXiv:1003.4979v2, p. 3 (two modes) and p. 4 (bipartition `A × (ST)`).

`gaussianEoF σ = ℰ_G(σ) = inf {f(√det α') | σ' pure CM, σ' ≤ σ}`, where `σ' ≤ σ` is the Loewner
order (`σ − σ'` positive semidefinite) and `α'` is the block of mode `A = 0` of `σ'`. For two
modes this is the p. 3 formula `inf_{σ'_AB ≤ σ_AB, det σ'_AB = 1} f(√det α')`; for three modes
`(A, S, T)` it is the Gaussian EoF across `A | ST`.
-/

noncomputable section

namespace AdessoDattaDiscord

open Matrix

/-- `ℰ_G(σ) = inf {f(√det α') | σ' pure, σ' ≤ σ}`, `α'` the block of mode `0` (party `A`). -/
def gaussianEoF {n : ℕ} (σ : CM (n + 1)) : ℝ :=
  sInf {x | ∃ σ' : CM (n + 1), IsPure σ' ∧ (σ - σ').PosSemidef ∧
    x = entropyF (Real.sqrt (block σ' 0 0).det)}

end AdessoDattaDiscord


