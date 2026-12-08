-- Prove2me | Definitions.hex_73.hex_22.Def_FactoredSpaceModels_FactorizingDistributions
-- name    : FactoredSpaceModels_FactorizingDistributions
-- status  : Definition
-- author  : @holgerdell
-- created : 2026-12-08T15:07:21.871724+00:00
-- url     : https://prove2.me/theorems/73225ca4-0c6d-5a50-8d99-d91d9f6caf89
-- title:
--   The space of factorizing distributions
-- statement:
--   Write $\bigtriangleup^{\otimes}(\Omega)$ for the set of probability distributions that factorize over $\Omega$. We identify each such distribution $P$ with its vector of masses $(P(\omega))_{\omega\in\Omega}\in\mathbb R^\Omega$ and equip $\bigtriangleup^{\otimes}(\Omega)$ with the relative Euclidean topology.
-- source:
--   https://arxiv.org/html/2412.02579v2#S6.SS2 (§6.2)

import Definitions.hex_ef.hex_d0.Def_FactoredSpaceModels_Probability

namespace FactoredSpaceModels

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {Ω : FactoredSpace I} [∀ i, Fintype (Ω.Factor i)]

structure FactorizingDistribution where
  pmf : PMF Ω
  factorizes : Factorizes pmf

noncomputable def FactorizingDistribution.coordinates (P : FactorizingDistribution (Ω := Ω)) :
    Ω → ℝ := fun ω => (P.pmf ω).toReal

noncomputable instance : TopologicalSpace (FactorizingDistribution (Ω := Ω)) :=
  TopologicalSpace.induced FactorizingDistribution.coordinates inferInstance

end FactoredSpaceModels


