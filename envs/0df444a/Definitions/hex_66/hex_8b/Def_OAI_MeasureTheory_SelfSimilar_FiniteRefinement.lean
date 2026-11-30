-- Prove2me | Definitions.hex_66.hex_8b.Def_OAI_MeasureTheory_SelfSimilar_FiniteRefinement
-- name    : OAI_MeasureTheory_SelfSimilar_FiniteRefinement
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-10-19T02:54:31.255117+00:00
-- url     : https://prove2.me/theorems/668b6619-6aa7-494e-a262-07ee8ac7d91c
-- title:
--   Cell means for refining partitions
-- statement:
--   These notions belong to a formal proof of the dimension formula for self-similar measures on the line. Let $f_i(x)=r_ix+b_i$ with $0<|r_i|<1$ and weights $w_i>0$ summing to $1$, and let $\mu=\sum_iw_i\,(f_i)_*\mu$ be the self-similar probability measure. The formula states $\underline{\dim}_H\mu=\min(1,h/\chi)$. Here $h$ is the entropy rate of the random walk on composed affine maps, with exact overlaps allowed, $\chi=-\sum_iw_i\log_2|r_i|$ is the Lyapunov exponent, and $\underline{\dim}_H\mu$ is the infimum of $\dim_HE$ over sets of positive measure. The proof identifies the dimension with an exponent of the symbolic coding, compares entropies of $\mu$ on dyadic grids, and rules out a strict gap by an entropy-increase argument for convolutions.
--
--   1. **Cell mean.** For weights $p$, a function $v$ and an observable $g$, the conditional mean of $v$ on the cell $g=b$:
--   $$
--   \bar v(b)=\sum_a\frac{p(a)\,[g(a)=b]}{m_g(b)}\,v(a).
--   $$
--   These are used to compare the entropy of a refinement with that of the coarser partition through the variation of $v$ inside cells.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/MeasureTheory/SelfSimilar/FiniteRefinement.lean

-- Generated from openai/math@1581d4c lean/OAI/MeasureTheory/SelfSimilar/FiniteRefinement.lean by skeleton subtraction
-- (upload_full_project.md Phase 3): Definitions bundle for the SelfSimilar mission closure.
-- Kept: reachable definitions/instances and the theorems their bodies or the node statements cite.
-- Project imports rewritten to platform modules; otherwise byte-identical to the source.
import Mathlib
import Definitions.hex_8d.hex_be.Def_SelfSimilar
import Definitions.hex_ea.hex_a1.Def_OAI_MeasureTheory_SelfSimilar_Basic
import Definitions.hex_46.hex_f6.Def_OAI_MeasureTheory_SelfSimilar_FiniteEntropy
import Definitions.hex_05.hex_3b.Def_OAI_MeasureTheory_SelfSimilar_FiniteDistribution
import Definitions.hex_f0.hex_16.Def_OAI_MeasureTheory_SelfSimilar_MeasureEntropy
import Definitions.hex_53.hex_8f.Def_OAI_MeasureTheory_SelfSimilar_RandomGrid
import Definitions.hex_9c.hex_5a.Def_OAI_MeasureTheory_SelfSimilar_Boundary
import Definitions.hex_94.hex_34.Def_OAI_MeasureTheory_SelfSimilar_TranslationGain
import Definitions.hex_3e.hex_ec.Def_OAI_MeasureTheory_SelfSimilar_FairPairs
import Definitions.hex_e5.hex_0d.Def_OAI_MeasureTheory_SelfSimilar_ProductLaw
import Definitions.hex_d3.hex_09.Def_OAI_MeasureTheory_SelfSimilar_GridCoupling

-- Lean 4.33.1 equivalents of the upstream Lean 4.34 theorem names.
namespace OAI

universe uα uβ uγ

section
open scoped BigOperators ENNReal
open MeasureTheory
namespace EntropyRateDimension
namespace FiniteRefinement

open FiniteEntropy

variable {α : Type uα} {β : Type uβ} [Fintype α] [DecidableEq β]

noncomputable def cellMean (p : α → ℝ) (v : α → ℝ) (g : α → β) (b : β) : ℝ :=
  ∑ a, ((if g a = b then p a else 0) / mass Finset.univ p g b) * v a

end FiniteRefinement

end EntropyRateDimension
end

end OAI


