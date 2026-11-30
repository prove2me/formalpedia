-- Prove2me | Definitions.hex_e5.hex_0d.Def_OAI_MeasureTheory_SelfSimilar_ProductLaw
-- name    : OAI_MeasureTheory_SelfSimilar_ProductLaw
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-10-19T02:48:39.89634+00:00
-- url     : https://prove2.me/theorems/e50d62e6-350a-47c0-86ca-3894d0f396fd
-- title:
--   Product weights and coordinatewise conditioning
-- statement:
--   These notions belong to a formal proof of the dimension formula for self-similar measures on the line. Let $f_i(x)=r_ix+b_i$ with $0<|r_i|<1$ and weights $w_i>0$ summing to $1$, and let $\mu=\sum_iw_i\,(f_i)_*\mu$ be the self-similar probability measure. The formula states $\underline{\dim}_H\mu=\min(1,h/\chi)$. Here $h$ is the entropy rate of the random walk on composed affine maps, with exact overlaps allowed, $\chi=-\sum_iw_i\log_2|r_i|$ is the Lyapunov exponent, and $\underline{\dim}_H\mu$ is the infimum of $\dim_HE$ over sets of positive measure. The proof identifies the dimension with an exponent of the symbolic coding, compares entropies of $\mu$ on dyadic grids, and rules out a strict gap by an entropy-increase argument for convolutions.
--
--   For coordinate laws $p_i$ on a finite set:
--
--   1. **Product weight.** $p(x)=\prod_ip_i(x_i)$.
--   2. **Cell masses.** For coordinate observables $g_i$ and a cell $c$, $m_i(c)=\sum_{a:\,g_i(a)=c_i}p_i(a)$.
--   3. **Conditional laws.** The law of coordinate $i$ conditioned on its cell,
--   $$
--   p_i(a\mid c)=\frac{p_i(a)\,[g_i(a)=c_i]}{m_i(c)} .
--   $$
--   Conditioning a product law on a product of cells gives the product of the conditional laws.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/MeasureTheory/SelfSimilar/ProductLaw.lean

-- Generated from openai/math@1581d4c lean/OAI/MeasureTheory/SelfSimilar/ProductLaw.lean by skeleton subtraction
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

-- Lean 4.33.1 equivalents of the upstream Lean 4.34 theorem names.
namespace OAI

universe uι uα uβ uγ

section
open scoped BigOperators ENNReal
open MeasureTheory
namespace EntropyRateDimension
namespace ProductLaw

variable {ι : Type uι} {α : Type uα} [Fintype ι] [DecidableEq ι] [Fintype α]

noncomputable def weight (p : ι → α → ℝ) (x : ι → α) : ℝ := ∏ i, p i (x i)

variable {β : Type uβ} [DecidableEq β]

noncomputable def cellMass (p : ι → α → ℝ) (g : ι → α → β) (c : ι → β) (i : ι) : ℝ :=
  ∑ a, if g i a = c i then p i a else 0

noncomputable def conditional (p : ι → α → ℝ) (g : ι → α → β) (c : ι → β) (i : ι) (a : α) : ℝ :=
  (if g i a = c i then p i a else 0) / cellMass p g c i

end ProductLaw

end EntropyRateDimension
end

end OAI


