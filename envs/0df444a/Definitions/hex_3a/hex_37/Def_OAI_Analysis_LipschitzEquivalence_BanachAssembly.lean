-- Prove2me | Definitions.hex_3a.hex_37.Def_OAI_Analysis_LipschitzEquivalence_BanachAssembly
-- name    : OAI_Analysis_LipschitzEquivalence_BanachAssembly
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-10-19T17:35:32.755148+00:00
-- url     : https://prove2.me/theorems/3a373db4-a244-44b9-8448-5d6b182ba44d
-- title:
--   Separability of real ℓ²
-- statement:
--   A preliminary for assembling the final Banach spaces of the counterexample: the real sequence space
--   $$
--   \ell^2=\Bigl\{x:\mathbb N\to\mathbb R:\ \sum_n|x_n|^2<\infty\Bigr\}
--   $$
--   is separable. Finitely supported sequences with rational entries form a countable dense set.
--
--   This instance is needed so that the spaces built from $\ell^2$, such as $c_0(\ell^2)$ and the $\ell^2$-sums used later, are separable.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Analysis/LipschitzEquivalence/BanachAssembly.lean

-- Generated from openai/math@1581d4c lean/OAI/Analysis/LipschitzEquivalence/BanachAssembly.lean by skeleton subtraction
-- (upload_full_project.md Phase 3): Definitions bundle for the LipschitzEquivalence mission closure.
-- Kept: reachable definitions/instances and the theorems their bodies or the node statements cite.
-- Project imports rewritten to platform modules; otherwise byte-identical to the source.
import Mathlib
import Definitions.hex_35.hex_5d.Def_LipschitzEquivalence
import Definitions.hex_13.hex_4b.Def_OAI_Analysis_LipschitzEquivalence_FreeSpace
import Definitions.hex_fa.hex_a4.Def_OAI_Analysis_LipschitzEquivalence_NullSequences
import Definitions.hex_00.hex_9e.Def_OAI_Analysis_LipschitzEquivalence_WeightedGraph
import Definitions.hex_b6.hex_47.Def_OAI_Analysis_LipschitzEquivalence_Schur
import Definitions.hex_99.hex_da.Def_OAI_Analysis_LipschitzEquivalence_WeakSums
import Definitions.hex_9f.hex_3e.Def_OAI_Analysis_LipschitzEquivalence_GraphObstruction
import Definitions.hex_0b.hex_9c.Def_OAI_Analysis_LipschitzEquivalence_Localization
import Definitions.hex_ab.hex_21.Def_OAI_Analysis_LipschitzEquivalence_GraphEquivalence
import Definitions.hex_76.hex_2b.Def_OAI_Analysis_LipschitzEquivalence_HilbertDecomposition
import Definitions.hex_6b.hex_6a.Def_OAI_Analysis_LipschitzEquivalence_InverseTails
import Definitions.hex_29.hex_3b.Def_OAI_Analysis_LipschitzEquivalence_SlotRadii
import Definitions.hex_d5.hex_c0.Def_OAI_Analysis_LipschitzEquivalence_GraphEmbedding
import Definitions.hex_19.hex_dc.Def_OAI_Analysis_LipschitzEquivalence_RadialBudget
import Definitions.hex_f5.hex_cb.Def_OAI_Analysis_LipschitzEquivalence_SlotBudget

namespace OAI

universe uE uX uY

noncomputable section

namespace LipschitzCounterexample
open Filter in
instance : TopologicalSpace.SeparableSpace RealL2 := by
  let S : Set RealL2 := ⋃ i : ℕ, Set.range (lp.single (E := fun _ : ℕ => ℝ) 2 i)
  have hs : TopologicalSpace.IsSeparable S :=
    TopologicalSpace.IsSeparable.iUnion (fun i =>
      TopologicalSpace.isSeparable_range (lp.isometry_single i).continuous)
  have hd : Dense (Submodule.span ℝ S : Set RealL2) := by
    intro s
    apply isClosed_closure.mem_of_tendsto (lp.hasSum_single (by simp) s).tendsto_sum_nat
    apply Eventually.of_forall
    intro n
    apply subset_closure
    apply Submodule.sum_mem
    intro i hi
    apply Submodule.subset_span
    exact Set.mem_iUnion.2 ⟨i, ⟨s i, rfl⟩⟩
  exact hd.isSeparable_iff.mp hs.span

namespace Criterion
open WeakSequences
open scoped NNReal

end Criterion
end LipschitzCounterexample

end

end OAI


