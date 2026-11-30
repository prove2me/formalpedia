-- Prove2me | Definitions.hex_22.hex_f3.Def_OAI_Analysis_LipschitzEquivalence_SmoothRows
-- name    : OAI_Analysis_LipschitzEquivalence_SmoothRows
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-10-19T19:07:07.827005+00:00
-- url     : https://prove2.me/theorems/22f3edf3-3b59-4101-8241-20a51515544b
-- title:
--   Triangular rows of smooth test functions and molecules
-- statement:
--   Rows of pairs (test function, molecule) used to detect weakly Cauchy sequences in the free space $\mathcal F(H)$ of a Hilbert space.
--
--   1. **Pairings.** Molecular data $a$ pair with a function $f$ by
--   $$
--   \langle a,f\rangle=\sum_ic_i\bigl(f(p_i)-f(q_i)\bigr),
--   $$
--   a linear functional on functions and on smooth functions.
--   2. **Row items.** For a set $K$, constants $C,\rho$ and a sequence $\mu$ in $\mathcal F(H)$, a row item is a $1$-Lipschitz smooth $f$ with $f(0)=0$, together with molecular data supported in $K$ of cost at most $C$ and within $\rho$ of some $\mu_n$.
--   3. **Triangular rows.** For $\alpha>0$, a finite row of items $v_0,\dots,v_{n-1}$ is triangular if $\langle a_i,f_j\rangle\ge4\alpha$ for $j\le i$ and $|\langle a_i,f_j\rangle|\le\alpha$ for $i<j$. Being triangular is inherited by subrows, so these rows form a hereditary row family.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Analysis/LipschitzEquivalence/SmoothRows.lean

-- Generated from openai/math@1581d4c lean/OAI/Analysis/LipschitzEquivalence/SmoothRows.lean by skeleton subtraction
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
import Definitions.hex_3a.hex_37.Def_OAI_Analysis_LipschitzEquivalence_BanachAssembly
import Definitions.hex_24.hex_05.Def_OAI_Analysis_LipschitzEquivalence_GlobalInverse
import Definitions.hex_d4.hex_40.Def_OAI_Analysis_LipschitzEquivalence_MovingSlots
import Definitions.hex_9d.hex_ae.Def_OAI_Analysis_LipschitzEquivalence_FiniteApproximants
import Definitions.hex_cb.hex_84.Def_OAI_Analysis_LipschitzEquivalence_SeparatingCoordinates
import Definitions.hex_fc.hex_18.Def_OAI_Analysis_LipschitzEquivalence_SlowAngles
import Definitions.hex_2f.hex_23.Def_OAI_Analysis_LipschitzEquivalence_RotatingStages
import Definitions.hex_a1.hex_b6.Def_OAI_Analysis_LipschitzEquivalence_HilbertBijection
import Definitions.hex_1c.hex_3d.Def_OAI_Analysis_LipschitzEquivalence_LocalOrthogonality
import Definitions.hex_f9.hex_5c.Def_OAI_Analysis_LipschitzEquivalence_SeparableCoordinates
import Definitions.hex_cc.hex_7f.Def_OAI_Analysis_LipschitzEquivalence_LocalLipschitz
import Definitions.hex_c7.hex_18.Def_OAI_Analysis_LipschitzEquivalence_CompactLipschitz
import Definitions.hex_3d.hex_7d.Def_OAI_Analysis_LipschitzEquivalence_CompactLocalization
import Definitions.hex_28.hex_5a.Def_OAI_Analysis_LipschitzEquivalence_CompleteContinuity
import Definitions.hex_84.hex_a4.Def_OAI_Analysis_LipschitzEquivalence_SupportedDuality
import Definitions.hex_c3.hex_17.Def_OAI_Analysis_LipschitzEquivalence_Multipliers
import Definitions.hex_01.hex_95.Def_OAI_Analysis_LipschitzEquivalence_FiniteReduction
import Definitions.hex_35.hex_37.Def_OAI_Analysis_LipschitzEquivalence_FiniteMultipliers
import Definitions.hex_6d.hex_45.Def_OAI_Analysis_LipschitzEquivalence_CompactSupports
import Definitions.hex_95.hex_54.Def_OAI_Analysis_LipschitzEquivalence_CompactReduction
import Definitions.hex_70.hex_16.Def_OAI_Analysis_LipschitzEquivalence_CauchyReduction
import Definitions.hex_8f.hex_c1.Def_OAI_Analysis_LipschitzEquivalence_HilbertBlocks
import Definitions.hex_a8.hex_a9.Def_OAI_Analysis_LipschitzEquivalence_SmoothHilbert
import Definitions.hex_65.hex_40.Def_OAI_Analysis_LipschitzEquivalence_MolecularApproximation
import Definitions.hex_55.hex_09.Def_OAI_Analysis_LipschitzEquivalence_FiniteRows
import Definitions.hex_84.hex_6e.Def_OAI_Analysis_LipschitzEquivalence_SmoothCalculus
import Definitions.hex_61.hex_5f.Def_OAI_Analysis_LipschitzEquivalence_EnergyEstimates

namespace OAI

universe uH

noncomputable section
namespace LipschitzCounterexample.CompactWSC
open scoped ContDiff BigOperators NNReal Topology
open Set Filter FreeSpace LocalizedLinearization
variable {H : Type uH} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H]

local instance instNormedAddCommGroupSpace : NormedAddCommGroup (Space H) := inferInstance
local instance instNormedSpaceRealSpace : NormedSpace ℝ (Space H) := inferInstance
local instance instNormedAddCommGroupSubtypeSpaceMemSubmoduleRealSupported (K : Set H) : NormedAddCommGroup (supported K) := inferInstance
local instance instNormedSpaceRealSubtypeSpaceMemSubmoduleSupported (K : Set H) : NormedSpace ℝ (supported K) := inferInstance
local instance instNormedAddCommGroupContinuousLinearMapRealIdSubtypeSpaceMemSubmoduleSupported (K : Set H) : NormedAddCommGroup ((supported K) →L[ℝ] ℝ) := inferInstance
local instance instNormedSpaceRealContinuousLinearMapIdSubtypeSpaceMemSubmoduleSupported (K : Set H) : NormedSpace ℝ ((supported K) →L[ℝ] ℝ) := inferInstance

def molPair (a : MolecularData H) : (H → ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∑ i, a.coeff i*(f (a.p i)-f (a.q i))
  map_add' f g := by simp only [Pi.add_apply, ← Finset.sum_add_distrib]; congr 1; funext i; ring
  map_smul' c f := by simp only [Pi.smul_apply,smul_eq_mul,Finset.mul_sum,RingHom.id_apply]; congr 1; funext i; ring

def smoothPair (a : MolecularData H) : Smooth H →ₗ[ℝ] ℝ := (molPair a).comp (smoothSubmodule H).subtype

@[simp] theorem smoothPair_apply {H : Type uH} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (a : MolecularData H) (f : Smooth H) :
    smoothPair a f = molPair a f.val := rfl

structure RowItem (K : Set H) (C ρ : ℝ) (μ : ℕ → Space H) where
  f : Smooth H
  lip : LipschitzWith 1 f.val
  zero : f.val 0 = 0
  a : MolecularData H
  support : ∀ i, a.p i ∈ K ∧ a.q i ∈ K
  cost_le : a.cost ≤ C
  close : ∃ n, ‖μ n-a.vector‖ < ρ

def triangularRows (K : Set H) (C ρ α : ℝ) (μ : ℕ → Space H) :
    RowFamily (RowItem K C ρ μ) where
  accepts v := (∀ i j, j ≤ i → 4*α ≤ smoothPair (v i).a (v j).f) ∧
    (∀ i j, i < j → |smoothPair (v i).a (v j).f| ≤ α)
  hereditary e _ hv := ⟨fun i j h => hv.1 (e i) (e j) (e.monotone h),
    fun i j h => hv.2 (e i) (e j) (e.strictMono h)⟩

end LipschitzCounterexample.CompactWSC
end

end OAI


