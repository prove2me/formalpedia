-- Prove2me | Definitions.hex_65.hex_40.Def_OAI_Analysis_LipschitzEquivalence_MolecularApproximation
-- name    : OAI_Analysis_LipschitzEquivalence_MolecularApproximation
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-10-19T18:58:49.384908+00:00
-- url     : https://prove2.me/theorems/65408efe-8061-433b-92e7-ca674ddfa60b
-- title:
--   Molecules and molecular representations in free spaces
-- statement:
--   Elementary molecules in the Lipschitz-free space $\mathcal F(M)$ and finite molecular data.
--
--   1. **Molecules.** For points $p\ne q$, the molecule
--   $$
--   m_{pq}=\frac{\delta_p-\delta_q}{d(p,q)}
--   $$
--   has norm $1$; for $p=q$ it is $0$.
--   2. **Molecular data.** Finite data consist of $n$ coefficients $c_i$ and pairs of points $(p_i,q_i)$. They represent the vector $\sum_ic_i(\delta_{p_i}-\delta_{q_i})$ with cost $\sum_i|c_i|\,d(p_i,q_i)$, which bounds the norm of the vector.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Analysis/LipschitzEquivalence/MolecularApproximation.lean

-- Generated from openai/math@1581d4c lean/OAI/Analysis/LipschitzEquivalence/MolecularApproximation.lean by skeleton subtraction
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

namespace OAI

universe uM

noncomputable section
namespace LipschitzCounterexample.FreeSpace
open scoped NNReal Topology BigOperators
open Filter Set Metric LocalizedLinearization
variable {M : Type uM} [MetricSpace M] [Zero M]

def molecule (p q : M) : Space M := (dist p q)⁻¹ • (point p-point q)

@[simp] theorem molecule_self (p : M) : molecule p p = 0 := by simp [molecule]

structure MolecularData (M : Type uM) where
  n : ℕ
  coeff : Fin n → ℝ
  p : Fin n → M
  q : Fin n → M

namespace MolecularData

def vector (a : MolecularData M) : Space M := ∑ i, a.coeff i • (point (a.p i)-point (a.q i))
def cost (a : MolecularData M) : ℝ := ∑ i, |a.coeff i| * dist (a.p i) (a.q i)

end MolecularData

end LipschitzCounterexample.FreeSpace
end

end OAI


