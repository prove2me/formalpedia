-- Prove2me | Definitions.hex_35.hex_37.Def_OAI_Analysis_LipschitzEquivalence_FiniteMultipliers
-- name    : OAI_Analysis_LipschitzEquivalence_FiniteMultipliers
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-10-19T18:47:30.471992+00:00
-- url     : https://prove2.me/theorems/35379132-e80b-44e4-9df7-642a289ff02d
-- title:
--   Radial and finite-set multipliers on free spaces
-- statement:
--   Concrete multiplier operators on $\mathcal F(M)$ built from cutoffs, for a radius $R\ge0$, a finite set $A\subseteq M$ and a scale $\delta>0$.
--
--   1. **Radial multiplier.** With outer radius $R'=2R+2$, the radial multiplier multiplies by the cutoff $\psi_{0,R'}$ about the base point.
--   2. **Finite-set cutoff.** The finite cutoff is
--   $$
--   \chi(x)=\psi_{2\delta}\bigl(\mathrm{dist}(x,A)\bigr)\cdot\psi_{0,R'}(x),
--   $$
--   with Lipschitz bound $2/R'+2/(2\delta)$. The finite multiplier multiplies by $\chi$, with operator bound $1+(2/R'+1/\delta)R'$.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Analysis/LipschitzEquivalence/FiniteMultipliers.lean

-- Generated from openai/math@1581d4c lean/OAI/Analysis/LipschitzEquivalence/FiniteMultipliers.lean by skeleton subtraction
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

namespace OAI

universe uM uE

noncomputable section
open scoped BigOperators InnerProductSpace Topology ENNReal
open scoped Topology ENNReal NNReal
open scoped Classical ENNReal NNReal InnerProductSpace Topology
open Filter Set
open scoped NNReal Topology
open Filter Set

namespace LipschitzCounterexample.FreeSpace
open scoped NNReal Topology
open Filter Set LocalizedLinearization
variable {M : Type uM} [MetricSpace M] [Zero M]

def outerRadius (R : ℝ≥0) : ℝ≥0 := 2*R+2

def radialMultiplier (R : ℝ≥0) : Space M →L[ℝ] Space M :=
  multiplier (cutoff 0 (outerRadius R))

def finiteCutoff (R : ℝ≥0) (A : Finset M) (δ : ℝ≥0) (x : M) : ℝ :=
  setCutoff (A : Set M) (2*δ) x * cutoff 0 (outerRadius R) x

def finiteCutoffLip (R δ : ℝ≥0) : ℝ≥0 := 2/(outerRadius R)+2/(2*δ)

def finiteMultiplier (R : ℝ≥0) (A : Finset M) (δ : ℝ≥0) : Space M →L[ℝ] Space M :=
  multiplier (finiteCutoff R A δ)

def finiteMultiplierBound (R δ : ℝ≥0) : ℝ≥0 := 1+finiteCutoffLip R δ * outerRadius R

end LipschitzCounterexample.FreeSpace

end

end OAI


