-- Prove2me | Definitions.hex_74.hex_b8.Def_OAI_MeasureTheory_DyadicAvoidance_GridStability
-- name    : OAI_MeasureTheory_DyadicAvoidance_GridStability
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-10-16T03:44:14.799432+00:00
-- url     : https://prove2.me/theorems/74b8741c-7398-4a36-90ed-2a5dbb2aee5e
-- title:
--   Stable centers: no crossing of the grid $2^{-(b_i+2)}\mathbb{Z}$ within $(x,x+2^{1-a_i}]$
-- statement:
--   Let $\iota$ be an index set and $a,b:\iota\to\mathbb{N}$. For $q\in\mathbb{N}$ and $\delta\in\mathbb{R}$ let $\mathrm{Bad}(q,\delta)=\bigcup_{k\in\mathbb{Z}}[k/q-\delta,\,k/q)$; for $q\ge1$ this is the set of centers $x$ for which the interval $(x,x+\delta]$ contains a point of the grid $q^{-1}\mathbb{Z}$. The set of simultaneously stable centers is
--   $$G(a,b)=\mathbb{R}\setminus\bigcup_{i\in\iota}\mathrm{Bad}\big(2^{b_i+2},\ 2\cdot2^{-a_i}\big).$$
--   Equivalently, $x\in G(a,b)$ if and only if for every $i\in\iota$ the interval $(x,\,x+2^{1-a_i}]$ contains no number of the form $k\,2^{-(b_i+2)}$ with $k\in\mathbb{Z}$.
--
--   Each index $i$ stands for a pair consisting of an earlier grid of resolution $b_i$, read through the key $\lfloor 2^{b_i+2}\{x\}\rfloor$ with $\{x\}=x-\lfloor x\rfloor$, and a later window of dyadic indices starting at $a_i$. For $n\ge a_i$ and $t\in[1,2]$ the displacement $t\,2^{-n}$ lies in $(0,2^{1-a_i}]$, so for a stable center $x$ the point $x+t\,2^{-n}$ stays in the same cell of the earlier grid as $x$ (a companion lemma). In the construction of a compact set avoiding the affine copies $\{x+s\,2^{-n}:n\ge1\}$, $s\neq0$, of the dyadic sequence, this guarantees that trial points used in later windows reproduce the routing decisions made at the center at all earlier resolutions, while the unstable centers have small measure per period.
--
--   **Formalization Note** `gridStableCenters a b` is the complement of `⋃ i, gridBadCenters (2 ^ (b i + 2)) (2 * (2⁻¹) ^ (a i))`. The index type `ι` is arbitrary in the definition; finiteness is assumed only in the results that bound its measure.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/MeasureTheory/DyadicAvoidance/GridStability.lean

-- Generated from openai/math@1581d4c lean/OAI/MeasureTheory/DyadicAvoidance/GridStability.lean by skeleton subtraction
-- (upload_full_project.md Phase 3): Definitions bundle for the DyadicAvoidance mission closure.
-- Kept: reachable definitions/instances and the theorems their bodies or the node statements cite.
-- Project imports rewritten to platform modules; otherwise byte-identical to the source.
import Mathlib
import Definitions.hex_d8.hex_a0.Def_DyadicAvoidance
import Definitions.hex_5c.hex_91.Def_OAI_MeasureTheory_DyadicAvoidance_PeriodicBasic
import Definitions.hex_74.hex_80.Def_OAI_MeasureTheory_DyadicAvoidance_GridSeparation
import Definitions.hex_48.hex_d5.Def_OAI_MeasureTheory_DyadicAvoidance_FiniteTableModel
import Definitions.hex_0f.hex_2a.Def_OAI_MeasureTheory_DyadicAvoidance_OrderedRouting
import Definitions.hex_4c.hex_0b.Def_OAI_MeasureTheory_DyadicAvoidance_RoutingPath
import Definitions.hex_67.hex_1d.Def_OAI_MeasureTheory_DyadicAvoidance_CenterRouteExposure
import Definitions.hex_63.hex_75.Def_OAI_MeasureTheory_DyadicAvoidance_ExceptionalCenters
import Definitions.hex_a0.hex_a6.Def_OAI_MeasureTheory_DyadicAvoidance_CenterFailureBound
import Definitions.hex_32.hex_ba.Def_OAI_MeasureTheory_DyadicAvoidance_FirstDefault
import Definitions.hex_9e.hex_6e.Def_OAI_MeasureTheory_DyadicAvoidance_ConcreteLabelMeasures
import Definitions.hex_1d.hex_e7.Def_OAI_MeasureTheory_DyadicAvoidance_CenterFirstDefault
import Definitions.hex_da.hex_73.Def_OAI_MeasureTheory_DyadicAvoidance_RandomSetDensity
import Definitions.hex_0b.hex_38.Def_OAI_MeasureTheory_DyadicAvoidance_RoutedSetDensity
import Definitions.hex_c6.hex_c9.Def_OAI_MeasureTheory_DyadicAvoidance_RoutedExposure
import Definitions.hex_7a.hex_1f.Def_OAI_MeasureTheory_DyadicAvoidance_FirstDefaultSelection
import Definitions.hex_e2.hex_d7.Def_OAI_MeasureTheory_DyadicAvoidance_FiniteLocalPredicate
import Definitions.hex_95.hex_54.Def_OAI_MeasureTheory_DyadicAvoidance_WindowData
import Definitions.hex_50.hex_23.Def_OAI_MeasureTheory_DyadicAvoidance_WindowTableModel
import Definitions.hex_b8.hex_46.Def_OAI_MeasureTheory_DyadicAvoidance_StableRoutingBridge
import Definitions.hex_76.hex_61.Def_OAI_MeasureTheory_DyadicAvoidance_WindowExceptionalTransfer
import Definitions.hex_0c.hex_55.Def_OAI_MeasureTheory_DyadicAvoidance_TrialAddresses
import Definitions.hex_19.hex_0e.Def_OAI_MeasureTheory_DyadicAvoidance_WindowTrialAddresses
import Definitions.hex_03.hex_6f.Def_OAI_MeasureTheory_DyadicAvoidance_ConcreteWindowAtom
import Definitions.hex_20.hex_07.Def_OAI_MeasureTheory_DyadicAvoidance_PeriodicEnvelope
import Definitions.hex_d2.hex_8c.Def_OAI_MeasureTheory_DyadicAvoidance_GlobalFromPeriodic
import Definitions.hex_4d.hex_0f.Def_OAI_MeasureTheory_DyadicAvoidance_GridGeometry
import Definitions.hex_b3.hex_fe.Def_OAI_MeasureTheory_DyadicAvoidance_GridMeasure

namespace OAI

universe u_ι

noncomputable section
namespace Problem310
open MeasureTheory Set

/-- Simultaneous stable centers for a finite list of earlier-grid/later-window pairs. -/
def gridStableCenters {ι : Type u_ι} (a b : ι → ℕ) : Set ℝ :=
  (⋃ i, gridBadCenters ((2 : ℕ) ^ (b i + 2)) (2 * ((2 : ℝ)⁻¹) ^ (a i)))ᶜ

end Problem310

end

end OAI


