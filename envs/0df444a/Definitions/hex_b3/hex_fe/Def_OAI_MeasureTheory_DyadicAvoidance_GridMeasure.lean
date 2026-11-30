-- Prove2me | Definitions.hex_b3.hex_fe.Def_OAI_MeasureTheory_DyadicAvoidance_GridMeasure
-- name    : OAI_MeasureTheory_DyadicAvoidance_GridMeasure
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-10-16T03:42:30.844723+00:00
-- url     : https://prove2.me/theorems/b3feb52c-12be-4df4-8637-43c8048296e6
-- title:
--   Centers whose forward displacement by at most $\delta$ crosses the grid $q^{-1}\mathbb{Z}$
-- statement:
--   Let $q$ be a positive integer and $\delta\in\mathbb{R}$. The set of bad (grid-crossing) centers for the grid $q^{-1}\mathbb{Z}$ and displacement length $\delta$ is
--   $$\mathrm{Bad}(q,\delta)=\bigcup_{k\in\mathbb{Z}}\Big[\frac{k}{q}-\delta,\ \frac{k}{q}\Big).$$
--   Since $k/q-\delta\le x<k/q$ is equivalent to $x<k/q\le x+\delta$, a real number $x$ belongs to $\mathrm{Bad}(q,\delta)$ exactly when the half-open interval $(x,x+\delta]$ contains a point of $q^{-1}\mathbb{Z}$, that is, when a forward displacement of $x$ by at most $\delta$ crosses a boundary of the half-open grid cells $[k/q,(k+1)/q)$. For $\delta\le0$ the set is empty.
--
--   Outside $\mathrm{Bad}(q,\delta)$, every point $x+u$ with $0<u\le\delta$ lies in the same grid cell as $x$, so grid keys at mesh $1/q$ are unchanged by such displacements. Companion results show that $\mathrm{Bad}(q,\delta)$ is $1$-periodic and that, for finitely many pairs $(q_i,\delta_i)$ with $q_i\ge1$ and $0\le\delta_i\le1/q_i$, the union of the sets $\mathrm{Bad}(q_i,\delta_i)$ meets $[0,1]$ in Lebesgue measure at most $\sum_iq_i\delta_i$. In the construction of a compact set avoiding the affine copies $\{x+s\,2^{-n}:n\ge1\}$, $s\neq0$, of the dyadic sequence, this is how the centers at which dyadic translations might disturb earlier grid keys are discarded at small cost.
--
--   **Formalization Note** `gridBadCenters q δ` takes `q : ℕ`, cast to a real number, and is the union over `k : ℤ` of `Ico (k / q - δ) (k / q)`. For `q = 0`, Lean's convention $k/0=0$ makes it the single interval $[-\delta,0)$; the statements that use it assume $q>0$.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/MeasureTheory/DyadicAvoidance/GridMeasure.lean

-- Generated from openai/math@1581d4c lean/OAI/MeasureTheory/DyadicAvoidance/GridMeasure.lean by skeleton subtraction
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

namespace OAI

universe u_ι

noncomputable section
namespace Problem310
open MeasureTheory Set

/-- Centers whose positive displacement of length `δ` crosses a boundary
of the periodic grid with `q` cells. -/
def gridBadCenters (q : ℕ) (δ : ℝ) : Set ℝ :=
  ⋃ k : ℤ, Ico ((k : ℝ) / q - δ) ((k : ℝ) / q)

end Problem310

end

end OAI


