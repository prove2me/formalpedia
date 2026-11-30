-- Prove2me | Definitions.hex_20.hex_07.Def_OAI_MeasureTheory_DyadicAvoidance_PeriodicEnvelope
-- name    : OAI_MeasureTheory_DyadicAvoidance_PeriodicEnvelope
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-10-16T03:36:00.883745+00:00
-- url     : https://prove2.me/theorems/2007eb2b-b9b3-48d8-89c1-dca15522ae7e
-- title:
--   Integer periodization $U+\mathbb{Z}$ of a subset of the real line
-- statement:
--   For a set $U\subseteq\mathbb{R}$, its integer periodization is
--   $$U+\mathbb{Z}=\bigcup_{k\in\mathbb{Z}}\{x\in\mathbb{R}: x+k\in U\}=\{u+m: u\in U,\ m\in\mathbb{Z}\},$$
--   the union of all integer translates of $U$. It contains $U$ (take $k=0$) and is $1$-periodic, that is, $x+1\in U+\mathbb{Z}$ if and only if $x\in U+\mathbb{Z}$. It is the smallest $1$-periodic subset of $\mathbb{R}$ containing $U$, and it is open whenever $U$ is open.
--
--   Periodization turns a set of controlled measure into a $1$-periodic set without increasing the measure seen in one period: for measurable $U$, the Lebesgue measure of $(U+\mathbb{Z})\cap[0,1]$ is at most the Lebesgue measure of $U$ (a companion estimate). In the construction of a compact set avoiding the affine copies $\{x+s\,2^{-n}:n\ge1\}$, $s\neq0$, of the dyadic sequence, this is how a $1$-periodic set is enlarged to an open $1$-periodic set whose density per period exceeds the original one by an arbitrarily small amount.
--
--   **Formalization Note** `integerPeriodize U` is defined as `⋃ k : ℤ, (fun x => x + k) ⁻¹' U`, the union over $k\in\mathbb{Z}$ of the preimages of $U$ under the translations $x\mapsto x+k$.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/MeasureTheory/DyadicAvoidance/PeriodicEnvelope.lean

-- Generated from openai/math@1581d4c lean/OAI/MeasureTheory/DyadicAvoidance/PeriodicEnvelope.lean by skeleton subtraction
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

namespace OAI

noncomputable section

namespace Problem310.Aux
open Set MeasureTheory

/-- Integer-periodization of a subset of the line. -/
def integerPeriodize (U : Set ℝ) : Set ℝ :=
  ⋃ k : ℤ, (fun x : ℝ => x + (k : ℝ)) ⁻¹' U

end Problem310.Aux

end

end OAI


