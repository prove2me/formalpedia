-- Prove2me | Definitions.hex_37.hex_81.Def_OAI_MeasureTheory_DyadicAvoidance_PackedWindowSpan
-- name    : OAI_MeasureTheory_DyadicAvoidance_PackedWindowSpan
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-10-16T03:50:47.380824+00:00
-- url     : https://prove2.me/theorems/3781e47f-0982-4aa5-be5d-96fe53b6c535
-- title:
--   Packed span of a list of windows and the preorder list of window lengths
-- statement:
--   Fix natural numbers $M$, $g$ and $r_0$, and recall the window-length recursion for the complete ordered tree in which every internal vertex has $M$ children: $\sigma_0=0$, $\ell_0=r_0$, $\ell_{h+1}=\max(r_0,\,g+\sigma_h)$ and $\sigma_{h+1}=M\big(\ell_{h+1}+[h\ge1]\,(g+\sigma_h)\big)+\max(M-1,0)\,g$, where $[h\ge1]$ is $1$ for $h\ge1$ and $0$ for $h=0$. Here $\ell_h$ is the window length of an edge whose parent vertex has height $h$, and $\sigma_h$ is the span of a complete subtree of height $h$.
--
--   1. **Packed span.** For a finite list $L=(L_1,\dots,L_m)$ of natural numbers and a gap $g$,
--   $$\mathrm{span}_g(L)=\sum_{j=1}^{m}L_j+\max(m-1,0)\,g,$$
--   the number of indices occupied by windows of lengths $L_1,\dots,L_m$ placed consecutively with $g$ unused indices between neighbours and no leading or trailing gap. In particular the empty list has packed span $0$ and a one-element list $(r)$ has packed span $r$.
--   2. **Preorder length list.** $\Lambda_0$ is the empty list and
--   $$\Lambda_{h+1}=\underbrace{(\ell_{h+1})\,\Vert\,\Lambda_h\,\Vert\,(\ell_{h+1})\,\Vert\,\Lambda_h\,\Vert\cdots\Vert\,(\ell_{h+1})\,\Vert\,\Lambda_h}_{M\ \text{blocks}},$$
--   where $\Vert$ denotes concatenation of lists. Thus $\Lambda_h$ lists the window lengths of all edges of the complete ordered tree of height $h$ in depth-first preorder: in $\Lambda_{h+1}$, each of the $M$ children of the root contributes the length $\ell_{h+1}$ of its incoming edge, followed by the list $\Lambda_h$ of its own subtree of height $h$.
--
--   These objects identify the recursively defined span with the actual layout of the windows: for $M\ge1$ one has $\mathrm{span}_g(\Lambda_h)=\sigma_h$, so the numerical recursion measures exactly the block of indices occupied by a complete subtree when windows are placed in preorder with gaps of size $g$. This is an ingredient in building the deterministic index windows for the construction of a compact set avoiding the affine copies $\{x+s\,2^{-n}:n\ge1\}$, $s\neq0$, of the dyadic sequence.
--
--   **Formalization Note** `packedSpan g L` is `L.sum + (L.length - 1) * g` with natural-number subtraction, which gives $0$ for the empty list; `preorderLengths M g r₀` is built with `List.replicate` and `List.flatten` from the lengths `WindowRecursion.length M g r₀`. The simp lemmas `packedSpan_nil`, `packedSpan_singleton` and `preorderLengths_zero` record the base cases.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/MeasureTheory/DyadicAvoidance/PackedWindowSpan.lean

-- Generated from openai/math@1581d4c lean/OAI/MeasureTheory/DyadicAvoidance/PackedWindowSpan.lean by skeleton subtraction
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
import Definitions.hex_74.hex_b8.Def_OAI_MeasureTheory_DyadicAvoidance_GridStability
import Definitions.hex_6c.hex_f6.Def_OAI_MeasureTheory_DyadicAvoidance_WindowPlacement
import Definitions.hex_a5.hex_a5.Def_OAI_MeasureTheory_DyadicAvoidance_WindowRecursion

namespace OAI

namespace Problem310.WindowRecursion

/-- Length of a list of windows packed with a fixed gap between consecutive
windows, with no leading or trailing gap. -/
def packedSpan (g : ℕ) (L : List ℕ) : ℕ := L.sum + (L.length - 1) * g

@[simp] theorem packedSpan_nil (g : ℕ) : packedSpan g [] = 0 := by
  simp [packedSpan]

@[simp] theorem packedSpan_singleton (g r : ℕ) : packedSpan g [r] = r := by
  simp [packedSpan]

/-- The deterministic list of incoming-window lengths in full preorder. -/
def preorderLengths (M g r₀ : ℕ) : ℕ → List ℕ
  | 0 => []
  | h + 1 => (List.replicate M (length M g r₀ (h + 1) :: preorderLengths M g r₀ h)).flatten

@[simp] theorem preorderLengths_zero (M g r₀ : ℕ) : preorderLengths M g r₀ 0 = [] := rfl

end Problem310.WindowRecursion

end OAI


