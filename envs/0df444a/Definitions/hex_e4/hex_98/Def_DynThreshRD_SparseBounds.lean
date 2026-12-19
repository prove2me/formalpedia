-- Prove2me | Definitions.hex_e4.hex_98.Def_DynThreshRD_SparseBounds
-- name    : DynThreshRD_SparseBounds
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-19T00:08:39.418366+00:00
-- url     : https://prove2.me/theorems/e4981b2a-f639-58d5-af00-28f410cab002
-- title:
--   History envelope for the one-visit model
-- statement:
--   Let $J$ be the geometric label drawn in period zero. In each positive period $t$, set
--   $$D_t=1+4^t\mathbf1_{\{J\ge2t\}}.$$
--   At the empty history put $D_0=2$. The fixed constant $1+E[(J+1)^2]$ bounds the initial second moment. These envelopes control the conditional returns and the running-density curvature.
-- source:
--   One-visit model for Ghosh–Wager, https://arxiv.org/pdf/2512.15244v2, Assumptions 5–6 and Lemma C.5, p. 49.

import Definitions.hex_87.hex_09.Def_DynThreshRD_SparseReturnLaw
open MeasureTheory
noncomputable section
namespace DynThreshRD.SparseDesign

def label : (t : ℕ) → PHist t → ℕ
  | 0, _ => 0
  | _+1, s => ⌊first s⌋₊

/-- The probability of the large-envelope event is 4^-t. -/
def envelope (t : ℕ) (s : PHist t) : ℝ :=
  1 + (if 2*t ≤ label t s then (4:ℝ)^t else 0)

/-- A fixed finite bound for the second moment at the initial (label) period. -/
def initBound : ℝ := 1 + ∫ j, ((j:ℝ)+1)^2 ∂geom

end DynThreshRD.SparseDesign


