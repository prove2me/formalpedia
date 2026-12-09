-- Prove2me | Definitions.hex_7c.hex_12.Def_DynApproxIdx_Main_WindowSearch
-- name    : DynApproxIdx_Main_WindowSearch
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T13:49:03.4873+00:00
-- url     : https://prove2.me/theorems/7c1214b2-d5fa-5c8b-8566-021d21a80bd7
-- title:
--   Actual occurrence positions returned by clipped text-window searches
-- statement:
--   Take the finite set of actual Hamming or edit starts in the whole text. For an interval [lo,hi), run the same occurrence query on the clipped text fragment and translate each local start by lo. If the interval starts beyond the text or is backwards, its result is empty. The extended i-th block uses lo=im and hi=(i+2)m+k.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 9, lines 1899–1911 and 1954–75, pp. 47–48 (PDF pp. 49–50).

import Definitions.hex_b5.hex_5d.Def_DynApproxIdx_Main_AnchorRAM

namespace DynApproxIdx.Main

/-- All true starts of a concrete Hamming or edit query, including the text-end
position when the edit budget permits an empty matched fragment. -/
noncomputable def occurrenceStarts (k : ℕ) (P T : List ℕ) (κ : QKind) : Finset ℕ := by
  classical
  exact (Finset.range (T.length + 1)).filter (· ∈ queryPositions k P T κ)

/-- Search the actual clipped text fragment and translate its local answers to
global coordinates. A window whose left edge is outside the text is empty. -/
noncomputable def windowStarts (k : ℕ) (P T : List ℕ) (κ : QKind) (lo hi : ℕ) : Finset ℕ :=
  if lo ≤ T.length ∧ lo ≤ hi then
    (occurrenceStarts k P (PMEdits.Main.frag T lo hi) κ).image (lo + ·)
  else ∅

/-- The extended block B_i = T[im .. min(t,(i+2)m+k)) from Section 9. -/
noncomputable def extendedStarts (k : ℕ) (P T : List ℕ) (κ : QKind) (i : ℕ) : Finset ℕ :=
  windowStarts k P T κ (i*P.length) ((i+2)*P.length+k)

end DynApproxIdx.Main


