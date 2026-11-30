-- Prove2me | Definitions.hex_55.hex_fc.Def_CK_CKLaneN1_R3Assembly
-- name    : CK_CKLaneN1_R3Assembly
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-06T18:15:24.393727+00:00
-- url     : https://prove2.me/theorems/55fcbcec-b903-439a-bec8-ffcf24190883
-- title:
--   Courtade–Kumar proof module `CKLaneN1.R3Assembly` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneN1.R3Assembly` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneN1.R3Assembly` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneN1.R3Assembly (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneN1/R3Assembly.lean)

import Definitions.hex_a3.hex_a1.Def_CK_CKLaneN1_R3Assembly_q03

set_option autoImplicit false
namespace CKLaneN1.R3
open GeneralCK CKLaneN1 CKLaneE.FP GeneralCK.SmallMeanPhiCutoff
/-- one octave: the cover on the root box, plus the height exclusion for its `Y` -/
theorem cover_octave {a0 a1 Y : ℚ} (hsem : Sem (octBox a0 a1 Y)) (hup : yupOK a1 Y = true)
    {a z y : ℝ} (ha0 : (a0 : ℝ) ≤ a) (ha1 : a ≤ (a1 : ℝ)) (hapos : 0 < a) (hz0 : 0 < z)
    (hz1 : z < 1) (hy : 0 < y) (hc : a + y < 1 / 2) (hA : y ≤ (H a + H (a + z * y)) / 20)
    (hret : 1 / 10000 < 2 * a + y) (htc : a + z * y < 1 / 100) :
    0 ≤ CKLaneM07.CE.gapLB (H a) (H (a + z * y)) (a + y) := by
  have hzy : z * y < y := by nlinarith
  have hYy := y_upper hup hapos ha1 hy (by nlinarith : a < a + z * y) (by linarith) hc hA
  refine hsem a z y ⟨ha0, ha1, ?_, ?_, ?_, hYy⟩ hz0 hz1 hy hA hret htc
  · simp [octBox]; exact hz0.le
  · simp [octBox]; exact hz1.le
  · simp [octBox]; exact hy.le

end CKLaneN1.R3


