-- Prove2me | Definitions.hex_e3.hex_1f.Def_VSubmissionRecordKeyWordEntropy
-- name    : VSubmissionRecordKeyWordEntropy
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T08:27:26.512492+00:00
-- url     : https://prove2.me/theorems/e31f775f-e8b0-5303-b79b-aff5012cfdfa
-- title:
--   Van der Waerden module Submission.Record.KeyWordEntropy
-- statement:
--   Module `Submission.Record.KeyWordEntropy` of the uniform van der Waerden lower-bound construction (anchored repeats; every real coefficient c<1/8 works with a threshold uniform in the number of colors). Definitions and proved lemmas from mvp593/math van-der-waerden, retargeted to Lean v4.33.1.
-- source:
--   mvp593/math van-der-waerden/publish (Apache-2.0). Retargeted v4.34.1->v4.33.1 (Basic imports, ite/dite/prod renames incl. GroupWithZero import, convert and gcongr fixes).

import Definitions.hex_31.hex_ee.Def_VSubmissionRecordQuadraticBandCounting
import Definitions.hex_cd.hex_65.Def_VSubmissionRecordFixedScales
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

namespace OAI.QuantitativeVanDerWaerden

variable [cfg : FixedCoeff]

/-- The actual affine-progression key-word family satisfies the exact
`8 log q + O(D log k)` entropy estimate required by the run argument.
The proof combines the checked quartic band count with the source mesh-label
bound; only the prime-power logarithmic estimate remains an input. -/
theorem log_affineProgressionPerturbationKeyWords_le
    (mesh : AdaptiveMesh) {q D dilation k : ℕ} (hq : 0 < q)
    [NeZero (q ^ D)] (hk : 3 ≤ k) (hDpos : 1 ≤ D) (hDk : D ≤ k)
    (hlabel : Fintype.card mesh.Label ≤ k ^ 4)
    (hNpos : 0 < ((CyclicColoring.affineProgressions q D dilation k).image
      (fun ad (j : Fin k) => perturbationKey mesh q D dilation
        (ad.1 + (j.val : CyclicGroup q D) * ad.2))).card)
    {η : ℝ}
    (hqLog : Real.log q ≤ (fcC + η) * (k : ℝ) ^
      ((1 - fcA) : ℝ) * Real.log k) :
    Real.log (((CyclicColoring.affineProgressions q D dilation k).image
      (fun ad (j : Fin k) => perturbationKey mesh q D dilation
        (ad.1 + (j.val : CyclicGroup q D) * ad.2))).card : ℝ) ≤
      ((8 * fcC) + 8 * η) * (k : ℝ) ^ ((1 - fcA) : ℝ) * Real.log k +
        120 * D * Real.log k := by
  apply fixed_log_qpow_eight_count_bound hk hDpos hNpos ?_ hqLog
  exact card_affineProgressionPerturbationKeyWords_le_qpow_eight
    mesh hq (q := q) (D := D) (dilation := dilation) (k := k) hk hDk hlabel

end OAI.QuantitativeVanDerWaerden


