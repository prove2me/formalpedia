-- Prove2me | Definitions.hex_19.hex_ec.Def_VSubmissionRecordOneNinthKeyWordEntropy
-- name    : VSubmissionRecordOneNinthKeyWordEntropy
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T08:35:53.973328+00:00
-- url     : https://prove2.me/theorems/19ec91d9-3db9-59d4-9201-e8b0f2cbe52b
-- title:
--   Van der Waerden module Submission.Record.OneNinthKeyWordEntropy
-- statement:
--   Module `Submission.Record.OneNinthKeyWordEntropy` of the uniform van der Waerden lower-bound construction (anchored repeats; every real coefficient c<1/8 works with a threshold uniform in the number of colors). Definitions and proved lemmas from mvp593/math van-der-waerden, retargeted to Lean v4.33.1.
-- source:
--   mvp593/math van-der-waerden/publish (Apache-2.0). Retargeted v4.34.1->v4.33.1 (Basic imports, ite/dite/prod renames incl. GroupWithZero import, convert and gcongr fixes).

import Definitions.hex_e3.hex_1f.Def_VSubmissionRecordKeyWordEntropy
import Definitions.hex_c1.hex_79.Def_VSubmissionRecordGlobalKeySpace
import Definitions.hex_7f.hex_21.Def_VSubmissionRecordOneNinthPrimeScale
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

namespace OAI.QuantitativeVanDerWaerden

set_option linter.unusedSectionVars false
variable [cfg : FixedCoeff]

open Filter

/-- For the 4194303967198445607/100663296000000000000 prime scale, the actual affine key-word
family satisfies the logarithmic budget required by the run-code union bound.
The only remaining inputs here are the source mesh-label bound, the geometric
`D ≤ k` range, and nonemptiness of the actual affine family. -/
theorem eventually_oneNinth_actual_keyWord_entropy :
    ∀ᶠ k : ℕ in atTop, ∀ (s : OneNinthPrimeScale k)
      (mesh : AdaptiveMesh) (dilation : ℕ),
      s.D ≤ k → Fintype.card mesh.Label ≤ k ^ 4 →
      0 < ((CyclicColoring.affineProgressions s.q s.D dilation k).image
        (fun ad (j : Fin k) => perturbationKey mesh s.q s.D dilation
          (ad.1 + (j.val : CyclicGroup s.q s.D) * ad.2))).card →
      Real.log (((CyclicColoring.affineProgressions s.q s.D dilation k).image
        (fun ad (j : Fin k) => perturbationKey mesh s.q s.D dilation
          (ad.1 + (j.val : CyclicGroup s.q s.D) * ad.2))).card : ℝ) ≤
        ((8 * fcC) + 8 * (fcE : ℝ)) * (k : ℝ) ^ (1 - fcA : ℝ) * Real.log k +
          120 * s.D * Real.log k := by
  have hq := OneNinthPrimeScale.eventually_log_upper
    (η := (fcE : ℝ)) fcEpos
  filter_upwards [hq] with k hq
  intro s mesh dilation hDk hlabel hNpos
  have hDpos : 0 < s.D := by
    rw [s.hD]
    exact_mod_cast (Nat.ceil_pos.mpr (Real.rpow_pos_of_pos
      (by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 3) s.k_lower)) _))
  have hqpos : 0 < s.q := by have h := s.two_le; omega
  have hqLog := hq s
  exact log_affineProgressionPerturbationKeyWords_le mesh hqpos s.k_lower (by omega)
    hDk hlabel hNpos hqLog

/-- The actual affine key-word count is unchanged when all progression words
are encoded into the common finite key space of the cyclic ambient group. -/
theorem affineProgression_globalKeyWord_card_eq (mesh : AdaptiveMesh)
    {q D dilation k : ℕ} [NeZero (q ^ D)] :
    ((CyclicColoring.affineProgressions q D dilation k).image
      (fun ad (j : Fin k) => perturbationKey mesh q D dilation
        (ad.1 + (j.val : CyclicGroup q D) * ad.2))).card =
    ((CyclicColoring.affineProgressions q D dilation k).image
      (fun ad => globalKeyWord (fun x : CyclicGroup q D =>
        perturbationKey mesh q D dilation x)
        (fun j : Fin k => ad.1 + (j.val : CyclicGroup q D) * ad.2))).card := by
  classical
  exact globalKeyWord_image_card_eq
    (CyclicColoring.affineProgressions q D dilation k)
    (fun ad (j : Fin k) => ad.1 + (j.val : CyclicGroup q D) * ad.2)
    (fun x : CyclicGroup q D => perturbationKey mesh q D dilation x)

/-- Transfer the proved affine key-word entropy estimate to the shared finite
key space, with no increase in the number of words. -/
theorem log_affineProgression_globalKeyWords_le (mesh : AdaptiveMesh)
    {q D dilation k : ℕ} (hq : 0 < q) [NeZero (q ^ D)] (hk : 3 ≤ k)
    (hDpos : 1 ≤ D) (hDk : D ≤ k)
    (hlabel : Fintype.card mesh.Label ≤ k ^ 4)
    (hNpos : 0 < ((CyclicColoring.affineProgressions q D dilation k).image
      (fun ad (j : Fin k) => perturbationKey mesh q D dilation
        (ad.1 + (j.val : CyclicGroup q D) * ad.2))).card)
    {η : ℝ}
    (hqLog : Real.log q ≤ (fcC + η) * (k : ℝ) ^
      (1 - fcA : ℝ) * Real.log k) :
    Real.log (((CyclicColoring.affineProgressions q D dilation k).image
      (fun ad => globalKeyWord (fun x : CyclicGroup q D =>
        perturbationKey mesh q D dilation x)
        (fun j : Fin k => ad.1 + (j.val : CyclicGroup q D) * ad.2))).card : ℝ) ≤
      ((8 * fcC) + 8 * η) * (k : ℝ) ^ (1 - fcA : ℝ) * Real.log k +
        120 * D * Real.log k := by
  have hcard := affineProgression_globalKeyWord_card_eq (mesh := mesh)
    (q := q) (D := D) (dilation := dilation) (k := k)
  rw [← hcard]
  exact log_affineProgressionPerturbationKeyWords_le mesh hq hk hDpos hDk
    hlabel hNpos hqLog

end OAI.QuantitativeVanDerWaerden


