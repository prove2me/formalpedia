-- Prove2me | Definitions.hex_f3.hex_ab.Def_VSubmissionRecordTarget
-- name    : VSubmissionRecordTarget
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T09:11:14.335997+00:00
-- url     : https://prove2.me/theorems/f3ab22c6-81f2-553b-9e71-35a08de2ddbc
-- title:
--   Van der Waerden module Submission.Record.Target
-- statement:
--   Module `Submission.Record.Target` of the uniform van der Waerden lower-bound construction (anchored repeats; every real coefficient c<1/8 works with a threshold uniform in the number of colors). Definitions and proved lemmas from mvp593/math van-der-waerden, retargeted to Lean v4.33.1.
-- source:
--   mvp593/math van-der-waerden/publish (Apache-2.0). Retargeted v4.34.1->v4.33.1 (Basic imports, ite/dite/prod renames incl. GroupWithZero import, convert and gcongr fixes).

import Definitions.hex_d9.hex_95.Def_VSubmissionVanDerWaerdenStatement
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

namespace OAI.QuantitativeVanDerWaerden

/-- Fixed frozen Ramsey model; only the exponent coefficient is a parameter. -/
def UniformTarget (c : ℝ) : Prop :=
  ∃ K : ℕ, ∀ k ≥ K, ∀ r ≥ 2,
    (k : ℝ) ^ (c * k * (Nat.log 2 r : ℝ)) < (W r k : ℝ)

end OAI.QuantitativeVanDerWaerden


