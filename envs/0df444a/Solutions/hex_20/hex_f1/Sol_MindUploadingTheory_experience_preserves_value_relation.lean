-- Prove2me | solution 1 for MindUploadingTheory.experience_preserves_value_relation
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T19:10:30.718293+00:00
-- url     : https://prove2.me/submissions/c2f21a3d-ff36-445b-a2be-c5906545d139

import Definitions.hex_56.hex_ec.Def_MUT_ValueUpdateFidelity

open MindUploadingTheory

theorem solution {V V' E A M : Type}
    (original : MUTValueModel V E A M) (replica : MUTValueModel V' E A M)
    (R : V → V' → Prop)
    (hG : ∀ v v', R v v' → ∀ e, R (original.update v e) (replica.update v' e))
    (v : V) (v' : V') (hR : R v v') (history : List E) :
    R (mutValueRun original.update v history)
      (mutValueRun replica.update v' history) := by
  induction history generalizing v v' with
  | nil => exact hR
  | cons e rest ih =>
    exact ih _ _ (hG v v' hR e)
