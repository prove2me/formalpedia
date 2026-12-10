-- Prove2me | solution 1 for PhoenixPeakSensitivityV2.phoenix_endpoint_below_sharp_ceiling
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:50:57.074111+00:00
-- url     : https://prove2.me/submissions/ea8eb2ff-0d1a-44d4-b728-fdfc988606c3

import Definitions.hex_bb.hex_55.Def_PhoenixPeakSensitivityV2_9AGVKP

open PhoenixPeakSensitivityV2

theorem solution :
    qLt qMaxEpDiff qEpCeiling ∧
    qLt ⟨4749, 10, by decide⟩ qMaxEpDiff ∧ qLt qMaxEpDiff ⟨4750, 10, by decide⟩ ∧
    qLt ⟨8019, 10, by decide⟩ qEpCeiling ∧ qLt qEpCeiling ⟨8020, 10, by decide⟩ := by
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩
