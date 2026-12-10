-- Prove2me | solution 1 for PhoenixPeakSensitivityV2.phoenix_may2025_envelope_and_histogram
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:50:40.515602+00:00
-- url     : https://prove2.me/submissions/31e9f95d-5496-4fe0-aa10-593415278771

import Definitions.hex_bb.hex_55.Def_PhoenixPeakSensitivityV2_9AGVKP

open PhoenixPeakSensitivityV2

theorem solution :
    (2 + 6 + 11 + 10 + 2 = 31) ∧
    qLt ⟨67, 100, by decide⟩ ⟨21, 31, by decide⟩ ∧
    qLt ⟨3235, 10000, by decide⟩ (qSub qRatioHE16S qRatioHE19S) ∧
    qLt ⟨6663, 10000, by decide⟩ qRatioHE19S ∧ qLt qRatioHE19S ⟨6664, 10000, by decide⟩ ∧
    qLt ⟨9549, 10000, by decide⟩ qRatioHE21S ∧ qLt qRatioHE21S ⟨9550, 10000, by decide⟩ := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
