-- Prove2me | solution 2 for EigenvalueLocalizationRootGeometry.sum1_zero
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:04:26.663652+00:00
-- url     : https://prove2.me/submissions/f5b391b0-6629-4dd6-9c85-585be51e6830

import Definitions.hex_33.hex_af.Def_EigenvalueLocalizationRootGeometry_8A08AW

open EigenvalueLocalizationRootGeometry

theorem solution : ∀ n : Nat, sum1 (fun _ => (0 : Int)) n = 0
  | 0 => rfl
  | n + 1 => by simp [sum1, solution n]
