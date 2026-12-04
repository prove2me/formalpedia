-- Prove2me | Definitions.hex_2a.hex_93.Def_PiBaseB_ResearchRestrictedAnalysis
-- name    : PiBaseB_ResearchRestrictedAnalysis
-- status  : Definition
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T10:19:14.473587+00:00
-- url     : https://prove2.me/theorems/2a93122d-2803-5e4f-bb94-762d0b22e385
-- title:
--   Analytic data associated with fixed-base approximants
-- statement:
--   The construction translates the numerators and denominators of a fixed-base data set into the inputs for the analytic determinant estimate. The associated remainder is evaluated at the same height as the interpolation minor.
-- source:
--   https://github.com/YinkaiYu/pi-base-b-irrationality-exponent/blob/0b60ba12b97a56bacf0670334dbaf0f7af7ec5af/lean/ResearchRestrictedAnalysis.lean

import Mathlib
import Definitions.hex_dd.hex_f2.Def_OAIQ068A046
import Definitions.hex_48.hex_72.Def_OAIQ068A045
import Definitions.hex_aa.hex_7e.Def_PiPower_DigitChanges
import Definitions.hex_2e.hex_c0.Def_PiBaseB_Approximation
import Definitions.hex_3b.hex_29.Def_PiBaseB_ClearedMinor
import Definitions.hex_f3.hex_eb.Def_PiBaseB_TaylorDenominator
import Definitions.hex_0e.hex_dd.Def_PiBaseB_GeneralInterpolation
import Definitions.hex_4e.hex_d2.Def_PiBaseB_Approximation_Parameters
import Definitions.hex_ba.hex_0c.Def_PiBaseB_ResearchPaperAnalysis
import Definitions.hex_f3.hex_fc.Def_PiBaseB_ResearchRestrictedComparison

/-! The finite analytic estimate applied to the parameter record used in
the proof of the power-denominator theorem. -/

open scoped BigOperators Topology
open Filter OAI OAI.PiExponent
open PiNormality.RestrictedParameters PiNormality.RestrictedComparison

namespace PiNormality.RestrictedAnalysis

variable {b : ℕ}

noncomputable def asAnalyticData {nu : ℝ} (d : FixedData b nu) : PiNormality.PaperAnalysis.AnalyticData nu where
  m := d.m
  K := d.K
  w0 := d.w0
  v0 := d.v0
  theta := d.base.theta
  F0 := d.F0
  wstar := d.wstar
  A := d.base.A
  eta := d.base.eta
  p := finiteNumerators d
  q := finiteDenominators d
  K_pos := d.K_pos
  w0_pos := d.w0_pos
  v0_pos := d.v0_pos
  theta_pos := d.base.theta_pos
  F0_pos := d.F0_pos
  wstar_pos := d.wstar_pos
  A_pos := d.base.A_pos
  eta_pos := d.base.eta_pos
  q_two_le := finiteDenominators_two_le d
  wstar_lower := fun i => (logWeights_eq d i).symm ▸ d.wstar_lower i
  approximations := fun i => (d.approximations i.val).2.2

noncomputable def analyticRemainder {nu : ℝ} (d : FixedData b nu) (H : ℝ) : ℝ :=
  PiNormality.PaperAnalysis.analyticRemainder (asAnalyticData d) H

end PiNormality.RestrictedAnalysis


