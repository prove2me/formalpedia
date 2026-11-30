-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.OnHodge.const_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:19:52.396396+00:00
-- url     : https://prove2.me/submissions/40f8f4bf-3050-4b23-9250-66764b9db307

import Mathlib
import Definitions.hex_98.hex_01.Def_Development_AutomorphicSpectrum_Statements_TowerExistence_GoodTowerExists
import Definitions.hex_30.hex_8a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_NumberField
import Definitions.hex_8c.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PtsIntZero
import Definitions.hex_0d.hex_13.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_NearRecordOfValue

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar.Top
open GlobalTheory.CompanionTheory.Ar.Flat.OnHodge
namespace GlobalTheory.CompanionTheory.Ar.Flat.OnHodge
theorem _root_.solution : Real.eulerMascheroniConstant + Real.log (2 * Real.pi) + 2 * Real.log 2 ≤ 2 * Real.log 7 := by
  have hγ := Real.eulerMascheroniConstant_lt_two_thirds
  have hπ := Real.pi_lt_d4
  have hπ0 := Real.pi_pos
  have he : Real.exp (2 / 3) ≤ 1.9496 := by
    have h3 : Real.exp (2 / 3) ^ 3 = Real.exp 1 ^ 2 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
    have h1 := Real.exp_one_lt_d9
    have h0 := Real.exp_pos 1
    refine le_of_pow_le_pow_left₀ three_ne_zero (by norm_num) ?_
    rw [h3]; nlinarith
  have h : Real.log (Real.exp (2 / 3) * (2 * Real.pi) * 2 ^ 2) ≤ Real.log (7 ^ 2) :=
    Real.log_le_log (by positivity) (by nlinarith [Real.exp_pos (2 / 3)])
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_exp,
    Real.log_pow, Real.log_pow] at h
  push_cast at h
  linarith
end GlobalTheory.CompanionTheory.Ar.Flat.OnHodge
