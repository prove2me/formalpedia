-- Prove2me | Definitions.hex_42.hex_d5.Def_Formalism_LocalRingCardinality_DataParamsT
-- name    : Formalism_LocalRingCardinality_DataParamsT
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T18:24:39.657968+00:00
-- url     : https://prove2.me/theorems/42d59345-cfac-4b97-b43b-4d49933c844b
-- title:
--   Data Params T
-- statement:
--   Definitions and structural lemmas for Data Params T, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/DataParamsT.lean

import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.BasicNotions
open NumberField LevelStarExponents
def logdE (D : D7) : ℝ := Real.log |((discr D.host.E : ℤ) : ℝ)|
def zBase {D : D7} (L : SizeData₂ D) : ℝ := (D.R.f : ℝ) * (D.R.r : ℝ) * L.sc.L
structure ParamsT (D : D7) (L : SizeData₂ D) (P : ParameterChoice' D L) : Type where

  TO : ℕ

  nWn : ℕ

  nP : ℕ

  PP : ℝ

  Dp : ℕ

  s : ℕ

  CP : ℝ
  one_le_CP : 1 ≤ CP

  eP : ℝ
  eP_ge : 12 ≤ eP

  Cp : ℝ
  Cp_ge : 1 ≤ Cp

  Cb : ℝ
  Cb_nonneg : 0 ≤ Cb

  cTO : ℝ

  ChT : ℝ
  ChT_ge : 1 ≤ ChT

  CbN : ℝ
  CbN_ge : 1 ≤ CbN

  PP_eq : PP = CP * zBase L ^ eP

  Dp_eq : Dp = D.R.f * D.R.r.choose 2

  PP_poly : PP ≤ L.sc.x ^ L.Ct
  Dp_poly : (Dp : ℝ) ≤ L.sc.x ^ L.Ct
  TO_poly : (TO : ℝ) ≤ L.sc.x ^ L.Ct

  nW_win : nW L P.CnW ≤ (nWn : ℝ) ∧ (nWn : ℝ) < nW L P.CnW + 8
  nW_dvd : 8 ∣ nWn

  PP_nW : (2 * (D.R.f : ℝ) * D.R.m) ^ 4 * (nWn : ℝ) ≤ PP

  nW_le : (nWn : ℝ) ≤ PP

  nW_lo : D.R.f * D.R.r * (D.R.r + 1) ≤ nWn ∧ (D.R.k - 1) * D.R.f + 2 * D.R.r ≤ nWn ∧ nP ≤ nWn

  split : D.R.r + D.R.t = nP + TO * nWn
  nP_eq : nP = 8 * D.R.f * D.R.r + 4

  TO_eq : TO = ⌈L.sc.x ^ cTO⌉₊

  TO_ge : PP ^ 4 * (Dp : ℝ) ^ 3 * D.R.k * D.R.f * L.sc.x ^ Cp / ((D.R.m : ℝ) * L.de2) ≤ (TO : ℝ)

  TO_PP : (TO : ℝ) * PP * L.sc.x ^ Cb ≤ L.sc.b

  TO_nW : (Dp + 2) * nWn + 2 * D.R.r ≤ TO

  TO_40 : 40 * (Dp + 2) ≤ TO

  TO_11D2 : 11 * Dp ^ 2 ≤ TO

  order_ge_rank_bound : D.R.r + 2 * (2 * 5 ^ 4 * D.R.r) * (Dp + 1) ≤ TO

  TO_PP' : (TO : ℝ) * PP ≤ L.sc.b ^ (1 / 2 : ℝ)

  precision_cube_order_sq_le : PP ^ 3 * (TO : ℝ) ^ 2 * L.sc.x ^ Cb ≤ L.sc.b

  precision_cube_order_sq_le_sqrt : PP ^ 3 * (TO : ℝ) ^ 2 ≤ L.sc.b ^ (1 / 2 : ℝ)

  TO_Dk : (Dp : ℝ) * D.R.k / D.R.m ≤ (TO : ℝ)

  Del_TO : ((TO : ℝ)) ^ 2 ≤ ((D.s.Del : ℚ) : ℝ)

  Del_gap : ((TO : ℝ) + Dp + 2) * ((TO : ℝ) + Dp + 2 + 2 * (D.R.N D.R.m : ℝ)) ≤ ((D.s.Del : ℚ) : ℝ)

  heightBound_ge_order_sq : 4 * (TO : ℝ) ^ 2 + 2 * D.R.t ≤ h0 L

  heightBound_ge_precision_degree : PP * Dp * D.R.f * (D.R.m : ℝ) ^ 2 * (D.R.N D.R.m : ℝ) * TO ≤ h0 L

  heightBound_ge_precision_cubic : PP * ((D.R.f : ℝ) * D.R.m * D.R.k) ^ 3 * D.R.k / D.R.m ≤ h0 L

  heightBound_ge_order_product : ChT * TO * (D.R.N D.R.m : ℝ) * (D.R.f : ℝ) ^ 2 * (D.R.m : ℝ) ^ 2 * D.R.k * Dp * PP ≤ h0 L

  log_bound_le_sqrt : (TO : ℝ) * (Dp : ℝ) ^ 2 * Real.log L.sc.b * L.sc.x ^ Cb ≤ L.sc.b

  TD2' : (TO : ℝ) * (Dp : ℝ) ^ 2 * Real.log L.sc.b ≤ L.sc.b ^ (1 / 2 : ℝ)

  b_ge : CbN * (D.R.r : ℝ) * D.R.m * D.R.k * PP ^ 2 * (Dp : ℝ) ^ 3 ≤ L.sc.b

  s_odd : Odd s
  s_lo : D.R.r + 5 < s
  s_hi : s ≤ D.R.r + 7
end Formalism.BasicNotions
end


