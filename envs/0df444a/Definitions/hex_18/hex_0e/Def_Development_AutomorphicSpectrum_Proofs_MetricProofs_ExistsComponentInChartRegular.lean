-- Prove2me | Definitions.hex_18.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsComponentInChartRegular
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsComponentInChartRegular
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-07T20:54:12.377737+00:00
-- url     : https://prove2.me/theorems/180ea945-c648-57a0-81ec-487ca3154e80
-- title:
--   Exists Component In Chart Regular
-- statement:
--   Definitions and structural lemmas for Exists Component In Chart Regular, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ExistsComponentInChartRegular.lean

import Mathlib
import Definitions.hex_8d.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_DetMemSubring
import Definitions.hex_83.hex_94.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FrameCoeffsRegularInChart
import Definitions.hex_e5.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SpecializesOfUnits
import Theorems.hex_ea.hex_a4.Thm_GlobalTheory_CompanionTheory_Ar_TiePrimes_adjoin_eq
import Theorems.hex_99.hex_98.Thm_GlobalTheory_CompanionTheory_Ar_TiePrimes_aeval_eq_dh_mul
import Theorems.hex_1d.hex_58.Thm_GlobalTheory_CompanionTheory_Ar_TiePrimes_exists_form
import Theorems.hex_a0.hex_67.Thm_GlobalTheory_CompanionTheory_Ar_TiePrimes_homog_X
import Theorems.hex_37.hex_f7.Thm_GlobalTheory_CompanionTheory_Ar_TiePrimes_mem_Wp_iff
import Theorems.hex_3f.hex_02.Thm_GlobalTheory_CompanionTheory_Ar_TiePrimes_mem_coord_iff
import Theorems.hex_68.hex_2d.Thm_GlobalTheory_CompanionTheory_Ar_TiePrimes_regAt_iff
import Theorems.hex_6a.hex_e5.Thm_P2M_GlobalTheory_CompanionTheory_Ar_TiePrimes_eval__eq_dh_mul_3198e7f6dbce

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.FlagBun GlobalTheory.CompanionTheory.Ar.PB.FMX.Frm
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.PB.FMX.Frm
open GlobalTheory.CompanionTheory.Ar.TiePrimes (dh mem_coord_iff homog_X eval₂_eq_dh_mul exists_form aeval_eq_dh_mul adjoin_eq
  mem_Wp_iff regAt_iff)
end GlobalTheory.CompanionTheory.Ar.PB.FMX.Frm


