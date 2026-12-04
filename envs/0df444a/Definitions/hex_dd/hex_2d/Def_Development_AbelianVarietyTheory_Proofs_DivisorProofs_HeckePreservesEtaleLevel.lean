-- Prove2me | Definitions.hex_dd.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckePreservesEtaleLevel
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckePreservesEtaleLevel
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T21:24:04.701465+00:00
-- url     : https://prove2.me/theorems/dd2d4757-b31b-5ed1-b9c0-bf82318be552
-- title:
--   Hecke Preserves Etale Level
-- statement:
--   Definitions and structural lemmas for Hecke Preserves Etale Level, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeckePreservesEtaleLevel.lean

import Mathlib
import Definitions.hex_26.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEtPlace
import Definitions.hex_22.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHeckeMap
import Definitions.hex_91.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDescentHomQuotientGaloisGroupScheme
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Hecke GlobalTheory.UPel.HT.EtLev
noncomputable section
namespace GlobalTheory.UPel.HT.EtLev.HeckeLev
variable {S : Scheme.{0}}
variable {p : ℕ} [Fact p.Prime] {D : Datum p}
end GlobalTheory.UPel.HT.EtLev.HeckeLev


