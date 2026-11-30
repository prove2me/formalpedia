-- Prove2me | solution 1 for GlobalTheory.TateGlue.zpow_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T23:07:08.31685+00:00
-- url     : https://prove2.me/submissions/953e5e4b-9150-4182-a88b-5529df234396

import Mathlib
import Definitions.hex_87.hex_27.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsGPull
import Definitions.hex_26.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEtPlace
import Definitions.hex_6e.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoordsOfGenericPoint
import Theorems.hex_ce.hex_a3.Thm_GlobalTheory_TateGlue_bezout

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen GlobalTheory.UPel.HT.EtLev
open GlobalTheory GlobalTheory.TateGlue
namespace GlobalTheory.TateGlue
theorem _root_.solution {G : Type} [CommGroup G] {N P : ℕ} (h : N.Coprime P) {a : G} (ha : a ^ P = 1) :
    a ^ ((N : ℤ) * N.gcdA P) = a := by
  have : a ^ ((N : ℤ) * N.gcdA P + (P : ℤ) * N.gcdB P) = a := by rw [bezout h, zpow_one]
  rwa [zpow_add, zpow_mul a (P : ℤ), zpow_natCast, ha, one_zpow, _root_.mul_one] at this
end GlobalTheory.TateGlue
