-- Prove2me | solution 1 for GroundTheory.Global.DirichletHecke.asIdeal_pow_dvd_span_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:03:36.822999+00:00
-- url     : https://prove2.me/submissions/961e5d77-14c1-4049-a784-0202aed2efea

import Mathlib
import Definitions.hex_c4.hex_79.Def_GroundTheory_GlobalFields_AnalyticClassNumber_DirichletHecke
import Definitions.hex_ef.hex_47.Def_GroundTheory_GlobalFields_AnalyticClassNumber_QuadraticDirichletConductor
import Theorems.hex_41.hex_a2.Thm_GroundTheory_Global_DirichletHecke_asIdeal_eq_span


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField IdeleGroup Topology WithZero
open scoped GroundTheory.LocalField.Abstract
noncomputable section
open GroundTheory.Global.DirichletHecke
open _root_.GroundTheory.Global.Cyclotomic GroundTheory.LocalField.Abstract RationalSymbol
namespace GroundTheory.Global.DirichletHecke
theorem _root_.solution (v : HeightOneSpectrum (𝓞 ℚ)) (n m : ℕ) :
    v.asIdeal ^ n ∣ Ideal.span {(m : 𝓞 ℚ)} ↔ prime v ^ n ∣ m := by
  rw [asIdeal_eq_span, Ideal.span_singleton_pow, Ideal.dvd_iff_le,
    Ideal.span_singleton_le_span_singleton, ← Nat.cast_pow, ← map_dvd_iff Rat.ringOfIntegersEquiv, map_natCast, map_natCast,
    Int.natCast_dvd_natCast]
end GroundTheory.Global.DirichletHecke
