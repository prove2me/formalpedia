-- Prove2me | solution 2 for GroundTheory.Global.DirichletHecke.toZModPow_eq_one_of_norm_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:43:20.756144+00:00
-- url     : https://prove2.me/submissions/d3739dcf-31e9-412a-9430-1de85e261dff

import Mathlib
import Definitions.hex_c4.hex_79.Def_GroundTheory_GlobalFields_AnalyticClassNumber_DirichletHecke
import Definitions.hex_ef.hex_47.Def_GroundTheory_GlobalFields_AnalyticClassNumber_QuadraticDirichletConductor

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
variable {p : ℕ} [Fact p.Prime]
namespace GroundTheory.Global.DirichletHecke
theorem _root_.solution {u : ℤ_[p]} {k : ℕ}
    (h : ‖(u : ℚ_[p]) - 1‖ ≤ ((p : ℝ) ^ k)⁻¹) : PadicInt.toZModPow k u = 1 := by
  have hmem : u - 1 ∈ Ideal.span {(p : ℤ_[p]) ^ k} := by
    rw [← PadicInt.norm_le_pow_iff_mem_span_pow, zpow_neg, zpow_natCast]
    rw [PadicInt.norm_def, PadicInt.coe_sub, PadicInt.coe_one]
    exact h
  rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at hmem
  exact hmem
end GroundTheory.Global.DirichletHecke
