-- Prove2me | solution 1 for GroundTheory.Global.DirichletHecke.absNorm_span_natCast
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T09:29:21.573662+00:00
-- url     : https://prove2.me/submissions/a50a733f-2168-4a57-9fbb-6251ff400f5f

import Mathlib
import Definitions.hex_28.hex_8e.Def_GroundTheory_GlobalFields_AnalyticClassNumber_DirichletHeckeLocal
import Definitions.hex_c4.hex_79.Def_GroundTheory_GlobalFields_AnalyticClassNumber_DirichletHecke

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
open IsDedekindDomain NumberField IdeleGroup Topology Filter
open scoped GroundTheory.LocalField.Abstract
noncomputable section
open GroundTheory.Global.DirichletHecke
open _root_.GroundTheory.Global.Cyclotomic GroundTheory.LocalField.Abstract RationalSymbol
namespace GroundTheory.Global.DirichletHecke
theorem _root_.solution (m : ℕ) : Ideal.absNorm (Ideal.span {(m : 𝓞 ℚ)}) = m := by
  rw [Ideal.absNorm_span_singleton, ← map_natCast (algebraMap ℤ (𝓞 ℚ)) m, Algebra.norm_algebraMap,
    NumberField.RingOfIntegers.rank, Module.finrank_self, pow_one, Int.natAbs_natCast]
end GroundTheory.Global.DirichletHecke
