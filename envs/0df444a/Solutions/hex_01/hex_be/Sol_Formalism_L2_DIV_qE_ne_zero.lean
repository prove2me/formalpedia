-- Prove2me | solution 1 for Formalism.L2.DIV.qE_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T20:05:17.268307+00:00
-- url     : https://prove2.me/submissions/4ca24cef-5a9b-4b93-a75a-9a362f3a9c2f

import Definitions.hex_6b.hex_1b.Def_Formalism_LocalToGlobal_UnitaryNorms_CharDiv
import Definitions.hex_ab.hex_60.Def_Formalism_LocalToGlobal_UnitaryNorms_DefsDatum
import Definitions.hex_d3.hex_01.Def_Formalism_SharpRestriction_Divisibility_ZetaProductPairs
import Definitions.hex_5b.hex_a4.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowD
import Definitions.hex_f6.hex_19.Def_Formalism_LocalToGlobal_Divisibility_QLocTied
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix NumberField IsDedekindDomain Formalism.BasicNotions Formalism.DoubleCosetMeasures Formalism.L2.Host
open scoped ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.DIV
open QLoc
variable {D : D7} {C : CharFrame D} {nch : NChoice D}
namespace Formalism.L2.DIV
theorem _root_.solution {q : ℝ} (hq : 1 < q) (a c : ℕ) (ha : 1 ≤ a) : MainNotions.ZetaProductPairs.qE q a c ≠ 0 := by
  unfold MainNotions.ZetaProductPairs.qE
  rw [Finset.prod_ne_zero_iff]
  intro i hi
  rw [Finset.mem_Icc] at hi
  have hi1 : (0 : ℤ) < i := by exact_mod_cast (show 0 < i by omega)
  have hlt : q ^ (-(i : ℤ)) < 1 := by
    rw [_root_.zpow_neg, zpow_natCast]
    exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ hq (by omega))
  exact sub_ne_zero.mpr (ne_of_gt hlt)
end Formalism.L2.DIV
