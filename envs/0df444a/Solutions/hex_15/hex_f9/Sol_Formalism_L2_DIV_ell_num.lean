-- Prove2me | solution 1 for Formalism.L2.DIV.ell_num
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T20:17:40.207035+00:00
-- url     : https://prove2.me/submissions/52c0fadc-8b64-4184-b207-fe1e706c6f18

import Definitions.hex_6b.hex_1b.Def_Formalism_LocalToGlobal_UnitaryNorms_CharDiv
import Definitions.hex_ab.hex_60.Def_Formalism_LocalToGlobal_UnitaryNorms_DefsDatum
import Definitions.hex_d3.hex_01.Def_Formalism_SharpRestriction_Divisibility_ZetaProductPairs
import Definitions.hex_5b.hex_a4.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowD
import Definitions.hex_f6.hex_19.Def_Formalism_LocalToGlobal_Divisibility_QLocTied
import Theorems.hex_01.hex_be.Thm_Formalism_L2_DIV_qE_ne_zero
import Theorems.hex_6f.hex_5f.Thm_Formalism_L2_DIV_qE_split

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
theorem _root_.solution {q : ℝ} (hq : 1 < q) (r t c : ℕ) (h : t ≤ c) :
    MainNotions.ZetaProductPairs.idxPar q r c * MainNotions.ZetaProductPairs.zetaProd q (r + c) *
               (q ^ (-((c * r : ℕ) : ℤ)) * MainNotions.ZetaProductPairs.qE q 1 r * MainNotions.ZetaProductPairs.qE q (t + 1) c) = MainNotions.ZetaProductPairs.zetaProd q t := by
  have hq0 : q ≠ 0 := by linarith
  have h1 := qE_ne_zero hq 1 (r + c) le_rfl
  have h2 := qE_ne_zero hq 1 r le_rfl
  have h3 := qE_ne_zero hq 1 t le_rfl
  have h4 := qE_ne_zero hq (t + 1) c (by omega)
  have hs := qE_split q h
  show q ^ (r * c) * MainNotions.ZetaProductPairs.qE q 1 (r + c) / (MainNotions.ZetaProductPairs.qE q 1 r * MainNotions.ZetaProductPairs.qE q 1 c) *
      (MainNotions.ZetaProductPairs.qE q 1 (r + c))⁻¹ * (q ^ (-((c * r : ℕ) : ℤ)) * MainNotions.ZetaProductPairs.qE q 1 r * MainNotions.ZetaProductPairs.qE q (t + 1) c) =
      (MainNotions.ZetaProductPairs.qE q 1 t)⁻¹
  rw [hs, _root_.zpow_neg, zpow_natCast, Nat.mul_comm c r]
  have hQ0 : q ^ (r * c) ≠ 0 := pow_ne_zero _ hq0
  field_simp
end Formalism.L2.DIV
