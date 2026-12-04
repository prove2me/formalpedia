-- Prove2me | solution 1 for Formalism.L2.DIV.errG_compare
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T10:06:42.649157+00:00
-- url     : https://prove2.me/submissions/da8b28fe-5eed-4081-a48d-6aa200f24b6c

import Definitions.hex_31.hex_e4.Def_Formalism_LocalToGlobal_Divisibility_Numbers
import Definitions.hex_e4.hex_cb.Def_Formalism_LocalRingCardinality_DataForced
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_7a.hex_4a.Def_Formalism_LocalRingCardinality_DataErr
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_f8.hex_4c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleWeightMiddleEntries
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_be.hex_3c.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_NonemptyFieldAxiomsCyclicPow
import Definitions.hex_a2.hex_07.Def_Formalism_LocalToGlobal_Divisibility_NumbersLemmas

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions Formalism.FrobeniusOrbits NumberField IsDedekindDomain
open scoped BigOperators
open Formalism.MainNotions.G
variable (D : D7) (L : SizeData₂ D) (Del h0 : ℕ)
variable {p : ℕ} (hh : Formalism.MainNotions.G.hP D p = (ofRecord D L Del h0).hP p)
omit hh
namespace Formalism.L2.DIV
theorem _root_.solution (N : NumDatum) (y : ℝ) (hy : 0 ≤ y) :
    (N.Nm : ℝ) ^ 2 + y ≤ (N.Nm : ℝ) * ((N.Nm : ℝ) + N.R.t) + y ∧
      (N.Nm : ℝ) * ((N.Nm : ℝ) + N.R.t) + y ≤ 2 * ((N.Nm : ℝ) ^ 2 + y) := by
  have hNt : N.R.t ≤ N.Nm := by
    unfold NumDatum.Nm Formalism.BasicNotions.Ranks.N
    calc N.R.t ≤ 2 * (N.R.t + 1) := by omega
      _ ≤ N.R.m * (N.R.t + 1) := Nat.mul_le_mul_right _ N.R.two_le_m
      _ ≤ N.R.k + N.R.m * (N.R.t + 1) := Nat.le_add_left _ _
  have hNt' : (N.R.t : ℝ) ≤ N.Nm := by exact_mod_cast hNt
  have h0 : (0 : ℝ) ≤ N.Nm := Nat.cast_nonneg _
  have ht : (0 : ℝ) ≤ N.R.t := Nat.cast_nonneg _
  constructor
  · nlinarith
  · nlinarith [mul_le_mul_of_nonneg_left hNt' h0]
end Formalism.L2.DIV
