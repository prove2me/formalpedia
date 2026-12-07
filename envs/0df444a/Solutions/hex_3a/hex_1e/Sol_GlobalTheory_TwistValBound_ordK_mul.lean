-- Prove2me | solution 1 for GlobalTheory.TwistValBound.ordK_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:00:47.799539+00:00
-- url     : https://prove2.me/submissions/e6d54f92-a5db-46f5-9d94-de22d3c0a0e9

import Mathlib
import Definitions.hex_3b.hex_4f.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_SizeAt
import Definitions.hex_a8.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TieTest
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_ea.hex_c6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ToricSymbols
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_0f.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NuHTwisted
import Definitions.hex_31.hex_87.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUniqueIdeleOfLinearEquivQuotientLocal
import Definitions.hex_74.hex_28.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsNormSubEqOne
import Definitions.hex_ff.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedThetaValueValuationLeDivSq
import Theorems.hex_50.hex_05.Thm_GlobalTheory_TwistValBound_ordR_mul
import Theorems.hex_ac.hex_56.Thm_GlobalTheory_TwistValBound_ordK_eq
import Theorems.hex_c3.hex_d7.Thm_GlobalTheory_TwistValBound_exists_frac
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_7d.hex_32.Thm_GlobalTheory_VolFin_exists_frac
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.BigTop GlobalTheory.BigTop.Fun GlobalTheory.SqTop NumberField IsDedekindDomain
open GlobalTheory.FunObj.SqNum (nuH halfRank IsTor)
open GlobalTheory.CMVal GlobalTheory.HeckeGal
noncomputable section
open GlobalTheory GlobalTheory.TwistValBound
variable (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {R}
namespace GlobalTheory.TwistValBound
theorem _root_.solution (x y : FractionRing R) (hx : x ≠ 0) (hy : y ≠ 0) : ordK R (x * y) = ordK R x + ordK R y := by
  obtain ⟨a, b, ha, hb, h⟩ := exists_frac hx
  obtain ⟨c, d, hc, hd, h'⟩ := exists_frac hy
  rw [ordK_eq hx hb h, ordK_eq hy hd h', ordK_eq (mul_ne_zero hx hy) (a := a * c) (mul_ne_zero hb hd)
    (by rw [map_mul, map_mul, ← h, ← h']; ring), ordR_mul ha hc, ordR_mul hb hd]
  push_cast
  ring
end GlobalTheory.TwistValBound
