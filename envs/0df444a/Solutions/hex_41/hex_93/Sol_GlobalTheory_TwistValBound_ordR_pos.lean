-- Prove2me | solution 1 for GlobalTheory.TwistValBound.ordR_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:28:51.23755+00:00
-- url     : https://prove2.me/submissions/57512b6d-ac79-4aa4-9b66-e766d9b56e08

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
import Theorems.hex_dc.hex_f3.Thm_GlobalTheory_TwistValBound_ordR_eq_zero_iff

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
theorem _root_.solution {a : R} (ha : a ≠ 0) (hu : ¬ IsUnit a) : (0 : ℝ) < ordR R a := by
  exact_mod_cast Nat.pos_of_ne_zero fun h => hu ((ordR_eq_zero_iff ha).1 h)
end GlobalTheory.TwistValBound
