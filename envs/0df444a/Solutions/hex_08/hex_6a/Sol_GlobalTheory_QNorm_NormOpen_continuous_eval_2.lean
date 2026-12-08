-- Prove2me | solution 2 for GlobalTheory.QNorm.NormOpen.continuous_eval
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:41:09.368616+00:00
-- url     : https://prove2.me/submissions/4ba05fd8-fc71-4a65-a050-03b80b3d96c4

import Mathlib
import Definitions.hex_e1.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_SqSubLeNormSub
import Definitions.hex_12.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HigherUnitsLeSquaresHigherUnits
import Definitions.hex_ce.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsSupersetMemSUnits
import Definitions.hex_46.hex_18.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_UnitNormFormAtOddPlace
import Definitions.hex_14.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_QuadraticFormIdeleValuesMemNhdsOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Topology
open GlobalTheory GlobalTheory.QNorm
open GlobalTheory.QNorm.NormOpen
variable {F : Type} [Field F] [NumberField F]
theorem solution (v : HeightOneSpectrum (𝓞 F)) :
    Continuous (fun a : FiniteAdeleRing (𝓞 F) F => a v) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold FiniteAdeleRing; first | fun_prop | continuity | measurability | simp_all | aesop)
