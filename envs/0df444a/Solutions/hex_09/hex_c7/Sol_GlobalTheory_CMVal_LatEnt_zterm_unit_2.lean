-- Prove2me | solution 2 for GlobalTheory.CMVal.LatEnt.zterm_unit
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-30T02:56:10.447102+00:00
-- url     : https://prove2.me/submissions/66412463-70be-4703-8f6c-984a54d1ea35

import Mathlib
import Definitions.hex_18.hex_06.Def_Formalism_PairingDivisors_StatementA
import Definitions.hex_cc.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsFinSetSplitPlacesCoprimeConductor
import Definitions.hex_31.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasSumZeroOfTwoLe
import Definitions.hex_b2.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedEqOneOfLe
import Definitions.hex_08.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_TsumIdealMulAbsNormCpowEqExpTsum
import Definitions.hex_06.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableZterm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal
open GlobalTheory GlobalTheory.CMVal GlobalTheory.CMVal.LatEnt
variable {E : Type} [Field E] [NumberField E]

theorem solution (χ : HChar E) (s : ℂ) {u : (Af E)ˣ} (hu : ∀ w, Valued.v ((u : Af E) w) = 1) :
    zterm χ s u = finPart χ u := by
  unfold zterm modF
  simp [hu]

