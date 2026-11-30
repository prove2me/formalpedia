-- Prove2me | solution 1 for GlobalTheory.KZ.ES.kc_quot_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:11:18.254436+00:00
-- url     : https://prove2.me/submissions/4717cc7d-184a-4f79-aa9c-1b0698394797

import Mathlib
import Definitions.hex_a3.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiagMod
import Definitions.hex_2c.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NqSubGalSmall
import Definitions.hex_bb.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KroneckerCongruenceFrobeniusDiagStatement
import Definitions.hex_bf.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeTranslateNormProductEqOfDvdStatement
import Definitions.hex_f0.hex_de.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPrimitiveQuotientLevelPrimeToStatement
import Definitions.hex_e9.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KroneckerCongruenceModularFunctionTowerLevel
import Theorems.hex_1c.hex_bb.Thm_GlobalTheory_KZ_ES_kc_div_sub_one
import Theorems.hex_15.hex_fc.Thm_GlobalTheory_KZ_Betti_mem_potSub
import Theorems.hex_32.hex_3e.Thm_GlobalTheory_KZ_Betti_mem_trivSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.KZ.Betti.mem_potSub
attribute [local simp] GlobalTheory.KZ.Betti.mem_trivSub



set_option autoImplicit false
noncomputable section
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ GlobalTheory.KZ.ES
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.ES
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}
namespace GlobalTheory.KZ.ES
theorem _root_.solution {L : Type} [Field L] (W : ValuationSubring L) {x y : L} (hx : W.valuation (x - 1) < 1)
    (hy : W.valuation (y - 1) < 1) : W.valuation (x / y - 1) < 1 := by
  have hy1 : W.valuation y = 1 := by
    have := Valuation.map_one_add_of_lt W.valuation hy
    simpa using this
  apply kc_div_sub_one W hy1
  have e : x - y = (x - 1) - (y - 1) := by ring
  rw [e]
  exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hx hy)
end GlobalTheory.KZ.ES
