-- Prove2me | solution 1 for GlobalTheory.Hk3.IntWittMod.hform_unitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T18:29:58.301816+00:00
-- url     : https://prove2.me/submissions/7bae2a23-0606-4836-83b6-40bf5e148655

import Mathlib
import Definitions.hex_1e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SelfDualOne
import Definitions.hex_83.hex_93.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeModelVacuumTranslateClassesIndependent
import Definitions.hex_bb.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DvdPowZeroIff
import Definitions.hex_f9.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralWittUnitaryModUniformizerStatement
import Definitions.hex_5b.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnitaryGroupHenselStepFamiliesStatement
import Definitions.hex_f3.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralWittTheoremModUniformizerPow
import Theorems.hex_7b.hex_39.Thm_GlobalTheory_Hk3_IntWittMod_hform_eq_dot
import Theorems.hex_d7.hex_8e.Thm_Formalism_DivisionValues_RationalHermitianForm_hform_eq_dot
import Theorems.hex_7f.hex_6c.Thm_Formalism_UG_P_hform_eq_dot


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Hk3 GlobalTheory.Hk3.IntWittMod
open Matrix GlobalTheory.Hk3.IntWitt
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]
namespace GlobalTheory.Hk3.IntWittMod
theorem _root_.solution (σ : L →+* L) {n : ℕ} (J : Matrix (Fin n) (Fin n) L) (h : Formalism.UG.UJ σ J) (x y : Fin n → L) :
    Formalism.UG.hform σ J (((h : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) *ᵥ x)
      (((h : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) *ᵥ y) = Formalism.UG.hform σ J x y := by
  have hu : Formalism.UG.cT σ ((h : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) * J * ((h : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) = J := h.2
  rw [hform_eq_dot, hform_eq_dot]
  set H := ((h : GL (Fin n) L) : Matrix (Fin n) (Fin n) L)
  have e1 : (fun i => σ ((H *ᵥ x) i)) = (H.map σ) *ᵥ (fun i => σ (x i)) := by
    funext i; exact RingHom.map_mulVec σ H x i
  rw [e1, ← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  congr 1
  exact congrArg (· *ᵥ y) hu
end GlobalTheory.Hk3.IntWittMod
