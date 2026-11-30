-- Prove2me | solution 1 for GlobalTheory.T.mapDR_span_and_linearIndependent_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T21:09:47.8495+00:00
-- url     : https://prove2.me/submissions/6605a17a-7042-465d-bb20-c70eebdbd9c6

import Mathlib
import Definitions.hex_e4.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FormsBaseChange
import Mathlib
import Definitions.hex_63.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_KaehlerOneFormsToExtensionDeRhamMulSelf
import Definitions.hex_16.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FormsBaseChangeStatement
import Theorems.hex_b0.hex_a3.Thm_GlobalTheory_W1_Base_forms_baseChange


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.W1 GlobalTheory.PD GlobalTheory.CechDR KaehlerDifferential
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k K L : Type) [Field k] [CharZero k] [Field K] [Field L] [Algebra k K] [Algebra k L] [Algebra K L] [IsScalarTower k K L] [FiniteDimensional K L], (∀ y : DR k L, ∃ (m : ℕ) (b : Fin m → L) (ω : Fin m → DR k K), y = ∑ j, b j • mapDR k K L (ω j)) ∧ ∀ (m : ℕ) (b : Fin m → L) (ω : Fin m → DR k K), LinearIndependent K b → ∑ j, b j • mapDR k K L (ω j) = 0 → ∀ j, ω j = 0 := by
  first | (exact @GlobalTheory.W1.Base.forms_baseChange) | (exact GlobalTheory.W1.Base.forms_baseChange) | (intros; apply GlobalTheory.W1.Base.forms_baseChange  <;> assumption)
end _root_.GlobalTheory.T
