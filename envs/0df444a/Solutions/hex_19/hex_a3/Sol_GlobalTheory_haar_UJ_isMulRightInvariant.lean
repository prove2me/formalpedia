-- Prove2me | solution 1 for GlobalTheory.haar_UJ_isMulRightInvariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:23:27.698993+00:00
-- url     : https://prove2.me/submissions/b650d265-f505-4838-bb0b-d641fd90b4bc

import Mathlib
import Definitions.hex_ba.hex_87.Def_Formalism_RealPlaceAnalysis_SmoothOnGVIff
import Definitions.hex_64.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ModularCharacterEqOneOnExpHermitian
import Definitions.hex_c2.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndefiniteUnitaryGroupHaarIsMulRightInvariant
import Theorems.hex_26.hex_62.Thm_Formalism_REAL_indefinite_unitary_unimodular


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open Formalism.REAL (UJ KG toM toMK muK expG inG Jm Kset)
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ (n : ℕ) (ε : Fin n → Bool) (μ : Measure (UJ ε)) [μ.IsHaarMeasure], μ.IsMulRightInvariant := by
  intro n ε μ _
  have hR : (Formalism.REAL.muG ε).IsMulRightInvariant := ⟨fun g => Formalism.REAL.indefinite_unitary_unimodular n ε g⟩
  rw [Measure.isMulLeftInvariant_eq_smul μ (Formalism.REAL.muG ε)]
  exact ⟨fun g => by rw [Measure.map_smul, hR.map_mul_right_eq_self]⟩
end GlobalTheory
