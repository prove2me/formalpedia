-- Prove2me | solution 1 for GlobalTheory.SympChange.inv_mul_mat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:08:46.02469+00:00
-- url     : https://prove2.me/submissions/d5968600-f3d6-409c-be8a-6e8500d2c6c5

import Mathlib
import Definitions.hex_eb.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapApply
import Definitions.hex_1e.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralSymplecticPreimageEq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped ContDiff
open GlobalTheory GlobalTheory.SympChange
namespace GlobalTheory.SympChange
theorem _root_.solution {g : ℕ} (γ : Sp g) : (γ⁻¹).mat * γ.mat = 1 := by
  unfold Sp.mat
  rw [SymplecticGroup.coe_inv']
  exact Matrix.nonsing_inv_mul _ (SymplecticGroup.symplectic_det γ.2)
end GlobalTheory.SympChange
