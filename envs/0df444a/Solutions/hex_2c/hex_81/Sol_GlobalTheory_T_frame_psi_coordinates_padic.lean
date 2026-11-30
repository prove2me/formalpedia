-- Prove2me | solution 1 for GlobalTheory.T.frame_psi_coordinates_padic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T02:20:39.796387+00:00
-- url     : https://prove2.me/submissions/1fc05b9d-4c05-420c-9331-61403b9c4e6e

import Mathlib
import Definitions.hex_71.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FramePsiCoordinatesPadic
import Mathlib
import Definitions.hex_0f.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IotaScalarOne
import Definitions.hex_9f.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FramePsiCoordinatesPadicStatement
import Theorems.hex_7e.hex_07.Thm_GlobalTheory_DetInv_frame_psi_eq_phiInv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (O : Type) [CommRing O] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O] (Λ : Type) [CommRing Λ] [Algebra ℤ_[p] Λ] (N h : ℕ) (ψ : RL p O Λ →+* RL p O Λ) (e : (Fin N → RL p O Λ) ≃ₗ[Ainf p O] (Fin h → Ainf p O)), IsPsi ψ → (∀ (i : Fin N) (l : Λ), ∃ t : Fin h → ℤ_[p], e (Pi.single i ((1 : Ainf p O) ⊗ₜ[ℤ_[p]] l)) = fun j => ofPadic p O (t j)) → ∀ w, e (fun i => ψ (w i)) = fun j => phiInv p O (e w j) := by
  first | exact @GlobalTheory.DetInv.frame_psi_eq_phiInv | exact GlobalTheory.DetInv.frame_psi_eq_phiInv | (intros; apply GlobalTheory.DetInv.frame_psi_eq_phiInv <;> assumption)
end _root_.GlobalTheory.T
