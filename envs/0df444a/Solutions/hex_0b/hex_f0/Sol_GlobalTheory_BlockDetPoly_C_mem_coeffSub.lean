-- Prove2me | solution 1 for GlobalTheory.BlockDetPoly.C_mem_coeffSub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:08:18.989449+00:00
-- url     : https://prove2.me/submissions/5dfab027-0f03-4998-9b7b-8d9449099444

import Mathlib
import Definitions.hex_ed.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DetOneAddSmulBlkMem
import Definitions.hex_eb.hex_de.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CMemCoeffSub

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators
open GlobalTheory GlobalTheory.BlockDetPoly
namespace GlobalTheory.BlockDetPoly
theorem _root_.solution {O X : Type} [CommRing O] (T : Subalgebra O (X → O)) (m : ℕ)
    (t : X → O) (ht : t ∈ T) : (fun x => MvPolynomial.C (t x)) ∈ coeffSub T m := by
  show ∀ d : Fin m →₀ ℕ,
    (fun x => MvPolynomial.coeff d (MvPolynomial.C (t x) : MvPolynomial (Fin m) O)) ∈ T
  intro d
  rcases eq_or_ne d 0 with rfl | hd
  · simpa using ht
  · have h0 : (fun x => MvPolynomial.coeff d (MvPolynomial.C (t x) : MvPolynomial (Fin m) O)) = 0 := by
      funext x
      simp [MvPolynomial.coeff_C, Ne.symm hd]
    rw [h0]
    exact T.zero_mem
end GlobalTheory.BlockDetPoly
