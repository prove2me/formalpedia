-- Prove2me | Definitions.hex_eb.hex_de.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CMemCoeffSub
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CMemCoeffSub
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T12:57:13.391045+00:00
-- url     : https://prove2.me/theorems/ebdea5e6-9f9c-4c06-a3d4-2b8480f83d49
-- title:
--   CMem Coeff Sub
-- statement:
--   Definitions and structural lemmas for CMem Coeff Sub, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CMemCoeffSub.lean

import Mathlib
import Definitions.hex_ed.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DetOneAddSmulBlkMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators
namespace GlobalTheory.BlockDetPoly
def coeffSub {O X : Type} [CommRing O] (T : Subalgebra O (X → O)) (m : ℕ) :
    Subalgebra (MvPolynomial (Fin m) O) (X → MvPolynomial (Fin m) O) where
  carrier := {f | ∀ d, (fun x => MvPolynomial.coeff d (f x)) ∈ T}
  mul_mem' := by
    intro f g hf hg d
    have : (fun x => MvPolynomial.coeff d ((f * g) x)) = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d,
        (fun x => MvPolynomial.coeff p.1 (f x)) * (fun x => MvPolynomial.coeff p.2 (g x)) := by
      funext x
      simp [MvPolynomial.coeff_mul, Finset.sum_apply]
    rw [this]
    exact T.sum_mem fun p _ => T.mul_mem (hf _) (hg _)
  add_mem' := by
    intro f g hf hg d
    have : (fun x => MvPolynomial.coeff d ((f + g) x)) =
        (fun x => MvPolynomial.coeff d (f x)) + (fun x => MvPolynomial.coeff d (g x)) := by
      funext x
      simp
    rw [this]
    exact T.add_mem (hf _) (hg _)
  algebraMap_mem' := fun p d => T.algebraMap_mem (MvPolynomial.coeff d p)
end GlobalTheory.BlockDetPoly


