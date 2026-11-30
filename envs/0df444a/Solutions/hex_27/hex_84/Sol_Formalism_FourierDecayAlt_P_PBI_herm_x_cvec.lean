-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBI.herm_x_cvec
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T05:30:58.388739+00:00
-- url     : https://prove2.me/submissions/c4c3c764-4728-4ea8-8e97-6e02b478980c

import Definitions.hex_26.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContDiffAtSecondCoordinate
import Definitions.hex_31.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsMeasurableSection
import Definitions.hex_fb.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SqrtDivMulEqSqrtMul
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBI
open Finset Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt.P.Dx2.DF
open scoped ComplexConjugate
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBI
open Finset Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.Dx2.DF
open scoped ComplexConjugate
noncomputable section
variable {k r : ℕ} {z' ν' : Fin (2 * r + k + 1) → ℂ}
theorem _root_.solution (x : Fin (2 * r + k + 1) → ℂ) (c : Co r) :
    herm (Hpk k r) x (cvec k z' ν' c) = (∑ a, conj (c.1 a) * herm (Hpk k r) x (ee k r a)) +
      (∑ a, conj (c.2.1 a) * herm (Hpk k r) x (es k r a)) + conj c.2.2.1 * herm (Hpk k r) x z' +
      conj c.2.2.2 * herm (Hpk k r) x ν'  := by
  have hadd : ∀ a b : Fin (2 * r + k + 1) → ℂ, herm (Hpk k r) x (a + b) = herm (Hpk k r) x a + herm (Hpk k r) x b := by
    intro a b
    unfold herm
    rw [star_add, add_dotProduct]
  have hsm : ∀ (c : ℂ) (a : Fin (2 * r + k + 1) → ℂ), herm (Hpk k r) x (c • a) = conj c * herm (Hpk k r) x a := by
    intro c a
    unfold herm
    rw [star_smul, smul_dotProduct, smul_eq_mul, ← starRingEnd_apply]
  have hz : herm (Hpk k r) x 0 = 0 := by
    have := hsm 0 0
    simpa using this
  have hsum : ∀ (s : Finset (Fin r)) (f : Fin r → (Fin (2 * r + k + 1) → ℂ)),
      herm (Hpk k r) x (∑ a ∈ s, f a) = ∑ a ∈ s, herm (Hpk k r) x (f a) := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simpa using hz
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd, ih]
  unfold cvec
  simp only [hadd, hsum, hsm]

