-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.QuantumMinorExpansion.jacS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:25:47.84635+00:00
-- url     : https://prove2.me/submissions/e70664ac-6d59-46e6-b24a-0ec19e95135e

import Definitions.hex_32.hex_1b.Def_Formalism_HermitianCurvature_StatementQr
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_26.hex_27.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_QuantumDetHighestWeightHolds
import Definitions.hex_7e.hex_10.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ShiftedGeneratorEqIteSmulAdd
import Definitions.hex_bf.hex_5f.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_GeneratorCommutatorQuantumDet
import Definitions.hex_45.hex_98.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QuantumMinorExpansion
import Theorems.hex_4c.hex_61.Thm_Formalism_FourierDecayAlt_P_QuantumMinorExpansion_map_qminor
import Theorems.hex_8f.hex_a1.Thm_Formalism_FourierDecayAlt_P_QuantumMinorExpansion_sign_succ
import Theorems.hex_c1.hex_7c.Thm_Formalism_FourierDecayAlt_P_QuantumMinorExpansion_eps_swap
import Theorems.hex_f5.hex_b1.Thm_Formalism_FourierDecayAlt_P_QuantumMinorExpansion_Xf_poly
import Theorems.hex_74.hex_1f.Thm_Formalism_FourierDecayAlt_P_QuantumMinorExpansion_sq_one
import Theorems.hex_37.hex_d3.Thm_Formalism_FourierDecayAlt_P_QuantumMinorExpansion_of_Xf
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Polynomial
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.QuantumMinorExpansion
open Formalism.REAL Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr Formalism.FourierDecayAlt.P.Qx6
variable {A : Type} [Ring A] [Algebra ℂ A] {m : ℕ} (E : Fin (m + 2) → Fin (m + 2) → A)
namespace Formalism.FourierDecayAlt.P.QuantumMinorExpansion
theorem _root_.solution (hE : GlRel E) (u : ℂ) (q : Fin (m + 2)) (i' : Fin (m + 1)) (j : Fin (m + 2)) :
    (qminor E (q.succAbove i').succAbove j.succAbove (u + 1) * qminor E q.succAbove j.succAbove u -
      qminor E q.succAbove j.succAbove (u + 1) * qminor E (q.succAbove i').succAbove j.succAbove u = 0) ∧
    ∀ x : Fin (m + 1),
      qminor E (q.succAbove i').succAbove j.succAbove (u + 1) * qminor E q.succAbove (j.succAbove x).succAbove u -
        qminor E q.succAbove j.succAbove (u + 1) * qminor E (q.succAbove i').succAbove (j.succAbove x).succAbove u =
      ((eps (q.succAbove i') q * eps j (j.succAbove x) : ℤ) : A) *
        (qdet E (u + 1) * qminor E (q.succAbove ∘ i'.succAbove) (j.succAbove ∘ x.succAbove) u) := by
  obtain ⟨h0, h1⟩ := of_Xf (EX E) _ u q i' j (Xf_poly E hE u q i' j)
  have hf : ∀ v : ℂ, (constantCoeff : A[X] →+* A) (algebraMap ℂ A[X] v) = algebraMap ℂ A v := by
    intro v
    rw [Polynomial.algebraMap_apply]
    simp
  have hE' : ∀ a b, (constantCoeff : A[X] →+* A) (EX E a b) = E a b := by
    intro a b
    unfold EX
    split_ifs <;> simp
  have F : ∀ {t : ℕ} (a b : Fin t → Fin (m + 2)) (w : ℂ),
      (constantCoeff : A[X] →+* A) (qminor (EX E) a b w) = qminor E a b w :=
    fun a b w => map_qminor E constantCoeff hf (EX E) hE' a b w
  constructor
  · have h2 := congrArg (constantCoeff : A[X] →+* A) h0
    simpa only [map_sub, map_mul, F, map_zero] using h2
  · intro x
    have h2 := congrArg (constantCoeff : A[X] →+* A) (h1 x)
    simp only [map_sub, map_mul, F, map_intCast, qdet] at h2
    rw [h2]
    have hsg : ((-1 : ℤ) ^ ((j.succAbove x : Fin (m + 2)) : ℕ) * (-eps (q.succAbove i') q * (-1) ^ (x : ℕ))) =
        eps (q.succAbove i') q * eps j (j.succAbove x) := by
      rw [sign_succ j x, eps_swap (Fin.succAbove_ne j x).symm]
      linear_combination (eps (q.succAbove i') q * eps j (j.succAbove x)) *
        sq_one ((j.succAbove x : Fin (m + 2)) : ℕ)
    rw [hsg]
    rfl
end Formalism.FourierDecayAlt.P.QuantumMinorExpansion
