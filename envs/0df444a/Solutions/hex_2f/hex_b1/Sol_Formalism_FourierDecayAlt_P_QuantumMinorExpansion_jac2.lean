-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.QuantumMinorExpansion.jac2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:39:53.494884+00:00
-- url     : https://prove2.me/submissions/8b75cb40-73dd-4dd3-bc4c-2414977ba822

import Definitions.hex_32.hex_1b.Def_Formalism_HermitianCurvature_StatementQr
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_26.hex_27.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_QuantumDetHighestWeightHolds
import Definitions.hex_7e.hex_10.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ShiftedGeneratorEqIteSmulAdd
import Definitions.hex_bf.hex_5f.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_GeneratorCommutatorQuantumDet
import Definitions.hex_45.hex_98.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QuantumMinorExpansion
import Theorems.hex_cf.hex_b7.Thm_Formalism_FourierDecayAlt_P_QuantumMinorExpansion_skip_two_succAbove_comp
import Theorems.hex_0c.hex_7f.Thm_Formalism_FourierDecayAlt_P_QuantumMinorExpansion_jacS
import Theorems.hex_6d.hex_d0.Thm_Formalism_FourierDecayAlt_P_skip_succ_identity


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
theorem _root_.solution (hE : GlRel E) (u : ℂ) (i q j p : Fin (m + 2)) (hiq : i ≠ q) :
    qminor E (skip1 i) (skip1 j) (u + 1) * qminor E (skip1 q) (skip1 p) u -
        qminor E (skip1 q) (skip1 j) (u + 1) * qminor E (skip1 i) (skip1 p) u =
      if i = q ∨ j = p then 0 else
        ((eps i q * eps j p : ℤ) : A) *
          (qdet E (u + 1) * qminor E (skip2 (min i q) (max i q)) (skip2 (min j p) (max j p)) u) := by
  have hs : ∀ r : Fin (m + 2), (skip1 r : Fin (m + 1) → Fin (m + 2)) = r.succAbove :=
    fun r => funext (skip_succ_identity (m + 1) r)
  obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hiq
  obtain ⟨h0, h1⟩ := jacS E hE u q i' j
  by_cases hjp : j = p
  · subst hjp
    rw [if_pos (Or.inr rfl), hs, hs, hs]
    exact h0
  · obtain ⟨x, rfl⟩ := Fin.exists_succAbove_eq (Ne.symm hjp)
    rw [if_neg (by tauto), skip_two_succAbove_comp q i', min_comm j, max_comm j, skip_two_succAbove_comp j x, hs, hs, hs, hs]
    exact h1 x
end Formalism.FourierDecayAlt.P.QuantumMinorExpansion
