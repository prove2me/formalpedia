-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.SmoothExtensionClosedSet.inv_fix
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-01T23:38:20.348498+00:00
-- url     : https://prove2.me/submissions/363bafc3-ff53-4a23-ba54-5832c7428c0f

import Definitions.hex_4a.hex_00.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FixedPointsGramVector
import Definitions.hex_71.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FlagStabilizerFixesFrame
import Definitions.hex_72.hex_fc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MajorantEstimate
import Definitions.hex_3c.hex_27.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SupportPhiZeroSubset
import Definitions.hex_2c.hex_0b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PointwiseBoundHolds
import Definitions.hex_9c.hex_1a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PolynomialProperness_IsoRightInv
import Definitions.hex_ca.hex_07.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PolynomialProperness_NsqMulVecLe
import Definitions.hex_b5.hex_15.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PolynomialProperness_ZhatNormLinearBound
import Definitions.hex_d2.hex_a6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryQuotientCompactness_UnitaryWeylCompact
import Mathlib.Tactic
import Theorems.hex_f8.hex_f9.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_inv_fix
import Theorems.hex_5a.hex_71.Thm_Formalism_FourierDecayAlt_Q_TInvW_inv_fix
import Theorems.hex_c5.hex_71.Thm_PI_QuotSetU_UnitaryGroupMassFormula_SW_inv_fix
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.SmoothExtensionClosedSet
open Finset Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt PI.PolynomialProperness PI.PolynomialProperness.CoreW
open scoped ComplexConjugate
noncomputable section
variable {k r : ℕ}
theorem _root_.solution {s : B.Mat k r} (hs : s ∈ B.GV k r) {v : Fin (2 * r + k + 1) → ℂ} (hv : s *ᵥ v = v) :
    s⁻¹ *ᵥ v = v  := by
  classical
  have hrow : ∀ i l : Fin (2 * r + k + 1), Hpk k r i l =
      if (i.val < r ∨ r + k < i.val) then (if l.val + i.val = 2 * r + k then 1 else 0)
      else (if i = l then (if i.val = r + k then -1 else 1) else 0) := by
    intro i l
    have := i.isLt
    have := l.isLt
    unfold Hpk
    split_ifs <;> first | rfl | (exfalso; (try simp [Fin.ext_iff] at *); omega)
  have hHH : Hpk k r * Hpk k r = 1 := by
    ext i j
    have := i.isLt
    have := j.isLt
    rw [Matrix.mul_apply, Matrix.one_apply]
    by_cases hi : i.val < r ∨ r + k < i.val
    · have hl : (2 * r + k - i.val) < 2 * r + k + 1 := by omega
      have hh : (2 * r + k - i.val < r ∨ r + k < 2 * r + k - i.val) := by omega
      rw [Finset.sum_eq_single ⟨2 * r + k - i.val, hl⟩]
      · rw [hrow i ⟨2 * r + k - i.val, hl⟩, hrow ⟨2 * r + k - i.val, hl⟩ j]
        simp only [if_pos hi, if_pos hh]
        by_cases hij : i = j
        · subst hij
          rw [if_pos (show (i.val + (2 * r + k - i.val) = 2 * r + k) by omega), if_pos rfl]
          rw [if_pos (show (2 * r + k - i.val + i.val = 2 * r + k) by omega)]
          simp
        · have h2 : ¬ (j.val + (2 * r + k - i.val) = 2 * r + k) := by
            intro h; apply hij; ext; omega
          rw [if_neg h2, if_neg hij]
          simp
      · intro l _ hl'
        have := l.isLt
        rw [hrow i l]
        have h3 : ¬ (l.val + i.val = 2 * r + k) := by
          intro h; apply hl'; ext; show l.val = 2 * r + k - i.val; omega
        simp only [if_pos hi, if_neg h3]
        simp
      · simp
    · have hn : ¬ (i.val < r ∨ r + k < i.val) := hi
      push_neg at hi
      rw [Finset.sum_eq_single i]
      · rw [hrow i i, hrow i j]
        simp only [if_neg hn]
        by_cases hij : i = j
        · subst hij
          by_cases h : i.val = r + k <;> simp [h]
        · simp [hij]
      · intro l _ hl'
        rw [hrow i l]
        simp only [if_neg hn, if_neg (Ne.symm hl')]
        simp
      · simp
  have hg : sᴴ * Hpk k r * s = Hpk k r := hs
  have hs' : s⁻¹ = Hpk k r * sᴴ * Hpk k r := by
    apply Matrix.inv_eq_left_inv
    calc Hpk k r * sᴴ * Hpk k r * s = Hpk k r * (sᴴ * Hpk k r * s) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hg, hHH]
  rw [hs']
  calc (Hpk k r * sᴴ * Hpk k r) *ᵥ v = (Hpk k r * sᴴ * Hpk k r) *ᵥ (s *ᵥ v) := by rw [hv]
    _ = ((Hpk k r * sᴴ * Hpk k r) * s) *ᵥ v := by rw [Matrix.mulVec_mulVec]
    _ = v := by
      have : (Hpk k r * sᴴ * Hpk k r) * s = 1 := by
        calc Hpk k r * sᴴ * Hpk k r * s = Hpk k r * (sᴴ * Hpk k r * s) := by simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hg, hHH]
      rw [this, Matrix.one_mulVec]

