-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FieldNumbers_DivPrincipalDegree_proof_91cbdf9130a4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:17:05.002132+00:00
-- url     : https://prove2.me/submissions/ae93ec89-f536-4f62-a3e0-aa1b8c5a70fe

import Mathlib
import Definitions.hex_3c.hex_db.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_Statements
import Definitions.hex_d3.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_IsMultiHomogIdealIff
import Definitions.hex_f6.hex_22.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_CycDim
import Definitions.hex_0f.hex_ec.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PDivPrincipalDegree
import Theorems.hex_96.hex_68.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_isMultiProjPrime_relDim_zero_of_divCycle_ne_zero_da730efa99a3

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FieldNumbers
open GroundTheory.Heights₂.Heights.NumbersDVR
universe u
namespace GroundTheory.Heights₂.Heights.FieldNumbers
namespace DivPrincipalDegree
theorem _root_.solution (h₁ : CutRational.Statement.{u}) (h₂ : IntNumBase.Statement.{u})
    (h₃ : IntNumZeroSlot.Statement.{u}) : DivPrincipalDegree.Statement.{u} := by
  intro F _ K _ _ ι _ P hP hdim b f g hf hg hfP hgP
  have hcut := h₁ F K ι P hP 0 (by rw [hdim]; rfl) b b f g hf hg hfP hgP ![]
  have hzero : intNum F P (Fin.snoc (α := fun _ => K → ℤ) (![] : Fin 0 → K → ℤ)
      (fun k => (b k : ℤ) - b k)) = 0 :=
    (h₃ F K ι P).1 1 _ (Fin.last 0) (by rw [Fin.snoc_last]; funext k; simp)
  rw [hzero] at hcut
  refine Eq.trans ?_ hcut.symm
  unfold cycEval
  refine finsum_congr fun W => ?_
  by_cases hW : ratDiv P f g W = 0
  · rw [hW, zero_mul, zero_mul]
  · congr 1
    have hfg : divCycle P f W ≠ 0 ∨ divCycle P g W ≠ 0 := by
      by_contra h
      push Not at h
      exact hW (by rw [ratDiv, h.1, h.2, sub_zero])
    obtain ⟨hWm, hW0⟩ := hfg.elim (isMultiProjPrime_relDim_zero_of_divCycle_ne_zero hP hdim hf hfP)
      (isMultiProjPrime_relDim_zero_of_divCycle_ne_zero hP hdim hg hgP)
    obtain ⟨-, he⟩ := h₂ F K ι W hWm hW0
    show ((resDeg W : ℕ) : ℤ) = intNum F W ![]
    unfold resDeg
    rw [dif_pos hWm.isPrime, he]
end DivPrincipalDegree
end GroundTheory.Heights₂.Heights.FieldNumbers
