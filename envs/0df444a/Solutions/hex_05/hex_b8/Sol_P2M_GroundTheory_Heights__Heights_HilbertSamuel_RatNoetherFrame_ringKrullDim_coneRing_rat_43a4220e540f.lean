-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_RatNoetherFrame_ringKrullDim_coneRing_rat_43a4220e540f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:46:45.531029+00:00
-- url     : https://prove2.me/submissions/49b6de5e-6144-4ab1-9144-2390906adf68

import Mathlib
import Definitions.hex_8e.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsRatNoetherFrame
import Definitions.hex_e8.hex_8e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterGoodA
import Definitions.hex_8e.hex_7b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterGoodB
import Definitions.hex_0b.hex_21.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterGoodE
import Definitions.hex_8d.hex_72.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_StepTStB
import Definitions.hex_d6.hex_f6.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_IntToRat
import Definitions.hex_2e.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PRatNoetherFrame
import Theorems.hex_a4.hex_d4.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_RatNoetherFrame_ker_coneMap_rat_150fe9ec88c9
import Theorems.hex_5f.hex_03.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_RatNoetherFrame_withBot_eq_of_add_one_41082690f177
import Theorems.hex_aa.hex_5f.Thm_ReciprocityTheory_AnForm_R_extQ_spec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.RatNoetherFrame
variable {Ω : Type} [Field Ω] [CharZero Ω] {J : Type}
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.RatNoetherFrame
theorem _root_.solution {κ : Type} [Fintype κ] (x : Ix κ → Ω) (D : ℕ)
    (h : IsArithVar (ι := GlobalTheory κ) (coordIdeal ℤ x) (D + 1)) :
    ringKrullDim (coneMap ℚ x).range = ((D + 1 : ℕ) : WithBot ℕ∞) := by
  obtain ⟨-, ⟨hprime, -, -⟩, hH, hdim⟩ := h
  have : (coordIdeal ℤ x).IsPrime := hprime
  have hch : ∀ m : ℤ, (C m : MvPolynomial (Ix κ) ℤ) ∈ coordIdeal ℤ x → m = 0 := by
    intro m hm
    have hm' : m ∈ (coordIdeal ℤ x).comap (C : ℤ →+* MvPolynomial (Ix κ) ℤ) := hm
    have hm'' : m ∈ (⊥ : Ideal ℤ) := hH ▸ hm'
    exact (Ideal.mem_bot).mp hm''
  obtain ⟨-, -, hd⟩ := ReciprocityTheory.AnForm.R.extQ_spec (coordIdeal ℤ x) hch
  rw [Fintype.card_unit] at hdim
  rw [hdim] at hd
  have e1 := ((Ideal.quotEquivOfEq (ker_coneMap_rat x)).symm).trans
    (Ideal.quotientKerEquivRange (coneMap ℚ x)).toRingEquiv
  rw [← ringKrullDim_eq_of_ringEquiv e1]
  exact withBot_eq_of_add_one hd
end GroundTheory.Heights₂.Heights.HilbertSamuel.RatNoetherFrame
