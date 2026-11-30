-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.hdU_proved
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:45:40.817901+00:00
-- url     : https://prove2.me/submissions/a3b07dba-89b7-46d0-b886-2b558e8b454d

import Definitions.hex_a9.hex_9b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PadicGeMulNat
import Definitions.hex_0e.hex_54.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_BinomialExpansionCoeffZeroOfDeg
import Theorems.hex_59.hex_88.Thm_Formalism_MainNotions_G_GLWeightTheory_binomial_expansion_coeff_padic_dvd
import Theorems.hex_d1.hex_bb.Thm_Formalism_MainNotions_G_GLWeightTheory_choose_shift_binomial_expansion
import Theorems.hex_bb.hex_8b.Thm_Formalism_MainNotions_G_GLWeightTheory_unit_product_eq_choose

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Polynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution {p : ℕ} (hp : p.Prime) : HdU p := by
  intro t rho hrho
  refine ⟨fun l => binomialExpansionCoeff (p ^ (t + 1)) rho rho l, fun n => ?_, fun l => ?_⟩
  · rw [unit_product_eq_choose]
    exact_mod_cast choose_shift_binomial_expansion (p ^ (t + 1)) rho rho n
  · have h := binomial_expansion_coeff_padic_dvd p (t + 1) hp rho rho l
    rw [Nat.div_eq_of_lt hrho, Nat.sub_zero] at h
    exact h
end Formalism.MainNotions.G.GLWeightTheory
