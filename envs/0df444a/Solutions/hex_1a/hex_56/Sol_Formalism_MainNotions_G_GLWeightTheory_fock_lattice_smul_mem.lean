-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.fock_lattice_smul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T11:01:13.093795+00:00
-- url     : https://prove2.me/submissions/d41ef8ae-fa00-4afa-b21d-ebef517b1186

import Definitions.hex_a4.hex_57.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ValuationNonnegIffIntegral
import Definitions.hex_2c.hex_01.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IntegralPolyLinearMapClosed
import Theorems.hex_83.hex_21.Thm_Formalism_MainNotions_G_GLWeightTheory_mem_fock_lattice_iff_coeff
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution {p : ℕ} (hV : ValuationProperties p O) {σ : Type} (o : O) {F : MvPolynomial σ (KK O)}
    (hF : InBB (O := O) p F) : InBB (O := O) p (o • F) := by
  obtain ⟨-, hVmul, -, -, -, hVint⟩ := id hV
  rw [mem_fock_lattice_iff_coeff hV] at hF ⊢
  intro m
  rw [coeff_smul, Algebra.smul_def, hVmul]
  have ho : 0 ≤ vK p (algebraMap O (KK O) o) := (hVint _).2 ⟨o, rfl⟩
  calc (0 : WithTop ℚ) ≤ vK p (F.coeff m) + halfFactorialValuation p m := hF m
    _ ≤ vK p (algebraMap O (KK O) o) + vK p (F.coeff m) + halfFactorialValuation p m :=
        add_le_add_left (le_add_of_nonneg_left ho) _
end Formalism.MainNotions.G.GLWeightTheory
