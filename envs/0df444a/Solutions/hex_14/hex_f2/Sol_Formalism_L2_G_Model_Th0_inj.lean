-- Prove2me | solution 1 for Formalism.L2.G.Model.Th0_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T09:05:33.226482+00:00
-- url     : https://prove2.me/submissions/fe88e486-a0e1-4e66-8c02-3886a5b40830

import Definitions.hex_95.hex_e4.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_FlatModels_LetterB
import Definitions.hex_5b.hex_c5.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_FlatModels_PolynomialThetaProduct
import Theorems.hex_8e.hex_3d.Thm_Formalism_L2_G_Model_polynomial_theta_product
import Theorems.hex_17.hex_54.Thm_Formalism_L2_G_Model_qf_ne
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility
variable {S : Type} [Fintype S] [DecidableEq S]
namespace Formalism.L2.G.Model
theorem _root_.solution (R : Type) [CommRing R] [IsDomain R] (m : ℕ) (hm : 1 ≤ m) (vec : S → Bool) (d : S → ℕ)
    (F G : MvPolynomial (S × Fin (m + 1)) R) (hF : F ∈ Pol R (m + 1) d) (hG : G ∈ Pol R (m + 1) d)
    (h : Th0 R m vec F = Th0 R m vec G) : F = G := by
  have h1 := polynomial_theta_product R m hm vec d F hF
  have h2 := polynomial_theta_product R m hm vec d G hG
  rw [h, h2] at h1
  refine (mul_left_cancel₀ ?_ h1).symm
  apply Finset.prod_ne_zero_iff.2
  intro s _
  apply pow_ne_zero
  intro h0
  apply qf_ne R m (vec s)
  have hinj : Function.Injective (fun c : Fin (m + 1) => (s, c)) := fun a b h => (Prod.mk.inj h).2
  exact rename_injective _ hinj (by rw [map_zero]; exact h0)
end Formalism.L2.G.Model
