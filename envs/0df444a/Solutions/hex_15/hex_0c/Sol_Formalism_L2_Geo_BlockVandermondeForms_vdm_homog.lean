-- Prove2me | solution 1 for Formalism.L2.Geo.BlockVandermondeForms.vdm_homog
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:30:17.733835+00:00
-- url     : https://prove2.me/submissions/712c92c3-b519-4d7b-a427-0abaee3a4831

import Definitions.hex_4b.hex_18.Def_Formalism_LocalToGlobal_LatticeGeometry_PluckerHadamard_FlagIntegralKillsPowerSums
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_62.hex_ef.Def_Formalism_LocalToGlobal_LatticeGeometry_PluckerHadamard_BlockVandermondeForms
import Theorems.hex_91.hex_3b.Thm_Formalism_L2_Geo_BlockVandermondeForms_pairs_eq
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MvPolynomial
open Formalism Formalism.L2 Formalism.L2.Geo
open BlockVandermondeForms
open Formalism.L2.Geo.BlockVandermondeForms
variable {Ψ : Type} [Fintype Ψ] {N : ℕ}
namespace Formalism.L2.Geo.BlockVandermondeForms
theorem _root_.solution (τ : Ψ) (S : Finset (Fin N)) : (blockVandermondePolynomial τ S).IsHomogeneous (S.card.choose 2) := by
  unfold blockVandermondePolynomial
  rw [← pairs_eq S]
  refine MvPolynomial.IsHomogeneous.prod _ _ _ fun a _ => ?_
  rw [Finset.card_eq_sum_ones]
  exact MvPolynomial.IsHomogeneous.prod _ _ _ fun b _ => (isHomogeneous_X ℝ _).sub (isHomogeneous_X ℝ _)
end Formalism.L2.Geo.BlockVandermondeForms
