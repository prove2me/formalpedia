-- Prove2me | solution 1 for PositivityTheory.HtPt.Ri.wsum_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T09:36:42.200034+00:00
-- url     : https://prove2.me/submissions/6e42df32-335f-448c-b1dc-061c09182b5d

import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_c2.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_CharacterIdealPrincipalEigen
import Definitions.hex_70.hex_99.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TeichmullerCharacterOrderGenerates
import Definitions.hex_3f.hex_a8.Def_ReciprocityTheory_DualLattices_VIntCastLtOneOfDvd
import Definitions.hex_0f.hex_b9.Def_ReciprocityTheory_DualLattices_PowMemCarrier
import Definitions.hex_63.hex_73.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RiRank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open scoped Matrix
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ri
variable {C : Type} [Field C] {R : Type} [CommRing R] [Algebra R C] {v : Valuation C NNReal}
  {F : Type} [Field F] [Fintype F] [DecidableEq F]
omit [DecidableEq F]
namespace PositivityTheory.HtPt.Ri
theorem _root_.solution (χ : MulChar F R) (g : F → C) (h0 : wsum χ g 0 = 0) (x : F) :
    wsum χ g x = algebraMap R C (χ x) * wsum χ g 1 := by
  by_cases hx : x = 0
  · subst hx
    simp [MulChar.map_nonunit χ not_isUnit_zero, h0]
  · unfold wsum
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulRight₀ x hx) _ _ (fun a => ?_)
    have hu : χ x * χ⁻¹ x = 1 := by
      rw [MulChar.inv_apply', ← map_mul, mul_inv_cancel₀ hx, map_one]
    simp only [Equiv.mulRight₀_apply]
    rw [map_mul χ⁻¹, map_mul (algebraMap R C) (χ⁻¹ a)]
    calc algebraMap R C (χ⁻¹ a) * g (a * x)
        = algebraMap R C (χ x * χ⁻¹ x) * (algebraMap R C (χ⁻¹ a) * g (a * x)) := by
          rw [hu, map_one, one_mul]
      _ = _ := by rw [map_mul]; ring
end PositivityTheory.HtPt.Ri
