-- Prove2me | solution 1 for PositivityTheory.HtPt.Ri.sum_inv_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T00:17:27.989369+00:00
-- url     : https://prove2.me/submissions/6623d0ac-8229-4c29-b699-d52492fab496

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
namespace PositivityTheory.HtPt.Ri
theorem _root_.solution (χ : MulChar F R) :
    ∑ a : F, algebraMap R C (χ⁻¹ a) * algebraMap R C (χ a) = (Fintype.card F : C) - 1 := by
  have key : ∀ a : F, algebraMap R C (χ⁻¹ a) * algebraMap R C (χ a) = 1 - if a = 0 then 1 else 0 := by
    intro a
    split_ifs with h
    · subst h
      simp [MulChar.map_nonunit χ not_isUnit_zero]
    · rw [← map_mul, MulChar.inv_apply', ← map_mul, inv_mul_cancel₀ h, map_one, map_one, sub_zero]
  simp_rw [key]
  simp [Finset.sum_sub_distrib]
end PositivityTheory.HtPt.Ri
