-- Prove2me | solution 1 for PositivityTheory.HtPt.Rc.gens_of_len
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:44:19.928962+00:00
-- url     : https://prove2.me/submissions/82282ba5-cbe8-493d-bda8-f7b7378538c2

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_d4.hex_09.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RcProj
import Definitions.hex_bb.hex_08.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HasLenOfEquiv
import Definitions.hex_8d.hex_a5.Def_ReciprocityTheory_DualLattices_EigenLengthProductStatementHolds
import Definitions.hex_70.hex_99.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TeichmullerCharacterOrderGenerates
import Definitions.hex_6e.hex_8b.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ProdIccFin
import Theorems.hex_40.hex_64.Thm_ReciprocityTheory_PGsh_Up_eq_sum_single
import Theorems.hex_7b.hex_c2.Thm_ReciprocityTheory_PGsh_Up_single_smul_self


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Rc
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open scoped Matrix
open ReciprocityTheory.PGsh.L2.SecondCohomologyLattice
variable {C : Type} [Field C] {R : Type} [CommRing R] [Algebra R C] {v : Valuation C NNReal}
namespace PositivityTheory.HtPt.Rc
theorem _root_.solution {M : Type} [AddCommGroup M] [Module R M] {m : ℕ} {c : Fin m → R}
    (e : M ≃ₗ[R] ((i : Fin m) → R ⧸ Ideal.span {c i})) :
    ∃ y : Fin m → M, (∀ i, c i • y i = 0) ∧ ∀ x, ∃ r : Fin m → R, x = ∑ i, r i • y i := by
  refine ⟨fun i => e.symm (Pi.single i 1), fun i => ?_, fun x => ⟨fun i => Quotient.out (e x i), ?_⟩⟩
  · rw [← map_smul, single_smul_self, map_zero]
  · apply e.injective
    simp only [map_sum, map_smul, LinearEquiv.apply_symm_apply]
    exact eq_sum_single c (e x)
end PositivityTheory.HtPt.Rc
