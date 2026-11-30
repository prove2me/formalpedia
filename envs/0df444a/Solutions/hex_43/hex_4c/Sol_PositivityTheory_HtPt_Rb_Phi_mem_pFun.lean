-- Prove2me | solution 1 for PositivityTheory.HtPt.Rb.Phi_mem_pFun
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T23:39:23.668188+00:00
-- url     : https://prove2.me/submissions/5eb928c9-87af-46d3-b407-24342b98e15e

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_8d.hex_a5.Def_ReciprocityTheory_DualLattices_EigenLengthProductStatementHolds
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_14.hex_25.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ComapFgOfValuationRing
import Definitions.hex_20.hex_f7.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RbProj
import Definitions.hex_68.hex_fd.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RbTriang
import Definitions.hex_b7.hex_b2.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RbAflat
import Theorems.hex_44.hex_a4.Thm_PositivityTheory_HtPt_Rb_Phi_apply
import Theorems.hex_d7.hex_46.Thm_PositivityTheory_HtPt_Rb_mem_pFun
import Theorems.hex_0b.hex_a6.Thm_PositivityTheory_HtPt_Rb_mem_pInt_iff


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
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Rb
variable {C : Type} [Field C] {R : Type} [CommRing R] [Algebra R C]
  {F : Type} [Field F] {N : Type} [AddCommGroup N] [Module F N]
variable {p f n : ℕ} {b : Module.Basis (Fin n) F N} {σ : MulChar F R}
namespace PositivityTheory.HtPt.Rb
theorem _root_.solution (hinj : Function.Injective (algebraMap R C)) (l : Fin n × Fin f → R)
    (hl : ∀ j, l j ∈ Ideal.span {(p : R)}) : Phi C p f b σ l ∈ pFun R p N := by
  rw [mem_pFun]
  intro x
  rw [Phi_apply, mem_pInt_iff hinj]
  exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_right _ _ (hl j)
end PositivityTheory.HtPt.Rb
