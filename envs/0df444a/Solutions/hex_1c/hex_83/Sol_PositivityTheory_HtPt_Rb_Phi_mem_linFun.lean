-- Prove2me | solution 1 for PositivityTheory.HtPt.Rb.Phi_mem_linFun
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T23:44:44.232161+00:00
-- url     : https://prove2.me/submissions/d3f2403a-ed3d-44f2-b55d-c7bb045ab44e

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
import Theorems.hex_59.hex_d5.Thm_GlobalTheory_CompanionTheory_Ar_GR_FundGen_frob_pow_additive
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
theorem _root_.solution [Fact p.Prime] [CharP F p] (hinj : Function.Injective (algebraMap R C))
    (hσ : IsFund p σ) (l : Fin n × Fin f → R) : Phi C p f b σ l ∈ linFun R p N := by
  refine ⟨fun x => ⟨_, (Phi_apply l x).symm⟩, fun x y => ?_⟩
  rw [Phi_apply, Phi_apply, Phi_apply, ← map_sub, ← map_sub, mem_pInt_iff hinj,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Ideal.sum_mem _ fun j _ => ?_
  rw [← mul_sub, ← mul_sub, map_add, Finsupp.add_apply]
  exact Ideal.mul_mem_left _ _ (FundGen.frob_pow_additive p F σ hσ _ _ _)
end PositivityTheory.HtPt.Rb
