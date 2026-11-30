-- Prove2me | solution 1 for GlobalTheory.SSRank.ss_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T06:59:44.583293+00:00
-- url     : https://prove2.me/submissions/68aef8db-ef2f-4601-a28e-752139fb13ae

import Mathlib
import Definitions.hex_0f.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeCharEqOfLAdicRealisation
import Definitions.hex_5c.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AbsIrreducibleConstituentRanksUniqueOfCharpoly

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SSRank
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions Formalism.MainNotions.N Polynomial
attribute [instance] FRep.acg FRep.mod FRep.fd
variable {K : Type} [Field K] {Γ : Type} [Group Γ]
namespace GlobalTheory.SSRank
theorem _root_.solution {R M N : Type} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [IsSemisimpleModule R M] [IsSemisimpleModule R N] : IsSemisimpleModule R (M × N) := by
  have h : IsSemisimpleModule R ↥(LinearMap.range (LinearMap.inl R M N) ⊔
      LinearMap.range (LinearMap.inr R M N)) :=
    IsSemisimpleModule.sup (IsSemisimpleModule.range _) (IsSemisimpleModule.range _)
  rw [LinearMap.sup_range_inl_inr] at h
  exact IsSemisimpleModule.congr (Submodule.topEquiv (R := R) (M := M × N)).symm
end GlobalTheory.SSRank
