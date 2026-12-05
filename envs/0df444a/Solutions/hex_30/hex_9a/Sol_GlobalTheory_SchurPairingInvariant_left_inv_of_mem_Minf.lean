-- Prove2me | solution 1 for GlobalTheory.SchurPairingInvariant.left_inv_of_mem_Minf
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:28:51.852484+00:00
-- url     : https://prove2.me/submissions/3dee52c6-bb2f-4c99-a6c4-43dd0bcd6c8e

import Mathlib
import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
import Definitions.hex_c9.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainIntegralMulRight
import Definitions.hex_9c.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMulRightInvariantHaarAdelicUnitaryGroupHermiti
import Definitions.hex_38.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_PeterssonHilbertSpace
import Definitions.hex_97.hex_93.Def_Formalism_LocalToGlobal_IndefiniteReal_ConjSubConjSub
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_CoeSelfDualLatticeInFrameCoordinatesEq
import Definitions.hex_7f.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SchurPairingInvariantUnderStandardGroup
import Theorems.hex_ed.hex_56.Thm_Formalism_IndefR_PeterssonHilbertSpace_mult_cont_left
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3
noncomputable section
open GlobalTheory GlobalTheory.SchurPairingInvariant
theorem solution {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar} {θ : InfFam D} {M : DSModel V S} {n : ℕ}
    {P : principalLevelFrame.RowPsi V n} {x : MMap M} (hx : x ∈ principalLevelFrame.Minf θ P M) (v : M.Vec) :
    ∀ γ ∈ GQ V, ∀ g, x v (γ * g) = x v g := by
  unfold principalLevelFrame.Minf at hx
  refine Submodule.iSup_induction _ (motive := fun z : MMap M => ∀ γ ∈ GQ V, ∀ g, z v (γ * g) = z v g) hx ?_ ?_ ?_
  · intro N z hz
    exact (PeterssonHilbertSpace.mult_cont_left M θ _ _ hz v).2
  · intro γ _ g
    rfl
  · intro z w hz hw γ hγ g
    simp only [MultilinearMap.add_apply, Pi.add_apply, hz γ hγ g, hw γ hγ g]
