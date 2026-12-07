-- Prove2me | solution 1 for GlobalTheory.LiftAdjointBlock.range_adjoint_le_eigSum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:18:37.11404+00:00
-- url     : https://prove2.me/submissions/27cd1090-27db-4629-8711-8eac17fe6019

import Mathlib
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_d5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRepApply
import Definitions.hex_33.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_CutTuples2
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_12.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormalFamilyOrthogonalDecomposition
import Definitions.hex_68.hex_92.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaLiftLevelsGoodPrimesProperties
import Definitions.hex_58.hex_42.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RealizationFamilyNormalOperatorsStatement
import Definitions.hex_a4.hex_37.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FamilySplitOperatorsEqLabelOperatorsModels
import Definitions.hex_1e.hex_60.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaLiftTransferHeckePolySplitPrimeStatement
import Definitions.hex_55.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SphericalOperatorsFormsOnRankSpaceNormalStatement
import Definitions.hex_a6.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClassPresExtMemExtBijIsom
import Definitions.hex_28.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RangeAdjointThetaLiftLeBlockEigenspaceSpan
import Theorems.hex_23.hex_2b.Thm_Formalism_L2_Col_LocOp_adjoint
import Theorems.hex_b8.hex_75.Thm_Formalism_L2_Col_mem_eigAt_of_forall_apply
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b5.hex_8a.Thm_GlobalTheory_normalFamily_orthogonal_decomposition


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Hk3 (Core Good IsSF SchurAll TwoSided FixAll EEc Wcc eH IsLab HoweUnram)
open GlobalTheory GlobalTheory.LiftAdjointBlock
open Formalism.L2.Col
variable {K V W I : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module ℂ W] {σ : K →+* ℂ}
namespace GlobalTheory.LiftAdjointBlock
theorem _root_.solution {X E J : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] (Θ : X →ₗ[ℂ] E) (opC : I → Module.End ℂ X)
    (opW : J → Module.End ℂ E) (hc : PairComm opW) (ha : ∀ a, ∃ a', opW a' = LinearMap.adjoint (opW a))
    (Q : (I → ℂ) → Prop) (hup : ∀ (x : J → ℂ) (w : E), (∀ a, opW a w = x a • w) →
      ∃ y, Q y ∧ ∀ b, opC b (LinearMap.adjoint Θ w) = y b • LinearMap.adjoint Θ w) :
    LinearMap.range (LinearMap.adjoint Θ) ≤ eigSum opC Q := by
  obtain ⟨he, htop, -⟩ := GlobalTheory.normalFamily_orthogonal_decomposition opW hc ha
  rw [LinearMap.range_eq_map, ← htop, Submodule.map_iSup]
  refine iSup_le fun x => ?_
  rintro _ ⟨w, hw, rfl⟩
  rw [he] at hw
  obtain ⟨y, hy, h⟩ := hup x w fun a => Module.End.mem_eigenspace_iff.1 ((Submodule.mem_iInf _).1 hw a)
  exact eigAt_le_eigSum hy (mem_eigAt_of_forall_apply h)
end GlobalTheory.LiftAdjointBlock
