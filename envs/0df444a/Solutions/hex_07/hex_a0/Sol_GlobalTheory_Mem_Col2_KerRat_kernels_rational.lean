-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.KerRat.kernels_rational
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-07T18:32:04.222349+00:00
-- url     : https://prove2.me/submissions/c416adba-4a35-48ac-bfc6-39e68c67abf5

import Mathlib
import Definitions.hex_a8.hex_04.Def_Formalism_LocalToGlobal_KernelLattices_ColInst
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_a6.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_JetsInIffStepField
import Definitions.hex_2f.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KernelAtPointPenultimateStepFirstCoupledKernel
import Definitions.hex_bc.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_YsAtFiniteNonempty
import Definitions.hex_b2.hex_14.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevQFiniteIndexAndRoot
import Definitions.hex_94.hex_84.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_XiEntryInvariant
import Definitions.hex_1e.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FirstCoupledKernelEquivariantCosets
import Definitions.hex_a3.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_KAtTopEquiv
import Definitions.hex_2e.hex_11.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_KmapOfOkOfVecP
import Definitions.hex_39.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ChThOkOfColIn
import Definitions.hex_fc.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KernelsOverOfFamily
import Theorems.hex_4d.hex_84.Thm_GlobalTheory_Mem_Col2_KerRat_kernelsOver_of_thHyp
import Theorems.hex_b7.hex_bc.Thm_GlobalTheory_Mem_Col2_KerRat_kernelsOver_of_family
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_48.hex_e5.Thm_Formalism_L2_Th1_F_LegendreModelEllipticTorsion_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms Formalism.L2.Ker GlobalTheory.Mem.Col2 GlobalTheory.TopStep GlobalTheory.GO
open GlobalTheory.LvT.Built (kAt)
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.KerRat
open GlobalTheory.Mem GlobalTheory.Mem.Chr Formalism.MainNotions
attribute [local instance] GlobalTheory.Mem.Col2.starE
variable {B : GlobalTheory.Mem.Base} {X : PreX B.toPre} (I : TC B X)
variable {I}
variable (I) (l : I.Laws)
variable (Z : TC.Later B (I.cols l))
namespace GlobalTheory.Mem.Col2.KerRat
theorem _root_.solution (h : I.Ok) (hJ : I.JetsIn) (hT : (∀ u a, ThHypAt I l Z u a) ∨ FamilyLaws I l Z) :
    (∀ u a, KernelsOver I l h u a) ∧
      (∀ u, (∀ i, i < (I.rec7 l Z).R.m → ((I.rec7 l Z).fm u).KRat i) ∧ ((I.rec7 l Z).fm u).PRat) ∧
      ∀ (l0 : I.Law0 l) u μ, (∀ i, i < (I.rec7 l Z).R.m → ((I.tw l l0 Z).fm u μ).KRat i) ∧ ((I.tw l l0 Z).fm u μ).PRat := by
  have key : ∀ u a, KernelsOver I l h u a := fun u a =>
    hT.elim (fun hT => kernelsOver_of_thHyp I l Z h hJ u a (hT u a)) fun hT => kernelsOver_of_family I l Z h hJ hT u a
  exact ⟨key, fun u => ⟨(key u I.mu0).krat, (key u I.mu0).prat⟩, fun _ u μ => ⟨(key u μ).krat, (key u μ).prat⟩⟩
end GlobalTheory.Mem.Col2.KerRat
