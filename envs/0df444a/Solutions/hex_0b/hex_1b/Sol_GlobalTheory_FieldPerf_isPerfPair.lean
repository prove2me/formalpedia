-- Prove2me | solution 1 for GlobalTheory.FieldPerf.isPerfPair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T20:02:05.485434+00:00
-- url     : https://prove2.me/submissions/a4679753-9803-403d-b15c-1b548f305685

import Mathlib
import Definitions.hex_82.hex_27.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PtAlgSpOver
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_57.hex_6a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PoincareDeRhamDuality_77844eca5689d026
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_c3.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeDeRhamFreeHodgeSequenceBaseChangeStatement
import Definitions.hex_6d.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeFiltrationOrthogonalPerfectStatement
import Definitions.hex_48.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemHodgeFiltrationOfOrthogonalPerfectPairingStatement
import Definitions.hex_9b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPerfPairDualOfHalfDimKernelConditionsStatement
import Definitions.hex_b9.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeRhamPolarizationPerfectPairing
import Theorems.hex_60.hex_e2.Thm_GlobalTheory_FieldPerf_finrank_of_rankAtStalk
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_73.hex_bf.Thm_GlobalTheory_Published_AbelianDeRham_Free_prim
import Theorems.hex_32.hex_6e.Thm_GlobalTheory_T_abelianSchemeDeRham_free_hodgeSequence_baseChange
import Theorems.hex_1a.hex_eb.Thm_GlobalTheory_T_hodge_filtration_orthogonal_perfect
import Theorems.hex_e3.hex_70.Thm_GlobalTheory_T_isPerfPair_dual_of_half_dim_kernel_conditions
import Theorems.hex_92.hex_62.Thm_GlobalTheory_T_mem_hodgeFiltration_of_orthogonal_perfectPairing
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap epsR IsTangent IsGrpPullback)
open ReciprocityTheory.ChartRestriction.G.Semi (IsAbelianScheme LB)
open GlobalTheory GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.PDiv GlobalTheory.PtExt
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.FieldPerf
namespace GlobalTheory.FieldPerf
theorem _root_.solution : GlobalTheory.Published.AbelianHodgeDeRham → ∀ (k : Type) [Field k] (A B : Over (Sp k)) [GrpObj A] [GrpObj B] (g : ℕ), IsAbelianScheme A → IsAbelianScheme B → SmoothOfRelativeDimension g A.hom → SmoothOfRelativeDimension g B.hom → ∀ P : LB (A ⊗ B).left, AbDual.IsPerfect A B P → ∀ φ : HdR A →ₗ[k] HdR B →ₗ[k] k, AbDual.IsCorrForm (dp0 k) (𝟙 _) A B P φ → φ.IsPerfPair := by
  intro H k _ A B _ _ g hA hB gA gB P hP φ hφ
  obtain ⟨HF, HH, -⟩ := GlobalTheory.T.abelianSchemeDeRham_free_hodgeSequence_baseChange H
  obtain ⟨fA, -, rA⟩ := GlobalTheory.Published.AbelianDeRham.Free.prim HF hA gA
  obtain ⟨fB, -, rB⟩ := GlobalTheory.Published.AbelianDeRham.Free.prim HF hB gB
  obtain ⟨-, -, fFA, -, rFA⟩ := HH k A g hA gA
  obtain ⟨-, -, fFB, -, rFB⟩ := HH k B g hB gB
  exact GlobalTheory.T.isPerfPair_dual_of_half_dim_kernel_conditions k (primDR A) (primDR B) (PrimitiveSubmodule A) (PrimitiveSubmodule B) g
    (finrank_of_rankAtStalk rA) (finrank_of_rankAtStalk rB)
    (finrank_of_rankAtStalk rFA) (finrank_of_rankAtStalk rFB) φ
    (GlobalTheory.T.hodge_filtration_orthogonal_perfect H k A B g hA hB gA gB P hP φ hφ)
    (GlobalTheory.T.mem_hodgeFiltration_of_orthogonal_perfectPairing H k A B g hA hB gA gB P hP φ hφ)
end GlobalTheory.FieldPerf
