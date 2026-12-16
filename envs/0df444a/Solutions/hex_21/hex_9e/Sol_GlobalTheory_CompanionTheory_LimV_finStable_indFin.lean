-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LimV.finStable_indFin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T15:26:47.654913+00:00
-- url     : https://prove2.me/submissions/c26a4911-3166-4c31-b965-34b2d4a9b5c4

import Definitions.hex_98.hex_ac.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_InfinitesimalCharacterGlue
import Definitions.hex_7c.hex_77.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinStable
import Definitions.hex_a4.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsRescaledConvergentSubsequenceStatement
import Definitions.hex_39.hex_56.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDimensionalPairTypedStatement
import Definitions.hex_5a.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairSpaceCarriesFlatStatement
import Definitions.hex_94.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlatAbsoluteCharacterStatement
import Definitions.hex_5b.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TendstoAbsoluteCharacterOneStatement
import Definitions.hex_ca.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CarriesTwistAbsoluteCharacterStatement
import Definitions.hex_a7.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CarriesTwistStatement
import Definitions.hex_83.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinStableTwistStatement
import Definitions.hex_65.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinStableInducedSpanStatement
import Definitions.hex_63.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDimensionalTypedDiscreteStatement
import Definitions.hex_57.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDimensionalTypedExtensionStatement
import Definitions.hex_e1.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDimensionalTypedNodeStatement
import Definitions.hex_29.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlatNodeFunctionStatement
import Definitions.hex_6c.hex_60.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CarriesInducedNodeStatement
import Definitions.hex_dc.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LimitVectorIdentity
import Theorems.hex_a7.hex_61.Thm_GlobalTheory_CompanionTheory_LimV_indFin_le
import Theorems.hex_f0.hex_a0.Thm_GlobalTheory_CompanionTheory_LimV_memInd2_of_indSpan
import Theorems.hex_08.hex_43.Thm_GlobalTheory_CompanionTheory_LimV_finVec_of_indFin
import Theorems.hex_48.hex_66.Thm_GlobalTheory_CompanionTheory_LimV_mem_indFin
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_09.hex_86.Thm_GlobalTheory_Doubling_HasIwasawa_fin
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_47.hex_a9.Thm_GlobalTheory_RowPar_LocWIndep_at
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_e2.hex_86.Thm_GlobalTheory_T_finStable_induced_span
import Theorems.hex_8d.hex_4e.Thm_PositivityTheory_Rg_Rs_InducedTensorMap_finVec_rt
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.InducedTensorMap
open PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.SpectralAccumulation
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LimV
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.CompanionTheory.LimV
theorem _root_.solution {r s : ℕ} (U₁ : Submodule ℂ (Sm E r)) (U₂ : Submodule ℂ (Sm E s)) :
    FinStable (indFin U₁ U₂) := by
  intro g φ hφ
  refine mem_indFin (memInd2_of_indSpan (GlobalTheory.T.finStable_induced_span U₁ U₂ g φ (indFin_le _ _ hφ))) ?_
  have h1 := finVec_rt (finVec_of_indFin hφ) 1 g
  have e : rt E (r + s) (cf (r + s) 1 g) φ = act (.fin g) φ := by
    refine Subtype.ext (funext fun x => ?_)
    rw [cf, show (Unitary.toUnits (1 : Kinf E (r + s))) = 1 from map_one _, map_one, one_mul]
    rfl
  rwa [e] at h1
end GlobalTheory.CompanionTheory.LimV
