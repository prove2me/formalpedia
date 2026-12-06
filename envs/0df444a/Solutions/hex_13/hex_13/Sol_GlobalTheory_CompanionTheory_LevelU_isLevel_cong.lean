-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LevelU.isLevel_cong
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:39:58.663503+00:00
-- url     : https://prove2.me/submissions/5bd45b69-73bb-4ffd-a1e6-caadc1b5a69d

import Mathlib
import Definitions.hex_e9.hex_3a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_SetupEig
import Definitions.hex_d6.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBallSubset
import Definitions.hex_32.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemOpenNhdOneOfIntegralEqOneOnFinset
import Definitions.hex_91.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceConjugationPropertiesCmField
import Definitions.hex_a9.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsContinuousRetractionOntoUnitaryLocalPoints
import Definitions.hex_e1.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitPlaceUnitaryLocalPointsEquivGL
import Definitions.hex_c8.hex_38.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FixedPlaceUnitaryLocalPointsEquivLocalUnitaryGro
import Definitions.hex_c0.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAdmissibleLocalComponentDefiniteUnitary
import Definitions.hex_ac.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSatakeParameterDefiniteUnitaryInertPlace
import Definitions.hex_58.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUnramifiedOfSphericalVectorDictionary
import Definitions.hex_75.hex_21.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelExistsBis
import Theorems.hex_30.hex_91.Thm_GlobalTheory_CompanionTheory_LevelU_congSub_le_KGL
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_9a.hex_ef.Thm_GlobalTheory_PrincCong_isOpen_congSub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Filter Topology
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT PositivityTheory.Rg.BcB.F.Eig
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LevelU
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
namespace GlobalTheory.CompanionTheory.LevelU
theorem _root_.solution (w : Pl E) (m : ℕ) : IsLevel (MonoidHom.id (UL n w)) (KL n w) (cong n w m) := by
  unfold GlobalTheory.BCT.IsLevel
  refine ⟨?_, ?_, fun k hk => hk⟩
  · rw [cong, Subgroup.coe_subgroupOf]
    exact (GlobalTheory.PrincCong.isOpen_congSub w n m).preimage continuous_subtype_val
  · intro k hk
    rw [cong, Subgroup.mem_subgroupOf] at hk
    rw [GlobalTheory.BCT.KL, Subgroup.mem_subgroupOf]
    exact congSub_le_KGL w m hk
end GlobalTheory.CompanionTheory.LevelU
