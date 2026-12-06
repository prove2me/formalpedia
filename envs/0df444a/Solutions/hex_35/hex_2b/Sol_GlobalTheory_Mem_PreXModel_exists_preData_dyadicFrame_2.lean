-- Prove2me | solution 2 for GlobalTheory.Mem.PreXModel.exists_preData_dyadicFrame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:52:08.471486+00:00
-- url     : https://prove2.me/submissions/9befbbe3-9f8b-4fad-bd00-f0cecdb2ae39

import Mathlib
import Definitions.hex_c4.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SpreadLe
import Definitions.hex_7d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostCmData
import Definitions.hex_83.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHcParamCodeWord
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RelevelCoprimeOfModOne
import Definitions.hex_f9.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NcardPrimesOverOfStabilizer
import Definitions.hex_38.hex_66.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsModulusBbDisjoint
import Definitions.hex_b1.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AuxiliaryFrameNormalizedSpaces
import Definitions.hex_08.hex_41.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleRanksRankComplement
import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_3c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormNonnegOfImagQuadratic
import Definitions.hex_00.hex_6c.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_ExistsHost
import Definitions.hex_ff.hex_cd.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_MuParallel
import Definitions.hex_4b.hex_03.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsPreDataDyadicFrame
import Theorems.hex_7b.hex_51.Thm_GlobalTheory_Mem_PreXModel_exists_preX_all_ranks
import Theorems.hex_c5.hex_48.Thm_UpperTheory_Host_nonempty_host_over_cyclic_two_power


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.PreXModel
open Formalism.BasicNotions NumberField IsDedekindDomain
namespace GlobalTheory.Mem.PreXModel
theorem _root_.solution (R : Ranks) (hφ : R.toFrame = Formalism.HC.cyclicFrame R.e) (he : 2 ≤ R.e) :
    ∃ B : Pre, B.R = R ∧ Nontrivial B.Word ∧ Nonempty (PreX B) :=
  exists_preX_all_ranks R (UpperTheory.Host.nonempty_host_over_cyclic_two_power R hφ he)
end GlobalTheory.Mem.PreXModel
