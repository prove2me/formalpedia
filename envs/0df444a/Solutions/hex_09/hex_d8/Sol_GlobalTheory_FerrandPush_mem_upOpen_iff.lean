-- Prove2me | solution 1 for GlobalTheory.FerrandPush.mem_upOpen_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T13:45:39.466748+00:00
-- url     : https://prove2.me/submissions/d4697f94-a212-4639-a8a3-0409181bfba2

import Mathlib
import Definitions.hex_ae.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsSchemeOfThickenings
import Definitions.hex_f3.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PreimageUpOpen
import Definitions.hex_00.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGlueToLocallyDirectedColimitOfBasisStatement
import Definitions.hex_45.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedImmersionSurjectivePreimageStatement
import Definitions.hex_9c.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyDirectedOfBasisStatement
import Definitions.hex_7d.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenImmersionSpecMapOfThickeningStatement
import Definitions.hex_10.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackConeFstSndRingNilpotentStatement
import Definitions.hex_3b.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResSurjectiveNilpotentKerStatement
import Definitions.hex_85.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGoodMemStatement
import Definitions.hex_e6.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FerrandPushoutGoodBasicOpenStatement
import Definitions.hex_ea.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocalizationAwayFibStatement
import Definitions.hex_85.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppEqOfFactorStatement
import Definitions.hex_2b.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPushoutData

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
noncomputable section
open GlobalTheory GlobalTheory.FerrandPush
namespace GlobalTheory.FerrandPush
theorem _root_.solution {Y₀ Y₁ : Scheme.{0}} (i : Y₀ ⟶ Y₁) [IsClosedImmersion i] [Surjective i]
    (U : Y₀.Opens) (x : Y₀) : i x ∈ upOpen i U ↔ x ∈ U :=
  SetLike.ext_iff.mp (preimage_upOpen i U) x
end GlobalTheory.FerrandPush
