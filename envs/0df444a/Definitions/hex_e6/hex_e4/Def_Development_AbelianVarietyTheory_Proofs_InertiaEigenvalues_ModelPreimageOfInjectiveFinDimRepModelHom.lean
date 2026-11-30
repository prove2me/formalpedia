-- Prove2me | Definitions.hex_e6.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ModelPreimageOfInjectiveFinDimRepModelHom
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ModelPreimageOfInjectiveFinDimRepModelHom
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T11:19:48.757738+00:00
-- url     : https://prove2.me/theorems/e6e4b00b-a939-5ecb-b137-05ef74a9efba
-- title:
--   Model Preimage Of Injective Fin Dim Rep Model Hom
-- statement:
--   Definitions and structural lemmas for Model Preimage Of Injective Fin Dim Rep Model Hom, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ModelPreimageOfInjectiveFinDimRepModelHom.lean

import Mathlib
import Definitions.hex_d6.hex_78.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistedModelAdmissibleCocycles
import Definitions.hex_d9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_OnePlusPowerAssembly
import Definitions.hex_2c.hex_42.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MapExactMiddleStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models
open scoped LaurentSeries PowerSeries
namespace GlobalTheory.Models.SubModel
variable {k G : Type} [Field k] [Group G]
end GlobalTheory.Models.SubModel


