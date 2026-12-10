-- Prove2me | Definitions.hex_a8.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSupportingFormGapOffSmoothCone
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSupportingFormGapOffSmoothCone
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-10T17:24:31.64051+00:00
-- url     : https://prove2.me/theorems/a81792be-b397-5a2d-960b-630f6ada1104
-- title:
--   Exists Supporting Form Gap Off Smooth Cone
-- statement:
--   Definitions and structural lemmas for Exists Supporting Form Gap Off Smooth Cone, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSupportingFormGapOffSmoothCone.lean

import Mathlib
import Definitions.hex_25.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrdGeOfForall
import Definitions.hex_5b.hex_d7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__SiegelToroidalIntegral_e42d91fa8fb07a06
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_28.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmoothConeInteriorDefiniteBalancedForm
import Definitions.hex_ff.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothConeFaceOfInteriorCommonPoint
import Definitions.hex_e4.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonnegSumSmulIntBilinFormToRealMemPsdCone
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.Poinc
namespace GlobalTheory.Poinc.Gap
section Bound
variable {X : Type} [AddCommGroup X] {m : ℕ} {a : Fin m → X}
end Bound
section Fan
variable {O : Type} [CommRing O] {bar : O → O} {φ : InvFun O} {X : Type} [AddCommGroup X] [Module O X]
  [Module.Finite O X]
end Fan
end GlobalTheory.Poinc.Gap


