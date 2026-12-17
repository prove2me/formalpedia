-- Prove2me | Definitions.hex_e0.hex_54.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_FiniteEtaleModels_LiftOfEq
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_FiniteEtaleModels_LiftOfEq
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T11:48:11.084484+00:00
-- url     : https://prove2.me/theorems/e0543b68-a794-59bd-bc03-159bf5682055
-- title:
--   Lift Of Eq
-- statement:
--   Definitions and structural lemmas for Lift Of Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/FiniteEtaleModels/LiftOfEq.lean

import Definitions.hex_38.hex_2e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_FiniteEtaleModels_LiftUnit
import Definitions.hex_fd.hex_96.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_FiniteEtaleModels_MOne
import Definitions.hex_3e.hex_4b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_FiniteEtaleModels_IdemCore
import Definitions.hex_ad.hex_dc.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_FiniteEtaleModels_OLiftUnit
import Definitions.hex_97.hex_ed.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_FiniteEtaleModels_Bezout
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField
open GlobalTheory.UPel.HT GlobalTheory.UPel.HT.EtLev
namespace UpperTheory.Gal.FiniteEtaleModels.O
section Core
variable {A M : Type} [CommRing A] [AddCommGroup M] [Module A M]
variable (bar : A ≃+* A) (EF : LinearMap.BilinForm ℤ M)
end Core
end UpperTheory.Gal.FiniteEtaleModels.O


