-- Prove2me | Definitions.hex_f7.hex_1a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_PtInSmul
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_PtInSmul
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T14:07:00.356174+00:00
-- url     : https://prove2.me/theorems/f71a63f6-0249-5448-81ab-507a919136a2
-- title:
--   Pt In Smul
-- statement:
--   Definitions and structural lemmas for Pt In Smul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/SymplecticGSp4/PtInSmul.lean

import Definitions.hex_6e.hex_a2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_LocDefs
import Definitions.hex_22.hex_fa.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_OnCompMap
import Definitions.hex_66.hex_c5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_EiiUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing UpperTheory.V UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement
namespace UpperTheory.V.GradeZeroInterpolatingElement
section Gen
variable {R K H : Type} [CommRing R] [CommRing K] [Group H] (f : R →+* K)
end Gen
end UpperTheory.V.GradeZeroInterpolatingElement


