-- Prove2me | Definitions.hex_c2.hex_e9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_SpLiftP
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_SpLiftP
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T08:10:26.13104+00:00
-- url     : https://prove2.me/theorems/c2e9a154-204b-5213-9ccc-6bead4737ef9
-- title:
--   Sp Lift P
-- statement:
--   Definitions and structural lemmas for Sp Lift P, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/SpLiftP.lean

import Definitions.hex_bc.hex_12.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IsFirstOrderDeformationOfRZero
import Definitions.hex_f8.hex_a2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_LMemMax
import Definitions.hex_94.hex_88.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_CommOfIntegral
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module UpperTheory.V.Loc UpperTheory.V.Alg UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.HV UpperTheory.V.Base IsLocalRing
namespace UpperTheory.V.Loc.RankFourLocalLifting
open IsNilpotent
section Exp
variable {B B' H : Type} [CommRing B] [Algebra ℚ B] [CommRing B'] [Algebra ℚ B']
variable [TopologicalSpace H] [TopologicalSpace B] [IsTopologicalRing B] [TopologicalSpace B'] [IsTopologicalRing B']
end Exp
section Mat
variable {R R' E : Type} [CommRing R] [CommRing R'] [Field E]
variable [Algebra E R] (π : R →ₐ[E] E) (hπ : ∀ a, π a = 0 → IsNilpotent a)
end Mat
end UpperTheory.V.Loc.RankFourLocalLifting


