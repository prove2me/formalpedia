-- Prove2me | Definitions.hex_3c.hex_80.Def_Formalism_SharpRestriction_LevelLetterCocycles_VKEqOfFrac
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_VKEqOfFrac
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T18:37:54.535507+00:00
-- url     : https://prove2.me/theorems/3c80a13e-cd73-5923-b579-dc63188b7857
-- title:
--   VKEq Of Frac
-- statement:
--   Definitions and structural lemmas for VKEq Of Frac, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/VKEqOfFrac.lean

import Definitions.hex_22.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_CommutingEndomorphismPreservesInvariants
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.TwOe
open Formalism.MainNotions.BlochKatoReduction.Gen
variable {R R' : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R'] [Algebra R R']
abbrev fracMap (hinj : Function.Injective (algebraMap R R')) : FractionRing R →+* FractionRing R' :=
  IsFractionRing.map (j := algebraMap R R') hinj
end Formalism.MainNotions.TwOe
end


