-- Prove2me | Definitions.hex_61.hex_a4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_ConjugatePreservesWeightFiltration
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_ConjugatePreservesWeightFiltration
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T13:02:25.614759+00:00
-- url     : https://prove2.me/theorems/61a4d96e-09ce-50aa-9b97-b64449992dae
-- title:
--   Conjugate Preserves Weight Filtration
-- statement:
--   Definitions and structural lemmas for Conjugate Preserves Weight Filtration, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/ConjugatePreservesWeightFiltration.lean

import Definitions.hex_fb.hex_0e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_IsCharZeroPt
import Definitions.hex_80.hex_ab.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_AdRepBaseLiftApply
import Definitions.hex_11.hex_58.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_DefCoc
import Definitions.hex_88.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_NormCob
import Definitions.hex_6e.hex_7f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_ZetaReducibleRepEqSubInvAndIsUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix IsLocalRing ReciprocityTheory.Gal UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.UnitaryThreeInertia
section SlopeTestRemainingChoices
variable {O : Type} [CommRing O]
def mf (X : Matrix (Fin 3) (Fin 3) (DualNumber O)) : Matrix (Fin 3) (Fin 3) O := fun a b => (X a b).fst
def ms (X : Matrix (Fin 3) (Fin 3) (DualNumber O)) : Matrix (Fin 3) (Fin 3) O := fun a b => (X a b).snd
end SlopeTestRemainingChoices


