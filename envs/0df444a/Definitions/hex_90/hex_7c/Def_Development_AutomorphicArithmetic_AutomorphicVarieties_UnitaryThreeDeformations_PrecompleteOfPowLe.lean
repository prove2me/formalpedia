-- Prove2me | Definitions.hex_90.hex_7c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_PrecompleteOfPowLe
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_PrecompleteOfPowLe
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-02T20:28:57.498525+00:00
-- url     : https://prove2.me/theorems/907c5e7f-d6a8-588d-9dec-9216506a5fe9
-- title:
--   Precomplete Of Pow Le
-- statement:
--   Definitions and structural lemmas for Precomplete Of Pow Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/PrecompleteOfPowLe.lean

import Definitions.hex_fb.hex_0e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_IsCharZeroPt
import Definitions.hex_36.hex_9e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_CondConj
import Definitions.hex_21.hex_6f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_MapDiagonalRepMatrixEq
import Definitions.hex_0a.hex_83.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_EntInMulRight
import Definitions.hex_81.hex_9b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_DefCob
import Definitions.hex_80.hex_ab.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_AdRepBaseLiftApply
import Definitions.hex_91.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueAlgEquivOfCompatibleQuotient
import Definitions.hex_bb.hex_53.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_PrecompleteOfPowLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix IsLocalRing ReciprocityTheory.Gal UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.UnitaryThreeInertia
namespace UpperTheory.V.UnitaryThreeInertia.MP
section Tsz
variable {O M : Type} [CommRing O] [AddCommGroup M] [Module O M] [Module Oᵐᵒᵖ M] [IsCentralScalar O M]
end Tsz
section PS
variable {O A σ : Type} [CommRing O] [CommRing A] [Algebra O A] [Fintype σ]
end PS
section Point
def Tm (C : Type) [CommRing C] : Matrix (Fin 3) (Fin 3) C := !![0, 0, 0; 1, 0, 0; 0, -1, 0]
variable {O : Type} [CommRing O] [IsLocalRing O] {G Γ ι : Type} [Group G] [Group Γ] (F : Frame O G Γ ι)
  (C : Type) [CommRing C] [Algebra O C]
end Point
end UpperTheory.V.UnitaryThreeInertia.MP


