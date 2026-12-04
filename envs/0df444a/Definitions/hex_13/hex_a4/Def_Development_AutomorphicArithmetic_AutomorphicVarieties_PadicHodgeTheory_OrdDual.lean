-- Prove2me | Definitions.hex_13.hex_a4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_OrdDual
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_OrdDual
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T06:10:38.398577+00:00
-- url     : https://prove2.me/theorems/13a46bfa-13c9-534a-bfa2-249d68f74ce3
-- title:
--   Ord Dual
-- statement:
--   Definitions and structural lemmas for Ord Dual, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/OrdDual.lean

import Definitions.hex_ae.hex_42.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_OrdinaryDeformation
import Definitions.hex_34.hex_d0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_DualCr
import Definitions.hex_38.hex_4d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_DimZ1fCrystallineDeformation
import Definitions.hex_11.hex_58.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_DefCoc
import Definitions.hex_81.hex_9b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_DefCob
import Definitions.hex_80.hex_ab.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_AdRepBaseLiftApply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal Module UpperTheory.V.Loc UpperTheory.V.U3 UpperTheory.V.Alg IsLocalRing Topology TrivSqZeroExt
namespace UpperTheory.V.Loc.OrdinaryDeformation
section Alg
variable {G R S : Type} [Group G] [CommRing R] [CommRing S] {m : ℕ}
abbrev pr (R : Type) [CommRing R] : DualNumber R →+* R := (fstHom R R R : DualNumber R →+* R)
abbrev inc (R : Type) [CommRing R] : R →+* DualNumber R := algebraMap R (DualNumber R)
def ep (Y : Matrix (Fin m) (Fin m) R) : Matrix (Fin m) (Fin m) (DualNumber R) := Y.map inr
end Alg
end UpperTheory.V.Loc.OrdinaryDeformation


