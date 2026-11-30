-- Prove2me | Definitions.hex_c7.hex_f8.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecFunctA
-- name    : ReciprocityTheory_ClassFieldTheory_LocalClassField_RecFunctA
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T16:15:58.493988+00:00
-- url     : https://prove2.me/theorems/c7f8b1c5-b810-55f0-af21-f531ae97fe78
-- title:
--   Rec Funct A
-- statement:
--   Definitions and structural lemmas for Rec Funct A, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/RecFunctA.lean

import Mathlib
import Definitions.hex_dc.hex_0e.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPairDefs
import Definitions.hex_65.hex_06.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPair
import Definitions.hex_81.hex_ee.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_NormOpen
import Definitions.hex_3e.hex_fe.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPairA
import Definitions.hex_90.hex_d7.Def_ReciprocityTheory_GroupCohomology_CupCor
import Definitions.hex_2d.hex_30.Def_ReciprocityTheory_GroupCohomology_ContractNthCastAddCastSucc
import Definitions.hex_c8.hex_76.Def_ReciprocityTheory_GroupCohomology_ResNormalHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace ReciprocityTheory.DiscreteGroups.LocalClassField
open _root_.Neutral.B1 ReciprocityTheory.Coh Function
variable (p : ℕ) [Fact p.Prime] (K L : IntermediateField ℚ_[p] (PadicAlgCl p))
variable {p K L}
section general
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
noncomputable def smulBil (R V : Type) [CommRing R] [AddCommGroup V] [Module R V] : V →ₗ[R] R →ₗ[R] V :=
  (LinearMap.lsmul R V).flip
noncomputable def smulPairing (M : TRep ℤ G) [DiscreteTopology M.V] : Pairing M (trivRep G ℤ) M where
  β := @smulBil ℤ M.V _ _ M.mod
  cont := continuous_of_discreteTopology
  equiv g m n := (@LinearMap.map_smul ℤ M.V M.V _ _ _ M.mod M.mod (M.rho g) (show ℤ from n) m).symm
end general
end ReciprocityTheory.DiscreteGroups.LocalClassField


