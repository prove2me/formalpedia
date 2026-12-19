-- Prove2me | Definitions.hex_c8.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualSelmerClassesUnboundedOrder
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualSelmerClassesUnboundedOrder
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-18T18:21:44.13272+00:00
-- url     : https://prove2.me/theorems/c87297ba-a97f-59d8-867e-0c58f890f52d
-- title:
--   Exists Dual Selmer Classes Unbounded Order
-- statement:
--   Definitions and structural lemmas for Exists Dual Selmer Classes Unbounded Order, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsDualSelmerClassesUnboundedOrder.lean

import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_59.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SelNZero
import Definitions.hex_63.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisCocycleIntegralAfterScalingStatement
import Definitions.hex_25.hex_71.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonzeroClassBoundedTorsionStatement
import Definitions.hex_32.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CocycleVanishesOnKerToGSOfInertiaCoboundaryStatement
import Definitions.hex_76.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NotCongruentZeroIntCastMulPrimePowStatement
import Definitions.hex_7a.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CardDualCocyclesModPrimePowUnramifiedOutsideSBouStatement
import Definitions.hex_36.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CardPrimePowTorsionSelmerClassesModPrimePowBoundStatement
import Definitions.hex_c3.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GreenbergWilesDualSelmerLowerBoundModPrimePowStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
namespace GlobalTheory.Ord2.GwCount
end GlobalTheory.Ord2.GwCount


