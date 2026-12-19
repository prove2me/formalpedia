-- Prove2me | Definitions.hex_b1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPolynomialPrimitiveRootOfCyclotomicInertia
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPolynomialPrimitiveRootOfCyclotomicInertia
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-18T18:05:21.799686+00:00
-- url     : https://prove2.me/theorems/b156d9a8-5f9d-5b35-945a-0099dac0be6c
-- title:
--   Exists Polynomial Primitive Root Of Cyclotomic Inertia
-- statement:
--   Definitions and structural lemmas for Exists Polynomial Primitive Root Of Cyclotomic Inertia, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsPolynomialPrimitiveRootOfCyclotomicInertia.lean

import Mathlib
import Definitions.hex_d6.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotZeroChi
import Definitions.hex_36.hex_4f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ZetaSysUOfHalves
import Definitions.hex_cd.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPolyInRootOfInertiaCyclotomicFixedStatement
import Definitions.hex_60.hex_03.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InertiaFixedValuationEqZpowPrimeValuationStatement
import Definitions.hex_60.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationPrimitiveRootSubOnePowTotientStatement
import Definitions.hex_b0.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntegralPolyOfPrimitiveRootTotallyRamifiedStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ PowerSeries
namespace GlobalTheory.CycIne
end GlobalTheory.CycIne


