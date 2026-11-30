-- Prove2me | Definitions.hex_87.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyHostHeckeCharacterFrame
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyHostHeckeCharacterFrame
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T14:30:17.646393+00:00
-- url     : https://prove2.me/theorems/87c74764-431c-55d4-9e77-bfa827b30eed
-- title:
--   Nonempty Host Hecke Character Frame
-- statement:
--   Definitions and structural lemmas for Nonempty Host Hecke Character Frame, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NonemptyHostHeckeCharacterFrame.lean

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_18.hex_18.Def_Formalism_LocalToGlobal_Divisibility_Tuples
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
import Definitions.hex_c3.hex_3e.Def_Development_AutomorphicArithmetic_WeightCongruences_ProdNegOneZpow
import Definitions.hex_ff.hex_32.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnramifiedCmTypeHeckeCharOnHostStatement
import Definitions.hex_c4.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostDeltaCharacterInertialOrderFifteenExistsStatement
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostEtaTildeCharacterExistsStatement
import Definitions.hex_13.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitaryMuZeroCharactersOfSplitTypePrimesAlStatement
import Definitions.hex_bc.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsInjectiveCharacterOfIsCyclic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.Mem.Chr Classical
namespace GlobalTheory
end GlobalTheory


