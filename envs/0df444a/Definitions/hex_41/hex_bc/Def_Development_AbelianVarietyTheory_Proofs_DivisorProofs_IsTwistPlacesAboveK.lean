-- Prove2me | Definitions.hex_41.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTwistPlacesAboveK
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTwistPlacesAboveK
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T13:39:51.384777+00:00
-- url     : https://prove2.me/theorems/41bc33bc-13a0-5772-93a2-765888024703
-- title:
--   Is Twist Places Above K
-- statement:
--   Definitions and structural lemmas for Is Twist Places Above K, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsTwistPlacesAboveK.lean

import Mathlib
import Definitions.hex_95.hex_62.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_OffSmall
import Definitions.hex_0e.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_NormComparisonConstants
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_be.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHalfOfBasePins
import Definitions.hex_6f.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostEtaTildeCharacterExists
import Definitions.hex_5c.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnramifiedCmTypeHeckeCharOnHost
import Definitions.hex_bc.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsInjectiveCharacterOfIsCyclic
import Definitions.hex_3f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletelySplitPrimeHostPlaceProperties
import Definitions.hex_2e.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitaryMuZeroCharactersOfSplitTypePrimesAl
import Definitions.hex_c3.hex_3e.Def_Development_AutomorphicArithmetic_WeightCongruences_ProdNegOneZpow
import Definitions.hex_2d.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostDeltaCharacterInertialOrderFifteenExists
import Definitions.hex_d6.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsUnitaryOfOrderDvd
import Definitions.hex_fa.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValPowClassNumber
import Definitions.hex_11.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqOneOfInfOfVal
import Definitions.hex_4b.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_PowClassNumberIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.BigOn.Inhab
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Host Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links GlobalTheory.Mem.Chr
open scoped Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
section One
variable {p : ℕ} (hp : p.Prime) (hs : SplitsC D.host.E p) {P : HeightOneSpectrum (𝓞 D.host.K)}
  (hP : ((p : ℕ) : 𝓞 D.host.K) ∈ P.asIdeal)
include hp hs hP
end One
end GlobalTheory.BigOn.Inhab
end


