-- Prove2me | Definitions.hex_5a.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CharpolyReductionGoodPrime
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_CharpolyReductionGoodPrime
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T14:01:20.866293+00:00
-- url     : https://prove2.me/theorems/5aa67dcd-d7a6-5263-8927-e10ac8d88f5a
-- title:
--   Charpoly Reduction Good Prime
-- statement:
--   Definitions and structural lemmas for Charpoly Reduction Good Prime, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CharpolyReductionGoodPrime.lean

import Mathlib
import Definitions.hex_6a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsobaricDiscreteSelfDualStrongMultiplicityOne
import Definitions.hex_18.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RankOneUnitary
import Definitions.hex_58.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DepthZeroLabelsOfLabelLaws
import Definitions.hex_1e.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IotaOQContinuousInjective
import Definitions.hex_d1.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MapEqProdOfValuationSubring
import Definitions.hex_e2.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MapPrimeToPartFbar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ResidualTame
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain
end GlobalTheory.ResidualTame


