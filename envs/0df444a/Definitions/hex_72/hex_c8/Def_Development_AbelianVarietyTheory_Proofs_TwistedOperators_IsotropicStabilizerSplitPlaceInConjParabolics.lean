-- Prove2me | Definitions.hex_72.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsotropicStabilizerSplitPlaceInConjParabolics
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsotropicStabilizerSplitPlaceInConjParabolics
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T11:57:15.766169+00:00
-- url     : https://prove2.me/theorems/72c8953a-0e0c-5ece-a91d-c38fae995a27
-- title:
--   Isotropic Stabilizer Split Place In Conj Parabolics
-- statement:
--   Definitions and structural lemmas for Isotropic Stabilizer Split Place In Conj Parabolics, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsotropicStabilizerSplitPlaceInConjParabolics.lean

import Mathlib
import Definitions.hex_16.hex_94.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ConstantTermVanishing
import Definitions.hex_dd.hex_96.Def_Development_AbelianVarietyTheory_Definitions_Foundations_WittIndexEqZeroIff
import Definitions.hex_1b.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_WittIndexAddOfIsWittLower
import Theorems.hex_f9.hex_18.Thm_GlobalTheory_AutFunCompare_exists_colSpan
import Theorems.hex_1a.hex_f0.Thm_GlobalTheory_AutFunCompare_mem_extSub_colSpan

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Mult Formalism.MainNotions.S
open MeasureTheory IsDedekindDomain NumberField GlobalTheory.AdelicU GlobalTheory.Cusp GlobalTheory.Orb
open GlobalTheory.AutomorphicL2Unitary (starFn)
open GlobalTheory.IndefiniteRowSideFullHecke.RadicalNoFixedVectors (HypH)
open GlobalTheory.IndefiniteRowSideFullHecke.ConstantTermVanishing
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.SplitStab
open scoped Matrix
end GlobalTheory.SplitStab
namespace GlobalTheory.SplitStab
open scoped Matrix TensorProduct
open GlobalTheory.AutFunCompare (colSpan exists_colSpan mem_extSub_colSpan)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {v : HeightOneSpectrum (𝓞 F)}
end GlobalTheory.SplitStab
namespace GlobalTheory.SplitStab
open scoped Matrix TensorProduct
open GlobalTheory.AutFunCompare (colSpan exists_colSpan mem_extSub_colSpan)
end GlobalTheory.SplitStab
namespace GlobalTheory.SplitStab
end GlobalTheory.SplitStab


