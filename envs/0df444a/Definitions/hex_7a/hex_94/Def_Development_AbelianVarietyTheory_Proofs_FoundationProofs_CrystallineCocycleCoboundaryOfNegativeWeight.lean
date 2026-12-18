-- Prove2me | Definitions.hex_7a.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CrystallineCocycleCoboundaryOfNegativeWeight
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_CrystallineCocycleCoboundaryOfNegativeWeight
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-18T11:13:43.064303+00:00
-- url     : https://prove2.me/theorems/7a94e2e3-e6f0-5bfd-bf02-dd39311a44bd
-- title:
--   Crystalline Cocycle Coboundary Of Negative Weight
-- statement:
--   Definitions and structural lemmas for Crystalline Cocycle Coboundary Of Negative Weight, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CrystallineCocycleCoboundaryOfNegativeWeight.lean

import Mathlib
import Definitions.hex_c1.hex_58.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FontaineFormalismOfRegular
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_bc.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_Z1fCoef
import Definitions.hex_46.hex_1d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_ExistsNeOne
import Definitions.hex_82.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IotaFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped Matrix
noncomputable section
namespace GlobalTheory.NegVan
end GlobalTheory.NegVan


