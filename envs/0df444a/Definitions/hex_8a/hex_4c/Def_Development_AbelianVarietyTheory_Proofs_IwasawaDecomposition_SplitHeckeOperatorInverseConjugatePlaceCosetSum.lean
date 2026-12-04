-- Prove2me | Definitions.hex_8a.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitHeckeOperatorInverseConjugatePlaceCosetSum
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitHeckeOperatorInverseConjugatePlaceCosetSum
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T18:51:00.387485+00:00
-- url     : https://prove2.me/theorems/8a4cc09c-f397-517d-b1af-08284e4b5b96
-- title:
--   Split Hecke Operator Inverse Conjugate Place Coset Sum
-- statement:
--   Definitions and structural lemmas for Split Hecke Operator Inverse Conjugate Place Coset Sum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SplitHeckeOperatorInverseConjugatePlaceCosetSum.lean

import Definitions.hex_16.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeDEqSumOfAgree
import Definitions.hex_22.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedLeOneIffOfContinuousStatement
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace GlobalTheory.HeckeEigCoset
open GlobalTheory.LFun.ConjPlace
end GlobalTheory.HeckeEigCoset


