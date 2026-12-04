-- Prove2me | Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitPlaceHeckeOperatorEigenvalueConjSpherical
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitPlaceHeckeOperatorEigenvalueConjSpherical
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T20:16:12.649333+00:00
-- url     : https://prove2.me/theorems/d66cbcc1-86ef-5a1e-81c5-a3406717df86
-- title:
--   Split Place Hecke Operator Eigenvalue Conj Spherical
-- statement:
--   Definitions and structural lemmas for Split Place Hecke Operator Eigenvalue Conj Spherical, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SplitPlaceHeckeOperatorEigenvalueConjSpherical.lean

import Mathlib
import Definitions.hex_16.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeDEqSumOfAgree
import Definitions.hex_bf.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedLeOneIffOfContinuous
import Definitions.hex_b8.hex_af.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SatakeEigenvalueInvNormalisedEqEsymmStatement
import Definitions.hex_a2.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousAdicCompletionEquivUniformiserStatement
import Definitions.hex_f4.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitHeckeOperatorInverseConjugatePlaceCosetSumStatement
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
noncomputable section
namespace GlobalTheory.HeckeEigConj
open GlobalTheory.HeckeEigConj
end GlobalTheory.HeckeEigConj
end


