-- Prove2me | Definitions.hex_0a.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFiniteChosenSet
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFiniteChosenSet
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T02:46:21.605426+00:00
-- url     : https://prove2.me/theorems/0aaeb505-32f5-5c0a-81aa-f2237d2dbce7
-- title:
--   Exists Finite Chosen Set
-- statement:
--   Definitions and structural lemmas for Exists Finite Chosen Set, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsFiniteChosenSet.lean

import Mathlib
import Definitions.hex_99.hex_56.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsWildInertiaCyclotomicElement
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_88.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemisimpleOfInjective
import Definitions.hex_68.hex_ff.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverStd
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsRhoPtOfSplitting
import Definitions.hex_b3.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharacterValuesInjectiveLength
import Definitions.hex_58.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CycZBridge
import Definitions.hex_f6.hex_68.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWildInertiaGeneratingCyclotomicValueStatement
import Definitions.hex_7e.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDecompositionSettingStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 NumberField IsDedekindDomain Polynomial
  GlobalTheory.EtaJoin GlobalTheory.CoefDuty
namespace GlobalTheory.OChoose
end GlobalTheory.OChoose
end


