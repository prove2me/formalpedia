-- Prove2me | Definitions.hex_01.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SideEigenWeight
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SideEigenWeight
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T06:28:13.4776+00:00
-- url     : https://prove2.me/theorems/010aa879-97b8-5cc8-959e-c809df96604c
-- title:
--   Side Eigen Weight
-- statement:
--   Definitions and structural lemmas for Side Eigen Weight, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SideEigenWeight.lean

import Mathlib
import Definitions.hex_95.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_BuiltEx
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_88.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemisimpleOfInjective
import Definitions.hex_68.hex_ff.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverStd
import Definitions.hex_24.hex_14.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitOutIffGenAt
import Definitions.hex_d3.hex_32.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SideEigenFrobeniusStatement
import Definitions.hex_fc.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocationsDistinguishedByGenericsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial GlobalTheory.CoefDuty
noncomputable section
namespace GlobalTheory.PtExt
end GlobalTheory.PtExt
end


