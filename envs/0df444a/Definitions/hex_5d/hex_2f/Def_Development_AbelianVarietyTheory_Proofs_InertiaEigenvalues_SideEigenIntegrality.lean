-- Prove2me | Definitions.hex_5d.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SideEigenIntegrality
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SideEigenIntegrality
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T07:08:09.693123+00:00
-- url     : https://prove2.me/theorems/5d2f9d32-0081-533f-a4f4-1d6e5ba4afe6
-- title:
--   Side Eigen Integrality
-- statement:
--   Definitions and structural lemmas for Side Eigen Integrality, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SideEigenIntegrality.lean

import Mathlib
import Definitions.hex_95.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_BuiltEx
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_88.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemisimpleOfInjective
import Definitions.hex_68.hex_ff.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverStd
import Definitions.hex_51.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SideEigenLevelStatement
import Definitions.hex_d8.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SideEigenWeightStatement
import Definitions.hex_04.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SideEigenConductorStatement
import Definitions.hex_b9.hex_79.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SideEigenCharacterStatement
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
namespace GlobalTheory.CoefDuty.ExtBuilt
end GlobalTheory.CoefDuty.ExtBuilt
end


