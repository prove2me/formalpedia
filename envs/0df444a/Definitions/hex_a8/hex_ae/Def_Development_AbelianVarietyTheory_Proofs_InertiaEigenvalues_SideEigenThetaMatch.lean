-- Prove2me | Definitions.hex_a8.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SideEigenThetaMatch
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SideEigenThetaMatch
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-05T21:23:02.776709+00:00
-- url     : https://prove2.me/theorems/a8ae06f9-9c64-5408-a81a-b5e648fd7756
-- title:
--   Side Eigen Theta Match
-- statement:
--   Definitions and structural lemmas for Side Eigen Theta Match, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SideEigenThetaMatch.lean

import Mathlib
import Definitions.hex_95.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_BuiltEx
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_88.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemisimpleOfInjective
import Definitions.hex_68.hex_ff.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverStd
import Definitions.hex_3b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeDoubleCosetOperatorsStandardFactsStatement
import Definitions.hex_3a.hex_af.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SideMultiplicityCuspStatement
import Definitions.hex_15.hex_91.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EventuallyConjunctionMonoStatement
import Definitions.hex_ce.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SideEigenRationalityStatement
import Definitions.hex_fb.hex_19.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SideEigenHeckeMatchStatement
import Definitions.hex_b6.hex_73.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DutiesOfLargeStatement
import Definitions.hex_80.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaLocusDecomposesOverCoefRingOfChebotarevStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial GlobalTheory.CoefDuty
namespace GlobalTheory.CoefDuty
end GlobalTheory.CoefDuty
end


