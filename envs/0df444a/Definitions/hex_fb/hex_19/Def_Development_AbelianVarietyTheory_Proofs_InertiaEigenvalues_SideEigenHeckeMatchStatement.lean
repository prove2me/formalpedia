-- Prove2me | Definitions.hex_fb.hex_19.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SideEigenHeckeMatchStatement
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SideEigenHeckeMatchStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-05T20:09:56.323234+00:00
-- url     : https://prove2.me/theorems/fb19c116-7e30-59bb-871b-8953884f8510
-- title:
--   Side Eigen Hecke Match Statement
-- statement:
--   Definitions and structural lemmas for Side Eigen Hecke Match Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SideEigenHeckeMatchStatement.lean

import Mathlib
import Definitions.hex_7b.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SideEigenHeckeMatch
import Definitions.hex_95.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_BuiltEx
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_88.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemisimpleOfInjective
import Definitions.hex_68.hex_ff.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverStd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial GlobalTheory.CoefDuty


