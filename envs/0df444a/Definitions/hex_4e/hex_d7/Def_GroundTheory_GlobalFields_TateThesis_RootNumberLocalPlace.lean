-- Prove2me | Definitions.hex_4e.hex_d7.Def_GroundTheory_GlobalFields_TateThesis_RootNumberLocalPlace
-- name    : GroundTheory_GlobalFields_TateThesis_RootNumberLocalPlace
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T07:51:01.964322+00:00
-- url     : https://prove2.me/theorems/4ed7a318-b28e-5f7d-ad13-60912868bec9
-- title:
--   Root Number Local Place
-- statement:
--   Definitions and structural lemmas for Root Number Local Place, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/RootNumberLocalPlace.lean

import Mathlib
import Definitions.hex_14.hex_31.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsFourierFinite
import Definitions.hex_bb.hex_42.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharLocal
import Definitions.hex_b4.hex_40.Def_GroundTheory_GlobalFields_KummerTheory_LocalIndexAtPlace
import Definitions.hex_ea.hex_02.Def_GroundTheory_GlobalFields_Artin_ConductorOneDim
import Definitions.hex_1c.hex_02.Def_GroundTheory_AutomorphicForms_GL2_FiniteAdeleDecomp
import Definitions.hex_1e.hex_f6.Def_GroundTheory_LocalFields_LocalZeta
import Theorems.hex_a5.hex_7c.Thm_GroundTheory_Automorphic_GodementSection_coe_localChar
import Theorems.hex_c7.hex_a7.Thm_GroundTheory_Automorphic_GodementSection_continuous_localChar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.GodementSection.coe_localChar


set_option autoImplicit false
namespace GroundTheory.Global
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum MeasureTheory WithZero
  GroundTheory.LocalField IdeleGroup
open GroundTheory.Automorphic.GodementSection (localChar coe_localChar continuous_localChar)
open scoped NumberField.AdeleRing ENNReal NNReal
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
section Valuation
variable {v : HeightOneSpectrum (𝓞 K)}
end Valuation
section AddChar
variable (v : HeightOneSpectrum (𝓞 K))
end AddChar
namespace HeckeCharacter
variable (χ : HeckeCharacter K) (v : HeightOneSpectrum (𝓞 K))
end HeckeCharacter
end
end GroundTheory.Global


