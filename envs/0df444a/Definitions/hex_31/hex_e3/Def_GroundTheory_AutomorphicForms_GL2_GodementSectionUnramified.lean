-- Prove2me | Definitions.hex_31.hex_e3.Def_GroundTheory_AutomorphicForms_GL2_GodementSectionUnramified
-- name    : GroundTheory_AutomorphicForms_GL2_GodementSectionUnramified
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T09:25:58.647404+00:00
-- url     : https://prove2.me/theorems/31e3cc14-93e9-547e-9cd8-f1c1db1cb61a
-- title:
--   Godement Section Unramified
-- statement:
--   Definitions and structural lemmas for Godement Section Unramified, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GodementSectionUnramified.lean

import Mathlib
import Definitions.hex_06.hex_2d.Def_GroundTheory_AutomorphicForms_GL2_GodementSectionSplit
import Definitions.hex_68.hex_65.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open scoped NumberField.AdeleRing Classical
namespace GroundTheory.Automorphic.GodementSection
open GroundTheory.Global GroundTheory.Automorphic.Adele2 IdeleGroup
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
variable (K) in

def integralInd : FiniteAdeleRing (𝓞 K) K → ℂ :=
  (integralFiniteAdeles (𝓞 K) K : Set (FiniteAdeleRing (𝓞 K) K)).indicator 1
variable (K) in

def integralInd2 : (Fin 2 → FiniteAdeleRing (𝓞 K) K) → ℂ :=
  finiteTensor2 fun _ ↦ integralInd K
end
end GroundTheory.Automorphic.GodementSection


