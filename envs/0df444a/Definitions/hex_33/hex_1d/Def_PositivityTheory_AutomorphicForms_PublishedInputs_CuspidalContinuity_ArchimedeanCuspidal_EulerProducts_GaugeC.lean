-- Prove2me | Definitions.hex_33.hex_1d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_EulerProducts_GaugeC
-- name    : PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_EulerProducts_GaugeC
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T07:58:57.863866+00:00
-- url     : https://prove2.me/theorems/331d3a00-ab2b-53e9-8928-b1143314274a
-- title:
--   Gauge C
-- statement:
--   Definitions and structural lemmas for Gauge C, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/EulerProducts/GaugeC.lean

import Definitions.hex_c2.hex_df.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_EulerProducts_GenStable
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar)
open scoped NumberField.AdeleRing ValuativeRel RestrictedProduct
namespace Ad3.GP
def uF (v : Pl) : (𝔸[ℚ])ˣ →* (Qv v)ˣ := Units.map (Reduction.finEval v).toMonoidHom
def uR : (𝔸[ℚ])ˣ →* ℝˣ := Units.map (eR.toRingHom.comp (Reduction.infEval wR)).toMonoidHom
end Ad3.GP


