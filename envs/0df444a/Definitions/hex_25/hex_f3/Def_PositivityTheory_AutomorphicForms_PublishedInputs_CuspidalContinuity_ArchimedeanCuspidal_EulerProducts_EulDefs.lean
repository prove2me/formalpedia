-- Prove2me | Definitions.hex_25.hex_f3.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_EulerProducts_EulDefs
-- name    : PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_EulerProducts_EulDefs
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T07:59:05.90962+00:00
-- url     : https://prove2.me/theorems/25f30a76-fd3d-5812-8e4b-3ea33c9e6cdc
-- title:
--   Eul Defs
-- statement:
--   Definitions and structural lemmas for Eul Defs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/EulerProducts/EulDefs.lean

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
open scoped NumberField.AdeleRing ValuativeRel
namespace Ad3.GP
def xR (x : IdeleGroup ℚ) : ℝˣ := Units.map eR.toRingHom.toMonoidHom (IdeleGroup.infiniteProj wR x)
abbrev xv (v : Pl) (x : IdeleGroup ℚ) : (Qv v)ˣ := IdeleGroup.finiteProj v x
def aR (a : (InfiniteAdeleRing ℚ)ˣ) : ℝˣ :=
  Units.map (eR.toRingHom.comp (Pi.evalRingHom (fun w : InfinitePlace ℚ => w.Completion) wR)).toMonoidHom a
end Ad3.GP


