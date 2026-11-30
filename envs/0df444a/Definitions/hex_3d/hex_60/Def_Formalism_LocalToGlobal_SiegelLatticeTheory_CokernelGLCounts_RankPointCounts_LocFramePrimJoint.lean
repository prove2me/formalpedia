-- Prove2me | Definitions.hex_3d.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocFramePrimJoint
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocFramePrimJoint
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T07:29:34.762955+00:00
-- url     : https://prove2.me/theorems/3d60da1b-abd5-4a32-9fd3-cdb46e53c92f
-- title:
--   Loc Frame Prim Joint
-- statement:
--   Definitions and structural lemmas for Loc Frame Prim Joint, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LocFramePrimJoint.lean

import Mathlib
import Definitions.hex_36.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_LocVol
import Definitions.hex_ca.hex_5f.Def_Formalism_PeriodIntegrals_LocFramePrim
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol Formalism.L2.SG.TypedSets Formalism.L2.SG.HidaSetting
open scoped TensorProduct Classical
namespace ChkLocFramePrim
example {D : Formalism.BasicNotions.D7} (X : HidaSetting D) (w : D.what₂.Word) (v : PlX X) :
    PI.LocFramePrim.IsPrim v (LamX X)
      (PI.LocFramePrim.locF v (PI.LocFramePrim.ratTup (PI.LocFramePrim.Fv X.B.I.F v) (F0 (frameOf X w)))) ↔
    IsPrim v (LamX X) (locF v (ratTup (Fv X.B.I.F v) (F0 (frameOf X w)))) := Iff.rfl
end ChkLocFramePrim


