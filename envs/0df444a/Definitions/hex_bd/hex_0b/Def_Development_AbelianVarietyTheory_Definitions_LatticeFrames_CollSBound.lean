-- Prove2me | Definitions.hex_bd.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_CollSBound
-- name    : Development_AbelianVarietyTheory_Definitions_LatticeFrames_CollSBound
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T18:07:15.837212+00:00
-- url     : https://prove2.me/theorems/bd0b9454-d008-54ef-95c3-b8393936b4eb
-- title:
--   Coll SBound
-- statement:
--   Definitions and structural lemmas for Coll SBound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/CollSBound.lean

import Mathlib
import Definitions.hex_82.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RowsPtAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.PackageTie2
namespace GlobalTheory.Core.Deg
def CollS {D : D7} {X : HidaSetting D} (Y : Full X) (u : D.what₂.Word) : Prop :=
  (Y.tO u u).pairAbs ((Y.tO u u).big (Y.tO u u).nzSet) ≤
    (Real.sqrt ((D.host.g 0 : ℝ) * (D.host.g 1 : ℝ)))⁻¹ ^ (D.R.k * D.R.f) * ddC X Y u u +
      Real.exp (-((D.R.k : ℝ) * D.R.f * Real.log D.R.k) / 2) * duC X Y u
def CollSBound : Prop := Free CollS
end GlobalTheory.Core.Deg


