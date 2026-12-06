-- Prove2me | Definitions.hex_bb.hex_d5.Def_Tile_Construction_Passes_Fan_ForkSiteNative
-- name    : Tile_Construction_Passes_Fan_ForkSiteNative
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T04:42:59.69958+00:00
-- url     : https://prove2.me/theorems/bbd5a37e-5c49-428c-b2c5-3e8335d2242f
-- title:
--   Tile.Construction.Passes.Fan.ForkSiteNative
-- statement:
--   The native side-indexed fork sites: who can place them.
--
--   Definition layer of module `Tile.Construction.Passes.Fan.ForkSiteNative` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Fan/ForkSiteNative.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_f5.hex_cf.Def_Tile_Construction_Passes_Fup_Stage
import Definitions.hex_ad.hex_0f.Def_Tile_Construction_Native_DispData_grp

set_option autoImplicit false

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

namespace Tile.Construction.Passes.Fan.ForkSiteNative

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.ATAM.R5Service

open Tile.Construction.Chain.RetentionHome (Lz hz vec place Leg)

open Tile.Construction.Model.Scale (Pt rot rot1)

open Tile.Construction.Chain.Footprint (yF params)

section Selected

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {scalePred : ℕ} {decoder : List (Option ℕ)}
  (fC : Side → Tile.Checker.FiniteSingletonTrace.PhysicalTile 3
      Tile.Construction.Labels.CDprime.Port →
    Tile.Checker.FiniteSingletonTrace.PhysicalTile 3 String)

end Selected

section Anchor

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {D : Tile.Construction.Native.DispData.CodeData (code := code) (hcode := hcode)}

/-- `ofsAt u l = u + l·V`. -/
theorem ofsAt_coords : ∀ (u : Position 3) (l : ℕ),
    Tile.Construction.Passes.Fup.Stage.ofsAt u l = fun i => u i + (l : ℤ) *
        Tile.Construction.Passes.Fup.Seam.V i
  | u, 0 => by funext i; simp [Tile.Construction.Passes.Fup.Stage.ofsAt]
  | u, l + 1 => by
      funext i
      rw [Tile.Construction.Passes.Fup.Stage.ofsAt, ofsAt_coords]
      simp only [Position.translate_apply]
      push_cast
      ring

end Anchor

end Tile.Construction.Passes.Fan.ForkSiteNative


