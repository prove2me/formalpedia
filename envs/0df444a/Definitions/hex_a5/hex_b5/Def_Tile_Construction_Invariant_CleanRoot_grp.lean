-- Prove2me | Definitions.hex_a5.hex_b5.Def_Tile_Construction_Invariant_CleanRoot_grp
-- name    : Tile_Construction_Invariant_CleanRoot_grp
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T22:12:00.018455+00:00
-- url     : https://prove2.me/theorems/a5b51b9b-9942-4153-ad38-961ef6345198
-- title:
--   Invariant.CleanRoot and 1 more modules
-- statement:
--   Definition layer of 2 consecutive source modules of the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`, grouped into one file (each module in its own `section`, in import order): `Tile.Construction.Invariant.CleanRootReduced`, `Tile.Construction.Invariant.CleanRoot`. It contains the definitions, structures and instances of these modules that the Theorem 1.3 nodes need, with the small lemmas those definitions depend on, copied verbatim (`private` dropped, tactic macros expanded).
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Invariant/CleanRootReduced.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Invariant/CleanRoot.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_49.hex_3b.Def_Tile_Construction_Transport_ReceiverGeometry

-- source: Tile.Construction.Invariant.CleanRootReduced
section

set_option autoImplicit false

namespace Tile.Construction.Invariant.CleanRootReduced

open Tile.ATAM Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Passes.Cbp.Adm0

/-- **The two remaining residuals of `finite_clean_and_root_ownership`**, under exactly the
field's premises. -/
def CleanRootTwoResiduals : Prop :=
  ∀ (certificate : Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Certificate),
    Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Valid certificate →
    Tile.Construction.Passes.Cbp.RawCbp.SourcePrefixCorrect →
        Tile.Construction.Passes.Cbp.InstalledContracts.InstalledHeaderFacts →
    Tile.Construction.Platform.StaticContracts.InstalledCbp.LiveKeyTables →
    Tile.Construction.Platform.StaticContracts.InstalledCbp.HeaderClosures →
    Tile.Construction.Platform.StaticContracts.InstalledCbp.ResidueAbsorption →
    Tile.Construction.Passes.Lift.LftCodebook.Codebook →
        Tile.Construction.Travel.RouteOK.TrvCodebook →
    ∀ (code : CanonicalTargetCode 2) (hcode : code.Valid)
      (_h1 : code.temperature = 1) (hseed : code.seed.length = 1),
    BirthAuthentication code hcode hseed →
      Nonempty (Tile.Construction.Dispatch.Anchor.OutgoingFromDispatch code hcode hseed) ∧
        Tile.Construction.Dispatch.Anchor.RootsCanonical code hcode hseed ∧
        Tile.Construction.Invariant.RootOwnership.FirstOpeningSponsor code hcode hseed

end Tile.Construction.Invariant.CleanRootReduced



end

-- source: Tile.Construction.Invariant.CleanRoot
section

set_option autoImplicit false

namespace Tile.Construction.Invariant.CleanRoot

open Tile.ATAM Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Passes.Cbp.Adm0

/-- The concrete chain facts of the outgoing envelope. -/
noncomputable def chainFacts (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) : Tile.Construction.Transport.SenderPrime.ChainFacts code hcode
        hseed :=
  Tile.Construction.Chain.FactsOfEnvelope.chainFacts
      (Tile.Construction.Transport.ReceiverGeometry.receiverGeometry code hcode hseed)

end Tile.Construction.Invariant.CleanRoot



end


