-- Prove2me | solution 1 for Tile.Construction.Family.OwnedFamCbp.cbp_sep_odd
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T07:12:41.180319+00:00
-- url     : https://prove2.me/submissions/1478f7c6-3572-4b84-adf5-c35f5339b13a

import Definitions.hex_f8.hex_9b.Def_Tile_Construction_Family_ProbeTailFSourceExclusion_grp

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Family.OwnedFamCbp
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedFamCbp

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Seed.RootedNative

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.OwnedFamHeads

theorem cbp_sep_odd_proof : ∀ p ∈ cbpStems, Sep p HOdd := by decide

end Tile.Construction.Family.OwnedFamCbp



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Family in
open Tile.Construction.Family.OwnedFamCbp in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Construction.Labels.Inventory in
open Tile.Construction.Family.SelectSpelling in
open Tile.Construction.Seed.RootedNative in
open Tile.Construction.Family.OwnedCore in
open Tile.Construction.Family.OwnedFamHeads in
theorem solution :
    ∀ p ∈ cbpStems, Sep p HOdd :=
  @Tile.Construction.Family.OwnedFamCbp.cbp_sep_odd_proof
end
