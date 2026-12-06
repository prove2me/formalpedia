-- Prove2me | Definitions.hex_99.hex_e8.Def_Tile_Construction_Chain_InheritedChainStop
-- name    : Tile_Construction_Chain_InheritedChainStop
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T22:14:54.620886+00:00
-- url     : https://prove2.me/theorems/99e8901f-f391-4b9d-987e-568686611455
-- title:
--   Tile.Construction.Chain.InheritedChainStop
-- statement:
--   Definitions of `Tile.Construction.Chain.InheritedChainStop`.
--
--   Definition layer of module `Tile.Construction.Chain.InheritedChainStop` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Chain/InheritedChainStop.lean

/-
Source-derived partial result verified by designated CHECK.
Source pin: xiangyazi24/tile@6a53cdd60e8b488053f62c5d9bd8cbaaa5e970cf.
Designated CHECK: EXIT 0; 0 errors; 0 sorry; 7.00 s; standard axioms.

The actual first CHAIN registration inherits the original Q6 stop receipt
from its actual earlier Q6 predecessor's stored Tower material. This is
only the inherited drpStop branch, not a full EntryRecipeCover producer.
-/

import Definitions.hex_91.hex_1e.Def_Tile_Construction_Passes_Cbp_MaterialStep_grp

set_option autoImplicit false

namespace Tile.Construction.Chain.InheritedChainStop

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Cbp.MaterialStep

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- Reuse the exact source recipe at the inherited site. No writer is
invented: incoming and seed recipes retain all full source/seed fields.
The impossible local Q6 writer branch is eliminated by receiverWriter. -/
def retarget_q6_stop {context : ReceiverContext code} {old need : Need}
    (sameSite : old.position = need.position)
    (stop : need.position = context.place Tile.Construction.Prefix.ReaderChainMaterial.drpStop)
    (r : Recipe code hcode hseed (.receiver context .q6) old) :
    {s : Recipe code hcode hseed (.receiver context .chain) need //
      s.writer = r.writer ∧ s.auxiliary = r.auxiliary} := by
  cases r with
  | receiver context phase old writer allowed site =>
    cases writer <;> simp [receiverWriter] at allowed
  | incoming context phase old allowed gate writer target last gateRef sameSource frame site =>
    exact ⟨.incoming context .chain need stop gate writer target last gateRef
      sameSource frame (site.trans sameSite), rfl, rfl⟩
  | seed context phase old allowed anchor word receiver side frame gate tile present =>
    have present' : Tile.Construction.Prefix.DecoderWitness.FullAtomAt
        (simulator code hcode hseed).seed need.position tile := by
      rw [← sameSite]
      exact present
    exact ⟨.seed context .chain need stop anchor word receiver side frame gate tile present',
      rfl, rfl⟩

/-- Source receipts are unchanged when the stop recipe is retargeted. -/
def retarget_q6_stop_cover {c : history.NonseedOccurrence} {prev : Prior history c}
    {context : ReceiverContext code} {old need : Need}
    (sameSite : old.position = need.position)
    (stop : need.position = context.place Tile.Construction.Prefix.ReaderChainMaterial.drpStop)
    (cover : SourceCover prev (.receiver context .q6) old) :
    SourceCover prev (.receiver context .chain) need := by
  let r := retarget_q6_stop sameSite stop cover.recipe
  exact {
    recipe := r.val
    writer := fun s hs => cover.writer s (r.property.1.symm.trans hs)
    auxiliary := fun s hs => cover.auxiliary s (by rw [← r.property.2]; exact hs) }

end Tile.Construction.Chain.InheritedChainStop


