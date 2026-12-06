-- Prove2me | solution 1 for Tile.Construction.Tower.Sites.TowerData.F_fin
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T22:14:28.946157+00:00
-- url     : https://prove2.me/submissions/8c09dae4-042c-4d88-acf0-2d4ad7a64c0a

import Definitions.hex_f4.hex_73.Def_Tile_Construction_Tower_Height
import Theorems.hex_3c.hex_77.Thm_Tile_Construction_Transport_SenderPrime_inv_all
import Definitions.hex_a5.hex_b5.Def_Tile_Construction_Invariant_CleanRoot_grp
import Theorems.hex_58.hex_e3.Thm_Tile_Construction_Passes_Out_OutgoingEnvelope_registrationEnvelope_of_roots

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Tower.Sites
section

set_option autoImplicit false

namespace Tile.Construction.Tower.Sites

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Tower.LineageTransport

open Classical

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

namespace TowerData

variable (T : TowerData code hcode hseed)

theorem envelope_mem {b : Position 2} {out : Prop} {p : Position 3}
    (h : Tile.Construction.Invariant.RootOwnership.EnvelopeAt code.tiles.length b out p) :
    Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length) p ∈
        envelopeBlocks b := by
  rcases h with h | ⟨-,f,hf,-⟩
  · rw [h]; exact Finset.mem_insert_self _ _
  · rw [hf]
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨f,Finset.mem_univ _,rfl⟩)

/-- Under the envelope every owner has finitely many sites. -/
theorem owner_finite (env : Tile.Construction.Invariant.RootOwnership.RegistrationEnvelope code
    hcode hseed)
    (b : Position 2) : Set.Finite {p : Position 3 | T.Present p ∧ T.owner p = b} := by
  apply Set.Finite.subset ((envelopeBlocks b).finite_toSet.biUnion
    (fun v _ => (Blocks.cells (Tile.Construction.Model.Repr.blockScale code.tiles.length)
                    v).finite_toSet))
  rintro p ⟨⟨n,o,rfl⟩,hown⟩
  have he := env _ (T.cs n).history (T.cs n).raw (T.cs n).ancestry (T.cs n).materials o
  change Tile.Construction.Invariant.RootOwnership.EnvelopeAt code.tiles.length (T.reg n o).owner
    (Tile.Construction.Invariant.RootOwnership.IsOutgoingSource (T.reg n o)) (T.pos n o) at he
  rw [← T.owner_pos n o, hown] at he
  refine Set.mem_biUnion (envelope_mem he) ?_
  exact (Blocks.mem_cells_iff _ _ _).mpr rfl

end TowerData

end

end Tile.Construction.Tower.Sites



end

-- source: Tile.Construction.Tower.Height
section

set_option autoImplicit false

namespace Tile.Construction.Tower.Sites

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Prefix.DecoderWitness

open Classical

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem norm3_ball_finite (m : ℕ) : Set.Finite {p : Position 3 | norm3 p < m} := by
  apply (Set.finite_Icc (fun _ : Fin 3 => -(m : ℤ)) (fun _ => (m : ℤ))).subset
  intro p hp
  simp only [Set.mem_setOf_eq, norm3] at hp
  refine ⟨fun i => ?_,fun i => ?_⟩ <;> fin_cases i <;>
    simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk] <;>
    first
      | (rcases Int.natAbs_eq (p 0) with h | h <;> omega)
      | (rcases Int.natAbs_eq (p 1) with h | h <;> omega)
      | (rcases Int.natAbs_eq (p 2) with h | h <;> omega)

namespace TowerData

variable (T : TowerData code hcode hseed)

theorem norm_le_d (p : Position 3) : norm3 p ≤ T.d p := by
  rw [T.d_eq p]; split_ifs <;> omega

theorem hgt_blocks_finite (m : ℕ) :
    Set.Finite {b : Position 2 | Tile.Construction.Tower.HseKeep.Dec T.finish b ∧ T.hgt b ≤ m} := by
  let g : Position 2 → Position 3 := fun b => Blocks.cellOf
      (Tile.Construction.Model.Repr.blockScale code.tiles.length)
    (Tile.Construction.Encoding.GridLayout.slice.embed b)
        (Tile.Construction.Platform.Construction.layout code hcode hseed 0 []).center
  have hinj : Function.Injective g := by
    intro b b' h
    have := congrArg (Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length))
        h
    simp only [g,Blocks.blockIndex_cellOf] at this
    exact Tile.Construction.Encoding.GridLayout.slice.project_embed.injective this
  apply ((norm3_ball_finite m).preimage hinj.injOn).subset
  rintro b ⟨hdec,hle⟩
  have h1 := T.d_lt_hgt (T.center_mem_cellsOf hdec)
  have h2 := T.norm_le_d (g b)
  change norm3 (g b) < m
  simp only [g] at h1 h2 ⊢
  omega

theorem F_finite (env : Tile.Construction.Invariant.RootOwnership.RegistrationEnvelope code hcode
    hseed) (m : ℕ) :
    (T.F m).Finite := by
  apply ((T.hgt_blocks_finite m).biUnion (fun b _ => T.owner_finite env b)).subset
  rintro p ⟨⟨n,o,rfl⟩,hM⟩
  refine Set.mem_biUnion (x := (T.reg n o).owner) ⟨T.dec_owner n o,?_⟩ ⟨T.present_pos n o,
    T.owner_pos n o⟩
  rw [T.M_pos] at hM
  exact le_trans (T.hgt_owner_le_lvl _) hM

end TowerData

end

end Tile.Construction.Tower.Sites



end

-- source: Tile.Construction.Transport.SenderPrime
section

set_option autoImplicit false

namespace Tile.Construction.Transport.SenderPrime

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Passes.Out.CarriedWord (Content Marks render stage selInMarks outMarks outSide digVal pfxMarks sTarget)

open Tile.Construction.Select.SiteIndex (bits)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Invariant.ParentPresent Tile.Construction.Invariant.SourceAncestry

open Tile.Construction.Prefix.DecoderWitness Tile.Construction.Transport.WitnessTransport Tile.Construction.Invariant.ReceiverInput

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (Certificate Valid)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history}

/-- **`RootsCanonical`** (consumer 5, `RenderedEq` form). -/
theorem rootsCanonical (F : ChainFacts code hcode hseed) :
    Tile.Construction.Dispatch.Anchor.RootsCanonical code hcode hseed := by
  intro source history raw ancestry _materials child
  have hinv := inv_all F ancestry child
  generalize hs : (ancestry.registration child).source = s at hinv ⊢
  cases s with
  | dispatch d => exact hinv.2.1
  | _ => trivial

end

end Tile.Construction.Transport.SenderPrime



end

-- source: Tile.Construction.Tower.Chronology
section

set_option autoImplicit false

namespace Tile.Construction.Tower.Sites

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource

open Classical

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- The registration envelope, proved from the transport lanes. -/
theorem registrationEnvelope (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) : Tile.Construction.Invariant.RootOwnership.RegistrationEnvelope
        code hcode hseed :=
  Tile.Construction.Passes.Out.OutgoingEnvelope.registrationEnvelope_of_roots
    (Tile.Construction.Transport.SenderPrime.rootsCanonical
        (Tile.Construction.Invariant.CleanRoot.chainFacts code hcode hseed))

namespace TowerData

variable (T : TowerData code hcode hseed)

theorem F_fin_proof (m : ℕ) : (T.F m).Finite := T.F_finite (registrationEnvelope code hcode hseed) m

end TowerData

end

end Tile.Construction.Tower.Sites



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Tower in
open Tile.Construction.Tower.Sites in
open Tile.Construction.Tower.Sites.TowerData in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Blocks in
open Tile.Simulation in
open Tile.Construction.Tower.History in
open Tile.Construction.Prefix.Source in
open Tile.Construction.Passes.Cbp.Adm0 in
open Tile.Construction.Passes.Out.OutgoingSource in
open Classical in
theorem solution :
    ∀ {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1} (T : TowerData code hcode hseed) (m : ℕ),
    (T.F m).Finite :=
  @Tile.Construction.Tower.Sites.TowerData.F_fin_proof
end
