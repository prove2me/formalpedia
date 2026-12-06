-- Prove2me | Definitions.hex_d6.hex_38.Def_Tile_Construction_Platform_CanonicalCertificate
-- name    : Tile_Construction_Platform_CanonicalCertificate
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-28T12:51:19.831712+00:00
-- url     : https://prove2.me/theorems/d63801d6-95b4-55bd-8af8-34c811fe9098
-- title:
--   Tile.Construction.Platform.CanonicalCertificate
-- statement:
--   The installed R5Star canonical certificate.
--
--   Definition layer of module `Tile.Construction.Platform.CanonicalCertificate` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim. It imports the statement(s) of `Tile_Construction_Platform_PointwiseUniversalReduction_relative_extension`, `Tile_Construction_Passes_Cbp_InstalledContracts_installedHeaderFacts`, `Tile_Construction_Passes_Cbp_Keys_liveKeyTables`, `Tile_Construction_Transport_ReceiverGeometry_first_decode_legality`, `Tile_Construction_Platform_PointwiseUniversalReduction_finite_envelope_move`, `Tile_Construction_Platform_PointwiseUniversalReduction_joint_sender_material` and others, which must be Proved before it is published.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Platform/CanonicalCertificate.lean

import Theorems.hex_15.hex_b4.Thm_Tile_Construction_Platform_PointwiseUniversalReduction_relative_extension
import Definitions.hex_cb.hex_e8.Def_Tile_Construction_Tower_Embedding
import Theorems.hex_78.hex_35.Thm_Tile_Construction_Passes_Cbp_InstalledContracts_installedHeaderFacts
import Theorems.hex_80.hex_50.Thm_Tile_Construction_Passes_Cbp_Keys_liveKeyTables
import Theorems.hex_08.hex_0a.Thm_Tile_Construction_Transport_ReceiverGeometry_first_decode_legality
import Theorems.hex_af.hex_1b.Thm_Tile_Construction_Platform_PointwiseUniversalReduction_finite_envelope_move
import Theorems.hex_cb.hex_2d.Thm_Tile_Construction_Platform_PointwiseUniversalReduction_joint_sender_material
import Theorems.hex_d6.hex_14.Thm_Tile_Construction_Passes_Cbp_InstalledContracts_residueAbsorption
import Theorems.hex_29.hex_d9.Thm_Tile_Construction_Orientation_Certificate_orientation
import Theorems.hex_eb.hex_06.Thm_Tile_Construction_Platform_PointwiseUniversalReduction_colored_one_step
import Theorems.hex_31.hex_0e.Thm_Tile_Construction_Travel_TrvCodebook_codebook
import Theorems.hex_5c.hex_cb.Thm_Tile_Construction_Passes_Cbp_InstalledContracts_headerClosures
import Definitions.hex_95.hex_3b.Def_Tile_Construction_Passes_Cbp_RawCbpCorrect
import Theorems.hex_c2.hex_39.Thm_Tile_Construction_Invariant_CleanRoot_finite_clean_and_root_ownership

set_option autoImplicit false

namespace Tile.Construction.Platform.CanonicalCertificate

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.DecoderWitness

open Tile.Construction.Prefix.Source Tile.Construction.Passes.Cbp.Adm0

open Tile.Construction.Platform.Semantics

universe u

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

/-- The certificate constructor used by the installed semantic assembly.
Its fiber projection is definitionally the supplied family. -/
def certificateOfSemantics
    (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1)
    (hcommit : RepresentationCommitSound.CommitAttachable
      (representation code hcode hseed) Tile.Construction.Encoding.GridLayout.slice
      (simulator code hcode hseed) (code.system hcode))
    (hclean : ∀ source : (simulator code hcode hseed).State,
      (simulator code hcode hseed).FiniteProduces
        (simulator code hcode hseed).seedState source →
      (representation code hcode hseed).MapsCleanly
        Tile.Construction.Encoding.GridLayout.slice source.1)
    (fibers : CanonicalFiberFamily
      (representation code hcode hseed) Tile.Construction.Encoding.GridLayout.slice
      (simulator code hcode hseed) (code.system hcode))
    (hmoves : FiniteEnvelopeMoves code hcode hseed) :
    CanonicalSimulationCertificate
      (representation code hcode hseed) Tile.Construction.Encoding.GridLayout.slice
      (simulator code hcode hseed) (code.system hcode) := by
  have hM1 :=
    RepresentationCommitSound.paperOneStepCommitSound_of_commitAttachable
      (representation code hcode hseed) Tile.Construction.Encoding.GridLayout.slice
      (simulator code hcode hseed) (code.system hcode) hcommit
  have hsound :=
    Tile.Simulation.Simulation.representedImageSound_of_paperOneStepCommitSound
      (Tile.Construction.Platform.Semantics.decodedSeed code hcode hseed) hM1
  exact {
    image_sound := hsound
    terminal_sound := terminal_sound_of_openFrontier hsound
      (Tile.Construction.Platform.Semantics.openFrontier_of_finiteEnvelope code hcode hseed hmoves)
    clean := Tile.Construction.Platform.Semantics.clean_of_finite code hcode hseed hclean
    follows := Tile.Simulation.Simulation.follows_of_paperOneStepCommitSound
      (Tile.Construction.Platform.Semantics.decodedSeed code hcode hseed) hM1
    fibers := fibers }

/-- The ledger construction before its certificate is packaged pointwise. -/
def assembled
    (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (h1 : code.temperature = 1) (hseed : code.seed.length = 1) :
    Σ' cert : CanonicalSimulationCertificate
        (representation code hcode hseed) Tile.Construction.Encoding.GridLayout.slice
        (simulator code hcode hseed) (code.system hcode),
      CanonicalReseedInvariant
        (representation code hcode hseed) Tile.Construction.Encoding.GridLayout.slice
        (simulator code hcode hseed) (code.system hcode) cert.fibers := by
  let orientationCertificate :
      Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Certificate :=
    Classical.choose Tile.Construction.Orientation.Certificate.orientation
  have valid : Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Valid
      orientationCertificate :=
    Classical.choose_spec Tile.Construction.Orientation.Certificate.orientation
  have residue : Tile.Construction.Platform.StaticContracts.InstalledCbp.ResidueAbsorption :=
    Tile.Construction.Passes.Cbp.InstalledContracts.residueAbsorption
  have headers : Tile.Construction.Platform.StaticContracts.InstalledCbp.HeaderClosures :=
    Tile.Construction.Passes.Cbp.InstalledContracts.headerClosures
  have authenticated := Tile.Construction.Platform.PointwiseUniversalReduction.joint_sender_material
      orientationCertificate valid
    Tile.Construction.Passes.Cbp.RawCbpCorrect.source_prefix_correct
        Tile.Construction.Passes.Cbp.InstalledContracts.installedHeaderFacts
        Tile.Construction.Passes.Cbp.Keys.liveKeyTables headers
    residue Tile.Construction.Passes.Lift.LftCodebook.codebook
        Tile.Construction.Travel.TrvCodebook.codebook code hcode h1 hseed
  have cleanRoots := Tile.Construction.Invariant.CleanRoot.finite_clean_and_root_ownership
      orientationCertificate valid
    Tile.Construction.Passes.Cbp.RawCbpCorrect.source_prefix_correct
        Tile.Construction.Passes.Cbp.InstalledContracts.installedHeaderFacts
        Tile.Construction.Passes.Cbp.Keys.liveKeyTables headers
    residue Tile.Construction.Passes.Lift.LftCodebook.codebook
        Tile.Construction.Travel.TrvCodebook.codebook code hcode h1 hseed authenticated
  have commit : RepresentationCommitSound.CommitAttachable (representation code hcode hseed)
      Tile.Construction.Encoding.GridLayout.slice (simulator code hcode hseed)
          (code.system hcode) := by
    intro before after event beforeProduced x tile wasNone isSome alpha alphaProduced image_eq
    have step : (simulator code hcode hseed).OneStep before after := by
      refine ⟨event.position,event.tile,event.canAttach.1,event.canAttach.2.1,?_⟩
      exact RepresentationCommitSound.event_after_val (simulator code hcode hseed) event
    have afterProduced : (simulator code hcode hseed).Producible after :=
      beforeProduced.trans _ (System.FiniteProduces.toProduces _
          (Relation.ReflTransGen.single step))
    obtain ⟨history⟩ := SourceHistory.nonempty_of_producible afterProduced
    obtain ⟨raw,ancestry,⟨materials⟩⟩ := authenticated after history
    exact Tile.Construction.Transport.ReceiverGeometry.first_decode_legality orientationCertificate
        valid
      Tile.Construction.Passes.Cbp.RawCbpCorrect.source_prefix_correct
          Tile.Construction.Passes.Cbp.InstalledContracts.installedHeaderFacts
          Tile.Construction.Passes.Cbp.Keys.liveKeyTables headers
      residue Tile.Construction.Passes.Lift.LftCodebook.codebook
          Tile.Construction.Travel.TrvCodebook.codebook code hcode h1 hseed
      event beforeProduced history raw ancestry materials x tile wasNone isSome
      alpha alphaProduced image_eq
  have clean : ∀ source : (simulator code hcode hseed).State,
      (simulator code hcode hseed).FiniteProduces (simulator code hcode hseed).seedState source →
      (representation code hcode hseed).MapsCleanly Tile.Construction.Encoding.GridLayout.slice
          source.1 := by
    intro source produced
    obtain ⟨history⟩ := SourceHistory.nonempty_of_producible
      (System.FiniteProduces.toProduces _ produced)
    obtain ⟨raw,ancestry,⟨materials⟩⟩ := authenticated source history
    exact (cleanRoots source history raw ancestry materials).2 produced
  have extension : RelativeExtension code hcode hseed :=
      Tile.Construction.Platform.PointwiseUniversalReduction.relative_extension
      orientationCertificate valid
    Tile.Construction.Passes.Cbp.RawCbpCorrect.source_prefix_correct
        Tile.Construction.Passes.Cbp.InstalledContracts.installedHeaderFacts
        Tile.Construction.Passes.Cbp.Keys.liveKeyTables headers
    residue Tile.Construction.Passes.Lift.LftCodebook.codebook
        Tile.Construction.Travel.TrvCodebook.codebook code hcode h1 hseed
    authenticated cleanRoots commit
  have hse : CertifiedSteps.HSE (LineageCertificate code hcode hseed)
      (@LineageEmb code hcode hseed) :=
          Tile.Construction.Tower.HseExtraction.hereditary_safe_extraction orientationCertificate
          valid
    Tile.Construction.Passes.Cbp.RawCbpCorrect.source_prefix_correct
        Tile.Construction.Passes.Cbp.InstalledContracts.installedHeaderFacts
        Tile.Construction.Passes.Cbp.Keys.liveKeyTables headers
    residue Tile.Construction.Passes.Lift.LftCodebook.codebook
        Tile.Construction.Travel.TrvCodebook.codebook code hcode h1 hseed
    extension cleanRoots commit
  have step : CertifiedSteps.Step (LineageCertificate code hcode hseed)
      (@LineageEmb code hcode hseed) :=
          Tile.Construction.Platform.PointwiseUniversalReduction.colored_one_step
          orientationCertificate valid
    Tile.Construction.Passes.Cbp.RawCbpCorrect.source_prefix_correct
        Tile.Construction.Passes.Cbp.InstalledContracts.installedHeaderFacts
        Tile.Construction.Passes.Cbp.Keys.liveKeyTables headers
    residue Tile.Construction.Passes.Lift.LftCodebook.codebook
        Tile.Construction.Travel.TrvCodebook.codebook code hcode h1 hseed extension hse
  have tower : CertifiedSteps.Tower (LineageCertificate code hcode hseed)
      (@LineageEmb code hcode hseed) := Tile.Construction.Tower.Sites.coherent_tower cleanRoots
  let family := Tile.Construction.Platform.Semantics.canonical_of_certified_steps
    (LineageCertificate code hcode hseed) (@LineageEmb code hcode hseed)
    (seedLineage code hcode hseed) (fun certificate => certificate.typed) step hse tower
  have moves := Tile.Construction.Platform.PointwiseUniversalReduction.finite_envelope_move
      orientationCertificate valid
    Tile.Construction.Passes.Cbp.RawCbpCorrect.source_prefix_correct
        Tile.Construction.Passes.Cbp.InstalledContracts.installedHeaderFacts
        Tile.Construction.Passes.Cbp.Keys.liveKeyTables headers
    residue Tile.Construction.Passes.Lift.LftCodebook.codebook
        Tile.Construction.Travel.TrvCodebook.codebook code hcode h1 hseed
    authenticated cleanRoots commit
  exact ⟨certificateOfSemantics code hcode hseed
    commit clean family.1 moves, family.2⟩

attribute [local irreducible] assembled

/-- The canonical certificate for the exact installed simulator and decoder. -/
def certificate
    (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (h1 : code.temperature = 1) (hseed : code.seed.length = 1) :
    CanonicalSimulationCertificate
      (Tile.Construction.Tower.History.representation code hcode hseed)
          Tile.Construction.Encoding.GridLayout.slice
      (Tile.Construction.Tower.History.simulator code hcode hseed) (code.system hcode) :=
  (assembled code hcode h1 hseed).1

end

end Tile.Construction.Platform.CanonicalCertificate


