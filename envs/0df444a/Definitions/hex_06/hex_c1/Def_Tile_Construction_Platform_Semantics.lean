-- Prove2me | Definitions.hex_06.hex_c1.Def_Tile_Construction_Platform_Semantics
-- name    : Tile_Construction_Platform_Semantics
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T14:20:51.236806+00:00
-- url     : https://prove2.me/theorems/06c1dffd-f7ec-46a2-b782-98f18a609e9d
-- title:
--   Tile.Construction.Platform.Semantics
-- statement:
--   Generic certified-step/CFF and world-free fixed-envelope adapters at the repaired.
--
--   Definition layer of module `Tile.Construction.Platform.Semantics` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim. It imports the statement(s) of `Tile_Construction_Platform_Construction_seed_represented`, which must be Proved before it is published.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Platform/Semantics.lean

import Definitions.hex_25.hex_ea.Def_Tile_Construction_Tower_PredSeams_grp
import Definitions.hex_16.hex_0c.Def_Tile_Simulation_FrontierLiveness
import Definitions.hex_b8.hex_86.Def_Tile_Blocks_Clean_part2
import Theorems.hex_70.hex_55.Thm_Tile_Construction_Platform_Construction_seed_represented
import Definitions.hex_98.hex_e5.Def_Tile_Simulation_CanonicalPointwise
import Definitions.hex_e6.hex_91.Def_Tile_Simulation_RepresentationCommitSound

set_option autoImplicit false

namespace Tile.Construction.Platform.Semantics

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History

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

namespace CertifiedSteps

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

variable (C : (simulator code hcode hseed).State → (code.system hcode).State → Type)

variable (Emb : ∀ {G H : (simulator code hcode hseed).State}
  {alpha beta : (code.system hcode).State}, C G alpha → C H beta → Type)

/-- One certified finite lift retains the chosen source certificate and
its occurrence/dependency embedding. M3 §6's one-target-step theorem. -/
structure Advance {source : (simulator code hcode hseed).State}
    {alpha beta : (code.system hcode).State} (certificate : C source alpha) where
  finish : (simulator code hcode hseed).State
  nextCertificate : C finish beta
  produces : (simulator code hcode hseed).FiniteProduces source finish
  preserves : Emb certificate nextCertificate

/-- HSE retains the given certificate inside the requested physical
interval; it does not replace it by an unrelated history of the endpoint. -/
structure Core {source : (simulator code hcode hseed).State}
    {alpha beta : (code.system hcode).State} (certificate : C source alpha)
    (realization : (simulator code hcode hseed).State) where
  core : (simulator code hcode hseed).State
  coreCertificate : C core beta
  before : (simulator code hcode hseed).Produces source core
  after : (simulator code hcode hseed).Produces core realization
  preserves : Emb certificate coreCertificate

/-- The finite-choice producer quantifies over every chosen certificate,
also at infinite source assemblies. It is a proposition about finite lifts. -/
def Step : Prop :=
  ∀ {source : (simulator code hcode hseed).State}
    {alpha beta : (code.system hcode).State},
    (code.system hcode).Producible alpha → (code.system hcode).OneStep alpha beta →
    (certificate : C source alpha) → Nonempty (Advance C Emb (beta := beta) certificate)

/-- The base-relative extraction producer has the full interval quantifier
of M3 §4, with no finite-base restriction. -/
def HSE : Prop :=
  ∀ {source realization : (simulator code hcode hseed).State}
    {alpha beta : (code.system hcode).State},
    (code.system hcode).Producible alpha → (certificate : C source alpha) →
    (code.system hcode).Produces alpha beta →
    (simulator code hcode hseed).Produces source realization →
    (representation code hcode hseed).represented Tile.Construction.Encoding.GridLayout.slice
        realization.1 = beta.1 →
    Nonempty (Core C Emb (beta := beta) certificate realization)

/-- Only a tower carrying its actual adjacent old-record-preserving
embeddings is admitted. The union supplies one certificate extending every
stage. No closure of independently chosen `Nonempty C` boundaries is assumed.
For the fixed lineage embedding these are coherent dependency inclusions;
absolute total birth orders may be rescheduled. M3 §5. -/
def Tower : Prop :=
  ∀ {alpha : (code.system hcode).State} (run : (code.system hcode).OmegaSequence alpha)
    {source : (simulator code hcode hseed).State}
    (chain : (simulator code hcode hseed).FiniteBlockChain source)
    (certificates : ∀ n, C (chain.boundary n) (run.state n))
    (embeddings : ∀ n, Emb (certificates n) (certificates (n+1)))
    (finish : (simulator code hcode hseed).State), finish.1 = chain.limitRaw →
    ∃ certificate : C finish (run.limitState (code.system hcode)),
      ∀ n, Nonempty (Emb (certificates n) certificate)

/-- Finite iteration keeps the chosen certificate at each boundary. -/
theorem liftFinite (hstep : Step C Emb)
    {alpha beta : (code.system hcode).State} (halpha : (code.system hcode).Producible alpha)
    (hab : (code.system hcode).FiniteProduces alpha beta)
    {source : (simulator code hcode hseed).State} (certificate : C source alpha) :
    ∃ finish : (simulator code hcode hseed).State,
      (simulator code hcode hseed).FiniteProduces source finish ∧ Nonempty (C finish beta) := by
  change Relation.ReflTransGen (code.system hcode).OneStep alpha beta at hab
  induction hab with
  | refl => exact ⟨source,Relation.ReflTransGen.refl,⟨certificate⟩⟩
  | tail hprefix hnext ih =>
    obtain ⟨middle,leading,⟨middleCertificate⟩⟩ := ih
    obtain ⟨advance⟩ := hstep
      (halpha.trans (code.system hcode)
        (System.FiniteProduces.toProduces (code.system hcode) hprefix)) hnext middleCertificate
    exact ⟨advance.finish,leading.trans advance.produces,⟨advance.nextCertificate⟩⟩

/-- Dependent choice carries the actual certificate and the same embedding
as the finite patch. The physical chain permits empty patches and an infinite
starting assembly; its certified union is precisely the tower theorem. -/
theorem liftOmega (hstep : Step C Emb) (htower : Tower C Emb)
    {alpha : (code.system hcode).State} (halpha : (code.system hcode).Producible alpha)
    (run : (code.system hcode).OmegaSequence alpha)
    {source : (simulator code hcode hseed).State} (certificate : C source alpha) :
    ∃ finish : (simulator code hcode hseed).State,
      (simulator code hcode hseed).Produces source finish ∧
        Nonempty (C finish (run.limitState (code.system hcode))) := by
  classical
  let Node (n : Nat) := Σ state : (simulator code hcode hseed).State, C state (run.state n)
  have initialCertificate : C source (run.state 0) := by
    simpa only [run.start] using certificate
  have next_exists (n : Nat) (node : Node n) :
      Nonempty (Advance C Emb (beta := run.state (n+1)) node.2) :=
    hstep (halpha.trans (code.system hcode)
      (System.FiniteProduces.toProduces (code.system hcode) (run.finiteProduces_state n)))
      (run.step n) node.2
  let next (n : Nat) (node : Node n) := Classical.choice (next_exists n node)
  let nodes : ∀ n, Node n :=
    Nat.rec ⟨source,initialCertificate⟩
      (fun n node => ⟨(next n node).finish,(next n node).nextCertificate⟩)
  let chain : (simulator code hcode hseed).FiniteBlockChain source := {
    boundary := fun n => (nodes n).1
    boundary_zero := rfl
    block := fun n => (next n (nodes n)).produces }
  have embeddings : ∀ n, Emb ((nodes n).2) ((nodes (n+1)).2) :=
    fun n => (next n (nodes n)).preserves
  obtain ⟨finish,produces,limit_eq⟩ := chain.exists_produces_limit
  obtain ⟨finishCertificate,preserves⟩ := htower run chain (fun n => (nodes n).2)
    embeddings finish limit_eq
  exact ⟨finish,produces,⟨finishCertificate⟩⟩

/-- Broad target continuations use the same fixed family of certificates. -/
theorem lift (hstep : Step C Emb) (htower : Tower C Emb)
    {alpha beta : (code.system hcode).State} (halpha : (code.system hcode).Producible alpha)
    (hab : (code.system hcode).Produces alpha beta)
    {source : (simulator code hcode hseed).State} (certificate : C source alpha) :
    ∃ finish : (simulator code hcode hseed).State,
      (simulator code hcode hseed).Produces source finish ∧ Nonempty (C finish beta) := by
  rcases hab with finite | ⟨run,rfl⟩
  · obtain ⟨finish,produces,certificate⟩ := liftFinite C Emb hstep halpha finite certificate
    exact ⟨finish,System.FiniteProduces.toProduces _ produces,certificate⟩
  · exact liftOmega C Emb hstep htower halpha run certificate

end CertifiedSteps

/-- M3 §§5--6.1: derive the hereditary canonical family and its interval
invariant from coherent certified lifts. `C` and `Emb` are local adapter
parameters; the installed headline must instantiate the concrete lineage
certificate and dependency embedding, not leave either as open data. -/
noncomputable def canonical_of_certified_steps
    {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
    (C : (simulator code hcode hseed).State → (code.system hcode).State → Type)
    (Emb : ∀ {G H : (simulator code hcode hseed).State}
      {alpha beta : (code.system hcode).State}, C G alpha → C H beta → Type)
    (seedCertificate : C (simulator code hcode hseed).seedState (code.system hcode).seedState)
    (typed : ∀ {source alpha}, C source alpha →
      (simulator code hcode hseed).Producible source ∧
        (representation code hcode hseed).represented Tile.Construction.Encoding.GridLayout.slice
            source.1 = alpha.1)
    (hstep : CertifiedSteps.Step C Emb) (hhse : CertifiedSteps.HSE C Emb)
    (htower : CertifiedSteps.Tower C Emb) :
    Σ' fibers : CanonicalFiberFamily (representation code hcode hseed)
        Tile.Construction.Encoding.GridLayout.slice
        (simulator code hcode hseed) (code.system hcode),
      CanonicalReseedInvariant (representation code hcode hseed)
          Tile.Construction.Encoding.GridLayout.slice
        (simulator code hcode hseed) (code.system hcode) fibers := by
  let fibers : CanonicalFiberFamily (representation code hcode hseed)
      Tile.Construction.Encoding.GridLayout.slice
      (simulator code hcode hseed) (code.system hcode) := {
    reps := fun alpha => {source | Nonempty (C source alpha)}
    inhabited := by
      intro alpha halpha
      obtain ⟨finish,produces,certificate⟩ := CertifiedSteps.lift C Emb hstep htower
        (code.system hcode).seed_producible halpha seedCertificate
      exact ⟨finish,certificate⟩
    typed := by
      intro alpha halpha source hsource
      obtain ⟨certificate⟩ := hsource
      exact typed certificate
    forward := by
      intro alpha beta halpha hab source hsource
      obtain ⟨certificate⟩ := hsource
      obtain ⟨finish,produces,finishCertificate⟩ :=
        CertifiedSteps.lift C Emb hstep htower halpha hab certificate
      exact ⟨finish,finishCertificate,produces⟩
    cofinal := by
      intro alpha realization halpha hrealization hdecode
      obtain ⟨core⟩ := hhse (code.system hcode).seed_producible seedCertificate
        halpha hrealization hdecode
      exact ⟨core.core,⟨core.coreCertificate⟩,core.after⟩ }
  refine ⟨fibers,?_⟩
  constructor
  intro alpha beta source realization halpha hsource hab hproduces hdecode
  obtain ⟨certificate⟩ := hsource
  obtain ⟨core⟩ := hhse halpha certificate hab hproduces hdecode
  exact ⟨core.core,⟨core.coreCertificate⟩,core.before,core.after⟩

/-- M4 finite-envelope theorem, `docs/r5-m4-proof.md:33–41,173–185`.
The envelope is fixed by target site and native scale, before choosing a move. -/
def FiniteEnvelopeMoves (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) : Prop :=
  ∀ st : (simulator code hcode hseed).State,
    (simulator code hcode hseed).FiniteProduces (simulator code hcode hseed).seedState st →
    ∀ (y : Position 2) (t : TileType 2 (GluePort code.Label)),
      Tile.Construction.Model.Witness.RawDemand (representation code hcode hseed)
          Tile.Construction.Encoding.GridLayout.slice
        (code.system hcode) st.1 y t →
      ∃ (p : Position 3) (tile : TileType 3 (GluePort String)),
        p ∈ Tile.Construction.Model.Witness.demandCells (Tile.Construction.Model.Repr.blockScale
            code.tiles.length) Tile.Construction.Encoding.GridLayout.slice y ∧
          (simulator code hcode hseed).CanAttach st p tile

/-- The proved physical seed supplies M0's decoded-seed witness. -/
theorem decodedSeed (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) :
    ConstructiveImageSound.DecodedSeedWitness (representation code hcode hseed)
      Tile.Construction.Encoding.GridLayout.slice (simulator code hcode hseed)
          (code.system hcode) :=
  ⟨(code.system hcode).seedState,System.seed_producible _,
    (Tile.Construction.Platform.Construction.seed_represented code hcode hseed 0 []).symm⟩

/-- M2 omega closure, `docs/r5-m1m2-proof.md:328–338`: finite clean
mapping passes to the immutable union through the existing clean-limit theorem. -/
theorem clean_of_finite (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1)
    (hfinite : ∀ st : (simulator code hcode hseed).State,
      (simulator code hcode hseed).FiniteProduces (simulator code hcode hseed).seedState st →
      (representation code hcode hseed).MapsCleanly Tile.Construction.Encoding.GridLayout.slice
          st.1)
    (st : (simulator code hcode hseed).State)
    (hst : (simulator code hcode hseed).Producible st) :
    (representation code hcode hseed).MapsCleanly Tile.Construction.Encoding.GridLayout.slice
        st.1 := by
  rcases hst with hfin | ⟨run,rfl⟩
  · exact hfinite st hfin
  · exact (representation code hcode hseed).mapsCleanly_limit
      Tile.Construction.Encoding.GridLayout.slice
      (run.toOmegaChain (simulator code hcode hseed))
      (fun n => hfinite (run.state n) (run.finiteProduces_state n))

/-- M4 omega step, `docs/r5-m4-proof.md:187–193`: this uses only the
fixed finite envelope, with no service-world or scheduling hypothesis. -/
theorem openFrontier_of_finiteEnvelope (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) (hfinite : FiniteEnvelopeMoves code hcode hseed) :
    OpenFrontierIsLive (representation code hcode hseed) Tile.Construction.Encoding.GridLayout.slice
      (simulator code hcode hseed) (code.system hcode) := by
  intro source hsource alpha _halpha himage y t hcan
  have hdemand : Tile.Construction.Model.Witness.RawDemand (representation code hcode hseed)
      Tile.Construction.Encoding.GridLayout.slice
      (code.system hcode) source.1 y t := by
    unfold Tile.Construction.Model.Witness.RawDemand
    rw [← himage]
    exact hcan
  rcases hsource with hfin | ⟨run,rfl⟩
  · obtain ⟨p,tile,_,hmove⟩ := hfinite source hfin y t hdemand
    exact ⟨p,tile,hmove⟩
  · exact Tile.Construction.Model.Witness.omega_move_of_finiteDemandMoves
      (representation code hcode hseed)
      Tile.Construction.Encoding.GridLayout.slice (code.system hcode)
      (Tile.Construction.Model.Witness.demandCells (Tile.Construction.Model.Repr.blockScale
          code.tiles.length) Tile.Construction.Encoding.GridLayout.slice)
      hfinite run y t hdemand

/-- The source-independent final chain of LEAN-MAP §1: physical first-decode
legality gives relative M1, M2 is closed at omega, the hereditary family gives
Models, and fixed-envelope M4 gives terminal soundness. -/
def canonical_of_semantics (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1)
    (hcommit : RepresentationCommitSound.CommitAttachable (representation code hcode hseed)
      Tile.Construction.Encoding.GridLayout.slice (simulator code hcode hseed) (code.system hcode))
    (hclean : ∀ st : (simulator code hcode hseed).State,
      (simulator code hcode hseed).FiniteProduces (simulator code hcode hseed).seedState st →
      (representation code hcode hseed).MapsCleanly Tile.Construction.Encoding.GridLayout.slice
          st.1)
    (fibers : CanonicalFiberFamily (representation code hcode hseed)
        Tile.Construction.Encoding.GridLayout.slice
      (simulator code hcode hseed) (code.system hcode))
    (hHSE : CanonicalReseedInvariant (representation code hcode hseed)
        Tile.Construction.Encoding.GridLayout.slice
      (simulator code hcode hseed) (code.system hcode) fibers)
    (hfinite : FiniteEnvelopeMoves code hcode hseed) :
    CanonicalPointwiseSimulation Tile.Construction.Platform.Platform.platform 1
        Tile.Construction.Encoding.GridLayout.slice (code.packed hcode) := by
  have hM1 := RepresentationCommitSound.paperOneStepCommitSound_of_commitAttachable
    (representation code hcode hseed) Tile.Construction.Encoding.GridLayout.slice
        (simulator code hcode hseed)
    (code.system hcode) hcommit
  have hsound := Tile.Simulation.Simulation.representedImageSound_of_paperOneStepCommitSound
    (decodedSeed code hcode hseed) hM1
  let cert : CanonicalSimulationCertificate (representation code hcode hseed)
      Tile.Construction.Encoding.GridLayout.slice
      (simulator code hcode hseed) (code.system hcode) := {
    image_sound := hsound
    terminal_sound := terminal_sound_of_openFrontier hsound
      (openFrontier_of_finiteEnvelope code hcode hseed hfinite)
    clean := clean_of_finite code hcode hseed hclean
    follows := Tile.Simulation.Simulation.follows_of_paperOneStepCommitSound
        (decodedSeed code hcode hseed) hM1
    fibers := fibers }
  have hprogrammed : Tile.Construction.Platform.Platform.platform.ProgramsAt 1
      (simulator code hcode hseed) := by
    unfold simulator Tile.Construction.Platform.Construction.simulator
    exact (data code hcode hseed).programmed
  exact CanonicalPointwiseSimulation.ofCertificate
    (simulator := simulator code hcode hseed) (R := representation code hcode hseed)
    (target := code.packed hcode) hprogrammed cert hHSE

end

end Tile.Construction.Platform.Semantics


