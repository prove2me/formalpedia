-- Prove2me | Definitions.hex_7c.hex_d3.Def_AdaptiveRefresh_Main_Reduction_SchedulerDenseBoundariesBatch
-- name    : AdaptiveRefresh_Main_Reduction_SchedulerDenseBoundariesBatch
-- status  : Definition
-- author  : @diandian
-- created : 2026-12-16T23:51:57.405987+00:00
-- url     : https://prove2.me/theorems/7cd36d1d-bebd-5a4e-a03f-0414eef336bf
-- title:
--   Initial replay, publication boundaries, and dense scheduler execution
-- statement:
--   State the first report's replay entry, the certified exits before publication, and the installed scheduler execution path.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_48.hex_b7.Def_AdaptiveRefresh_Main_Reduction_SchedulerInstalledRunsBatch
import Definitions.hex_ab.hex_84.Def_AdaptiveRefresh_Main_Reduction_SchedulerCheckpointBatch
import Definitions.hex_8a.hex_ff.Def_AdaptiveRefresh_Main_Reduction_SchedulerProbabilityBatch
import Definitions.hex_7c.hex_02.Def_AdaptiveRefresh_Main_Reduction_SchedulerReplayFrameBatch
import Definitions.hex_f5.hex_f2.Def_AdaptiveRefresh_Main_Reduction_SchedulerLedgerInvariant
import Definitions.hex_b6.hex_af.Def_AdaptiveRefresh_Main_Reduction_SchedulerCalibration
import Definitions.hex_5b.hex_41.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReportProgram
import Definitions.hex_dc.hex_cb.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReplayInput
import Definitions.hex_f4.hex_75.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialBackup
import Definitions.hex_3c.hex_f2.Def_AdaptiveRefresh_Main_Reduction_SchedulerPassInvariant
import Definitions.hex_9f.hex_be.Def_AdaptiveRefresh_Main_Reduction_SchedulerChildCheckpoints
import Definitions.hex_94.hex_20.Def_AdaptiveRefresh_Main_Reduction_PieceBatches
import Definitions.hex_40.hex_8b.Def_AdaptiveRefresh_Main_Reduction_SchedulerCompiler
import Definitions.hex_9f.hex_e8.Def_AdaptiveRefresh_Main_Reduction_SchedulerChildContexts
import Definitions.hex_db.hex_c8.Def_AdaptiveRefresh_Main_Reduction_ChildRegisters
import Definitions.hex_d9.hex_1d.Def_AdaptiveRefresh_Main_Reduction_ChildCompiler
import Definitions.hex_1f.hex_6f.Def_AdaptiveRefresh_Main_Reduction_SchedulerEditDispatch
import Definitions.hex_da.hex_64.Def_AdaptiveRefresh_Main_Reduction_SchedulerMemory
import Definitions.hex_5e.hex_f8.Def_AdaptiveRefresh_Main_Reduction_SchedulerChildMetadata
import Definitions.hex_e1.hex_e5.Def_AdaptiveRefresh_Main_Reduction_SchedulerCoordinatorLayout
import Definitions.hex_ac.hex_1e.Def_AdaptiveRefresh_Main_Reduction_SchedulerYieldGuards
import Definitions.hex_e1.hex_47.Def_AdaptiveRefresh_Main_Reduction_SchedulerParameters
import Definitions.hex_a6.hex_85.Def_AdaptiveRefresh_Main_Reduction_SchedulerDenseTimeline
import Definitions.hex_3f.hex_2c.Def_AdaptiveRefresh_Main_Reduction_SchedulerLinkedProgram
import Definitions.hex_75.hex_d0.Def_AdaptiveRefresh_Main_Reduction_SchedulerPublicUpdate

section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
set_option linter.unusedVariables false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

structure BernsteinRootBufferFrame (buffer s t : ArithmeticState) : Prop where
  floor : t.nr 56 = s.nr 56
  metadata : t.nr 57 = s.nr 57
  descriptor : ∀ j : Fin 9, t.nm (metadataHead (atContext s 1)+j.val) =
    s.nm (metadataHead (atContext s 1)+j.val)
  input : ∀ j, 17 ≤ j → j ≤ 20 → ∀ i, buffer.nr j ≤ i → i < buffer.nr j+buffer.nr (j+4) →
    t.nm i = s.nm i ∧ t.rm i = s.rm i

theorem BernsteinRootBufferFrame.refl (buffer s : ArithmeticState) : BernsteinRootBufferFrame buffer s s :=
  ⟨rfl,rfl,fun _ => rfl,fun _ _ _ _ _ _ => ⟨rfl,rfl⟩⟩

structure BernsteinReplayRegisters (bits : ℕ) (first : Bool) (s : ArithmeticState) : Prop where
  floor : s.nr 56 = 32*2^bits
  descriptor : s.nr 57 = 8*2^bits
  logStride : s.nr 41 = 8*2^bits
  initializeTag : s.nr 63 = if first then 1 else 2

structure BernsteinReplayParameters (bits : ℕ) (first : Bool) (η : ℝ) (s : ArithmeticState) : Prop where
  registers : BernsteinReplayRegisters bits first s
  tolerance : s.rm (s.nr 57) = η
  inputBase : 18*2^bits ≤ s.nr 58

def bernsteinInitialized_firstReplaySpec {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    (C K samplingK d n m T slots limit strength maxBirth : ℕ)
    (decomposer : OnlineProgram) (ε η : ℝ) (B : ResourceBounds) (G : Graph)
    (S strategy : Strategy) (ω : BucketTape) (tapes : Fin (slots+1) → BucketTape)
    (rootSlot : 1 ≤ slots) (positive : 0 < n) (dense : n < m) (capacity : G.length ≤ m)
    (unit : UnweightedInput G) (limitPos : 2 ≤ limit)
    (configuredStrength : strength = samplingK*(capacityBits m)^2)
    (success : SuccessfulDecomposition decomposer C (schedulerConductance K m) n m T G strategy (tapes ⟨1,by omega⟩))
    (arena : ∀ rows : ℕ, (rows : ℝ) ≤ C*(schedulerConductance K m)⁻¹*(n+m+1)*logCapacity n^5 →
      limit+rows+2 ≤ 2^((d+1)*capacityBits m)) : Prop :=
    let P := bernsteinInitializedSchedulerProgram C K samplingK d decomposer
    let step := bernsteinRoutedStep slots P n m T ε G S
    let child := configurableAdditiveProgram 2000 2001
    let regs := schedulerRegisters decomposer child
    let entry := (schedulerInitializedPrefix C K d).length+(schedulerBootCode 0 samplingK 0).length
    let coordinator := entry+schedulerBodyLength decomposer+schedulerBodyLength child
    let loc := schedulerCoordinatorLocations coordinator (schedulerReturnTargets entry decomposer child)
      regs schedulerRetireHandler schedulerReconcileHandler
    let bits := (d+1)*capacityBits m
    let floor := 32*2^bits
    ∃ arrival childPC nativeTicks pieces first origin parked norm,
      let t := step^[arrival] (({G := G} : InteractionState),tapes)
      let report := readOutput (activeChildState t.1.machine childPC)
      let edits := initialSamplerEdits pieces
      ∃ ready : SchedulerPassInvariant regs loc.prepass childPC bits 1 floor report
          ⟨frameRecordCount edits,fun _ => 0,[]⟩ edits t.1,
          StoredChild regs (atContext origin 1) parked.machine ∧
            BernsteinReplayMemory true limit origin t.1.machine ∧
            BernsteinSamplerArchive strength maxBirth slots B η ready.pieces t.2 authority ∧
            t.1.outputs = [] ∧ t.1.G = G ∧ t.1.machine.nr 63 = 1 ∧
            (∃ source : BernsteinSourceYield decomposer n m T (schedulerConductance K m) G strategy (tapes ⟨1,by omega⟩) parked,
              source.tick = nativeTicks) ∧
            first.G = G ∧ parked.G = G ∧
            ValidDecomposition C (schedulerConductance K m) n m first.G (pieces.map PieceBatch.checkpoint) ∧
            Nonempty (BernsteinSourceContinuation decomposer n m T C (schedulerConductance K m) G strategy
              (tapes ⟨1,by omega⟩) parked pieces) ∧
            decodeEdits report.length report = some edits ∧
            applyPieceEdits [] edits = some ((edits.foldl advancePieceBatches []).map PieceBatch.checkpoint) ∧
            List.Forall₂ SamplerMatchesPiece pieces (edits.foldl advancePieceBatches []) ∧
            (∃ beforeRoot : BernsteinRootBuffers decomposer entry regs n m (schedulerConductance K m) G origin parked.machine,
              BernsteinRootBufferFrame beforeRoot.buffer origin t.1.machine ∧
              (∀ j, 17 ≤ j → j ≤ 20 → 18*2^bits ≤ beforeRoot.buffer.nr j) ∧
              BernsteinRootReservation beforeRoot.buffer (t.1.machine.nr 58)) ∧
            (∀ i < floor, t.1.machine.nm i = origin.nm i ∧ t.1.machine.rm i = origin.rm i) ∧
            t.2 = Function.update tapes (⟨1,by omega⟩ : Fin (slots+1))
              (fun i => tapes ⟨1,by omega⟩ (parked.history.2.2.length+i)) ∧
            parked.outputs = [first] ∧
            t.1.work ≤ (5*capacityBits m+28+(d+4+(4*bits+6)+8))+(64+8*bits+26*G.length)+
              (4*bits+18)*nativeTicks+2+(regs.length*(4*bits+11)+24+(2*(4*bits+6)+8)+3)+2+norm ∧
            norm ≤ 4*bits+24+7*(3*first.H.length+1)+((8*bits+54)*first.H.length+2)+
              7+((8*bits+60)*first.H.length+2)+7 ∧ frameRecordCount edits ≤ first.H.length ∧
            (nativeTicks : ℝ) ≤ C*(schedulerConductance K m)⁻¹*(n+m+1)*logCapacity n^5 ∧
            (first.H.length : ℝ) ≤ C*(schedulerConductance K m)⁻¹*(n+m+1)*logCapacity n^5 ∧
            origin.nm (contextAddress bits 1 (floor+childDataCell 0)) = first.H.length ∧
            BernsteinReplayRegisters bits true t.1.machine ∧ t.1.machine.nr 61 = 2*2^bits ∧
            t.1.machine.nr 58 = 18*2^bits+childInputCells n G.length ∧
            t.1.machine.rm (t.1.machine.nr 57) = schedulerAccuracy C (schedulerConductance K m) ε ∧
            t.1.machine.nr 59 = 2 ∧
            (∀ waypoint, schedulerChildEntry entry decomposer decomposer.length ≤ waypoint →
              waypoint < (bernsteinSchedulerProgram C K samplingK d decomposer true).length+4 →
              ∀ i < arrival,
              let q := (step^[i] (({G := G} : InteractionState),tapes)).1
              q.machine.pc = waypoint ∨ q ∈ schedulerDrawStates P → q.machine.nr 1 ≤ 1) ∧
            BernsteinSlotObservation P slots coordinator loc.child loc.resume n m T ε G S tapes
              ⟨1,by omega⟩ parked.history arrival ∧
            BernsteinReplayCalibrated bits floor strength t.1.machine

end AdaptiveRefresh.Main.Reduction
end

section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
set_option linter.unusedVariables false

open VehicleRoutingSurvey.Routing
open MeasureTheory
open scoped ENNReal

namespace AdaptiveRefresh.Main.Reduction

open private capacityLogFactor from Definitions.hex_e1.hex_47.Def_AdaptiveRefresh_Main_Reduction_SchedulerParameters

def bernsteinSlotCount (d m : ℕ) : ℕ := (max 2 m)^d-1

def bernsteinRootSlot (d m : ℕ) (positive : 1 ≤ d) : Fin (bernsteinSlotCount d m+1) := by
  have bound : 1 < (max 2 m)^d := by
    have grows : (max 2 m)^1 ≤ (max 2 m)^d :=
      Nat.pow_le_pow_right (show 0 < max 2 m by omega) positive
    have h : 2 ≤ (max 2 m)^d := (le_max_left 2 m).trans (by simpa only [pow_one] using grows)
    omega
  exact ⟨1,by unfold bernsteinSlotCount; omega⟩

noncomputable def BernsteinInitializedExecution : Prop :=
  ∀ (h : ℕ) (c : ℝ) (P : OnlineProgram) (C K : ℕ), 0 < c → 1 ≤ C → 1 ≤ K →
      let kappa : ℕ := ⌈(K : ℝ)*capacityLogFactor^4⌉₊
      let exponent : ℕ := C*kappa^3+3*h+24
      let d : ℕ := 2*exponent+2
      let confidence := c+1+(d : ℝ)
      ∀ samplingK : ℕ, 1 ≤ samplingK → ∀ sizeRate nativeRate : ℝ, 0 < sizeRate → 0 < nativeRate →
      (∀ labels m birth : ℕ, max 2 birth ≤ (max 2 m)^exponent → ∀ ε : ℝ, 0 < ε →
        let b := capacityBits (max 2 m)
        let samplerBounds := RAMImplementation.sampledTransferBounds (samplingK*b^2) ((b : ℝ)*confidence)
        let η := schedulerAccuracy C (schedulerConductance K m) ε
        let rate := ⌈nativeRate*logCapacity m^88*ε⁻¹^4⌉₊
        sizeBudget samplerBounds labels birth η ≤ sizeRate*logCapacity m^4*η⁻¹^2*labels ∧
        initBudget samplerBounds labels birth η ≤ (rate : ℝ)*(2+labels+birth) ∧
        ∀ j : ℕ, updateBudget samplerBounds birth j η ≤ (rate : ℝ)*(j+1)) →
      let child := configurableAdditiveProgram 2000 2001
      let entry := (schedulerInitializedPrefix C K d).length+(schedulerBootCode 0 samplingK 0).length
      let regs := schedulerRegisters P child
      let targets := schedulerReturnTargets entry P child
      let coord := entry+schedulerBodyLength P+schedulerBodyLength child
      let loc := schedulerCoordinatorLocations coord targets regs schedulerRetireHandler schedulerReconcileHandler
      let rate := 131072*(regs.length+targets.length+1 : ℕ)*((d+1 : ℝ)*capacityLogFactor+1)^2*(nativeRate+2)
      let B := bernsteinResourceBounds C K sizeRate (rate*(2*(C : ℝ)*kappa+1)) rate ((C : ℝ)*kappa^3) 99 90
      ∀ (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy),
        0 < n → n < m → 0 < ε → ε < 1/2 → ValidGraph n G → G.length ≤ m → WeightBound 0 n G →
        UnweightedInput G → T ≤ (n+m+2)^h → Measurable S →
        let slots := bernsteinSlotCount d m
        let root := bernsteinRootSlot d m (by dsimp [d]; omega)
        let φ := schedulerConductance K m
        let η := schedulerAccuracy C φ ε
        let A := sizeRate*logCapacity m^4*η⁻¹^2
        let program := bernsteinInitializedSchedulerProgram C K samplingK d P
        ∀ tapes : Fin (slots+1) → BucketTape,
          (∀ slot i, tapes slot i ∈ Set.Ico (0 : ℝ) 1) →
          SuccessfulDecomposition P C φ n m T G
            (schedulerInducedStrategy slots coord loc.child loc.resume program n m T ε G S tapes root) (tapes root) →
          (∀ slot, tapes ∉ bernsteinChildBad slots (entry+schedulerBodyLength P) coord loc.child loc.resume
            samplingK n m T program ε confidence η G S slot) →
          Nonempty (BernsteinFramePath slots program B C φ ε A n m T G S tapes)

end AdaptiveRefresh.Main.Reduction
end

section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
set_option linter.unusedVariables false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

structure BernsteinParkedReplay
    (P decomposer : OnlineProgram) (rootEntry : ℕ) (regs : List (Bool × ℕ))
    (slots pieceEntry n m T bits : ℕ) (first : Bool) (ε φ η : ℝ) (G : Graph)
    (S : Strategy) (full : Fin (slots+1) → BucketTape) (origin root : ArithmeticState)
    (time : ℕ) (s : InteractionState) (unread : Fin (slots+1) → BucketTape) where
  reach : BernsteinReplayReach P slots pieceEntry n m T ε G S full time s unread
  parameters : BernsteinReplayParameters bits first η s.machine
  saved : BernsteinRootBuffers decomposer rootEntry regs n m φ G origin root
  rootFrame : BernsteinRootBufferFrame saved.buffer origin s.machine
  inputAbove : ∀ j, 17 ≤ j → j ≤ 20 → 18*2^bits ≤ saved.buffer.nr j
  reservation : BernsteinRootReservation saved.buffer (s.machine.nr 58)

def Bernstein59ParkedAt
    (P decomposer : OnlineProgram) (rootEntry : ℕ) (regs : List (Bool × ℕ))
    (slots pieceEntry n m T bits : ℕ) (first : Bool) (ε φ η : ℝ) (G : Graph)
    (S : Strategy) (full : Fin (slots+1) → BucketTape) (origin root : ArithmeticState)
    (s : InteractionState) (unread : Fin (slots+1) → BucketTape) : Prop :=
  ∃ time, Nonempty (BernsteinParkedReplay P decomposer rootEntry regs slots pieceEntry n m T bits
    first ε φ η G S full origin root time s unread)

/-- A scan may visit the sampler entry only for an already allocated slot.
That local control fact and the certified preservation of bank descriptors
suffice to transport the entire parked-root invariant. -/

def bernstein59_boot_to_first_passSpec
    {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    (C K samplingK d n m T slots limit strength maxBirth : ℕ)
    (decomposer : OnlineProgram) (ε η : ℝ) (B : ResourceBounds) (G : Graph)
    (S strategy : Strategy) (full : Fin (slots+1) → BucketTape) (hasRoot : 1 ≤ slots) : Prop :=
    let P := bernsteinInitializedSchedulerProgram C K samplingK d decomposer
    let step := bernsteinRoutedStep slots P n m T ε G S
    let child := configurableAdditiveProgram 2000 2001
    let regs := schedulerRegisters decomposer child
    let entry := (schedulerInitializedPrefix C K d).length+(schedulerBootCode 0 samplingK 0).length
    let pieceEntry := entry+schedulerBodyLength decomposer
    let coordinator := pieceEntry+schedulerBodyLength child
    let loc := schedulerCoordinatorLocations coordinator (schedulerReturnTargets entry decomposer child)
      regs schedulerRetireHandler schedulerReconcileHandler
    let φ := schedulerConductance K m
    let bits := (d+1)*capacityBits m
    let floor := 32*2^bits
    ∃ arrival childPC nativeTicks pieces first origin parked normalizer,
      let t := step^[arrival] (({G := G} : InteractionState),full)
      let report := readOutput (activeChildState t.1.machine childPC)
      let edits := initialSamplerEdits pieces
      ∃ ready : SchedulerPassInvariant regs loc.prepass childPC bits 1 floor report
          ⟨frameRecordCount edits,fun _ => 0,[]⟩ edits t.1,
        BernsteinCheckpointTime P slots n m T ε G S full arrival t ∧
        Bernstein59ParkedAt P decomposer entry regs slots pieceEntry n m T bits true ε φ η G S full
          origin parked.machine t.1 t.2 ∧
        BernsteinReplayMemory true limit origin t.1.machine ∧
        BernsteinSamplerArchive strength maxBirth slots B η ready.pieces t.2 authority ∧
        t.1.outputs = [] ∧ t.1.G = G ∧
        (∃ yield : BernsteinSourceYield decomposer n m T φ G strategy (full ⟨1,by omega⟩) parked,
          yield.tick = nativeTicks) ∧
        first.G = G ∧ parked.G = G ∧ ValidDecomposition C φ n m first.G (pieces.map PieceBatch.checkpoint) ∧
        Nonempty (BernsteinSourceContinuation decomposer n m T C φ G strategy (full ⟨1,by omega⟩) parked pieces) ∧
        decodeEdits report.length report = some edits ∧
        applyPieceEdits [] edits = some ((edits.foldl advancePieceBatches []).map PieceBatch.checkpoint) ∧
        List.Forall₂ SamplerMatchesPiece pieces (edits.foldl advancePieceBatches []) ∧
        parked.outputs = [first] ∧
        t.1.work ≤ (5*capacityBits m+28+(d+4+(4*bits+6)+8))+(64+8*bits+26*G.length)+
          (4*bits+18)*nativeTicks+2+(regs.length*(4*bits+11)+24+(2*(4*bits+6)+8)+3)+2+normalizer ∧
        normalizer ≤ 4*bits+24+7*(3*first.H.length+1)+((8*bits+54)*first.H.length+2)+
          7+((8*bits+60)*first.H.length+2)+7 ∧
        frameRecordCount edits ≤ first.H.length ∧
        (nativeTicks : ℝ) ≤ C*φ⁻¹*(n+m+1)*logCapacity n^5 ∧
        (first.H.length : ℝ) ≤ C*φ⁻¹*(n+m+1)*logCapacity n^5 ∧
        origin.nm (contextAddress bits 1 (floor+childDataCell 0)) = first.H.length ∧
        t.1.machine.nr 59 = 2 ∧
        t.1.machine.nr 58 = 18*2^bits+childInputCells n G.length ∧
        (t.2 ⟨1,by omega⟩ = fun i => full ⟨1,by omega⟩ (parked.history.2.2.length+i)) ∧
        (∀ waypoint, schedulerChildEntry entry decomposer decomposer.length ≤ waypoint →
          waypoint < (bernsteinSchedulerProgram C K samplingK d decomposer true).length+4 →
          ∀ i < arrival,
          let q := (step^[i] (({G := G} : InteractionState),full)).1
          q.machine.pc = waypoint ∨ q ∈ schedulerDrawStates P → q.machine.nr 1 ≤ 1) ∧
        BernsteinSlotObservation P slots coordinator loc.child loc.resume n m T ε G S full
          ⟨1,by omega⟩ parked.history arrival ∧ BernsteinReplayCalibrated bits floor strength t.1.machine

end AdaptiveRefresh.Main.Reduction
end

section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
set_option linter.unusedVariables false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

open private publicationSnapshot from Definitions.hex_ab.hex_84.Def_AdaptiveRefresh_Main_Reduction_SchedulerCheckpointBatch

open private capacityLogFactor from Definitions.hex_e1.hex_47.Def_AdaptiveRefresh_Main_Reduction_SchedulerParameters

structure BernsteinReplayExit (replayEntry : ℕ) (regs : List (Bool × ℕ))
    (C φ ε A : ℝ) (B : ResourceBounds) (bits floor slots n m maxBirth strength childPC : ℕ)
    (s : InteractionState) (tapes : Fin (slots+1) → BucketTape)
    (authority : Option (ℕ → Strategy → BucketTape → Prop) := none) where
  report : Graph
  root : ArithmeticState
  pieces : List PieceBatch
  samplers : List PieceBatch
  cursor : SchedulerPassInvariant regs replayEntry childPC bits 1 floor report
    ⟨0,fun _ => 0,samplers⟩ [] s
  archive : BernsteinSamplerArchive strength maxBirth slots B (ε*φ^5/(2*C^2)) cursor.pieces tapes authority
  rootParked : (s.machine.nr 63 = 2 ∧ StoredChild regs (atContext s.machine 1) root) ∨
    (s.machine.nr 63 = 1 ∧ ∃ origin, StoredChild regs (atContext origin 1) root ∧
      SchedulerSavedInitialReport origin s.machine)
  related : List.Forall₂ SamplerMatchesPiece pieces samplers
  valid : ValidGraph n s.G
  cap : s.G.length ≤ m
  unit : UnweightedInput s.G
  decomposition : ValidDecomposition C φ n m s.G (pieces.map PieceBatch.checkpoint)
  uniformSize : ∀ labels cap, cap ≤ maxBirth → sizeBudget B labels cap (ε*φ^5/(2*C^2)) ≤ A*labels
  widthRoom : 3 ≤ 2^s.machine.nr 2
  outputRoom : 3*s.machine.nm 0 < s.machine.nr 56
  metadataRoom : ∀ b ∈ samplers,
    metadataHead (atContext s.machine (cursor.pieces.slot b.start.key))+9 ≤ s.machine.nr 56

abbrev Bernstein59ReplayFirst
    (P : OnlineProgram) (regs : List (Bool × ℕ)) (replayEntry : ℕ)
    (slots n m T bits floor maxBirth strength : ℕ)
    (ε C φ A : ℝ) (B samplerBounds : ResourceBounds) (G : Graph) (S : Strategy)
    (full : Fin (slots+1) → BucketTape)
    (authority : Option (ℕ → Strategy → BucketTape → Prop))
    (carry : Snapshot → Snapshot → BernsteinRoutedState slots → Prop) : Prop :=
  let step := bernsteinRoutedStep slots P n m T ε G S
  ∃ ticks childPC, let exit := step^[ticks] (({G := G} : InteractionState),full)
    let publishAt := step^[bernsteinReplayExitTicks exit.1.machine] exit
    Nonempty (BernsteinReplayExit replayEntry regs C φ ε A samplerBounds bits floor slots
      n m maxBirth strength childPC exit.1 exit.2 authority) ∧ exit.1.outputs = [] ∧
    ((exit.1.work+bernsteinReplayExitTicks exit.1.machine+1 : ℕ) : ℝ) ≤ initBudget B n m ε ∧
    carry (publicationSnapshot publishAt.1) (publicationSnapshot publishAt.1) (step publishAt)


abbrev Bernstein59ReplayUpdate
    (P : OnlineProgram) (regs : List (Bool × ℕ)) (replayEntry publishEntry : ℕ)
    (slots n m T bits floor maxBirth strength : ℕ)
    (ε C φ A : ℝ) (B samplerBounds : ResourceBounds) (G : Graph) (S : Strategy)
    (full : Fin (slots+1) → BucketTape)
    (authority : Option (ℕ → Strategy → BucketTape → Prop))
    (carry : Snapshot → Snapshot → BernsteinRoutedState slots → Prop) : Prop :=
  let step := bernsteinRoutedStep slots P n m T ε G S
  ∀ pre : OnlineProgram, pre.length = publishEntry → ∀ first previous state,
    BernsteinAfterPublication pre n m previous state.1 → carry first previous state →
    state.1.done = false → ValidGraph n state.1.G → state.1.G.length ≤ m → UnweightedInput state.1.G →
    ∀ add id u v, state.1.message = forwardedMessage add id u v 1 →
      state.1.outputs.length < T+1 ∧
      ∃ ticks childPC, let exit := step^[ticks] state
        let publishAt := step^[bernsteinReplayExitTicks exit.1.machine] exit
        Nonempty (BernsteinReplayExit replayEntry regs C φ ε A samplerBounds bits floor slots
          n m maxBirth strength childPC exit.1 exit.2 authority) ∧ exit.1.outputs = state.1.outputs ∧
        ((exit.1.work+bernsteinReplayExitTicks exit.1.machine+1 : ℕ) : ℝ)-first.work ≤
          updateBudget B m state.1.outputs.length ε ∧
        carry first (publicationSnapshot publishAt.1) (step publishAt)


structure Bernstein59ReplayBoundaries
    (P : OnlineProgram) (regs : List (Bool × ℕ)) (replayEntry publishEntry : ℕ)
    (slots n m T bits floor maxBirth strength : ℕ)
    (ε C φ A : ℝ) (B samplerBounds : ResourceBounds) (G : Graph) (S : Strategy)
    (full : Fin (slots+1) → BucketTape)
    (authority : Option (ℕ → Strategy → BucketTape → Prop))
    (carry : Snapshot → Snapshot → BernsteinRoutedState slots → Prop) : Prop where
  first : Bernstein59ReplayFirst P regs replayEntry slots n m T bits floor maxBirth strength ε C φ A B samplerBounds G S full authority carry
  update : Bernstein59ReplayUpdate P regs replayEntry publishEntry slots n m T bits floor maxBirth strength ε C φ A B samplerBounds G S full authority carry


noncomputable def Bernstein59InstalledPhase (later : Option Bool) : Prop :=
  ∀ (h : ℕ) (c : ℝ) (decomposer : OnlineProgram) (C K : ℕ), 0 < c → 1 ≤ C → 1 ≤ K →
    let kappa : ℕ := ⌈(K : ℝ)*capacityLogFactor^4⌉₊
    let exponent : ℕ := C*kappa^3+3*h+24
    let d : ℕ := 2*exponent+2
    let confidence := c+1+(d : ℝ)
    ∀ samplingK : ℕ, 1 ≤ samplingK → ∀ sizeRate nativeRate : ℝ, 0 < sizeRate → 0 < nativeRate →
    (∀ labels m birth : ℕ, max 2 birth ≤ (max 2 m)^exponent → ∀ ε : ℝ, 0 < ε →
      let b := capacityBits (max 2 m)
      let samplerBounds := RAMImplementation.sampledTransferBounds (samplingK*b^2) ((b : ℝ)*confidence)
      let η := schedulerAccuracy C (schedulerConductance K m) ε
      let rate := ⌈nativeRate*logCapacity m^88*ε⁻¹^4⌉₊
      sizeBudget samplerBounds labels birth η ≤ sizeRate*logCapacity m^4*η⁻¹^2*labels ∧
      initBudget samplerBounds labels birth η ≤ (rate : ℝ)*(2+labels+birth) ∧
      ∀ j : ℕ, updateBudget samplerBounds birth j η ≤ (rate : ℝ)*(j+1)) →
    let child := configurableAdditiveProgram 2000 2001
    let entry := (schedulerInitializedPrefix C K d).length+(schedulerBootCode 0 samplingK 0).length
    let regs := schedulerRegisters decomposer child
    let targets := schedulerReturnTargets entry decomposer child
    let coord := entry+schedulerBodyLength decomposer+schedulerBodyLength child
    let loc := schedulerCoordinatorLocations coord targets regs schedulerRetireHandler schedulerReconcileHandler
    let rate := 131072*(regs.length+targets.length+1 : ℕ)*((d+1 : ℝ)*capacityLogFactor+1)^2*(nativeRate+2)
    let B := bernsteinResourceBounds C K sizeRate (rate*(2*(C : ℝ)*kappa+1)) rate ((C : ℝ)*kappa^3) 99 90
    ∀ (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy),
      0 < n → n < m → 0 < ε → ε < 1/2 → ValidGraph n G → G.length ≤ m → WeightBound 0 n G →
      UnweightedInput G → T ≤ (n+m+2)^h → Measurable S →
      let slots := bernsteinSlotCount d m
      let root := bernsteinRootSlot d m (by dsimp [d]; omega)
      let φ := schedulerConductance K m
      let η := schedulerAccuracy C φ ε
      let A := sizeRate*logCapacity m^4*η⁻¹^2
      let program := bernsteinInitializedSchedulerProgram C K samplingK d decomposer
      ∀ full : Fin (slots+1) → BucketTape,
        (∀ slot i, full slot i ∈ Set.Ico (0 : ℝ) 1) →
        SuccessfulDecomposition decomposer C φ n m T G
          (schedulerInducedStrategy slots coord loc.child loc.resume program n m T ε G S full root) (full root) →
        (∀ slot, full ∉ bernsteinChildBad slots (entry+schedulerBodyLength decomposer) coord loc.child loc.resume
          samplingK n m T program ε confidence η G S slot) →
        let pieceEntry := entry+schedulerBodyLength decomposer
        let strength := samplingK*(capacityBits (max 2 m))^2
        let samplerBounds := RAMImplementation.sampledTransferBounds strength ((capacityBits (max 2 m) : ℝ)*confidence)
        let maxBirth := (max 2 m)^exponent
        let limit := maxBirth+2
         let bits : ℕ := (d+1)*capacityBits m
         let floor : ℕ := 32*2^bits
        let rootStrategy := schedulerInducedStrategy slots coord loc.child loc.resume program n m T ε G S full root
        let authority := some (bernsteinSamplerAuthority program slots coord loc.child loc.resume n m T ε G S full)
         let rootRate : ℕ := 128*(regs.length+targets.length+1)*(bits+1)
         let birthRate : ℕ := 1024*(regs.length+1)*(bits+1)^2*(⌈nativeRate*logCapacity m^88*ε⁻¹^4⌉₊+1)
         let eraseRate : ℕ := 2048*(regs.length+targets.length+1)*(bits+1)^2*(3*⌈nativeRate*logCapacity m^88*ε⁻¹^4⌉₊+1)
        let carry first previous (state : BernsteinRoutedState slots) :=
          ∃ current : BernsteinPublicCheckpoint program decomposer entry regs C φ ε samplerBounds slots n m T
            maxBirth strength limit rootRate (256*(bits+1)) birthRate eraseRate G S rootStrategy (full root)
            full first previous state.1 state.2 authority,
          (∃ time, BernsteinReplayReach program slots pieceEntry n m T ε G S full time state.1 state.2) ∧
          state.2 root = (fun i => full root (current.publication.root.history.2.2.length+i)) ∧
          state.1.machine.nr 2 = bits ∧ state.1.machine.nr 56 = floor ∧ state.1.machine.nr 57 = 8*2^bits ∧
          state.1.machine.nr 41 = 8*2^bits ∧
          (∀ key, state.1.machine.nm (frameRemovalAddress bits floor key) = 0) ∧
          (∀ j, 17 ≤ j → j ≤ 20 → 18*2^bits ≤ current.publication.rootBuffers.buffer.nr j) ∧
          state.1.machine.nr 38 = ledgerLogAddress bits floor 0 ∧
          state.1.machine.nr 61 = 2*2^bits ∧
          state.1.machine.rr 62 = (10000*strength : ℕ) ∧
          state.1.machine.rm (state.1.machine.nr 57) = η ∧
          BernsteinPublicObservations program slots coord loc.child loc.resume n m T ε G S full
            state.1 current.publication.ledger state.2 root current.publication.root.history ∧
          BernsteinSamplerGeometry child pieceEntry bits floor limit maxBirth η current.publication.ledger ∧
          Nonempty (BernsteinSamplerArena floor current.publication.rootBuffers.buffer current.publication.ledger) ∧
          BernsteinLifetimeAccounts current.publication.ledger current.charge.accounts strength maxBirth
            (2048*(regs.length+targets.length+1)*(bits+1)^2) samplerBounds η
            (bernsteinSamplerAuthority program slots coord loc.child loc.resume n m T ε G S full) ∧
          state.1.machine.nr 58 ≤ 18*2^bits+childInputCells n G.length+
            4*(current.publication.root.outputs.map fun frame => frame.H.length).sum
        match later with
        | none => Bernstein59ReplayBoundaries program regs loc.replay loc.publish slots n m T bits floor maxBirth strength
          ε C φ A B samplerBounds G S full authority carry
        | some false => Bernstein59ReplayFirst program regs loc.replay slots n m T bits floor maxBirth strength
          ε C φ A B samplerBounds G S full authority carry
        | some true => Bernstein59ReplayUpdate program regs loc.replay loc.publish slots n m T bits floor maxBirth strength
          ε C φ A B samplerBounds G S full authority carry

abbrev Bernstein59InstalledBoundaries : Prop := Bernstein59InstalledPhase none

end AdaptiveRefresh.Main.Reduction
end


