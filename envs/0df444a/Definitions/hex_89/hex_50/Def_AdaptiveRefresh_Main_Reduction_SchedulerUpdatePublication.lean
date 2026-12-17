-- Prove2me | Definitions.hex_89.hex_50.Def_AdaptiveRefresh_Main_Reduction_SchedulerUpdatePublication
-- name    : AdaptiveRefresh_Main_Reduction_SchedulerUpdatePublication
-- status  : Definition
-- author  : @diandian
-- created : 2026-12-17T00:23:47.836233+00:00
-- url     : https://prove2.me/theorems/8950af59-470e-578d-84f0-e4fc091ad8a1
-- title:
--   Installed scheduler update publication boundary
-- statement:
--   State the final publication step and the checkpoint carried into the following update.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_24.hex_69.Def_AdaptiveRefresh_Main_Reduction_SchedulerLaterFrame
import Definitions.hex_e1.hex_47.Def_AdaptiveRefresh_Main_Reduction_SchedulerParameters

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
set_option linter.unusedVariables false

open VehicleRoutingSurvey.Routing
open private capacityLogFactor from Definitions.hex_e1.hex_47.Def_AdaptiveRefresh_Main_Reduction_SchedulerParameters
open private publicationSnapshot from Definitions.hex_ab.hex_84.Def_AdaptiveRefresh_Main_Reduction_SchedulerCheckpointBatch

namespace AdaptiveRefresh.Main.Reduction

abbrev Bernstein59FinishUpdate : Prop :=
  ∀ (h : ℕ) (c : ℝ) (decomposer : OnlineProgram) (C K : ℕ),
  let kappa := ⌈↑K * capacityLogFactor ^ 4⌉₊;
  let exponent := C * kappa ^ 3 + 3 * h + 24;
  let d := 2 * exponent + 2;
  let confidence := c + 1 + ↑d;
  ∀ (samplingK : ℕ) (sizeRate nativeRate : ℝ),
    let child := configurableAdditiveProgram 2000 2001;
    let entry := List.length (schedulerInitializedPrefix C K d) + List.length (schedulerBootCode 0 samplingK 0);
    let regs := schedulerRegisters decomposer child;
    let targets := schedulerReturnTargets entry decomposer child;
    let coord := entry + schedulerBodyLength decomposer + schedulerBodyLength child;
    let loc := schedulerCoordinatorLocations coord targets regs schedulerRetireHandler schedulerReconcileHandler;
    let rate :=
      131072 * ↑(regs.length + targets.length + 1) * ((↑d + 1) * capacityLogFactor + 1) ^ 2 * (nativeRate + 2);
    let B := bernsteinResourceBounds (↑C) (↑K) sizeRate (rate * (2 * ↑C * ↑kappa + 1)) rate (↑C * ↑kappa ^ 3) 99 90;
    ∀ (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy),
      let slots := bernsteinSlotCount d m;
      let root := bernsteinRootSlot d m (by dsimp [d]; omega);
      let φ := schedulerConductance (↑K) m;
      let η := schedulerAccuracy (↑C) φ ε;
      let A := sizeRate * logCapacity m ^ 4 * η⁻¹ ^ 2;
      let program := bernsteinInitializedSchedulerProgram C K samplingK d decomposer;
      ∀ (full : Fin (slots + 1) → BucketTape),
        let pieceEntry := entry + schedulerBodyLength decomposer;
        let strength := samplingK * capacityBits (max 2 m) ^ 2;
        let samplerBounds := RAMImplementation.sampledTransferBounds strength (↑(capacityBits (max 2 m)) * confidence);
        let maxBirth := max 2 m ^ exponent;
        let limit := maxBirth + 2;
        let bits := (d + 1) * capacityBits m;
        let floor := 32 * 2 ^ bits;
        let rootStrategy := schedulerInducedStrategy slots coord loc.child loc.resume program n m T ε G S full root;
        let authority := some (bernsteinSamplerAuthority program slots coord loc.child loc.resume n m T ε G S full);
        let rootRate := 128 * (regs.length + targets.length + 1) * (bits + 1);
        let birthRate := 1024 * (regs.length + 1) * (bits + 1) ^ 2 * (⌈nativeRate * logCapacity m ^ 88 * ε⁻¹ ^ 4⌉₊ + 1);
        let eraseRate :=
          2048 * (regs.length + targets.length + 1) * (bits + 1) ^ 2 *
            (3 * ⌈nativeRate * logCapacity m ^ 88 * ε⁻¹ ^ 4⌉₊ + 1);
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
            4*(current.publication.root.outputs.map fun frame => frame.H.length).sum;
        let callbackRate := 2048*(regs.length+targets.length+1)*(bits+1)^2;
        let Authorized := bernsteinSamplerAuthority program slots coord loc.child loc.resume n m T ε G S full;
        let Lifetime {children : List PieceBatch} {q : ArithmeticState}
            (ledger : SchedulerLiveLedger regs children q) (accounts : List ChildWorkAccount) :=
          BernsteinLifetimeAccounts ledger accounts strength maxBirth callbackRate samplerBounds η Authorized;
        let ω : BucketTape := fun _ => 0;
          ∀ (nonnegative : 0 ≤ ε * φ ^ 5 / (2 * ↑C ^ 2)) (scanPre replayPre replayPost : OnlineProgram)
            (replayPC :
              List.length replayPre =
                (schedulerCoordinatorLocations
                    (List.length (schedulerInitializedPrefix C K d) + List.length (schedulerBootCode 0 samplingK 0) +
                        schedulerBodyLength decomposer +
                      schedulerBodyLength (configurableAdditiveProgram 2000 2001))
                    (schedulerReturnTargets
                      (List.length (schedulerInitializedPrefix C K d) + List.length (schedulerBootCode 0 samplingK 0))
                      decomposer (configurableAdditiveProgram 2000 2001))
                    (schedulerRegisters decomposer (configurableAdditiveProgram 2000 2001)) schedulerRetireHandler
                    schedulerReconcileHandler).replay)
            (birthPre erasePre publishPre publishPost gatePre gatePost restorePre restorePost : OnlineProgram)
            (replayShape :
              program =
                replayPre ++
                    List.map OnlineInstruction.core
                      (schedulerFrameReplayCode (List.length replayPre) (List.length gatePre) (List.length erasePre)
                        (List.length birthPre)) ++
                  replayPost)
            (gateShape :
              program =
                gatePre ++
                    [OnlineInstruction.core (ArithmeticInstruction.natConst 8 1),
                      OnlineInstruction.core
                        (ArithmeticInstruction.natBranch 63 8 (List.length restorePre) (List.length publishPre))] ++
                  gatePost)
            (restoreShape :
              program =
                restorePre ++
                    List.map OnlineInstruction.core
                      (schedulerInitialRestoreCode (List.length restorePre) (List.length publishPre)) ++
                  restorePost)
            (publishShape :
              program = publishPre ++ schedulerPublishCode (List.length publishPre) loc.resume regs ++ publishPost),
            let «protected» := [coord, loc.child, loc.resume];
            let publicationProtected := pieceEntry :: «protected»;
            ∀
              (publicationQuiet :
                ∀ {q : InteractionState} {tapes : Fin (slots + 1) → BucketTape} {childPC : ℕ}
                  (ready :
                    BernsteinReplayExit (List.length replayPre) regs (↑C) φ ε A samplerBounds bits floor slots n m
                      maxBirth strength childPC q tapes authority),
                  BernsteinQuiet program slots n m T ε G S (q, tapes) (bernsteinReplayExitTicks q.machine + 1)
                    publicationProtected)
              (widthPositive : 0 < bits)
              (restoredMarks :
                ∀ {q : InteractionState} {t : ArithmeticState} {rows : Graph} {childPC : ℕ} {batches : List PieceBatch}
                  (cursor :
                    SchedulerPassInvariant regs (List.length replayPre) childPC bits 1 floor rows
                      { remaining := 0, ranks := fun x => 0, batches := batches } [] q)
                  (frame : SchedulerRootRestoreFrame q.machine t) (key : ℕ),
                  t.nm (frameRemovalAddress bits floor key) = 0)
              (first previous : Snapshot) (state : BernsteinRoutedState slots)
              (old :
                BernsteinPublicCheckpoint program decomposer entry regs (↑C) φ ε samplerBounds slots n m T maxBirth
                  strength limit rootRate (256 * (bits + 1)) birthRate eraseRate G S rootStrategy (full root) full first
                  previous state.1 state.2 authority)
              (absolute : ℕ) (position : BernsteinCheckpointTime program slots n m T ε G S full absolute state)
              (room : state.1.outputs.length < T + 1),
              let rootLead := schedulerInitializedPrefix C K d ++
                schedulerBootCode (schedulerInitializedPrefix C K d).length samplingK entry;
              ∀ (rootMetadata : metadataHead (atContext state.1.machine 1) + 9 ≤ state.1.machine.nr 56)
                (frameBudget :
                  ∀ {frame : Snapshot} {out : BernsteinRoutedState slots}
                    (updated :
                      BernsteinPublicCheckpoint program decomposer entry regs (↑C) φ ε samplerBounds slots n m T
                        maxBirth strength limit rootRate (256 * (bits + 1)) birthRate eraseRate G S rootStrategy
                        (full root) full first frame out.1 out.2 authority)
                    (outputs : out.1.outputs = state.1.outputs ++ [frame]) (work : out.1.work = frame.work),
                    ↑frame.work - ↑first.work ≤ updateBudget B m state.1.outputs.length ε),
                let step := bernsteinRoutedStep slots program n m T ε G S;
                ∀ (nativeTicks rootTicks : ℕ) (edits : List PieceEdit) (sourceFrame : Snapshot),
                  let rootState := step^[rootTicks] state;
                  let startNative := resumeYield n m 0 T false old.publication.root state.1.message;
                  let nativeAt := (onlineStep decomposer n m 0 T φ G false rootStrategy (full root))^[nativeTicks] startNative;
                  let nextRoot := pausedYield decomposer n m 0 T φ G false (full root) nativeAt;
                  ∀ (nativeReported : nextRoot.outputs = old.publication.root.outputs ++ [sourceFrame])
                    (rootReads : nextRoot.history.2.2 = nativeAt.history.2.2)
                    (rootTapes : rootState.2 = Function.update state.2 root
                      (fun i => full root (nativeAt.history.2.2.length+i)))
                    (savedRoot : BernsteinRootBuffers decomposer rootLead.length regs n m φ G
                      rootState.1.machine nextRoot.machine)
                    (yieldedRoot : BernsteinSourceYield decomposer n m T φ G rootStrategy (full root) nextRoot)
                    (rootControls : ∀ j ∈ [38,41,57,58,59,63], rootState.1.machine.nr j = state.1.machine.nr j),
                  let passState := step^[2] rootState;
                  ∀
                    (rootUnitPrefix :
                      ∀ j ≤ yieldedRoot.tick,
                        UnweightedInput (interaction decomposer n m 0 T φ G false rootStrategy (full root) j).G)
                    (entered :
                      SchedulerPassInvariant regs (List.length scanPre) nextRoot.machine.pc bits 1 floor sourceFrame.H
                        { remaining := frameRecordCount edits, ranks := fun x => 0,
                          batches := old.publication.samplers }
                        edits ((bernsteinRoutedStep slots program n m T ε G S)^[2] (rootState.1, rootState.2)).1)
                    (enteredTape : passState.2 = rootState.2),
                    let Calibrated (q : InteractionState) : Prop :=
                      BernsteinReplayCalibrated bits floor strength q.machine;
                    let ObserveLater (q : InteractionState) {children : List PieceBatch}
                        (ledger : SchedulerLiveLedger regs children q.machine) (unread : Fin (slots+1) → BucketTape) :=
                      BernsteinPublicObservations program slots coord loc.child loc.resume n m T ε G S full
                        q ledger unread root nextRoot.history ∧
                      BernsteinSamplerGeometry child pieceEntry bits floor limit maxBirth η ledger ∧
                      Nonempty (BernsteinSamplerArena floor savedRoot.buffer ledger);
                    ∀ (rootFloor : rootState.1.machine.nr 56 = state.1.machine.nr 56),
                      let baseRecords := (List.map ChildWorkAccount.records old.charge.accounts).sum;
                      let baseWork := (List.map ChildWorkAccount.work old.charge.accounts).sum;
                      let oldRows := (List.map (fun frame => List.length frame.H) old.publication.root.outputs).sum;
                      let inputBase := 18 * 2 ^ bits + childInputCells n (List.length G) + 4 * (oldRows - baseRecords);
                      ∀ (established : baseRecords ≤ oldRows)
                        (reportRecords : frameRecordCount edits = List.length sourceFrame.H) (width : m < 2 ^ bits),
                        let adminBudget :=
                          (28 * bits + 158) * edits.length + (8 * bits + 75) * entered.pieces.retirementRows edits +
                            (8 * bits + 25);
                        ∀ (replayTicks : ℕ),
                          let finished := step^[replayTicks] passState;
                          ∀ (exit : BernsteinReplayExit replayPre.length regs C φ ε A samplerBounds bits floor
                              slots n m maxBirth strength nextRoot.machine.pc finished.1 finished.2 authority)
                            (exitRoot : exit.root = nextRoot.machine)
                            (exitTag : finished.1.machine.nr 63 = 2)
                            (exitTape : finished.2 root = passState.2 root)
                            (exitMemory : BernsteinReplayMemory false limit rootState.1.machine finished.1.machine)
                            (scanTicks childTicks : ℕ) (scanCharge : scanTicks ≤ adminBudget)
                            (accounts : BernsteinReplayAccount birthRate eraseRate baseRecords baseWork inputBase
                              (frameRecordCount edits) childTicks finished.1.machine)
                            (exitLifetime : Lifetime exit.cursor.pieces accounts.charge.charge.accounts)
                            (exitObserved : ObserveLater finished.1 exit.cursor.pieces finished.2)
                            (exitCalibration : Calibrated finished.1)
                          (phases : step^[replayTicks + (2 + rootTicks)] state = finished)
                            (exactOutput : finished.1.outputs = state.1.outputs)
                            (exactGraph : nextRoot.G = finished.1.G)
                            (stagedWork : finished.1.work = state.1.work + rootTicks + 2 + scanTicks + childTicks)
                            (parkedTime : ℕ)
                            (saved : BernsteinParkedReplay program decomposer entry regs slots pieceEntry n m T bits
                              false ε φ (ε * φ ^ 5 / (2 * ↑C ^ 2)) G S full rootState.1.machine nextRoot.machine
                              parkedTime finished.1 finished.2)
                            (remaining :
                              BernsteinSourceContinuation decomposer n m T (↑C) φ G rootStrategy (full root) nextRoot
                                exit.pieces)
                            (retiredBound : entered.pieces.retirementRows edits ≤ List.length sourceFrame.H + 1)
                            (editCount : edits.length ≤ List.length sourceFrame.H)
                            (actualAllocations :
                              finished.1.machine.nr 59 ≤ state.1.machine.nr 59 + List.length sourceFrame.H)
                            (nativeStartBound : old.nativeFirst.work ≤ old.publication.root.work)
                            (totalRootWork : nextRoot.work = old.publication.root.work + (nativeTicks + 1))
                            (rootCharge : rootTicks ≤ rootRate * (nativeTicks + 1 + 1)),
                            state.1.outputs.length < T + 1 ∧
                              ∃ ticks childPC,
                                have exit := (bernsteinRoutedStep slots program n m T ε G S)^[ticks] state;
                                have publishAt :=
                                  (bernsteinRoutedStep slots program n m T ε G
                                        S)^[bernsteinReplayExitTicks exit.1.machine]
                                    exit;
                                Nonempty
                                    (BernsteinReplayExit loc.replay regs (↑C) φ ε A samplerBounds bits floor slots n m
                                      maxBirth strength childPC exit.1 exit.2 authority) ∧
                                  exit.1.outputs = state.1.outputs ∧
                                    ↑(exit.1.work + bernsteinReplayExitTicks exit.1.machine + 1) - ↑first.work ≤
                                        updateBudget B m state.1.outputs.length ε ∧
                                      carry first (publicationSnapshot publishAt.1)
                              (bernsteinRoutedStep slots program n m T ε G S publishAt)

end AdaptiveRefresh.Main.Reduction


