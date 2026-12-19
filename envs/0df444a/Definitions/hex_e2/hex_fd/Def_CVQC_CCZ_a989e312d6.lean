-- Prove2me | Definitions.hex_e2.hex_fd.Def_CVQC_CCZ_a989e312d6
-- name    : CVQC_CCZ_a989e312d6
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T21:36:47.80064+00:00
-- url     : https://prove2.me/theorems/e2fdf0af-5752-5238-b771-b655f715e81a
-- title:
--   CCZ Original Node Realizations
-- statement:
--   - **CCZ Original Node Realizations.** One original admitted controller prefix and one literal native raw path through its selected 154-round node. The actual original setup, key ledger and verifier bytes may vary across independent pad choices.
--
--   The corresponding formal source files are [Lem_QSampVerif_ProtocolCCZOriginalNodeRealizations](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZOriginalNodeRealizations.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZOriginalNodeRealizations.lean

/-
MIT License

Copyright (c) 2026 Yi Lee

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

import Definitions.hex_72.hex_9b.Def_CVQC_CCZ_181f228003
import Definitions.hex_6d.hex_f1.Def_CVQC_CCZ_cf20c47947



set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 10500
set_option synthInstance.maxSize 512

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript TrapCode CCZInjection Distillation CCZGlobalPreparationLayout
open scoped Classical Matrix

private abbrev Rounds := cczDistillationNodeRounds
private abbrev Roots {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) := Fin (cczRootJobIndices R.jobs).length
private abbrev Labels := (Fin 14 → UseDecodedRecord) × (Fin 11 → BellLabel)
private abbrev Inactive (v : ℕ) := OriginalDecoderInactiveSlot → Pad (Positions v)
private abbrev Lower (v : ℕ) := Fin 14 → UseDiscardedPads (Report v × Report v)

attribute [local irreducible] originalNodeRetainedTapeEquiv originalNodeRefinedPhysicalDensity

/-- One original admitted controller prefix and one literal native raw
path through its selected 154-round node. The actual original setup,
key ledger and verifier bytes may vary across independent pad choices. -/
structure OriginalCCZNodeRealization (v depth ambient lam : ℕ) (C : TargetCircuit) (prover : Prover)
    (V : ClassicalVerifier) (x : Str) (start gates reports : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) where
  run : NativeCCZRun v depth ambient
  layout : TargetAcceptedLayout v depth ambient lam C
  jobs : run.jobs = protocolPreparationJobs lam C
  roster : layout.roster = run.roster
  root : Roots run
  node : CCZTreeNode depth
  member : Roots run → CCZPublicMembers depth
  keys : Roots run → MagicSource depth → RegisterKeys v 3
  seed : NativeCCZKeyState v
  tape : Str
  prior : Transcript
  length : prior.length = start+(run.literalForestNodeEquiv (root,node)).val*Rounds
  state : run.stateAt split tracks start (V.msgBound x) prior = some seed
  frontier : run.OriginalCCZForestFrontier layout jobs member keys (run.literalForestNodeEquiv (root,node)).val seed
  sender : ∀ t : Transcript, prior <+: t → ∀ h : t.length-start < run.horizon,
    V.next (V.view x tape t) =
      ((run.stateAt split tracks start (V.msgBound x) t).map (run.command split tracks (t.length-start) gates reports h)).getD []
  raw : Path prover (start+(run.literalForestNodeEquiv (root,node)).val*Rounds) Rounds

namespace OriginalCCZNodeRealization

variable {v depth ambient lam : ℕ} {C : TargetCircuit} {prover : Prover}
variable {V : ClassicalVerifier} {x : Str} {start gates reports : ℕ}
variable {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
variable (w : OriginalCCZNodeRealization v depth ambient lam C prover V x start gates reports split tracks)

noncomputable def clock : ℕ := start+(w.run.literalForestNodeEquiv (w.root,w.node)).val*Rounds

noncomputable def nativeLayout : CCZGlobalPreparationLayout v depth ambient (w.run.rootAt w.root).before (w.run.rootAt w.root).after :=
  w.run.originalCCZReplayBlock w.layout w.jobs w.root

noncomputable def oldKeys : OriginalNodeOpenedKeys v :=
  let K (p : CCZNodeAuxPacket) := w.nativeLayout.originalPacketPad (.inr (w.node,p)) w.layout.keyDigits
  let child (i : Fin 14) := w.keys w.root (w.node.childSource i)
  (originalNodeUsePads w.node (w.member w.root) tracks K child,originalNodeCheckKeys K,originalNodeDecoderKeys K)

noncomputable def order (i : Fin 14) (g : Fin 3) : Bool :=
  w.run.orders.getD (cczUseControlJob (firstNodeJob (w.run.rootAt w.root).before w.node) i g) false

def selected (b : Labels) : Prop :=
  ∀ i, w.member w.root w.node i = orderedNativeUseMembers (useDecodedBit (b.1 i).2.2) (w.order i)

noncomputable def publicFields : NativePacketPathFields prover.n :=
  let next := w.nativeLayout.originalCCZSelectedNodeNext w.node (w.member w.root) split tracks w.clock gates reports (V.msgBound x)
  originalNodeFieldSuffix (NativePacketPathFields.adaptive prover next w.clock Rounds w.raw w.prior) 0

/-- The actual original admitted physical node path retains exactly its
original validated live parent key and applies the actual raw projector. -/
noncomputable def readout {Y : Type*} [AddCommMonoid Y] [Module ℂ Y]
    (ψ : QState prover.n) (read : RegisterKeys v 3 → Matrix (Qubits prover.n) (Qubits prover.n) ℂ →ₗ[ℂ] Y) : Y :=
  let next (t : Transcript) := (V.next (V.view x w.tape t)).take (V.msgBound x)
  let τ := adaptiveResourceHistory prover next w.clock Rounds w.raw w.prior
  let D := amplitudeDensity ((adaptiveRecords prover next w.clock Rounds w.raw w.prior).foldl replayRecord ψ)
  (w.run.stateAt split tracks start (V.msgBound x) τ).elim 0 (fun s =>
    if cczStateMembers (w.root.val*cczDistillationNodes depth) s.verifierState w.node = w.member w.root w.node then
      read (w.nativeLayout.liveTreePad w.layout.keyDigits s ∘ w.node.retainedPacket (w.member w.root)) D else 0)

theorem readout_eq {Y : Type*} [AddCommMonoid Y] [Module ℂ Y]
    (hUse : ∀ k, (cczUseReadWord k).length*(3*7^v) ≤ reports)
    (hSyn : 36*(3*7^v) ≤ reports) (hBell : 2*(3*7^v) ≤ reports)
    (ψ : QState prover.n) (read : RegisterKeys v 3 → Matrix (Qubits prover.n) (Qubits prover.n) ℂ →ₗ[ℂ] Y) :
    w.readout ψ read = ∑ b : Labels, if w.selected b then
      read (originalNodeRetainedTapeEquiv w.run.π split tracks b.1 b.2 w.oldKeys).2.2.2.2.2
        (originalNodeRefinedPhysicalDensity w.run.π split tracks (V.msgBound x) w.publicFields w.oldKeys b ψ) else 0 := by
  let next (t : Transcript) := (V.next (V.view x w.tape t)).take (V.msgBound x)
  refine (w.run.originalNodeRetainedReadout_eq w.layout w.jobs w.roster split tracks start (V.msgBound x)
    w.root w.node w.member w.keys w.seed prover next w.prior hUse hSyn hBell ψ read w.length w.state w.frontier w.raw).trans ?_
  apply Finset.sum_congr rfl
  rintro ⟨b,bell⟩ _
  by_cases hChosen : w.selected (b,bell)
  · have hNative : ∀ i, w.member w.root w.node i = orderedNativeUseMembers (useDecodedBit (b i).2.2)
        (fun g => w.run.orders.getD (cczUseControlJob (firstNodeJob (w.run.rootAt w.root).before w.node) i g) false) := hChosen
    simp only [if_pos hNative,if_pos hChosen]
    have hCell := w.run.originalSelectedNodeRefinedDensity_eq w.layout w.jobs w.roster split tracks V x w.tape start
      gates reports w.root w.node w.member w.keys w.seed prover w.prior b bell ψ hUse hSyn hBell w.length
      w.state w.sender w.frontier hChosen w.raw
    exact congrArg (read (originalNodeRetainedTapeEquiv w.run.π split tracks b bell w.oldKeys).2.2.2.2.2) hCell
  · have hNative : ¬ ∀ i, w.member w.root w.node i = orderedNativeUseMembers (useDecodedBit (b i).2.2)
        (fun g => w.run.orders.getD (cczUseControlJob (firstNodeJob (w.run.rootAt w.root).before w.node) i g) false) := hChosen
    simp only [if_neg hNative,if_neg hChosen]

end OriginalCCZNodeRealization

/-- Average the actual original guarded node paths over the opened
inputs. The exact uniform law that remains is the three-packet parent
key. The ciphertext operator and physical read fields are shared by
the original secret refinements with the same visible disclosure. -/
theorem originalCCZNodeRealizations_average {Y : Type*} [AddCommMonoid Y] [Module ℂ Y]
    {v depth ambient lam : ℕ} {C : TargetCircuit} {before after : List PreparationTreeKind}
    (prover : Prover) (V : ClassicalVerifier) (x : Str) (start gates reports : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (w : OriginalNodeOpenedKeys v → OriginalCCZNodeRealization v depth ambient lam C prover V x start gates reports split tracks)
    (P : CCZGlobalPreparationLayout v depth ambient before after) (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (π : Equiv.Perm (Positions v)) (F : NativePacketPathFields prover.n) (pick : Labels → Prop)
    (unused : OriginalNodeUnopenedKeys v) (η : (Fin 14 → RegisterBasis v 3) → P.OriginalNodePassiveSpectators node member → ℂ)
    (G : Matrix (Qubits prover.n) (Qubits ambient) ℂ)
    (ψ : OriginalNodeOpenedKeys v → QState prover.n)
    (read : RegisterKeys v 3 → Matrix (Qubits prover.n) (Qubits prover.n) ℂ →ₗ[ℂ] Y)
    (hUse : ∀ k, (cczUseReadWord k).length*(3*7^v) ≤ reports)
    (hSyn : 36*(3*7^v) ≤ reports) (hBell : 2*(3*7^v) ≤ reports)
    (hCode : ∀ p, (w p).run.π = π) (hKey : ∀ p, (w p).oldKeys = p)
    (hFields : ∀ p, (w p).publicFields = F) (hPick : ∀ p b, (w p).selected b ↔ pick b)
    (hInput : ∀ p b, pick b →
      let q := (originalNodeKeyTapeEquiv node member tracks (v := v)).symm (p,unused)
      ψ p = G *ᵥ P.originalNodeArbitraryCipherColumn node member split tracks π q.1 q.2 b.1 η) :
    (Fintype.card (OriginalNodeOpenedKeys v) : ℂ)⁻¹ • ∑ p : OriginalNodeOpenedKeys v, (w p).readout (ψ p) read =
      ∑ b : Labels, if pick b then
        (Fintype.card (RegisterKeys v 3) : ℂ)⁻¹ • ∑ l : RegisterKeys v 3,
          (Fintype.card (Lower v) : ℂ)⁻¹ • ∑ r : Lower v,
            (Fintype.card (Inactive v) : ℂ)⁻¹ • ∑ i : Inactive v,
              read l (P.originalNodeOpenedConsumedDensity node member split tracks π b.1 b.2 unused η r (V.msgBound x) F G i l)
        else 0 := by
  let f (p : OriginalNodeOpenedKeys v) (b : Labels) :=
    if pick b then read (originalNodeRetainedTapeEquiv π split tracks b.1 b.2 p).2.2.2.2.2
      (originalNodeRefinedPhysicalDensity π split tracks (V.msgBound x) F p b (ψ p)) else 0
  have hRow (p : OriginalNodeOpenedKeys v) : (w p).readout (ψ p) read = ∑ b, f p b := by
    rw [(w p).readout_eq hUse hSyn hBell]
    simp only [f,hCode,hKey,hFields,hPick]
  simp only [hRow]
  rw [Finset.sum_comm,Finset.smul_sum]
  apply Finset.sum_congr rfl
  rintro ⟨b,bell⟩ _
  by_cases hb : pick (b,bell)
  · simp only [f,if_pos hb]
    let ψ₀ (p : OriginalNodeOpenedKeys v) :=
      let q := (originalNodeKeyTapeEquiv node member tracks (v := v)).symm (p,unused)
      G *ᵥ P.originalNodeArbitraryCipherColumn node member split tracks π q.1 q.2 b η
    have hψ : ψ = ψ₀ := funext fun p => hInput p (b,bell) hb
    rw [hψ]
    exact P.originalNodeOpenedRetainedReadout_average node member split tracks π b bell unused η (V.msgBound x) F G read
  · simp only [f,if_neg hb,Finset.sum_const_zero,smul_zero]

private noncomputable def nodePadMean {A Y : Type*} [Fintype A] [AddCommMonoid Y] [Module ℂ Y] (f : A → Y) : Y :=
  (Fintype.card A : ℂ)⁻¹ • ∑ a, f a

private theorem nodePadMean_swap {A B Y : Type*} [Fintype A] [Fintype B] [AddCommMonoid Y] [Module ℂ Y]
    (f : A → B → Y) : nodePadMean (fun a => nodePadMean (f a)) = nodePadMean (fun b => nodePadMean (fun a => f a b)) := by
  simp only [nodePadMean,← Finset.smul_sum,← mul_smul]
  rw [Finset.sum_comm,mul_comm]

private theorem nodePadMean_map {A X Y : Type*} [Fintype A] [AddCommMonoid X] [Module ℂ X]
    [AddCommMonoid Y] [Module ℂ Y] (L : X →ₗ[ℂ] Y) (f : A → X) :
    nodePadMean (fun a => L (f a)) = L (nodePadMean f) := by simp only [nodePadMean,map_smul,map_sum]

private theorem nodePadMean_sum {A B Y : Type*} [Fintype A] [Fintype B] [AddCommMonoid Y] [Module ℂ Y]
    (f : A → B → Y) : nodePadMean (fun a => ∑ b, f a b) = ∑ b, nodePadMean (fun a => f a b) := by
  unfold nodePadMean
  rw [Finset.sum_comm,Finset.smul_sum]

/-- All independent original local pads can now be removed from the
actual guarded node readout except the surviving parent key. The other
keys still act on the exact native retired density before the common
original continuation is applied. -/
theorem originalCCZNodeRealizations_average_unused {Y : Type*} [AddCommMonoid Y] [Module ℂ Y]
    {v depth ambient lam : ℕ} {C : TargetCircuit} {before after : List PreparationTreeKind}
    (prover : Prover) (V : ClassicalVerifier) (x : Str) (start gates reports : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (w : OriginalNodeUnopenedKeys v → OriginalNodeOpenedKeys v →
      OriginalCCZNodeRealization v depth ambient lam C prover V x start gates reports split tracks)
    (P : CCZGlobalPreparationLayout v depth ambient before after) (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (π : Equiv.Perm (Positions v)) (F : NativePacketPathFields prover.n) (pick : Labels → Prop)
    (η : OriginalNodeUnopenedKeys v → (Fin 14 → RegisterBasis v 3) → P.OriginalNodePassiveSpectators node member → ℂ)
    (G : Matrix (Qubits prover.n) (Qubits ambient) ℂ) (ψ : OriginalNodeUnopenedKeys v → OriginalNodeOpenedKeys v → QState prover.n)
    (read : RegisterKeys v 3 → Matrix (Qubits prover.n) (Qubits prover.n) ℂ →ₗ[ℂ] Y)
    (hUse : ∀ k, (cczUseReadWord k).length*(3*7^v) ≤ reports)
    (hSyn : 36*(3*7^v) ≤ reports) (hBell : 2*(3*7^v) ≤ reports)
    (hCode : ∀ u p, (w u p).run.π = π) (hKey : ∀ u p, (w u p).oldKeys = p)
    (hFields : ∀ u p, (w u p).publicFields = F) (hPick : ∀ u p b, (w u p).selected b ↔ pick b)
    (hInput : ∀ u p b, pick b →
      let q := (originalNodeKeyTapeEquiv node member tracks (v := v)).symm (p,u)
      ψ u p = G *ᵥ P.originalNodeArbitraryCipherColumn node member split tracks π q.1 q.2 b.1 (η u)) :
    (Fintype.card (OriginalNodeUnopenedKeys v) : ℂ)⁻¹ • ∑ u : OriginalNodeUnopenedKeys v,
      (Fintype.card (OriginalNodeOpenedKeys v) : ℂ)⁻¹ • ∑ p : OriginalNodeOpenedKeys v, (w u p).readout (ψ u p) read =
      ∑ b : Labels, if pick b then
        (Fintype.card (RegisterKeys v 3) : ℂ)⁻¹ • ∑ l : RegisterKeys v 3,
          read l ((Fintype.card (OriginalNodeUnopenedKeys v) : ℂ)⁻¹ • ∑ u : OriginalNodeUnopenedKeys v,
            (Fintype.card (Lower v) : ℂ)⁻¹ • ∑ r : Lower v,
              (Fintype.card (Inactive v) : ℂ)⁻¹ • ∑ i : Inactive v,
                P.originalNodeOpenedConsumedDensity node member split tracks π b.1 b.2 u (η u) r (V.msgBound x) F G i l)
        else 0 := by
  let cell (b : Labels) (u : OriginalNodeUnopenedKeys v) (l : RegisterKeys v 3) (r : Lower v) (i : Inactive v) :=
    P.originalNodeOpenedConsumedDensity node member split tracks π b.1 b.2 u (η u) r (V.msgBound x) F G i l
  let f (u : OriginalNodeUnopenedKeys v) (b : Labels) := if pick b then
    nodePadMean (fun l : RegisterKeys v 3 => nodePadMean (fun r : Lower v => nodePadMean (fun i : Inactive v => read l (cell b u l r i))))
    else 0
  change nodePadMean (fun u : OriginalNodeUnopenedKeys v => nodePadMean (fun p : OriginalNodeOpenedKeys v => (w u p).readout (ψ u p) read)) =
    ∑ b : Labels, if pick b then nodePadMean (fun l : RegisterKeys v 3 => read l (nodePadMean (fun u : OriginalNodeUnopenedKeys v =>
      nodePadMean (fun r : Lower v => nodePadMean (fun i : Inactive v => cell b u l r i))))) else 0
  have hRow (u : OriginalNodeUnopenedKeys v) : nodePadMean (fun p : OriginalNodeOpenedKeys v => (w u p).readout (ψ u p) read) = ∑ b, f u b :=
    originalCCZNodeRealizations_average prover V x start gates reports split tracks (w u) P node member π F pick
      u (η u) G (ψ u) read hUse hSyn hBell (hCode u) (hKey u) (hFields u) (hPick u) (hInput u)
  simp only [hRow,nodePadMean_sum]
  apply Finset.sum_congr rfl
  intro b _
  by_cases hb : pick b
  · simp only [f,if_pos hb,nodePadMean_map]
    rw [nodePadMean_swap (fun (u : OriginalNodeUnopenedKeys v) (l : RegisterKeys v 3) =>
      read l (nodePadMean (fun r : Lower v => nodePadMean (fun i : Inactive v => cell b u l r i))))]
    simp only [nodePadMean_map]
  · simp only [f,if_neg hb,nodePadMean,Finset.sum_const_zero,smul_zero]

end QSampVerif.TriorthogonalCCZ


