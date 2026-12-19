-- Prove2me | Definitions.hex_33.hex_ae.Def_CVQC_TargetCircuit_a1a51e7b1a
-- name    : CVQC_TargetCircuit_a1a51e7b1a
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-19T09:01:38.866052+00:00
-- url     : https://prove2.me/theorems/33aedb43-39c8-563e-aac4-2e54e98077bf
-- title:
--   Original Forest Coupled Target
-- statement:
--   - **Original Forest Coupled Target.** The original CCZ fold and target reader incur their centered error on the common physical reference, starting from genuine coupled post-decoration families on the original layout.
--
--   The corresponding formal source files are [Lem_QSampVerif_ProtocolNativeOriginalForestCoupledTarget](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeOriginalForestCoupledTarget.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeOriginalForestCoupledTarget.lean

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

import Definitions.hex_fb.hex_87.Def_CVQC_TargetCircuit_f4de35a2ee



set_option autoImplicit false
set_option maxHeartbeats 260000
set_option maxRecDepth 14500
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript RealCompilerLayout
open TriorthogonalCCZ NativeCCZRun Distillation TrapCode CCZInjection CCZGlobalPreparationLayout
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs compiledTargetCircuit

private abbrev V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev Code (v : ℕ) := Equiv.Perm (Positions v)
private abbrev Roots {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := Fin (cczRootJobIndices R.jobs).length
private abbrev Leaf {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := Roots R → Fin (14^d) → Bool
private abbrev Clear {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := Roots R → MagicSource d → RegisterBasis v 3 → ℂ
private abbrev Fresh (lam : ℕ) (C : TargetCircuit) (ambient : ℕ) := TargetOriginalFreshPacket lam C × Fin (3*7^V lam C) ↪ Fin ambient
private abbrev Slots (lam : ℕ) (C : TargetCircuit) := ∀ k : PreparationTreeKind,
  6*k.resourceRows (V lam C) ≤ protocolFourGateSlots lam C ∧ 3*k.resourceRows (V lam C) ≤ protocolFourReportSlots lam C
private abbrev start (beforeCCZ : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) := beforeCCZ.rounds (commonInput lam C)
private abbrev Prefix (beforeCCZ : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) (P : Prover) :=
  OriginalCCZVisiblePrefix (OriginalCCZVisibleCell (V lam C) P (start beforeCCZ lam C))

variable {Vfy beforeCCZ prior : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
variable {bank context seed retained offset : Str → Str}
variable {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
variable {lam : ℕ} {C : TargetCircuit} {P : Prover}
variable (R : NativeCCZRun (V lam C) (D lam C) (Pprep lam C).n)
variable (B : TargetAcceptedLayout (V lam C) (D lam C) (Pprep lam C).n lam C)
variable (hRoster : B.roster = R.roster)
variable (hJobs : R.jobs = protocolPreparationJobs lam C)
variable (hLength : (protocolPreparationJobs lam C).length = R.roster.length)
variable (other : OriginalForestTargetOrderOtherJobs lam C → Bool)

variable (slots : Slots lam C)
variable (spec : OriginalForestActualRuntime (Vfy := Vfy) (prior := prior) (Pprep := Pprep)
  (context := context) (seed := seed) (bank := bank) (retained := retained) (offset := offset)
  (split := split) (tracks := tracks) (lam := lam) (C := C))
variable (leaf : Leaf R) (initial : R.OriginalCCZForestVisibleState P)
variable (fresh : Fresh lam C (Pprep lam C).n) (blank : QState (Pprep lam C).n)
variable (fallback : RegisterBasis (V lam C) 3 → ℂ)
variable (H : Code (V lam C) → Type) [∀ π, Fintype (H π)]
variable (base : ∀ π, H π → Clear R) (weight : ∀ π, H π → ℝ)
variable (family : OriginalForestCoupledFamilies (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior)
  (bank := bank) (retained := retained) (offset := offset) (split := split) (tracks := tracks)
  R hJobs hLength other B.place slots initial H)
variable (seed0 : NativeCCZKeyState (V lam C))
variable (hFresh : fresh = targetOriginalFreshPacketPlacement B R hJobs hRoster spec.depth seed0)

private abbrev st := start beforeCCZ lam C
private abbrev g (lam : ℕ) (C : TargetCircuit) := protocolFourGateSlots lam C
private abbrev r (lam : ℕ) (C : TargetCircuit) := protocolFourReportSlots lam C
private abbrev cap (Vfy : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) := Vfy.msgBound (commonInput lam C)
private abbrev geom := R.targetOriginalCCZForestPlace B hJobs hRoster spec.depth seed0
private abbrev codeRun (π : Code (V lam C)) := R.withSecrets π R.orders R.orderLength

/-- The original CCZ fold and target reader incur their centered error
on the common physical reference, starting from genuine coupled
post-decoration families on the original layout. -/
def OriginalForestCoupledTargetSpec (M : ℕ) (h : ℝ) : Prop :=
  let st := st (beforeCCZ := beforeCCZ) (lam := lam) (C := C)
  let chart := geom R B hRoster hJobs spec seed0
  let Y := originalForestCoupledRead R hJobs hLength other B.place slots spec leaf initial fresh blank fallback H base weight family
  initial.prior.length = st →
  st + R.horizon = prior.rounds (commonInput lam C) →
  Vfy.rounds (commonInput lam C) = prior.rounds (commonInput lam C) + (targetReadRounds lam C).length →
  0 < (targetReadRounds lam C).length →
  (∀ π, (∀ h, 0 ≤ weight π h) ∧ ∑ h, weight π h ≤ 1) →
  (∀ π h, (codeRun R π).OriginalCCZForestClearInvariant leaf 0 (base π h)) →
  nativePlainMass fallback = 1 →
  (∀ j : Roots R, (Finset.univ.filter (fun l => leaf j l = true)).card < 2^D lam C) →
  (∀ j : Roots R, (R.rootAt j).layout.TreeResidueSupported (initial.member j)
    (R.originalCCZTreePrefix 0 j) (initial.retired j)) →
  (∀ j : Roots R, SupportedAwayFrom (Set.range (R.rootAt j).layout.place) blank) →
  SupportedAwayFrom (Set.range (R.originalCCZForestPlaceOn chart
    (R.originalCCZForestSlots lam C 0 initial.member))) blank →
  (Fin (compiledTargetWord lam C).length → UseAuxiliaryPads (Pad (Positions (V lam C)))) →
  R.nodes+1 ≤ M →
  acceptedL1 (centerAccepted (fun o => ((compiledTargetCircuit lam C).outputDist o : ℂ)) Y) ≤
    2 * nativeFactorizableError 0 M (3^V lam C) h * R.originalCCZForestVisibleBudget P chart 0 initial blank

include hFresh in
/-- Center the genuine original coupled CCZ and target read using the
terminal law on the same physically placed forest. -/
theorem originalForestCoupledTarget_centered (M : ℕ) (h : ℝ) :
    OriginalForestCoupledTargetSpec R B hRoster hJobs hLength other slots spec leaf initial fresh blank fallback H base weight family seed0 M h := by
  subst fresh
  delta OriginalForestCoupledTargetSpec
  intro st chart Y hStart hClock hTarget hCount hWeight hBase hFallback hLow hRet hBlank hBlankCut aux hChecks
  let fresh := targetOriginalFreshPacketPlacement B R hJobs hRoster spec.depth seed0
  let hFresh := targetOriginalFreshPacketPlacement_disjoint B R hJobs hRoster spec.depth seed0
  have hTerminal (p : Prefix beforeCCZ lam C P R.nodes) :=
    originalForestCoupledTerminal_decompose R hJobs hLength other B.place slots spec leaf initial fresh blank fallback
      H base weight family p B hRoster seed0 rfl rfl hClock hTarget hCount hStart hBase hFallback hWeight hLow aux
  apply originalForestCoupledRead_centered R B hRoster hJobs hLength other slots spec leaf initial fresh blank fallback H base weight family
    hFresh M h hStart hClock hWeight hBase hFallback hRet hBlank hBlankCut _ hChecks
  intro p
  have hSupport := R.originalCCZForestVisibleState_supported split tracks st (g lam C) (r lam C) (cap Vfy lam C)
    leaf initial chart blank hRet hBlankCut R.nodes le_rfl p
  exact hTerminal p hSupport.1 hSupport.2

end

end QSampVerif.HNTest.NativeMeasurement


