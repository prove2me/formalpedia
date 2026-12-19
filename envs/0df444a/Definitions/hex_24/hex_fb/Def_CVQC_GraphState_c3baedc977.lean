-- Prove2me | Definitions.hex_24.hex_fb.Def_CVQC_GraphState_c3baedc977
-- name    : CVQC_GraphState_c3baedc977
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-19T12:44:10.973982+00:00
-- url     : https://prove2.me/theorems/24fbceb2-e3d8-5ea4-8cc0-2164873f288f
-- title:
--   Original Ranked Graph Optional Centered
-- statement:
--   - **Original Ranked Graph Optional Centered.** Center the visible original read after reindexing its pristine roster fiber onto the actual code, chronological forest, and target order fields.
--
--   The corresponding formal source files are [Lem_QSampVerif_ProtocolOriginalRankedGraphOptionalCentered](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolOriginalRankedGraphOptionalCentered.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolOriginalRankedGraphOptionalCentered.lean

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

import Definitions.hex_fe.hex_1c.Def_CVQC_TargetCircuit_0bce1dc5c7



set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 14500
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout NativeFixedTranscript Distillation
open TriorthogonalCCZ TrapCode CCZInjection
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs compiledTargetCircuit

private abbrev V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev Roots {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := Fin (cczRootJobIndices R.jobs).length
private abbrev Clear {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := Roots R → MagicSource d → RegisterBasis v 3 → ℂ
private abbrev Code (lam : ℕ) (C : TargetCircuit) := Equiv.Perm (Positions (V lam C))
private abbrev Target (lam : ℕ) (C : TargetCircuit) := (TargetCCZIndex lam C × Fin 3) → Bool
private abbrev Control {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := Fin R.nodes → Fin 14 → Fin 3 → Bool
private abbrev Output (lam : ℕ) (C : TargetCircuit) := Qubits (compiledTargetCircuit lam C).outW.length
private abbrev Slots (lam : ℕ) (C : TargetCircuit) := ∀ k : PreparationTreeKind,
  6*k.resourceRows (V lam C) ≤ protocolFourGateSlots lam C ∧ 3*k.resourceRows (V lam C) ≤ protocolFourReportSlots lam C

variable {front Vfy beforeCCZ prior : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
  {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
  {lam : ℕ} {C : TargetCircuit} {P : Prover} {bank retained offset context seed : Str → Str} {slots : Slots lam C}
  {orders : TargetCCZIndex lam C → Fin 3 → Bool}

variable (anchor : OriginalGraphFourStartFactor (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior) (Pprep := Pprep)
  (split := split) (tracks := tracks) lam C P bank retained offset orders slots)

private abbrev run := anchor.boundary.run
private abbrev Key := Control (run anchor) × Target lam C

variable (other : OriginalForestTargetOrderOtherJobs lam C → Bool)
variable (spec : OriginalForestActualRuntime (Vfy := Vfy) (prior := prior) (Pprep := Pprep) (context := context)
  (seed := seed) (bank := bank) (retained := retained) (offset := offset) (split := split) (tracks := tracks) (lam := lam) (C := C))
variable (leaf : Roots (run anchor) → Fin (14^D lam C) → Bool)
variable (fallback : RegisterBasis (V lam C) 3 → ℂ)
variable (H : Code lam C → Type) [∀ π, Fintype (H π)] (base : ∀ π, H π → Clear (run anchor))
variable {Q : Type} [Fintype Q] (label : ∀ π, Key anchor → Q → H π)
variable (row : OriginalForestOptionalPhysicalStarts anchor other H base (fun _ => Q) label)
variable (budget : ∀ π, H π → ℝ) (mass : ∀ _π : Code lam C, Key anchor → Q → ℝ)
variable (out : OriginalRankedGraphPhysicalHidden lam C → Q → Output lam C → ℂ)

/-- Center the visible original read after reindexing its pristine roster
fiber onto the actual code, chronological forest, and target order fields. -/
def OriginalRankedGraphOptionalCenteredSpec (M : ℕ) (h : ℝ) : Prop :=
  let E := originalRankedGraphForestMeanEquiv (run anchor) anchor.boundary.jobs
  (∀ s π a q o, out (E.symm (s,π,a)) q o =
    (row π (a,s) q).elim 0 (fun f => (f.factor.weight : ℂ) * f.factor.read spec.depth o)) →
  Vfy.rounds (commonInput lam C) = prior.rounds (commonInput lam C)+(targetReadRounds lam C).length →
  0 < (targetReadRounds lam C).length →
  (∀ π, (∀ b, 0 ≤ budget π b) ∧ ∑ b, budget π b ≤ 1) →
  (∀ π i q, 0 ≤ mass π i q) →
  (∀ π i q f, row π i q = some f → 0 ≤ f.factor.weight ∧ f.factor.weight ≤ mass π i q) →
  (∀ π i z, (∑ q, if label π i q = z then mass π i q else 0) ≤ budget π z) →
  (∀ π b, ((run anchor).withSecrets π (run anchor).orders (run anchor).orderLength).OriginalCCZForestClearInvariant leaf 0 (base π b)) →
  nativePlainMass fallback = 1 →
  (∀ j : Roots (run anchor), (Finset.univ.filter (fun l => leaf j l = true)).card < 2^D lam C) →
  (Fin (compiledTargetWord lam C).length → UseAuxiliaryPads (Pad (Positions (V lam C)))) →
  (run anchor).nodes+1 ≤ M →
  acceptedL1 (centerAccepted (fun o => ((compiledTargetCircuit lam C).outputDist o : ℂ))
    ((Fintype.card (OriginalRankedGraphPhysicalHidden lam C) : ℂ)⁻¹ • ∑ z, ∑ q, out z q)) ≤
    2 * nativeFactorizableError 0 M (3^V lam C) h * refMass (anchor.startReference spec.depth) anchor.outer

theorem originalRankedGraphOptionalRead_centered (M : ℕ) (h : ℝ) :
    OriginalRankedGraphOptionalCenteredSpec anchor other spec leaf fallback H base label row budget mass out M h := by
  delta OriginalRankedGraphOptionalCenteredSpec
  intro E hRead hFinal hNonempty hBudget hMass hWeight hSum hBase hFallback hLow aux hCount
  have hEq : ((Fintype.card (OriginalRankedGraphPhysicalHidden lam C) : ℂ)⁻¹ • ∑ z, ∑ q, out z q) =
      originalForestOptionalPhysicalRead anchor other H base (fun _ => Q) label row spec.depth := by
    rw [originalRankedGraphForestMean (run anchor) anchor.boundary.jobs (fun z => ∑ q, out z q)]
    funext o
    simp only [Pi.smul_apply,smul_eq_mul,Finset.sum_apply,originalForestOptionalPhysicalRead]
    apply congrArg ((Fintype.card (Target lam C) : ℂ)⁻¹ * ·)
    refine Finset.sum_congr rfl fun s _ => ?_
    apply congrArg ((Fintype.card (Code lam C) : ℂ)⁻¹ * ·)
    refine Finset.sum_congr rfl fun π _ => ?_
    apply congrArg ((Fintype.card (Control (run anchor)) : ℂ)⁻¹ * ·)
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun q _ => ?_
    exact hRead s π a q o
  rw [hEq]
  exact originalForestOptionalPhysicalRead_centered anchor other spec leaf fallback H base (fun _ => Q) label row budget mass M h
    hFinal hNonempty hBudget hMass hWeight hSum hBase hFallback hLow aux hCount

end

end QSampVerif.HNTest.NativeMeasurement


