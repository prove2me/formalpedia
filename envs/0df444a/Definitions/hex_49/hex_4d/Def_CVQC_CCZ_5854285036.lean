-- Prove2me | Definitions.hex_49.hex_4d.Def_CVQC_CCZ_5854285036
-- name    : CVQC_CCZ_5854285036
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T19:10:26.202757+00:00
-- url     : https://prove2.me/theorems/494dd0c4-38d5-5996-ad4f-f2b7ce9350b0
-- title:
--   CCZ Native Original Adaptive Budget
-- statement:
--   - **CCZ Native Original Adaptive Budget.** The reference mass of the literal arbitrary native prover is conserved through the full fourteen-invocation CCZ layer. Each per-cut selector extracts only the original clipped authenticated word.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalAdaptiveBudget](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalAdaptiveBudget.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalAdaptiveBudget.lean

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

import Definitions.hex_18.hex_c2.Def_CVQC_CCZ_e051fc5bf1
import Definitions.hex_7d.hex_3d.Def_CVQC_CCZ_e23cf4aabb
import Definitions.hex_66.hex_e2.Def_CVQC_CCZ_59dfb457a0
import Definitions.hex_90.hex_aa.Def_CVQC_Authentication_93d760f659
import Definitions.hex_cb.hex_fd.Def_CVQC_Authentication_f32d006b1a



set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7600
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open QAlgorithms QAlgorithms.Complexity TrapCode Distillation NativeFixedTranscript
open scoped Classical Matrix ComplexOrder

private abbrev Cuts := 14*10

/-- The reference mass of the literal arbitrary native prover is conserved
through the full fourteen-invocation CCZ layer. Each per-cut selector
extracts only the original clipped authenticated word. -/
theorem nativeCCZOriginalLayer_adaptiveReference {v n : ℕ} {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (aux : Ref → ℂ) (cap : ℕ) (step : ℕ → RoundStep n) (next : Transcript → Str) (initial : Transcript)
    (G : Matrix (Qubits n) (NativeUseLayerRegister v split tracks 0 Ref) ℂ) :
    let m := nativeUseLayerGroupWidth v
    letI := nativePacketPauliHistoryFintype m step Cuts
    let K := nativePreparedPacketDirectHistoryOperator (C := fun k => NativeUseLayerRegister v split tracks k Ref) m step
      (fun k _ => nativeCCZOriginalLayerSelector v cap k) next initial (fun k _ => nativeUseLayerPrepareAt v split tracks k) G
    (∑ h : NativePacketPauliHistory m step Cuts, refMass (nativeUseLayerTerminalReference v split tracks aux) (K Cuts h)) =
      refMass (nativeUseLayerLiveReference v split tracks 0 aux) G := by
  intro m K
  have hEnd := nativeUseLayerTerminalReference_eq_liveReference v split tracks aux
  conv_lhs => rw [hEnd]
  refine nativePreparedPacketDirectHistory_reference_on (C := fun k => NativeUseLayerRegister v split tracks k Ref)
    m step (fun k _ => nativeCCZOriginalLayerSelector v cap k) next initial (fun k _ => nativeUseLayerPrepareAt v split tracks k)
    G (fun k => nativeUseLayerLiveReference v split tracks k aux) Cuts ?_
  intro k hk _
  let W := nativeUseLayerPrepareAt (Ref := Ref) v split tracks k
  let Ω := nativeUseLayerLiveReference v split tracks k aux
  obtain ⟨hUnit,hTransport⟩ := nativeUseLayerPrepareAt_reference v split tracks aux k hk
  change Ω = Wᴴ * extendMeasuredReference (m k) (nativeUseLayerLiveReference v split tracks (k+1) aux) * W
  change Wᴴ * W = 1 at hUnit
  change W * Ω * Wᴴ = extendMeasuredReference (m k) (nativeUseLayerLiveReference v split tracks (k+1) aux) at hTransport
  rw [← hTransport]
  calc
    Ω = (Wᴴ * W) * Ω * (Wᴴ * W) := by rw [hUnit,Matrix.one_mul,Matrix.mul_one]
    _ = _ := by simp only [Matrix.mul_assoc]

private noncomputable def originalLayerFirstHigh (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (q : FutureUseMasks (nativeUseLayerGroupWidth v) 0 Cuts) : Option (NativePacketHighRead v) :=
  let table := nativeUseLayerTapeTable v q
  if h : ∃ j, nativeUseFirstHighPacket v split table = some j then
    some ⟨(nativeUsePacketOrder split h.choose).2.basis,nativeUsePacketSupport v split table h.choose,
      (nativeUseFirstHighPacket_some v split table h.choose h.choose_spec).1⟩
  else none

set_option linter.style.haveILetI false in
/-- The complete actual native reply/Pauli history incurs the trap
probability at its very first high-weight physical packet. The bound
uses one common initial reference, including the original entangled
spectator ket and the arbitrary prover's private workspace. -/
theorem nativeCCZOriginalLayer_adaptiveHigh_mass_le {v n : ℕ} {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (η : NativeUseLayerData → ℂ) (hNorm : ∑ a, ‖η a‖ ^ 2 ≤ 1)
    (aux : Ref → ℂ) (cap : ℕ) (step : ℕ → RoundStep n) (next : Transcript → Str) (initial : Transcript)
    (G : Matrix (Qubits n) (NativeUseLayerRegister v split tracks 0 Ref) ℂ) :
    let m := nativeUseLayerGroupWidth v
    let History := NativePacketPauliHistory m step Cuts
    letI : Fintype History := nativePacketPauliHistoryFintype m step Cuts
    let select := fun k (_ : Transcript) => @nativeCCZOriginalLayerSelector v cap k (step k).outW.length
    let K := nativePreparedPacketDirectHistoryOperator (C := fun k => NativeUseLayerRegister v split tracks k Ref) m step
      select next initial (fun k _ => nativeUseLayerPrepareAt v split tracks k) G
    let fields (h : History) : NativePacketPathFields n :=
      let p := nativePacketHistoryReadPath m step next initial h select (fun _ => ∅)
      ⟨p.step,p.msg,p.raw⟩
    let q (h : History) :=
      futureUseMasksEquiv m 0 Cuts (fun j => (nativePacketHistoryCut m step h (0+j.val)).2)
    let first h := nativeUseFirstHighPacket v split (nativeUseLayerTapeTable v (q h))
    let weight (h : History) (π : Equiv.Perm (Positions v)) :=
      if ∀ k : Fin Cuts, m k ≤ ((List.ofFn ((fields h).raw k)).take cap).length then
        nativeUseLayerAcceptedTrace v split tracks π (nativeCCZOriginalLayerRaw v cap (fields h)) (q h) η aux (K Cuts h)
      else 0
    (Fintype.card (Equiv.Perm (Positions v)) : ℝ)⁻¹ *
      (∑ π : Equiv.Perm (Positions v), ∑ h : History, if (first h).isSome then weight h π else 0) ≤
      (2 / 3 : ℝ) ^ (3^v) * refMass (nativeUseLayerLiveReference v split tracks 0 aux) G := by
  intro m History select K fields q first weight
  letI : Fintype History := nativePacketPauliHistoryFintype m step Cuts
  let μ (h : History) := refMass (nativeUseLayerTerminalReference v split tracks aux) (K Cuts h)
  have hPos (h : History) : 0 ≤ μ h :=
    (RCLike.nonneg_iff.mp ((nativeUseLayerTerminalReference_posSemidef v split tracks aux).mul_mul_conjTranspose_same
      (K Cuts h)).trace_nonneg).1
  have hMass (h : History) (π : Equiv.Perm (Positions v)) : weight h π ≤ μ h := by
    unfold weight
    split
    · exact (nativeUseLayerCanonicalBranch_referenceBudget v split tracks π
        (nativeCCZOriginalLayerRaw v cap (fields h)) (q h) η aux (K Cuts h)).trans
          ((mul_le_mul_of_nonneg_right hNorm (hPos h)).trans_eq (one_mul _))
    · exact hPos h
  have hTrap (h : History) (π : Equiv.Perm (Positions v)) (r : NativePacketHighRead v)
      (hr : originalLayerFirstHigh v split (q h) = some r)
      (hc : ¬ r.support.map π.symm.toEmbedding ⊆ r.basis.unchecked) : weight h π = 0 := by
    simp only [originalLayerFirstHigh] at hr
    split at hr
    next hj =>
      obtain rfl := Option.some.inj hr
      unfold weight
      split
      · exact nativeUseLayerAcceptedTrace_caught v split tracks π (nativeCCZOriginalLayerRaw v cap (fields h))
          (q h) η aux (K Cuts h) hj.choose hj.choose_spec hc
      · rfl
    · contradiction
  have hHigh (h : History) : (originalLayerFirstHigh v split (q h)).isSome = (first h).isSome := by
    simp only [originalLayerFirstHigh]
    split
    next hj =>
      have hz : first h = some hj.choose := hj.choose_spec
      rw [hz]
      rfl
    next hj =>
      cases hz : first h with
      | none => rfl
      | some j => exact False.elim (hj ⟨j,hz⟩)
  have h := nativePacketFirstHigh_mass_le (fun h => originalLayerFirstHigh v split (q h)) weight μ hPos hMass hTrap
  rw [show ∑ h : History, μ h = refMass (nativeUseLayerLiveReference v split tracks 0 aux) G from
    nativeCCZOriginalLayer_adaptiveReference split tracks aux cap step next initial G] at h
  simpa only [hHigh] using h

end QSampVerif.CCZInjection


