-- Prove2me | Definitions.hex_09.hex_28.Def_CVQC_CCZ_e9bb6e57df
-- name    : CVQC_CCZ_e9bb6e57df
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T21:30:28.292962+00:00
-- url     : https://prove2.me/theorems/0928914b-e1c3-52ea-a3ca-925a8488c6ac
-- title:
--   CCZ Native Original First High Future Charge
-- statement:
--   - **CCZ Native Original First High Future Charge.** For a fixed code, only the unchecked-location event can contribute first-high mass. The reference on its right is independent of the clear live columns, which permits previous clear refinements to be grouped before averaging the code.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalFirstHighFutureCharge](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalFirstHighFutureCharge.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalFirstHighFutureCharge.lean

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

import Definitions.hex_8b.hex_f9.Def_CVQC_CCZ_62bb5895b9
import Definitions.hex_6a.hex_a6.Def_CVQC_CCZ_be12585b51
import Definitions.hex_90.hex_aa.Def_CVQC_Authentication_93d760f659



set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 8500
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix Kronecker MatrixOrder ComplexOrder

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
  (P : CCZGlobalPreparationLayout v depth ambient before after)
  (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev N := 14*10
private abbrev Passive := P.OriginalNodePassiveSpectators node member
private abbrev Load := P.OriginalNodeLoadedReference node member
private abbrev Alt (v : ℕ) := Fin 14 → Fin 3 → GadgetMemberEndpoint 2 → Report v
private abbrev Inactive (v : ℕ) := OriginalDecoderInactiveSlot → Report v
private abbrev SynWord (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev Mask (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 N
private abbrev Read (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (bad : Fin 14) :=
  {j : Fin (14*59) // (nativeUsePacketOrder split j).1 ≠ bad} ⊕ (Fin 11 × Fin 2)

private theorem nestedReference_mean {I L J R O : Type*} [Fintype I] [Fintype L] [Fintype J]
    [Fintype R] [Fintype O] [DecidableEq L] [DecidableEq J] (ρ : I → Matrix R R ℂ)
    (Q : Matrix O (L × J × R) ℂ) (Ω : Matrix R R ℂ)
    (h : (Fintype.card I : ℂ)⁻¹ • (∑ i, ρ i) = Ω) :
    (Fintype.card I : ℝ)⁻¹ * (∑ i, refMass (liveReference L (liveReference J (ρ i))) Q) =
      refMass (liveReference L (liveReference J Ω)) Q := by
  rw [← refMass_sum,← refMass_realScale,← h]
  simp only [Complex.ofReal_inv,Complex.ofReal_natCast]
  apply congrArg (fun M => refMass M Q)
  ext a b
  simp only [liveReference,Matrix.smul_apply,Matrix.sum_apply,Matrix.kroneckerMap_apply,smul_eq_mul,
    ← Finset.mul_sum]
  ring

private theorem realMean_sum {I J : Type*} [Fintype I] [Fintype J] (a : ℝ) (f : I → J → ℝ) :
    a * (∑ i, ∑ j, f i j) = ∑ j, a * ∑ i, f i j := by
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

/-- For a fixed code, only the unchecked-location event can
contribute first-high mass. The reference on its right is independent
of the clear live columns, which permits previous clear refinements
to be grouped before averaging the code. -/
theorem originalNodeRetiredFirstHigh_futurePad_pointwise {n roles total : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (cap : ℕ) (F : NativePacketPathFields n)
    (bad : Fin 14) (q : Mask v) (s : SynWord v × SynWord v) (d : OriginalDecoderPauliTape v)
    (aux : Equiv.Perm (Positions v) → UseAuxiliaryPads (Pad (Positions v)))
    (magic : Equiv.Perm (Positions v) → CoordinateTriple v → ℂ)
    (opened : Equiv.Perm (Positions v) → OriginalNodeOpenedKeys v) (order : Fin 14 → Fin 3 → Bool)
    (future : Fin roles × Fin (3*7^v) ↪ Fin ambient) (all : Fin total × Fin (3*7^v) ↪ Fin ambient)
    (hApart : Disjoint (Set.range (P.fullBankPlace node member)) (Set.range future))
    (hAll : Set.range all = Set.range (P.fullBankPlace node member) ∪ Set.range future)
    (ψ : Equiv.Perm (Positions v) → RegisterBasis v roles → ℂ) (hNorm : ∀ π, nativePlainMass (ψ π) = 1)
    (ξ : AmbientPacketReference all → ℂ)
    (G : Matrix (Qubits n) (NativeUseLayerRegister v split tr N (P.Load node member)) ℂ)
    (hWidth : ∀ j : Fin 11, 2*(3*7^v) ≤ ((List.ofFn ((originalNodeFieldSuffix F 143).raw j)).take cap).length)
    (π : Equiv.Perm (Positions v)) (hMagic : nativePlainMass (magic π) ≤ 1)
    (j : Read split bad)
    (hFirst : firstOneBadHighRead v split bad (nativeUseLayerTapeTable v q) ((nativeOriginalSyndromeMaskEquiv v).symm s)
      (originalDecoderHistoryPads (originalDecoderAbsolutePauliTape d)) = some j)
    (raw : Fin 14 → UseRawRecord v := nativeCCZOriginalLayerRaw v cap (originalNodeFieldSuffix F 1)) :
    let p := P.fullBankPlace node member
    let D := originalCCZOutsideReferenceEquiv p future all hApart hAll
    let E := originalNodeKeyTapeEquiv node member tr
    let χ (π : Equiv.Perm (Positions v)) (k : RegisterKeys v roles) (r : AmbientPacketReference p) :=
      (packetBankPadMatrix π k *ᵥ ψ π) (D r).1 * ξ (D r).2
    let η (π : Equiv.Perm (Positions v)) (k : RegisterKeys v roles) (u : OriginalNodeUnopenedKeys v) (r : P.Passive node member) :=
      P.originalNodePreparedInactiveColumn node member π (E.symm (opened π,u)).1 order r * χ π k r.2
    let records (i : Fin 14) := (useBankRawRecordEquiv v).symm (raw i)
    let BF := originalNodeFieldSuffix F 143
    let syn := (nativeOriginalSyndromeMaskEquiv v).symm s
    let Q := P.originalNodeCiphertextTail node member cap F s d (P.originalNodeUseTerminalOuter node member split tr records G)
    let K (i : Inactive v) (l : SyndromeRetiredBank v) := P.originalNodeFrontierBellOuter node member split tr records Q i l
    let Ω := (liveReference (RegisterBasis v roles) (amplitudeDensity ξ)).submatrix D D
    let R := liveReference (RegisterBasis v 3) (liveReference (Alt v) Ω)
    let t := oneBadReadSupport v split bad (nativeUseLayerTapeTable v q) syn
      (originalDecoderHistoryPads (originalDecoderAbsolutePauliTape d)) j
    (Fintype.card (RegisterKeys v roles) : ℝ)⁻¹ * ∑ k : RegisterKeys v roles,
      (Fintype.card (OriginalNodeUnopenedKeys v) : ℝ)⁻¹ * ∑ u : OriginalNodeUnopenedKeys v,
        P.originalNodeRetiredBellRefinementMass node member split tr π cap BF raw q syn d
          (P.originalNodeClearWorkingInput node member (originalNodeOneBadChildColumn v bad (magic π) (η π k u))) Q ≤
      if t.map π.symm.toEmbedding ⊆ (oneBadReadBasis (split := split) (bad := bad) j).unchecked
      then ∑ i : Inactive v, ∑ l : SyndromeRetiredBank v, refMass R (K i l) else 0 := by
  intro p D E χ η records BF syn Q K Ω R t
  let ρ (k : RegisterKeys v roles) := liveReference (RegisterBasis v 3)
    (liveReference (Alt v) (amplitudeDensity (χ π k)))
  let μ := ∑ i : Inactive v, ∑ l : SyndromeRetiredBank v, refMass R (K i l)
  let a := (Fintype.card (RegisterKeys v roles) : ℝ)⁻¹
  let mass (k : RegisterKeys v roles) :=
    (Fintype.card (OriginalNodeUnopenedKeys v) : ℝ)⁻¹ * ∑ u : OriginalNodeUnopenedKeys v,
      P.originalNodeRetiredBellRefinementMass node member split tr π cap BF raw q syn d
        (P.originalNodeClearWorkingInput node member (originalNodeOneBadChildColumn v bad (magic π) (η π k u))) Q
  let test := t.map π.symm.toEmbedding ⊆ (oneBadReadBasis (split := split) (bad := bad) j).unchecked
  have hPoint (k : RegisterKeys v roles) :
      mass k ≤ if test then ∑ i : Inactive v, ∑ l : SyndromeRetiredBank v, refMass (ρ k) (K i l) else 0 :=
    P.originalNodeRetiredFirstHigh_unopenedCharge node member split tr π cap F bad q s d
      (aux π) (magic π) (opened π) order (χ π k) G hWidth hMagic j hFirst raw
  by_cases h : test
  · rw [if_pos h]
    calc
      _ ≤ a * ∑ k, ∑ i : Inactive v, ∑ l : SyndromeRetiredBank v, refMass (ρ k) (K i l) := by
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg _))
        exact Finset.sum_le_sum fun k _ => (hPoint k).trans_eq (if_pos h)
      _ = _ := by
        rw [realMean_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [realMean_sum]
        apply Finset.sum_congr rfl
        intro l _
        have hTwirl := originalCCZFuturePad_average p future all hApart hAll π (ψ π) (hNorm π) ξ
        exact nestedReference_mean (fun k => amplitudeDensity (χ π k)) (K i l) Ω hTwirl
  · rw [if_neg h]
    have hZero : (∑ k, mass k) ≤ ∑ _ : RegisterKeys v roles, (0 : ℝ) :=
      Finset.sum_le_sum fun k _ => (hPoint k).trans_eq (if_neg h)
    exact (mul_le_mul_of_nonneg_left hZero (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq (by simp)

/-- In one fixed complete original ciphertext history, the first-high
probability over the original code permutation and all unopened pads
is bounded by the same normalized next-frontier reference. The future
plaintext may depend on the permutation while the coherent exterior
and the full ciphertext operator stay fixed. -/
theorem originalNodeRetiredFirstHigh_futurePad_permAverage {n roles total : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (cap : ℕ) (F : NativePacketPathFields n)
    (bad : Fin 14) (q : Mask v) (s : SynWord v × SynWord v) (d : OriginalDecoderPauliTape v)
    (aux : Equiv.Perm (Positions v) → UseAuxiliaryPads (Pad (Positions v)))
    (magic : Equiv.Perm (Positions v) → CoordinateTriple v → ℂ)
    (opened : Equiv.Perm (Positions v) → OriginalNodeOpenedKeys v) (order : Fin 14 → Fin 3 → Bool)
    (future : Fin roles × Fin (3*7^v) ↪ Fin ambient) (all : Fin total × Fin (3*7^v) ↪ Fin ambient)
    (hApart : Disjoint (Set.range (P.fullBankPlace node member)) (Set.range future))
    (hAll : Set.range all = Set.range (P.fullBankPlace node member) ∪ Set.range future)
    (ψ : Equiv.Perm (Positions v) → RegisterBasis v roles → ℂ) (hNorm : ∀ π, nativePlainMass (ψ π) = 1)
    (ξ : AmbientPacketReference all → ℂ)
    (G : Matrix (Qubits n) (NativeUseLayerRegister v split tr N (P.Load node member)) ℂ)
    (hWidth : ∀ j : Fin 11, 2*(3*7^v) ≤ ((List.ofFn ((originalNodeFieldSuffix F 143).raw j)).take cap).length)
    (hMagic : ∀ π, nativePlainMass (magic π) ≤ 1)
    (j : Read split bad)
    (hFirst : firstOneBadHighRead v split bad (nativeUseLayerTapeTable v q) ((nativeOriginalSyndromeMaskEquiv v).symm s)
      (originalDecoderHistoryPads (originalDecoderAbsolutePauliTape d)) = some j)
    (raw : Fin 14 → UseRawRecord v := nativeCCZOriginalLayerRaw v cap (originalNodeFieldSuffix F 1)) :
    let p := P.fullBankPlace node member
    let D := originalCCZOutsideReferenceEquiv p future all hApart hAll
    let E := originalNodeKeyTapeEquiv node member tr
    let χ (π : Equiv.Perm (Positions v)) (k : RegisterKeys v roles) (r : AmbientPacketReference p) :=
      (packetBankPadMatrix π k *ᵥ ψ π) (D r).1 * ξ (D r).2
    let η (π : Equiv.Perm (Positions v)) (k : RegisterKeys v roles) (u : OriginalNodeUnopenedKeys v) (r : P.Passive node member) :=
      P.originalNodePreparedInactiveColumn node member π (E.symm (opened π,u)).1 order r * χ π k r.2
    let records (i : Fin 14) := (useBankRawRecordEquiv v).symm (raw i)
    let BF := originalNodeFieldSuffix F 143
    let syn := (nativeOriginalSyndromeMaskEquiv v).symm s
    let Q := P.originalNodeCiphertextTail node member cap F s d (P.originalNodeUseTerminalOuter node member split tr records G)
    let K (i : Inactive v) (l : SyndromeRetiredBank v) := P.originalNodeFrontierBellOuter node member split tr records Q i l
    let Ω := (liveReference (RegisterBasis v roles) (amplitudeDensity ξ)).submatrix D D
    let R := liveReference (RegisterBasis v 3) (liveReference (Alt v) Ω)
    (Fintype.card (Equiv.Perm (Positions v)) : ℝ)⁻¹ * ∑ π : Equiv.Perm (Positions v),
      (Fintype.card (RegisterKeys v roles) : ℝ)⁻¹ * ∑ k : RegisterKeys v roles,
      (Fintype.card (OriginalNodeUnopenedKeys v) : ℝ)⁻¹ * ∑ u : OriginalNodeUnopenedKeys v,
        P.originalNodeRetiredBellRefinementMass node member split tr π cap BF raw q syn d
          (P.originalNodeClearWorkingInput node member (originalNodeOneBadChildColumn v bad (magic π) (η π k u))) Q ≤
      (2/3 : ℝ)^(3^v) * ∑ i : Inactive v, ∑ l : SyndromeRetiredBank v, refMass R (K i l) := by
  intro p D E χ η records BF syn Q K Ω R
  let H := Equiv.Perm (Positions v)
  let t := oneBadReadSupport v split bad (nativeUseLayerTapeTable v q) syn
    (originalDecoderHistoryPads (originalDecoderAbsolutePauliTape d)) j
  let test (π : H) := t.map π.symm.toEmbedding ⊆ (oneBadReadBasis (split := split) (bad := bad) j).unchecked
  let μ := ∑ i : Inactive v, ∑ l : SyndromeRetiredBank v, refMass R (K i l)
  let a := (Fintype.card (RegisterKeys v roles) : ℝ)⁻¹
  let mass (π : H) (k : RegisterKeys v roles) :=
    (Fintype.card (OriginalNodeUnopenedKeys v) : ℝ)⁻¹ * ∑ u : OriginalNodeUnopenedKeys v,
      P.originalNodeRetiredBellRefinementMass node member split tr π cap BF raw q syn d
        (P.originalNodeClearWorkingInput node member (originalNodeOneBadChildColumn v bad (magic π) (η π k u))) Q
  have hBudget (π : H) : a * (∑ k, mass π k) ≤ if test π then μ else 0 :=
    P.originalNodeRetiredFirstHigh_futurePad_pointwise node member split tr cap F bad q s d
      aux magic opened order future all hApart hAll ψ hNorm ξ G hWidth π (hMagic π) j hFirst raw
  have hΩ : Ω.PosSemidef :=
    (liveReference_pos (L := RegisterBasis v roles) _ (Matrix.posSemidef_vecMulVec_self_star ξ)).submatrix D
  have hR : R.PosSemidef :=
    liveReference_pos (L := RegisterBasis v 3) _ (liveReference_pos (L := Alt v) _ hΩ)
  have hμ : 0 ≤ μ := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ =>
    (Complex.nonneg_iff.mp (hR.mul_mul_conjTranspose_same (K i l)).trace_nonneg).1
  have ht : 3^v ≤ t.card :=
    (firstOneBadHighRead_some v split bad (nativeUseLayerTapeTable v q) syn
      (originalDecoderHistoryPads (originalDecoderAbsolutePauliTape d)) j hFirst).1
  let basis := oneBadReadBasis (split := split) (bad := bad) j
  have hCount : Fintype.card (Positions v) = 3*7^v := by simp [Positions,Fintype.card_prod]
  have hUnchecked : (basis.unchecked : Finset (Positions v)).card = 2*7^v := by
    simpa only [Fintype.card_fin] using unchecked_card (ι := Fin (7^v)) basis
  have hh (π : H) : a * (∑ k, mass π.symm k) ≤
      if t.map π.toEmbedding ⊆ basis.unchecked then μ else 0 := by
    simpa only [test,Equiv.symm_symm,basis] using hBudget π.symm
  have h := highWeightMeasurement_mass_le (V := Positions v) (7^v) (3^v)
    hCount t basis.unchecked ht hUnchecked μ hμ (fun π : H => a * ∑ k, mass π.symm k) hh
  rw [show (∑ π : H, a * ∑ k, mass π.symm k) = ∑ π : H, a * ∑ k, mass π k from
    Equiv.sum_comp (Equiv.inv H) (fun π : H => a * ∑ k, mass π k)] at h
  exact h.trans_eq (mul_comm _ _)

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout


