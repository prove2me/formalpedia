-- Prove2me | Definitions.hex_4e.hex_e3.Def_CVQC_CCZ_8e373e0496
-- name    : CVQC_CCZ_8e373e0496
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T21:12:19.934011+00:00
-- url     : https://prove2.me/theorems/4ee336c1-300e-5ffc-84d2-db1da4ed15e3
-- title:
--   CCZ Native Original Arbitrary Clear Factor
-- statement:
--   - **CCZ Native Original Arbitrary Clear Factor.** The local clear data and all original lower output words after the fourteen uses. The children may be completely arbitrary.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalArbitraryClearFactor](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalArbitraryClearFactor.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalArbitraryClearFactor.lean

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

import Definitions.hex_26.hex_32.Def_CVQC_CCZ_a888d84381
import Definitions.hex_62.hex_04.Def_CVQC_CCZ_9849c0d5ab
import Definitions.hex_aa.hex_69.Def_CVQC_CCZ_d3839094d0
import Definitions.hex_d4.hex_38.Def_CVQC_CCZ_47baa1a343



set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7300
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
private abbrev Ext := P.OriginalDecoderExternalReference node member
private abbrev Passive := P.OriginalNodePassiveSpectators node member
private abbrev N := 14*10
private abbrev Mask (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 N
private abbrev SynWord (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev Children (v : ℕ) := Fin 14 → RegisterBasis v 3
private abbrev Outcomes (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord) :=
  FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
    (nativeUseLayerOriginalAcceptAt v split tr π raw b) 0 N

private noncomputable def clearSyndromeContract {v : ℕ} {R : Type*}
    (π : Equiv.Perm (Positions v)) (s : SynWord v) (ψ : RegisterBasis v 42 → R → ℂ) : RegisterBasis v 42 → R → ℂ :=
  let raw := nativeOriginalSyndromeWord v s
  physicalSyndromeRead (runSyndromeCipher (syndromeReadProduct ψ (clearSyndromeAncillas v)))
    (fun j c => raw.1 j c ∘ π,fun j c => raw.2 j c ∘ π)

private theorem clearSyndromeContract_mulRef {v : ℕ} {R S : Type*}
    (π : Equiv.Perm (Positions v)) (s : SynWord v) (f : R → S) (g : R → ℂ)
    (ψ : RegisterBasis v 42 → S → ℂ) (a : RegisterBasis v 42) (r : R) :
    clearSyndromeContract π s (fun a r => ψ a (f r) * g r) a r =
      clearSyndromeContract π s ψ a (f r) * g r := by
  let B := syndromeReadProduct ψ (clearSyndromeAncillas v)
  have hB : syndromeReadProduct (fun a r => ψ a (f r) * g r) (clearSyndromeAncillas v) = fun a r => B a (f r) * g r := by
    funext a r
    simp only [syndromeReadProduct,B,mul_assoc]
  unfold clearSyndromeContract
  rw [hB]
  simp only [runSyndromeCipher_eq_word,runAddressedCnotCipher_carryReference,physicalSyndromeRead,Finset.sum_mul,mul_assoc]
  rfl

private theorem clearPacked_mulRef {v : ℕ} {R S : Type*}
    (f : R → S) (g : R → ℂ) (ψ : RegisterBasis v 42 → S → ℂ)
    (w : Fin 11 → BellRecord v) (r : OriginalDecoderPadReference v R) :
    originalDecoderClearPacked (fun a r => ψ a (f r) * g r) (w ∘ Subtype.val,r) =
      originalDecoderClearPacked ψ (w ∘ Subtype.val,(r.1,r.2.1,f r.2.2)) * g r.2.2 := by
  unfold originalDecoderClearPacked originalDecoderPackedInput
  dsimp only
  simp only [runThreeBlockCnot_eq_word,runAddressedCnotCipher_carryReference]
  ring

/-- The local clear data and all original lower output words after the
fourteen uses. The children may be completely arbitrary. -/
noncomputable def originalNodeLocalDecoderData
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (q : Mask v) (y : Outcomes v split tr π raw b) (ψ : Children v → ℂ)
    (a : RegisterBasis v 42) (l : SyndromeRetiredBank v) : ℂ :=
  let T := nativeUseLayerTerminalEquiv v split tr Unit
  let ξ := originalNodeBareWorkingColumn v (fun u (_ : Unit) => ψ u)
  nativeUseLayerPhysicalClearRead v split tr π raw b q y ξ
    (T.symm (((fun i j => a (transversalAddress i j)),(fun i j => l (i,j))),()))

/-- The thirty-six original syndrome rows, inverse-CNOT program and
fresh H pairs carry the prepared local amplitude independently of the
untouched coherent input on the physical exterior. -/
noncomputable def originalNodeLocalBellInput
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (q : Mask v) (y : Outcomes v split tr π raw b) (s : SynWord v) (ψ : Children v → ℂ)
    (w : Fin 11 → BellRecord v) (r : OriginalDecoderPadReference v (SyndromeRetiredBank v)) : ℂ :=
  originalDecoderClearPacked (clearSyndromeContract π s (originalNodeLocalDecoderData split tr π raw b q y ψ))
    (w ∘ Subtype.val,r)

/-- At every weight and for the actual original strict use history,
the original Bell input carries the same untouched amplitude as the
first physical 140-use input. -/
theorem originalNodeArbitraryBellInput_factor
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (q : Mask v) (y : Outcomes v split tr π raw b) (s : SynWord v) (ψ : Children v → ℂ)
    (c : P.Passive node member → ℂ) :
    let T := nativeUseLayerTerminalEquiv v split tr (P.Passive node member)
    let ξ := P.originalNodeClearWorkingInput node member (fun u r => ψ u * c r)
    let D := P.originalNodeArbitraryDecoderData node member split tr
      (fun w r => nativeUseLayerPhysicalClearRead v split tr π raw b q y ξ (T.symm (w,r)))
    let L := P.originalDecoderLowerBasis node member
    let E := P.originalNodeDecoderPassiveSpectators node member split tr
    ∀ w (r : OriginalDecoderPadReference v (P.Ext node member)),
      P.originalDecoderClearRows node member (P.originalSyndromeArbitraryClearRow node member π s D) w r =
        originalNodeLocalBellInput split tr π raw b q y s ψ w (r.1,r.2.1,(L r.2.2).1) * c (E r.2.2) := by
  intro T ξ D L E w r
  let f : P.Passive node member → Unit := fun _ => ()
  let ζ := originalNodeBareWorkingColumn v (fun u (_ : Unit) => ψ u)
  have hξ : ξ = fun x => c x.2 * ζ (nativeUseLayerBareMapRef v 0 f x) := by
    funext x
    unfold ξ ζ originalNodeClearWorkingInput originalNodeBareWorkingColumn nativeUseLayerBareMapRef
    dsimp only
    ring
  let T₀ := nativeUseLayerTerminalEquiv v split tr Unit
  have hTerminal (a : NativeUseLayerRegister v split tr N (P.Passive node member)) :
      T₀ (nativeUseLayerMapRef v split tr N f a) = ((T a).1,()) := rfl
  have hRead (w : (Fin 14 → RegisterBasis v 3) × (Fin 14 → RegisterBasis v 6)) (t : P.Passive node member) :
      nativeUseLayerPhysicalClearRead v split tr π raw b q y ξ (T.symm (w,t)) =
        nativeUseLayerPhysicalClearRead v split tr π raw b q y ζ (T₀.symm (w,())) * c t := by
    rw [hξ,nativeUseLayerPhysical_futureTensor_mulRef]
    let a := T.symm (w,t)
    have h := hTerminal a
    rw [show T a = (w,t) from T.apply_symm_apply _] at h
    have hz : nativeUseLayerMapRef v split tr N f a = T₀.symm (w,()) := T₀.eq_symm_apply.mpr h
    change c a.2 * nativeUseLayerPhysicalClearRead v split tr π raw b q y ζ
      (nativeUseLayerMapRef v split tr N f a) = _
    rw [hz,mul_comm]
    rfl
  let A := originalNodeLocalDecoderData split tr π raw b q y ψ
  have hD : D = fun a r => A a (L r).1 * c (E r) := by
    funext a r
    unfold D originalNodeArbitraryDecoderData
    dsimp only
    rw [hRead]
    have hLower : P.originalUseDecoderLowerBank node member r = fun i j => (L r).1 (i,j) := by
      funext i j
      exact (P.originalDecoderLowerBasis_at node member r i j).symm
    unfold A originalNodeLocalDecoderData
    rw [hLower]
  change originalDecoderClearPacked (clearSyndromeContract π s D) (w ∘ Subtype.val,r) = _
  rw [hD]
  have hS : clearSyndromeContract π s (fun a r => A a (L r).1 * c (E r)) =
      fun a r => clearSyndromeContract π s A a (L r).1 * c (E r) :=
    funext fun a => funext fun r => clearSyndromeContract_mulRef π s (fun r => (L r).1) (fun r => c (E r)) A a r
  rw [hS]
  exact clearPacked_mulRef (fun r => (L r).1) (fun r => c (E r)) (clearSyndromeContract π s A) w r

private theorem preparedCheckBank_weight {v : ℕ} (n : ℕ) (f : Report v → ℂ)
    (h : (∑ p, ‖f p‖ ^ 2) = 1) :
    (∑ A : Fin 3 → Fin n → Report v, ‖∏ j, ∏ c, f (A j c)‖ ^ 2) = 1 := by
  simp only [norm_prod,← Finset.prod_pow]
  rw [← Fintype.prod_sum (fun _ : Fin 3 => fun b : Fin n → Report v => ∏ c, ‖f (b c)‖ ^ 2)]
  apply Finset.prod_eq_one
  intro _ _
  rw [← Fintype.prod_sum (fun _ : Fin n => fun z : Report v => ‖f z‖ ^ 2)]
  simp only [h,Finset.prod_const_one]

private theorem clearSyndromeReadProduct_weight {v : ℕ} {R : Type*}
    (ψ : RegisterBasis v 42 → R → ℂ) (r : R) :
    (∑ a : RegisterBasis v 78, ‖syndromeReadProduct ψ (clearSyndromeAncillas v) a r‖ ^ 2) =
      ∑ a : RegisterBasis v 42, ‖ψ a r‖ ^ 2 := by
  let E := syndromeRegisterBasis (Report v)
  let zeroColumn (z : Report v) := (clearSyndromeAncillas v).1 0 0 z ()
  let plusColumn (z : Report v) := (clearSyndromeAncillas v).2 0 0 z ()
  have hZero : (∑ z, ‖zeroColumn z‖ ^ 2) = 1 := by
    unfold zeroColumn clearSyndromeAncillas
    rw [encodeWithTraps_preserves_weight]
    change (∑ z : Bool, ‖(if z then (0 : ℂ) else 1)‖ ^ 2) = 1
    simp
  have hPlus : (∑ z, ‖plusColumn z‖ ^ 2) = 1 := by
    unfold plusColumn clearSyndromeAncillas
    rw [encodeWithTraps_preserves_weight]
    change (∑ z : Bool, ‖hadamard z false‖ ^ 2) = 1
    have hH : hadamardᴴ * hadamard = 1 := by
      rw [show hadamardᴴ = hadamard by
        ext a b
        cases a <;> cases b <;> simp [hadamard,Complex.conj_ofReal,← Complex.ofReal_inv]]
      exact hadamard_mul_self
    have h := nativePlainMass_isometry hadamard hH (fun z : Bool => if z = false then 1 else 0)
    have hVec : hadamard *ᵥ (fun z : Bool => if z = false then 1 else 0) = fun a => hadamard a false := by
      funext a
      simp [Matrix.mulVec,dotProduct]
    rw [hVec] at h
    simpa [nativePlainMass,Fintype.sum_bool] using h
  let Z (d : Fin 3 → Fin 9 → Report v) := ∏ j, ∏ c, zeroColumn (d j c)
  let X (d : Fin 3 → Fin 3 → Report v) := ∏ j, ∏ c, plusColumn (d j c)
  let term (x : RegisterBasis v 42 × (Fin 3 → Fin 3 → Report v) × (Fin 3 → Fin 9 → Report v)) :=
    ‖Z x.2.2 * X x.2.1 * ψ x.1 r‖ ^ 2
  change (∑ a : RegisterBasis v 78, term (E a)) = _
  rw [Equiv.sum_comp E,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  simp only [term,Fintype.sum_prod_type,norm_mul,mul_pow,← Finset.sum_mul,← Finset.mul_sum]
  have hX : (∑ d, ‖X d‖ ^ 2) = 1 := preparedCheckBank_weight 3 plusColumn hPlus
  have hZ : (∑ d, ‖Z d‖ ^ 2) = 1 := preparedCheckBank_weight 9 zeroColumn hZero
  simp only [hX,hZ,one_mul]

private theorem clearSyndromeContract_weight {v : ℕ} {R : Type*}
    (π : Equiv.Perm (Positions v)) (ψ : RegisterBasis v 42 → R → ℂ) (r : R) :
    (∑ s : SynWord v, ∑ a : RegisterBasis v 42, ‖clearSyndromeContract π s ψ a r‖ ^ 2) =
      ∑ a : RegisterBasis v 42, ‖ψ a r‖ ^ 2 := by
  let E : Fin 78 × Fin (3*7^v) ≃ Fin (78*(3*7^v)) := finProdFinEquiv
  let place := E.toEmbedding
  let S := AmbientPacketReference place
  have hUnique : ∀ z : S, z = 0 := by
    intro z
    funext j
    exact (j.2 (Set.mem_range.mpr (E.surjective j.val))).elim
  let : Unique S := ⟨⟨0⟩,hUnique⟩
  let U := nativeOriginalSyndromePrepare place
  let φ := syndromeReadProduct (fun a (_ : S) => ψ a r) (clearSyndromeAncillas v)
  let ψ₀ := ambientPacketState place φ
  let rotate (p : Equiv.Perm (Positions v)) (b : SyndromeRegisters (Report v)) : SyndromeRegisters (Report v) :=
    (fun j c => b.1 j c ∘ p,fun j c => b.2 j c ∘ p)
  let Rpt : Equiv.Perm (SyndromeRegisters (Report v)) :=
    ⟨rotate π,rotate π.symm,
      fun p => by apply Prod.ext <;> funext j c t <;> simp [rotate],
      fun p => by apply Prod.ext <;> funext j c t <;> simp [rotate]⟩
  let W := ((nativeOriginalSyndromeWord v).trans Rpt).trans (nativeOriginalSyndromeWord v).symm
  have hRow (s : SynWord v) (a : RegisterBasis v 42) (z : S) :
      (U *ᵥ ψ₀) (W s,a,z) = clearSyndromeContract π s ψ a r := by
    dsimp only [U,ψ₀]
    rw [nativeOriginalSyndromePrepare_apply]
    change physicalSyndromeRead (runSyndromeCipher φ) (nativeOriginalSyndromeWord v (W s)) a z = _
    have hW : nativeOriginalSyndromeWord v (W s) = Rpt (nativeOriginalSyndromeWord v s) := Equiv.apply_symm_apply _ _
    rw [hW]
    change clearSyndromeContract π s (fun a (_ : S) => ψ a r) a z = _
    simpa only [mul_one] using clearSyndromeContract_mulRef π s (fun _ : S => r) (fun _ => 1) ψ a z
  have hOut : (∑ s : SynWord v, ∑ a : RegisterBasis v 42, ‖clearSyndromeContract π s ψ a r‖ ^ 2) =
      nativePlainMass (U *ᵥ ψ₀) := by
    let f (s : SynWord v) := ∑ a : RegisterBasis v 42, ∑ z : S, ‖(U *ᵥ ψ₀) (s,a,z)‖ ^ 2
    calc
      _ = ∑ s : SynWord v, f (W s) := by simp only [f,hRow,Fintype.sum_unique]
      _ = ∑ s : SynWord v, f s := Equiv.sum_comp W f
      _ = _ := by simp only [nativePlainMass,Fintype.sum_prod_type,f,Fintype.sum_unique]
  have hIn : nativePlainMass ψ₀ = ∑ a : RegisterBasis v 42, ‖ψ a r‖ ^ 2 := by
    unfold nativePlainMass
    let f (z : RegisterBasis v 78 × S) := ‖φ z.1 z.2‖ ^ 2
    change (∑ x, f (ambientPacketBasis place x)) = _
    rw [Equiv.sum_comp (ambientPacketBasis place)]
    simp only [Fintype.sum_prod_type,f,Fintype.sum_unique]
    exact clearSyndromeReadProduct_weight ψ r
  rw [hOut,nativePlainMass_isometry U (nativeOriginalSyndromePrepare_isometry place) ψ₀,hIn]

/-- The clear local Bell input, summed over all strictly accepted
syndrome words, spends at most the complete local 140-use clear row. -/
theorem originalNodeLocalBellInput_totalMass_le
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (q : Mask v) (y : Outcomes v split tr π raw b) (shift : SynWord v) (ψ : Children v → ℂ) :
    (∑ s ∈ nativeOriginalSyndromeAccept v π,
      ∑ x : (Fin 11 → BellRecord v) × OriginalDecoderPadReference v (SyndromeRetiredBank v),
        ‖originalNodeLocalBellInput split tr π raw b q y (s+shift) ψ x.1 x.2‖ ^ 2) ≤
      ∑ r : SyndromeRetiredBank v, ∑ a : RegisterBasis v 42,
        ‖originalNodeLocalDecoderData split tr π raw b q y ψ a r‖ ^ 2 := by
  let D := originalNodeLocalDecoderData split tr π raw b q y ψ
  let val (s : SynWord v) := ∑ r : SyndromeRetiredBank v, ∑ a : RegisterBasis v 42, ‖clearSyndromeContract π s D a r‖ ^ 2
  have hMass (s : SynWord v) : (∑ x : (Fin 11 → BellRecord v) × OriginalDecoderPadReference v (SyndromeRetiredBank v),
      ‖originalNodeLocalBellInput split tr π raw b q y s ψ x.1 x.2‖ ^ 2) = val s :=
    originalDecoderClearPacked_weight (clearSyndromeContract π s D)
  simp only [hMass]
  calc
    _ ≤ ∑ s : SynWord v, val (s+shift) := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    _ = ∑ s : SynWord v, val s := Equiv.sum_comp (Equiv.addRight shift) val
    _ = _ := by
      unfold val
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun r _ => clearSyndromeContract_weight π D r

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout


