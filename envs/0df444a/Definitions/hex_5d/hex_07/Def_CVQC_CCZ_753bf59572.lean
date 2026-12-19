-- Prove2me | Definitions.hex_5d.hex_07.Def_CVQC_CCZ_753bf59572
-- name    : CVQC_CCZ_753bf59572
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T16:45:19.986376+00:00
-- url     : https://prove2.me/theorems/5d07daab-e0ef-5fb0-b13a-9791aa2e7b2b
-- title:
--   CCZ Native Layer Bare Norm
-- statement:
--   - **CCZ Native Layer Bare Norm.** The original canonical initializer, with magic already supplied in its logical argument, preserves norm after all unopened banks are stripped.
--   - **CCZ Native Layer Physical Mass.** For any Fourier tape, the original loaded fourteen-use physical controller summed over every compatible accepted record and strict decoded refinement has mass at most the incoming live state.
--   - **CCZ Native Layer Reference.** Change only the external reference coordinate of a reduced native layer.
--   - **Triorthogonal Decoder Incoming Pauli.** Physical pad table of one Pauli supported on the three distinguished packet addresses.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeLayerBareNorm](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeLayerBareNorm.lean), [Lem_QSampVerif_CCZNativeLayerPhysicalMass](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeLayerPhysicalMass.lean), [Lem_QSampVerif_CCZNativeLayerReference](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeLayerReference.lean), [Lem_QSampVerif_TriorthogonalDecoderIncomingPauli](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_TriorthogonalDecoderIncomingPauli.lean), [Lem_QSampVerif_CCZNativeLayerMagicNorm](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeLayerMagicNorm.lean), [Lem_QSampVerif_CCZNativeLayerPhysicalReference](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeLayerPhysicalReference.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeLayerBareNorm.lean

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

import Definitions.hex_57.hex_b7.Def_CVQC_CCZ_38d88635b8
import Definitions.hex_31.hex_f6.Def_CVQC_CCZ_dbbb91a4df
import Definitions.hex_c6.hex_69.Def_CVQC_CCZ_0dd1f4457c
import Definitions.hex_fa.hex_0c.Def_CVQC_CCZ_12d64a49da


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeLayerBareNorm


set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxRecDepth 3500
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.CCZInjection

open QAlgorithms TrapCode Distillation
open scoped Matrix Classical

private theorem cvqcPrivate1_unique_kernel_sum {I : Type*} [Fintype I] (f : I → ℂ)
    (h : ∀ a b, f a ≠ 0 → f b ≠ 0 → a = b) :
    ‖∑ a, f a‖ ^ 2 = ∑ a, ‖f a‖ ^ 2 := by
  by_cases hSome : ∃ a, f a ≠ 0
  · obtain ⟨a,ha⟩ := hSome
    have hz (b : I) (hb : b ≠ a) : f b = 0 := by
      by_contra hn
      exact hb (h b a hn ha)
    rw [Finset.sum_eq_single a (fun b _ hb => hz b hb) (by simp),
      Finset.sum_eq_single a (fun b _ hb => by rw [hz b hb, norm_zero, zero_pow (by decide : 2 ≠ 0)]) (by simp)]
  · push Not at hSome
    simp [hSome]

private abbrev cvqcPrivate1_B (s : Fin 11) := Qubits (nativeUseWorkingCount s)

private theorem cvqcPrivate1_initial_column_mass (v : ℕ) (tr : Fin 4 ≃ Bool × Fin 2)
    (s : Fin 11) (hs : s = 0) (a : cvqcPrivate1_B s) :
    (∑ x : NativeUseBareRegister v s Unit, ‖nativeUseBareClearKernel v tr s a x‖ ^ 2) = 1 := by
  subst s
  let φ (z : Qubits 6) (_ : Unit) : ℂ := if z = a then 1 else 0
  let E : RegisterBasis v 6 ≃ NativeUseBareRegister v 0 Unit :=
    { toFun := fun x => (x,Fin.elim0,())
      invFun := Prod.fst
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨x,z,⟨⟩⟩
        have hZ : (Fin.elim0 : Fin 0 → Report v) = z := funext fun i => i.elim0
        rw [← hZ] }
  rw [← Equiv.sum_comp E]
  change (∑ x : RegisterBasis v 6, ‖1 * encodeRegister v 6 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ x ()‖ ^ 2) = 1
  simp only [one_mul, encodeRegister_total_weight]
  have h (z : Qubits 6) : ‖φ z ()‖ ^ 2 = if z = a then 1 else 0 := by
    by_cases h : z = a <;> simp [φ,h]
  simp [h]

private theorem cvqcPrivate1_column_nonzero_implies_decode (v : ℕ) (tr : Fin 4 ≃ Bool × Fin 2)
    (s : Fin 11) (a : cvqcPrivate1_B s) (x : NativeUseBareRegister v s Unit)
    (hn : nativeUseBareClearKernel v tr s a x ≠ 0) :
    decodeRegisterZ v (nativeUseWorkingCount s) (Equiv.refl _) (fun _ => ⟨0,0⟩) x.1 = some a := by
  by_contra hd
  apply hn
  unfold nativeUseBareClearKernel
  rw [encodeRegister_decodeZ_factor]
  cases he : decodeRegisterZ v (nativeUseWorkingCount s) (Equiv.refl _) (fun _ => ⟨0,0⟩) x.1 with
  | none => simp
  | some j =>
    have hja : j ≠ a := by intro r; exact hd (he.trans (congrArg some r))
    simp [hja]

/-- The original canonical initializer, with magic already supplied in
its logical argument, preserves norm after all unopened banks are stripped. -/
theorem nativeUseLayerBareEncode_initial_mass {Ref : Type*} [Fintype Ref]
    (v : ℕ) (tr : Fin 4 ≃ Bool × Fin 2) (φ : NativeUseLayerLogical 0 → Ref → ℂ) :
    nativePlainMass (nativeUseLayerBareEncode v tr 0 φ) = ∑ a, ∑ r, ‖φ a r‖ ^ 2 := by
  let X i := NativeUseBareRegister v (nativeUseLayerStage 0 i) Unit
  let K (i : Fin 14) (a : cvqcPrivate1_B (nativeUseLayerStage 0 i)) (x : X i) :=
    nativeUseBareClearKernel v tr (nativeUseLayerStage 0 i) a x
  let G (x : ∀ i, X i) (r : Ref) (a : NativeUseLayerLogical 0) : ℂ := (∏ i, K i (a i) (x i)) * φ a r
  have hUnique (x : ∀ i, X i) (r : Ref) :
      ∀ a b, G x r a ≠ 0 → G x r b ≠ 0 → a = b := by
    intro a b ha hb
    funext i
    have hA : K i (a i) (x i) ≠ 0 := by
      intro h
      apply ha
      unfold G
      rw [Finset.prod_eq_zero (Finset.mem_univ i) h, zero_mul]
    have hB : K i (b i) (x i) ≠ 0 := by
      intro h
      apply hb
      unfold G
      rw [Finset.prod_eq_zero (Finset.mem_univ i) h, zero_mul]
    exact Option.some.inj ((cvqcPrivate1_column_nonzero_implies_decode v tr _ _ _ hA).symm.trans
      (cvqcPrivate1_column_nonzero_implies_decode v tr _ _ _ hB))
  have hColumn (a : NativeUseLayerLogical 0) :
      (∑ x : ∀ i, X i, ∏ i, ‖K i (a i) (x i)‖ ^ 2) = 1 := by
    let score (i : Fin 14) (x : X i) := ‖K i (a i) x‖ ^ 2
    have hh := (Fintype.prod_sum score).symm
    have hi (i : Fin 14) : (∑ x : X i, ‖K i (a i) x‖ ^ 2) = 1 :=
      cvqcPrivate1_initial_column_mass v tr _ (nativeUseLayerStage_initial i) (a i)
    exact hh.trans (by simp only [score,hi,Finset.prod_const_one])
  change (∑ p : (∀ i, X i) × Ref, ‖∑ a, G p.1 p.2 a‖ ^ 2) = _
  simp only [cvqcPrivate1_unique_kernel_sum _ (hUnique _ _)]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  simp only [G,norm_mul,mul_pow,norm_prod,← Finset.prod_pow,← Finset.sum_mul,hColumn,one_mul]

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeLayerPhysicalMass


set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500

namespace QSampVerif.CCZInjection

open QAlgorithms TrapCode Distillation
open scoped Matrix Classical

private abbrev cvqcPrivate2_T := physicalReadPathEnd 0 (14*10)

private theorem cvqcPrivate2_futureTensor_end_mass {Ref : Type*} [Fintype Ref] (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (b : Fin 14 → UseDecodedRecord)
    {k : ℕ} (h : k = 14*10) (φ : NativeUseLayerBareRegister v k Ref → ℂ) :
    nativePlainMass (nativeUseLayerFutureTensor v split tr b k φ) = nativePlainMass φ := by
  subst k
  exact nativeUseLayerFutureTensor_finished_mass v split tr b φ

/-- For any Fourier tape, the original loaded fourteen-use physical
controller summed over every compatible accepted record and strict
decoded refinement has mass at most the incoming live state. -/
theorem nativeUseLayerPhysical_loadedMass_le {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v)
    (q : FutureUseMasks (nativeUseLayerGroupWidth v) 0 (14*10))
    (φ : NativeUseLayerBareRegister v 0 Ref → ℂ) :
    let m := nativeUseLayerGroupWidth v
    let V := fun k => NativeUseLayerRegister v split tr k Ref
    (∑ b : Fin 14 → UseDecodedRecord,
      let U := nativeUseLayerDecodedPrepareAt (Ref := Ref) v split tr π b
      let R := nativeUseLayerOriginalRawAt v split tr π raw b
      let A := nativeUseLayerOriginalAcceptAt v split tr π raw b
      ∑ y : FutureUseOutcomes m R A 0 (14*10), nativePlainMass
        (loadedSuffixPlain m V U R A 0 (14*10) q y (nativeUseLayerFutureTensor v split tr b 0 φ))) ≤
      nativePlainMass φ := by
  dsimp only
  let mask := nativeUseLayerTapeMask v q
  have hMask : nativeUseLayerTapeFlipMatches v mask 0 (14*10) q := nativeUseLayerTapeMask_matches v q
  let E : cvqcPrivate2_T = 14*10 := (physicalReadPathEnd_eq_add 0 (14*10)).trans (Nat.zero_add _)
  simp only [nativeUseLayerPlain_futureTensor v split tr π raw _ mask 0 (14*10) (by decide) q hMask,
    cvqcPrivate2_futureTensor_end_mass v split tr _ E]
  exact nativeUseLayerBareSuffix_total_le v split tr π raw mask (fun _ => nativePlainMass) (fun _ _ => le_rfl) φ

/-- The physical all-refinement bound applies directly to the canonical
encoded input and its literal fourteen preloaded magic-state resources. -/
theorem nativeUseLayerPhysical_canonicalMass_le {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v)
    (q : FutureUseMasks (nativeUseLayerGroupWidth v) 0 (14*10))
    (φ : NativeUseLayerData → Ref → ℂ) :
    let m := nativeUseLayerGroupWidth v
    let V := fun k => NativeUseLayerRegister v split tr k Ref
    (∑ b : Fin 14 → UseDecodedRecord,
      let U := nativeUseLayerDecodedPrepareAt (Ref := Ref) v split tr π b
      let R := nativeUseLayerOriginalRawAt v split tr π raw b
      let A := nativeUseLayerOriginalAcceptAt v split tr π raw b
      ∑ y : FutureUseOutcomes m R A 0 (14*10), nativePlainMass
        (loadedSuffixPlain m V U R A 0 (14*10) q y (nativeUseClearLayerEncode v split tr b 0 (nativeUseLayerLoadMagic φ)))) ≤
      nativePlainMass (nativeUseLayerBareEncode v tr 0 (nativeUseLayerLoadMagic φ)) := by
  simp only [nativeUseClearLayerEncode_futureTensor]
  exact nativeUseLayerPhysical_loadedMass_le v split tr π raw q _

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeLayerReference


set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500
set_option maxHeartbeats 900000

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Matrix Classical

private abbrev cvqcPrivate3_W (v k : ℕ) := Fin (nativeUseLayerGroupWidth v k) → ZMod 2

private noncomputable instance cvqcPrivate3_instFintypeNativeUseLayerBareSpectators {Ref : Type*} [Fintype Ref] (v : ℕ) (k : Fin (14*10)) :
    Fintype (NativeUseLayerBareSpectators v k Ref) := by
  unfold NativeUseLayerBareSpectators
  infer_instance

private noncomputable instance cvqcPrivate3_instDecidableEqNativeUseLayerBareSpectators {Ref : Type*} (v : ℕ) (k : Fin (14*10)) :
    DecidableEq (NativeUseLayerBareSpectators v k Ref) := Classical.decEq _

/-- Change only the external reference coordinate of a reduced native layer. -/
def nativeUseLayerBareMapRef {R S : Type*} (v k : ℕ) (p : R → S)
    (x : NativeUseLayerBareRegister v k R) : NativeUseLayerBareRegister v k S :=
  (x.1,p x.2)

private def cvqcPrivate3_spectatorMap {R S : Type*} (v : ℕ) (k : Fin (14*10)) (p : R → S)
    (z : NativeUseLayerBareSpectators v k R) : NativeUseLayerBareSpectators v k S :=
  (z.1,p z.2)

private theorem cvqcPrivate3_map_input_symm {R S : Type*} (v : ℕ) (k : Fin (14*10)) (p : R → S)
    (x : NativeUseBareRegister v (nativeUseLayerAddress k).2.castSucc (NativeUseLayerBareSpectators v k R)) :
    nativeUseLayerBareMapRef v k p ((nativeUseLayerBareInputEquiv v k R).symm x) =
      (nativeUseLayerBareInputEquiv v k S).symm
        (nativeUseBareMapRef v (nativeUseLayerAddress k).2.castSucc (cvqcPrivate3_spectatorMap v k p) x) := by
  rcases x with ⟨a,t,h,r⟩
  rfl

private theorem cvqcPrivate3_map_output {R S : Type*} (v : ℕ) (k : Fin (14*10)) (p : R → S)
    (x : NativeUseLayerBareRegister v (k.val+1) R) :
    nativeUseBareMapRef v (nativeUseLayerAddress k).2.succ (cvqcPrivate3_spectatorMap v k p)
      ((nativeUseLayerBareOutputEquiv v k R) x) =
      (nativeUseLayerBareOutputEquiv v k S) (nativeUseLayerBareMapRef v (k.val+1) p x) := by
  rcases x with ⟨a,r⟩
  rfl

private theorem cvqcPrivate3_input_symm_ref {R : Type*} (v : ℕ) (k : Fin (14*10))
    (x : NativeUseBareRegister v (nativeUseLayerAddress k).2.castSucc (NativeUseLayerBareSpectators v k R)) :
    ((nativeUseLayerBareInputEquiv v k R).symm x).2 = x.2.2.2 := by
  rcases x with ⟨a,t,h,r⟩
  rfl

private theorem cvqcPrivate3_output_ref {R : Type*} (v : ℕ) (k : Fin (14*10))
    (x : NativeUseLayerBareRegister v (k.val+1) R) :
    ((nativeUseLayerBareOutputEquiv v k R) x).2.2.2 = x.2 := by
  rcases x with ⟨a,r⟩
  rfl

/-- One actual addressed reduced layer step preserves any external
spectator amplitude and acts on the reference component exactly as the
unextended native step. -/
theorem nativeUseLayerBareDecoded_mulRef {R S : Type*} [Fintype R] [Fintype S] [DecidableEq R] [DecidableEq S]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : Fin 14 → UseDecodedRecord) (k : Fin (14*10))
    (p : R → S) (f : R → ℂ) (φ : NativeUseLayerBareRegister v k S → ℂ) (w : cvqcPrivate3_W v k)
    (x : NativeUseLayerBareRegister v (k.val+1) R) :
    let ψ (z : NativeUseLayerBareRegister v k R) := f z.2 * φ (nativeUseLayerBareMapRef v k p z)
    (nativeUseLayerBareCorrection v split tr b k *ᵥ
      (measuredWordSlice w *ᵥ (nativeUseLayerBarePrepare v split tr π b k *ᵥ ψ))) x =
      f x.2 * (nativeUseLayerBareCorrection v split tr b k *ᵥ
        (measuredWordSlice w *ᵥ (nativeUseLayerBarePrepare v split tr π b k *ᵥ φ)))
          (nativeUseLayerBareMapRef v (k.val+1) p x) := by
  dsimp only
  let ψ (z : NativeUseLayerBareRegister v k R) := f z.2 * φ (nativeUseLayerBareMapRef v k p z)
  let RD := nativeUseLayerBareInputEquiv v k R
  let SD := nativeUseLayerBareInputEquiv v k S
  let re := nativeUseLayerBareOutputEquiv v k R
  let se := nativeUseLayerBareOutputEquiv v k S
  let t := (nativeUseLayerAddress k).2
  let i := (nativeUseLayerAddress k).1
  let p' := cvqcPrivate3_spectatorMap v k p
  let f' (z : NativeUseLayerBareSpectators v k R) := f z.2
  have hInput : ψ ∘ RD.symm = fun z =>
      f' z.2.2 * (φ ∘ SD.symm) (nativeUseBareMapRef v t.castSucc p' z) := by
    funext z
    simp only [Function.comp_apply,ψ,RD,SD,f',p',t,cvqcPrivate3_input_symm_ref,cvqcPrivate3_map_input_symm]
  have hStepR := nativeUseLayerBareStep_apply v split tr π b k ψ w x
  have hStepS := nativeUseLayerBareStep_apply v split tr π b k φ w (nativeUseLayerBareMapRef v (k.val+1) p x)
  dsimp only at hStepR hStepS
  rw [hStepR, hStepS]
  change ((nativeUseBareFrame v split tr (b i) t)ᴴ *ᵥ (measuredWordSlice ((nativeUseLayerWordEquiv v k) w) *ᵥ
    (nativeUseBarePrepare v split tr π (b i) t *ᵥ (ψ ∘ RD.symm)))) (re x) = _
  rw [hInput, nativeUseBareDecoded_mulRef]
  rw [show f' (re x).2.2 = f x.2 from congrArg f (cvqcPrivate3_output_ref v k x)]
  rw [show nativeUseBareMapRef v t.succ p' (re x) =
    se (nativeUseLayerBareMapRef v (k.val+1) p x) from cvqcPrivate3_map_output v k p x]

/-- The entire reduced native trajectory is compatible with external
spectator amplitudes, including all shifted physical word choices. -/
theorem nativeUseLayerBareSuffix_mulRef {R S : Type*} [Fintype R] [Fintype S] [DecidableEq R] [DecidableEq S]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (mask : ∀ j, cvqcPrivate3_W v j) (k h : ℕ) (hK : k+h ≤ 14*10)
    (y : FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
      (nativeUseLayerOriginalAcceptAt v split tr π raw b) k h)
    (p : R → S) (f : R → ℂ) (φ : NativeUseLayerBareRegister v k S → ℂ) :
    let ψ (z : NativeUseLayerBareRegister v k R) := f z.2 * φ (nativeUseLayerBareMapRef v k p z)
    nativeUseLayerBareSuffix v split tr π raw b mask k h hK y ψ =
      fun (x : NativeUseLayerBareRegister v (physicalReadPathEnd k h) R) =>
        f x.2 * nativeUseLayerBareSuffix v split tr π raw b mask k h hK y φ
          (nativeUseLayerBareMapRef v (physicalReadPathEnd k h) p x) := by
  dsimp only
  induction h generalizing k with
  | zero => rfl
  | succ h ih =>
    let j : Fin (14*10) := ⟨k,by omega⟩
    let w : cvqcPrivate3_W v k := (y.1 : cvqcPrivate3_W v k) + mask k
    let ψ (z : NativeUseLayerBareRegister v k R) := f z.2 * φ (nativeUseLayerBareMapRef v k p z)
    let nextR := nativeUseLayerBareCorrection v split tr b j *ᵥ
        (measuredWordSlice w *ᵥ (nativeUseLayerBarePrepare v split tr π b j *ᵥ ψ))
    let nextS := nativeUseLayerBareCorrection v split tr b j *ᵥ
        (measuredWordSlice w *ᵥ (nativeUseLayerBarePrepare v split tr π b j *ᵥ φ))
    have hNext : nextR = fun x => f x.2 * nextS (nativeUseLayerBareMapRef v (k+1) p x) := by
      funext x
      exact nativeUseLayerBareDecoded_mulRef v split tr π b j p f φ w x
    change nativeUseLayerBareSuffix v split tr π raw b mask (k+1) h (by omega) y.2 nextR = _
    rw [hNext]
    exact ih (k+1) (by omega) y.2 nextS

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_TriorthogonalDecoderIncomingPauli


set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500
set_option maxHeartbeats 1200000

namespace QSampVerif.TriorthogonalCCZ

open TrapCode PauliBinary
open scoped Matrix Classical

/-- Physical pad table of one Pauli supported on the three distinguished
packet addresses. -/
def syndromeCoordinatePad {v : ℕ} (i : Fin 14) (P : CoordinateFrame v) : RegisterKeys v 42 :=
  fun j => let p := (finProdFinEquiv : Fin 3 × Fin 14 ≃ Fin 42).symm j
    if p.2 = i then ⟨P.1 p.1,P.2 p.1⟩ else ⟨0,0⟩

private theorem cvqcPrivate4_syndromeCoordinatePad_at {v : ℕ} (i : Fin 14) (P : CoordinateFrame v) (r : Fin 3) (j : Fin 14) :
    syndromeCoordinatePad i P (transversalAddress j r) = if j = i then ⟨P.1 r,P.2 r⟩ else ⟨0,0⟩ := by
  simp [syndromeCoordinatePad,transversalAddress]

/-- The three-coordinate syndrome survivor is the actual Pauli in the
native 42-wire data chart, with identity on all other packets. -/
theorem syndromeLivePauli_applyRegisterPads {Ref : Type*} {v : ℕ} (i : Fin 14) (P : CoordinateFrame v)
    (D : RegisterBasis v 42 → Ref → ℂ) :
    syndromeLivePauli i P D = applyRegisterPads (Equiv.refl _) (syndromeCoordinatePad i P) D := by
  funext a r
  rw [syndromeLivePauli_chart,registerPads_explicit]
  let E := syndromeCoordinateChart v i
  let p := syndromeCoordinatePad i P
  let y (j : Fin 42) := rawZIndex (Equiv.refl _) (p j) (a j)
  have hy : E y = ((E a).1 + P.1,(E a).2) := by
    refine Prod.ext ?_ ?_
    · funext r
      change (syndromeCoordinateChart v i y).1 r = ((syndromeCoordinateChart v i a).1 + P.1) r
      simp only [syndromeCoordinateChart_apply,Pi.add_apply,y,p,cvqcPrivate4_syndromeCoordinatePad_at,if_true]
      rfl
    · funext r j
      change (syndromeCoordinateChart v i y).2 r j = (syndromeCoordinateChart v i a).2 r j
      simp only [syndromeCoordinateChart_apply,y,p,cvqcPrivate4_syndromeCoordinatePad_at,if_neg j.2,rawZIndex,add_zero,
        Equiv.coe_refl,Function.comp_id]
  have hp : (∏ j : Fin 42, sign ((p j).z ⬝ᵥ (a j + (p j).x))) =
      ∏ r : Fin 3, sign (P.2 r ⬝ᵥ ((E a).1 r + P.1 r)) := by
    let f (j : Fin 42) := sign ((p j).z ⬝ᵥ (a j + (p j).x))
    change (∏ j, f j) = _
    rw [← Equiv.prod_comp (finProdFinEquiv : Fin 3 × Fin 14 ≃ Fin 42) f,Fintype.prod_prod_type]
    apply Finset.prod_congr rfl
    intro r _
    have hz (j : Fin 14) (hj : j ≠ i) : f (finProdFinEquiv (r,j)) = 1 := by
      change f (transversalAddress j r) = 1
      simp only [f,p,cvqcPrivate4_syndromeCoordinatePad_at,if_neg hj,zero_dotProduct,sign_zero]
    rw [Finset.prod_eq_single i (fun j _ hj => hz j hj) (by simp)]
    change f (transversalAddress i r) = _
    simp only [f,p,cvqcPrivate4_syndromeCoordinatePad_at,if_true,E,syndromeCoordinateChart_apply]
  unfold coordinatePauli
  dsimp only
  change _ = (∏ j, sign ((p j).z ⬝ᵥ (a j + (p j).x))) * D y r
  rw [hp]
  exact congrArg (fun x => (∏ r : Fin 3, sign (P.2 r ⬝ᵥ ((E a).1 r + P.1 r))) * D x r)
    ((congrArg E.symm hy).symm.trans (E.symm_apply_apply y))

/-- Move a clear Pauli label to the same actual physical order used by
the original pad. -/
def unpermutePhysicalPad {ι : Type*} (π : Equiv.Perm ι) (p : Pad ι) : Pad ι :=
  ⟨p.x ∘ π.symm,p.z ∘ π.symm⟩

private theorem cvqcPrivate4_dot_reindex {ι : Type*} [Fintype ι] (π : Equiv.Perm ι) (a b : BinaryWord ι) :
    a ⬝ᵥ (b ∘ π) = (a ∘ π.symm) ⬝ᵥ b := by
  let f (j : ι) := a j * b (π j)
  change (∑ j, f j) = ∑ j, a (π.symm j) * b j
  refine (Equiv.sum_comp π.symm f).symm.trans ?_
  simp only [f,Equiv.apply_symm_apply]

theorem each_pad_commute {ι : Type*} [Fintype ι] (π : Equiv.Perm ι) (k p : Pad ι) (a : BinaryWord ι) :
    let q := unpermutePhysicalPad π p
    sign (k.z ⬝ᵥ (a+k.x)) * sign (p.z ⬝ᵥ (rawZIndex π k a+p.x)) =
      sign (q.z ⬝ᵥ k.x + k.z ⬝ᵥ q.x) * (sign (q.z ⬝ᵥ (a+q.x)) * sign (k.z ⬝ᵥ (a+q.x+k.x))) := by
  dsimp only
  simp only [← sign_add]
  apply congrArg sign
  let q := unpermutePhysicalPad π p
  have hWord : rawZIndex π k a+p.x = (a+k.x+q.x) ∘ π := by
    funext j
    simp [rawZIndex,q,unpermutePhysicalPad]
  rw [hWord,cvqcPrivate4_dot_reindex]
  change k.z ⬝ᵥ (a+k.x) + q.z ⬝ᵥ (a+k.x+q.x) =
    (q.z ⬝ᵥ k.x + k.z ⬝ᵥ q.x) + (q.z ⬝ᵥ (a+q.x) + k.z ⬝ᵥ (a+q.x+k.x))
  simp only [dotProduct_add]
  have h (x : ZMod 2) : x+x = 0 := by decide +revert
  calc
    _ = k.z ⬝ᵥ a + k.z ⬝ᵥ k.x + (q.z ⬝ᵥ a + q.z ⬝ᵥ k.x + q.z ⬝ᵥ q.x) := by abel
    _ = _ := by
      calc
        _ = k.z ⬝ᵥ a + k.z ⬝ᵥ k.x + (q.z ⬝ᵥ a + q.z ⬝ᵥ k.x + q.z ⬝ᵥ q.x) +
          (k.z ⬝ᵥ q.x + k.z ⬝ᵥ q.x) := by rw [h,add_zero]
        _ = _ := by abel

/-- Moving a physical Pauli outside a fixed original pad only adds the
explicit scalar phase. The transported Pauli depends on the common
permutation and the original Pauli labels, independently of pad keys. -/
theorem applyRegisterPads_commute_pauli {Ref : Type*} {v n : ℕ} (π : Equiv.Perm (Positions v))
    (k p : RegisterKeys v n) (D : RegisterBasis v n → Ref → ℂ) :
    let q := fun j => unpermutePhysicalPad π (p j)
    let c := ∏ j, sign ((q j).z ⬝ᵥ (k j).x + (k j).z ⬝ᵥ (q j).x)
    applyRegisterPads π k (applyRegisterPads (Equiv.refl _) p D) =
      c • applyRegisterPads (Equiv.refl _) q (applyRegisterPads π k D) := by
  dsimp only
  funext a r
  let q := fun j => unpermutePhysicalPad π (p j)
  have hWord : (fun j => rawZIndex (Equiv.refl _) (p j) (rawZIndex π (k j) (a j))) =
      fun j => rawZIndex π (k j) (rawZIndex (Equiv.refl _) (q j) (a j)) := by
    funext j u
    simp [rawZIndex,q,unpermutePhysicalPad,add_right_comm]
  simp only [registerPads_explicit,Pi.smul_apply,smul_eq_mul,← mul_assoc,hWord]
  have hp := congrArg (fun f : Fin n → ℂ => ∏ j, f j)
    (funext fun j => each_pad_commute π (k j) (p j) (a j))
  simp only [Finset.prod_mul_distrib,rawZIndex,Equiv.coe_refl,Function.comp_id] at hp ⊢
  rw [← mul_assoc] at hp
  exact congrArg (· * D (fun j => (a j + (q j).x + (k j).x) ∘ π) r) hp

/-- The actual reconstructed Pauli before the decoder, flattened into
the original data packet addresses, is independent of the hidden trap
permutation when expressed outside the original pad. -/
theorem reconstructedDecoderInput_pad_eq {v : ℕ} (i : Fin 14) (π : Equiv.Perm (Positions v))
    (q : SyndromeRegisters (Pad (Positions v))) (j : Fin 42) :
    let R := reconstructedTriple i (unpermuteSyndromeFlips π q)
    let addr := (finProdFinEquiv : Fin 3 × Fin 14 ≃ Fin 42).symm j
    unpermutePhysicalPad π (syndromeCoordinatePad i R j) = reconstructedDecoderInput i q addr.1 addr.2 := by
  dsimp only
  obtain ⟨⟨r,l⟩,rfl⟩ := (finProdFinEquiv : Fin 3 × Fin 14 ≃ Fin 42).surjective j
  let R := reconstructedTriple i (unpermuteSyndromeFlips π q)
  change unpermutePhysicalPad π (syndromeCoordinatePad i R (transversalAddress l r)) = _
  rw [cvqcPrivate4_syndromeCoordinatePad_at]
  simp only [Equiv.symm_apply_apply,reconstructedDecoderInput]
  by_cases hl : l = i
  · simp only [hl,if_true,unpermutePhysicalPad]
    rw [(reconstructedPhysicalKeys i π q r).1,(reconstructedPhysicalKeys i π q r).2]
  · simp [hl,unpermutePhysicalPad]

/-- The fixed reconstructed Pauli in the literal decoder's original
42-address packet register order. -/
def decoderReconstructedPadTable {v : ℕ} (i : Fin 14)
    (q : SyndromeRegisters (Pad (Positions v))) : RegisterKeys v 42 :=
  fun j => let a := (finProdFinEquiv : Fin 3 × Fin 14 ≃ Fin 42).symm j
    reconstructedDecoderInput i q a.1 a.2

/-- Only the original stored data keys enter the scalar required when
moving the reconstructed Pauli outside the surviving pad. -/
noncomputable def decoderPadCommutationPhase {v : ℕ} (i : Fin 14)
    (q : SyndromeRegisters (Pad (Positions v))) (keys : RegisterKeys v 42) : ℂ :=
  ∏ j, sign ((decoderReconstructedPadTable i q j).z ⬝ᵥ (keys j).x +
    (keys j).z ⬝ᵥ (decoderReconstructedPadTable i q j).x)

theorem decoderPadCommutationPhase_norm {v : ℕ} (i : Fin 14)
    (q : SyndromeRegisters (Pad (Positions v))) (keys : RegisterKeys v 42) :
    ‖decoderPadCommutationPhase i q keys‖ = 1 := by
  unfold decoderPadCommutationPhase
  rw [norm_prod]
  apply Finset.prod_eq_one
  intro j _
  generalize (decoderReconstructedPadTable i q j).z ⬝ᵥ (keys j).x +
    (keys j).z ⬝ᵥ (decoderReconstructedPadTable i q j).x = x
  have hx : x = 0 ∨ x = 1 := by decide +revert
  rcases hx with rfl | rfl <;> simp

/-- Move the reconstructed operator to the actual native decoder data
packets, outside the original surviving pad and permutation. -/
theorem syndromeLivePauli_reconstructed_outsidePads {Ref : Type*} {v : ℕ} (π : Equiv.Perm (Positions v))
    (i : Fin 14) (q : SyndromeRegisters (Pad (Positions v))) (keys : RegisterKeys v 42)
    (D : RegisterBasis v 42 → Ref → ℂ) :
    let R := reconstructedTriple i (unpermuteSyndromeFlips π q)
    applyRegisterPads π keys (syndromeLivePauli i R D) =
      decoderPadCommutationPhase i q keys • (applyRegisterPads (Equiv.refl _) (decoderReconstructedPadTable i q)
        (applyRegisterPads π keys D)) := by
  dsimp only
  rw [syndromeLivePauli_applyRegisterPads,applyRegisterPads_commute_pauli]
  have h : (fun j => unpermutePhysicalPad π (syndromeCoordinatePad i (reconstructedTriple i (unpermuteSyndromeFlips π q)) j)) =
      decoderReconstructedPadTable i q := funext (reconstructedDecoderInput_pad_eq i π q)
  rw [show (∏ j, sign ((unpermutePhysicalPad π (syndromeCoordinatePad i (reconstructedTriple i (unpermuteSyndromeFlips π q)) j)).z
      ⬝ᵥ (keys j).x + (keys j).z ⬝ᵥ (unpermutePhysicalPad π
        (syndromeCoordinatePad i (reconstructedTriple i (unpermuteSyndromeFlips π q)) j)).x)) =
      decoderPadCommutationPhase i q keys from congrArg (fun f : RegisterKeys v 42 =>
        ∏ j, sign ((f j).z ⬝ᵥ (keys j).x + (keys j).z ⬝ᵥ (f j).x)) h]
  rw [h]

/-- The original accepted syndrome density feeds the native decoder
with the key-independent reconstructed Pauli at its actual input
addresses. The phase from crossing the original pad cancels exactly. -/
theorem literalSyndromeOperator_decoderInput_density {Ref Out : Type*} {v : ℕ}
    (π : Equiv.Perm (Positions v)) (i : Fin 14) (M : Matrix (CoordinateTriple v) (CoordinateTriple v) ℂ)
    (k : RegisterKeys v 42) (aux q : SyndromeRegisters (Pad (Positions v)))
    (ψ : Blocks Logical → Ref → ℂ) (raw : SyndromeRegisters (Report v))
    (hAccept : zeroSyndromeAccepted v π (syndromeReportKeys (runSyndromeKeys (interleaveSyndromeKeys k aux))) raw)
    (decoder : Matrix (RegisterBasis v 42 × Ref) (RegisterBasis v 42 × Ref) ℂ →ₗ[ℂ] Matrix Out Out ℂ) :
    let next := runSyndromeKeys (interleaveSyndromeKeys k aux)
    let Q := unpermuteSyndromeFlips π q
    let D := sourceClearSyndromeData v ψ
    let A (w : RegisterBasis v 42 × Ref) := literalSyndromeOperator π i M k aux q D raw w.1 w.2
    let H (w : RegisterBasis v 42 × Ref) := referenceSyndromeAmplitude v π (syndromeReportKeys next) q raw *
      applyRegisterPads (Equiv.refl _) (decoderReconstructedPadTable i q)
        (applyRegisterPads π (syndromeDataKeys next) D) w.1 w.2
    decoder (Matrix.vecMulVec A (star A)) =
      (↑(‖oneBadCoefficient v i M Q‖ ^ 2) : ℂ) • decoder (Matrix.vecMulVec H (star H)) := by
  dsimp only
  let D := sourceClearSyndromeData v ψ
  let next := runSyndromeKeys (interleaveSyndromeKeys k aux)
  let keys := syndromeDataKeys next
  let c := decoderPadCommutationPhase i q keys
  let R := reconstructedTriple i (unpermuteSyndromeFlips π q)
  let A' (w : RegisterBasis v 42 × Ref) := referenceSyndromeAmplitude v π (syndromeReportKeys next) q raw *
    applyRegisterPads π keys (syndromeLivePauli i R D) w.1 w.2
  let H (w : RegisterBasis v 42 × Ref) := referenceSyndromeAmplitude v π (syndromeReportKeys next) q raw *
    applyRegisterPads (Equiv.refl _) (decoderReconstructedPadTable i q) (applyRegisterPads π keys D) w.1 w.2
  have hA : A' = c • H := by
    funext x
    unfold A' H
    rw [syndromeLivePauli_reconstructed_outsidePads π i q keys D]
    simp only [Pi.smul_apply,smul_eq_mul,c]
    ring
  have hDensity : Matrix.vecMulVec A' (star A') = Matrix.vecMulVec H (star H) := by
    rw [hA]
    have hc : c * star c = 1 := by
      rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,decoderPadCommutationPhase_norm]
      norm_num
    ext x y
    simp only [Matrix.vecMulVec_apply,Pi.smul_apply,smul_eq_mul,Pi.star_apply,star_mul]
    calc
      _ = (c * star c) * (H x * star (H y)) := by ring
      _ = _ := by rw [hc,one_mul]
  have h := literalSyndromeOperator_reconstructed_density π i M k aux q ψ raw hAccept decoder
  dsimp only at h
  rw [show Matrix.vecMulVec A' (star A') = Matrix.vecMulVec H (star H) from hDensity] at h
  exact h

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeLayerMagicNorm


set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500

namespace QSampVerif.CCZInjection

open QAlgorithms TrapCode Distillation
open scoped Matrix Classical

private abbrev cvqcPrivate5_B (s : Fin 11) := Qubits (nativeUseWorkingCount s)

private def cvqcPrivate5_splitMagicData : Qubits 6 ≃ Qubits 3 × Qubits 3 :=
  (Equiv.arrowCongr (finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6).symm (Equiv.refl Bool)).trans
    (Equiv.sumArrowEquivProdArrow (Fin 3) (Fin 3) Bool)

private def cvqcPrivate5_logicalInputEquiv : NativeUseLayerLogical 0 ≃ NativeUseLayerData × NativeUseLayerData :=
  (Equiv.piCongrRight fun i =>
    (Equiv.cast (congrArg cvqcPrivate5_B (nativeUseLayerStage_initial i))).trans cvqcPrivate5_splitMagicData).trans
    (Equiv.arrowProdEquivProdArrow _ _ _)

private theorem cvqcPrivate5_magicLayer_reindex {Ref : Type*} (φ : NativeUseLayerData → Ref → ℂ)
    (x : NativeUseLayerLogical 0) (r : Ref) :
    nativeUseLayerLoadMagic φ x r =
      φ (cvqcPrivate5_logicalInputEquiv x).2 r * ∏ i : Fin 14,
        (magicState ((cvqcPrivate5_logicalInputEquiv x).1 i 0,(cvqcPrivate5_logicalInputEquiv x).1 i 1,(cvqcPrivate5_logicalInputEquiv x).1 i 2) : ℂ) := by
  let W := nativeUseLayerInitialBits x
  change φ (fun i => ![W i 3,W i 4,W i 5]) r * (∏ i, (magicState (W i 0,W i 1,W i 2) : ℂ)) = _
  have hData : (cvqcPrivate5_logicalInputEquiv x).2 = (fun i => ![W i 3,W i 4,W i 5]) := by
    funext i j
    fin_cases j <;> rfl
  rw [hData]
  rfl

/-- Supplying the actual fourteen ideal magic states in the initial six
working qubits preserves the input's mass with arbitrary reference. -/
theorem nativeUseLayerLoadMagic_mass {Ref : Type*} [Fintype Ref]
    (φ : NativeUseLayerData → Ref → ℂ) :
    (∑ x, ∑ r, ‖nativeUseLayerLoadMagic φ x r‖ ^ 2) = ∑ a, ∑ r, ‖φ a r‖ ^ 2 := by
  let A := NativeUseLayerData
  let E := cvqcPrivate5_logicalInputEquiv
  let g (b : Qubits 3) := ‖(magicState (b 0,b 1,b 2) : ℂ)‖ ^ 2
  let gAll (x : A) := ∏ i : Fin 14, g (x i)
  have hG : (∑ x : A, gAll x) = 1 :=
    (Fintype.prod_sum (fun _ : Fin 14 => g)).symm.trans
      (by simp only [g, TriorthogonalCCZ.magicColumn_weight,Finset.prod_const_one])
  rw [← E.symm.sum_comp (fun x => ∑ r, ‖nativeUseLayerLoadMagic φ x r‖ ^ 2)]
  have hReindex (a : A × A) (r : Ref) :
      ‖nativeUseLayerLoadMagic φ (E.symm a) r‖ ^ 2 = ‖φ a.2 r‖ ^ 2 * gAll a.1 := by
    rw [cvqcPrivate5_magicLayer_reindex]
    change ‖φ (E (E.symm a)).2 r * (∏ i, (magicState
      ((E (E.symm a)).1 i 0,(E (E.symm a)).1 i 1,(E (E.symm a)).1 i 2) : ℂ))‖ ^ 2 = _
    rw [Equiv.apply_symm_apply]
    simp only [norm_mul,mul_pow,norm_prod,← Finset.prod_pow,gAll,g]
  simp only [hReindex,Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  rw [← Finset.mul_sum,hG,mul_one]

/-- The live complete physical initializer is normalized to the original
data and reference, including all fourteen local magic copies. -/
theorem nativeUseLayerBareEncode_loadMagic_mass {Ref : Type*} [Fintype Ref]
    (v : ℕ) (tr : Fin 4 ≃ Bool × Fin 2) (φ : NativeUseLayerData → Ref → ℂ) :
    nativePlainMass (nativeUseLayerBareEncode v tr 0 (nativeUseLayerLoadMagic φ)) =
      ∑ a, ∑ r, ‖φ a r‖ ^ 2 := by
  rw [nativeUseLayerBareEncode_initial_mass]
  exact nativeUseLayerLoadMagic_mass φ

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeLayerPhysicalReference


set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500
set_option maxHeartbeats 750000

namespace QSampVerif.CCZInjection

open QAlgorithms TrapCode Distillation
open scoped Matrix Classical

private abbrev cvqcPrivate6_T := physicalReadPathEnd 0 (14*10)

/-- The reference of the original physical layer is a separate tensor
coordinate throughout its decoded plaintext controller. -/
def nativeUseLayerMapRef {R S : Type*} (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (k : ℕ)
    (p : R → S) (x : NativeUseLayerRegister v split tr k R) : NativeUseLayerRegister v split tr k S :=
  (x.1,p x.2)

private theorem cvqcPrivate6_bare_magic_mulRef {R S : Type*} (v : ℕ) (tr : Fin 4 ≃ Bool × Fin 2)
    (p : R → S) (f : R → ℂ) (φ : NativeUseLayerData → S → ℂ) :
    nativeUseLayerBareEncode v tr 0 (nativeUseLayerLoadMagic (fun a r => f r * φ a (p r))) =
      fun (x : NativeUseLayerBareRegister v 0 R) => f x.2 *
        nativeUseLayerBareEncode v tr 0 (nativeUseLayerLoadMagic φ) (nativeUseLayerBareMapRef v 0 p x) := by
  funext x
  rcases x with ⟨z,r⟩
  simp only [nativeUseLayerBareEncode,nativeUseLayerBareMapRef,nativeUseLayerLoadMagic,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  ring

/-- Reattaching unopened resources does not interact with amplitudes on
the additional reference coordinate. -/
theorem nativeUseLayerFutureTensor_mulRef {R S : Type*} (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (b : Fin 14 → UseDecodedRecord)
    (k : ℕ) (p : R → S) (f : R → ℂ) (φ : NativeUseLayerBareRegister v k S → ℂ)
    (x : NativeUseLayerRegister v split tr k R) :
    nativeUseLayerFutureTensor v split tr b k
      (fun z => f z.2 * φ (nativeUseLayerBareMapRef v k p z)) x =
      f x.2 * nativeUseLayerFutureTensor v split tr b k φ (nativeUseLayerMapRef v split tr k p x) := by
  rcases x with ⟨z,r⟩
  simp only [nativeUseLayerFutureTensor,nativeUseLayerMapRef,nativeUseLayerBareMapRef,
    nativeUseLayerForgetFuture]
  exact mul_left_comm _ _ _

/-- The complete physical clear row for a fixed original use history
and a jointly loaded bare input. -/
noncomputable def nativeUseLayerPhysicalClearRead {R : Type*} [Fintype R] [DecidableEq R]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (q : FutureUseMasks (nativeUseLayerGroupWidth v) 0 (14*10))
    (y : FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
      (nativeUseLayerOriginalAcceptAt v split tr π raw b) 0 (14*10))
    (φ : NativeUseLayerBareRegister v 0 R → ℂ) : NativeUseLayerRegister v split tr (14*10) R → ℂ :=
  loadedSuffixPlain (nativeUseLayerGroupWidth v) (fun k => NativeUseLayerRegister v split tr k R)
    (nativeUseLayerDecodedPrepareAt v split tr π b) (nativeUseLayerOriginalRawAt v split tr π raw b)
    (nativeUseLayerOriginalAcceptAt v split tr π raw b) 0 (14*10) q y (nativeUseLayerFutureTensor v split tr b 0 φ)

/-- The same physical histories carry any jointly loaded clear input,
including multi-bad inputs, while the fresh syndrome and decoder
amplitudes stay on their own original reference coordinates. -/
theorem nativeUseLayerPhysical_futureTensor_mulRef {R S : Type*}
    [Fintype R] [Fintype S] [DecidableEq R] [DecidableEq S]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (q : FutureUseMasks (nativeUseLayerGroupWidth v) 0 (14*10))
    (p : R → S) (f : R → ℂ) (φ : NativeUseLayerBareRegister v 0 S → ℂ)
    (y : FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
      (nativeUseLayerOriginalAcceptAt v split tr π raw b) 0 (14*10)) :
    nativeUseLayerPhysicalClearRead v split tr π raw b q y (fun x => f x.2 * φ (nativeUseLayerBareMapRef v 0 p x)) =
      fun x => f x.2 * nativeUseLayerPhysicalClearRead v split tr π raw b q y φ
        (nativeUseLayerMapRef v split tr (14*10) p x) := by
  unfold nativeUseLayerPhysicalClearRead
  let mask := nativeUseLayerTapeMask v q
  have hMask : nativeUseLayerTapeFlipMatches v mask 0 (14*10) q := nativeUseLayerTapeMask_matches v q
  rw [nativeUseLayerPlain_futureTensor v split tr π raw b mask 0 (14*10) (by decide) q hMask,
    nativeUseLayerPlain_futureTensor v split tr π raw b mask 0 (14*10) (by decide) q hMask]
  rw [nativeUseLayerBareSuffix_mulRef]
  funext x
  exact nativeUseLayerFutureTensor_mulRef v split tr b cvqcPrivate6_T p f _ x

/-- Physical accepted histories preserve arbitrary spectator amplitudes
beyond the logical data, for every Fourier tape and accepted hidden word. -/
theorem nativeUseLayerPhysical_canonical_mulRef {R S : Type*}
    [Fintype R] [Fintype S] [DecidableEq R] [DecidableEq S]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (q : FutureUseMasks (nativeUseLayerGroupWidth v) 0 (14*10))
    (p : R → S) (f : R → ℂ) (φ : NativeUseLayerData → S → ℂ)
    (y : FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
      (nativeUseLayerOriginalAcceptAt v split tr π raw b) 0 (14*10)) :
    let m := nativeUseLayerGroupWidth v
    let U := nativeUseLayerDecodedPrepareAt v split tr π b
    let D := nativeUseLayerOriginalRawAt v split tr π raw b
    let A := nativeUseLayerOriginalAcceptAt v split tr π raw b
    let ψ := loadedSuffixPlain m (fun k => NativeUseLayerRegister v split tr k S) U D A 0 (14*10) q y
      (nativeUseClearLayerEncode v split tr b 0 (nativeUseLayerLoadMagic φ))
    loadedSuffixPlain m (fun k => NativeUseLayerRegister v split tr k R)
      (nativeUseLayerDecodedPrepareAt v split tr π b) D A 0 (14*10) q y
      (nativeUseClearLayerEncode v split tr b 0 (nativeUseLayerLoadMagic (fun a r => f r * φ a (p r)))) =
      fun x => f x.2 * ψ (nativeUseLayerMapRef v split tr cvqcPrivate6_T p x) := by
  dsimp only
  rw [nativeUseClearLayerEncode_futureTensor, nativeUseClearLayerEncode_futureTensor]
  rw [cvqcPrivate6_bare_magic_mulRef]
  exact nativeUseLayerPhysical_futureTensor_mulRef v split tr π raw b q p f
    (nativeUseLayerBareEncode v tr 0 (nativeUseLayerLoadMagic φ)) y

end QSampVerif.CCZInjection

end


