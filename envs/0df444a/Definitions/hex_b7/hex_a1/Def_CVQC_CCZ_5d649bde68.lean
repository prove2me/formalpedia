-- Prove2me | Definitions.hex_b7.hex_a1.Def_CVQC_CCZ_5d649bde68
-- name    : CVQC_CCZ_5d649bde68
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T21:20:47.02254+00:00
-- url     : https://prove2.me/theorems/b7a1875e-2b93-5b2d-a345-18a57d07a37b
-- title:
--   CCZ Native Original Arbitrary Initial Mass
-- statement:
--   - **CCZ Native Original Arbitrary Initial Mass.** The joint original child bank gains exactly the normalized encoded plus supply on its independent, original working coordinates.
--   - **CCZ Native Original Encoder Mixed Reference.** The public original encoder acts on the uniformly mixed opened data bank. Its normalized mixed reference can be pulled through with the entire unused original quantum reference held fixed.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalArbitraryInitialMass](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalArbitraryInitialMass.lean), [Lem_QSampVerif_CCZNativeOriginalEncoderMixedReference](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalEncoderMixedReference.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalArbitraryInitialMass.lean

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

import Definitions.hex_9e.hex_a8.Def_CVQC_CCZ_a7913c44cd
import Definitions.hex_35.hex_43.Def_CVQC_CCZ_825584ca9f
import Definitions.hex_3b.hex_86.Def_CVQC_CCZ_71546fb589
import Definitions.hex_65.hex_c2.Def_CVQC_CCZ_b00b75b3c6


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalArbitraryInitialMass


set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 6300
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript PauliBinary
open scoped Classical Matrix

private abbrev cvqcPrivate1_Children (v : ℕ) := Fin 14 → RegisterBasis v 3

private def cvqcPrivate1_outerPhysicalBasis : Qubits 42 ≃ Blocks Physical :=
  let A := ((bitsEquiv 42).symm.trans ((Equiv.arrowCongr (finProdFinEquiv : Fin 3 × Fin 14 ≃ Fin 42).symm
    (Equiv.refl (ZMod 2))).trans (Equiv.curry _ _ _)))
  A.trans ⟨fun t => (t 0,t 1,t 2),fun t => ![t.1,t.2.1,t.2.2],
    fun t => by funext j; fin_cases j <;> rfl,fun _ => rfl⟩

private def cvqcPrivate1_outerEncoderBasis : Equiv.Perm Physical where
  toFun x := x ᵥ* encoderMatrix
  invFun x := x ᵥ* decoderMatrix
  left_inv x := by
    change (x ᵥ* encoderMatrix) ᵥ* decoderMatrix = x
    rw [Matrix.vecMul_vecMul,encoder_mul_decoder,Matrix.vecMul_one]
  right_inv x := by
    change (x ᵥ* decoderMatrix) ᵥ* encoderMatrix = x
    rw [Matrix.vecMul_vecMul,decoder_mul_encoder,Matrix.vecMul_one]

private def cvqcPrivate1_outerSeedBasis : Physical ≃ (Fin 5 → ZMod 2) × (Fin 9 → ZMod 2) :=
  (Equiv.arrowCongr (finSumFinEquiv : Fin 5 ⊕ Fin 9 ≃ Fin 14).symm (Equiv.refl (ZMod 2))).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)

private theorem cvqcPrivate1_outerEncodedPlus_weight : (∑ a : Qubits 42, ‖outerEncodedPlus a‖ ^ 2) = 1 := by
  let B := cvqcPrivate1_outerPhysicalBasis
  let E := cvqcPrivate1_outerEncoderBasis.prodCongr (cvqcPrivate1_outerEncoderBasis.prodCongr cvqcPrivate1_outerEncoderBasis)
  let F : Blocks Physical ≃ Blocks (Fin 5 → ZMod 2) × Blocks (Fin 9 → ZMod 2) :=
    ⟨fun p => (((cvqcPrivate1_outerSeedBasis p.1).1,(cvqcPrivate1_outerSeedBasis p.2.1).1,(cvqcPrivate1_outerSeedBasis p.2.2).1),
        ((cvqcPrivate1_outerSeedBasis p.1).2,(cvqcPrivate1_outerSeedBasis p.2.1).2,(cvqcPrivate1_outerSeedBasis p.2.2).2)),
      fun p => (cvqcPrivate1_outerSeedBasis.symm (p.1.1,p.2.1),cvqcPrivate1_outerSeedBasis.symm (p.1.2.1,p.2.2.1),
        cvqcPrivate1_outerSeedBasis.symm (p.1.2.2,p.2.2.2)),
      fun p => by simp only [Equiv.symm_apply_apply,Prod.eta],
      fun p => by simp only [Equiv.apply_symm_apply,Prod.eta]⟩
  let c : ℝ := (Real.sqrt 2)⁻¹
  let ψ (_ : Blocks Logical) (_ : Unit) : ℂ := (c : ℂ)^6
  let f (p : Blocks Physical) := ‖encodeThree ψ p ()‖ ^ 2
  have hEntry (p : Blocks Physical) : f (E p) = if (F p).2 = 0 then c^30 else 0 := by
    let z : Blocks (Fin 9 → ZMod 2) := (decoderZeros p.1,decoderZeros p.2.1,decoderZeros p.2.2)
    have h := decoderPullback_encodeThree ψ p ()
    change encodeThree ψ (E p) () = if z = 0 then (((Real.sqrt 8)⁻¹ : ℝ) : ℂ)^3 * (c : ℂ)^6 else 0 at h
    change ‖encodeThree ψ (E p) ()‖ ^ 2 = if z = 0 then c^30 else 0
    rw [h]
    have hScale : ((Real.sqrt 8)⁻¹ : ℝ) = c^3 := by
      have hs : Real.sqrt 8 = Real.sqrt 2^3 := by
        rw [show (8 : ℝ) = 2*2*2 by norm_num, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2*2),
          Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
        ring
      rw [hs, inv_pow]
    rw [hScale,Complex.ofReal_pow]
    have hC : 0 ≤ c := inv_nonneg.mpr (Real.sqrt_nonneg _)
    split <;> simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hC,norm_zero,zero_pow (by decide : 2 ≠ 0)]
    ring
  have hTotal : (∑ p : Blocks (Fin 5 → ZMod 2) × Blocks (Fin 9 → ZMod 2), if p.2 = 0 then c^30 else 0) = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true,Finset.sum_const,nsmul_eq_mul]
    have hc : c^2 = (2 : ℝ)⁻¹ := by
      unfold c
      rw [inv_pow,Real.sq_sqrt (by norm_num)]
    rw [show c^30 = (c^2)^15 by ring,hc]
    norm_num
  calc
    _ = ∑ a : Qubits 42, f (B a) := Finset.sum_congr rfl fun a _ => by
      have hB : B a = transversalBasis a := rfl
      rw [hB]
      simp only [outerEncodedPlus,f,ψ,c,mul_one]
    _ = ∑ p : Blocks Physical, f p := Equiv.sum_comp B f
    _ = ∑ p : Blocks Physical, f (E p) := (Equiv.sum_comp E f).symm
    _ = ∑ p : Blocks Physical, if (F p).2 = 0 then c^30 else 0 := Finset.sum_congr rfl fun p _ => hEntry p
    _ = _ := (Equiv.sum_comp F (fun p => if p.2 = 0 then c^30 else 0)).trans hTotal

private theorem cvqcPrivate1_separatedSupply_weight {X A B : Type*} [Fintype X] [Fintype A] [Fintype B]
    (E : X ≃ A × B) (φ : X → ℂ) (ψ : A → ℂ) (supply : B → ℂ)
    (hφ : ∀ x, φ x = supply (E x).2 * ψ (E x).1) (hSupply : nativePlainMass supply = 1) :
    nativePlainMass φ = nativePlainMass ψ := by
  let f (a : A × B) := ‖supply a.2 * ψ a.1‖ ^ 2
  have h : (∑ a : A × B, f a) = nativePlainMass ψ := by
    rw [Fintype.sum_prod_type]
    unfold nativePlainMass at hSupply ⊢
    simp only [f,norm_mul,mul_pow,← Finset.sum_mul,hSupply,one_mul]
  exact (Finset.sum_congr rfl (fun x _ => congrArg (fun z : ℂ => ‖z‖ ^ 2) (hφ x))).trans
    ((Equiv.sum_comp E f).trans h)

private noncomputable def cvqcPrivate1_originalNodeEncodedPlus (v : ℕ) (a : RegisterBasis v 42) : ℂ :=
  encodeRegister v 42 (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun b (_ : Unit) => outerEncodedPlus b) a ()

private theorem cvqcPrivate1_originalNodeEncodedPlus_weight (v : ℕ) : nativePlainMass (cvqcPrivate1_originalNodeEncodedPlus v) = 1 := by
  unfold cvqcPrivate1_originalNodeEncodedPlus nativePlainMass
  rw [encodeRegister_total_weight]
  exact cvqcPrivate1_outerEncodedPlus_weight

private def cvqcPrivate1_originalNodeBareWorkingBasis (v : ℕ) :
    NativeUseLayerBareRegister v 0 Unit ≃ cvqcPrivate1_Children v × RegisterBasis v 42 :=
  let A := nativeUseBareInitialEquiv v Unit
  let B : RegisterBasis v 6 ≃ RegisterBasis v 3 × RegisterBasis v 3 :=
    (Equiv.arrowCongr (finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6).symm (Equiv.refl (Report v))).trans
      (Equiv.sumArrowEquivProdArrow _ _ _)
  let C := (Equiv.piCongrRight fun _ : Fin 14 => B).trans (Equiv.arrowProdEquivProdArrow _ _ _)
  let E : Fin 42 ≃ Fin 14 × Fin 3 := (finProdFinEquiv : Fin 3 × Fin 14 ≃ Fin 42).symm.trans (Equiv.prodComm _ _)
  let D : cvqcPrivate1_Children v ≃ RegisterBasis v 42 :=
    (Equiv.curry _ _ (Report v)).symm.trans (Equiv.arrowCongr E.symm (Equiv.refl _))
  (A.trans (Equiv.prodUnique _ Unit)).trans (C.trans ((Equiv.refl _).prodCongr D))

private theorem cvqcPrivate1_originalNodeBareWorkingBasis_children {v : ℕ} (x : NativeUseLayerBareRegister v 0 Unit) :
    (cvqcPrivate1_originalNodeBareWorkingBasis v x).1 = fun i j => ((nativeUseBareInitialEquiv v Unit x).1 i) (j.castAdd 3) := rfl

private theorem cvqcPrivate1_originalNodeBareWorkingBasis_encoder {v : ℕ} (x : NativeUseLayerBareRegister v 0 Unit) :
    (cvqcPrivate1_originalNodeBareWorkingBasis v x).2 = fun j =>
      let f : Fin 3 × Fin 14 := finProdFinEquiv.symm j
      ((nativeUseBareInitialEquiv v Unit x).1 f.2) (f.1.natAdd 3) := rfl

private theorem cvqcPrivate1_originalNodeBareWorkingBasis_factor {v : ℕ} (ψ : cvqcPrivate1_Children v → ℂ) (x : NativeUseLayerBareRegister v 0 Unit) :
    originalNodeBareWorkingColumn v (fun u (_ : Unit) => ψ u) x =
      cvqcPrivate1_originalNodeEncodedPlus v (cvqcPrivate1_originalNodeBareWorkingBasis v x).2 * ψ (cvqcPrivate1_originalNodeBareWorkingBasis v x).1 := by
  rw [cvqcPrivate1_originalNodeBareWorkingBasis_children,cvqcPrivate1_originalNodeBareWorkingBasis_encoder]
  rcases x with ⟨a,⟨⟩⟩
  unfold originalNodeBareWorkingColumn originalNodeBareEncoderData cvqcPrivate1_originalNodeEncodedPlus
  rfl

/-- The joint original child bank gains exactly the normalized encoded
plus supply on its independent, original working coordinates. -/
theorem originalNodeBareWorkingColumn_weight {v : ℕ} (ψ : cvqcPrivate1_Children v → ℂ) :
    nativePlainMass (originalNodeBareWorkingColumn v (fun u (_ : Unit) => ψ u)) = nativePlainMass ψ :=
  cvqcPrivate1_separatedSupply_weight (cvqcPrivate1_originalNodeBareWorkingBasis v) _ ψ (cvqcPrivate1_originalNodeEncodedPlus v)
    (cvqcPrivate1_originalNodeBareWorkingBasis_factor ψ) (cvqcPrivate1_originalNodeEncodedPlus_weight v)

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalEncoderMixedReference


set_option autoImplicit false
set_option maxHeartbeats 610000
set_option maxRecDepth 5800
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms TrapCode CCZInjection Distillation
open scoped Classical Matrix Kronecker

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private noncomputable abbrev cvqcPrivate2_Encoder := CCZTreeNode.placePackets (cczEncoderPacket node) P.place
private abbrev cvqcPrivate2_Ref := P.OriginalNodeLoadedReference node member

private theorem cvqcPrivate2_liveReference_perm_preserved {Q L R : Type*}
    [Fintype Q] [DecidableEq Q] [Fintype L] [DecidableEq L]
    (E : Q ≃ L × R) (u : Equiv.Perm Q) (Ω : Matrix R R ℂ)
    (hLive : ∀ x y, (E x).1 = (E y).1 → (E (u x)).1 = (E (u y)).1)
    (hRef : ∀ x, (E (u x)).2 = (E x).2) :
    let ρ := (liveReference L Ω).submatrix E E
    let U := u.permMatrix ℂ
    Uᴴ * ρ * U = ρ := by
  intro ρ U
  have hL (x y : Q) : (E (u x)).1 = (E (u y)).1 ↔ (E x).1 = (E y).1 := by
    refine ⟨fun h => ?_,hLive x y⟩
    let z := E.symm ((E y).1,(E x).2)
    have hz : E z = ((E y).1,(E x).2) := E.apply_symm_apply _
    have he := hLive y z ((congrArg Prod.fst hz).symm)
    have hFirst := h.trans he
    have hSecond : (E (u x)).2 = (E (u z)).2 := by rw [hRef,hRef,hz]
    have hEq : x = z := u.injective (E.injective (Prod.ext hFirst hSecond))
    rw [hEq,hz]
  have hρ : ρ.submatrix u u = ρ := by
    ext x y
    simp only [ρ,Matrix.submatrix_apply,liveReference,Matrix.kroneckerMap_apply,Matrix.smul_apply,Matrix.one_apply,hL,hRef]
  have hConj : U * ρ * Uᴴ = ρ := by
    simp only [U,Matrix.conjTranspose_permMatrix,Equiv.Perm.permMatrix,PEquiv.toMatrix_toPEquiv_mul,
      PEquiv.mul_toMatrix_toPEquiv,Matrix.submatrix_submatrix,Function.id_comp,Function.comp_id,
      Equiv.Perm.inv_def,Equiv.symm_symm]
    exact hρ
  have hU : Uᴴ * U = 1 := by
    rw [show U = u.permMatrix ℂ from rfl,Matrix.conjTranspose_permMatrix,
      ← Matrix.permMatrix_mul,mul_inv_cancel,Matrix.permMatrix_one]
  have hPull : Uᴴ * ρ * U = (Uᴴ * U) * ρ * (Uᴴ * U) := calc
    _ = Uᴴ * (U * ρ * Uᴴ) * U := congrArg (fun X => Uᴴ * X * U) hConj.symm
    _ = _ := by simp only [Matrix.mul_assoc]
  rw [hPull,hU,Matrix.one_mul,Matrix.mul_one]

private theorem cvqcPrivate2_originalNodeEncoderStoredBasis_same {x y : Qubits ambient}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (h : (P.originalNodeLoadedInputBasis node member split tr x).1 =
      (P.originalNodeLoadedInputBasis node member split tr y).1) :
    ((ambientPacketBasis (P.cvqcPrivate2_Encoder node)) x).1 = ((ambientPacketBasis (P.cvqcPrivate2_Encoder node)) y).1 := by
  let A := P.originalNodeLoadedInputBasis node member split tr
  let E := nativeUseLayerInitialEquiv v split tr (P.cvqcPrivate2_Ref node member)
  let g : Fin 3 × Fin 14 ≃ Fin 42 := finProdFinEquiv
  funext i p
  let j := (g.symm i).1
  let t := (g.symm i).2
  let r := (finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6) (.inr j)
  have hRow : ((E (A x)).1 t).1 r p = ((E (A y)).1 t).1 r p :=
    congrArg (fun a : NativeUseLayerLive v split tr 0 => ((E (a,(A x).2)).1 t).1 r p) h
  rw [P.originalNodeLoadedInputBasis_working,P.originalNodeLoadedInputBasis_working,useInputPacket_is] at hRow
  have hr : (finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6).symm r = .inr j := Equiv.symm_apply_apply _ _
  rw [hr] at hRow
  have hi : transversalAddress t j = i := g.apply_symm_apply i
  change packetBit (x (P.cvqcPrivate2_Encoder node (transversalAddress t j,finProdFinEquiv p))) =
    packetBit (y (P.cvqcPrivate2_Encoder node (transversalAddress t j,finProdFinEquiv p))) at hRow
  rw [hi] at hRow
  exact hRow

private theorem cvqcPrivate2_prodCongr_fst_injective {A B R : Type*} (E : A ≃ B) (x y : A × R)
    (h : ((E.prodCongr (Equiv.refl R)) x).1 = ((E.prodCongr (Equiv.refl R)) y).1) :
    x.1 = y.1 :=
  E.injective h

private theorem cvqcPrivate2_originalNodeEncoderWorkingBit_same
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (x y : Qubits ambient)
    (h : (P.originalNodeLoadedInputBasis node member split tr x).1 =
      (P.originalNodeLoadedInputBasis node member split tr y).1)
    (i : Fin 14) (j : Fin 6) (w : Positions v) :
    let a := P.place (node.useInputPacket member i j,finProdFinEquiv w)
    packetBit (P.originalNodeEncoderPull node x a) = packetBit (P.originalNodeEncoderPull node y a) := by
  intro a
  by_cases ha : a ∈ Set.range (P.cvqcPrivate2_Encoder node)
  · exact congrArg packetBit (P.originalNodeEncoderPull_encoder node x y
      (P.cvqcPrivate2_originalNodeEncoderStoredBasis_same node member split tr h) a ha)
  · rw [P.originalNodeEncoderPull_outside node x a ha,P.originalNodeEncoderPull_outside node y a ha]
    let A := P.originalNodeLoadedInputBasis node member split tr
    let E := nativeUseLayerInitialEquiv v split tr (P.cvqcPrivate2_Ref node member)
    let coord (l : NativeUseLayerLive v split tr 0) := ((E (l,(A x).2)).1 i).1 j w
    have h₀ := congrArg coord h
    change ((E (A x)).1 i).1 j w = ((E (A y)).1 i).1 j w at h₀
    rw [P.originalNodeLoadedInputBasis_working,P.originalNodeLoadedInputBasis_working] at h₀
    exact h₀

private theorem cvqcPrivate2_originalNodeEncoderLoadedLive
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (x y : Qubits ambient) :
    let A := P.originalNodeLoadedInputBasis node member split tr
    let p := P.originalNodeEncoderPull node
    (A x).1 = (A y).1 → (A (p x)).1 = (A (p y)).1 := by
  intro A p h
  let E := nativeUseLayerInitialEquiv v split tr (P.cvqcPrivate2_Ref node member)
  have hx (z : Qubits ambient) := P.originalNodeLoadedInputBasis_encoderSpectators node member split tr
    (p z) z (P.originalNodeEncoderPull_outside node z)
  have hFirst : (E (A (p x))).1 = (E (A (p y))).1 := by
    funext i
    have hr := congrArg (fun l : NativeUseLayerLive v split tr 0 => ((E (l,(A x).2)).1 i).2) h
    refine Prod.ext ?_ (((hx x).1 i).trans (hr.trans ((hx y).1 i).symm))
    funext j w
    rw [P.originalNodeLoadedInputBasis_working,P.originalNodeLoadedInputBasis_working]
    exact P.cvqcPrivate2_originalNodeEncoderWorkingBit_same node member split tr x y h i j w
  unfold E nativeUseLayerInitialEquiv at hFirst
  exact cvqcPrivate2_prodCongr_fst_injective _ _ _ hFirst

/-- The public original encoder acts on the uniformly mixed opened data
bank. Its normalized mixed reference can be pulled through with the
entire unused original quantum reference held fixed. -/
theorem originalNodeEncoder_mixedReference
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (Ω : Matrix (P.cvqcPrivate2_Ref node member) (P.cvqcPrivate2_Ref node member) ℂ) :
    let E := P.originalNodeLoadedInputBasis node member split tr
    let W := P.originalNodeEncoderMatrix node
    let ρ := (liveReference (NativeUseLayerLive v split tr 0) Ω).submatrix E E
    Wᴴ * ρ * W = ρ := by
  intro A W ρ
  let p := P.originalNodeEncoderPull node
  have hRef (x : Qubits ambient) : (A (p x)).2 = (A x).2 :=
    (P.originalNodeLoadedInputBasis_encoderSpectators node member split tr
      (p x) x (P.originalNodeEncoderPull_outside node x)).2
  have hLive (x y : Qubits ambient) (h : (A x).1 = (A y).1) : (A (p x)).1 = (A (p y)).1 :=
    P.cvqcPrivate2_originalNodeEncoderLoadedLive node member split tr x y h
  have hW : W = p.permMatrix ℂ := P.originalNodeEncoderMatrix_permMatrix node
  exact (congrArg (fun U : Matrix (Qubits ambient) (Qubits ambient) ℂ => Uᴴ * ρ * U) hW).trans
    (cvqcPrivate2_liveReference_perm_preserved A p Ω hLive hRef)

/-- The normalized reference at entrance to the full physical node
uses its original unopened check and decoder supplies. The preceding
public encoder gives the same reference mass on this chart. -/
theorem originalNodeAdaptiveReference_encoderInvariant {n : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (Ω : Matrix (P.OriginalNodePassiveSpectators node member) (P.OriginalNodePassiveSpectators node member) ℂ)
    (G : Matrix (Qubits n) (Qubits ambient) ℂ) :
    let F := P.originalNodeLoadedFreshBasis node member
    let E := P.originalNodeLoadedInputBasis node member split tr
    let W := P.originalNodeEncoderMatrix node
    let Ω₀ : Matrix (P.cvqcPrivate2_Ref node member) (P.cvqcPrivate2_Ref node member) ℂ :=
      (liveReference (((Fin 3 → Fin 3 → Report v) × (Fin 3 → Fin 9 → Report v)) ×
        (RegisterBasis v 11 × RegisterBasis v 11)) Ω).submatrix F F
    let ρ := (liveReference (NativeUseLayerLive v split tr 0) Ω₀).submatrix E E
    refMass (Wᴴ * ρ * W) G = refMass ρ G := by
  intro F E W Ω₀ ρ
  exact congrArg (fun X => refMass X G) (P.originalNodeEncoder_mixedReference node member split tr Ω₀)

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

end


