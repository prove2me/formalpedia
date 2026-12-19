-- Prove2me | Definitions.hex_97.hex_6d.Def_CVQC_CCZ_622e75b4c2
-- name    : CVQC_CCZ_622e75b4c2
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T20:32:27.687103+00:00
-- url     : https://prove2.me/theorems/976d35c7-4edd-58ef-b9fb-41a44fe0ec8f
-- title:
--   CCZ Native Original Use Good Syndrome
-- statement:
--   - **CCZ Native Original Use Good Syndrome.** All fourteen good native invocations produce the original clear syndrome data with its exact transversal phase, together with their separate original lower packet amplitudes.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalUseGoodSyndrome](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalUseGoodSyndrome.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalUseGoodSyndrome.lean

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

import Definitions.hex_14.hex_d4.Def_CVQC_CCZ_583f826f1b
import Definitions.hex_62.hex_fc.Def_CVQC_CCZ_dc498d2dcb



set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection Distillation PauliBinary
open scoped Classical Matrix

private abbrev Cuts := 14*10
private abbrev Bits (s : Fin 11) := Qubits (nativeUseWorkingCount s)

private def localPhase (d : Qubits 3) : ℂ := if d 0 && d 1 && d 2 then -1 else 1

private theorem localPhase_as_sign (a : Qubits 42) (i : Fin 14) :
    localPhase (transversalQuestions a i) =
      PauliBinary.sign ((transversalBasis a).1 i * (transversalBasis a).2.1 i * (transversalBasis a).2.2 i) := by
  change (if a (transversalAddress i 0) && a (transversalAddress i 1) && a (transversalAddress i 2) then -1 else 1) =
    PauliBinary.sign ((if a (transversalAddress i 0) then 1 else 0) *
      (if a (transversalAddress i 1) then 1 else 0) * (if a (transversalAddress i 2) then 1 else 0))
  cases a (transversalAddress i 0) <;> cases a (transversalAddress i 1) <;>
    cases a (transversalAddress i 2) <;> simp [PauliBinary.sign]

private theorem phase_prod_eq (a : Qubits 42) :
    (∏ i : Fin 14, localPhase (transversalQuestions a i)) =
      PauliBinary.sign (parity (transversalBasis a).1 (transversalBasis a).2.1 (transversalBasis a).2.2) := by
  simp only [localPhase_as_sign,parity]
  let f (i : Fin 14) := (transversalBasis a).1 i * (transversalBasis a).2.1 i * (transversalBasis a).2.2 i
  change (∏ i, PauliBinary.sign (f i)) = PauliBinary.sign (∑ i, f i)
  induction (Finset.univ : Finset (Fin 14)) using Finset.induction_on with
  | empty => simp only [Finset.prod_empty,Finset.sum_empty,sign_zero]
  | insert i s hi ih => rw [Finset.prod_insert hi,Finset.sum_insert hi,sign_add,ih]

private def finalBitsEquiv : NativeUseLayerLogical Cuts ≃ NativeUseLayerData :=
  Equiv.piCongrRight fun i => Equiv.cast (congrArg Bits (nativeUseLayerStage_terminal i))

private theorem finalBitsEquiv_apply (a : NativeUseLayerLogical Cuts) :
    finalBitsEquiv a = nativeUseLayerFinalBits a := rfl

private theorem innerColumn_eq_clearCipher (v : ℕ) (b : Bool) (y : Report v) :
    innerColumn v b y = cipherBasis v (Equiv.refl _) ⟨0,0⟩ b y := by
  rw [cipherBasis_clear]

/-- All fourteen good native invocations produce the original clear
syndrome data with its exact transversal phase, together with their
separate original lower packet amplitudes. -/
theorem originalUseGoodTerminal_syndrome {v : ℕ} {Ref : Type*}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (b : Fin 14 → UseDecodedRecord) (ψ : Blocks Logical → Ref → ℂ)
    (x : NativeUseLayerRegister v split tr Cuts Ref) :
    let u := nativeUseLayerTerminalEquiv v split tr Ref x
    let lower := ∏ i : Fin 14, nativeUseClearLower v tr 3 (u.1.2 i)
    let ideal (d : NativeUseLayerData) (r : Ref) := encodeThree ψ (transversalBasis (transversalQuestions.symm d)) r
    let ξ (a : NativeUseLayerLogical Cuts) (r : Ref) := nativeUseLayerIdealCCZ ideal (nativeUseLayerFinalBits a) r
    let φ (j : Blocks Logical) (r : Ref) := PauliBinary.sign (parity j.1 j.2.1 j.2.2) * ψ j r
    nativeUseClearLayerEncode v split tr b Cuts ξ x =
      lower * sourceClearSyndromeData v φ (nativeUseLayerSyndromeData v split tr x) x.2 := by
  intro u lower ideal ξ φ
  let E := finalBitsEquiv.trans transversalQuestions.symm
  let a := nativeUseLayerSyndromeData v split tr x
  let f (d : Qubits 42) (i : Fin 14) :=
    nativeUseOtherIdealColumn v split tr b i (transversalQuestions d i) (x.1 i)
  let F (j : NativeUseLayerLogical Cuts) :=
    (∏ i, nativeUseClearKernel v split tr (b i) (nativeUseLayerStage Cuts i) (j i) (x.1 i)) * ξ j x.2
  change (∑ j, F j) = _
  have hTerm (d : Qubits 42) : F (E.symm d) =
        (∏ i, f d i) * encodeThree ψ (transversalBasis d) x.2 := by
    have hBits : nativeUseLayerFinalBits (E.symm d) = transversalQuestions d := by
      rw [← finalBitsEquiv_apply]
      exact finalBitsEquiv.apply_symm_apply _
    have hCoord (i : Fin 14) : E.symm d i =
        cast (congrArg Bits (nativeUseLayerStage_terminal i).symm) (transversalQuestions d i) := rfl
    unfold F ξ nativeUseLayerIdealCCZ ideal f
    rw [hBits,Equiv.symm_apply_apply]
    simp only [nativeUseOtherIdealColumn,hCoord,Finset.prod_mul_distrib]
    change _ * ((∏ i, localPhase (transversalQuestions d i)) * _) =
      ((∏ i, localPhase (transversalQuestions d i)) * _) * _
    ac_rfl
  calc
    (∑ j, F j) = ∑ d, F (E.symm d) := (E.symm.sum_comp F).symm
    _ = ∑ d, (∏ i, f d i) * encodeThree ψ (transversalBasis d) x.2 := Finset.sum_congr rfl (fun d _ => hTerm d)
    _ = _ := ?_
  let k (d : Qubits 42) := ∏ j : Fin 42, cipherBasis v (Equiv.refl _) ⟨0,0⟩ (d j) (a j)
  change (∑ d, (∏ i, f d i) * encodeThree ψ (transversalBasis d) x.2) =
    lower * ∑ d, k d * encodeThree φ (transversalBasis d) x.2
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro d _
  have hCol (i : Fin 14) :
      f d i = localPhase (transversalQuestions d i) *
        (nativeUseClearLower v tr 3 (u.1.2 i) * coordinateCodeColumn v (transversalQuestions d i) (u.1.1 i)) :=
    nativeUseOtherIdealColumn_terminal v split tr b i (transversalQuestions d i) x
  have hCoord (i : Fin 14) (r : Fin 3) :
      u.1.1 i r = a (transversalAddress i r) :=
    (congrFun (nativeUseLayerSyndromeData_coordinate v split tr x i) r).symm
  have hCode : (∏ i : Fin 14, coordinateCodeColumn v (transversalQuestions d i) (u.1.1 i)) =
      ∏ j : Fin 42, cipherBasis v (Equiv.refl _) ⟨0,0⟩ (d j) (a j) := by
    let A : Fin 14 × Fin 3 ≃ Fin 42 := (Equiv.prodComm _ _).trans finProdFinEquiv
    let k (j : Fin 42) := cipherBasis v (Equiv.refl _) ⟨0,0⟩ (d j) (a j)
    change _ = ∏ j, k j
    rw [← A.prod_comp k,Fintype.prod_prod_type]
    apply Finset.prod_congr rfl
    intro i _
    unfold coordinateCodeColumn
    apply Finset.prod_congr rfl
    intro r _
    rw [innerColumn_eq_clearCipher,hCoord]
    rfl
  have hProd : (∏ i, f d i) =
      PauliBinary.sign (parity (transversalBasis d).1 (transversalBasis d).2.1 (transversalBasis d).2.2) *
        (lower * k d) := by
    have he := Finset.prod_congr (rfl : (Finset.univ : Finset (Fin 14)) = Finset.univ) (fun i _ => hCol i)
    rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,phase_prod_eq,hCode] at he
    exact he
  have hPhase := transversal_ccz_encodeThree ψ (transversalBasis d) x.2
  change _ = encodeThree φ (transversalBasis d) x.2 at hPhase
  rw [hProd,← hPhase]
  ac_rfl

end QSampVerif.TriorthogonalCCZ


