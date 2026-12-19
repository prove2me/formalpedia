-- Prove2me | Definitions.hex_38.hex_2e.Def_CVQC_CCZ_e1272c148e
-- name    : CVQC_CCZ_e1272c148e
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T17:16:08.550333+00:00
-- url     : https://prove2.me/theorems/382e5506-8c87-5e44-8350-189de8888548
-- title:
--   CCZ One Bad Syndrome Handoff
-- statement:
--   - **CCZ One Bad Syndrome Handoff.** Flatten the terminal working triples in the original outer-block order used by the literal syndrome circuit.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZOneBadSyndromeHandoff](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZOneBadSyndromeHandoff.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZOneBadSyndromeHandoff.lean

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

import Definitions.hex_ca.hex_b5.Def_CVQC_CCZ_9e45cdc87b
import Definitions.hex_3f.hex_b5.Def_CVQC_CCZ_485c49caa0
import Definitions.hex_57.hex_b7.Def_CVQC_CCZ_38d88635b8



set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500
set_option maxHeartbeats 1800000

namespace QSampVerif.CCZInjection

open QAlgorithms TrapCode Distillation TriorthogonalCCZ
open scoped Matrix Classical

private abbrev N := 14*10
private abbrev P (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (s : Fin 11) :=
  NativeUseRegister v split tr s Unit
private abbrev Outcomes (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord) :=
  FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
    (nativeUseLayerOriginalAcceptAt v split tr π raw b) 0 N

/-- Flatten the terminal working triples in the original outer-block
order used by the literal syndrome circuit. -/
def nativeUseLayerSyndromeData {Ref : Type*} (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (x : NativeUseLayerRegister v split tr N Ref) : RegisterBasis v 42 :=
  fun j =>
    let a := (finProdFinEquiv : Fin 3 × Fin 14 ≃ Fin 42).symm j
    (nativeUseLayerTerminalEquiv v split tr Ref x).1.1 a.2 a.1

theorem nativeUseLayerSyndromeData_coordinate {Ref : Type*} (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (x : NativeUseLayerRegister v split tr N Ref) (i : Fin 14) :
    (fun r => nativeUseLayerSyndromeData v split tr x (transversalAddress i r)) =
      (nativeUseLayerTerminalEquiv v split tr Ref x).1.1 i := by
  funext r
  simp only [nativeUseLayerSyndromeData,transversalAddress,Equiv.symm_apply_apply]

private theorem final_clear_column (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (b : UseDecodedRecord) (d : Qubits 3)
    {s : Fin 11} (e : s = Fin.last 10) (x : P v split tr s) :
    let u := cast (congrArg (P v split tr) e) x
    nativeUseClearKernel v split tr b s (cast (congrArg (fun j => Qubits (nativeUseWorkingCount j)) e.symm) d) x =
      nativeUseClearLower v tr 3 u.2.2.1 * coordinateCodeColumn v d u.1 := by
  cases e
  dsimp only
  simp only [cast_eq]
  obtain ⟨a,⟨⟩,lower,⟨⟩⟩ := x
  unfold nativeUseClearKernel
  change nativeUseClearBoundary v split tr b 10 (fun (x : Qubits 3) (_ : Unit) => if x = d then 1 else 0)
    (a,(),lower,()) = nativeUseClearLower v tr 3 lower * coordinateCodeColumn v d a
  rw [nativeUseClearBoundary_finished]
  congr 1
  unfold encodeRegister coordinateCodeColumn
  simp only [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true,cipherBasis_clear]

theorem nativeUseOtherIdealColumn_terminal {Ref : Type*} (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (b : Fin 14 → UseDecodedRecord)
    (i : Fin 14) (d : Qubits 3) (x : NativeUseLayerRegister v split tr N Ref) :
    let u := nativeUseLayerTerminalEquiv v split tr Ref x
    nativeUseOtherIdealColumn v split tr b i d (x.1 i) =
      (if d 0 && d 1 && d 2 then -1 else 1) *
        (nativeUseClearLower v tr 3 (u.1.2 i) * coordinateCodeColumn v d (u.1.1 i)) := by
  dsimp only
  unfold nativeUseOtherIdealColumn
  exact congrArg (_ * ·) (final_clear_column v split tr (b i) d (nativeUseLayerStage_terminal i) (x.1 i))

/-- Relate invocation-major logical columns to the syndrome circuit's
row-major indexing. -/
def oneBadOtherBits (bad : Fin 14) : NativeUseOtherData bad ≃ SyndromeOffBits bad where
  toFun d r i := d i r
  invFun d i r := d r i
  left_inv _ := rfl
  right_inv _ := rfl

/-- The input data of the literal fourteen-call schedule, sliced on
the distinguishable flagged coordinate. -/
noncomputable def oneBadOuterLogicalInput {Ref : Type*} (bad : Fin 14) (ψ : Blocks Logical → Ref → ℂ)
    (l : Qubits 3) (d : NativeUseOtherData bad) (r : Ref) : ℂ :=
  encodeThree ψ (transversalBasis ((syndromeLogicalCoordinateChart bad).symm (l,oneBadOtherBits bad d))) r

private theorem sign_sum {I : Type*} [Fintype I] (x : I → ZMod 2) :
    PauliBinary.sign (∑ i, x i) = ∏ i, PauliBinary.sign (x i) := by
  refine Finset.induction_on Finset.univ ?_ ?_
  · simp [PauliBinary.sign_zero]
  · intro i s hi ih
    rw [Finset.sum_insert hi,Finset.prod_insert hi,PauliBinary.sign_add,ih]

private abbrev cczSign (d : Qubits 3) : ℂ := if d 0 && d 1 && d 2 then -1 else 1

private theorem transversal_sign (a : Qubits 42) (i : Fin 14) :
    PauliBinary.sign ((transversalBasis a).1 i * (transversalBasis a).2.1 i * (transversalBasis a).2.2 i) =
      cczSign (fun r => a (transversalAddress i r)) := by
  change PauliBinary.sign ((if a (transversalAddress i 0) then 1 else 0) *
    (if a (transversalAddress i 1) then 1 else 0) * (if a (transversalAddress i 2) then 1 else 0)) = _
  cases h₀ : a (transversalAddress i 0) <;> cases h₁ : a (transversalAddress i 1) <;>
    cases h₂ : a (transversalAddress i 2) <;> simp [PauliBinary.sign,h₀,h₁,h₂]

private theorem oneBad_transversal_sign (bad : Fin 14) (l : Qubits 3) (d : NativeUseOtherData bad) :
    let a := (syndromeLogicalCoordinateChart bad).symm (l,oneBadOtherBits bad d)
    cczSign l * (∏ i : NativeUseOtherInvocations bad, cczSign (d i)) =
      PauliBinary.sign (parity (transversalBasis a).1 (transversalBasis a).2.1 (transversalBasis a).2.2) := by
  dsimp only
  let B := syndromeLogicalCoordinateChart bad
  let a := B.symm (l,oneBadOtherBits bad d)
  let f (i : Fin 14) := cczSign (fun r => a (transversalAddress i r))
  have h := B.apply_symm_apply (l,oneBadOtherBits bad d)
  change (syndromeLogicalCoordinateChart bad) a = (l,oneBadOtherBits bad d) at h
  rw [syndromeLogicalCoordinateChart_apply] at h
  have hl : f bad = cczSign l := congrArg (fun p : Qubits 3 × SyndromeOffBits bad => cczSign p.1) h
  have hd (i : NativeUseOtherInvocations bad) : f i = cczSign (d i) :=
    congrArg (fun p : Qubits 3 × SyndromeOffBits bad => cczSign (fun r => p.2 r i)) h
  change _ = PauliBinary.sign (parity (transversalBasis a).1 (transversalBasis a).2.1 (transversalBasis a).2.2)
  rw [parity,sign_sum]
  simp only [transversal_sign]
  change _ = ∏ i, f i
  rw [Fintype.prod_eq_mul_prod_compl bad]
  have hs : (∏ i ∈ ({bad} : Finset (Fin 14))ᶜ, f i) = ∏ i : NativeUseOtherInvocations bad, f i :=
    Finset.prod_subtype ({bad}ᶜ) (fun i => by simp) f
  rw [hs,hl]
  simp only [hd]

/-- Reference factor of the thirteen good calls: the complete physical
bank of retired lower packets in its native invocation order. -/
noncomputable def oneBadGoodLower (v : ℕ) (tr : Fin 4 ≃ Bool × Fin 2) (bad : Fin 14)
    (lower : Fin 14 → RegisterBasis v 6) : ℂ :=
  ∏ i : NativeUseOtherInvocations bad, nativeUseClearLower v tr 3 (lower i)

private theorem oneBad_outerLogical_after_transversal {Ref : Type*} (bad : Fin 14)
    (ψ : Blocks Logical → Ref → ℂ) (l : Qubits 3) (d : NativeUseOtherData bad) (r : Ref) :
    (cczSign l * ∏ i : NativeUseOtherInvocations bad, cczSign (d i)) * oneBadOuterLogicalInput bad ψ l d r =
      oneBadOuterLogicalInput bad (fun a t => PauliBinary.sign (parity a.1 a.2.1 a.2.2) * ψ a t) l d r :=
  (congrArg (· * oneBadOuterLogicalInput bad ψ l d r) (oneBad_transversal_sign bad l d)).trans
    (transversal_ccz_encodeThree ψ _ r)

/-- The live state from the thirteen ideal CCZ factors equals the
source outer encoding sliced in the literal syndrome indexing. Every
good retired packet remains as a separate normalized tensor factor. -/
theorem oneBadOuterLogical_postUseSlice {Ref : Type*} (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (b : Fin 14 → UseDecodedRecord)
    (bad : Fin 14) (ψ : Blocks Logical → Ref → ℂ) (x : NativeUseLayerRegister v split tr N Ref) (l : Qubits 3) :
    let ψ' (a : Blocks Logical) (r : Ref) := PauliBinary.sign (parity a.1 a.2.1 a.2.2) * ψ a r
    let u := nativeUseLayerTerminalEquiv v split tr Ref x
    let E := syndromeCoordinateChart v bad
    let a := nativeUseLayerSyndromeData v split tr x
    cczSign l * (∑ d : NativeUseOtherData bad,
      (∏ i : NativeUseOtherInvocations bad, nativeUseOtherIdealColumn v split tr b i (d i) (x.1 i)) *
        oneBadOuterLogicalInput bad ψ l d x.2) =
    oneBadGoodLower v tr bad u.1.2 *
      syndromeOtherEncoding v bad (fun a r => encodeThree ψ' (transversalBasis a) r) l ((E a).2,x.2) := by
  dsimp only
  let ψ' (a : Blocks Logical) (r : Ref) := PauliBinary.sign (parity a.1 a.2.1 a.2.2) * ψ a r
  let u := nativeUseLayerTerminalEquiv v split tr Ref x
  let a := nativeUseLayerSyndromeData v split tr x
  let E := syndromeCoordinateChart v bad
  let B := oneBadOtherBits bad
  simp only [nativeUseOtherIdealColumn_terminal,Finset.prod_mul_distrib]
  unfold syndromeOtherEncoding
  rw [← B.sum_comp, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  have hCode : (∏ i : NativeUseOtherInvocations bad, coordinateCodeColumn v (d i) (u.1.1 i)) =
      ∏ r : Fin 3, ∏ i : NativeUseOtherInvocations bad, innerColumn v (B d r i) ((E a).2 r i) := by
    unfold coordinateCodeColumn
    rw [Finset.prod_comm]
    apply Finset.prod_congr rfl
    intro r _
    apply Finset.prod_congr rfl
    intro i _
    have h := congrFun (nativeUseLayerSyndromeData_coordinate v split tr x i) r
    change a (transversalAddress i r) = u.1.1 i r at h
    change innerColumn v (d i r) (u.1.1 i r) = innerColumn v (d i r) (a (transversalAddress i r))
    rw [h]
  have hPhase := oneBad_outerLogical_after_transversal bad ψ l d x.2
  change cczSign l * (((∏ i : NativeUseOtherInvocations bad, cczSign (d i)) *
      ((∏ i : NativeUseOtherInvocations bad, nativeUseClearLower v tr 3 (u.1.2 i)) *
        ∏ i : NativeUseOtherInvocations bad, coordinateCodeColumn v (d i) (u.1.1 i))) *
      oneBadOuterLogicalInput bad ψ l d x.2) =
    oneBadGoodLower v tr bad u.1.2 * ((∏ r : Fin 3, ∏ i : NativeUseOtherInvocations bad,
      innerColumn v (B d r i) ((E a).2 r i)) * oneBadOuterLogicalInput bad ψ' l d x.2)
  rw [hCode,← hPhase]
  unfold oneBadGoodLower
  ring

private theorem encodeTrapCoordinate_smul {Ref : Type*} (v : ℕ) (α : ℂ)
    (φ : Qubits 3 → Ref → ℂ) (a : CoordinateTriple v) (r : Ref) :
    encodeTrapCoordinate v (α • φ) a r = α * encodeTrapCoordinate v φ a r := by
  unfold encodeTrapCoordinate
  simp only [Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_left_comm]

/-- The exact coherent accepted all-low injection output feeds the
literal syndrome circuit in its original 42-packet order. The flagged
operator keeps its six measured-later lower packets and the original
reference, and the other 78 retired packets remain explicit. -/
theorem nativeUseOneBadOuter_postUse_syndrome {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (bad : Fin 14) (q : FutureUseMasks (nativeUseLayerGroupWidth v) 0 N)
    (hLow : ∀ i : NativeUseOtherInvocations bad, nativeUseLayerLocallyLow v i 0 N q)
    (y : Outcomes v split tr π raw b) (aux : UseAuxiliaryPads (Pad (Positions v)))
    (magic : CoordinateTriple v → ℂ) (ψ : Blocks Logical → Ref → ℂ)
    (x : NativeUseLayerRegister v split tr N Ref) :
    let u := nativeUseLayerTerminalEquiv v split tr Ref x
    let ψ' (a : Blocks Logical) (r : Ref) := PauliBinary.sign (parity a.1 a.2.1 a.2.2) * ψ a r
    let K := nativeUseBadWorkingKraus v split tr π magic (nativeUseOneBadLocalMask v bad q) (b bad)
      (nativeUseOneBadLocalWords v split tr π raw b bad y) (u.1.2 bad) * nativeUseBadIdealCCZ v
    nativeUseLayerArbitraryLoadedBranch v split tr π raw b q y (nativeUseOneBadBareInput v bad magic
      (fun a d r => encodeTrapCoordinate v (fun l t => oneBadOuterLogicalInput bad ψ l d t) a r)) x =
      (nativeUseOtherBranchGain v split tr π raw b bad q y * oneBadGoodLower v tr bad u.1.2) *
        syndromeLiveOperator bad K (sourceClearSyndromeData v ψ') (nativeUseLayerSyndromeData v split tr x) x.2 := by
  dsimp only
  let u := nativeUseLayerTerminalEquiv v split tr Ref x
  let a := nativeUseLayerSyndromeData v split tr x
  let E := syndromeCoordinateChart v bad
  let ψ' (a : Blocks Logical) (r : Ref) := PauliBinary.sign (parity a.1 a.2.1 a.2.2) * ψ a r
  let K := nativeUseBadWorkingKraus v split tr π magic (nativeUseOneBadLocalMask v bad q) (b bad)
    (nativeUseOneBadLocalWords v split tr π raw b bad y) (u.1.2 bad) * nativeUseBadIdealCCZ v
  let α := oneBadGoodLower v tr bad u.1.2
  let D := sourceClearSyndromeData v ψ'
  let φ := syndromeOtherEncoding v bad (fun a r => encodeThree ψ' (transversalBasis a) r)
  unfold nativeUseLayerArbitraryLoadedBranch
  rw [nativeUseOneBadBareInput_loads]
  rw [nativeUseLayerOneBad_postState_eq_of_locallyLow v split tr π raw b bad q hLow y aux magic
    (oneBadOuterLogicalInput bad ψ) x]
  let F (l : Qubits 3) (_ : Unit) := cczSign l * ∑ d : NativeUseOtherData bad,
    (∏ i : NativeUseOtherInvocations bad, nativeUseOtherIdealColumn v split tr b i (d i) (x.1 i)) *
      oneBadOuterLogicalInput bad ψ l d x.2
  let F' (l : Qubits 3) (_ : Unit) := φ l ((E a).2,x.2)
  change nativeUseOtherBranchGain v split tr π raw b bad q y * (K *ᵥ (encodeTrapCoordinate v F · ())) (u.1.1 bad) =
    (nativeUseOtherBranchGain v split tr π raw b bad q y * α) * syndromeLiveOperator bad K D a x.2
  have hF : F = α • F' := by
    funext l r
    exact oneBadOuterLogical_postUseSlice v split tr b bad ψ x l
  rw [hF]
  have hF' : (encodeTrapCoordinate v (α • F') · ()) = α • (encodeTrapCoordinate v F' · ()) :=
    funext fun y => encodeTrapCoordinate_smul v α F' y ()
  rw [hF',Matrix.mulVec_smul]
  have hCoord : (E a).1 = u.1.1 bad := nativeUseLayerSyndromeData_coordinate v split tr x bad
  have hFiber : (encodeTrapCoordinate v F' · ()) = fun z => D (E.symm (z,(E a).2)) x.2 := by
    funext z
    have h := encodeRegister_syndromeCoordinate v bad (fun t r => encodeThree ψ' (transversalBasis t) r)
      (E.symm (z,(E a).2)) x.2
    dsimp only at h
    change D (E.symm (z,(E a).2)) x.2 = encodeTrapCoordinate v φ
      (E (E.symm (z,(E a).2))).1 ((E (E.symm (z,(E a).2))).2,x.2) at h
    rw [Equiv.apply_symm_apply] at h
    exact h.symm
  rw [hFiber,← hCoord]
  exact (mul_assoc _ _ _).symm

end QSampVerif.CCZInjection


