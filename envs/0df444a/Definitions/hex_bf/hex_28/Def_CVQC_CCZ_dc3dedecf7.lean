-- Prove2me | Definitions.hex_bf.hex_28.Def_CVQC_CCZ_dc3dedecf7
-- name    : CVQC_CCZ_dc3dedecf7
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T21:18:45.56911+00:00
-- url     : https://prove2.me/theorems/bf28e6ce-17b8-5488-8cd4-a5e2fb58c350
-- title:
--   CCZ Native Original Frontier Parent Mean
-- statement:
--   - **CCZ Native Original Frontier Parent Mean.** Average the original unused pads with a fixed physical ciphertext chart and an arbitrary coherent outside column.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalFrontierParentMean](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalFrontierParentMean.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalFrontierParentMean.lean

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

import Definitions.hex_2b.hex_0d.Def_CVQC_CCZ_6998df35f7
import Definitions.hex_c0.hex_75.Def_CVQC_CCZ_14aa5aeb80



set_option autoImplicit false
set_option maxHeartbeats 690000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript GardenHose
open scoped Classical Matrix Kronecker

noncomputable def normalizedBasisForFrontier {I : Type*} [Fintype I] [DecidableEq I] (i j : I) : ℂ :=
  if j = i then (Real.sqrt (Fintype.card I) : ℂ)⁻¹ else 0

private theorem inactiveCoordinate_basis_mulVec {I L R O : Type*}
    [Fintype I] [Fintype L] [Fintype R] [DecidableEq I] [DecidableEq L] [DecidableEq R]
    (G : Matrix O (L × I × R) ℂ) (i : I) (φ : L × R → ℂ) :
    let E : L × I × R ≃ I × L × R := (Equiv.prodAssoc L I R).symm.trans
      (((Equiv.prodComm L I).prodCongr (Equiv.refl R)).trans (Equiv.prodAssoc I L R))
    discardedResourceResidual (G.submatrix id E.symm) i *ᵥ φ =
      G *ᵥ (fun x : L × I × R => normalizedBasisForFrontier i x.2.1 * φ (x.1,x.2.2)) := by
  intro E
  let H := G.submatrix id E.symm
  let scale := (Real.sqrt (Fintype.card I) : ℂ)⁻¹
  let J := discardedBasisInclusion (R := L × R) i
  let w (x : I × L × R) := normalizedBasisForFrontier i x.1 * φ x.2
  have hJ : scale • (J *ᵥ φ) = w := by
    funext x
    change scale * (J *ᵥ φ) x = _
    unfold J discardedBasisInclusion w normalizedBasisForFrontier
    dsimp only [scale]
    by_cases h : x.1 = i <;>
      simp only [h,Matrix.mulVec,dotProduct,Matrix.of_apply,true_and,false_and,
        if_true,if_false,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,Finset.sum_const_zero,mul_zero]
  change (scale • (H*J)) *ᵥ φ = _
  rw [Matrix.smul_mulVec,← Matrix.mulVec_mulVec,← Matrix.mulVec_smul,hJ]
  exact Matrix.submatrix_mulVec_equiv G w id E.symm

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev Inactive (v : ℕ) := Fin 14 → Fin 3 → GadgetMemberEndpoint 2 → Report v
private abbrev Passive := P.OriginalNodePassiveSpectators node member
private abbrev Raw (v : ℕ) := (Fin 14 → UseBankReports v) ×
  (((Fin 3 → Fin 3 → Report v) × (Fin 3 → Fin 9 → Report v)) ×
    (OriginalDecoderRemaining 0 → BellRecord v)) ×
  (OriginalDecoderInactiveSlot → Report v) × SyndromeRetiredBank v

/-- Average the original unused pads with a fixed physical ciphertext
chart and an arbitrary coherent outside column. -/
theorem originalNodeUnopenedParent_mean {n : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (raw : Raw v)
    (G : Matrix (Qubits n) (RegisterBasis v 3 × P.Passive node member) ℂ)
    (π : Equiv.Perm (Positions v)) (opened : OriginalNodeOpenedKeys v) (order : Fin 14 → Fin 3 → Bool)
    (parent : RegisterBasis v 3 → ℂ) (out : QState ambient)
    (hOut : SupportedAwayFrom (Set.range (P.fullBankPlace node member)) out) :
    let E := originalNodeKeyTapeEquiv node member tr
    let B := P.fullNodeBankBasis node member
    let M := P.originalNodeRetiredParentAmbient node member split tr raw G
    let D (i : Inactive v) := P.originalNodeRetiredParentInactiveDiagonal node member split tr raw (normalizedBasisForFrontier i)
    let state (x : Qubits ambient) := parent (fun j => P.decoderPacketReport x (node.retainedPacket member j)) * out x
    let z (k : OriginalNodeUnopenedKeys v) (a : RegisterBasis v 3 × P.Passive node member) :=
      parent a.1 * (P.originalNodePreparedInactiveColumn node member π (E.symm (opened,k)).1 order a.2 * out (B.symm (0,a.2.2)))
    (Fintype.card (OriginalNodeUnopenedKeys v) : ℂ)⁻¹ • (∑ k : OriginalNodeUnopenedKeys v, amplitudeDensity (G *ᵥ z k)) =
      ∑ i : Inactive v, amplitudeDensity ((M * D i) *ᵥ state) := by
  intro E B M D state z
  let χ (x : AmbientPacketReference (P.fullBankPlace node member)) := out (B.symm (0,x))
  have hAvg := P.originalNodePreparedInactive_parentAverage node member tr π opened order parent χ G
  refine hAvg.trans ?_
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg amplitudeDensity
  refine Eq.trans (inactiveCoordinate_basis_mulVec G i (fun x => parent x.1 * χ x.2)) ?_
  rw [P.originalNodeRetiredParentAmbient_absorb node member split tr raw G parent (normalizedBasisForFrontier i) out hOut]
  apply congrArg (G *ᵥ ·)
  funext x
  exact mul_left_comm _ _ _

/-- At the original child-first cut, the actual unopened key
expectation advances the frontier under a common family of ambient
ciphertext operations indexed by the original retired basis words. -/
theorem originalArbitraryFrontier_unopenedParent_mean {n : ℕ}
    (gates reports : ℕ) (hDigits : ∀ w ∈ P.keys, w.length ≤ 2)
    (hSlots : ∀ k : PreparationTreeKind,6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (raw : Raw v)
    (G : Matrix (Qubits n) (RegisterBasis v 3 × P.Passive node member) ℂ)
    (π : Equiv.Perm (Positions v)) (opened : OriginalNodeOpenedKeys v) (order : Fin 14 → Fin 3 → Bool)
    (column : MagicSource depth → RegisterBasis v 3 → ℂ) (parent : RegisterBasis v 3 → ℂ)
    {done future : List (CCZTreeNode depth)} (hOrder : cczTreeNodeOrder depth = done ++ node :: future)
    (ρ external : QState ambient) (hρ : P.TreeResidueSupported member done ρ) (hExt : P.TreeExternal member external) :
    let E := originalNodeKeyTapeEquiv node member tr
    let B := P.fullNodeBankBasis node member
    let out := P.originalArbitraryFrontierOutside member gates reports hDigits hSlots column done future node ρ external
    let next := Function.update column (.inr node) parent
    let M := P.originalNodeRetiredParentAmbient node member split tr raw G
    let D (i : Inactive v) := P.originalNodeRetiredParentInactiveDiagonal node member split tr raw (normalizedBasisForFrontier i)
    let state := P.originalArbitraryFrontier member gates reports hDigits hSlots next (done ++ [node]) future ρ external
    let z (k : OriginalNodeUnopenedKeys v) (a : RegisterBasis v 3 × P.Passive node member) :=
      parent a.1 * (P.originalNodePreparedInactiveColumn node member π (E.symm (opened,k)).1 order a.2 * out (B.symm (0,a.2.2)))
    P.TreeResidueSupported member (done ++ [node]) ρ ∧
      (Fintype.card (OriginalNodeUnopenedKeys v) : ℂ)⁻¹ • (∑ k : OriginalNodeUnopenedKeys v, amplitudeDensity (G *ᵥ z k)) =
        ∑ i : Inactive v, amplitudeDensity ((M * D i) *ᵥ state) := by
  intro E B out next M D state z
  let χ (x : AmbientPacketReference (P.fullBankPlace node member)) := out (B.symm (0,x))
  have hAvg := P.originalNodePreparedInactive_parentAverage node member tr π opened order parent χ G
  have step (i : Inactive v) := P.originalArbitraryFrontier_absorbParent node member gates reports hDigits hSlots
    split tr raw G (normalizedBasisForFrontier i) column parent hOrder ρ external hρ hExt
  have hPast : P.TreeResidueSupported member (done ++ [node]) ρ := (step 0).1
  refine ⟨hPast,hAvg.trans ?_⟩
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg amplitudeDensity
  refine Eq.trans (inactiveCoordinate_basis_mulVec G i (fun x => parent x.1 * χ x.2)) ?_
  have h := (step i).2
  rw [h]
  apply congrArg (G *ᵥ ·)
  funext x
  exact mul_left_comm _ _ _

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout


