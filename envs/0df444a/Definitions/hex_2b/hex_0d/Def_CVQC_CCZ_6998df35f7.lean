-- Prove2me | Definitions.hex_2b.hex_0d.Def_CVQC_CCZ_6998df35f7
-- name    : CVQC_CCZ_6998df35f7
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T21:14:25.346662+00:00
-- url     : https://prove2.me/theorems/2b0d39cc-33b4-5ffc-bf62-745a09968804
-- title:
--   CCZ Native Original Unopened Parent Average
-- statement:
--   - **CCZ Native Original Unopened Parent Average.** The original inactive state becomes an independent basis ensemble on the ciphertext operator while the local parent and actual coherent outside amplitude stay together in the retained input.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalUnopenedParentAverage](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalUnopenedParentAverage.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalUnopenedParentAverage.lean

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

import Definitions.hex_bd.hex_27.Def_CVQC_CCZ_325adc7b0a
import Definitions.hex_10.hex_d1.Def_CVQC_CCZ_d7e8704494
import Definitions.hex_c3.hex_33.Def_CVQC_GraphState_270b30585d



set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 6700
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix Kronecker

/-- The original inactive state becomes an independent basis ensemble
on the ciphertext operator while the local parent and actual coherent
outside amplitude stay together in the retained input. -/
private theorem inactiveParentMean {K L I R O : Type*}
    [Fintype K] [Fintype L] [Fintype I] [Fintype R] [Nonempty I] [DecidableEq I] [DecidableEq L] [DecidableEq R]
    (ζ : K → I × R → ℂ) (ψ : L → ℂ) (χ : R → ℂ)
    (G : Matrix O (L × I × R) ℂ)
    (hAvg : (Fintype.card K : ℂ)⁻¹ • (∑ k, amplitudeDensity (ζ k)) = liveReference I (amplitudeDensity χ)) :
    let E : L × I × R ≃ I × L × R := (Equiv.prodAssoc L I R).symm.trans
      (((Equiv.prodComm L I).prodCongr (Equiv.refl R)).trans (Equiv.prodAssoc I L R))
    let H := G.submatrix id E.symm
    let φ (x : L × R) := ψ x.1 * χ x.2
    (Fintype.card K : ℂ)⁻¹ • (∑ k : K, amplitudeDensity (G *ᵥ fun x => ψ x.1 * ζ k x.2)) =
      ∑ i : I, amplitudeDensity (discardedResourceResidual H i *ᵥ φ) := by
  intro E H φ
  let z (k : K) (x : I × L × R) := ψ x.2.1 * ζ k (x.1,x.2.2)
  have hz (k : K) : G *ᵥ (fun x : L × I × R => ψ x.1 * ζ k x.2) = H *ᵥ z k :=
    (Matrix.submatrix_mulVec_equiv G (z k) id E.symm).symm
  have hρ : (Fintype.card K : ℂ)⁻¹ • (∑ k, amplitudeDensity (z k)) = liveReference I (amplitudeDensity φ) := by
    ext a b
    let p := (a.1,a.2.2)
    let q := (b.1,b.2.2)
    have h := congrArg (fun M : Matrix (I × R) (I × R) ℂ => M p q) hAvg
    have hRow (k : K) : z k a * star (z k b) = ψ a.2.1 * star (ψ b.2.1) * (ζ k p * star (ζ k q)) := by
      simp only [z,p,q,star_mul]
      ring
    simp only [Matrix.smul_apply,Matrix.sum_apply,amplitudeDensity,Matrix.vecMulVec_apply,Pi.star_apply,smul_eq_mul,
      hRow,← Finset.mul_sum] at h ⊢
    rw [← mul_left_comm (ψ a.2.1 * star (ψ b.2.1)),h]
    simp only [liveReference,Matrix.kroneckerMap_apply,Matrix.smul_apply,Matrix.vecMulVec_apply,
      Pi.star_apply,smul_eq_mul,φ,star_mul,p,q]
    ring
  have hReconstruct := discardedResourceResidual_reconstruct H (amplitudeDensity φ)
  have hRetire : (∑ i : I, amplitudeDensity (discardedResourceResidual H i *ᵥ φ)) =
      H * liveReference I (amplitudeDensity φ) * Hᴴ := by
    simpa only [syndromeDecoderDensity_mulVec,liveReference,Matrix.smul_kronecker,Complex.ofReal_inv,
      Complex.ofReal_natCast] using hReconstruct
  simp only [hz,syndromeDecoderDensity_mulVec,← Matrix.mul_sum,← Matrix.sum_mul]
  rw [← Matrix.smul_mul,← Matrix.mul_smul,hρ]
  simpa only [syndromeDecoderDensity_mulVec] using hRetire.symm

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev Inactive (v : ℕ) := Fin 14 → Fin 3 → GadgetMemberEndpoint 2 → Report v
private abbrev Outside := AmbientPacketReference (P.fullBankPlace node member)

/-- At the actual retained parent cut, the unopened original member
keys disappear into a normalized basis ensemble of the common fixed
ciphertext operator, preserving the whole original exterior state. -/
theorem originalNodePreparedInactive_parentAverage {n : ℕ}
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (opened : OriginalNodeOpenedKeys v) (order : Fin 14 → Fin 3 → Bool)
    (ψ : RegisterBasis v 3 → ℂ) (χ : P.Outside node member → ℂ)
    (G : Matrix (Qubits n) (RegisterBasis v 3 × P.OriginalNodePassiveSpectators node member) ℂ) :
    let E := originalNodeKeyTapeEquiv node member tr
    let z (k : OriginalNodeUnopenedKeys v) (r : P.OriginalNodePassiveSpectators node member) :=
      P.originalNodePreparedInactiveColumn node member π (E.symm (opened,k)).1 order r * χ r.2
    let A : (RegisterBasis v 3 × P.OriginalNodePassiveSpectators node member) ≃
        Inactive v × RegisterBasis v 3 × P.Outside node member :=
      (Equiv.prodAssoc (RegisterBasis v 3) (Inactive v) (P.Outside node member)).symm.trans
        (((Equiv.prodComm (RegisterBasis v 3) (Inactive v)).prodCongr (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _))
    let H := G.submatrix id A.symm
    let φ (x : RegisterBasis v 3 × P.Outside node member) := ψ x.1 * χ x.2
    (Fintype.card (OriginalNodeUnopenedKeys v) : ℂ)⁻¹ • (∑ k : OriginalNodeUnopenedKeys v,
      amplitudeDensity (G *ᵥ fun x => ψ x.1 * z k x.2)) =
      ∑ i : Inactive v, amplitudeDensity (discardedResourceResidual H i *ᵥ φ) := by
  intro E z A H φ
  exact inactiveParentMean z ψ χ G (P.originalNodePreparedInactive_average node member tr π opened order χ)

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout


