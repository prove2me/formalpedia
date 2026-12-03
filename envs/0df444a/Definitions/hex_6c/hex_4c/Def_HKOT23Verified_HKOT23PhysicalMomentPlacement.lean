-- Prove2me | Definitions.hex_6c.hex_4c.Def_HKOT23Verified_HKOT23PhysicalMomentPlacement
-- name    : HKOT23Verified_HKOT23PhysicalMomentPlacement
-- status  : Definition
-- author  : @stockfish-soup
-- created : 2026-12-02T21:58:00.164879+00:00
-- url     : https://prove2.me/theorems/6c4c6349-dec8-5137-bb04-fc35b705cc53
-- statement:
--   For a finite decidable index set $I$, define the continuous complex-linear map taking an operator on $\mathbb C^I$ to its matrix in the standard Euclidean basis. For a basis equivalence $e:I\simeq J$ between finite decidable sets, also define continuous matrix reindexing by
--   $$\mathcal R_e(A)_{x,y}=A_{e^{-1}(x),e^{-1}(y)}.$$
--   For any finite site alphabet $I$, chain length $b$, and ordered two-site injection $w:\operatorname{Fin}(2)\hookrightarrow\operatorname{Fin}(b)$, define the complex-linear placement map, and its continuous version, by
--   $$\mathcal S_w(A)_{x,y}=\begin{cases}A_{x\circ w,y\circ w},&x_j=y_j\text{ for every }j\notin\operatorname{range}(w),\\0,&\text{otherwise},\end{cases}$$
--   where $A$ is indexed by two-site words and $x,y$ are $b$-site words. Thus placement tensors the selected matrix with the identity on the untouched sites, in the specified wire order.
--
--   These definitions apply to ordinary site coordinates and to the moment-site alphabet $I=(\operatorname{Fin}(k+1)\to\operatorname{Fin}(2))^2$. Their continuity supports passage through Bochner integrals when identifying actual Haar interactions. No positive spectral gap or proof of HKOT23 Lemma C.1 is asserted.
-- source:
--   Source-aligned local formalization: Solutions/HKOT23PhysicalMomentPlacement.lean, lines 12–54 (source module Solutions.HKOT23PhysicalMomentPlacement). Supporting local-coordinate and Haar-averaging infrastructure for the actual BHH16 moment Hamiltonian (28)–(29), https://arxiv.org/pdf/1208.0692v4, and HKOT23 Appendix C, https://arxiv.org/pdf/2302.14066v2.

import Definitions.hex_1e.hex_54.Def_HKOT23Verified_Section5TraceTools
import Definitions.hex_30.hex_bc.Def_HKOT23_BornMoments
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic
import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_31.hex_5c.Def_QuantumLTF_Membership_Supplement_symBand54
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.GroupTheory.Perm.ClosureSwap
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Logic.Equiv.Fintype
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
open MeasureTheory
open scoped Matrix.Norms.L2Operator

namespace HKOT23.BHH

/-- Matrix coordinates as a continuous linear map, so taking coordinates
commutes with actual Bochner integrals. -/
noncomputable def matrixCoordinatesCLM (I : Type*) [Fintype I] [DecidableEq I] :
    (EuclideanSpace ℂ I →L[ℂ] EuclideanSpace ℂ I) →L[ℂ] Matrix I I ℂ :=
  let L := (Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ)).symm.toAlgEquiv.toLinearEquiv.toLinearMap
  ⟨L,L.continuous_of_finiteDimensional⟩



open Classical in
/-- Place a two-site matrix on a selected ordered pair, with identity on
every untouched site. This definition applies to moment sites as well as
to ordinary qubits. -/
noncomputable def sitePlacementLinear {I : Type*} [Fintype I] {b : ℕ}
    (w : Fin 2 ↪ Fin b) : Matrix (Fin 2 → I) (Fin 2 → I) ℂ →ₗ[ℂ]
      Matrix (Fin b → I) (Fin b → I) ℂ where
  toFun A x y := if ∀ j : Fin b,j ∉ Set.range w → x j=y j then A (x ∘ w) (y ∘ w) else 0
  map_add' A B := by
    ext x y
    change (if ∀ j : Fin b,j ∉ Set.range w → x j=y j then
        A (x ∘ w) (y ∘ w)+B (x ∘ w) (y ∘ w) else 0)=
      (if ∀ j : Fin b,j ∉ Set.range w → x j=y j then A (x ∘ w) (y ∘ w) else 0)+
      (if ∀ j : Fin b,j ∉ Set.range w → x j=y j then B (x ∘ w) (y ∘ w) else 0)
    split_ifs <;> simp only [add_zero]
  map_smul' c A := by
    ext x y
    change (if ∀ j : Fin b,j ∉ Set.range w → x j=y j then
        c*A (x ∘ w) (y ∘ w) else 0)=
      c*(if ∀ j : Fin b,j ∉ Set.range w → x j=y j then A (x ∘ w) (y ∘ w) else 0)
    split_ifs <;> simp only [mul_zero]

noncomputable def sitePlacementCLM {I : Type*} [Fintype I] {b : ℕ}
    (w : Fin 2 ↪ Fin b) : Matrix (Fin 2 → I) (Fin 2 → I) ℂ →L[ℂ]
      Matrix (Fin b → I) (Fin b → I) ℂ :=
  ⟨sitePlacementLinear w,(sitePlacementLinear w).continuous_of_finiteDimensional⟩

noncomputable def reindexMatrixCLM {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (e : I ≃ J) : Matrix I I ℂ →L[ℂ] Matrix J J ℂ :=
  let L := (section5_reindex_hom e).toAlgEquiv.toLinearEquiv.toLinearMap
  ⟨L,L.continuous_of_finiteDimensional⟩













end HKOT23.BHH

end


