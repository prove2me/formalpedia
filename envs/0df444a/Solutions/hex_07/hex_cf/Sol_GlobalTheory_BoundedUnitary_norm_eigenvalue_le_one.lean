-- Prove2me | solution 1 for GlobalTheory.BoundedUnitary.norm_eigenvalue_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T05:27:52.385157+00:00
-- url     : https://prove2.me/submissions/f84ec1f8-1ef4-42f0-aa45-23b11503bec1

import Mathlib
import Definitions.hex_b5.hex_5d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__AutomorphicFormsFiniteIdeal_b0faf62f09419ac0
import Definitions.hex_be.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HarishChandraFinite_65ac4ed5c44bce9e
import Definitions.hex_20.hex_32.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsSigmaList
import Definitions.hex_2b.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NormEigenvalueLeOne
import Definitions.hex_f5.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BoundedSubgroupOfIndefiniteUnitaryEqMaximalCompa
import Theorems.hex_78.hex_22.Thm_GlobalTheory_EigenvalueNormBound_norm_eigenvalue_le_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory GlobalTheory.AutFinLit GlobalTheory.Published.AutFin
open GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies (LieAt LieInf atPlace IsExpFam IsSmoothInf wordDer)
open scoped TensorProduct DirectSum Classical
open Matrix
open GlobalTheory GlobalTheory.BoundedUnitary
namespace GlobalTheory.BoundedUnitary
theorem _root_.solution {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (C : ℝ)
    (hC : ∀ k : ℕ, ∀ i j, ‖(M ^ k) i j‖ ≤ C) (v : Fin n → ℂ) (hv : v ≠ 0) (μ : ℂ)
    (h : M *ᵥ v = μ • v) : ‖μ‖ ≤ 1 := by
  first
  | exact @_root_.GlobalTheory.EigenvalueNormBound.norm_eigenvalue_le_one
  | exact _root_.GlobalTheory.EigenvalueNormBound.norm_eigenvalue_le_one
  | (apply _root_.GlobalTheory.EigenvalueNormBound.norm_eigenvalue_le_one <;> assumption)
  | (intros; apply _root_.GlobalTheory.EigenvalueNormBound.norm_eigenvalue_le_one <;> assumption)
  | (intros; apply @_root_.GlobalTheory.EigenvalueNormBound.norm_eigenvalue_le_one <;> first | assumption | infer_instance)
  | (intros; exact _root_.GlobalTheory.EigenvalueNormBound.norm_eigenvalue_le_one ..)
end GlobalTheory.BoundedUnitary
