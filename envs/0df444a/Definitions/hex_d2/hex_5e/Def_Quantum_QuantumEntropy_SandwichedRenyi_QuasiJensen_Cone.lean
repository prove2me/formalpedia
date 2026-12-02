-- Prove2me | Definitions.hex_d2.hex_5e.Def_Quantum_QuantumEntropy_SandwichedRenyi_QuasiJensen_Cone
-- name    : Quantum_QuantumEntropy_SandwichedRenyi_QuasiJensen_Cone
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T02:32:02.868191+00:00
-- url     : https://prove2.me/theorems/d25e4e3a-15bf-547d-bb07-f767d6225c16
-- title:
--   Cone
-- statement:
--   Definitions and structural lemmas for Cone, from Kazumi Kasaura, Kei Tsukamoto, Kento Mori, Lisa Mizuno, Takahiro Namatame, Yuta Oriike, Masaya Taniguchi, Sho Sonoda, and Hayata Yamasaki (Hayata-Yamasaki-Group/lean-quantum; see pinned Apache-2.0 LICENSE and README.md)'s pinned Lean-Quantum: Quantum Information Theory, Löwner-Heinz, Lieb-Ando, and Sandwiched Rényi DPI development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/QuasiJensen/Cone.lean

import Definitions.hex_38.hex_5a.Def_Quantum_QuantumEntropy_Common_PositiveDefinitePerturbation
import Definitions.hex_73.hex_08.Def_Quantum_QuantumEntropy_Common_OperatorScalarTower
import Definitions.hex_8d.hex_58.Def_Quantum_QuantumEntropy_SandwichedRenyiRelativeEntropy
import Definitions.hex_b7.hex_8d.Def_Quantum_QuantumEntropy_HaarUnitaryMeasureCore
import Definitions.hex_7c.hex_ec.Def_Quantum_QuantumEntropy_TensorCFCCore
import Theorems.hex_40.hex_c3.Thm_HaarUnitaryCLM_traceOutLeft_toLinearMap
import Theorems.hex_c5.hex_8e.Thm_HaarUnitaryCLM_traceOutRight_toLinearMap
import Theorems.hex_29.hex_88.Thm_JensenOperatorInequality_blockDiagonalHom_apply
import Theorems.hex_b4.hex_68.Thm_JensenOperatorInequality_blockDiagonal_one
import Theorems.hex_86.hex_d3.Thm_JensenOperatorInequality_blockOp_star
import Theorems.hex_54.hex_38.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_one
import Theorems.hex_6f.hex_e8.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_zero
import Theorems.hex_0f.hex_a4.Thm_JensenOperatorInequality_hsumProj_blockOp_one
import Theorems.hex_2d.hex_22.Thm_JensenOperatorInequality_hsumProj_blockOp_zero
import Theorems.hex_0c.hex_ab.Thm_TensorCFC_tensorMap_right_star
attribute [local simp] HaarUnitaryCLM.traceOutLeft_toLinearMap
attribute [local simp] HaarUnitaryCLM.traceOutRight_toLinearMap
attribute [local simp] JensenOperatorInequality.blockDiagonalHom_apply
attribute [local simp] JensenOperatorInequality.blockDiagonal_one
attribute [local simp] JensenOperatorInequality.blockOp_star
attribute [local simp] JensenOperatorInequality.hsumProj_blockDiagonal_one
attribute [local simp] JensenOperatorInequality.hsumProj_blockDiagonal_zero
attribute [local simp] JensenOperatorInequality.hsumProj_blockOp_one
attribute [local simp] JensenOperatorInequality.hsumProj_blockOp_zero


set_option autoImplicit true
namespace SandwichedRenyiRelativeEntropy
open QuantumState QuantumChannel MeasureTheory TensorProduct
open GeneralizedPerspectiveFunction
open scoped ComplexOrder NNReal Topology
universe u
@[deprecated (since := "2026-09-05")]
alias tensorMap_right_star := TensorCFC.tensorMap_right_star
@[deprecated convex_Ici (since := "2026-09-05")]
lemma convex_nonneg_cone {𝒦 : Type u} [Qudit 𝒦] [Nontrivial 𝒦] :
    Convex ℝ {A : B 𝒦 | (0 : B 𝒦) ≤ A} :=
  convex_Ici (𝕜 := ℝ) (0 : B 𝒦)
@[deprecated isClosed_Ici (since := "2026-09-05")]
lemma isClosed_nonneg_cone {𝒦 : Type u} [Qudit 𝒦] [Nontrivial 𝒦] :
    IsClosed {A : B 𝒦 | (0 : B 𝒦) ≤ A} :=
  isClosed_Ici
noncomputable def isometricConjLM
    {ℋ ℋ' : Type u} [Qudit ℋ] [Qudit ℋ']
    (V : ℋ →ₗ[ℂ] ℋ') : L ℋ →ₗ[ℂ] L ℋ' where
  toFun σ := (V.comp σ).comp (LinearMap.adjoint V)
  map_add' σ τ := by
    ext x
    simp
  map_smul' c σ := by
    ext x
    simp
noncomputable def isometricConjHomLM
    {ℋ ℋ' : Type u} [Qudit ℋ] [Qudit ℋ']
    (V : ℋ →ₗ[ℂ] ℋ')
    (hV : (LinearMap.adjoint V).comp V = (1 : L ℋ)) :
    L ℋ →⋆ₙₐ[ℂ] L ℋ' where
  toFun σ := (V.comp σ).comp (LinearMap.adjoint V)
  map_add' σ τ := by
    ext x
    simp
  map_smul' c σ := by
    ext x
    simp
  map_zero' := by
    ext x
    simp
  map_mul' σ τ := by
    ext x
    change V (σ (τ ((LinearMap.adjoint V) x))) =
      V (σ ((LinearMap.adjoint V) (V (τ ((LinearMap.adjoint V) x)))))
    have h_id (y : ℋ) : (LinearMap.adjoint V) (V y) = y := by
      have hy := LinearMap.congr_fun hV y
      simpa [LinearMap.comp_apply] using hy
    rw [h_id]
  map_star' σ := by
    change (V.comp (star σ)).comp (LinearMap.adjoint V) =
      star ((V.comp σ).comp (LinearMap.adjoint V))
    rw [show (star σ : L ℋ) = LinearMap.adjoint σ from
        LinearMap.star_eq_adjoint σ,
      show (star ((V.comp σ).comp (LinearMap.adjoint V)) : L ℋ') =
        LinearMap.adjoint ((V.comp σ).comp (LinearMap.adjoint V)) from
          LinearMap.star_eq_adjoint _,
      LinearMap.adjoint_comp, LinearMap.adjoint_comp,
      LinearMap.adjoint_adjoint, ← LinearMap.comp_assoc]
end SandwichedRenyiRelativeEntropy


