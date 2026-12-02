-- Prove2me | Definitions.hex_d0.hex_9d.Def_MathLeanVanishingHorizonBoundaryReg_Internal_Foundation_DomainGeometry
-- name    : MathLeanVanishingHorizonBoundaryReg_Internal_Foundation_DomainGeometry
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T16:20:18.011308+00:00
-- url     : https://prove2.me/theorems/d09d085a-9c00-5399-a0e2-9b482be5da86
-- title:
--   Domain Geometry
-- statement:
--   Definitions and structural lemmas for Domain Geometry, from Philipp Svinger (philipp-svinger/Math_Lean_Palomar_Vanishing-Horizon-Boundary-Reg; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Boundary regularity for nonlocal operators with vanishing horizon development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/philipp-svinger/Math_Lean_Palomar_Vanishing-Horizon-Boundary-Reg/blob/b90e5cc8ac0d36dfedd84cbfe517acc58cbc1a4a/MathLeanVanishingHorizonBoundaryReg/Internal/Foundation/DomainGeometry.lean

import Definitions.hex_59.hex_f9.Def_MathLeanVanishingHorizonBoundaryReg_Interface_Definitions
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Ring
set_option autoImplicit true
open Metric MeasureTheory Set Topology
open scoped InnerProductSpace
namespace MathLeanVanishingHorizonBoundaryReg.Internal
noncomputable def domainBoundaryDistance {d : ℕ} (Ω : Set (Ambient d))
    (x : Ambient d) : ℝ :=
  infDist x Ωᶜ
noncomputable def positiveNormalPart {d : ℕ} (n x : Ambient d) : ℝ :=
  max 0 ⟪x, n⟫_ℝ
@[simp]
lemma domainBoundaryDistance_problem {d : ℕ} {params : OperatorParameters d}
    (problem : BoundaryProblem params) (x : Ambient d) :
    domainBoundaryDistance problem.domain x = boundaryDistance problem x :=
  rfl
def IsBoundaryTangentNormal {d : ℕ} {params : OperatorParameters d}
    (problem : BoundaryProblem params) (z n : Ambient d) : Prop :=
  z ∈ frontier problem.domain ∧ ‖n‖ = 1 ∧
    ball (z + problem.ballRadius • n) problem.ballRadius ⊆ problem.domain ∧
    ball (z - problem.ballRadius • n) problem.ballRadius ⊆ problem.domainᶜ
noncomputable def lineLinearIsometryEquiv {d : ℕ} (n : Ambient d) (hn : ‖n‖ = 1) :
    ℝ ≃ₗᵢ[ℝ] (ℝ ∙ n) where
  toFun t := ⟨t • n, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self n)⟩
  invFun x := inner ℝ (x : Ambient d) n
  left_inv t := by simp [real_inner_smul_left, hn]
  right_inv x := by
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp x.property
    apply Subtype.ext
    change inner ℝ (x : Ambient d) n • n = (x : Ambient d)
    rw [← ht]
    simp [real_inner_smul_left, hn]
  map_add' x y := by ext; simp [add_smul]
  map_smul' c x := by ext; simp [mul_smul]
  norm_map' t := by simp [norm_smul, Real.norm_eq_abs, hn]
noncomputable def normalCoordinatesL2 {d : ℕ} (n : Ambient d) (hn : ‖n‖ = 1) :
    WithLp 2 (((ℝ ∙ n).orthogonal) × ℝ) ≃ₗᵢ[ℝ] Ambient d :=
  (LinearIsometryEquiv.withLpProdComm 2 ℝ ((ℝ ∙ n).orthogonal) ℝ).trans <|
    (LinearIsometryEquiv.withLpProdCongr 2 (lineLinearIsometryEquiv n hn)
      (LinearIsometryEquiv.refl ℝ ((ℝ ∙ n).orthogonal))).trans <|
        (ℝ ∙ n).orthogonalDecomposition.symm
noncomputable def normalCoordinates {d : ℕ} (n : Ambient d) (hn : ‖n‖ = 1) :
    ((ℝ ∙ n).orthogonal) × ℝ → Ambient d :=
  fun x ↦ normalCoordinatesL2 n hn (WithLp.toLp 2 x)
end MathLeanVanishingHorizonBoundaryReg.Internal


