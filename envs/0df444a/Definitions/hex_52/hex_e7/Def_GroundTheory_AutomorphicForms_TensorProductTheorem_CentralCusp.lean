-- Prove2me | Definitions.hex_52.hex_e7.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_CentralCusp
-- name    : GroundTheory_AutomorphicForms_TensorProductTheorem_CentralCusp
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T08:53:03.980476+00:00
-- url     : https://prove2.me/theorems/52e7aa24-322b-5b6b-9689-a080c4cddf4c
-- title:
--   Central Cusp
-- statement:
--   Definitions and structural lemmas for Central Cusp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TensorProductTheorem/CentralCusp.lean

import Mathlib
import Definitions.hex_ed.hex_bf.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_NonemptyAdelicDecomposition
import Definitions.hex_d1.hex_25.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsDecay
import Definitions.hex_b4.hex_b2.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsMeasure
import Theorems.hex_d5.hex_e2.Thm_GroundTheory_Automorphic_AutomorphicForm_coe_uAction
import Theorems.hex_79.hex_9c.Thm_GroundTheory_Automorphic_AutomorphicForm_isExpLieAlgebra

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GroundTheory.Automorphic
namespace AutomorphicForm
open NumberField MeasureTheory Filter Topology CuspidalSpectrum RightCosetSpace
set_option linter.unusedSectionVars false
attribute [local instance 100] LieRing.ofAssociativeRing
variable (K : Type*) [Field K] [NumberField K] (n : ℕ)
def centralCuspForms : Submodule ℂ (cuspForms K n) where
  carrier := {φ | ∀ (s : {r : ℝ // 0 < r}) (x : AdelicGLn.AdelicGL K n),
    (φ : AdelicGLn.AdelicGL K n → ℂ) (Reduction.centralSection K n s * x) =
      (φ : AdelicGLn.AdelicGL K n → ℂ) x}
  zero_mem' _ _ := rfl
  add_mem' {φ ψ} hφ hψ s x := by
    show (φ : AdelicGLn.AdelicGL K n → ℂ) _ + (ψ : AdelicGLn.AdelicGL K n → ℂ) _ =
      (φ : AdelicGLn.AdelicGL K n → ℂ) x + (ψ : AdelicGLn.AdelicGL K n → ℂ) x
    rw [hφ s x, hψ s x]
  smul_mem' c φ hφ s x := by
    show c * (φ : AdelicGLn.AdelicGL K n → ℂ) _ = c * (φ : AdelicGLn.AdelicGL K n → ℂ) x
    rw [hφ s x]
variable {K n}
theorem uActionCusp_mem_centralCuspForms (u : UEnv K n) {φ : cuspForms K n}
    (hφ : φ ∈ centralCuspForms K n) : uActionCusp K n u φ ∈ centralCuspForms K n := by
  intro s x
  rw [coe_uActionCusp, coe_uAction]
  unfold uActFun
  have e : sliceL (Reduction.centralSection K n s * x) ⟨(φ : AdelicGLn.AdelicGL K n → ℂ), φ.2.1.isSmooth.1⟩ =
      sliceL x ⟨(φ : AdelicGLn.AdelicGL K n → ℂ), φ.2.1.isSmooth.1⟩ :=
    Subtype.ext (funext fun y => by
      show (φ : AdelicGLn.AdelicGL K n → ℂ) (Reduction.centralSection K n s * x * infEmb K n y) =
        (φ : AdelicGLn.AdelicGL K n → ℂ) (x * infEmb K n y)
      rw [mul_assoc]
      exact hφ s _)
  rw [e]
theorem ρ_mem_centralCuspForms (X : (isExpLieAlgebra K n).lieSubalgebra) {φ : cuspForms K n}
    (hφ : φ ∈ centralCuspForms K n) : (gkModuleCusp K n).ρ X φ ∈ centralCuspForms K n :=
  uActionCusp_mem_centralCuspForms _ hφ
theorem σ_mem_centralCuspForms (k : archCompact K n) {φ : cuspForms K n}
    (hφ : φ ∈ centralCuspForms K n) : (gkModuleCusp K n).σ k φ ∈ centralCuspForms K n := by
  intro s x
  show (φ : AdelicGLn.AdelicGL K n → ℂ) (Reduction.centralSection K n s * x * infEmb K n k) =
    (φ : AdelicGLn.AdelicGL K n → ℂ) (x * infEmb K n k)
  rw [mul_assoc]
  exact hφ s _
theorem finRepCusp_mem_centralCuspForms (h : AdelicGLn.FiniteAdelicGL K n) {φ : cuspForms K n}
    (hφ : φ ∈ centralCuspForms K n) : finRepCusp K n h φ ∈ centralCuspForms K n := by
  intro s x
  show (φ : AdelicGLn.AdelicGL K n → ℂ) (Reduction.centralSection K n s * x * finEmb K n h) =
    (φ : AdelicGLn.AdelicGL K n → ℂ) (x * finEmb K n h)
  rw [mul_assoc]
  exact hφ s _
variable (K n) in

abbrev centralCusp : AdelicGKModule K n (centralCuspForms K n) :=
  cuspSubmodule K n (centralCuspForms K n) (fun X _ hφ => ρ_mem_centralCuspForms X hφ)
    (fun k _ hφ => σ_mem_centralCuspForms k hφ) (fun h _ hφ => finRepCusp_mem_centralCuspForms h hφ)
def toOne (g : AdelicGLn.AdelicGL K n) : Reduction.normOneGL K n :=
  ⟨g * (Reduction.centralSection K n (Reduction.detModule K n g))⁻¹,
    mul_centralSection_detModule_inv_mem g⟩
variable (μ : Measure (Reduction.normOneGL K n)) [μ.IsHaarMeasure]
local notation "Γ₁" => Reduction.rationalGLOne K n
def quotTr (φ : cuspForms K n) (g : AdelicGLn.AdelicGL K n) : RightCosetSpace Γ₁ → ℂ :=
  cuspQuot (φ := fun x => (φ : AdelicGLn.AdelicGL K n → ℂ) (x * g)) fun γ x => by
    show (φ : AdelicGLn.AdelicGL K n → ℂ) (AdelicGLn.diagonal K n γ * x * g) =
      (φ : AdelicGLn.AdelicGL K n → ℂ) (x * g)
    rw [mul_assoc]
    exact φ.2.1.isLeftInvariant γ _
def expPath (X : (isExpLieAlgebra K n).lieSubalgebra) (t : ℝ) : AdelicGLn.AdelicGL K n :=
  infEmb K n ((isExpLieAlgebra K n).expG (t • (isExpLieAlgebra K n).ofLie X))
end AutomorphicForm
end GroundTheory.Automorphic


