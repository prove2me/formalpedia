-- Prove2me | solution 1 for OAI.KervaireUnitaryHomotopy.fderiv_horizontal_congr
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-18T19:44:31.544483+00:00
-- url     : https://prove2.me/submissions/33937d96-f6e9-45cf-83da-bf5b16db5e44

import Mathlib
import Definitions.hex_99.hex_e0.Def_Kervaire
import Definitions.hex_0f.hex_79.Def_OAI_GroupTheory_Kervaire_Reductions
import Definitions.hex_ba.hex_3e.Def_OAI_GroupTheory_Kervaire_PermutationCycles
import Definitions.hex_f1.hex_d5.Def_OAI_GroupTheory_Kervaire_Components
import Definitions.hex_ae.hex_92.Def_OAI_GroupTheory_Kervaire_Suppression
import Definitions.hex_9c.hex_f3.Def_OAI_GroupTheory_Kervaire_ComponentFibers
import Definitions.hex_37.hex_a0.Def_OAI_GroupTheory_Kervaire_StrongLimits
import Definitions.hex_a0.hex_98.Def_OAI_GroupTheory_Kervaire_SpectralMeasures
import Definitions.hex_ea.hex_34.Def_OAI_GroupTheory_Kervaire_SpectralLogarithm
import Definitions.hex_40.hex_aa.Def_OAI_GroupTheory_Kervaire_ScalarPhase
import Definitions.hex_83.hex_eb.Def_OAI_GroupTheory_Kervaire_TraceCalculus
import Definitions.hex_a5.hex_bd.Def_OAI_GroupTheory_Kervaire_SpectralApproximation
import Definitions.hex_e8.hex_5f.Def_OAI_GroupTheory_Kervaire_PhaseSubadditivity
import Definitions.hex_f8.hex_a0.Def_OAI_GroupTheory_Kervaire_PhaseNaturality
import Definitions.hex_3f.hex_e9.Def_OAI_GroupTheory_Kervaire_PhaseGrids
import Definitions.hex_89.hex_08.Def_OAI_GroupTheory_Kervaire_RegularOperators
import Definitions.hex_91.hex_da.Def_OAI_GroupTheory_Kervaire_MatrixTrace
import Definitions.hex_7b.hex_3a.Def_OAI_GroupTheory_Kervaire_MatrixShifts
import Definitions.hex_c0.hex_74.Def_OAI_GroupTheory_Kervaire_WeightedCycles
import Definitions.hex_51.hex_e5.Def_OAI_GroupTheory_Kervaire_PhaseFaithfulness
import Definitions.hex_16.hex_e5.Def_OAI_GroupTheory_Kervaire_PhaseDimension
import Definitions.hex_2e.hex_80.Def_OAI_GroupTheory_Kervaire_MixingOperators
import Definitions.hex_2b.hex_d8.Def_OAI_GroupTheory_Kervaire_HaarCurrents
import Definitions.hex_1a.hex_d8.Def_OAI_GroupTheory_Kervaire_CurrentPullback
import Definitions.hex_9d.hex_75.Def_OAI_GroupTheory_Kervaire_IncidenceSpaces
import Definitions.hex_d1.hex_23.Def_OAI_GroupTheory_Kervaire_IncidenceTangent
import Definitions.hex_c5.hex_1a.Def_OAI_GroupTheory_Kervaire_UnitaryHomotopy

open OAI OAI.KervaireUnitaryHomotopy
open Filter
open scoped Topology
open scoped CompactlySupported ComplexOrder
open MeasureTheory Filter
open scoped Topology
open Filter
open scoped Topology
open scoped ComplexOrder
open scoped lp ComplexConjugate
open scoped ComplexOrder
open MeasureTheory Measure Set Filter
open scoped Topology
open MeasureTheory ContinuousAlternatingMap Set VectorField
open scoped Topology ContDiff
open ContinuousAlternatingMap
open scoped ContDiff
open MeasureTheory NormedSpace
open scoped ContDiff
open Module Set ContinuousAlternatingMap
open Matrix Module
open scoped ContDiff Matrix.Norms.L2Operator
open scoped ComplexOrder
open scoped ContDiff
attribute [local instance] OAI.KervaireUnitaryHomotopy.instNormedAlgebraRat_oAI
variable (B C : Type*) [CStarAlgebra B] [CStarAlgebra C]
variable {B C}
variable {E D : Type*} [NormedRing E] [NormedAlgebra ℝ E] [CompleteSpace E]
  [StarRing E] [ContinuousStar E] [StarModule ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D]


theorem solution {f g : ℝ × E → D}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (t s : ℝ)
    (heq : ∀ x : unitary E, f (t,(x : E)) = g (s,(x : E)))
    (x : unitary E) (a : skewAdjoint.submodule ℝ E) :
    fderiv ℝ f (t,(x : E)) (0,(x : E)*(a : E)) =
      fderiv ℝ g (s,(x : E)) (0,(x : E)*(a : E)) := by
  let c : ℝ → E := fun τ => (x : E) * NormedSpace.exp (τ • (a : E))
  have hska : (a : E) ∈ skewAdjoint E := a.2
  have hc : ∀ τ, c τ ∈ unitary E := fun τ =>
    mul_mem x.2 (NormedSpace.exp_mem_unitary_of_mem_skewAdjoint (skewAdjoint.smul_mem τ hska))
  have hc0 : c 0 = (x : E) := by simp [c]
  have hcd : HasDerivAt c ((x : E) * (a : E)) 0 := by
    have := (hasDerivAt_exp_smul_const (𝕂 := ℝ) (a : E) 0).const_mul (x : E)
    simpa using this
  have hfun : (fun τ => f (t, c τ)) = fun τ => g (s, c τ) := by
    funext τ; exact heq ⟨c τ, hc τ⟩
  have h1 : HasDerivAt (fun τ => f (t, c τ)) (fderiv ℝ f (t, (x : E)) (0, (x : E) * (a : E))) 0 := by
    have hγ : HasDerivAt (fun τ => (t, c τ)) ((0 : ℝ), (x : E) * (a : E)) 0 :=
      (hasDerivAt_const 0 t).prodMk hcd
    have hfd := (hf.differentiable (by simp)).differentiableAt (x := (t, (x : E))) |>.hasFDerivAt
    exact hfd.comp_hasDerivAt_of_eq (x := (0 : ℝ)) hγ (by simp [hc0])
  have h2 : HasDerivAt (fun τ => g (s, c τ)) (fderiv ℝ g (s, (x : E)) (0, (x : E) * (a : E))) 0 := by
    have hγ : HasDerivAt (fun τ => (s, c τ)) ((0 : ℝ), (x : E) * (a : E)) 0 :=
      (hasDerivAt_const 0 s).prodMk hcd
    have hgd := (hg.differentiable (by simp)).differentiableAt (x := (s, (x : E))) |>.hasFDerivAt
    exact hgd.comp_hasDerivAt_of_eq (x := (0 : ℝ)) hγ (by simp [hc0])
  rw [hfun] at h1
  exact h1.unique h2

