-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.exp_kdD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T15:28:42.375944+00:00
-- url     : https://prove2.me/submissions/1e3ca296-eb84-4196-a203-2c1dbf32e5fc

import Definitions.hex_40.hex_6c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_DensOn
import Definitions.hex_8a.hex_f3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_UnGrpHaarProbExists
import Definitions.hex_bb.hex_d4.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_KFacts
import Definitions.hex_d3.hex_76.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_KDensA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory Topology
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (ε : Fin n → Bool) (v : ∀ s : Bool, Matrix (Fin (kdC ε s)) (Fin (kdC ε s)) ℂ) :
    NormedSpace.exp (kdD ε v) = kdD ε (fun s => NormedSpace.exp (v s)) := by
  let _ : ∀ s : Bool, NormedRing (Matrix (Fin (kdC ε s)) (Fin (kdC ε s)) ℂ) :=
    fun _ => Matrix.linftyOpNormedRing
  let _ : ∀ s : Bool, NormedAlgebra ℂ (Matrix (Fin (kdC ε s)) (Fin (kdC ε s)) ℂ) :=
    fun _ => Matrix.linftyOpNormedAlgebra
  let _ : NormedRing (Matrix (Fin n) (Fin n) ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ) := Matrix.linftyOpNormedAlgebra
  have hv : NormedSpace.exp v = fun s => NormedSpace.exp (v s) := by
    funext s
    exact NormedSpace.map_exp_of_mem_ball (𝕂 := ℂ)
      (Pi.evalRingHom (fun s : Bool => Matrix (Fin (kdC ε s)) (Fin (kdC ε s)) ℂ) s)
      (continuous_apply s) v
      ((NormedSpace.expSeries_radius_eq_top ℂ
        (∀ s : Bool, Matrix (Fin (kdC ε s)) (Fin (kdC ε s)) ℂ)).symm ▸ edist_lt_top _ _)
  rw [← hv]
  exact (NormedSpace.map_exp_of_mem_ball (𝕂 := ℂ) (kdD ε) (continuous_kdD ε) v
    ((NormedSpace.expSeries_radius_eq_top ℂ
      (∀ s : Bool, Matrix (Fin (kdC ε s)) (Fin (kdC ε s)) ℂ)).symm ▸ edist_lt_top _ _)).symm
end ReciprocityTheory.ChartRestriction.DS
