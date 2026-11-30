-- Prove2me | solution 1 for GlobalTheory.AbsLogNormMeas.continuous_normSec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:25:53.258216+00:00
-- url     : https://prove2.me/submissions/f0e4879f-f518-4ae1-a23e-6e21269b62cf

import Mathlib
import Definitions.hex_ba.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnalyticLogResolution
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_01.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurableAbsLogNormSection

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions GlobalTheory.LogResInt
open scoped ENNReal
open GlobalTheory GlobalTheory.AbsLogNormMeas
namespace GlobalTheory.AbsLogNormMeas
theorem _root_.solution {d : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas d X)
    (L : LocPot X) (s : X → X → ℂ) (hL : IsPotential A L) (hs : IsSection A L s) :
    Continuous (normSec L s) := by
  rw [continuous_iff_continuousAt]
  intro y0

  have hloc : ∀ y ∈ L.U y0, ContinuousAt (fun z => ‖s y0 z‖ * Real.exp (-L.φ y0 z)) y := by
    intro y hy
    obtain ⟨j, hj⟩ := A.cover y
    set c := A.chart j
    have hopen : IsOpen (c.target ∩ c.symm ⁻¹' L.U y0) :=
      c.continuousOn_symm.isOpen_inter_preimage c.open_target (L.isOpen_U y0)
    have hmem : c y ∈ c.target ∩ c.symm ⁻¹' L.U y0 := by
      refine ⟨c.map_source hj, ?_⟩
      simp only [Set.mem_preimage, c.left_inv hj]; exact hy
    have hg : ContinuousAt (fun w => ‖s y0 (c.symm w)‖ * Real.exp (-L.φ y0 (c.symm w))) (c y) := by
      have h1 : ContinuousAt (s y0 ∘ c.symm) (c y) := ((hs.1 y0 j) (c y) hmem).continuousAt
      have h2 : ContinuousAt (L.φ y0 ∘ c.symm) (c y) :=
        ((hL.1 y0 j).continuousOn).continuousAt (hopen.mem_nhds hmem)
      exact (h1.norm).mul (h2.neg.rexp)
    have hc : ContinuousAt c y := c.continuousAt hj
    have hcomp := hg.comp (f := c) (x := y) (by simpa using hc)
    refine hcomp.congr ?_
    filter_upwards [c.open_source.mem_nhds hj] with z hz
    simp [Function.comp, c.left_inv hz]
  refine (hloc y0 (L.mem_U y0)).congr ?_
  filter_upwards [(L.isOpen_U y0).mem_nhds (L.mem_U y0)] with y hy
  have := hs.2 y y0 y ⟨L.mem_U y, hy⟩
  simp only [normSec]
  exact this.symm
end GlobalTheory.AbsLogNormMeas
