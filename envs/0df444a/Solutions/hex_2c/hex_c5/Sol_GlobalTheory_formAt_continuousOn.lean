-- Prove2me | solution 1 for GlobalTheory.formAt_continuousOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:32:06.142552+00:00
-- url     : https://prove2.me/submissions/82b7f54d-7f6b-45dd-b79f-51e0e95c8718

import Mathlib
import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_3f.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormAtContinuous
import Theorems.hex_8f.hex_0e.Thm_GlobalTheory_isPotential_contDiffAt_compatChart_base
import Theorems.hex_09.hex_37.Thm_GlobalTheory_levi_base_eq_compatChart
import Theorems.hex_90.hex_38.Thm_ReciprocityTheory_AnForm_continuousOn_levi


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms MeasureTheory
open scoped ContDiff Topology
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {e : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas e X)
    (P : LocPot X) (ψ : OpenPartialHomeomorph X (Fin e → ℂ)) (hP : IsPotential A P)
    (hψ : IsCompatChart A ψ) :
    ContinuousOn (fun p : (Fin e → ℂ) × (Fin e → ℂ) => formAt ψ P p.1 p.2)
      (ψ.target ×ˢ Set.univ) := by
  rintro ⟨z0, w0⟩ ⟨hz0, -⟩
  set x0 := ψ.symm z0
  set V := ψ.target ∩ ψ.symm ⁻¹' P.U x0 with hV
  have hVo : IsOpen V := ψ.isOpen_inter_preimage_symm (P.isOpen_U x0)
  have hz0V : z0 ∈ V := ⟨hz0, P.mem_U x0⟩
  have hsm : ContDiffOn ℝ 2 (P.φ x0 ∘ ψ.symm) V := fun z hz =>
    ((isPotential_contDiffAt_compatChart_base A P hP ψ hψ x0 z hz.1 hz.2).of_le
      (WithTop.coe_le_coe.mpr le_top)).contDiffWithinAt
  have hg : ContinuousOn (fun p : (Fin e → ℂ) × (Fin e → ℂ) =>
      2 / Real.pi * levi (P.φ x0 ∘ ψ.symm) p.1 p.2) (V ×ˢ Set.univ) :=
    (continuousOn_levi hVo hsm).const_smul (2 / Real.pi) |>.congr (fun p _ => by simp [smul_eq_mul])
  have hN : V ×ˢ (Set.univ : Set (Fin e → ℂ)) ∈ 𝓝 (z0, w0) :=
    (hVo.prod isOpen_univ).mem_nhds ⟨hz0V, Set.mem_univ _⟩
  have hgA := hg.continuousAt hN
  refine (hgA.congr ?_).continuousWithinAt
  filter_upwards [hN] with p hp
  simp only [formAt]
  rw [levi_base_eq_compatChart A P hP ψ hψ x0 p.1 hp.1.1 hp.1.2 p.2]
end GlobalTheory
