-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FourB_MongeAmpereCompactChange_integrableOn_indicator_fcc359dbc895
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T04:42:02.306661+00:00
-- url     : https://prove2.me/submissions/df29b8ca-282c-4327-b951-335d8381141f

import Mathlib
import Definitions.hex_d7.hex_4f.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_Statements
import Definitions.hex_df.hex_49.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_CompactSupportStokes
import Definitions.hex_2a.hex_1f.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_PMongeAmpereCompactChange
import Theorems.hex_f0.hex_0a.Thm_P2M_GroundTheory_Heights__Heights_FourB_CompactSupportStokes_chi_contOn_1d11afa1a450
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_3b.hex_86.Thm_ReciprocityTheory_AnForm_M_locDensCont
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FourB
open MeasureTheory Filter Topology Set ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M FinHolAtlas
open scoped ContDiff
open GroundTheory.Heights₂.Heights.FourB.MongeAmpereCompactChange
variable {e : ℕ} {X : Type} [TopologicalSpace X]
namespace GroundTheory.Heights₂.Heights.FourB.MongeAmpereCompactChange
theorem _root_.solution [T2Space X] (A : FinHolAtlas e X) (χ : ChartPartition A)
    (Ψ : Fin e → LocPot X) (hΨ : ∀ i, IsPotential A (Ψ i)) (k : Fin A.n) {K : Set X}
    (hK : IsCompact K) :
    IntegrableOn (fun y => χ.χ k ((A.chart k).symm y) * K.indicator 1 ((A.chart k).symm y) *
      locDens A Ψ k y) (A.chart k).target := by
  have hS : IsCompact (tsupport (χ.χ k) ∩ K) := hK.inter_left (isClosed_tsupport _)
  have hSk : tsupport (χ.χ k) ∩ K ⊆ (A.chart k).source :=
    inter_subset_left.trans (χ.tsupport_subset k)
  have hC : IsCompact ((A.chart k) '' (tsupport (χ.χ k) ∩ K)) :=
    hS.image_of_continuousOn ((A.chart k).continuousOn.mono hSk)
  have hCt : (A.chart k) '' (tsupport (χ.χ k) ∩ K) ⊆ (A.chart k).target := by
    rintro _ ⟨x, hx, rfl⟩; exact (A.chart k).map_source (hSk hx)
  have hGc : ContinuousOn (fun y => χ.χ k ((A.chart k).symm y) * locDens A Ψ k y)
      (A.chart k).target :=
    (CompactSupportStokes.chi_contOn A χ k k).mul (locDensCont A Ψ hΨ k)
  have hM : MeasurableSet ((A.chart k).target ∩ (A.chart k).symm ⁻¹' K) := by
    have ho : IsOpen ((A.chart k).target ∩ (A.chart k).symm ⁻¹' Kᶜ) :=
      (A.chart k).isOpen_inter_preimage_symm hK.isClosed.isOpen_compl
    have : (A.chart k).target ∩ (A.chart k).symm ⁻¹' K =
        (A.chart k).target \ ((A.chart k).target ∩ (A.chart k).symm ⁻¹' Kᶜ) := by
      ext y; simp only [mem_inter_iff, mem_preimage, Set.mem_sdiff, mem_compl_iff]; tauto
    rw [this]
    exact (A.chart k).open_target.measurableSet.diff ho.measurableSet
  have h1 := ((hGc.mono hCt).integrableOn_compact (μ := volume) hC).indicator hM
  have h2 : IntegrableOn (fun y => χ.χ k ((A.chart k).symm y) * K.indicator 1 ((A.chart k).symm y) *
      locDens A Ψ k y) ((A.chart k) '' (tsupport (χ.χ k) ∩ K)) := by
    refine h1.congr_fun (fun y hy => ?_) hC.isClosed.measurableSet
    by_cases hyK : (A.chart k).symm y ∈ K
    · rw [indicator_of_mem (show y ∈ (A.chart k).target ∩ (A.chart k).symm ⁻¹' K from
        ⟨hCt hy, hyK⟩), indicator_of_mem hyK]
      simp
    · rw [indicator_of_notMem (fun h => hyK h.2), indicator_of_notMem hyK]
      simp
  refine h2.of_forall_sdiff_eq_zero (A.chart k).open_target.measurableSet ?_
  rintro y ⟨hy, hyC⟩
  by_cases hyK : (A.chart k).symm y ∈ K
  · have : (A.chart k).symm y ∉ tsupport (χ.χ k) := fun h =>
      hyC ⟨(A.chart k).symm y, ⟨h, hyK⟩, (A.chart k).right_inv hy⟩
    simp [image_eq_zero_of_notMem_tsupport this]
  · simp [indicator_of_notMem hyK]
end GroundTheory.Heights₂.Heights.FourB.MongeAmpereCompactChange
