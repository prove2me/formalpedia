-- Prove2me | solution 1 for PositivityTheory.KB.LocalOverlapAverage.SimpM.cont_iS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T00:23:51.405652+00:00
-- url     : https://prove2.me/submissions/5f8d4131-635b-40b5-a42f-e181bb17d5e9

import Mathlib
import Definitions.hex_70.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CompactLocalSets_SimpBdM
import Theorems.hex_d9.hex_cb.Thm_PositivityTheory_KB_LocalOverlapAverage_SimpM_mem_KS
import Theorems.hex_c4.hex_d6.Thm_PositivityTheory_KB_LocalOverlapAverage_SimpM_isClosed_Sx
import Theorems.hex_c3.hex_d1.Thm_PositivityTheory_KB_LocalOverlapAverage_SimpM_isCompact_Sx
import Theorems.hex_43.hex_24.Thm_PositivityTheory_KB_LocalOverlapAverage_SimpM_vol_Sx

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.LocalOverlapAverage PositivityTheory.KB.LocalOverlapAverage.SimpM
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
namespace PositivityTheory.KB.LocalOverlapAverage.SimpM
theorem _root_.solution {q : ℕ} (A : Fin (q + 1) → V →L[ℝ] V) {B : Set V} (hB : IsCompact B)
    (ω : V → V [⋀^Fin q]→L[ℝ] ℝ) (hω : ContinuousOn ω (KS A B)) :
    ContinuousOn (fun y : Fin (q + 1) → V => iS ω fun j => A j (y j)) (Set.univ.pi fun _ => B) ∧
      ∃ M : ℝ, ∀ y ∈ Set.univ.pi (fun _ : Fin (q + 1) => B), |iS ω fun j => A j (y j)| ≤ M := by
  have hKc : IsCompact (Sx q ×ˢ Set.univ.pi (fun _ : Fin (q + 1) => B)) :=
    (isCompact_Sx q).prod (isCompact_univ_pi fun _ => hB)
  have hP : Continuous (fun p : (Fin q → ℝ) × (Fin (q + 1) → V) =>
      A 0 (p.2 0) + ∑ j, p.1 j • (A j.succ (p.2 j.succ) - A 0 (p.2 0))) := by fun_prop
  have hD : Continuous (fun p : (Fin q → ℝ) × (Fin (q + 1) → V) =>
      fun j : Fin q => A j.succ (p.2 j.succ) - A 0 (p.2 0)) := by fun_prop
  have hmaps : Set.MapsTo (fun p : (Fin q → ℝ) × (Fin (q + 1) → V) =>
      A 0 (p.2 0) + ∑ j, p.1 j • (A j.succ (p.2 j.succ) - A 0 (p.2 0)))
      (Sx q ×ˢ Set.univ.pi (fun _ : Fin (q + 1) => B)) (KS A B) := by
    rintro ⟨t, y⟩ ⟨ht, hy⟩
    exact mem_KS A B ht fun j => hy j (Set.mem_univ j)
  have hg : ContinuousOn (fun p : (Fin q → ℝ) × (Fin (q + 1) → V) =>
      ω (A 0 (p.2 0) + ∑ j, p.1 j • (A j.succ (p.2 j.succ) - A 0 (p.2 0)))
        (fun j : Fin q => A j.succ (p.2 j.succ) - A 0 (p.2 0)))
      (Sx q ×ˢ Set.univ.pi (fun _ : Fin (q + 1) => B)) :=
    continuous_eval.comp_continuousOn ((hω.comp hP.continuousOn hmaps).prodMk hD.continuousOn)
  obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn hg
  have hvol : volume (Sx q) < ⊤ := vol_Sx q
  have hms : MeasurableSet (Sx q) := (isClosed_Sx q).measurableSet
  simp only [iS]
  refine ⟨?_, M * volume.real (Sx q), ?_⟩
  · refine continuousOn_of_dominated (bound := fun _ => M)
      (F := fun (y : Fin (q + 1) → V) (t : Fin q → ℝ) =>
        ω (A 0 (y 0) + ∑ j, t j • (A j.succ (y j.succ) - A 0 (y 0)))
        (fun j : Fin q => A j.succ (y j.succ) - A 0 (y 0))) ?_ ?_ ?_ ?_
    · intro y hy
      refine ContinuousOn.aestronglyMeasurable ?_ hms
      exact hg.comp (continuous_id.prodMk continuous_const).continuousOn (fun t ht => ⟨ht, hy⟩)
    · intro y hy
      refine (ae_restrict_iff' hms).2 (Filter.Eventually.of_forall fun t ht => ?_)
      exact hM (t, y) ⟨ht, hy⟩
    · exact integrableOn_const hvol.ne
    · refine (ae_restrict_iff' hms).2 (Filter.Eventually.of_forall fun t ht => ?_)
      exact hg.comp (continuous_const.prodMk continuous_id).continuousOn (fun y hy => ⟨ht, hy⟩)
  · intro y hy
    have := norm_setIntegral_le_of_norm_le_const hvol (fun t ht => hM (t, y) ⟨ht, hy⟩)
    simpa [Real.norm_eq_abs] using this
end PositivityTheory.KB.LocalOverlapAverage.SimpM
