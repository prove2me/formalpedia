-- Prove2me | solution 1 for RefractedLevy2010.Bridges.levyNaturalFiltrationIndep
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T15:21:19.651179+00:00
-- url     : https://prove2.me/submissions/40306e28-984c-4480-9b9c-31294354a58c

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Theorems.hex_b9.hex_97.Thm_RefractedLevy2010_Bridges_levyFiniteHistoryIndep

open MeasureTheory ProbabilityTheory Set Filter RefractedLevy2010
open scoped NNReal
noncomputable section

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ) (hX : IsLevyProcess X P)
    (hm : ∀ a,Measurable (X a))
    (s t : ℝ≥0) (hst : s ≤ t) :
    Indep (MeasurableSpace.comap (increment X s t) inferInstance)
      (Filtration.natural X (fun u => (hm u).stronglyMeasurable) s) P := by
  classical
  let I := Iic s
  let Hist (A : Finset I) := ⨆ u ∈ A, MeasurableSpace.comap (X (u:ℝ≥0)) (inferInstance : MeasurableSpace ℝ)
  have hHist : Monotone Hist := fun _ _ h => biSup_mono fun _ hu => h hu
  let Fut := MeasurableSpace.comap (increment X s t) (inferInstance : MeasurableSpace ℝ)
  have hH : ∀ A, Indep (Hist A) Fut P := by
    intro A
    let k := A.card
    let o := A.orderIsoOfFin (rfl : A.card=k)
    let g (i : Fin k) : ℝ≥0 := ((o i).val:I)
    have hg : Monotone g := fun _ _ h => o.monotone h
    have hs (i : Fin k) : g i ≤ s := ((o i).val:I).2
    let r : Fin (k+1) → ℝ≥0 := Fin.snoc g s
    have hr : Monotone r := by
      intro i j
      refine Fin.lastCases ?_ (fun j => ?_) j
      · refine Fin.lastCases (fun _ => le_rfl) (fun i _ => ?_) i
        simpa only [r,Fin.snoc_last,Fin.snoc_castSucc] using hs i
      · refine Fin.lastCases (fun h => ?_) (fun i h => ?_) i
        · have h' : k ≤ j.val := h
          omega
        · simpa only [r,Fin.snoc_castSucc] using hg (Fin.castSucc_le_castSucc_iff.mp h)
    let e : Fin ((k+1)+1) → ℝ≥0 := Fin.cons 0 r
    have he : Monotone e := by
      intro i j hij
      refine Fin.cases (fun _ => bot_le) (fun i hi => ?_) i hij
      refine Fin.cases (fun h => ?_) (fun j h => ?_) j hi
      · change i.val+1 ≤ 0 at h
        omega
      · simpa only [e,Fin.cons_succ] using hr (Fin.succ_le_succ_iff.mp h)
    have hl : e (Fin.last (k+1)) = s := by
      change e (Fin.last k).succ = s
      simp [e,r]
    have hz : e 0 = 0 := by simp [e]
    have hl' : e (Fin.last (k+1)) ≤ t := hl.trans_le hst
    have H := @Bridges.levyFiniteHistoryIndep Ω mΩ P _ X hX hm (k+1) e he hz t hl'
    rw [hl] at H
    apply indep_of_indep_of_le_left H
    refine iSup₂_le fun u hu => ?_
    let j := (o.symm ⟨u,hu⟩).castSucc.succ
    have hJ : e j = (u:ℝ≥0) := by
      simp only [j,e,Fin.cons_succ,r,Fin.snoc_castSucc,g,OrderIso.apply_symm_apply]
    rw [← hJ]
    exact le_iSup (fun i => MeasurableSpace.comap (X (e i)) inferInstance) j
  have hHm (A : Finset I) : Hist A ≤ mΩ := iSup₂_le fun u _ => (hm u).comap_le
  have hF : Fut ≤ mΩ := ((hm t).sub (hm s)).comap_le
  have H := (indep_iSup_of_monotone hH hHm hF hHist).symm
  apply indep_of_indep_of_le_right H
  change (⨆ u ≤ s, MeasurableSpace.comap (X u) inferInstance) ≤ ⨆ A, Hist A
  refine iSup₂_le fun u hu => ?_
  let i : I := ⟨u,hu⟩
  exact (le_iSup₂ (f := fun w (_ : w ∈ ({i}:Finset I)) =>
    MeasurableSpace.comap (X (w:ℝ≥0)) inferInstance) i (Finset.mem_singleton_self _)).trans
    (le_iSup Hist {i})
