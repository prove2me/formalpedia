-- Prove2me | solution 1 for Kyprianou.Ch03.supInfDuality_pairLawOfVectorLaw
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-13T01:14:45.92752+00:00
-- url     : https://prove2.me/submissions/5a975fad-74fb-4fc4-b503-47a05b8727ad

import Mathlib
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem w14_Kyprianou_Ch03_supInfDuality_pairLawOfVectorLaw_sub
    {ι : Type} [Finite ι] [Nonempty ι] (g : ι → ℝ) (c : ℝ) :
    sSup (Set.range (fun i => g i - c)) = sSup (Set.range g) - c := by
  have h : Set.range (fun i => g i - c) = (fun x => x - c) '' Set.range g := by
    rw [← Set.range_comp]; rfl
  rw [h]
  have hm : Monotone (fun x : ℝ => x - c) := fun a b hab => sub_le_sub_right hab c
  exact (hm.map_csSup_of_continuousAt (by fun_prop) (Set.range_nonempty g)
    (Set.finite_range g).bddAbove).symm

theorem w14_Kyprianou_Ch03_supInfDuality_pairLawOfVectorLaw_neg
    {ι : Type} (g : ι → ℝ) :
    sSup (Set.range (fun i => - g i)) = - sInf (Set.range g) := by
  rw [Real.sInf_def, neg_neg]
  congr 1
  ext x
  simp only [Set.mem_range, Set.mem_neg]
  constructor
  · rintro ⟨i, rfl⟩; exact ⟨i, by simp⟩
  · rintro ⟨i, hi⟩; exact ⟨i, by rw [hi]; simp⟩

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → ℝ) (hX : IsLevyProcess X P)
    (t : NNReal) (m : ℕ) (q : Fin (m + 1) → NNReal)
    (hend : q (Fin.last m) = t)
    (href : Set.range (fun i => t - q i) = Set.range q)
    (hLaw : P.map (fun ω : Omega => fun i => X (t - q i) ω - X t ω) =
      P.map (fun ω : Omega => fun i => -X (q i) ω)) :
    P.map (fun ω : Omega =>
      let a := sSup (Set.range (fun i => X (q i) ω))
      (a, a - X t ω)) =
    P.map (fun ω : Omega =>
      let b := sInf (Set.range (fun i => X (q i) ω))
      (X t ω - b, -b)) := by
  have hXm : ∀ s, AEMeasurable (X s) P := by
    intro s
    have h := (hX.stationary_increments 0 s).aemeasurable_snd
    have e : increment X 0 s = X s := by
      funext ω
      simp [increment, congrFun hX.start_zero ω]
    rwa [e] at h
  set G : (Fin (m + 1) → ℝ) → ℝ × ℝ :=
    fun y => (sSup (Set.range y) - y (Fin.last m), sSup (Set.range y)) with hG
  have hGm : Measurable G := by
    have hs : Measurable (fun y : Fin (m + 1) → ℝ => sSup (Set.range y)) := by
      have : (fun y : Fin (m + 1) → ℝ => sSup (Set.range y)) = fun y => ⨆ i, y i := rfl
      rw [this]
      exact Measurable.iSup fun i => measurable_pi_apply i
    exact (hs.sub (measurable_pi_apply _)).prodMk hs
  have hZ : AEMeasurable (fun ω : Omega => fun i => X (t - q i) ω - X t ω) P :=
    aemeasurable_pi_lambda _ fun i => (hXm _).sub (hXm _)
  have hW : AEMeasurable (fun ω : Omega => fun i => -X (q i) ω) P :=
    aemeasurable_pi_lambda _ fun i => (hXm _).neg
  have h1 := AEMeasurable.map_map_of_aemeasurable hGm.aemeasurable hZ
  have h2 := AEMeasurable.map_map_of_aemeasurable hGm.aemeasurable hW
  rw [hLaw, h2] at h1
  convert h1.symm using 2
  · funext ω
    have hr : Set.range (fun i => X (t - q i) ω) = Set.range (fun i => X (q i) ω) := by
      have a1 : Set.range (fun i => X (t - q i) ω) = (fun s => X s ω) '' Set.range (fun i => t - q i) := by
        rw [← Set.range_comp]; rfl
      have a2 : Set.range (fun i => X (q i) ω) = (fun s => X s ω) '' Set.range q := by
        rw [← Set.range_comp]; rfl
      rw [a1, a2, href]
    have h0 : X 0 ω = 0 := congrFun hX.start_zero ω
    simp only [Function.comp, hG, hend, tsub_self, h0,
      w14_Kyprianou_Ch03_supInfDuality_pairLawOfVectorLaw_sub (fun i => X (t - q i) ω) (X t ω), hr]
    ext <;> simp
  · funext ω
    simp only [Function.comp, hG, hend,
      w14_Kyprianou_Ch03_supInfDuality_pairLawOfVectorLaw_neg (fun i => X (q i) ω)]
    ext <;> simp <;> ring
