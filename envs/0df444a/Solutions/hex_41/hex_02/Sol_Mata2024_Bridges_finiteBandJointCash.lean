-- Prove2me | solution 1 for Mata2024.Bridges.finiteBandJointCash
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:52:11.908154+00:00
-- url     : https://prove2.me/submissions/370e33ce-6423-4018-888e-28fec7495120

import Theorems.hex_d0.hex_8d.Thm_Mata2024_Bridges_canonicalLegJointCash
import Definitions.hex_8f.hex_ef.Def_Kyprianou_Ch08_StorageSkorokhodCore
import Definitions.hex_a4.hex_a3.Def_LeanLevy_Processes_Cadlag
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (X : ℝ≥0 → Ω → ℝ)
    (hX : ∀ t, Measurable (X t)) (hC : ∀ ω, IsCadlag (fun t => X t ω))
    (z : Ω → ℝ) (hz : Measurable z) (b : Ω → ℝ) (hb : Measurable b)
    (hf : (range b).Finite) :
    let y (ω : Ω) (s : ℝ) := if s < 0 then 0 else z ω + X s.toNNReal ω
    let V (t : ℝ≥0) (ω : Ω) := variationOnFromTo (fun s => X s ω) univ 0 t
    let L (p : ℝ≥0×Ω) := if 0 < b p.2 then Lst (y p.2) (b p.2) (p.1 : ℝ) else
      (V p.1 p.2+X p.1 p.2)/2+max (z p.2) 0
    let R (p : ℝ≥0×Ω) := if 0 < b p.2 then Rst (y p.2) (b p.2) (p.1 : ℝ) else
      (V p.1 p.2-X p.1 p.2)/2+max (-z p.2) 0
    Measurable L ∧ Measurable R := by
  classical
  dsimp only
  let T := ℝ≥0×Ω
  let y (ω : Ω) (s : ℝ) := if s < 0 then 0 else z ω + X s.toNNReal ω
  let V (t : ℝ≥0) (ω : Ω) := variationOnFromTo (fun s => X s ω) univ 0 t
  let L (a : ℝ) (p : T) := if 0 < a then Lst (y p.2) a (p.1 : ℝ) else
    (V p.1 p.2+X p.1 p.2)/2+max (z p.2) 0
  let R (a : ℝ) (p : T) := if 0 < a then Rst (y p.2) a (p.1 : ℝ) else
    (V p.1 p.2-X p.1 p.2)/2+max (-z p.2) 0
  have he (g : ℝ → T → ℝ) (hg : ∀ a, Measurable (g a)) :
      Measurable (fun p : T => g (b p.2) p) := by
    let s := hf.toFinset
    let A (a : ℝ) := {p : T | b p.2 = a}
    have hA (a : ℝ) : MeasurableSet (A a) :=
      measurableSet_eq_fun (hb.comp measurable_snd) measurable_const
    have hE : (fun p : T => g (b p.2) p) =
        fun p : T => ∑ a ∈ s,(A a).indicator (g a) p := by
      funext p
      rw [Finset.sum_eq_single (b p.2)]
      · exact (Set.indicator_of_mem (show p ∈ A (b p.2) from rfl) _).symm
      · intro a _ ha
        exact Set.indicator_of_notMem (show p ∉ A a from Ne.symm ha) _
      · intro h
        exact (h (hf.mem_toFinset.mpr (mem_range_self p.2))).elim
    rw [hE]
    exact Finset.measurable_sum _ (fun a _ => (hg a).indicator (hA a))
  have hM (a : ℝ) : Measurable (L a) ∧ Measurable (R a) :=
    Mata2024.Bridges.canonicalLegJointCash X hX hC z hz a
  exact ⟨he L (fun a => (hM a).1),he R (fun a => (hM a).2)⟩
