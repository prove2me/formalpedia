-- Prove2me | solution 1 for AvramDividend.Classical.avram_a07_independent_rows_give_independent_columns
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T15:06:36.10113+00:00
-- url     : https://prove2.me/submissions/dc84f1bc-a2b2-438d-abdb-f73b2b572871

import Mathlib.Probability.Independence.InfinitePi
open MeasureTheory Measure ProbabilityTheory
noncomputable section

/-- Independent rows with independent entries give independent column vectors. -/
theorem solution
    {Ω I J E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : I → J → Ω → E) (hZ : ∀ i j, Measurable (Z i j))
    (hRows : iIndepFun (fun i ω j => Z i j ω) P)
    (hRow : ∀ i, iIndepFun (Z i) P) :
    iIndepFun (fun j ω i => Z i j ω) P := by
  have hAll := iIndepFun_uncurry' hZ hRows hRow
  have hSwap : iIndepFun (fun p : J × I => fun ω => Z p.2 p.1 ω) P :=
    hAll.precomp (Equiv.prodComm J I).injective
  let L : J → I → Measure E := fun j i => P.map (Z i j)
  let (j : J) (i : I) : IsProbabilityMeasure (L j i) :=
    isProbabilityMeasure_map (hZ i j).aemeasurable
  let F : Ω → (J × I → E) := fun ω p => Z p.2 p.1 ω
  have hF : Measurable F := measurable_pi_lambda _ fun p => hZ p.2 p.1
  have hFlat : P.map F = Measure.infinitePi (fun p : J × I => L p.1 p.2) :=
    hSwap.map_fun_eq_infinitePi_map (fun p => hZ p.2 p.1)
  let G : Ω → J → I → E := fun ω j i => Z i j ω
  have hG : Measurable G := measurable_pi_lambda _ fun j =>
    measurable_pi_lambda _ fun i => hZ i j
  have hLaw : P.map G = Measure.infinitePi (fun j => Measure.infinitePi (L j)) := by
    change P.map (MeasurableEquiv.curry J I E ∘ F) = _
    rw [← Measure.map_map (MeasurableEquiv.curry J I E).measurable hF,hFlat,
      Measure.infinitePi_map_curry L]
  have hMarg (j : J) : P.map (fun ω i => Z i j ω) = Measure.infinitePi (L j) := by
    change P.map ((fun g : J → I → E => g j) ∘ G) = _
    rw [← Measure.map_map (measurable_pi_apply j) hG,hLaw,
      Measure.infinitePi_map_eval]
  apply (iIndepFun_iff_map_fun_eq_infinitePi_map
    (fun j => measurable_pi_lambda _ fun i => hZ i j)).2
  change P.map G = _
  rw [hLaw]
  simp_rw [hMarg]
