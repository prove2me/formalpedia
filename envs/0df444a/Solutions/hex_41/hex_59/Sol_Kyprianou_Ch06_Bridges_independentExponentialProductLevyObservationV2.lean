-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.independentExponentialProductLevyObservationV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T23:38:02.0754+00:00
-- url     : https://prove2.me/submissions/43a50be1-261a-46f5-a22a-dcfea199cc8e

import Mathlib
import Theorems.hex_69.hex_bf.Thm_AvramDividend_Classical_avram_ws01e_b_expMeasure_strict_survival_real
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- Independent exponential product observation preserves Lévy laws and atomlessness. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (hX : IsRealLevyProcess P X)
    (p : Real) (hp : 0 < p)
    (hAtom : ∀ x : Real, ∀ᵐ r ∂(volume.restrict (Ioi (0 : Real))),
      P {w | X r.toNNReal w = x} = 0) :
    let N := P.prod (expMeasure p)
    let Y : NNReal → Omega × Real → Real := fun t z => X t z.1
    let e : Omega × Real → NNReal := fun z => z.2.toNNReal
    IsRealLevyProcess N Y ∧ Measurable e ∧
    (∀ x : Real, ∀ᵐ r ∂(volume.restrict (Ioi (0 : Real))),
      N {z | Y r.toNNReal z = x} = 0) ∧
    (∀ t : NNReal, N {z | t < e z} = ENNReal.ofReal (Real.exp (-p*(t:Real)))) ∧
    (∀ (m : Nat) (times : Fin m → NNReal)
      (A : Fin m → Set Real) (B : Set NNReal),
      (∀ i, MeasurableSet (A i)) → MeasurableSet B →
      N {z | e z ∈ B ∧ (∀ i : Fin m, Y (times i) z ∈ A i)} =
        N {z | e z ∈ B} * N {z | ∀ i : Fin m, Y (times i) z ∈ A i}) := by
  classical
  let Q := expMeasure p
  letI : IsProbabilityMeasure Q := isProbabilityMeasure_expMeasure hp
  let N := P.prod Q
  let Y : NNReal → Omega × Real → Real := fun t z => X t z.1
  let e : Omega × Real → NNReal := fun z => z.2.toNNReal
  have hfst : MeasurePreserving (Prod.fst : Omega × Real → Omega) N P :=
    measurePreserving_fst
  have hset (S : Set Omega) : N (Prod.fst ⁻¹' S) = P S := by
    rw [show Prod.fst ⁻¹' S = S ×ˢ (univ : Set Real) from by ext z; simp,
      Measure.prod_prod,measure_univ,mul_one]
  have hY : IsRealLevyProcess N Y := by
    refine ⟨fun t => (hX.1 t).comp measurable_fst, ?_, ?_, ?_, ?_⟩
    · exact hfst.quasiMeasurePreserving.tendsto_ae hX.2.1
    · intro a b
      change Measure.map ((X (a+b) - X a) ∘ Prod.fst) N =
        Measure.map (X b ∘ Prod.fst) N
      rw [← Measure.map_map ((hX.1 (a+b)).sub (hX.1 a)) measurable_fst,
        ← Measure.map_map (hX.1 b) measurable_fst,hfst.map_eq]
      exact hX.2.2.1 a b
    · intro n t ht A hA
      change N (Prod.fst ⁻¹' {w | ∀ i : Fin n,
        X (t i.succ) w - X (t i.castSucc) w ∈ A i}) =
        ∏ i : Fin n, N (Prod.fst ⁻¹' {w | X (t i.succ) w - X (t i.castSucc) w ∈ A i})
      simp_rw [hset]
      exact hX.2.2.2.1 n t ht A hA
    · exact hfst.quasiMeasurePreserving.tendsto_ae hX.2.2.2.2
  refine ⟨hY,measurable_snd.real_toNNReal,?_,?_,?_⟩
  · intro x
    filter_upwards [hAtom x] with r hr
    change N (Prod.fst ⁻¹' {w | X r.toNNReal w = x}) = 0
    rw [hset,hr]
  · intro t
    have hs : {z : Omega × Real | t < e z} = (univ : Set Omega) ×ˢ Ioi (t:Real) := by
      ext z
      simp only [mem_setOf_eq,mem_prod,mem_univ,true_and,mem_Ioi,e]
      by_cases hy : 0 ≤ z.2
      · exact NNReal.coe_lt_coe.symm.trans (by rw [Real.coe_toNNReal _ hy])
      · rw [Real.toNNReal_of_nonpos (le_of_not_ge hy)]
        exact iff_of_false (not_lt_of_ge zero_le) (not_lt_of_ge (le_trans (le_of_not_ge hy) t.coe_nonneg))
    rw [hs,Measure.prod_prod,measure_univ,one_mul]
    simpa only [neg_mul] using AvramDividend.Classical.avram_ws01e_b_expMeasure_strict_survival_real p (t:Real) hp t.coe_nonneg
  · intro m times A B hA hB
    let S : Set Omega := {w | ∀ i : Fin m, X (times i) w ∈ A i}
    let R : Set Real := Real.toNNReal ⁻¹' B
    have h1 : {z : Omega × Real | e z ∈ B ∧ ∀ i : Fin m, Y (times i) z ∈ A i} = S ×ˢ R := by
      ext z; simp [S,R,e,Y,and_comm]
    have h2 : {z : Omega × Real | e z ∈ B} = (univ : Set Omega) ×ˢ R := by
      ext z; simp [R,e]
    have h3 : {z : Omega × Real | ∀ i : Fin m, Y (times i) z ∈ A i} = S ×ˢ (univ : Set Real) := by
      ext z; simp [S,Y]
    change N {z | e z ∈ B ∧ ∀ i : Fin m, Y (times i) z ∈ A i} =
      N {z | e z ∈ B} * N {z | ∀ i : Fin m, Y (times i) z ∈ A i}
    rw [h1,h2,h3]
    rw [Measure.prod_prod,Measure.prod_prod,Measure.prod_prod,measure_univ,measure_univ,one_mul,mul_one,mul_comm]
