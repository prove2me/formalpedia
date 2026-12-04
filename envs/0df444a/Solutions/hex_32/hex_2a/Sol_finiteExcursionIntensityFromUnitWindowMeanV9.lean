-- Prove2me | solution 1 for finiteExcursionIntensityFromUnitWindowMeanV9
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T10:43:06.694865+00:00
-- url     : https://prove2.me/submissions/18158524-d77c-4c49-ac17-89f50bf00ae8

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
open MeasureTheory Set Filter Function
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (Q : Measure Ω) (config : Ω → Measure (NNReal × E)) (hConfig : Measurable config)
    (ζ : E → WithTop NNReal) (hζ : Measurable ζ)
    (hBad : ∀ᵐ w ∂Q, config w (Ioc 0 1 ×ˢ {a | ζ a = ⊤ ∨ ζ a = 0}) = 0)
    (hMean : ∀ n : Nat, (∫⁻ w, config w
      (Ioc 0 1 ×ˢ {a | ((1/((n:NNReal)+1) : NNReal) : WithTop NNReal) ≤ ζ a ∧ ζ a ≠ ⊤}) ∂Q) ≠ ⊤) :
    ∃ ν : Measure E, SigmaFinite ν ∧ ν {a | ζ a = ⊤ ∨ ζ a = 0} = 0 ∧
      ∀ B : Set E, MeasurableSet B →
        ν B = (∫⁻ w, config w (Ioc 0 1 ×ˢ B) ∂Q) := by
  let U : Set (NNReal × E) := Ioc 0 1 ×ˢ (Set.univ : Set E)
  let kernel (w : Ω) := ((config w).restrict U).map Prod.snd
  let ν := Q.bind kernel
  have hEval (w : Ω) (B : Set E) (hB : MeasurableSet B) :
      kernel w B = config w (Ioc 0 1 ×ˢ B) := by
    rw [show kernel w B = (((config w).restrict U).map Prod.snd) B from rfl,
      Measure.map_apply measurable_snd hB,Measure.restrict_apply (measurable_snd hB)]
    congr 1
    ext a
    simp [U,and_comm]
  have hK : Measurable kernel := by
    apply Measure.measurable_of_measurable_coe
    intro B hB
    simpa only [Function.comp_def,hEval _ _ hB] using
      (Measure.measurable_coe (measurableSet_Ioc.prod hB)).comp hConfig
  have hν (B : Set E) (hB : MeasurableSet B) : ν B = (∫⁻ w, config w (Ioc 0 1 ×ˢ B) ∂Q) := by
    rw [show ν = Q.bind kernel from rfl,Measure.bind_apply hB hK.aemeasurable]
    simp_rw [hEval _ _ hB]
  let Bad : Set E := {a | ζ a = ⊤ ∨ ζ a = 0}
  have hBadm : MeasurableSet Bad :=
    (measurableSet_eq_fun hζ measurable_const).union (measurableSet_eq_fun hζ measurable_const)
  have hZero : ν Bad = 0 := by
    rw [hν Bad hBadm, lintegral_congr_ae hBad,lintegral_zero]
  let D (n : Nat) : Set E :=
    {a | ((1/((n:NNReal)+1) : NNReal) : WithTop NNReal) ≤ ζ a ∧ ζ a ≠ ⊤}
  have hD (n : Nat) : MeasurableSet (D n) :=
    (measurableSet_le measurable_const hζ).inter (measurableSet_eq_fun hζ measurable_const).compl
  let S : Set (Set E) := Set.range D ∪ {Bad}
  have hCover : ⋃₀ S = Set.univ := by
    ext b
    simp only [Set.mem_univ,iff_true]
    by_cases hb : b ∈ Bad
    · exact Set.mem_sUnion.mpr ⟨Bad,Or.inr rfl,hb⟩
    · have hT : ζ b ≠ ⊤ := fun h => hb (Or.inl h)
      obtain ⟨v,hv⟩ := WithTop.ne_top_iff_exists.mp hT
      have hvp : 0 < v := by
        apply pos_of_ne_zero
        intro h
        apply hb
        exact Or.inr (by simpa only [h,WithTop.coe_zero] using hv.symm)
      obtain ⟨n,hn⟩ := exists_nat_gt (1/v : NNReal)
      have ht : 1/((n:NNReal)+1) ≤ v := by
        have hb' : (1/v : NNReal) ≤ (n:NNReal)+1 := hn.le.trans le_self_add
        have hc := (div_le_iff₀ hvp).mp hb'
        exact (div_le_iff₀ (show 0 < (n:NNReal)+1 by positivity)).2 (by simpa only [mul_comm] using hc)
      exact Set.mem_sUnion.mpr ⟨D n,Or.inl ⟨n,rfl⟩,
        ⟨(WithTop.coe_le_coe.mpr ht).trans_eq hv,hT⟩⟩
  have hSF : SigmaFinite ν := by
    apply Measure.sigmaFinite_of_countable ((Set.countable_range D).union (Set.countable_singleton Bad)) _ hCover
    rintro T (⟨n,rfl⟩|h)
    · exact lt_top_iff_ne_top.mpr ((hν (D n) (hD n)).trans_ne (hMean n))
    · change T = Bad at h
      rw [h,hZero]
      exact ENNReal.zero_lt_top
  exact ⟨ν,hSF,hZero,hν⟩
