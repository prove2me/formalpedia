-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.finiteClockAttainmentFromRegenerationV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T10:48:00.274563+00:00
-- url     : https://prove2.me/submissions/d5ace180-46f2-4c8a-9b38-9a39f57fd3d2

import Theorems.hex_5a.hex_56.Thm_Kyprianou_Ch06_Bridges_boundedMonotoneClockLateIncrementsV2
import Theorems.hex_d2.hex_d0.Thm_Kyprianou_Ch06_Bridges_regenerationTailEventNullV2
import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

/-- A nondecreasing clock reaches every finite terminal level if successive
late regeneration times have a fixed positive probability of a further
positive increment. Boundedness of the pre-regeneration clock is a stopped
event, which permits the fixed-probability argument on a finite ceiling. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (L : NNReal → Omega → NNReal) (T : Nat → Omega → WithTop NNReal)
    (q : ENNReal) (hq : q ≠ 0) (u delta : NNReal) (hd : 0 < delta)
    (hm : ∀ᵐ w ∂P, Monotone (fun t => L t w))
    (hLate : ∀ᵐ w ∂P, ∀ n : Nat, T n w ≠ ⊤ →
      (n : NNReal) ≤ (T n w).untopD 0)
    (hNoCeiling : ∀ᵐ w ∂P, (¬ ∃ t : NNReal, ∀ s, L s w ≤ L t w) →
      ∀ n, T n w ≠ ⊤)
    (hMeas : ∀ K n : Nat, NullMeasurableSet
      {w | T n w ≠ ⊤ ∧ L ((T n w).untopD 0) w ≤ K ∧
        delta ≤ L ((T n w).untopD 0 + u) w - L ((T n w).untopD 0) w} P)
    (hRegen : ∀ K n : Nat,
      P {w | T n w ≠ ⊤ ∧ L ((T n w).untopD 0) w ≤ K ∧
        delta ≤ L ((T n w).untopD 0 + u) w - L ((T n w).untopD 0) w} =
      q * P {w | T n w ≠ ⊤ ∧ L ((T n w).untopD 0) w ≤ K}) :
    ∀ᵐ w ∂P, totalLocalTimeV2 L w ≠ ⊤ →
      ∃ t : NNReal, ∀ s, L s w ≤ L t w := by
  let A (K n : Nat) : Set Omega :=
    {w | T n w ≠ ⊤ ∧ L ((T n w).untopD 0) w ≤ K}
  let B (K n : Nat) : Set Omega :=
    {w | T n w ≠ ⊤ ∧ L ((T n w).untopD 0) w ≤ K ∧
      delta ≤ L ((T n w).untopD 0 + u) w - L ((T n w).untopD 0) w}
  have hzero (K : Nat) : P (⋂ n, A K n) = 0 := by
    apply Bridges.regenerationTailEventNullV2 P (A K) (B K) q hq
    · intro n
      exact NullMeasurableSet.iUnion (fun k => hMeas K k.1)
    · exact hRegen K
    · filter_upwards [hm, hLate] with w hmw hLw
      by_cases hbd : BddAbove (range (fun t => L t w))
      · obtain ⟨N, hN⟩ := Bridges.boundedMonotoneClockLateIncrementsV2
          (fun t => L t w) hmw hbd delta hd
        refine ⟨N, fun n hn hw => ?_⟩
        have hle : (N : NNReal) ≤ (T n w).untopD 0 :=
          (show (N : NNReal) ≤ n by exact_mod_cast hn).trans (hLw n hw.1)
        exact (not_le_of_gt (hN _ _ hle)) hw.2.2
      · have hex : ∃ t : NNReal, (K : NNReal) < L t w := by
          by_contra! h
          exact hbd ⟨K, by rintro _ ⟨t, rfl⟩; exact h t⟩
        obtain ⟨t, ht⟩ := hex
        obtain ⟨N, hN⟩ := exists_nat_ge t
        refine ⟨N, fun n hn hw => ?_⟩
        have hle : t ≤ (T n w).untopD 0 :=
          hN.trans ((show (N : NNReal) ≤ n by exact_mod_cast hn).trans (hLw n hw.1))
        exact (not_le_of_gt (ht.trans_le (hmw hle))) hw.2.1
  have hnull : P (⋃ K : Nat, ⋂ n, A K n) = 0 :=
    measure_iUnion_null hzero
  have hae : ∀ᵐ w ∂P, w ∉ ⋃ K : Nat, ⋂ n, A K n := by
    rw [ae_iff]
    have hset : {w | ¬ w ∉ ⋃ K : Nat, ⋂ n, A K n} =
        (⋃ K : Nat, ⋂ n, A K n) := by
      ext w
      simp only [Set.mem_setOf_eq, not_not]
    rw [hset]
    exact hnull
  filter_upwards [hae, hNoCeiling] with w hw hnw
  intro hfin
  by_contra hnot
  obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.mp hfin
  obtain ⟨K, hK⟩ := exists_nat_ge b
  apply hw
  apply mem_iUnion.mpr
  refine ⟨K, mem_iInter.mpr ?_⟩
  intro n
  have hle : (L ((T n w).untopD 0) w : WithTop NNReal) ≤
      totalLocalTimeV2 L w := le_iSup (fun t => (L t w : WithTop NNReal)) _
  rw [← hb] at hle
  exact ⟨hnw hnot n, (WithTop.coe_le_coe.mp hle).trans hK⟩
