-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.stoppedClockBoundInformationAtStopV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T11:42:59.905349+00:00
-- url     : https://prove2.me/submissions/9f464997-8dc6-4ae2-be4a-0c3b8ede64fe

import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic.Linarith
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- For an adapted increasing right-continuous clock, its value on a finite
stopping epoch is observable in the information sigma-algebra at that epoch. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) (F : NNReal → MeasurableSpace Omega)
    (L : NNReal → Omega → NNReal) (T : Omega → WithTop NNReal)
    (hF : IsFiltration F) (hT : IsStopTime F T)
    (hA : ∀ t, @Measurable Omega NNReal (F t) inferInstance (L t))
    (hC : ∀ t (A : Set Omega), P A = 0 → @MeasurableSet Omega (F t) A)
    (hGood : ∀ᵐ w ∂P, Monotone (fun t => L t w) ∧
      ∀ t, ContinuousWithinAt (fun u => L u w) (Ici t) t)
    (K : NNReal) :
    @MeasurableSet Omega (InformationAtStop F T)
      {w | L ((T w).untopD 0) w ≤ K} := by
  classical
  apply MeasurableSpace.measurableSet_generateFrom
  intro t
  let N := {w | ¬ (Monotone (fun u => L u w) ∧
    ∀ s, ContinuousWithinAt (fun u => L u w) (Ici s) s)}
  have hN : P N = 0 := ae_iff.mp hGood
  let A := {w | L ((T w).untopD 0) w ≤ K} ∩ {w | T w ≤ (t : WithTop NNReal)}
  have hAN : P (A ∩ N) = 0 := measure_mono_null inter_subset_right hN
  let q := TopologicalSpace.denseSeq NNReal
  have hq : Dense (range q) := TopologicalSpace.denseRange_denseSeq NNReal
  let Q (k : Nat) := min (q k) t
  let V (k : Nat) (w : Omega) :=
    if T w ≤ (Q k : WithTop NNReal) then L (Q k) w else L t w
  let g (w : Omega) := ⨅ k : Nat, V k w
  let _ : MeasurableSpace Omega := F t
  have hV (k : Nat) : Measurable (V k) := by
    apply Measurable.ite
    · exact hF.1 (min_le_right _ _) _ (hT (Q k))
    · exact (hA (Q k)).mono (hF.1 (min_le_right _ _)) le_rfl
    · exact hA t
  have hg : Measurable g := Measurable.iInf hV
  let B := {w | g w ≤ K} ∩ {w | T w ≤ (t : WithTop NNReal)}
  have hB : MeasurableSet B :=
    (measurableSet_le hg measurable_const).inter (hT t)
  have heq (w : Omega) (hw : w ∉ N) : w ∈ A ↔ w ∈ B := by
    have hgood : Monotone (fun u => L u w) ∧
        ∀ s, ContinuousWithinAt (fun u => L u w) (Ici s) s := not_not.mp hw
    by_cases ht : T w ≤ (t : WithTop NNReal)
    swap
    · simp only [A, B, mem_inter_iff, mem_setOf_eq, ht, and_false]
    have hfin : T w ≠ ⊤ := fun h => (not_le_of_gt (WithTop.coe_lt_top t)) (h ▸ ht)
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hfin
    have hrt : r ≤ t := WithTop.coe_le_coe.mp (hr ▸ ht)
    have he : g w = L r w := by
      apply le_antisymm
      · by_contra! hgt
        by_cases hrt' : r = t
        · subst r
          have hv : V 0 w ≤ L t w := by
            change (if T w ≤ (Q 0 : WithTop NNReal) then L (Q 0) w else L t w) ≤ L t w
            by_cases h : T w ≤ (Q 0 : WithTop NNReal)
            · rw [if_pos h]; exact hgood.1 (min_le_right _ _)
            · rw [if_neg h]
          exact (not_lt_of_ge ((ciInf_le ⟨0, fun _ _ => zero_le⟩ 0).trans hv)) hgt
        · have hrt'' := lt_of_le_of_ne hrt hrt'
          obtain ⟨delta, hd, hdelta⟩ := Metric.continuousWithinAt_iff.mp
            (hgood.2 r) ((g w : Real) - (L r w : Real))
            (sub_pos.mpr (by exact_mod_cast hgt))
          have hmin : r < min t (r + delta.toNNReal) :=
            lt_min hrt'' (lt_add_of_pos_right r (Real.toNNReal_pos.mpr hd))
          obtain ⟨v, ⟨k, rfl⟩, hkv, hku⟩ := hq.exists_between hmin
          have hkt : q k < t := hku.trans_le (min_le_left _ _)
          have hQ : Q k = q k := min_eq_left hkt.le
          have hkd : dist (q k) r < delta := by
            rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hkv.le))]
            have hh : (q k : Real) < (r : Real) + (delta.toNNReal : Real) := by
              exact_mod_cast (hku.trans_le (min_le_right _ _))
            rw [Real.coe_toNNReal _ hd.le] at hh
            linarith
          have hclose := hdelta (show q k ∈ Ici r from hkv.le) hkd
          rw [NNReal.dist_eq, abs_lt] at hclose
          have hVk : V k w = L (q k) w := by
            simp only [V, hQ, ← hr, WithTop.coe_le_coe, hkv.le, if_true]
          have hgl : g w ≤ V k w := ciInf_le ⟨0, fun _ _ => zero_le⟩ k
          rw [hVk] at hgl
          have hgl' : (g w : Real) ≤ L (q k) w := by exact_mod_cast hgl
          linarith [hclose.2]
      · apply le_ciInf
        intro k
        change L r w ≤ (if T w ≤ (Q k : WithTop NNReal) then L (Q k) w else L t w)
        by_cases hh : T w ≤ (Q k : WithTop NNReal)
        · rw [if_pos hh]; exact hgood.1 (WithTop.coe_le_coe.mp (hr ▸ hh))
        · rw [if_neg hh]; exact hgood.1 hrt
    simp only [A, B, mem_inter_iff, mem_setOf_eq, ← hr, WithTop.untopD_coe, he]
  have hD : A = (B \ N) ∪ (A ∩ N) := by
    ext w
    by_cases hw : w ∈ N
    · simp [hw]
    · simp [hw, heq w hw]
  change MeasurableSet A
  rw [hD]
  exact (hB.diff (hC t N hN)).union (hC t (A ∩ N) hAN)
