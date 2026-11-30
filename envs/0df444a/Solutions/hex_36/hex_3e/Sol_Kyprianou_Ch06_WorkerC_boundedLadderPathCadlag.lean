-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.boundedLadderPathCadlag
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T19:03:08.720168+00:00
-- url     : https://prove2.me/submissions/bdba26a2-1a59-4c39-98ce-2d8349ab24fc

import Theorems.hex_26.hex_04.Thm_Kyprianou_Ch06_WorkerC_inverseClockSurvivalAndMonotonicity
import Theorems.hex_f0.hex_c2.Thm_AvramDividend_Classical_runningSup_right_continuous_of_right_continuous
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Mathlib.Topology.Order.LeftRightLim
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

/-- Clamp the finite inverse ladder path at any surviving deterministic
horizon. The resulting path is genuinely monotone and cadlag. -/
theorem solution {Omega : Type} (X : NNReal → Omega → Real)
    (L : NNReal → Omega → NNReal) (w : Omega) (H : NNReal)
    (hfin : inverseLocalTime L H w ≠ ⊤)
    (hpath : ∀ t : NNReal, ContinuousWithinAt (fun u => X u w) (Ici t) t ∧
      (t = 0 ∨ ∃ x : Real, Tendsto (fun u => X u w) (nhdsWithin t (Iio t)) (nhds x))) :
    let Y : NNReal → NNReal × NNReal := fun s =>
      let u := (inverseLocalTime L (min s H) w).untopD 0
      (u,(runningMaximum X u w).toNNReal)
    Monotone (fun s => (Y s).1) ∧ Monotone (fun s => (Y s).2) ∧
      ∀ t : NNReal, ContinuousWithinAt Y (Ici t) t ∧
        (t = 0 ∨ ∃ x : NNReal × NNReal, Tendsto Y (nhdsWithin t (Iio t)) (nhds x)) := by
  dsimp only
  let T : NNReal → NNReal := fun s => (inverseLocalTime L (min s H) w).untopD 0
  let M : NNReal → Real := fun t => runningMaximum X t w
  have hf (s : NNReal) : inverseLocalTime L (min s H) w ≠ ⊤ := by
    intro h
    apply hfin
    exact top_unique (h ▸ (Kyprianou.Ch06.WorkerC.inverseClockSurvivalAndMonotonicity L w).1 (min_le_right s H))
  have hTcoe (s : NNReal) : (T s : WithTop NNReal) = inverseLocalTime L (min s H) w := by
    dsimp [T]
    cases h : inverseLocalTime L (min s H) w using WithTop.recTopCoe with
    | top => exact (hf s h).elim
    | coe u => rfl
  have hTmono : Monotone T := by
    intro s t hst
    have h := (Kyprianou.Ch06.WorkerC.inverseClockSurvivalAndMonotonicity L w).1 (min_le_min_right H hst)
    change inverseLocalTime L (min s H) w ≤ inverseLocalTime L (min t H) w at h
    rw [← hTcoe s,← hTcoe t] at h
    exact WithTop.coe_le_coe.mp h
  have hTcontinuous (s : NNReal) : ContinuousWithinAt T (Ici s) s := by
    change Tendsto T (nhdsWithin s (Ici s)) (nhds (T s))
    apply tendsto_order.2
    constructor
    · intro a ha
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact ha.trans_le (hTmono hu)
    · intro b hb
      by_cases hs : H ≤ s
      · filter_upwards [self_mem_nhdsWithin] with u hu
        have he : T u = T s := by simp [T,min_eq_right hs,min_eq_right (hs.trans hu)]
        exact he ▸ hb
      · have hs' : s < H := lt_of_not_ge hs
        have hlt : inverseLocalTime L (min s H) w < (b : WithTop NNReal) := by
          rw [← hTcoe]
          exact_mod_cast hb
        have hex : ∃ v : NNReal, v < b ∧ s < L v w := by
          by_contra hn
          apply (not_le_of_gt hlt)
          unfold inverseLocalTime
          apply le_sInf
          rintro _ ⟨v,hv,rfl⟩
          change (b : WithTop NNReal) ≤ (v : WithTop NNReal)
          exact WithTop.coe_le_coe.mpr (le_of_not_gt (fun h =>
            hn ⟨v,h,by simpa [min_eq_left hs'.le] using hv⟩))
        obtain ⟨v,hv,hLv⟩ := hex
        have he : Iio (L v w) ∈ nhdsWithin s (Ici s) :=
          mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hLv)
        filter_upwards [he] with u hu
        have hle : inverseLocalTime L (min u H) w ≤ (v : WithTop NNReal) :=
          sInf_le ⟨v,(min_le_left u H).trans_lt hu,rfl⟩
        rw [← hTcoe] at hle
        exact (WithTop.coe_le_coe.mp hle).trans_lt hv
  have hb (t : NNReal) : BddAbove ((fun u => X u w) '' Icc 0 t) := by
    have h := AvramDividend.Classical.one_sided_limits_bddAbove_Icc
      (fun u => X u w) (fun u => (hpath u).1) (fun u => by
        rcases (hpath u).2 with h | h
        · subst u
          exact ⟨X 0 w,by simp⟩
        · exact h) t
    obtain ⟨b,hb⟩ := h
    exact ⟨b,fun y ⟨v,hv,hy⟩ => hy ▸ hb ⟨⟨v,hv⟩,rfl⟩⟩
  have hMmono : Monotone M := by
    intro s t hst
    change sSup ((fun u => X u w) '' Icc 0 s) ≤ sSup ((fun u => X u w) '' Icc 0 t)
    apply csSup_le
    · exact ⟨X 0 w,0,⟨le_rfl,zero_le⟩,rfl⟩
    · rintro _ ⟨u,hu,rfl⟩
      exact le_csSup (hb t) ⟨u,⟨hu.1,hu.2.trans hst⟩,rfl⟩
  have hMdom (t : NNReal) : X t w ≤ M t :=
    le_csSup (hb t) ⟨t,⟨zero_le,le_rfl⟩,rfl⟩
  have hMrepr (t : NNReal) : M t = ⨆ u : Icc (0 : NNReal) t, X u.1 w := by
    unfold M runningMaximum
    rw [Set.image_eq_range]
    rfl
  have hMrc := AvramDividend.Classical.runningSup_right_continuous_of_right_continuous
    (fun t => X t w) M hMmono hMdom hMrepr (fun t => (hpath t).1)
  have hHmono : Monotone (fun s => (M (T s)).toNNReal) :=
    fun _ _ h => Real.toNNReal_mono (hMmono (hTmono h))
  refine ⟨hTmono,hHmono,?_⟩
  intro t
  have hc : ContinuousWithinAt (fun s => M (T s)) (Ici t) t :=
    (hMrc (T t)).comp (hTcontinuous t) (fun u hu => hTmono hu)
  have hh : ContinuousWithinAt (fun s => (M (T s)).toNNReal) (Ici t) t :=
    (show Continuous Real.toNNReal from by fun_prop).continuousAt.comp_continuousWithinAt hc
  constructor
  · exact (hTcontinuous t).prodMk hh
  · right
    exact ⟨(Function.leftLim T t,Function.leftLim (fun s => (M (T s)).toNNReal) t),
      (hTmono.tendsto_leftLim t).prodMk_nhds (hHmono.tendsto_leftLim t)⟩
