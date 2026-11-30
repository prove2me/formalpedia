-- Prove2me | solution 1 for Kyprianou.Ch06.continuousKilledLadderIncrementRegenerationModifiedStop
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T21:03:09.382137+00:00
-- url     : https://prove2.me/submissions/792338c1-e948-4683-b31b-c4bb2d84ecc2

import Theorems.hex_26.hex_04.Thm_Kyprianou_Ch06_WorkerC_inverseClockSurvivalAndMonotonicity
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Theorems.hex_c5.hex_7f.Thm_Kyprianou_Ch06_WorkerC_continuousInverseRestart
import Theorems.hex_ab.hex_f5.Thm_Kyprianou_Ch06_WorkerC_continuousInverseContact
import Theorems.hex_c5.hex_ee.Thm_Kyprianou_Ch06_WorkerC_measurableInverseEvaluation
import Theorems.hex_c6.hex_81.Thm_Kyprianou_Ch06_inverseLocalTimeStoppingTimesComplete
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real) (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hCont : ∀ᵐ w ∂P, Continuous (fun t => L t w) ∧ L 0 w = 0)
    (s t : NNReal) (U : Omega → WithTop NNReal) (hU : IsStopTime F U)
    (hEq : U =ᵐ[P] fun w => inverseLocalTime L s w)
    (D : Set Omega)
    (hD : @MeasurableSet Omega (InformationAtStop F U) D)
    (B : Set (NNReal × NNReal)) (hB : MeasurableSet B) :
    let ladder : NNReal → Omega → NNReal × NNReal := fun r w =>
      ((inverseLocalTime L r w).untopD 0,
        (runningMaximum X ((inverseLocalTime L r w).untopD 0) w).toNNReal)
    P {w | inverseLocalTime L (s+t) w ≠ ⊤ ∧ w ∈ D ∧
      ladder (s+t) w - ladder s w ∈ B} =
      P {w | inverseLocalTime L s w ≠ ⊤ ∧ w ∈ D} *
        P {w | inverseLocalTime L t w ≠ ⊤ ∧ ladder t w ∈ B} := by
  classical
  dsimp only
  let T : Omega → WithTop NNReal := fun w => inverseLocalTime L s w
  let R (r : NNReal) (w : Omega) := (inverseLocalTime L r w).untopD 0
  let path := NNReal → Real × Real × NNReal
  let A : NNReal → path → Real := fun r z => (z r).1
  let C : NNReal → path → NNReal := fun r z => (z r).2.2
  obtain ⟨G,hG,hGval⟩ :=
    Kyprianou.Ch06.WorkerC.measurableInverseEvaluation A C
      (fun r => (measurable_pi_apply r).fst)
      (fun r => (measurable_pi_apply r).snd.snd) t
  let H : path → NNReal × NNReal := fun z => ((G z).1.untopD 0,(G z).2.toNNReal)
  have hH : Measurable H := ((WithTop.measurable_untopD 0).comp hG.fst).prodMk
    (measurable_real_toNNReal.comp hG.snd)
  have hpath : ∀ᵐ w ∂P,
      (∀ r, inverseLocalTime L r w ≠ ⊤ → inverseLocalTime L r w = (R r w : WithTop NNReal)) ∧
      (∀ r, inverseLocalTime L r w ≠ ⊤ → L (R r w) w = r) ∧
      (∀ r, inverseLocalTime L r w ≠ ⊤ → X (R r w) w = runningMaximum X (R r w) w) ∧
      (∀ r, BddAbove ((fun u : NNReal => X u w) '' Icc 0 r)) ∧
      Monotone (fun r => L r w) ∧ Continuous (fun r => L r w) ∧ L 0 w = 0 ∧
      (∀ r, ContinuousWithinAt (fun u => X u w) (Ici r) r) ∧ X 0 w = 0 := by
    filter_upwards [hCont,hL.2.2.2.1,hX.2.2.2.2,hX.2.1] with w hc hl hx hz
    have hR (r : NNReal) (hr : inverseLocalTime L r w ≠ ⊤) : inverseLocalTime L r w = (R r w : WithTop NNReal) := by
      obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp hr
      change inverseLocalTime L r w = (↑((inverseLocalTime L r w).untopD 0) : WithTop NNReal)
      rw [← hu,WithTop.untopD_coe]
    have hb (r : NNReal) : BddAbove ((fun u : NNReal => X u w) '' Icc 0 r) := by
      have h := AvramDividend.Classical.one_sided_limits_bddAbove_Icc
        (fun u => X u w) (fun u => (hx u).1) (fun u => by
          rcases (hx u).2 with h | h
          · subst u
            exact ⟨X 0 w,by simp⟩
          · exact h) r
      obtain ⟨b,hb⟩ := h
      exact ⟨b,fun y ⟨v,hv,hy⟩ => hy ▸ hb ⟨⟨v,hv⟩,rfl⟩⟩
    have hlevel (r : NNReal) (hr : inverseLocalTime L r w ≠ ⊤) : L (R r w) w = r :=
      (Kyprianou.Ch06.WorkerC.continuousInverseRestart L w hl.2.1 hc.1 hc.2 r
        (R r w) (hR r hr)).1
    have hcontact (r : NNReal) (hr : inverseLocalTime L r w ≠ ⊤) : X (R r w) w = runningMaximum X (R r w) w :=
      Kyprianou.Ch06.WorkerC.continuousInverseContact X L w (fun u => (hx u).1)
        hb hl.2.1 hl.2.2 r (R r w) (hR r hr) (hlevel r hr)
    exact ⟨hR,hlevel,hcontact,hb,hl.2.1,hc.1,hc.2,fun r => (hx r).1,hz⟩
  have hbad : P {w | T w ≠ ⊤ ∧ X ((T w).untopD 0) w ≠
      runningMaximum X ((T w).untopD 0) w} = 0 := by
    rw [← measure_empty (μ := P)]
    apply measure_congr
    filter_upwards [hpath] with w hw
    exact propext (iff_false_intro (fun h => h.2 (hw.2.2.1 s h.1)))
  have hOrig : ∀ᵐ w ∂P,
      ((G (OriginalLocalTimeTriple X L w)).1 ≠ ⊤ ↔ inverseLocalTime L t w ≠ ⊤) ∧
      (inverseLocalTime L t w ≠ ⊤ → H (OriginalLocalTimeTriple X L w) =
      (R t w,(runningMaximum X (R t w) w).toNNReal)) := by
    filter_upwards [hpath] with w hw
    obtain ⟨hR,hlevel,hcontact,hb,hm,hc,h0,hx,hz⟩ := hw
    let z := OriginalLocalTimeTriple X L w
    have hA : ∀ r, A r z = X r w := fun _ => rfl
    have hC : ∀ r, C r z = L r w := by intro r; simp [C,z,OriginalLocalTimeTriple,h0]
    have hcm : Monotone (fun r => C r z) := by
      intro a b hab; change C a z ≤ C b z; rw [hC,hC]; exact hm hab
    have har : ∀ r, ContinuousWithinAt (fun u => A u z) (Ici r) r := hx
    have hi : inverseLocalTime C t z = inverseLocalTime L t w := by
      unfold inverseLocalTime
      simp only [hC]
    obtain ⟨h1,h2⟩ := hGval z hcm har
    rw [hi] at h1 h2
    refine ⟨by rw [h1],?_⟩
    intro ht
    rw [hR t ht] at h1 h2
    change ((G z).1.untopD 0,(G z).2.toNNReal) = _
    rw [h1,WithTop.untopD_coe,h2 (R t w) rfl,hA,hcontact t ht]
  have hShift : ∀ᵐ w ∂P, T w ≠ ⊤ →
      ((G (ShiftedLocalTimeTriple X L T w)).1 ≠ ⊤ ↔ inverseLocalTime L (s+t) w ≠ ⊤) ∧
      (inverseLocalTime L (s+t) w ≠ ⊤ → H (ShiftedLocalTimeTriple X L T w) =
      (R (s+t) w,(runningMaximum X (R (s+t) w) w).toNNReal) -
        (R s w,(runningMaximum X (R s w) w).toNNReal)) := by
    filter_upwards [hpath] with w hw
    intro htf
    obtain ⟨hR,hlevel,hcontact,hb,hm,hc,h0,hx,hz⟩ := hw
    let u := R s w
    let v := R (s+t) w
    let z := ShiftedLocalTimeTriple X L T w
    have hA (r : NNReal) : A r z = X (u+r) w-X u w := by
      simp [A,z,ShiftedLocalTimeTriple,T,R,u,htf]
    have hC (r : NNReal) : C r z = L (u+r) w-s := by
      simp [C,z,ShiftedLocalTimeTriple,T,R,u,htf,hlevel s htf]
    have hcm : Monotone (fun r => C r z) := by
      intro a b hab
      change C a z ≤ C b z
      rw [hC,hC]
      exact tsub_le_tsub_right (hm (add_le_add_right hab u)) _
    have har : ∀ r, ContinuousWithinAt (fun q => A q z) (Ici r) r := by
      intro r
      have he : (fun q => A q z) = fun q => X (u+q) w-X u w := funext hA
      rw [he]
      apply ContinuousWithinAt.sub _ continuousWithinAt_const
      apply (hx (u+r)).comp _ _
      · exact (continuous_const.add continuous_id).continuousWithinAt
      · intro q hq
        exact add_le_add_right hq u
    have hie : inverseLocalTime C t z =
        inverseLocalTime (fun r w' => L (u+r) w' - s) t w := by
      unfold inverseLocalTime
      simp only [hC]
    obtain ⟨h1,h2⟩ := hGval z hcm har
    have hFin (K : NNReal → Omega → NNReal) (r : NNReal) :
        inverseLocalTime K r w ≠ ⊤ ↔ ∃ v : NNReal, r < K v w := by
      rw [← (Kyprianou.Ch06.WorkerC.inverseClockSurvivalAndMonotonicity K w).2 r]
      constructor
      · intro h
        by_contra! hn
        exact (not_le_of_gt h) (sSup_le (by
          rintro _ ⟨v,_,rfl⟩
          exact WithTop.coe_le_coe.mpr (hn v)))
      · rintro ⟨v,hv⟩
        exact (WithTop.coe_lt_coe.mpr hv).trans_le (le_sSup ⟨v,mem_univ _,rfl⟩)
    have hsurv : inverseLocalTime (fun r w' => L (u+r) w' - s) t w ≠ ⊤ ↔
        inverseLocalTime L (s+t) w ≠ ⊤ := by
      rw [hFin,hFin]
      constructor
      · rintro ⟨r,hr⟩
        exact ⟨u+r,by simpa [add_comm] using (lt_tsub_iff_right.mp hr)⟩
      · rintro ⟨r,hr⟩
        exact ⟨r,lt_tsub_iff_right.mpr (by
          have hle : L r w ≤ L (u+r) w := hm le_add_self
          simpa [add_comm] using hr.trans_le hle)⟩
    rw [hie] at h1 h2
    refine ⟨by rw [h1]; exact hsurv,?_⟩
    intro hst
    obtain ⟨huv,hi⟩ := (Kyprianou.Ch06.WorkerC.continuousInverseRestart L w hm hc h0
      s u (hR s htf)).2 t v (hR (s+t) hst)
    rw [hi] at h1 h2
    have huv' : u + (v-u) = v := add_tsub_cancel_of_le huv
    have hnonneg (r : NNReal) : 0 ≤ runningMaximum X r w := by
      rw [← hz]
      exact le_csSup (hb r) ⟨0,⟨le_rfl,zero_le⟩,rfl⟩
    have hheight : runningMaximum X u w ≤ runningMaximum X v w := by
      rw [← hcontact s htf]
      exact le_csSup (hb v) ⟨u,⟨zero_le,huv⟩,rfl⟩
    change ((G z).1.untopD 0,(G z).2.toNNReal) = _
    rw [h1,WithTop.untopD_coe,h2 (v-u) rfl,hA,huv']
    change (v-u,(X v w-X u w).toNNReal) =
      (v-u,(runningMaximum X v w).toNNReal-(runningMaximum X u w).toNNReal)
    rw [hcontact (s+t) hst,hcontact s htf]
    congr 1
    apply NNReal.eq
    rw [Real.coe_toNNReal _ (sub_nonneg.mpr hheight),
      NNReal.coe_sub (Real.toNNReal_mono hheight),
      Real.coe_toNNReal _ (hnonneg v),Real.coe_toNNReal _ (hnonneg u)]
  let E : Set path := ((fun z => (G z).1) ⁻¹' ({⊤} : Set (WithTop NNReal)))ᶜ ∩ H ⁻¹' B
  have hE : MeasurableSet E := ((hG.fst (measurableSet_singleton ⊤)).compl).inter (hH hB)
  have hbadU : P {w | U w ≠ ⊤ ∧ X ((U w).untopD 0) w ≠
      runningMaximum X ((U w).untopD 0) w} = 0 := by
    have he : {w | U w ≠ ⊤ ∧ X ((U w).untopD 0) w ≠
        runningMaximum X ((U w).untopD 0) w} =ᵐ[P]
        {w | T w ≠ ⊤ ∧ X ((T w).untopD 0) w ≠
          runningMaximum X ((T w).untopD 0) w} := by
      filter_upwards [hEq] with w hw
      change U w = T w at hw
      apply propext
      change (U w ≠ ⊤ ∧ X ((U w).untopD 0) w ≠ runningMaximum X ((U w).untopD 0) w) ↔
        (T w ≠ ⊤ ∧ X ((T w).untopD 0) w ≠ runningMaximum X ((T w).untopD 0) w)
      rw [hw]
    rw [measure_congr he]
    exact hbad
  have hreg := hL.2.2.2.2.2.1 U hU hbadU D hD E hE
  have heU : {w | U w ≠ ⊤ ∧ w ∈ D ∧ ShiftedLocalTimeTriple X L U w ∈ E}
      =ᵐ[P] {w | T w ≠ ⊤ ∧ w ∈ D ∧ ShiftedLocalTimeTriple X L T w ∈ E} := by
    filter_upwards [hEq] with w hw
    change U w = T w at hw
    apply propext
    change (U w ≠ ⊤ ∧ w ∈ D ∧ ShiftedLocalTimeTriple X L U w ∈ E) ↔
      (T w ≠ ⊤ ∧ w ∈ D ∧ ShiftedLocalTimeTriple X L T w ∈ E)
    unfold ShiftedLocalTimeTriple
    rw [hw]
  have heD : {w | U w ≠ ⊤ ∧ w ∈ D} =ᵐ[P]
      {w | T w ≠ ⊤ ∧ w ∈ D} := by
    filter_upwards [hEq] with w hw
    change U w = T w at hw
    apply propext
    change (U w ≠ ⊤ ∧ w ∈ D) ↔ (T w ≠ ⊤ ∧ w ∈ D)
    rw [hw]
  rw [measure_congr heU,measure_congr heD] at hreg
  have he1 : {w | T w ≠ ⊤ ∧ w ∈ D ∧ ShiftedLocalTimeTriple X L T w ∈ E}
      =ᵐ[P] {w | inverseLocalTime L (s+t) w ≠ ⊤ ∧ w ∈ D ∧
        (R (s+t) w,(runningMaximum X (R (s+t) w) w).toNNReal) -
          (R s w,(runningMaximum X (R s w) w).toNNReal) ∈ B} := by
    filter_upwards [hShift] with w hw
    apply propext
    change (T w ≠ ⊤ ∧ w ∈ D ∧ ShiftedLocalTimeTriple X L T w ∈ E) ↔
      (inverseLocalTime L (s+t) w ≠ ⊤ ∧ w ∈ D ∧
        (R (s+t) w,(runningMaximum X (R (s+t) w) w).toNNReal) -
          (R s w,(runningMaximum X (R s w) w).toNNReal) ∈ B)
    constructor
    · rintro ⟨hs,hd,he⟩
      obtain ⟨hS,hB'⟩ := he
      have hst := (hw hs).1.mp hS
      change H (ShiftedLocalTimeTriple X L T w) ∈ B at hB'
      rw [(hw hs).2 hst] at hB'
      exact ⟨hst,hd,hB'⟩
    · rintro ⟨hst,hd,hb⟩
      have hs : T w ≠ ⊤ := by
        intro he
        apply hst
        exact top_unique (he ▸ (Kyprianou.Ch06.WorkerC.inverseClockSurvivalAndMonotonicity L w).1 le_self_add)
      refine ⟨hs,hd,(hw hs).1.mpr hst,?_⟩
      change H (ShiftedLocalTimeTriple X L T w) ∈ B
      rw [(hw hs).2 hst]
      exact hb
  have he3 : {w | OriginalLocalTimeTriple X L w ∈ E}
      =ᵐ[P] {w | inverseLocalTime L t w ≠ ⊤ ∧
        (R t w,(runningMaximum X (R t w) w).toNNReal) ∈ B} := by
    filter_upwards [hOrig] with w hw
    apply propext
    change ((G (OriginalLocalTimeTriple X L w)).1 ≠ ⊤ ∧
      H (OriginalLocalTimeTriple X L w) ∈ B) ↔
      (inverseLocalTime L t w ≠ ⊤ ∧ (R t w,(runningMaximum X (R t w) w).toNNReal) ∈ B)
    rw [hw.1]
    exact and_congr_right (fun ht => by rw [hw.2 ht])
  rw [measure_congr he1,measure_congr he3] at hreg
  exact hreg
