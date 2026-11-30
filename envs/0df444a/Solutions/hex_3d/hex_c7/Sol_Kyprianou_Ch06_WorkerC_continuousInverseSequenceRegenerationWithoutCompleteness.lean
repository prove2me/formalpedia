-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.continuousInverseSequenceRegenerationWithoutCompleteness
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T23:05:39.845571+00:00
-- url     : https://prove2.me/submissions/53a9a7d8-da40-4cb1-b328-25fab4b5e7b0

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Theorems.hex_f5.hex_55.Thm_Kyprianou_Ch06_WorkerC_measurableInverseJoint
import Theorems.hex_c5.hex_7f.Thm_Kyprianou_Ch06_WorkerC_continuousInverseRestart
import Theorems.hex_ab.hex_f5.Thm_Kyprianou_Ch06_WorkerC_continuousInverseContact
import Theorems.hex_26.hex_04.Thm_Kyprianou_Ch06_WorkerC_inverseClockSurvivalAndMonotonicity
import Theorems.hex_89.hex_e9.Thm_Kyprianou_Ch06_WorkerC_inverseClockStopVersionWithoutCompleteness
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

/-- Extended inverse-clock increments regenerate from a stopped filtration
without completeness, using a stopping-time version of the actual inverse. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real) (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hCont : ∀ᵐ w ∂P, Continuous (fun t => L t w) ∧ L 0 w = 0)
    (s : NNReal) :
    let R (r : NNReal) (w : Omega) := (inverseLocalTime L r w).untopD 0
    ∃ T : Omega → WithTop NNReal, IsStopTime F T ∧
      (∀ᵐ w ∂P, T w = inverseLocalTime L s w) ∧
      ∀ (D : Set Omega), @MeasurableSet Omega (InformationAtStop F T) D →
      ∀ (q : Nat → NNReal) (B : Set (Nat → WithTop NNReal)), MeasurableSet B →
        P {w | inverseLocalTime L s w ≠ ⊤ ∧ w ∈ D ∧
          (fun n => if inverseLocalTime L (s+q n) w = ⊤ then ⊤
            else ((R (s+q n) w-R s w : NNReal) : WithTop NNReal)) ∈ B} =
          P {w | inverseLocalTime L s w ≠ ⊤ ∧ w ∈ D} *
            P {w | (fun n => inverseLocalTime L (q n) w) ∈ B} := by
  classical
  dsimp only
  obtain ⟨G0,_,hStop,hExact0⟩ :=
    Kyprianou.Ch06.WorkerC.inverseClockStopVersionWithoutCompleteness F hL.1 hL.2.1 L hL.2.2.1
  let T' : Omega → WithTop NNReal := fun w => G0 (s,w)
  have hT' : ∀ᵐ w ∂P, T' w = inverseLocalTime L s w := by
    filter_upwards [hL.2.2.2.1] with w hw
    exact hExact0 w hw.2.1 s
  refine ⟨T',hStop s,hT',?_⟩
  intro D hD q B hB
  let T : Omega → WithTop NNReal := fun w => inverseLocalTime L s w
  let R (r : NNReal) (w : Omega) := (inverseLocalTime L r w).untopD 0
  let path := NNReal → Real × Real × NNReal
  let C : NNReal → path → NNReal := fun r z => (z r).2.2
  obtain ⟨G,hG,hExact⟩ := Kyprianou.Ch06.WorkerC.measurableInverseJoint C
    (fun r => (measurable_pi_apply r).snd.snd)
  let H (z : path) (n : Nat) := G (q n,z)
  have hH : Measurable H := measurable_pi_lambda _ (fun n =>
    hG.comp (measurable_const.prodMk measurable_id))
  have hpath : ∀ᵐ w ∂P,
      (∀ r, inverseLocalTime L r w ≠ ⊤ →
        inverseLocalTime L r w = (R r w : WithTop NNReal)) ∧
      (∀ r, inverseLocalTime L r w ≠ ⊤ → L (R r w) w = r) ∧
      (∀ r, inverseLocalTime L r w ≠ ⊤ → X (R r w) w = runningMaximum X (R r w) w) ∧
      Monotone (fun r => L r w) ∧ Continuous (fun r => L r w) ∧ L 0 w = 0 := by
    filter_upwards [hCont,hL.2.2.2.1,hX.2.2.2.2] with w hc hl hx
    have hR (r : NNReal) (hr : inverseLocalTime L r w ≠ ⊤) :
        inverseLocalTime L r w = (R r w : WithTop NNReal) := by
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
    have hcontact (r : NNReal) (hr : inverseLocalTime L r w ≠ ⊤) :
        X (R r w) w = runningMaximum X (R r w) w :=
      Kyprianou.Ch06.WorkerC.continuousInverseContact X L w (fun u => (hx u).1)
        hb hl.2.1 hl.2.2 r (R r w) (hR r hr) (hlevel r hr)
    exact ⟨hR,hlevel,hcontact,hl.2.1,hc.1,hc.2⟩
  have hbad : P {w | T' w ≠ ⊤ ∧ X ((T' w).untopD 0) w ≠
      runningMaximum X ((T' w).untopD 0) w} = 0 := by
    rw [← measure_empty (μ := P)]
    apply measure_congr
    filter_upwards [hpath,hT'] with w hw he
    apply propext
    change (T' w ≠ ⊤ ∧ X ((T' w).untopD 0) w ≠
      runningMaximum X ((T' w).untopD 0) w) ↔ False
    rw [he]
    exact iff_false_intro (fun h => h.2 (hw.2.2.1 s h.1))
  have hOrig : ∀ᵐ w ∂P, H (OriginalLocalTimeTriple X L w) = fun n => inverseLocalTime L (q n) w := by
    filter_upwards [hpath] with w hw
    obtain ⟨_,_,_,hm,_,h0⟩ := hw
    let z := OriginalLocalTimeTriple X L w
    have hC : ∀ r, C r z = L r w := by intro r; simp [C,z,OriginalLocalTimeTriple,h0]
    have hcm : Monotone (fun r => C r z) := by
      intro a b hab
      change C a z ≤ C b z
      rw [hC,hC]
      exact hm hab
    funext n
    have he : inverseLocalTime C (q n) z = inverseLocalTime L (q n) w := by
      unfold inverseLocalTime
      simp only [hC]
    change G (q n,z) = inverseLocalTime L (q n) w
    rw [hExact z hcm,he]
  have hShift : ∀ᵐ w ∂P, T w ≠ ⊤ →
      H (ShiftedLocalTimeTriple X L T w) = fun n =>
        if inverseLocalTime L (s+q n) w = ⊤ then ⊤
        else ((R (s+q n) w-R s w : NNReal) : WithTop NNReal) := by
    filter_upwards [hpath] with w hw
    intro ht
    obtain ⟨hR,hlevel,_,hm,hc,h0⟩ := hw
    let u := R s w
    let z := ShiftedLocalTimeTriple X L T w
    have hC : ∀ r, C r z = L (u+r) w-s := by
      intro r
      simp [C,z,ShiftedLocalTimeTriple,T,R,u,hlevel s ht,ht]
    have hcm : Monotone (fun r => C r z) := by
      intro a b hab
      change C a z ≤ C b z
      rw [hC,hC]
      exact tsub_le_tsub_right (hm (add_le_add_right hab u)) _
    funext n
    have he : inverseLocalTime C (q n) z =
        inverseLocalTime (fun r w' => L (u+r) w'-s) (q n) w := by
      unfold inverseLocalTime
      simp only [hC]
    change G (q n,z) = if inverseLocalTime L (s+q n) w = ⊤ then ⊤
      else ((R (s+q n) w-R s w : NNReal) : WithTop NNReal)
    rw [hExact z hcm,he]
    by_cases hn : inverseLocalTime L (s+q n) w = ⊤
    · have htop : inverseLocalTime (fun r w' => L (u+r) w'-s) (q n) w = ⊤ := by
        apply top_unique
        apply le_sInf
        rintro _ ⟨r,hr,rfl⟩
        have hpass : s+q n < L (u+r) w := by
          change q n < L (u+r) w-s at hr
          simpa [add_comm] using (lt_tsub_iff_right.mp hr)
        have hh := sInf_le (show ((u+r : NNReal) : WithTop NNReal) ∈
          (fun t : NNReal => (t : WithTop NNReal)) '' {t | s+q n < L t w} from ⟨_,hpass,rfl⟩)
        change inverseLocalTime L (s+q n) w ≤ (↑(u+r) : WithTop NNReal) at hh
        rw [hn] at hh
        exact False.elim (WithTop.coe_ne_top (top_unique hh))
      simp [htop,hn]
    · obtain ⟨_,hh⟩ := (Kyprianou.Ch06.WorkerC.continuousInverseRestart
        L w hm hc h0 s u (hR s ht)).2 (q n) (R (s+q n) w) (hR _ hn)
      rw [hh,if_neg hn]
  let E := H ⁻¹' B
  have hE : MeasurableSet E := hH hB
  have hreg := hL.2.2.2.2.2.1 T' (hStop s)
    hbad D hD E hE
  have he1 : {w | T' w ≠ ⊤ ∧ w ∈ D ∧ ShiftedLocalTimeTriple X L T' w ∈ E}
      =ᵐ[P] {w | inverseLocalTime L s w ≠ ⊤ ∧ w ∈ D ∧
        (fun n => if inverseLocalTime L (s+q n) w = ⊤ then ⊤
          else ((R (s+q n) w-R s w : NNReal) : WithTop NNReal)) ∈ B} := by
    filter_upwards [hShift,hT'] with w hw he
    have he' : T' w = T w := he
    have hshift' : ShiftedLocalTimeTriple X L T' w = ShiftedLocalTimeTriple X L T w := by
      simp only [ShiftedLocalTimeTriple,he']
    apply propext
    change (T' w ≠ ⊤ ∧ w ∈ D ∧ H (ShiftedLocalTimeTriple X L T' w) ∈ B) ↔ _
    rw [he',hshift']
    exact and_congr_right (fun h => and_congr_right (fun _ => by rw [hw h]))
  have he2 : {w | OriginalLocalTimeTriple X L w ∈ E}
      =ᵐ[P] {w | (fun n => inverseLocalTime L (q n) w) ∈ B} := by
    filter_upwards [hOrig] with w hw
    change (H (OriginalLocalTimeTriple X L w) ∈ B) =
      ((fun n => inverseLocalTime L (q n) w) ∈ B)
    rw [hw]
  have he3 : {w | T' w ≠ ⊤ ∧ w ∈ D} =ᵐ[P]
      {w | inverseLocalTime L s w ≠ ⊤ ∧ w ∈ D} := by
    filter_upwards [hT'] with w hw
    change (T' w ≠ ⊤ ∧ w ∈ D) = (inverseLocalTime L s w ≠ ⊤ ∧ w ∈ D)
    rw [hw]
  rw [measure_congr he1,measure_congr he2,measure_congr he3] at hreg
  exact hreg
