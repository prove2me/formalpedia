-- Prove2me | solution 1 for survivingActualLadderHeightJumpBoundByTwoChronologicalJumpCapsV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T20:20:10.720757+00:00
-- url     : https://prove2.me/submissions/c9f83df8-1796-4931-b44d-fc6b307a1a19

import Mathlib
import Theorems.hex_80.hex_fa.Thm_Kyprianou_Ch06_Bridges_clockPlateauInteriorNoContactV2
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

private theorem runningMaximumConstantWhenNoContactOnIntervalV1
    (f : NNReal → ℝ) (hRC : ∀ t, ContinuousWithinAt f (Ici t) t)
    (hB : ∀ t, BddAbove (f '' Icc (0:NNReal) t))
    (u v : NNReal) (huv : u ≤ v)
    (hNo : ∀ r, u < r → r ≤ v → f r ≠ sSup (f '' Icc (0:NNReal) r)) :
    sSup (f '' Icc (0:NNReal) u) = sSup (f '' Icc (0:NNReal) v) := by
  let M (t : NNReal) := sSup (f '' Icc (0:NNReal) t)
  have hNe (t : NNReal) : (f '' Icc (0:NNReal) t).Nonempty :=
    ⟨f 0,mem_image_of_mem _ ⟨le_rfl,zero_le⟩⟩
  have hVal (s t : NNReal) (hst : s ≤ t) : f s ≤ M t :=
    le_csSup (hB t) (mem_image_of_mem _ ⟨zero_le,hst⟩)
  have hM (s t : NNReal) (hst : s ≤ t) : M s ≤ M t :=
    csSup_le (hNe s) (by rintro _ ⟨r,hr,rfl⟩; exact hVal r t (hr.2.trans hst))
  change M u = M v
  apply le_antisymm (hM u v huv)
  by_contra! hlt
  obtain ⟨y,huy,hyv⟩ := exists_between hlt
  let A := {s : NNReal | y < f s}
  have hA : ∃ s ∈ A, s ≤ v := by
    by_contra! h
    have hle : M v ≤ y := by
      apply csSup_le (hNe v)
      rintro _ ⟨s,hs,rfl⟩
      exact le_of_not_gt (fun hn => (h s hn).not_ge hs.2)
    exact hyv.not_ge hle
  obtain ⟨s,hsA,hsv⟩ := hA
  have hAn : A.Nonempty := ⟨s,hsA⟩
  have hAb : BddBelow A := OrderBot.bddBelow _
  let c := sInf A
  have hcv : c ≤ v := (csInf_le hAb hsA).trans hsv
  have hcc (s : NNReal) (hs : s < c) : f s ≤ y :=
    le_of_not_gt fun hn => hs.not_ge (csInf_le hAb hn)
  have hyc : y ≤ f c := by
    by_contra! hc
    have hEvt : ∀ᶠ a in nhdsWithin c (Ici c), f a < y :=
      (hRC c).tendsto.eventually (eventually_lt_nhds hc)
    obtain ⟨δ,hδ,hI⟩ := Metric.mem_nhdsWithin_iff.mp hEvt
    let δ' := Real.toNNReal δ
    have hδ' : 0 < δ' := Real.toNNReal_pos.mpr hδ
    have hcd : c < c+δ' := lt_add_of_pos_right _ hδ'
    obtain ⟨a,haA,ha⟩ := (csInf_lt_iff hAb hAn).mp hcd
    have hca : c ≤ a := csInf_le hAb haA
    have hball : a ∈ Metric.ball c δ := by
      change dist a c < δ
      rw [NNReal.dist_eq,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hca)),← Real.coe_toNNReal _ hδ.le]
      have hh : (a:ℝ) < (c:ℝ)+(δ':ℝ) := by exact_mod_cast ha
      linarith
    have haA' : y < f a := haA
    exact (hI ⟨hball,hca⟩).not_gt haA' 
  have huc : u < c := lt_of_not_ge fun hc => (huy.trans_le hyc).not_ge (hVal c u hc)
  have hContact : f c = M c := by
    apply le_antisymm (hVal c c le_rfl)
    apply csSup_le (hNe c)
    rintro _ ⟨a,ha,rfl⟩
    rcases lt_or_eq_of_le ha.2 with ha|rfl
    · exact (hcc a ha).trans hyc
    · exact le_rfl
  exact hNo c huc hcv hContact

private theorem chronologicalEndpointAddsAtMostTheJumpCapV1
    (f : NNReal → ℝ) (K : ℝ) (hK : 0 ≤ K) (t : NNReal) (C : ℝ)
    (h0 : f 0 ≤ C) (hBefore : ∀ s, s < t → f s ≤ C)
    (hLeft : 0 < t → ∃ z : ℝ, Tendsto f (nhdsWithin t (Iio t)) (𝓝 z))
    (hJump : 0 < t → ∀ z : ℝ, Tendsto f (nhdsWithin t (Iio t)) (𝓝 z) → f t ≤ z+K) :
    sSup (f '' Icc (0:NNReal) t) ≤ C+K := by
  have ht : f t ≤ C+K := by
    rcases eq_or_lt_of_le (zero_le : 0 ≤ t) with h|h
    · rw [← h]
      linarith
    · obtain ⟨z,hz⟩ := hLeft h
      haveI : (nhdsWithin t (Iio t)).NeBot :=
        nhdsWithin_Iio_neBot' (b := t) (c := t) ⟨(0 : NNReal), h⟩ le_rfl
      have he : ∀ᶠ s in nhdsWithin t (Iio t), f s ≤ C := eventually_mem_nhdsWithin.mono hBefore
      have hZ : z ≤ C := le_of_tendsto hz he
      exact (hJump h z hz).trans (add_le_add hZ le_rfl)
  apply csSup_le (show (f '' Icc (0:NNReal) t).Nonempty from ⟨f 0,mem_image_of_mem _ ⟨le_rfl,zero_le⟩⟩)
  rintro _ ⟨s,hs,rfl⟩
  rcases lt_or_eq_of_le hs.2 with h|rfl
  · exact (hBefore s h).trans (le_add_of_nonneg_right hK)
  · exact ht

private theorem runningMaximumAcrossContactFreePlateauAddsAtMostTwoJumpCapsV1
    (f : NNReal → ℝ) (hRC : ∀ t, ContinuousWithinAt f (Ici t) t)
    (hB : ∀ t, BddAbove (f '' Icc (0:NNReal) t))
    (K : ℝ) (hK : 0 ≤ K)
    (hLeft : ∀ t, 0 < t → ∃ z : ℝ, Tendsto f (nhdsWithin t (Iio t)) (𝓝 z))
    (hJump : ∀ t, 0 < t → ∀ z : ℝ, Tendsto f (nhdsWithin t (Iio t)) (𝓝 z) → f t ≤ z+K)
    (a b : NNReal) (hab : a ≤ b)
    (hNo : ∀ s, a < s → s < b → f s ≠ sSup (f '' Icc (0:NNReal) s))
    (C : ℝ) (h0 : f 0 ≤ C) (hBefore : ∀ s, s < a → f s ≤ C) :
    sSup (f '' Icc (0:NNReal) b) ≤ C + 2*K := by
  let M (t : NNReal) := sSup (f '' Icc (0:NNReal) t)
  have hMA : M a ≤ C+K :=
    chronologicalEndpointAddsAtMostTheJumpCapV1 f K hK a C h0 hBefore (hLeft a) (hJump a)
  have hx (s t : NNReal) (hst : s ≤ t) : f s ≤ M t :=
    le_csSup (hB t) (mem_image_of_mem _ ⟨zero_le,hst⟩)
  have hBA (s : NNReal) (hs : s < b) : f s ≤ M a := by
    by_cases hsa : s ≤ a
    · exact hx s a hsa
    · have he : M a = M s := runningMaximumConstantWhenNoContactOnIntervalV1
        f hRC hB a s (le_of_not_ge hsa) (fun r hra hrs => hNo r hra (hrs.trans_lt hs))
      exact (hx s s le_rfl).trans he.ge
  have hMB : M b ≤ M a+K :=
    chronologicalEndpointAddsAtMostTheJumpCapV1 f K hK b (M a) (hx 0 a zero_le) hBA (hLeft b) (hJump b)
  change M b ≤ C+2*K
  linarith

open Kyprianou.Ch06

theorem solution
    {Omega : Type} (X : NNReal → Omega → ℝ) (L : NNReal → Omega → NNReal) (w : Omega)
    (hRC : ∀ t, ContinuousWithinAt (fun r => X r w) (Ici t) t)
    (hB : ∀ t, BddAbove ((fun r => X r w) '' Icc (0:NNReal) t))
    (hL : HasLocalTimeSupportAtMaximum X L w) (hLm : Monotone (fun t => L t w))
    (K : ℝ) (hK : 0 ≤ K)
    (hLeft : ∀ t, 0 < t → ∃ z : ℝ, Tendsto (fun r => X r w) (nhdsWithin t (Iio t)) (𝓝 z))
    (hJump : ∀ t, 0 < t → ∀ z : ℝ,
      Tendsto (fun r => X r w) (nhdsWithin t (Iio t)) (𝓝 z) → X t w ≤ z+K)
    (u : NNReal) (hu : 0 < u) (hFin : inverseLocalTime L u w ≠ ⊤)
    (C : ℝ) (hLim : Tendsto (fun r : NNReal =>
      runningMaximum X ((inverseLocalTime L r w).untopD 0) w) (nhdsWithin u (Iio u)) (𝓝 C)) :
    runningMaximum X ((inverseLocalTime L u w).untopD 0) w ≤ C+2*K := by
  let T (r : NNReal) := (inverseLocalTime L r w).untopD 0
  let H (r : NNReal) := runningMaximum X (T r) w
  let M (t : NNReal) := runningMaximum X t w
  have hTm : Monotone (fun r => inverseLocalTime L r w) := by
    intro r s hrs
    unfold inverseLocalTime
    apply le_sInf
    rintro _ ⟨t,ht,rfl⟩
    exact sInf_le ⟨t,hrs.trans_lt ht,rfl⟩
  have hTFin (r : NNReal) (hr : r ≤ u) : inverseLocalTime L r w ≠ ⊤ := by
    intro he
    have hh := hTm hr
    change inverseLocalTime L r w ≤ inverseLocalTime L u w at hh
    rw [he] at hh
    exact hFin (top_unique hh)
  have hTCo (r : NNReal) (hr : r ≤ u) : (T r : WithTop NNReal) = inverseLocalTime L r w := by
    obtain ⟨v,hv⟩ := WithTop.ne_top_iff_exists.mp (hTFin r hr)
    simp only [T,← hv,WithTop.untopD_coe]
  have hTm' (r s : NNReal) (hrs : r ≤ s) (hS : s ≤ u) : T r ≤ T s := by
    exact WithTop.coe_le_coe.mp (by rw [hTCo r (hrs.trans hS),hTCo s hS]; exact hTm hrs)
  have hMax (r t : NNReal) (hrt : r ≤ t) : X r w ≤ M t :=
    le_csSup (hB t) ⟨r,⟨zero_le,hrt⟩,rfl⟩
  have hMm : Monotone M := by
    intro r t hrt
    exact csSup_le (show ((fun s => X s w) '' Icc (0:NNReal) r).Nonempty from
      ⟨X 0 w,⟨0,⟨le_rfl,zero_le⟩,rfl⟩⟩)
      (by rintro y ⟨s,hs,rfl⟩; exact hMax s t (hs.2.trans hrt))
  have hHC (r : NNReal) (hr : r < u) : H r ≤ C := by
    haveI : (nhdsWithin u (Iio u)).NeBot :=
      nhdsWithin_Iio_neBot' (b := u) (c := u) ⟨(0:NNReal),hu⟩ le_rfl
    have hA : ∀ᶠ s in nhdsWithin u (Iio u), r < s :=
      Filter.mem_of_superset (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hr)) (fun _ hs => hs)
    have hB : ∀ᶠ s in nhdsWithin u (Iio u), s < u := eventually_mem_nhdsWithin
    exact ge_of_tendsto hLim ((hA.and hB).mono fun s hs => hMm (hTm' r s hs.1.le hs.2.le))
  let D := (fun r => T r) '' Iio u
  let a := sSup D
  let b := T u
  have hDb : BddAbove D := ⟨b,by rintro _ ⟨r,hr,rfl⟩; exact hTm' r u hr.le le_rfl⟩
  have hDn : D.Nonempty := ⟨T 0,⟨0,hu,rfl⟩⟩
  have hab : a ≤ b := csSup_le hDn (by rintro _ ⟨r,hr,rfl⟩; exact hTm' r u hr.le le_rfl)
  have hLPlat (s : NNReal) (has : a < s) (hsb : s < b) : L s w = u := by
    have hUp : L s w ≤ u := by
      by_contra! hu'
      have h := sInf_le (show (s:WithTop NNReal) ∈ (fun t : NNReal => (t:WithTop NNReal)) '' {t | u < L t w}
        from ⟨s,hu',rfl⟩)
      change inverseLocalTime L u w ≤ (s:WithTop NNReal) at h
      rw [← hTCo u le_rfl] at h
      exact hsb.not_ge (WithTop.coe_le_coe.mp h)
    have hLo (r : NNReal) (hr : r < u) : r < L s w := by
      by_contra! h
      have hle : (s:WithTop NNReal) ≤ inverseLocalTime L r w := by
        apply le_sInf
        rintro _ ⟨t,ht,rfl⟩
        apply WithTop.coe_le_coe.mpr
        exact le_of_not_gt (fun hts => (ht.not_ge ((hLm hts.le).trans h)))
      rw [← hTCo r hr.le] at hle
      exact has.not_ge ((WithTop.coe_le_coe.mp hle).trans (le_csSup hDb ⟨r,hr,rfl⟩))
    apply le_antisymm hUp
    by_contra! h
    obtain ⟨r,hr1,hr2⟩ := exists_between h
    exact hr1.not_ge (hLo r hr2).le
  have hNo (s : NNReal) (has : a < s) (hsb : s < b) :
      X s w ≠ runningMaximum X s w := by
    obtain ⟨v,hav,hvs⟩ := exists_between has
    obtain ⟨t,hst,htb⟩ := exists_between hsb
    exact Bridges.clockPlateauInteriorNoContactV2 X L w v s t u hvs hst
      ⟨hLPlat v hav (hvs.trans hsb),hLPlat t (has.trans hst) htb⟩ hL
  have hBefore (s : NNReal) (hs : s < a) : X s w ≤ C := by
    obtain ⟨z,⟨r,hr,rfl⟩,hz⟩ := exists_lt_of_lt_csSup hDn hs
    exact (hMax s (T r) hz.le).trans (hHC r hr)
  have h0 : X 0 w ≤ C := (hMax 0 (T 0) zero_le).trans (hHC 0 hu)
  exact runningMaximumAcrossContactFreePlateauAddsAtMostTwoJumpCapsV1
    (fun t => X t w) hRC hB K hK hLeft hJump a b hab hNo C h0 hBefore
