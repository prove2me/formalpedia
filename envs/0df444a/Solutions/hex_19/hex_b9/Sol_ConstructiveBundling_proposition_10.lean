-- Prove2me | solution 1 for ConstructiveBundling.proposition_10
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:24:13.685417+00:00
-- url     : https://prove2.me/submissions/156655da-4c88-4dc8-8b40-27f6eb845074

import Mathlib
import Definitions.hex_e0.hex_70.Def_ConstructiveBundling_Model
import Definitions.hex_97.hex_7f.Def_ConstructiveBundling_Assumptions
import Definitions.hex_82.hex_fa.Def_ConstructiveBundling_Mechanism

open ConstructiveBundling

variable {n : ℕ} {L H : ℝ} {f : ℝ → ℝ} {v : Bundle n → ℝ → ℝ}

private lemma pm (b : Bundle n) : pointMass b ∈ stdSimplex ℝ (Bundle n) := by
  constructor
  · intro i
    simp only [pointMass]
    split <;> norm_num
  · simp [pointMass]

@[simp] private lemma pmV (b : Bundle n) (t : ℝ) :
    lotteryVirtualValue L H f v (pointMass b) t = virtualValue L H f v b t := by
  simp [lotteryVirtualValue, pointMass]

private lemma emptyZero {n : ℕ} {tlo thi : ℝ} {f : ℝ → ℝ} {v : Bundle n → ℝ → ℝ}
    (hv : IsValuation tlo thi v) {t : ℝ} (ht : t ∈ typeSpace tlo thi) :
    virtualValue tlo thi f v ∅ t = 0 := by
  have he : Set.EqOn (v ∅) (fun _ => (0 : ℝ)) (typeSpace tlo thi) := hv.1
  simp [virtualValue, hv.1 t ht, derivWithin_congr he (he ht)]

private lemma leftMin {x y : ℝ} {z : ℝ → ℝ} {d : ℝ} (hxy : x < y)
    (hd : HasDerivWithinAt z d (Set.Icc x y) x) (h : IsMinOn z (Set.Icc x y) x) : 0 ≤ d := by
  have hT : y - x ∈ posTangentConeAt (Set.Icc x y) x :=
    sub_mem_posTangentConeAt_of_segment_subset (by rw [segment_eq_Icc hxy.le])
  apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr hxy)
  simpa using! h.localize.hasFDerivWithinAt_nonneg hd hT

private lemma cdfStrict (hf : IsTypeDensity L H f) : StrictMonoOn (cdf L f) (typeSpace L H) := by
  intro x hx y hy hxy
  have hsub := Set.Icc_subset_Icc hx.1 hy.2
  have hi : ContinuousOn f (Set.Icc x y) := hf.2.1.mono hsub
  have hp := intervalIntegral.integral_pos hxy hi
    (fun t ht => (hf.2.2.1 t (hsub ⟨ht.1.le, ht.2⟩)).le)
    ⟨x, Set.left_mem_Icc.mpr hxy.le, hf.2.2.1 x hx⟩
  have hleft : ContinuousOn f (Set.Icc L x) := hf.2.1.mono (Set.Icc_subset_Icc le_rfl hx.2)
  unfold cdf
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hleft.intervalIntegrable_of_Icc hx.1) (hi.intervalIntegrable_of_Icc hxy.le)]
  exact lt_add_of_pos_right _ hp

private lemma tailPos (hf : IsTypeDensity L H f) {x : ℝ} (hx : x ∈ typeSpace L H) (h : x < H) :
    0 < (1 - cdf L f x) / f x := by
  have htop : cdf L f H = 1 := hf.2.2.2
  have hp := cdfStrict hf hx (Set.right_mem_Icc.mpr hf.1.le) h
  exact div_pos (sub_pos.mpr (hp.trans_eq htop)) (hf.2.2.1 x hx)

private lemma monoV (hf : IsTypeDensity L H f) (hv : IsValuation L H v) (b c : Bundle n)
    (h : MonotoneOn (fun t => virtualValue L H f v b t - virtualValue L H f v c t)
      (typeSpace L H)) : MonotoneOn (fun t => v b t - v c t) (typeSpace L H) := by
  let T := typeSpace L H
  let g := v b - v c
  let F := fun t => virtualValue L H f v b t - virtualValue L H f v c t
  have hg : ContDiffOn ℝ 1 g T := (hv.2 b).sub (hv.2 c)
  have he (x : ℝ) (hx : x ∈ T) : F x = g x - (1 - cdf L f x) / f x * derivWithin g T x := by
    unfold F g T virtualValue
    rw [derivWithin_sub ((hv.2 b).differentiableOn one_ne_zero x hx)
      ((hv.2 c).differentiableOn one_ne_zero x hx), Pi.sub_apply]
    ring
  change MonotoneOn g T
  refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) hg.continuousOn
    ((hg.differentiableOn one_ne_zero).mono interior_subset) ?_
  intro x hx
  have hx' : x ∈ T := interior_subset hx
  have hxn := mem_interior_iff_mem_nhds.mp hx
  have hxH : x < H := ((show x ∈ Set.Ioo L H by simpa [T, typeSpace, interior_Icc] using hx)).2
  by_contra! hn
  have hfx : g x < F x := by
    rw [he x hx', derivWithin_of_mem_nhds hxn]
    linarith only [mul_neg_of_pos_of_neg (tailPos hf hx' hxH) hn]
  have hsub : Set.Icc x H ⊆ T := Set.Icc_subset_Icc hx'.1 le_rfl
  obtain ⟨y, hy, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hxH.le)
    (hg.continuousOn.mono hsub)
  have hlt : g y < F y := (hmin (Set.left_mem_Icc.mpr hxH.le)).trans_lt
    (hfx.trans_le (h hx' (hsub hy) hy.1))
  rw [he y (hsub hy)] at hlt
  rcases hy.2.eq_or_lt with htop | htop
  · have hF : cdf L f H = 1 := hf.2.2.2
    simp [htop, hF] at hlt
  have hdy : 0 ≤ derivWithin g T y := by
    rcases hy.1.eq_or_lt with hxy | hxy
    · subst y
      exact leftMin hxH (((hg.differentiableOn one_ne_zero) x hx').hasDerivWithinAt.mono hsub) hmin
    · have hny := Icc_mem_nhds hxy htop
      rw [derivWithin_of_mem_nhds (Filter.mem_of_superset hny hsub),
        (hmin.isLocalMin hny).deriv_eq_zero]
  exact (not_lt.mpr (sub_le_self _ (mul_nonneg (tailPos hf (hsub hy) htop).le hdy))) hlt

open MeasureTheory

private lemma singletonBound (hf : IsTypeDensity L H f) (hv : IsValuation L H v)
    (b : Bundle n) (hinc : MonotoneOn (v b) (typeSpace L H))
    (hm : IsOptimalMenuMP L H f v {b}) : 0 ≤ virtualValue L H f v b L := by
  classical
  let T := typeSpace L H
  have hl : L ∈ T := Set.left_mem_Icc.mpr hf.1.le
  obtain ⟨a, p, ⟨⟨_, hic, hir⟩, hopt⟩, hmenu⟩ := hm
  have ha (t : ℝ) (ht : t ∈ T) (s : ℝ) : lotteryValue v (a t) s = v b s := by
    obtain ⟨c, hc, he⟩ := hmenu t ht
    rw [he, Finset.mem_singleton.mp hc]
    simp [lotteryValue, pointMass]
  have hp (t : ℝ) (ht : t ∈ T) : p t = p L := by
    have h := hic t ht L hl
    have h' := hic L hl t ht
    rw [ha _ hl, ha _ ht] at h
    rw [ha _ ht, ha _ hl] at h'
    linarith
  have hrev : revenue L H f p ≤ v b L := by
    have h := hir L hl
    rw [ha _ hl] at h
    have hpay : revenue L H f p = ∫ t in L..H, p L * f t := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le hf.1.le] at ht
      exact congrArg (fun z => z * f t) (hp t ht)
    rw [hpay, intervalIntegral.integral_const_mul, hf.2.2.2, mul_one]
    exact sub_nonneg.mp h
  let R := fun t => v b t * (1 - cdf L f t)
  have hlo : cdf L f L = 0 := intervalIntegral.integral_same
  have hmax : IsMaxOn R T L := by
    intro t ht
    let a' := fun s => if t < s then pointMass b else pointMass (∅ : Bundle n)
    let p' := fun s => if t < s then v b t else 0
    have hmech : IsMechanism L H a' p' := by
      refine ⟨Measurable.ite measurableSet_Ioi measurable_const measurable_const,
        Measurable.ite measurableSet_Ioi measurable_const measurable_const, ?_⟩
      intro s _
      unfold a'
      split <;> exact pm _
    have he (s : ℝ) (hs : s ∈ T) (r : ℝ) :
        lotteryValue v (a' r) s - p' r = if t < r then v b s - v b t else 0 := by
      unfold a' p'
      split <;> simp [pointMass, lotteryValue, hv.1 s hs]
    have hi : IsIC L H v a' p' := by
      intro s hs r _
      rw [he s hs r, he s hs s]
      split_ifs with htr hts hts
      · exact le_rfl
      · exact sub_nonpos.mpr (hinc hs ht (le_of_not_gt hts))
      · exact sub_nonneg.mpr (hinc ht hs hts.le)
      · exact le_rfl
    have hr : IsIR L H v a' p' := by
      intro s hs
      rw [he s hs s]
      split
      · exact sub_nonneg.mpr (hinc ht hs (by order))
      · exact le_rfl
    have hx : revenue L H f p' = R t := by
      have he' : (fun s => p' s * f s) = (Set.Ioi t).indicator (fun s => v b t * f s) := by
        funext s
        simp [p', Set.indicator]
      have hs : Set.Ioc L H ∩ Set.Ioi t = Set.Ioc t H := by
        ext s
        simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioi]
        exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨ht.1.trans_lt h.1, h.2⟩, h.1⟩⟩
      unfold revenue R cdf
      rw [he', intervalIntegral.integral_of_le hf.1.le, setIntegral_indicator measurableSet_Ioi,
        hs, ← intervalIntegral.integral_of_le ht.2, intervalIntegral.integral_const_mul]
      have hF := intervalIntegral.integral_add_adjacent_intervals
        ((hf.2.1.mono (Set.Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc (μ := volume) ht.1)
        ((hf.2.1.mono (Set.Icc_subset_Icc ht.1 le_rfl)).intervalIntegrable_of_Icc ht.2)
      rw [hf.2.2.2] at hF
      congr 1
      linarith
    have h := (hopt a' p' hmech hi hr).trans hrev
    rw [hx] at h
    show R t ≤ v b L * (1 - cdf L f L)
    rwa [hlo, sub_zero, mul_one]
  letI : Fact (L ∈ Set.Icc L H) := ⟨hl⟩
  have hd : HasDerivWithinAt (cdf L f) (f L) T L :=
    intervalIntegral.integral_hasDerivWithinAt_right (IntervalIntegrable.refl)
      (hf.2.1.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc L) (hf.2.1 L hl)
  have hder := ((hv.2 b).differentiableOn one_ne_zero L hl).hasDerivWithinAt.mul (hd.const_sub 1)
  have hT : H - L ∈ posTangentConeAt T L :=
    sub_mem_posTangentConeAt_of_segment_subset (by rw [segment_eq_Icc hf.1.le])
  have hineq : derivWithin (v b) T L * (1 - cdf L f L) + v b L * (-f L) ≤ 0 := by
    apply nonpos_of_mul_nonpos_right _ (sub_pos.mpr hf.1)
    simpa using! hmax.localize.hasFDerivWithinAt_nonpos hder hT
  unfold virtualValue
  have hpos := hf.2.2.1 L hl
  rw [hlo] at hineq ⊢
  change 0 ≤ v b L - (1 - 0) / f L * derivWithin (v b) T L
  field_simp
  linarith

theorem solution {n : ℕ} (tlo thi : ℝ) (f : ℝ → ℝ) (v : Bundle n → ℝ → ℝ) (hf : IsTypeDensity tlo thi f) (hv : IsValuation tlo thi v)
    (hS1 : DistinctVirtualValues tlo thi f v) (hA1 : Assumption1 tlo thi f v)
    (hA4 : Assumption4 tlo thi f v) (hA5 : Assumption5 tlo thi f v)
    (hmin : IsMinimalOptimalMenuMP tlo thi f v {Finset.univ}) :
    ∀ b : Bundle n, MonotoneOn (fun t => v b t / v Finset.univ t) (typeSpace tlo thi) := by
  let T := typeSpace tlo thi
  let C : Bundle n := Finset.univ
  have hinc (b : Bundle n) : MonotoneOn (v b) T := by
    have h : MonotoneOn (fun t => virtualValue tlo thi f v b t - virtualValue tlo thi f v ∅ t) T := by
      intro s hs t ht hst
      dsimp only
      rw [emptyZero hv hs, emptyZero hv ht, sub_zero, sub_zero]
      exact hA4 b hs ht hst
    intro s hs t ht hst
    simpa only [hv.1 _ hs, hv.1 _ ht, sub_zero] using monoV hf hv b ∅ h hs ht hst
  have h0 := singletonBound hf hv C (hinc C) hmin.1
  have hnon (t : ℝ) (ht : t ∈ T) : virtualValue tlo thi f v ∅ t ≤ virtualValue tlo thi f v C t := by
    rw [emptyZero hv ht]
    exact h0.trans (hA4 C (Set.left_mem_Icc.mpr hf.1.le) ht ht.1)
  have hdec : MonotoneOn (fun t => virtualValue tlo thi f v ∅ t - virtualValue tlo thi f v C t) T := by
    intro s hs t ht hst
    have h := hA5 C ∅ hnon hs ht hst
    dsimp only at h ⊢
    linarith
  have he := monoV hf hv ∅ C hdec
  intro b s hs t ht hst
  have hle := he hs ht hst
  simp only [hv.1 _ hs, hv.1 _ ht, zero_sub, neg_le_neg_iff] at hle
  have eq := le_antisymm (hinc C hs ht hst) hle
  have hp : 0 ≤ v C s := by
    have h := hnon tlo (Set.left_mem_Icc.mpr hf.1.le)
    rw [emptyZero hv (Set.left_mem_Icc.mpr hf.1.le)] at h
    have hd : 0 ≤ derivWithin (v C) T tlo := (hinc C).derivWithin_nonneg
    unfold virtualValue at h
    exact (le_trans (h.trans (sub_le_self _ (mul_nonneg
      (tailPos hf (Set.left_mem_Icc.mpr hf.1.le) hf.1).le hd)))
        (hinc C (Set.left_mem_Icc.mpr hf.1.le) hs hs.1))
  change v b s / v C s ≤ v b t / v C t
  rw [← eq]
  exact div_le_div_of_nonneg_right (hinc b hs ht hst) hp
