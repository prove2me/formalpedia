-- Prove2me | solution 1 for OtterAMM.TwoSided.section_6_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T00:02:34.106272+00:00
-- url     : https://prove2.me/submissions/d26d8464-e9fc-41d7-89ad-7a1a7c77868f

import Mathlib
import Definitions.hex_d9.hex_f5.Def_OtterAMM_TwoSided_Curve
import Definitions.hex_d0.hex_54.Def_OtterAMM_TwoSided_Model
import Definitions.hex_a2.hex_1a.Def_OtterAMM_TwoSided_VCG
import Definitions.hex_4d.hex_de.Def_OtterAMM_TwoSided_Otter

namespace OtterFact8

open OtterAMM.TwoSided

theorem hasDerivAt_σ0 (C : PricingCurve) : 0 < C.σ0 ∧ HasDerivAt C.F C.σ0 0 := by
  obtain ⟨s, hs, hd⟩ := C.A3
  have : C.σ0 = s := hd.deriv
  rw [this]
  exact ⟨hs, hd⟩

theorem mem_dom (C : PricingCurve) {p : ℝ} (hp : 0 ≤ p) : p ∈ Set.Ioi (-C.b) := by
  have := C.b_pos
  simp only [Set.mem_Ioi]
  linarith

/-- Concavity and `F'(0) = σ0`: increments of `F` on `[0, ∞)` are at most `σ0` per unit. -/
theorem F_incr_le (C : PricingCurve) {p p' : ℝ} (hp : 0 ≤ p) (hpp : p ≤ p') :
    C.F p' - C.F p ≤ C.σ0 * (p' - p) := by
  obtain ⟨hσ, hd⟩ := hasDerivAt_σ0 C
  rcases eq_or_lt_of_le hpp with rfl | hlt
  · simp
  have h0 : (0 : ℝ) ∈ Set.Ioi (-C.b) := mem_dom C le_rfl
  have hslope : ∀ y : ℝ, 0 < y → (C.F y - C.F 0) / (y - 0) ≤ C.σ0 := by
    intro y hy
    have := C.A2_concave.slope_le_of_hasDerivAt h0 (mem_dom C hy.le) hy hd
    rwa [slope_def_field] at this
  have key : (C.F p' - C.F p) / (p' - p) ≤ C.σ0 := by
    rcases eq_or_lt_of_le hp with rfl | hp0
    · exact hslope p' hlt
    · exact (C.A2_concave.slope_anti_adjacent h0 (mem_dom C (hp.trans hpp)) hp0 hlt).trans
        (hslope p hp0)
  have hpos : 0 < p' - p := sub_pos.mpr hlt
  rw [div_le_iff₀ hpos] at key
  linarith

theorem curveY_eq (C : PricingCurve) (M : ℝ) :
    curveY C M = fun y => C.σ0 * y + (C.F (max y M - M) - C.σ0 * (max y M - M)) := by
  funext y
  simp only [curveY, spotExtend]
  split_ifs with h
  · rw [max_eq_right h, sub_self, C.A1]; ring
  · rw [max_eq_left (le_of_not_ge h)]; ring

theorem curveY_of_le (C : PricingCurve) {M y : ℝ} (h : y ≤ M) : curveY C M y = C.σ0 * y := by
  simp [curveY, spotExtend, h]

theorem curveY_strictMono (C : PricingCurve) (M : ℝ) :
    StrictMonoOn (curveY C M) (Set.Ici 0) := by
  have hσ := (hasDerivAt_σ0 C).1
  intro y hy y' hy' hlt
  simp only [Set.mem_Ici] at hy hy'
  simp only [curveY, spotExtend]
  split_ifs with h1 h2 h2
  · exact mul_lt_mul_of_pos_left hlt hσ
  · have : C.F 0 < C.F (y' - M) :=
      C.A2_strictMono (mem_dom C le_rfl) (mem_dom C (by linarith)) (by linarith)
    rw [C.A1] at this
    nlinarith
  · exact absurd (hlt.le.trans h2) h1
  · have : C.F (y - M) < C.F (y' - M) :=
      C.A2_strictMono (mem_dom C (by linarith)) (mem_dom C (by linarith)) (by linarith)
    linarith

theorem curveY_oneSided (C : PricingCurve) {M : ℝ} (hM : 0 ≤ M) :
    IsOneSidedCurve (curveY C M) := by
  obtain ⟨hσ, hd⟩ := hasDerivAt_σ0 C
  set h : ℝ → ℝ := fun p => C.F p - C.σ0 * p with hh
  set φ : ℝ → ℝ := fun y => max y M - M with hφ
  have hφ0 : ∀ y, 0 ≤ φ y := fun y => by simp [hφ]
  have heq : curveY C M = fun y => C.σ0 * y + h (φ y) := curveY_eq C M
  refine ⟨?_, curveY_strictMono C M, ?_, ?_, ?_⟩
  · rw [heq]
    have hcont : ContinuousOn h (Set.Ici 0) :=
      (C.A2_continuous.mono (fun p hp => mem_dom C hp)).sub (continuousOn_const.mul continuousOn_id)
    have hφc : Continuous φ := (continuous_id.max continuous_const).sub continuous_const
    exact (continuousOn_const.mul continuousOn_id).add
      (hcont.comp hφc.continuousOn (fun y _ => hφ0 y))
  · rw [heq]
    have himg : φ '' Set.Ici 0 = Set.Ici 0 := by
      ext p
      simp only [Set.mem_image, Set.mem_Ici]
      constructor
      · rintro ⟨y, -, rfl⟩; exact hφ0 y
      · intro hp
        exact ⟨p + M, by linarith, by simp [hφ, max_eq_left (by linarith : M ≤ p + M)]⟩
    have hlinv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun p : ℝ => C.σ0 * p) := by
      simpa [smul_eq_mul] using (convexOn_id (convex_Ici (0 : ℝ))).smul hσ.le
    have hcc : ConcaveOn ℝ (Set.Ici 0) h :=
      (C.A2_concave.subset (fun p hp => mem_dom C hp) (convex_Ici 0)).sub hlinv
    have hanti : AntitoneOn h (Set.Ici 0) := by
      intro p hp p' hp' hpp
      have := F_incr_le C hp hpp
      simp only [hh]
      linarith
    have hφconv : ConvexOn ℝ (Set.Ici 0) φ :=
      ((convexOn_id (convex_Ici 0)).sup (convexOn_const M (convex_Ici 0))).sub
        (concaveOn_const M (convex_Ici 0))
    have hcomp : ConcaveOn ℝ (Set.Ici 0) (h ∘ φ) := by
      refine ConcaveOn.comp_convexOn ?_ hφconv ?_
      · rw [himg]; exact hcc
      · rw [himg]; exact hanti
    have hlinc : ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun p : ℝ => C.σ0 * p) := by
      simpa [smul_eq_mul] using (concaveOn_id (convex_Ici (0 : ℝ))).smul hσ.le
    exact hlinc.add hcomp
  · simp [curveY, spotExtend, hM]
  · refine ⟨C.σ0, hσ, ?_⟩
    rcases eq_or_lt_of_le hM with rfl | hMpos
    · have hd' : HasDerivWithinAt C.F C.σ0 (Set.Ici 0) 0 := hd.hasDerivWithinAt
      apply hd'.congr_of_mem (fun y hy => ?_) (Set.mem_Ici.mpr le_rfl)
      simp only [Set.mem_Ici] at hy
      simp only [curveY, spotExtend]
      split_ifs with h1
      · have : y = 0 := le_antisymm h1 hy
        subst this; simp [C.A1]
      · simp
    · have hlin : HasDerivAt (fun y => C.σ0 * y) C.σ0 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul C.σ0
      apply (hlin.congr_of_eventuallyEq ?_).hasDerivWithinAt
      filter_upwards [Iio_mem_nhds hMpos] with y hy
      exact curveY_of_le C (le_of_lt hy)


open OtterAMM.TwoSided in
theorem fact8 (C : PricingCurve) (sel : SelRule) (hsel : sel.Admissible)
    (S : Finset Ident) (rep : Ident → Report) (hrep : ValidOn S rep)
    (hdom : SellYDominated C S rep) :
    C.ρ0 * DX C S rep ≤ ∑ i ∈ sellYs S rep, (otter C sel S rep i).2 := by
  have hσ := (hasDerivAt_σ0 C).1
  set M := C.ρ0 * DX C S rep with hMdef
  set T := sellYs S rep with hT
  set G := curveY C M with hG
  set a := askOf rep with ha
  set q := budgetOf rep with hq
  have hDX : 0 ≤ DX C S rep := by
    unfold DX
    refine Finset.sum_nonneg (fun j hj => ?_)
    have hjS : j ∈ S := (Finset.mem_filter.mp hj).1
    split_ifs
    · exact (hrep j hjS).2
    · exact le_rfl
  have hM : 0 ≤ M := mul_nonneg (by simp [PricingCurve.ρ0, hσ.le]) hDX
  have hGc : IsOneSidedCurve G := curveY_oneSided C hM
  have hTS : ∀ i ∈ T, i ∈ S ∧ (rep i).dir = Dir.sellY := fun i hi => Finset.mem_filter.mp hi
  have haq : ∀ i ∈ T, 0 ≤ a i ∧ 0 ≤ q i := fun i hi => hrep i (hTS i hi).1
  set y := sel G T a q with hy
  have hmax : IsMaxTotalWelfareMax G T a q y := hsel G T a q hGc haq
  have hsum : ∑ i ∈ T, (otter C sel S rep i).2 = ∑ i ∈ T, y i := by
    refine Finset.sum_congr rfl (fun i hi => ?_)
    obtain ⟨hiS, hdir⟩ := hTS i hi
    simp only [otter, hiS, if_true, hdom, hdir, vcgAlloc]
    rfl
  rw [hsum]
  by_contra hlt
  push Not at hlt
  set Y := ∑ i ∈ T, y i with hYdef
  have hfeas := hmax.1.1
  have hY0 : 0 ≤ Y := Finset.sum_nonneg (fun i hi => (hfeas i hi).1)
  -- some spot-eligible bid is below its budget
  have hex : ∃ i ∈ T, a i ≤ C.σ0 ∧ y i < q i := by
    by_contra hne
    push Not at hne
    have : DY C S rep ≤ Y := by
      unfold DY
      refine Finset.sum_le_sum (fun i hi => ?_)
      split_ifs with h
      · exact hne i hi h
      · exact (hfeas i hi).1
    linarith
  obtain ⟨i, hiT, hai, hyi⟩ := hex
  set ε := min (q i - y i) (M - Y) with hε
  have hεpos : 0 < ε := lt_min (by linarith) (by linarith)
  set y' := Function.update y i (y i + ε) with hy'
  have hY' : ∑ j ∈ T, y' j = Y + ε := by
    rw [hy', Finset.sum_update_of_mem hiT, hYdef, ← Finset.add_sum_erase T y hiT,
      Finset.sdiff_singleton_eq_erase]
    ring
  have hAY' : ∑ j ∈ T, a j * y' j = ∑ j ∈ T, a j * y j + a i * ε := by
    have : ∀ j, a j * y' j = Function.update (fun j => a j * y j) i (a i * (y i + ε)) j := by
      intro j
      by_cases hji : j = i
      · subst hji; simp [hy']
      · simp [hy', hji]
    simp_rw [this]
    rw [Finset.sum_update_of_mem hiT, ← Finset.add_sum_erase T (fun j => a j * y j) hiT,
      Finset.sdiff_singleton_eq_erase]
    ring
  have hfeas' : Feas T q y' := by
    intro j hj
    by_cases hji : j = i
    · subst hji
      simp only [hy', Function.update_self]
      constructor
      · linarith [(hfeas j hj).1]
      · linarith [min_le_left (q j - y j) (M - Y)]
    · simp only [hy', Function.update_of_ne hji]
      exact hfeas j hj
  have hSW : SW G T a y ≤ SW G T a y' := by
    have h1 : G Y = C.σ0 * Y := curveY_of_le C (by linarith)
    have h2 : G (Y + ε) = C.σ0 * (Y + ε) :=
      curveY_of_le C (by linarith [min_le_right (q i - y i) (M - Y)])
    simp only [SW, hY', hAY', ← hYdef, h1, h2]
    nlinarith
  have hbdd : BddAbove ((SW G T a) '' {z | Feas T q z}) := by
    refine ⟨G (∑ j ∈ T, q j), ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have hz0 : 0 ≤ ∑ j ∈ T, z j := Finset.sum_nonneg (fun j hj => (hz j hj).1)
    have hzq : ∑ j ∈ T, z j ≤ ∑ j ∈ T, q j := Finset.sum_le_sum (fun j hj => (hz j hj).2)
    have hmono : G (∑ j ∈ T, z j) ≤ G (∑ j ∈ T, q j) :=
      hGc.2.1.monotoneOn hz0 (hz0.trans hzq) hzq
    have ha0 : 0 ≤ ∑ j ∈ T, a j * z j :=
      Finset.sum_nonneg (fun j hj => mul_nonneg (haq j hj).1 (hz j hj).1)
    simp only [SW]
    linarith
  have hle : SW G T a y' ≤ W G T a q := le_csSup hbdd ⟨y', hfeas', rfl⟩
  have hwm' : IsWelfareMax G T a q y' :=
    ⟨hfeas', le_antisymm hle (hmax.1.2 ▸ hSW)⟩
  have := hmax.2 y' hwm'
  rw [hY'] at this
  linarith

/-- Dropping bid `i` from a welfare maximizer is feasible for `S ∖ {i}`, so the Clarke pivot
payment is at most `G(Y*) − G(Y* − y*_i)`. -/
theorem comp_le (G : ℝ → ℝ) (hG : IsOneSidedCurve G) (sel : SelRule) (hsel : sel.Admissible)
    (T : Finset Ident) (a q : Ident → ℝ) (haq : ∀ i ∈ T, 0 ≤ a i ∧ 0 ≤ q i) (i : Ident)
    (hi : i ∈ T) :
    vcgComp sel G T a q i ≤ G (vcgTotal sel G T a q) -
      G (vcgTotal sel G T a q - vcgAlloc sel G T a q i) := by
  have hmax := hsel G T a q hG haq
  have hfeas := hmax.1.1
  set y := sel G T a q with hy
  set U := T.erase i with hU
  have hUT : ∀ j ∈ U, j ∈ T := fun j hj => Finset.mem_of_mem_erase hj
  have hbdd : BddAbove ((SW G U a) '' {z | Feas U q z}) := by
    refine ⟨G (∑ j ∈ U, q j), ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have hz0 : 0 ≤ ∑ j ∈ U, z j := Finset.sum_nonneg (fun j hj => (hz j hj).1)
    have hzq : ∑ j ∈ U, z j ≤ ∑ j ∈ U, q j := Finset.sum_le_sum (fun j hj => (hz j hj).2)
    have hmono : G (∑ j ∈ U, z j) ≤ G (∑ j ∈ U, q j) :=
      hG.2.1.monotoneOn hz0 (hz0.trans hzq) hzq
    have ha0 : 0 ≤ ∑ j ∈ U, a j * z j :=
      Finset.sum_nonneg (fun j hj => mul_nonneg (haq j (hUT j hj)).1 (hz j hj).1)
    simp only [SW]
    linarith
  have hfU : Feas U q y := fun j hj => hfeas j (hUT j hj)
  have hle : SW G U a y ≤ W G U a q := le_csSup hbdd ⟨y, hfU, rfl⟩
  have hsum : ∑ j ∈ U, y j = vcgTotal sel G T a q - vcgAlloc sel G T a q i := by
    simp only [hU, vcgTotal, vcgAlloc, ← hy]
    rw [Finset.sum_erase_eq_sub hi]
  simp only [SW, hsum] at hle
  simp only [vcgComp, vcgAlloc, ← hy] at hle ⊢
  linarith

/-- Concavity with `G 0 = 0`: `Y·(G Y − G (Y − t)) ≤ t·G Y` for `0 ≤ t ≤ Y`. -/
theorem concave_incr (G : ℝ → ℝ) (hG : IsOneSidedCurve G) {t Y : ℝ} (ht : 0 ≤ t)
    (htY : t ≤ Y) : Y * (G Y - G (Y - t)) ≤ t * G Y := by
  rcases eq_or_lt_of_le (ht.trans htY) with hY | hY
  · subst hY
    have : t = 0 := le_antisymm htY ht
    subst this; simp
  have hc := hG.2.2.1.2 (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hY.le)
    (div_nonneg ht hY.le) (sub_nonneg.mpr ((div_le_one hY).mpr htY)) (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, hG.2.2.2.1] at hc
  have h1 : (1 - t / Y) * Y = Y - t := by field_simp
  rw [h1] at hc
  have h2 : Y * ((1 - t / Y) * G Y) = Y * G Y - t * G Y := by field_simp
  nlinarith

theorem sum_comp_le (G : ℝ → ℝ) (hG : IsOneSidedCurve G) (sel : SelRule) (hsel : sel.Admissible)
    (T : Finset Ident) (a q : Ident → ℝ) (haq : ∀ i ∈ T, 0 ≤ a i ∧ 0 ≤ q i) :
    ∑ i ∈ T, vcgComp sel G T a q i ≤ G (vcgTotal sel G T a q) := by
  have hfeas := (hsel G T a q hG haq).1.1
  set Y := vcgTotal sel G T a q with hYdef
  have hy0 : ∀ i ∈ T, 0 ≤ vcgAlloc sel G T a q i := fun i hi => (hfeas i hi).1
  have hyY : ∀ i ∈ T, vcgAlloc sel G T a q i ≤ Y := fun i hi =>
    Finset.single_le_sum hy0 hi
  have hY0 : 0 ≤ Y := Finset.sum_nonneg hy0
  rcases eq_or_lt_of_le hY0 with hY | hY
  · have hz : ∀ i ∈ T, vcgAlloc sel G T a q i = 0 := by
      intro i hi; exact le_antisymm (hY ▸ hyY i hi) (hy0 i hi)
    calc ∑ i ∈ T, vcgComp sel G T a q i ≤ ∑ i ∈ T, (0 : ℝ) := by
          refine Finset.sum_le_sum (fun i hi => ?_)
          have := comp_le G hG sel hsel T a q haq i hi
          rw [hz i hi, sub_zero, sub_self] at this
          exact this
      _ = G Y := by rw [Finset.sum_const_zero, ← hY, hG.2.2.2.1]
  · have key : Y * ∑ i ∈ T, vcgComp sel G T a q i ≤ Y * G Y := by
      rw [Finset.mul_sum]
      calc ∑ i ∈ T, Y * vcgComp sel G T a q i
          ≤ ∑ i ∈ T, vcgAlloc sel G T a q i * G Y := by
            refine Finset.sum_le_sum (fun i hi => ?_)
            have h1 := comp_le G hG sel hsel T a q haq i hi
            have h2 := concave_incr G hG (hy0 i hi) (hyY i hi)
            nlinarith
        _ = Y * G Y := by rw [← Finset.sum_mul]; rfl
    exact le_of_mul_le_mul_left key hY

end OtterFact8

open OtterAMM.TwoSided in
theorem solution (C : PricingCurve) (sel : SelRule) (hsel : sel.Admissible)
    (S : Finset Ident) (rep : Ident → Report) (hrep : ValidOn S rep)
    (hdom : SellYDominated C S rep) :
    (∑ i ∈ sellYs S rep, (otter C sel S rep i).1) ≤
        curveY C (C.ρ0 * DX C S rep) (∑ i ∈ sellYs S rep, (otter C sel S rep i).2) ∧
      curveY C (C.ρ0 * DX C S rep) (∑ i ∈ sellYs S rep, (otter C sel S rep i).2) =
        DX C S rep + C.F ((∑ i ∈ sellYs S rep, (otter C sel S rep i).2) - C.ρ0 * DX C S rep) ∧
      0 ≤ DX C S rep + C.F ((∑ i ∈ sellYs S rep, (otter C sel S rep i).2) - C.ρ0 * DX C S rep) -
        (∑ i ∈ sellYs S rep, (otter C sel S rep i).1) := by
  have hσ := (OtterFact8.hasDerivAt_σ0 C).1
  set M := C.ρ0 * DX C S rep with hMdef
  set T := sellYs S rep with hT
  set G := curveY C M with hG
  have hDX : 0 ≤ DX C S rep := by
    unfold DX
    refine Finset.sum_nonneg (fun j hj => ?_)
    have hjS : j ∈ S := (Finset.mem_filter.mp hj).1
    split_ifs
    · exact (hrep j hjS).2
    · exact le_rfl
  have hM : 0 ≤ M := mul_nonneg (by simp [PricingCurve.ρ0, hσ.le]) hDX
  have hGc : IsOneSidedCurve G := OtterFact8.curveY_oneSided C hM
  have hTS : ∀ i ∈ T, i ∈ S ∧ (rep i).dir = Dir.sellY := fun i hi => Finset.mem_filter.mp hi
  have haq : ∀ i ∈ T, 0 ≤ askOf rep i ∧ 0 ≤ budgetOf rep i := fun i hi => hrep i (hTS i hi).1
  have hQM : M ≤ ∑ i ∈ T, (otter C sel S rep i).2 := OtterFact8.fact8 C sel hsel S rep hrep hdom
  have hP : ∑ i ∈ T, (otter C sel S rep i).1 = ∑ i ∈ T, vcgComp sel G T (askOf rep) (budgetOf rep) i := by
    refine Finset.sum_congr rfl (fun i hi => ?_)
    obtain ⟨hiS, hdir⟩ := hTS i hi
    simp only [otter, hiS, if_true, hdom, hdir]
    rfl
  have hQ : ∑ i ∈ T, (otter C sel S rep i).2 = vcgTotal sel G T (askOf rep) (budgetOf rep) := by
    refine Finset.sum_congr rfl (fun i hi => ?_)
    obtain ⟨hiS, hdir⟩ := hTS i hi
    simp only [otter, hiS, if_true, hdom, hdir]
    rfl
  have h1 : ∑ i ∈ T, (otter C sel S rep i).1 ≤ G (∑ i ∈ T, (otter C sel S rep i).2) := by
    rw [hP, hQ]
    exact OtterFact8.sum_comp_le G hGc sel hsel T (askOf rep) (budgetOf rep) haq
  have hσM : C.σ0 * M = DX C S rep := by
    simp only [hMdef, PricingCurve.ρ0]
    field_simp
  have h2 : G (∑ i ∈ T, (otter C sel S rep i).2) =
      DX C S rep + C.F ((∑ i ∈ T, (otter C sel S rep i).2) - M) := by
    simp only [hG, curveY, spotExtend]
    split_ifs with h
    · have : ∑ i ∈ T, (otter C sel S rep i).2 = M := le_antisymm h hQM
      rw [this, sub_self, C.A1, add_zero, hσM]
    · rw [hσM]
  refine ⟨h1, h2, ?_⟩
  rw [← h2]
  linarith
