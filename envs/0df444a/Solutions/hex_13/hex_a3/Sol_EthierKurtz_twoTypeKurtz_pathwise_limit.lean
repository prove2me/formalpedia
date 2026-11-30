-- Prove2me | solution 1 for EthierKurtz.twoTypeKurtz_pathwise_limit
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T12:42:57.920046+00:00
-- url     : https://prove2.me/submissions/de582a77-d654-4c65-86c0-66ca2df1db1f

import Definitions.hex_fb.hex_91.Def_EthierKurtz_twoTypeKurtzPath
import Definitions.hex_6e.hex_4c.Def_EthierKurtz_feedbackClock
import Definitions.hex_74.hex_b8.Def_EthierKurtz_twoTypeMode

set_option autoImplicit false

-- ===== part A =====

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal

namespace K2cPriv
open EthierKurtz

noncomputable def lamS (rate : Fin 2 → ℝ) (s : TwoTypeKurtzState) (r : Fin 2) : ℝ :=
  rate r * twoTypeKurtzCoord s.pop r
noncomputable def holdS (rate : Fin 2 → ℝ) (s : TwoTypeKurtzState) (r : Fin 2) : ℝ≥0∞ :=
  if 0 < lamS rate s r then ENNReal.ofReal (s.resid r / lamS rate s r) else ⊤
noncomputable def winS (rate : Fin 2 → ℝ) (s : TwoTypeKurtzState) : Fin 2 :=
  if holdS rate s 0 ≤ holdS rate s 1 then 0 else 1

lemma step_frozen (rate : Fin 2 → ℝ) (g : Fin 2 → ℕ → ℝ) (k : Fin 2 → ℕ → ℕ × ℕ)
    (s : TwoTypeKurtzState) (h : holdS rate s 0 = ⊤ ∧ holdS rate s 1 = ⊤) :
    twoTypeKurtzStep rate g k s = {s with time := ⊤} := by
  unfold twoTypeKurtzStep
  exact if_pos h

lemma step_fire (rate : Fin 2 → ℝ) (g : Fin 2 → ℕ → ℝ) (k : Fin 2 → ℕ → ℕ × ℕ)
    (s : TwoTypeKurtzState) (h : ¬ (holdS rate s 0 = ⊤ ∧ holdS rate s 1 = ⊤)) :
    twoTypeKurtzStep rate g k s =
      { time := s.time + holdS rate s (winS rate s)
        pop := if winS rate s = 0 then
            (s.pop.1 - 1 + (k (winS rate s) (s.cnt (winS rate s))).1,
             s.pop.2 + (k (winS rate s) (s.cnt (winS rate s))).2)
          else (s.pop.1 + (k (winS rate s) (s.cnt (winS rate s))).1,
             s.pop.2 - 1 + (k (winS rate s) (s.cnt (winS rate s))).2)
        cnt := fun r => if r = winS rate s then s.cnt r + 1 else s.cnt r
        resid := fun r => if r = winS rate s then g r (s.cnt r + 1)
          else s.resid r - lamS rate s r * (holdS rate s (winS rate s)).toReal } := by
  unfold twoTypeKurtzStep
  exact if_neg h


lemma coord_nonneg (p : ℕ × ℕ) (r : Fin 2) : 0 ≤ twoTypeKurtzCoord p r := by
  unfold twoTypeKurtzCoord; split_ifs <;> positivity

lemma lamS_nonneg {rate : Fin 2 → ℝ} (hrate : ∀ r, 0 < rate r) (s : TwoTypeKurtzState) (r : Fin 2) :
    0 ≤ lamS rate s r := mul_nonneg (hrate r).le (coord_nonneg _ _)

lemma holdS_ne_top_iff (rate : Fin 2 → ℝ) (s : TwoTypeKurtzState) (r : Fin 2) :
    holdS rate s r ≠ ⊤ ↔ 0 < lamS rate s r := by
  unfold holdS; split_ifs with h <;> simp [h]

lemma winS_cases (rate : Fin 2 → ℝ) (s : TwoTypeKurtzState) : winS rate s = 0 ∨ winS rate s = 1 := by
  unfold winS; split_ifs <;> simp

lemma win_le (rate : Fin 2 → ℝ) (s : TwoTypeKurtzState) (r : Fin 2) :
    holdS rate s (winS rate s) ≤ holdS rate s r := by
  unfold winS
  split_ifs with h
  · fin_cases r
    · exact le_rfl
    · exact h
  · fin_cases r
    · exact (not_le.mp h).le
    · exact le_rfl

lemma win_ne_top (rate : Fin 2 → ℝ) (s : TwoTypeKurtzState)
    (h : ¬ (holdS rate s 0 = ⊤ ∧ holdS rate s 1 = ⊤)) : holdS rate s (winS rate s) ≠ ⊤ := by
  intro htop
  apply h
  constructor
  · exact top_le_iff.mp (htop ▸ win_le rate s 0)
  · exact top_le_iff.mp (htop ▸ win_le rate s 1)

lemma win_toReal (rate : Fin 2 → ℝ) (s : TwoTypeKurtzState) (r : Fin 2) (hr : 0 < lamS rate s r)
    (hres : 0 ≤ s.resid r) : (holdS rate s r).toReal = s.resid r / lamS rate s r := by
  unfold holdS; rw [if_pos hr, ENNReal.toReal_ofReal (div_nonneg hres hr.le)]

/-- `lam * Δ ≤ resid` for the winning holding time. -/
lemma lam_mul_le (rate : Fin 2 → ℝ) (hrate : ∀ r, 0 < rate r) (s : TwoTypeKurtzState) (r : Fin 2)
    (hres : 0 ≤ s.resid r) :
    lamS rate s r * (holdS rate s (winS rate s)).toReal ≤ s.resid r := by
  rcases (lamS_nonneg hrate s r).lt_or_eq with hpos | hz
  · have hne : holdS rate s r ≠ ⊤ := (holdS_ne_top_iff rate s r).mpr hpos
    have h1 := ENNReal.toReal_mono hne (win_le rate s r)
    rw [win_toReal rate s r hpos hres] at h1
    calc lamS rate s r * (holdS rate s (winS rate s)).toReal
        ≤ lamS rate s r * (s.resid r / lamS rate s r) := mul_le_mul_of_nonneg_left h1 hpos.le
      _ = s.resid r := by field_simp
  · rw [← hz]; simpa using hres

noncomputable def Aw (g : Fin 2 → ℕ → ℝ) (r : Fin 2) (c : ℕ) : ℝ := ∑ i ∈ Finset.range c, g r i

noncomputable def Sw (k : Fin 2 → ℕ → ℕ × ℕ) (r a : Fin 2) (c : ℕ) : ℝ :=
  ∑ i ∈ Finset.range c, ((if a = 0 then ((k r i).1 : ℝ) else ((k r i).2 : ℝ)) -
    (if a = r then 1 else 0))

section SM
variable {z₀ : ℕ × ℕ} {rate : Fin 2 → ℝ} {g : Fin 2 → ℕ → ℝ} {k : Fin 2 → ℕ → ℕ × ℕ}

lemma st_succ (j : ℕ) : twoTypeKurtzState z₀ rate g k (j + 1) =
    twoTypeKurtzStep rate g k (twoTypeKurtzState z₀ rate g k j) := rfl

lemma inv_all (hrate : ∀ r, 0 < rate r) (hg : ∀ r i, 0 < g r i) (j : ℕ) :
    (∀ r, 0 ≤ (twoTypeKurtzState z₀ rate g k j).resid r ∧
      (twoTypeKurtzState z₀ rate g k j).resid r ≤ g r ((twoTypeKurtzState z₀ rate g k j).cnt r)) ∧
    (∀ a, twoTypeKurtzCoord (twoTypeKurtzState z₀ rate g k j).pop a =
      twoTypeKurtzCoord z₀ a + ∑ r, Sw k r a ((twoTypeKurtzState z₀ rate g k j).cnt r)) := by
  induction j with
  | zero =>
    refine ⟨fun r => ⟨(hg r 0).le, le_rfl⟩, fun a => ?_⟩
    simp [twoTypeKurtzState, Sw]
  | succ j ih =>
    obtain ⟨ihr, ihp⟩ := ih
    set s := twoTypeKurtzState z₀ rate g k j with hs
    rw [st_succ]
    by_cases hfz : holdS rate s 0 = ⊤ ∧ holdS rate s 1 = ⊤
    · rw [step_frozen rate g k s hfz]
      exact ⟨ihr, ihp⟩
    · rw [step_fire rate g k s hfz]
      have hwpos : 0 < lamS rate s (winS rate s) :=
        (holdS_ne_top_iff rate s _).mp (win_ne_top rate s hfz)
      refine ⟨fun r => ?_, fun a => ?_⟩
      · dsimp only
        split_ifs with hr
        · exact ⟨(hg r _).le, le_rfl⟩
        · refine ⟨?_, ?_⟩
          · linarith [lam_mul_le rate hrate s r (ihr r).1]
          · have : 0 ≤ lamS rate s r * (holdS rate s (winS rate s)).toReal :=
              mul_nonneg (lamS_nonneg hrate s r) ENNReal.toReal_nonneg
            linarith [(ihr r).2]
      · have hcoordpos : 0 < twoTypeKurtzCoord s.pop (winS rate s) := by
          have := hwpos; unfold lamS at this
          exact pos_of_mul_pos_right this (hrate _).le
        have ihpa := ihp a
        rcases winS_cases rate s with hw | hw <;>
        · rw [hw] at hcoordpos ⊢
          simp only [twoTypeKurtzCoord] at hcoordpos ihpa ⊢
          fin_cases a <;>
          · simp only [Fin.sum_univ_two, Sw] at ihpa ⊢
            simp [Finset.sum_range_succ] at hcoordpos ihpa ⊢
            first
            | (rw [Nat.cast_sub (by omega)]; push_cast; linarith)
            | (push_cast; linarith)


lemma time_le_succ (j : ℕ) :
    (twoTypeKurtzState z₀ rate g k j).time ≤ (twoTypeKurtzState z₀ rate g k (j + 1)).time := by
  rw [st_succ]
  by_cases hfz : holdS rate (twoTypeKurtzState z₀ rate g k j) 0 = ⊤ ∧
      holdS rate (twoTypeKurtzState z₀ rate g k j) 1 = ⊤
  · rw [step_frozen rate g k _ hfz]; exact le_top
  · rw [step_fire rate g k _ hfz]; exact le_self_add

lemma time_mono : Monotone (fun j => (twoTypeKurtzState z₀ rate g k j).time) :=
  monotone_nat_of_le_succ time_le_succ

lemma not_frozen_of_ne_top (j : ℕ) (h : (twoTypeKurtzState z₀ rate g k (j + 1)).time ≠ ⊤) :
    ¬ (holdS rate (twoTypeKurtzState z₀ rate g k j) 0 = ⊤ ∧
      holdS rate (twoTypeKurtzState z₀ rate g k j) 1 = ⊤) := by
  intro hfz; apply h; rw [st_succ, step_frozen rate g k _ hfz]

lemma integral_const_on (f : ℝ → ℝ) (a b c : ℝ) (hab : a ≤ b) (h : ∀ x ∈ Ico a b, f x = c) :
    ∫ x in a..b, f x = c * (b - a) := by
  have hae : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ b := by
    rw [ae_iff]; simp
  rw [intervalIntegral.integral_congr_ae (g := fun _ => c)]
  · simp [mul_comm]
  · filter_upwards [hae] with x hx hmem
    rw [uIoc_of_le hab] at hmem
    exact h x ⟨hmem.1.le, lt_of_le_of_ne hmem.2 hx⟩

lemma ii_of_bdd (f : ℝ → ℝ) (hf : Measurable f) (a b B : ℝ) (hB : ∀ s ∈ uIcc a b, |f s| ≤ B) :
    IntervalIntegrable f volume a b := by
  refine (intervalIntegrable_const (c := B)).mono_fun' hf.aestronglyMeasurable ?_
  refine ae_restrict_of_forall_mem measurableSet_uIoc (fun s hs => ?_)
  simpa [Real.norm_eq_abs] using hB s (uIoc_subset_uIcc hs)

section Path
variable (hne : ∀ u : ℝ≥0, ∃ j, (u : ℝ≥0∞) < (twoTypeKurtzState z₀ rate g k j).time)
include hne

noncomputable def Jf (t : ℝ≥0) : ℕ := Nat.find (hne t) - 1

lemma Jf_succ (t : ℝ≥0) : Jf hne t + 1 = Nat.find (hne t) := by
  have : Nat.find (hne t) ≠ 0 := by
    intro h0; rw [Nat.find_eq_zero] at h0; simp [twoTypeKurtzState] at h0
  unfold Jf; omega

lemma Jf_spec (t : ℝ≥0) : (twoTypeKurtzState z₀ rate g k (Jf hne t)).time ≤ t ∧
    (t : ℝ≥0∞) < (twoTypeKurtzState z₀ rate g k (Jf hne t + 1)).time := by
  constructor
  · have := Nat.find_min (hne t) (show Jf hne t < Nat.find (hne t) by rw [← Jf_succ hne t]; omega)
    exact not_lt.mp this
  · rw [Jf_succ hne t]; exact Nat.find_spec (hne t)

lemma Jf_eq (t : ℝ≥0) (j : ℕ) (h1 : (twoTypeKurtzState z₀ rate g k j).time ≤ t)
    (h2 : (t : ℝ≥0∞) < (twoTypeKurtzState z₀ rate g k (j + 1)).time) : Jf hne t = j := by
  have : Nat.find (hne t) = j + 1 := by
    rw [Nat.find_eq_iff]
    exact ⟨h2, fun n hn => not_lt.mpr ((time_mono (by omega : n ≤ j)).trans h1)⟩
  have := Jf_succ hne t
  omega

lemma Jf_mono : Monotone (Jf hne) := by
  intro t t' htt'
  have : Nat.find (hne t) ≤ Nat.find (hne t') :=
    Nat.find_mono (fun n hn => lt_of_le_of_lt (by exact_mod_cast htt') hn)
  unfold Jf; omega

lemma path_eq (t : ℝ≥0) :
    twoTypeKurtzPath z₀ rate g k t = (twoTypeKurtzState z₀ rate g k (Jf hne t)).pop := by
  unfold twoTypeKurtzPath; rw [dif_pos hne]; rfl

/-- The unscaled path coordinate as a function of real time. -/
noncomputable def Zr (r : Fin 2) (s : ℝ) : ℝ :=
  twoTypeKurtzCoord (twoTypeKurtzPath z₀ rate g k s.toNNReal) r

lemma Zr_eq (r : Fin 2) (s : ℝ) :
    Zr (z₀ := z₀) (rate := rate) (g := g) (k := k) r s =
      twoTypeKurtzCoord (twoTypeKurtzState z₀ rate g k (Jf hne s.toNNReal)).pop r := by
  unfold Zr; rw [path_eq hne]

omit hne in
lemma Zr_nonneg (r : Fin 2) (s : ℝ) : 0 ≤ Zr (z₀ := z₀) (rate := rate) (g := g) (k := k) r s :=
  coord_nonneg _ _

lemma Zr_measurable (r : Fin 2) : Measurable (Zr (z₀ := z₀) (rate := rate) (g := g) (k := k) r) := by
  have hm : Monotone (fun s : ℝ => Jf hne s.toNNReal) :=
    (Jf_mono hne).comp (fun a b hab => Real.toNNReal_le_toNNReal hab)
  have : (Zr (z₀ := z₀) (rate := rate) (g := g) (k := k) r) =
      (fun j => twoTypeKurtzCoord (twoTypeKurtzState z₀ rate g k j).pop r) ∘
        (fun s : ℝ => Jf hne s.toNNReal) := by
    funext s; exact Zr_eq hne r s
  rw [this]
  exact measurable_from_nat.comp hm.measurable

lemma Zr_bdd (r : Fin 2) (T : ℝ) : ∃ B, ∀ s ≤ T, |Zr (z₀ := z₀) (rate := rate) (g := g) (k := k) r s| ≤ B := by
  refine ⟨∑ j ∈ Finset.range (Jf hne T.toNNReal + 1),
    twoTypeKurtzCoord (twoTypeKurtzState z₀ rate g k j).pop r, fun s hs => ?_⟩
  rw [abs_of_nonneg (Zr_nonneg r s), Zr_eq hne]
  apply Finset.single_le_sum (f := fun j => twoTypeKurtzCoord (twoTypeKurtzState z₀ rate g k j).pop r)
    (fun j _ => coord_nonneg _ _)
  rw [Finset.mem_range]
  have := Jf_mono hne (Real.toNNReal_le_toNNReal hs)
  omega

lemma Zr_ii (r : Fin 2) (a b : ℝ) :
    IntervalIntegrable (Zr (z₀ := z₀) (rate := rate) (g := g) (k := k) r) volume a b := by
  obtain ⟨B, hB⟩ := Zr_bdd hne r (max a b)
  exact ii_of_bdd _ (Zr_measurable hne r) a b B (fun s hs => hB s hs.2)

lemma Zr_rcont (r : Fin 2) (s : ℝ) :
    ContinuousWithinAt (Zr (z₀ := z₀) (rate := rate) (g := g) (k := k) r) (Ici s) s := by
  refine (continuousWithinAt_const (b := Zr (z₀ := z₀) (rate := rate) (g := g) (k := k) r s)).congr_of_eventuallyEq ?_ rfl
  · set j := Jf hne s.toNNReal
    obtain ⟨h1, h2⟩ := Jf_spec hne s.toNNReal
    have hcont : Continuous (fun y : ℝ => ((y.toNNReal : ℝ≥0) : ℝ≥0∞)) :=
      ENNReal.continuous_coe.comp continuous_real_toNNReal
    have hopen : {y : ℝ | ((y.toNNReal : ℝ≥0) : ℝ≥0∞) < (twoTypeKurtzState z₀ rate g k (j + 1)).time}
        ∈ 𝓝 s := (isOpen_Iio.preimage hcont).mem_nhds h2
    filter_upwards [nhdsWithin_le_nhds hopen, self_mem_nhdsWithin] with y hy hys
    rw [Zr_eq hne, Zr_eq hne]
    congr 3
    apply Jf_eq hne y.toNNReal j _ hy
    refine h1.trans ?_
    exact_mod_cast Real.toNNReal_le_toNNReal hys

lemma Zr_eq_on (r : Fin 2) (j : ℕ) (s : ℝ) (h0 : 0 ≤ s)
    (h1 : (twoTypeKurtzState z₀ rate g k j).time ≤ ENNReal.ofReal s)
    (h2 : ENNReal.ofReal s < (twoTypeKurtzState z₀ rate g k (j + 1)).time) :
    Zr (z₀ := z₀) (rate := rate) (g := g) (k := k) r s =
      twoTypeKurtzCoord (twoTypeKurtzState z₀ rate g k j).pop r := by
  rw [Zr_eq hne, Jf_eq hne s.toNNReal j h1 h2]

lemma Lam_inv (hrate : ∀ r, 0 < rate r) (hg : ∀ r i, 0 < g r i) (r : Fin 2) (j : ℕ)
    (hj : (twoTypeKurtzState z₀ rate g k j).time ≠ ⊤) :
    rate r * ∫ s in (0 : ℝ)..(twoTypeKurtzState z₀ rate g k j).time.toReal,
        Zr (z₀ := z₀) (rate := rate) (g := g) (k := k) r s =
      Aw g r ((twoTypeKurtzState z₀ rate g k j).cnt r + 1) -
        (twoTypeKurtzState z₀ rate g k j).resid r := by
  induction j with
  | zero => simp [twoTypeKurtzState, Aw]
  | succ j ih =>
    set s := twoTypeKurtzState z₀ rate g k j with hs
    have hfz := not_frozen_of_ne_top j hj
    have htj : s.time ≠ ⊤ := ne_top_of_le_ne_top hj (time_le_succ j)
    have hwne := win_ne_top rate s hfz
    have hwpos : 0 < lamS rate s (winS rate s) := (holdS_ne_top_iff rate s _).mp hwne
    have hres := (inv_all (k := k) (z₀ := z₀) hrate hg j).1
    have htime : (twoTypeKurtzState z₀ rate g k (j + 1)).time = s.time + holdS rate s (winS rate s) := by
      rw [st_succ, step_fire rate g k s hfz]
    set Δ := (holdS rate s (winS rate s)).toReal with hΔ
    have hτ : (twoTypeKurtzState z₀ rate g k (j + 1)).time.toReal = s.time.toReal + Δ := by
      rw [htime, ENNReal.toReal_add htj hwne]
    have hΔ0 : 0 ≤ Δ := ENNReal.toReal_nonneg
    have hint : ∫ x in s.time.toReal..(s.time.toReal + Δ),
        Zr (z₀ := z₀) (rate := rate) (g := g) (k := k) r x = twoTypeKurtzCoord s.pop r * Δ := by
      rw [integral_const_on _ _ _ (twoTypeKurtzCoord s.pop r) (by linarith)]
      · ring
      · intro x hx
        apply Zr_eq_on hne r j x (ENNReal.toReal_nonneg.trans hx.1)
        · rw [← ENNReal.ofReal_toReal htj]; exact ENNReal.ofReal_le_ofReal hx.1
        · rw [← ENNReal.ofReal_toReal hj, hτ]
          exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (ENNReal.toReal_nonneg.trans hx.1)).mpr hx.2
    rw [hτ, ← intervalIntegral.integral_add_adjacent_intervals (Zr_ii hne r _ _) (Zr_ii hne r _ _),
      mul_add, ih htj, hint]
    rw [st_succ, step_fire rate g k s hfz]
    dsimp only
    by_cases hr : r = winS rate s
    · subst hr
      rw [if_pos rfl, if_pos rfl]
      have : lamS rate s (winS rate s) * Δ = s.resid (winS rate s) := by
        rw [hΔ, win_toReal rate s _ hwpos (hres _).1]; field_simp
      unfold lamS at this
      simp only [Aw, Finset.sum_range_succ]
      linarith
    · rw [if_neg hr, if_neg hr]
      unfold lamS; ring

lemma repr_at (hrate : ∀ r, 0 < rate r) (hg : ∀ r i, 0 < g r i) (t : ℝ) (ht : 0 ≤ t) :
    (∀ a, Zr (z₀ := z₀) (rate := rate) (g := g) (k := k) a t = twoTypeKurtzCoord z₀ a +
      ∑ r, Sw k r a ((twoTypeKurtzState z₀ rate g k (Jf hne t.toNNReal)).cnt r)) ∧
    ∀ r, Aw g r ((twoTypeKurtzState z₀ rate g k (Jf hne t.toNNReal)).cnt r) ≤
        rate r * ∫ s in (0 : ℝ)..t, Zr (z₀ := z₀) (rate := rate) (g := g) (k := k) r s ∧
      rate r * ∫ s in (0 : ℝ)..t, Zr (z₀ := z₀) (rate := rate) (g := g) (k := k) r s ≤
        Aw g r ((twoTypeKurtzState z₀ rate g k (Jf hne t.toNNReal)).cnt r + 1) := by
  set j := Jf hne t.toNNReal with hj
  set s := twoTypeKurtzState z₀ rate g k j with hs
  obtain ⟨h1, h2⟩ := Jf_spec hne t.toNNReal
  rw [← hj] at h1 h2
  have h1' : s.time ≤ ENNReal.ofReal t := h1
  have h2' : ENNReal.ofReal t < (twoTypeKurtzState z₀ rate g k (j + 1)).time := h2
  have htj : s.time ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h1'
  have hτt : s.time.toReal ≤ t := by
    rw [← ENNReal.ofReal_toReal htj] at h1'
    exact (ENNReal.ofReal_le_ofReal_iff ht).mp h1'
  have hinv := inv_all (k := k) (z₀ := z₀) hrate hg j
  refine ⟨fun a => ?_, fun r => ?_⟩
  · rw [Zr_eq hne, ← hj]; exact hinv.2 a
  · have hint : ∫ x in s.time.toReal..t, Zr (z₀ := z₀) (rate := rate) (g := g) (k := k) r x =
        twoTypeKurtzCoord s.pop r * (t - s.time.toReal) := by
      apply integral_const_on _ _ _ _ hτt
      intro x hx
      apply Zr_eq_on hne r j x (ENNReal.toReal_nonneg.trans hx.1)
      · rw [← ENNReal.ofReal_toReal htj]; exact ENNReal.ofReal_le_ofReal hx.1
      · exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hx.2.le) h2'
    have hsplit : rate r * ∫ x in (0:ℝ)..t, Zr (z₀ := z₀) (rate := rate) (g := g) (k := k) r x =
        Aw g r (s.cnt r + 1) - s.resid r + lamS rate s r * (t - s.time.toReal) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (Zr_ii hne r 0 s.time.toReal)
        (Zr_ii hne r _ _), mul_add, Lam_inv hne hrate hg r j htj, hint]
      unfold lamS; ring
    rw [hsplit]
    have hres := hinv.1 r
    have hlam0 := lamS_nonneg hrate s r
    have hd0 : 0 ≤ t - s.time.toReal := by linarith
    constructor
    · have : Aw g r (s.cnt r + 1) = Aw g r (s.cnt r) + g r (s.cnt r) := by
        simp [Aw, Finset.sum_range_succ]
      have := mul_nonneg hlam0 hd0
      linarith [hres.2]
    · suffices lamS rate s r * (t - s.time.toReal) ≤ s.resid r by linarith
      rcases hlam0.lt_or_eq with hpos | hz
      · have hfz : ¬ (holdS rate s 0 = ⊤ ∧ holdS rate s 1 = ⊤) := by
          intro hfz
          have : holdS rate s r ≠ ⊤ := (holdS_ne_top_iff rate s r).mpr hpos
          fin_cases r
          · exact this hfz.1
          · exact this hfz.2
        have hwne := win_ne_top rate s hfz
        have htime : (twoTypeKurtzState z₀ rate g k (j + 1)).time =
            s.time + holdS rate s (winS rate s) := by
          rw [st_succ, step_fire rate g k s hfz]
        rw [htime, ← ENNReal.ofReal_toReal htj, ← ENNReal.ofReal_toReal hwne,
          ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg] at h2'
        have hlt := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht).mp h2'
        calc lamS rate s r * (t - s.time.toReal)
            ≤ lamS rate s r * (holdS rate s (winS rate s)).toReal :=
              mul_le_mul_of_nonneg_left (by linarith) hlam0
          _ ≤ s.resid r := lam_mul_le rate hrate s r hres.1
      · rw [← hz]; simpa using hres.1

end Path

end SM


lemma pop_zero (rate : Fin 2 → ℝ) (g : Fin 2 → ℕ → ℝ) (k : Fin 2 → ℕ → ℕ × ℕ) (j : ℕ) :
    (twoTypeKurtzState (0, 0) rate g k j).pop = (0, 0) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [st_succ]
    have hfz : holdS rate (twoTypeKurtzState (0, 0) rate g k j) 0 = ⊤ ∧
        holdS rate (twoTypeKurtzState (0, 0) rate g k j) 1 = ⊤ := by
      unfold holdS lamS; rw [ih]; simp [twoTypeKurtzCoord]
    rw [step_frozen rate g k _ hfz]
    exact ih

lemma path_zero (rate : Fin 2 → ℝ) (g : Fin 2 → ℕ → ℝ) (k : Fin 2 → ℕ → ℕ × ℕ) (t : ℝ≥0) :
    twoTypeKurtzPath (0, 0) rate g k t = (0, 0) := by
  unfold twoTypeKurtzPath; split_ifs
  · exact pop_zero rate g k _
  · rfl

end K2cPriv

-- ===== part B =====

open Filter Topology
open scoped NNReal

namespace K2cPriv

lemma uc_nn (f : ℝ≥0 → ℝ) (hf : Continuous f) (U : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, ∀ x y : ℝ, 0 ≤ x → x ≤ U → 0 ≤ y → y ≤ U → |x - y| < ρ →
      |f x.toNNReal - f y.toNNReal| < ε := by
  have hc : Continuous (fun x : ℝ => f x.toNNReal) := hf.comp continuous_real_toNNReal
  have huc := (isCompact_Icc (a := (0:ℝ)) (b := U)).uniformContinuousOn_of_continuous hc.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨ρ, hρ, h⟩ := huc ε hε
  refine ⟨ρ, hρ, fun x y hx0 hxU hy0 hyU hxy => ?_⟩
  have := h x ⟨hx0, hxU⟩ y ⟨hy0, hyU⟩ (by rw [Real.dist_eq]; exact hxy)
  rwa [Real.dist_eq] at this

lemma bd_nn (f : ℝ≥0 → ℝ) (hf : Continuous f) (U : ℝ) :
    ∃ M, ∀ x : ℝ, 0 ≤ x → x ≤ U → |f x.toNNReal| ≤ M := by
  have hc : Continuous (fun x : ℝ => f x.toNNReal) := hf.comp continuous_real_toNNReal
  obtain ⟨M, hM⟩ :=
    (isCompact_Icc (a := (0:ℝ)) (b := U)).exists_bound_of_continuousOn hc.continuousOn
  exact ⟨M, fun x h0 h1 => by simpa [Real.norm_eq_abs] using hM x ⟨h0, h1⟩⟩

lemma ev_large (X : ℝ) : ∀ᶠ n : ℕ in atTop, X < ((n + 1 : ℕ) : ℝ) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop X] with n hn
  push_cast; linarith

set_option maxHeartbeats 1000000 in
theorem renewal (g ξ : ℕ → ℕ → ℝ) (hg : ∀ n i, 0 < g n i) (mb : ℝ) (bA bS : ℝ≥0 → ℝ)
    (hbA : Continuous bA) (hbS : Continuous bS)
    (hA : ∀ U : ℝ≥0, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ u : ℝ≥0, u ≤ U →
      |(∑ i ∈ Finset.range ⌊((n + 1 : ℕ) : ℝ) ^ 2 * u⌋₊, g n i - ((n + 1 : ℕ) : ℝ) ^ 2 * u) /
        (n + 1 : ℕ) - bA u| < ε)
    (hS : ∀ U : ℝ≥0, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ u : ℝ≥0, u ≤ U →
      |(∑ i ∈ Finset.range ⌊((n + 1 : ℕ) : ℝ) ^ 2 * u⌋₊, ξ n i -
        ((n + 1 : ℕ) : ℝ) ^ 2 * u * mb) / (n + 1 : ℕ) - bS u| < ε)
    (K : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (c : ℕ) (θ : ℝ), 0 ≤ θ → θ ≤ K →
      ∑ i ∈ Finset.range c, g n i ≤ ((n + 1 : ℕ) : ℝ) ^ 2 * θ →
      ((n + 1 : ℕ) : ℝ) ^ 2 * θ ≤ ∑ i ∈ Finset.range (c + 1), g n i →
      |(∑ i ∈ Finset.range c, ξ n i) / (n + 1 : ℕ) - ((n + 1 : ℕ) : ℝ) * θ * mb -
        (bS θ.toNNReal - mb * bA θ.toNNReal)| < ε := by
  set ε₁ := ε / (8 * (|mb| + 1)) with hε₁
  have hε₁pos : 0 < ε₁ := by positivity
  set U : ℝ := max K 0 + 2 with hU
  obtain ⟨ρA, hρA, hucA⟩ := uc_nn bA hbA U hε₁pos
  obtain ⟨ρS, hρS, hucS⟩ := uc_nn bS hbS U hε₁pos
  obtain ⟨MA, hMA⟩ := bd_nn bA hbA U
  have hMA0 : 0 ≤ MA := (abs_nonneg _).trans (hMA 0 le_rfl (by positivity))
  set ρ := min ρA ρS
  have hρ : 0 < ρ := lt_min hρA hρS
  filter_upwards [hA U.toNNReal ε₁ hε₁pos, hS U.toNNReal ε₁ hε₁pos, ev_large (MA + ε₁),
    ev_large ((MA + 2 * ε₁ + 1) / ρ), ev_large (4 * |mb| / ε), ev_large (1 / ρ), ev_large 1]
    with n h1 h2 hN1 hN2 hN3 hN4 hN5
  intro c θ hθ0 hθK hlo hhi
  set N : ℝ := ((n + 1 : ℕ) : ℝ) with hNdef
  have hN0 : 0 < N := by linarith
  have hK0 : 0 ≤ K := hθ0.trans hθK
  have hUK : K + 2 ≤ U := by rw [hU]; linarith [le_max_left K 0]
  have hUle : ∀ x : ℝ, x ≤ U → x.toNNReal ≤ U.toNNReal := fun x hx => Real.toNNReal_le_toNNReal hx
  have hmono : ∀ a b : ℕ, a ≤ b → ∑ i ∈ Finset.range a, g n i ≤ ∑ i ∈ Finset.range b, g n i :=
    fun a b hab => Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab)
      (fun i _ _ => (hg n i).le)
  -- step 1
  have hstep1 : (c : ℝ) ≤ N ^ 2 * (K + 1) := by
    by_contra hcon
    push Not at hcon
    have hu₁ : (((K + 1).toNNReal : ℝ≥0) : ℝ) = K + 1 := Real.coe_toNNReal _ (by linarith)
    have hfl : ⌊N ^ 2 * (((K + 1).toNNReal : ℝ≥0) : ℝ)⌋₊ ≤ c := by
      rw [hu₁]
      calc ⌊N ^ 2 * (K + 1)⌋₊ ≤ ⌊(c : ℝ)⌋₊ := Nat.floor_le_floor hcon.le
        _ = c := Nat.floor_natCast c
    have hh := h1 (K + 1).toNNReal (hUle _ (by linarith))
    rw [hu₁] at hh
    have hb := hMA (K + 1) (by linarith) (by linarith)
    have hm := hmono _ _ hfl
    rw [hu₁] at hm
    set A₁ := ∑ i ∈ Finset.range ⌊N ^ 2 * (K + 1)⌋₊, g n i
    have hlow : -MA - ε₁ < (A₁ - N ^ 2 * (K + 1)) / N := by
      have := (abs_lt.mp hh).1; have := (abs_le.mp hb).1; linarith
    rw [lt_div_iff₀ hN0] at hlow
    have h1' : N ^ 2 ≤ N ^ 2 * (K + 1 - θ) :=
      le_mul_of_one_le_right (by positivity) (by linarith)
    have h2' := mul_lt_mul_of_pos_right hN1 hN0
    have e : N ^ 2 * (K + 1 - θ) = N ^ 2 * (K + 1) - N ^ 2 * θ := by ring
    have e' : N ^ 2 = N * N := by ring
    linarith
  -- step 2
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  set u : ℝ := c / N ^ 2 with hu
  have hu0 : 0 ≤ u := by positivity
  have huc : N ^ 2 * u = c := by rw [hu]; field_simp
  have huK : u ≤ K + 1 := by rw [hu, div_le_iff₀ (by positivity)]; linarith
  set u' : ℝ := ((c : ℝ) + 1) / N ^ 2 with hu'
  have hu'0 : 0 ≤ u' := by positivity
  have hu'c : N ^ 2 * u' = ((c + 1 : ℕ) : ℝ) := by rw [hu']; push_cast; field_simp
  have hN1' : 1 ≤ N := by linarith
  have hinvN2 : 1 / N ^ 2 ≤ 1 / N := by
    apply one_div_le_one_div_of_le hN0; nlinarith
  have hinvN : 1 / N < ρ := by rw [div_lt_iff₀ hN0]; rw [div_lt_iff₀ hρ] at hN4; linarith
  have hinvN1 : 1 / N ≤ 1 := by rw [div_le_one hN0]; exact hN1'
  have huu' : u' - u = 1 / N ^ 2 := by rw [hu, hu']; field_simp; ring
  have hu'K : u' ≤ U := by
    have : u' ≤ K + 1 + 1 := by linarith
    linarith
  have hA_u := h1 u.toNNReal (hUle u (by linarith))
  rw [Real.coe_toNNReal _ hu0, huc, Nat.floor_natCast] at hA_u
  have hA_u' := h1 u'.toNNReal (hUle u' hu'K)
  rw [Real.coe_toNNReal _ hu'0, hu'c, Nat.floor_natCast] at hA_u'
  have hbAuu' := hucA u u' hu0 (by linarith) hu'0 hu'K
    (by
      rw [abs_sub_comm, huu', abs_of_pos (by positivity)]
      exact hinvN2.trans_lt (hinvN.trans_le (min_le_left _ _)))
  set x : ℝ := (N ^ 2 * θ - c) / N with hx
  have hxlo : (∑ i ∈ Finset.range c, g n i - c) / N ≤ x :=
    div_le_div_of_nonneg_right (by linarith) hN0.le
  have hxhi : x ≤ (∑ i ∈ Finset.range (c + 1), g n i - ((c + 1 : ℕ) : ℝ)) / N + 1 / N := by
    rw [← add_div]; apply div_le_div_of_nonneg_right _ hN0.le; push_cast; linarith
  have hxb1 : bA u.toNNReal - ε₁ ≤ x := by have := (abs_lt.mp hA_u).1; linarith
  have hxb2 : x ≤ bA u.toNNReal + 2 * ε₁ + 1 / N := by
    have := (abs_lt.mp hA_u').2; have := (abs_lt.mp hbAuu').1; linarith
  -- step 3
  have hMu := hMA u hu0 (by linarith)
  have hxabs : |x| ≤ MA + 2 * ε₁ + 1 := by
    rw [abs_le]; constructor
    · have := (abs_le.mp hMu).1; linarith
    · have := (abs_le.mp hMu).2; linarith
  have hθu : θ - u = x / N := by rw [hx, hu]; field_simp
  have hθuρ : |θ - u| < ρ := by
    rw [hθu, abs_div, abs_of_pos hN0, div_lt_iff₀ hN0]
    rw [div_lt_iff₀ hρ] at hN2
    linarith
  have hbAθ := hucA θ u hθ0 (by linarith) hu0 (by linarith) (hθuρ.trans_le (min_le_left _ _))
  have hbSθ := hucS θ u hθ0 (by linarith) hu0 (by linarith) (hθuρ.trans_le (min_le_right _ _))
  -- step 4
  have hS_u := h2 u.toNNReal (hUle u (by linarith))
  rw [Real.coe_toNNReal _ hu0, huc, Nat.floor_natCast] at hS_u
  have hkey : (∑ i ∈ Finset.range c, ξ n i) / N - N * θ * mb -
      (bS θ.toNNReal - mb * bA θ.toNNReal) =
      ((∑ i ∈ Finset.range c, ξ n i - c * mb) / N - bS u.toNNReal) +
      (bS u.toNNReal - bS θ.toNNReal) + mb * (bA θ.toNNReal - x) := by
    rw [hx]; field_simp; ring
  have hmbN : |mb| / N < ε / 4 := by
    rw [div_lt_iff₀ hN0]; rw [div_lt_iff₀ hε] at hN3; linarith
  have hdiff : |bA θ.toNNReal - x| ≤ 3 * ε₁ + 1 / N := by
    rw [abs_le]; constructor
    · have := (abs_lt.mp hbAθ).1; have : 0 ≤ 1 / N := by positivity
      linarith
    · have := (abs_lt.mp hbAθ).2; have : 0 ≤ 1 / N := by positivity
      linarith
  rw [hkey]
  have e1 : |mb * (bA θ.toNNReal - x)| ≤ |mb| * (3 * ε₁ + 1 / N) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hdiff (abs_nonneg _)
  have e2 : |bS u.toNNReal - bS θ.toNNReal| < ε₁ := by rw [abs_sub_comm]; exact hbSθ
  have e3 : |mb| * (3 * ε₁ + 1 / N) ≤ 3 * |mb| * ε₁ + ε / 4 := by
    have : |mb| * (3 * ε₁ + 1 / N) = 3 * |mb| * ε₁ + |mb| / N := by ring
    linarith
  have e4 : (2 + 3 * |mb|) * ε₁ ≤ 5 * ε / 8 := by
    have h8 : (|mb| + 1) * ε₁ = ε / 8 := by rw [hε₁]; field_simp
    have : (2 + 3 * |mb|) * ε₁ ≤ (5 * (|mb| + 1)) * ε₁ :=
      mul_le_mul_of_nonneg_right (by linarith [abs_nonneg mb]) hε₁pos.le
    linarith
  calc _ ≤ |(∑ i ∈ Finset.range c, ξ n i - c * mb) / N - bS u.toNNReal| +
        |bS u.toNNReal - bS θ.toNNReal| + |mb * (bA θ.toNNReal - x)| := abs_add_three _ _ _
    _ < ε := by linarith

end K2cPriv

-- ===== part C =====

open MeasureTheory Filter Topology Set
open scoped NNReal

namespace K2cPriv
open EthierKurtz

noncomputable def gg (x₀ : ℝ) (β : ℝ≥0 → ℝ) (x : ℝ) : ℝ := (x₀ + β x.toNNReal)⁻¹
noncomputable def Fc (x₀ : ℝ) (β : ℝ≥0 → ℝ) (v : ℝ) : ℝ := ∫ x in (0:ℝ)..v, gg x₀ β x

def NJ (x₀ : ℝ) (β : ℝ≥0 → ℝ) : Prop := ∀ s : ℝ≥0, BddAbove {u : ℝ≥0 | (∀ v ≤ u, 0 < x₀ + β v) ∧
      ∫ v in (0 : ℝ)..(u : ℝ), (x₀ + β v.toNNReal)⁻¹ ≤ (s : ℝ)}

section FC
variable {x₀ : ℝ} {β : ℝ≥0 → ℝ}

lemma fc_eq (hnj : NJ x₀ β) (t : ℝ≥0) : feedbackClock x₀ β t =
    sSup {u : ℝ≥0 | (∀ v ≤ u, 0 < x₀ + β v) ∧ Fc x₀ β u ≤ (t : ℝ)} := by
  unfold NJ at hnj
  unfold feedbackClock; rw [if_pos hnj]; rfl

lemma f_cont (hβ : Continuous β) : Continuous (fun x : ℝ => x₀ + β x.toNNReal) :=
  continuous_const.add (hβ.comp continuous_real_toNNReal)

lemma gg_meas (hβ : Continuous β) : Measurable (gg x₀ β) :=
  (f_cont (x₀ := x₀) hβ).measurable.inv

lemma pos_of_le {v : ℝ} (hv : 0 ≤ v) (hpos : ∀ w : ℝ≥0, (w : ℝ) ≤ v → 0 < x₀ + β w) (x : ℝ)
    (hx : x ≤ v) : 0 < x₀ + β x.toNNReal :=
  hpos _ (by rw [Real.coe_toNNReal']; exact max_le hx hv)

lemma gg_contAt (hβ : Continuous β) (x : ℝ) (hx : 0 < x₀ + β x.toNNReal) :
    ContinuousAt (gg x₀ β) x :=
  ((f_cont (x₀ := x₀) hβ).continuousAt).inv₀ hx.ne'

lemma gg_ii (hβ : Continuous β) {v : ℝ} (hv : 0 ≤ v)
    (hpos : ∀ w : ℝ≥0, (w : ℝ) ≤ v → 0 < x₀ + β w) (a b : ℝ) (ha : a ≤ v) (hb : b ≤ v) :
    IntervalIntegrable (gg x₀ β) volume a b := by
  apply ContinuousOn.intervalIntegrable
  intro x hx
  apply (gg_contAt hβ x (pos_of_le hv hpos x _)).continuousWithinAt
  exact hx.2.trans (max_le ha hb)

lemma Fc_hasDeriv (hβ : Continuous β) {v : ℝ} (hv : 0 ≤ v)
    (hpos : ∀ w : ℝ≥0, (w : ℝ) ≤ v → 0 < x₀ + β w) (x : ℝ) (hx : x ≤ v) :
    HasDerivAt (Fc x₀ β) (gg x₀ β x) x :=
  intervalIntegral.integral_hasDerivAt_right (gg_ii hβ hv hpos 0 x hv hx)
    (gg_meas hβ).stronglyMeasurable.stronglyMeasurableAtFilter
    (gg_contAt hβ x (pos_of_le hv hpos x hx))

lemma Fc_bounds (hβ : Continuous β) {v c C : ℝ} (hv : 0 ≤ v) (hc : 0 < c)
    (hb : ∀ w : ℝ≥0, (w : ℝ) ≤ v → c ≤ x₀ + β w ∧ x₀ + β w ≤ C) (a b : ℝ) (ha : 0 ≤ a)
    (hab : a ≤ b) (hbv : b ≤ v) :
    (b - a) / C ≤ Fc x₀ β b - Fc x₀ β a ∧ Fc x₀ β b - Fc x₀ β a ≤ (b - a) / c := by
  have hpos : ∀ w : ℝ≥0, (w : ℝ) ≤ v → 0 < x₀ + β w := fun w hw => hc.trans_le (hb w hw).1
  have hC : 0 < C := hc.trans_le ((hb 0 (by simpa using hv)).1.trans (hb 0 (by simpa using hv)).2)
  have heq : Fc x₀ β b - Fc x₀ β a = ∫ x in a..b, gg x₀ β x :=
    intervalIntegral.integral_interval_sub_left (gg_ii hβ hv hpos 0 b hv hbv)
      (gg_ii hβ hv hpos 0 a hv (hab.trans hbv))
  rw [heq]
  have hii := gg_ii hβ hv hpos a b (hab.trans hbv) hbv
  have hbx : ∀ x ∈ Icc a b, c ≤ x₀ + β x.toNNReal ∧ x₀ + β x.toNNReal ≤ C := fun x hx =>
    hb _ (by rw [Real.coe_toNNReal _ (ha.trans hx.1)]; exact hx.2.trans hbv)
  constructor
  · have := intervalIntegral.integral_mono_on hab intervalIntegrable_const hii
      (fun x hx => (show (C⁻¹ : ℝ) ≤ gg x₀ β x from
        inv_anti₀ (hc.trans_le (hbx x hx).1) (hbx x hx).2))
    simpa [div_eq_mul_inv] using this
  · have := intervalIntegral.integral_mono_on hab hii intervalIntegrable_const
      (fun x hx => (show gg x₀ β x ≤ c⁻¹ from inv_anti₀ hc (hbx x hx).1))
    simpa [div_eq_mul_inv] using this

lemma sig_ge (hnj : NJ x₀ β) (u : ℝ≥0) (hu : ∀ w ≤ u, 0 < x₀ + β w) (t : ℝ)
    (ht : Fc x₀ β u ≤ t) : (u : ℝ) ≤ feedbackClock x₀ β t.toNNReal := by
  rw [fc_eq hnj]
  have hbdd : BddAbove {u : ℝ≥0 | (∀ v ≤ u, 0 < x₀ + β v) ∧ Fc x₀ β u ≤ (t.toNNReal : ℝ)} :=
    hnj t.toNNReal
  exact_mod_cast le_csSup hbdd ⟨hu, ht.trans (Real.le_coe_toNNReal t)⟩

lemma sig_le (hβ : Continuous β) (hnj : NJ x₀ β) (u : ℝ≥0) (hu : ∀ w ≤ u, 0 < x₀ + β w) (t : ℝ)
    (ht0 : 0 ≤ t) (ht : t < Fc x₀ β u) : (feedbackClock x₀ β t.toNNReal : ℝ) ≤ u := by
  rw [fc_eq hnj]
  have : sSup {u : ℝ≥0 | (∀ v ≤ u, 0 < x₀ + β v) ∧ Fc x₀ β u ≤ (t.toNNReal : ℝ)} ≤ u := by
    apply csSup_le'
    intro w hw
    by_contra hwu
    push Not at hwu
    have hposw : ∀ y : ℝ≥0, (y : ℝ) ≤ (w : ℝ) → 0 < x₀ + β y := fun y hy => hw.1 y (by exact_mod_cast hy)
    have hsub : Fc x₀ β w - Fc x₀ β u = ∫ x in (u : ℝ)..(w : ℝ), gg x₀ β x :=
      intervalIntegral.integral_interval_sub_left (gg_ii hβ w.2 hposw 0 w w.2 le_rfl)
        (gg_ii hβ w.2 hposw 0 u w.2 (by exact_mod_cast hwu.le))
    have hnn : 0 ≤ ∫ x in (u : ℝ)..(w : ℝ), gg x₀ β x := by
      apply intervalIntegral.integral_nonneg (by exact_mod_cast hwu.le)
      intro x hx
      exact (inv_pos.mpr (pos_of_le w.2 hposw x hx.2)).le
    have h2 := hw.2
    rw [Real.coe_toNNReal _ ht0] at h2
    linarith
  exact_mod_cast this

lemma sig_le_zero (hnj : NJ x₀ β) (u : ℝ≥0) (hu : x₀ + β u = 0) (t : ℝ≥0) :
    feedbackClock x₀ β t ≤ u := by
  rw [fc_eq hnj]
  apply csSup_le'
  intro w hw
  by_contra hwu
  push Not at hwu
  have := hw.1 u hwu.le
  linarith

/-- Key estimate along an approximate solution. -/
lemma P1 (hβ : Continuous β) {v c : ℝ} (hv : 0 ≤ v) (hc : 0 < c)
    (hb : ∀ w : ℝ≥0, (w : ℝ) ≤ v → c ≤ x₀ + β w) (s h : ℝ → ℝ) (T δ : ℝ)
    (hs_cont : ContinuousOn s (Icc 0 T)) (hs0 : s 0 = 0) (hs_mono : MonotoneOn s (Icc 0 T))
    (hs_der : ∀ r ∈ Ico 0 T, HasDerivWithinAt s (h r) (Ici r) r)
    (hδ : ∀ r ∈ Icc 0 T, |h r - (x₀ + β (s r).toNNReal)| ≤ δ)
    (t : ℝ) (ht : t ∈ Icc 0 T) (hst : s t ≤ v) : |Fc x₀ β (s t) - t| ≤ δ / c * t := by
  have hpos : ∀ w : ℝ≥0, (w : ℝ) ≤ v → 0 < x₀ + β w := fun w hw => hc.trans_le (hb w hw)
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
  have hsle : ∀ r ∈ Icc 0 t, s r ≤ v := fun r hr =>
    (hs_mono (hsub hr) ⟨ht.1, ht.2⟩ hr.2).trans hst
  have hs0le : ∀ r ∈ Icc 0 t, 0 ≤ s r := fun r hr => by
    have := hs_mono ⟨le_rfl, ht.1.trans ht.2⟩ (hsub hr) hr.1
    rwa [hs0] at this
  have key := norm_image_sub_le_of_norm_deriv_right_le_segment
    (f := fun r => Fc x₀ β (s r) - r) (a := 0) (b := t)
    (f' := fun r => gg x₀ β (s r) * h r - 1) (C := δ / c) ?_ ?_ ?_ t ⟨ht.1, le_rfl⟩
  · simp only [hs0, sub_zero, Real.norm_eq_abs] at key
    have : Fc x₀ β 0 = 0 := by simp [Fc]
    rw [this, sub_zero] at key
    exact key
  · intro r hr
    exact ((Fc_hasDeriv hβ hv hpos (s r) (hsle r hr)).continuousAt.comp_continuousWithinAt
      ((hs_cont.mono hsub) r hr)).sub continuousWithinAt_id
  · intro r hr
    have hr' : r ∈ Ico 0 T := ⟨hr.1, lt_of_lt_of_le hr.2 ht.2⟩
    exact ((Fc_hasDeriv hβ hv hpos (s r) (hsle r (Ico_subset_Icc_self hr))).comp_hasDerivWithinAt r
      (hs_der r hr')).sub (hasDerivWithinAt_id r _)
  · intro r hr
    have hrI := Ico_subset_Icc_self hr
    have hfpos : c ≤ x₀ + β (s r).toNNReal :=
      hb _ (by rw [Real.coe_toNNReal _ (hs0le r hrI)]; exact hsle r hrI)
    have hf0 : 0 < x₀ + β (s r).toNNReal := hc.trans_le hfpos
    rw [Real.norm_eq_abs]
    have : gg x₀ β (s r) * h r - 1 = (h r - (x₀ + β (s r).toNNReal)) / (x₀ + β (s r).toNNReal) := by
      unfold gg; field_simp
    rw [this, abs_div, abs_of_pos hf0]
    have hδr := hδ r (hsub hrI)
    have hδ0 : 0 ≤ δ := (abs_nonneg _).trans hδr
    calc |h r - (x₀ + β (s r).toNNReal)| / (x₀ + β (s r).toNNReal)
        ≤ δ / (x₀ + β (s r).toNNReal) := div_le_div_of_nonneg_right hδr hf0.le
      _ ≤ δ / c := div_le_div_of_nonneg_left hδ0 hc hfpos


lemma pos_bounds (hβ : Continuous β) (v : ℝ) (hv : 0 ≤ v)
    (hpos : ∀ w : ℝ≥0, (w : ℝ) ≤ v → 0 < x₀ + β w) :
    ∃ c C, 0 < c ∧ ∀ w : ℝ≥0, (w : ℝ) ≤ v → c ≤ x₀ + β w ∧ x₀ + β w ≤ C := by
  have hcomp : IsCompact (Icc (0:ℝ) v) := isCompact_Icc
  obtain ⟨xm, hxm, hmin⟩ := hcomp.exists_isMinOn ⟨0, le_rfl, hv⟩ (f_cont (x₀ := x₀) hβ).continuousOn
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn (f_cont (x₀ := x₀) (β := β) hβ).continuousOn
  refine ⟨x₀ + β xm.toNNReal, C, pos_of_le hv hpos xm hxm.2, fun w hw => ?_⟩
  have hwI : (w : ℝ) ∈ Icc (0:ℝ) v := ⟨w.2, hw⟩
  have h1 : x₀ + β xm.toNNReal ≤ x₀ + β (w : ℝ).toNNReal := hmin hwI
  have h2 := hC _ hwI
  simp only [Real.toNNReal_coe, Real.norm_eq_abs] at h1 h2
  exact ⟨h1, (le_abs_self _).trans h2⟩

lemma low_help (hβ : Continuous β) (hnj : NJ x₀ β) {v c C : ℝ} (hv : 0 ≤ v) (hc : 0 < c)
    (hb : ∀ w : ℝ≥0, (w : ℝ) ≤ v → c ≤ x₀ + β w ∧ x₀ + β w ≤ C) (x e t : ℝ) (hx0 : 0 ≤ x)
    (hxv : x ≤ v) (he : 0 ≤ e) (ht : Fc x₀ β x ≤ t + e) :
    x - C * e ≤ feedbackClock x₀ β t.toNNReal := by
  have hC : 0 < C := hc.trans_le ((hb 0 (by simpa using hv)).1.trans (hb 0 (by simpa using hv)).2)
  by_cases hy : x - C * e ≤ 0
  · exact hy.trans (NNReal.coe_nonneg _)
  push Not at hy
  have hy' : x - C * e ≤ x := by nlinarith
  obtain ⟨hl, -⟩ := Fc_bounds hβ hv hc hb (x - C * e) x hy.le hy' hxv
  have hfy : Fc x₀ β (x - C * e) ≤ t := by
    have : (x - (x - C * e)) / C = e := by field_simp; ring
    linarith
  have := sig_ge hnj (x - C * e).toNNReal (fun w hw => (hc.trans_le (hb w (by
      have : (w : ℝ) ≤ x - C * e := by
        have := NNReal.coe_le_coe.mpr hw; rwa [Real.coe_toNNReal _ hy.le] at this
      linarith)).1)) t (by rwa [Real.coe_toNNReal _ hy.le])
  rwa [Real.coe_toNNReal _ hy.le] at this

lemma up_help (hβ : Continuous β) (hnj : NJ x₀ β) {v c C : ℝ} (hv : 0 ≤ v) (hc : 0 < c)
    (hb : ∀ w : ℝ≥0, (w : ℝ) ≤ v → c ≤ x₀ + β w ∧ x₀ + β w ≤ C) (x e t : ℝ) (hx0 : 0 ≤ x)
    (he : 0 < e) (hxv : x + 2 * C * e ≤ v) (ht0 : 0 ≤ t) (ht : t - e ≤ Fc x₀ β x) :
    (feedbackClock x₀ β t.toNNReal : ℝ) ≤ x + 2 * C * e := by
  have hC : 0 < C := hc.trans_le ((hb 0 (by simpa using hv)).1.trans (hb 0 (by simpa using hv)).2)
  have hy0 : 0 ≤ x + 2 * C * e := by positivity
  obtain ⟨hl, -⟩ := Fc_bounds hβ hv hc hb x (x + 2 * C * e) hx0 (by nlinarith) hxv
  have hfy : t < Fc x₀ β (x + 2 * C * e) := by
    have : (x + 2 * C * e - x) / C = 2 * e := by field_simp; ring
    linarith
  have := sig_le hβ hnj (x + 2 * C * e).toNNReal (fun w hw => (hc.trans_le (hb w (by
      have := NNReal.coe_le_coe.mpr hw; rw [Real.coe_toNNReal _ hy0] at this
      linarith)).1)) t ht0 (by rwa [Real.coe_toNNReal _ hy0])
  rwa [Real.coe_toNNReal _ hy0] at this

lemma Fc_zero : Fc x₀ β 0 = 0 := by simp [Fc]

theorem ode_main (hβ : Continuous β) (hf0 : 0 < x₀ + β 0) (hnj : NJ x₀ β)
    (hnt : ∀ τ : ℝ≥0, 0 < τ → x₀ + β τ = 0 → (∀ u < τ, 0 < x₀ + β u) →
      ∀ δ : ℝ≥0, 0 < δ → ∃ u, τ < u ∧ u < τ + δ ∧ x₀ + β u < 0)
    (T : ℝ) (hT : 0 ≤ T) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ s h : ℝ → ℝ, ContinuousOn s (Icc 0 T) → s 0 = 0 → MonotoneOn s (Icc 0 T) →
      (∀ r ∈ Ico 0 T, HasDerivWithinAt s (h r) (Ici r) r) → (∀ r ∈ Icc 0 T, 0 ≤ h r) →
      (∀ r ∈ Icc 0 T, |h r - (x₀ + β (s r).toNNReal)| ≤ δ) →
      ∀ t ∈ Icc 0 T, |s t - feedbackClock x₀ β t.toNNReal| ≤ ε := by
  -- generic facts about admissible `s`
  have IVT : ∀ s : ℝ → ℝ, ContinuousOn s (Icc 0 T) → s 0 = 0 → ∀ t ∈ Icc 0 T, ∀ L, 0 ≤ L →
      L ≤ s t → ∃ t₂ ∈ Icc 0 t, s t₂ = L := by
    intro s hsc hs0 t ht L hL0 hLt
    have := intermediate_value_Icc ht.1 (hsc.mono (Icc_subset_Icc le_rfl ht.2))
      (show L ∈ Icc (s 0) (s t) by rw [hs0]; exact ⟨hL0, hLt⟩)
    obtain ⟨t₂, ht₂, hst₂⟩ := this
    exact ⟨t₂, ht₂, hst₂⟩
  have snn : ∀ s : ℝ → ℝ, s 0 = 0 → MonotoneOn s (Icc 0 T) → ∀ t ∈ Icc 0 T, 0 ≤ s t := by
    intro s hs0 hsm t ht
    have := hsm ⟨le_rfl, hT⟩ ht ht.1; rwa [hs0] at this
  by_cases hA : ∃ v₀ : ℝ≥0, (∀ w ≤ v₀, 0 < x₀ + β w) ∧ T < Fc x₀ β v₀
  · obtain ⟨v₀, hv₀pos, hv₀T⟩ := hA
    set v : ℝ := (v₀ : ℝ) with hvdef
    have hv : 0 ≤ v := v₀.2
    have hpos' : ∀ w : ℝ≥0, (w : ℝ) ≤ v → 0 < x₀ + β w :=
      fun w hw => hv₀pos w (by exact_mod_cast hw)
    obtain ⟨c, C, hc, hb⟩ := pos_bounds hβ v hv hpos'
    have hC : 0 < C := hc.trans_le ((hb 0 (by simpa using hv)).1.trans (hb 0 (by simpa using hv)).2)
    have hFcont : ContinuousOn (Fc x₀ β) (Icc 0 v) := fun x hx =>
      (Fc_hasDeriv hβ hv hpos' x hx.2).continuousAt.continuousWithinAt
    set L := (T + Fc x₀ β v) / 2 with hL
    obtain ⟨v₂, hv₂, hFv₂⟩ := intermediate_value_Icc hv hFcont
      (show L ∈ Icc (Fc x₀ β 0) (Fc x₀ β v) by rw [Fc_zero]; constructor <;> linarith)
    set m := min (L - T) (ε / (2 * C + 1)) with hm
    have hm0 : 0 < m := lt_min (by linarith) (by positivity)
    refine ⟨c * m / (2 * (T + 1)), by positivity, ?_⟩
    intro s h hsc hs0 hsm hsd hh0 hδ t ht
    have hT1 : 0 < T + 1 := by linarith
    have he : ∀ t' ∈ Icc 0 T, c * m / (2 * (T + 1)) / c * t' ≤ m / 2 := by
      intro t' ht'
      have : c * m / (2 * (T + 1)) / c * t' = m / 2 * (t' / (T + 1)) := by field_simp
      rw [this]
      have : t' / (T + 1) ≤ 1 := by rw [div_le_one hT1]; linarith [ht'.2]
      nlinarith
    have hst : s t < v₂ := by
      by_contra hcon
      push Not at hcon
      obtain ⟨t₂, ht₂, hs₂⟩ := IVT s hsc hs0 t ht v₂ hv₂.1 hcon
      have ht₂T : t₂ ∈ Icc 0 T := ⟨ht₂.1, ht₂.2.trans ht.2⟩
      have := P1 hβ hv hc (fun w hw => (hb w hw).1) s h T _ hsc hs0 hsm hsd hδ t₂ ht₂T
        (by rw [hs₂]; exact hv₂.2)
      rw [hs₂, hFv₂] at this
      have h3 := he t₂ ht₂T
      have h4 := (abs_le.mp this).2
      have : m ≤ L - T := min_le_left _ _
      linarith [ht₂T.2]
    have hx0 := snn s hs0 hsm t ht
    have hP := P1 hβ hv hc (fun w hw => (hb w hw).1) s h T _ hsc hs0 hsm hsd hδ t ht
      (hst.le.trans hv₂.2)
    have hPe : |Fc x₀ β (s t) - t| ≤ m / 2 := hP.trans (he t ht)
    have hlow := low_help hβ hnj hv hc hb (s t) (m / 2) t hx0 (hst.le.trans hv₂.2) (by positivity)
      (by linarith [(abs_le.mp hPe).2])
    have hup : (feedbackClock x₀ β t.toNNReal : ℝ) ≤ s t + 2 * C * (m / 2) := by
      by_cases hcase : s t + 2 * C * (m / 2) ≤ v
      · exact up_help hβ hnj hv hc hb (s t) (m / 2) t hx0 (by positivity) hcase ht.1
          (by linarith [(abs_le.mp hPe).1])
      · push Not at hcase
        have := sig_le hβ hnj v₀ hv₀pos t ht.1 (lt_of_le_of_lt ht.2 hv₀T)
        linarith
    have hCm : C * m < ε := by
      have h1 : m ≤ ε / (2 * C + 1) := min_le_right _ _
      have h2 : C * m ≤ C * (ε / (2 * C + 1)) := mul_le_mul_of_nonneg_left h1 hC.le
      have h3 : C * (ε / (2 * C + 1)) < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
      linarith
    rw [abs_le]; constructor <;> nlinarith
  · push Not at hA
    -- the positive prefix
    set P := {v : ℝ≥0 | ∀ w ≤ v, 0 < x₀ + β w} with hP
    have hPbdd : BddAbove P := by
      obtain ⟨B, hB⟩ := hnj T.toNNReal
      refine ⟨B, fun v hv => hB ⟨hv, ?_⟩⟩
      rw [Real.coe_toNNReal _ hT]; exact hA v hv
    have h0P : (0 : ℝ≥0) ∈ P := fun w hw => by rw [nonpos_iff_eq_zero.mp hw]; exact hf0
    set us := sSup P with hus
    have hlt : ∀ w < us, 0 < x₀ + β w := by
      intro w hw
      obtain ⟨v, hv, hwv⟩ := exists_lt_of_lt_csSup ⟨0, h0P⟩ hw
      exact hv w hwv.le
    have hfc : Continuous (fun w : ℝ≥0 => x₀ + β w) := continuous_const.add hβ
    have hcontAt := Metric.continuous_iff.mp hfc
    have hus0 : 0 < us := by
      obtain ⟨ρ, hρ, hρf⟩ := hcontAt 0 _ hf0
      have hmem : (ρ / 2).toNNReal ∈ P := by
        intro w hw
        have hw' : (w : ℝ) ≤ ρ / 2 := by
          have := NNReal.coe_le_coe.mpr hw; rwa [Real.coe_toNNReal _ (by positivity)] at this
        have := hρf w (by
          rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg (NNReal.coe_nonneg w)]; linarith)
        rw [Real.dist_eq] at this
        linarith [(abs_lt.mp this).1]
      have := le_csSup hPbdd hmem
      exact lt_of_lt_of_le (by simpa using hρ) this
    have hfus : x₀ + β us = 0 := by
      apply le_antisymm
      · by_contra hcon
        push Not at hcon
        obtain ⟨ρ, hρ, hρf⟩ := hcontAt us _ hcon
        have hmem : us + (ρ / 2).toNNReal ∈ P := by
          intro w hw
          by_cases hwu : w < us
          · exact hlt w hwu
          · push Not at hwu
            have hw' : (w : ℝ) ≤ us + ρ / 2 := by
              have := NNReal.coe_le_coe.mpr hw
              rwa [NNReal.coe_add, Real.coe_toNNReal _ (by positivity)] at this
            have hwu' : (us : ℝ) ≤ w := by exact_mod_cast hwu
            have := hρf w (by rw [NNReal.dist_eq, abs_of_nonneg (by linarith)]; linarith)
            rw [Real.dist_eq] at this
            linarith [(abs_lt.mp this).1]
        have hle : us + (ρ / 2).toNNReal ≤ us := by rw [hus]; exact le_csSup hPbdd hmem
        have := NNReal.coe_le_coe.mpr hle
        rw [NNReal.coe_add, Real.coe_toNNReal _ (by positivity)] at this
        linarith
      · by_contra hcon
        push Not at hcon
        obtain ⟨ρ, hρ, hρf⟩ := hcontAt us _ (neg_pos.mpr hcon)
        have hus0' : (0 : ℝ) < us := hus0
        set w : ℝ := (us : ℝ) - min ρ us / 2 with hw
        have hmin0 : 0 < min ρ (us : ℝ) := lt_min hρ hus0'
        have hminle : min ρ (us : ℝ) ≤ us := min_le_right _ _
        have hw0 : 0 ≤ w := by rw [hw]; linarith
        have hwlt : w.toNNReal < us := by
          rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hw0]; rw [hw]; linarith
        have := hρf w.toNNReal (by
          rw [NNReal.dist_eq, Real.coe_toNNReal _ hw0, hw]
          rw [abs_of_neg (by linarith)]; linarith [min_le_left ρ (us : ℝ)])
        rw [Real.dist_eq] at this
        have := (abs_lt.mp this).2
        have := hlt _ hwlt
        linarith
    obtain ⟨u₁, hu₁a, hu₁b, hu₁f⟩ := hnt us hus0 hfus hlt (ε / 4).toNNReal (by
      simpa using (by positivity : (0:ℝ) < ε / 4))
    have hu₁a' : (us : ℝ) < u₁ := by exact_mod_cast hu₁a
    have hu₁b' : (u₁ : ℝ) < us + ε / 4 := by
      have := NNReal.coe_lt_coe.mpr hu₁b
      rwa [NNReal.coe_add, Real.coe_toNNReal _ (by positivity)] at this
    have hus0' : (0 : ℝ) < us := hus0
    set m₁ := min (ε / 4) ((us : ℝ) / 2) with hm₁
    have hm₁0 : 0 < m₁ := lt_min (by positivity) (by positivity)
    have hm₁a : m₁ ≤ ε / 4 := min_le_left _ _
    have hm₁b : m₁ ≤ (us : ℝ) / 2 := min_le_right _ _
    set v₁ : ℝ := us - m₁ with hv₁
    set v₁' : ℝ := us - m₁ / 2 with hv₁'
    have hv₁0 : 0 ≤ v₁ := by rw [hv₁]; linarith
    have hv₁'0 : 0 ≤ v₁' := by rw [hv₁']; linarith
    have hpos' : ∀ w : ℝ≥0, (w : ℝ) ≤ v₁' → 0 < x₀ + β w := by
      intro w hw
      apply hlt
      have : (w : ℝ) < us := by rw [hv₁'] at hw; linarith
      exact_mod_cast this
    obtain ⟨c, C, hc, hb⟩ := pos_bounds hβ v₁' hv₁'0 hpos'
    have hC : 0 < C := hc.trans_le ((hb 0 (by simpa using hv₁'0)).1.trans
      (hb 0 (by simpa using hv₁'0)).2)
    set e := ε / (16 * (C + 1)) with he_def
    have he0 : 0 < e := by positivity
    have h2Ce : 2 * C * e ≤ ε / 8 := by
      rw [he_def, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hfu₁ : 0 < -(x₀ + β u₁) := by linarith
    refine ⟨min (-(x₀ + β u₁) / 2) (c * e / (T + 1)), lt_min (by positivity) (by positivity), ?_⟩
    intro s h hsc hs0 hsm hsd hh0 hδ t ht
    set δ := min (-(x₀ + β u₁) / 2) (c * e / (T + 1)) with hδdef
    have hT1 : 0 < T + 1 := by linarith
    have hee : ∀ t' ∈ Icc 0 T, δ / c * t' ≤ e := by
      intro t' ht'
      have h1 : δ ≤ c * e / (T + 1) := min_le_right _ _
      have h2 : δ / c * t' ≤ c * e / (T + 1) / c * t' :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h1 hc.le) ht'.1
      have h3 : c * e / (T + 1) / c * t' = e * (t' / (T + 1)) := by field_simp
      have h4 : t' / (T + 1) ≤ 1 := by rw [div_le_one hT1]; linarith [ht'.2]
      nlinarith
    have hx0 := snn s hs0 hsm t ht
    -- trap
    have htrap : s t < u₁ := by
      by_contra hcon
      push Not at hcon
      obtain ⟨t₂, ht₂, hs₂⟩ := IVT s hsc hs0 t ht u₁ u₁.2 hcon
      have ht₂T : t₂ ∈ Icc 0 T := ⟨ht₂.1, ht₂.2.trans ht.2⟩
      have h1 := hδ t₂ ht₂T
      rw [hs₂, Real.toNNReal_coe] at h1
      have h2 := hh0 t₂ ht₂T
      have h3 : δ ≤ -(x₀ + β u₁) / 2 := min_le_left _ _
      linarith [(abs_le.mp h1).2]
    have hσus : (feedbackClock x₀ β t.toNNReal : ℝ) ≤ us := by
      exact_mod_cast sig_le_zero hnj us hfus t.toNNReal
    have hb' : ∀ w : ℝ≥0, (w : ℝ) ≤ v₁' → c ≤ x₀ + β w := fun w hw => (hb w hw).1
    by_cases hcase : s t ≤ v₁
    · have hP := (P1 hβ hv₁'0 hc hb' s h T δ hsc hs0 hsm hsd hδ t ht
        (by rw [hv₁'] at *; rw [hv₁] at hcase; linarith)).trans (hee t ht)
      have hlow := low_help hβ hnj hv₁'0 hc hb (s t) e t hx0
        (by rw [hv₁'] at *; rw [hv₁] at hcase; linarith) he0.le (by linarith [(abs_le.mp hP).2])
      have hup : (feedbackClock x₀ β t.toNNReal : ℝ) ≤ s t + 2 * C * e + ε / 8 := by
        by_cases hc2 : s t + 2 * C * e ≤ v₁'
        · have := up_help hβ hnj hv₁'0 hc hb (s t) e t hx0 he0 hc2 ht.1
            (by linarith [(abs_le.mp hP).1])
          linarith
        · push Not at hc2
          have : (us : ℝ) ≤ v₁' + ε / 8 := by rw [hv₁']; linarith
          linarith
      have : C * e ≤ ε / 16 := by linarith
      rw [abs_le]; constructor <;> linarith
    · push Not at hcase
      obtain ⟨t₂, ht₂, hs₂⟩ := IVT s hsc hs0 t ht v₁ hv₁0 hcase.le
      have ht₂T : t₂ ∈ Icc 0 T := ⟨ht₂.1, ht₂.2.trans ht.2⟩
      have hP := (P1 hβ hv₁'0 hc hb' s h T δ hsc hs0 hsm hsd hδ t₂ ht₂T
        (by rw [hs₂, hv₁, hv₁']; linarith)).trans (hee t₂ ht₂T)
      rw [hs₂] at hP
      have hlow := low_help hβ hnj hv₁'0 hc hb v₁ e t hv₁0 (by rw [hv₁, hv₁']; linarith) he0.le
        (by linarith [(abs_le.mp hP).2, ht₂.2])
      have : C * e ≤ ε / 16 := by linarith
      rw [abs_le]; constructor
      · rw [hv₁] at hcase; linarith
      · rw [hv₁] at hlow; linarith

end FC

end K2cPriv

-- ===== part D =====

open MeasureTheory Filter Topology Set
open scoped NNReal

namespace K2cPriv

lemma prim_rderiv (f : ℝ → ℝ) (hfm : Measurable f) (hii : ∀ a b, IntervalIntegrable f volume a b)
    (hrc : ∀ x, ContinuousWithinAt f (Ici x) x) (x : ℝ) :
    HasDerivWithinAt (fun u => ∫ s in (0:ℝ)..u, f s) (f x) (Ici x) x :=
  intervalIntegral.integral_hasDerivWithinAt_right (hii 0 x)
    hfm.stronglyMeasurable.stronglyMeasurableAtFilter ((hrc x).mono Ioi_subset_Ici_self)

lemma prim_cont (f : ℝ → ℝ) (hii : ∀ a b, IntervalIntegrable f volume a b) :
    Continuous (fun u => ∫ s in (0:ℝ)..u, f s) :=
  intervalIntegral.continuous_primitive hii 0

/-- Sublinear growth gives an affine upper bound. -/
lemma sublin (β : ℝ≥0 → ℝ) (hβ : Continuous β)
    (hsub : Tendsto (fun u : ℝ≥0 => β u / u) atTop (𝓝 0)) (κ : ℝ) (hκ : 0 < κ) :
    ∃ C, 0 ≤ C ∧ ∀ u : ℝ≥0, β u ≤ κ * u + C := by
  obtain ⟨U₀, hU₀⟩ := eventually_atTop.mp (hsub.eventually (gt_mem_nhds hκ))
  have hc : Continuous (fun x : ℝ => β x.toNNReal) := hβ.comp continuous_real_toNNReal
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := (U₀ + 1 : ℝ≥0))).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun u => ?_⟩
  by_cases hu : U₀ + 1 ≤ u
  · have hpos : (0 : ℝ) < u := by
      have : (0:ℝ≥0) < u := lt_of_lt_of_le (by positivity) hu
      exact_mod_cast this
    have := hU₀ u (le_trans (by simp) hu)
    rw [div_lt_iff₀ hpos] at this
    linarith [le_max_right M 0]
  · push Not at hu
    have := hM (u : ℝ) ⟨u.2, by exact_mod_cast hu.le⟩
    rw [Real.toNNReal_coe, Real.norm_eq_abs] at this
    have : 0 ≤ κ * (u : ℝ) := by positivity
    linarith [le_abs_self (β u), le_max_left M 0]

/-- Non-junk branch of the feedback clock under sublinear growth. -/
lemma NJ_of_sublin (x₀ : ℝ) (β : ℝ≥0 → ℝ) (hβ : Continuous β) (hf0 : 0 < x₀ + β 0)
    (hsub : Tendsto (fun u : ℝ≥0 => β u / u) atTop (𝓝 0)) :
    ∀ s : ℝ≥0, BddAbove {u : ℝ≥0 | (∀ v ≤ u, 0 < x₀ + β v) ∧
      ∫ v in (0 : ℝ)..(u : ℝ), (x₀ + β v.toNNReal)⁻¹ ≤ (s : ℝ)} := by
  obtain ⟨C, hC0, hC⟩ := sublin β hβ hsub 1 one_pos
  set A₀ := x₀ + C with hA₀
  have hA₀pos : 0 < A₀ := by have := hC 0; simp at this; linarith
  intro s
  refine ⟨(A₀ * Real.exp s).toNNReal, fun u hu => ?_⟩
  obtain ⟨hpos, hint⟩ := hu
  have hu0 : (0 : ℝ) ≤ u := u.2
  have hposx : ∀ x ∈ uIcc (0:ℝ) u, 0 < x₀ + β x.toNNReal := by
    intro x hx
    rw [uIcc_of_le hu0] at hx
    apply hpos
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hx.1]; exact hx.2
  have hcont : ContinuousOn (fun x : ℝ => (x₀ + β x.toNNReal)⁻¹) (uIcc 0 u) := by
    intro x hx
    exact ((continuous_const.add (hβ.comp continuous_real_toNNReal)).continuousAt.inv₀
      (hposx x hx).ne').continuousWithinAt
  have hcont2 : ContinuousOn (fun x : ℝ => (A₀ + x)⁻¹) (uIcc 0 u) := by
    intro x hx
    rw [uIcc_of_le hu0] at hx
    exact ((continuous_const.add continuous_id).continuousAt.inv₀
      (by intro h; simp at h; linarith [hx.1])).continuousWithinAt
  have hmono : ∫ x in (0:ℝ)..u, (A₀ + x)⁻¹ ≤ ∫ x in (0:ℝ)..u, (x₀ + β x.toNNReal)⁻¹ := by
    apply intervalIntegral.integral_mono_on hu0 (hcont2.intervalIntegrable) (hcont.intervalIntegrable)
    intro x hx
    have hx' : x ∈ uIcc (0:ℝ) u := by rw [uIcc_of_le hu0]; exact hx
    apply inv_anti₀ (hposx x hx')
    have := hC x.toNNReal
    rw [Real.coe_toNNReal _ hx.1] at this
    linarith
  have hlog : ∫ x in (0:ℝ)..u, (A₀ + x)⁻¹ = Real.log ((A₀ + u) / A₀) := by
    rw [intervalIntegral.integral_comp_add_left (fun x => x⁻¹) A₀, add_zero,
      integral_inv_of_pos hA₀pos (by linarith)]
  have h1 : Real.log ((A₀ + u) / A₀) ≤ s := by linarith
  rw [Real.log_le_iff_le_exp (by positivity), div_le_iff₀ hA₀pos] at h1
  rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity)]
  nlinarith [Real.exp_pos (s : ℝ)]

/-- Variation of constants for the fast mode. -/
lemma fast_formula (a : ℝ) (Y : ℝ → ℝ) (hYm : Measurable Y)
    (hYi : ∀ a b, IntervalIntegrable Y volume a b) (hYc : ∀ x, ContinuousWithinAt Y (Ici x) x)
    (t : ℝ) (ht : 0 ≤ t) :
    Real.exp (a * t) * ∫ s in (0:ℝ)..t, Y s =
      ∫ s in (0:ℝ)..t, Real.exp (a * s) * (Y s + a * ∫ r in (0:ℝ)..s, Y r) := by
  have hQc : Continuous (fun u => ∫ s in (0:ℝ)..u, Y s) := prim_cont Y hYi
  have hQd := prim_rderiv Y hYm hYi hYc
  have hfun_ii : IntervalIntegrable
      (fun s => Real.exp (a * s) * (Y s + a * ∫ r in (0:ℝ)..s, Y r)) volume 0 t := by
    apply IntervalIntegrable.continuousOn_mul
    · exact (hYi 0 t).add (hQc.continuousOn.intervalIntegrable.const_mul a)
    · exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le
    (f := fun u => Real.exp (a * u) * ∫ s in (0:ℝ)..u, Y s)
    (f' := fun s => Real.exp (a * s) * (Y s + a * ∫ r in (0:ℝ)..s, Y r)) ht
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hQc).continuousOn
    (fun x _ => by
      have h1 : HasDerivAt (fun u => Real.exp (a * u)) (Real.exp (a * x) * a) x := by
        have := ((hasDerivAt_id x).const_mul a).exp
        simpa using this
      have h2 := (h1.hasDerivWithinAt (s := Ici x)).mul (hQd x)
      have h3 := h2.mono Ioi_subset_Ici_self
      exact h3.congr_deriv (by ring)) hfun_ii
  rw [this]
  simp

lemma fast_bound (a κ CL t : ℝ) (ha : 0 < a) (ht : 0 ≤ t) (hκ : 0 ≤ κ) (hCL : 0 ≤ CL)
    (V : ℝ → ℝ) (hVi : IntervalIntegrable V volume 0 t)
    (hV : ∀ s ∈ Icc 0 t, |V t - V s| ≤ κ + CL * (t - s)) (hVt : |V t| ≤ κ + CL * t) :
    |V t * Real.exp (-(a * t)) + a * Real.exp (-(a * t)) *
      ∫ s in (0:ℝ)..t, Real.exp (a * s) * (V t - V s)| ≤ κ + CL / a := by
  have hexpc : Continuous (fun s : ℝ => Real.exp (a * s)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hbd_ii : IntervalIntegrable (fun s => Real.exp (a * s) * (κ + CL * (t - s))) volume 0 t :=
    ((hexpc.mul (continuous_const.add (continuous_const.mul
      (continuous_const.sub continuous_id)))).continuousOn).intervalIntegrable
  have hint_le : |∫ s in (0:ℝ)..t, Real.exp (a * s) * (V t - V s)| ≤
      ∫ s in (0:ℝ)..t, Real.exp (a * s) * (κ + CL * (t - s)) := by
    have := intervalIntegral.norm_integral_le_of_norm_le (f := fun s => Real.exp (a * s) * (V t - V s))
      (g := fun s => Real.exp (a * s) * (κ + CL * (t - s))) ht ?_ hbd_ii
    · simpa [Real.norm_eq_abs] using this
    · refine Eventually.of_forall (fun s hs => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (hV s ⟨hs.1.le, hs.2⟩) (Real.exp_pos _).le
  -- compute the bounding integral
  have hcomp : ∫ s in (0:ℝ)..t, Real.exp (a * s) * (κ + CL * (t - s)) =
      (κ / a + CL / a ^ 2) * (Real.exp (a * t) - 1) - CL * t / a := by
    have hF : ∀ x ∈ uIcc (0:ℝ) t, HasDerivAt
        (fun s => Real.exp (a * s) * ((κ + CL * (t - s)) / a + CL / a ^ 2))
        (Real.exp (a * x) * (κ + CL * (t - x))) x := by
      intro x _
      have h1 : HasDerivAt (fun u => Real.exp (a * u)) (Real.exp (a * x) * a) x := by
        have := ((hasDerivAt_id x).const_mul a).exp
        simpa using this
      have h2 : HasDerivAt (fun s => (κ + CL * (t - s)) / a + CL / a ^ 2) (-CL / a) x := by
        have := (((hasDerivAt_id x).const_sub t).const_mul CL).const_add κ
        have := (this.div_const a).add_const (CL / a ^ 2)
        exact this.congr_deriv (by ring)
      refine (h1.mul h2).congr_deriv ?_
      field_simp; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hbd_ii]
    simp only [mul_zero, Real.exp_zero, sub_zero, sub_self, add_zero, one_mul]
    ring
  have hE : Real.exp (-(a * t)) * Real.exp (a * t) = 1 := by
    rw [← Real.exp_add]; simp
  have hEpos : 0 < Real.exp (-(a * t)) := Real.exp_pos _
  have hEle : Real.exp (-(a * t)) ≤ 1 := by
    rw [Real.exp_le_one_iff]; nlinarith
  calc _ ≤ |V t * Real.exp (-(a * t))| + |a * Real.exp (-(a * t)) *
        ∫ s in (0:ℝ)..t, Real.exp (a * s) * (V t - V s)| := abs_add_le _ _
    _ ≤ (κ + CL * t) * Real.exp (-(a * t)) + a * Real.exp (-(a * t)) *
        ((κ / a + CL / a ^ 2) * (Real.exp (a * t) - 1) - CL * t / a) := by
      gcongr
      · rw [abs_mul, abs_of_pos hEpos]
        exact mul_le_mul_of_nonneg_right hVt hEpos.le
      · rw [abs_mul, abs_of_pos (by positivity)]
        rw [← hcomp]
        exact mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = κ + CL / a * (1 - Real.exp (-(a * t))) := by
      rw [show a * Real.exp (-(a * t)) * ((κ / a + CL / a ^ 2) * (Real.exp (a * t) - 1) - CL * t / a)
          = (κ + CL / a) * (Real.exp (-(a * t)) * Real.exp (a * t)) -
            (κ + CL / a) * Real.exp (-(a * t)) - CL * t * Real.exp (-(a * t)) by field_simp, hE]
      ring
    _ ≤ κ + CL / a := by
      have : 0 ≤ CL / a := by positivity
      nlinarith

end K2cPriv

-- ===== part E =====

open MeasureTheory Filter Topology Set
open scoped NNReal

namespace K2cPriv



noncomputable def lin2 (v : Fin 2 → ℝ) (Z : Fin 2 → ℝ → ℝ) (s : ℝ) : ℝ := v 0 * Z 0 s + v 1 * Z 1 s

lemma boot_abstract (T K : ℝ) (φ : ℝ → ℝ) (hφc : ContinuousOn φ (Icc 0 T)) (hφ0 : φ 0 < K)
    (hφm : MonotoneOn φ (Icc 0 T))
    (hstep : ∀ t₁ ∈ Icc 0 T, (∀ s ∈ Icc 0 t₁, φ s ≤ K) → φ t₁ < K) :
    ∀ t ∈ Icc 0 T, φ t < K := by
  intro t ht
  by_contra hcon
  push Not at hcon
  obtain ⟨t₁, ht₁, hφt₁⟩ := intermediate_value_Icc ht.1 (hφc.mono (Icc_subset_Icc le_rfl ht.2))
    (show K ∈ Icc (φ 0) (φ t) from ⟨hφ0.le, hcon⟩)
  have ht₁T : t₁ ∈ Icc 0 T := ⟨ht₁.1, ht₁.2.trans ht.2⟩
  have := hstep t₁ ht₁T (fun s hs => by
    rw [← hφt₁]; exact hφm ⟨hs.1, hs.2.trans ht₁T.2⟩ ht₁T hs.2)
  linarith

lemma int_bound (X : ℝ → ℝ) (T t A : ℝ) (hXi : IntervalIntegrable X volume 0 t) (ht : t ∈ Icc 0 T)
    (hA : 0 ≤ A) (hσ0 : 0 ≤ ∫ s in (0:ℝ)..t, X s)
    (hX : ∀ s ∈ Icc 0 t, X s ≤ A + (∫ s in (0:ℝ)..t, X s) / (2 * (T + 1))) :
    ∫ s in (0:ℝ)..t, X s ≤ 2 * (T + 1) * A := by
  set σ := ∫ s in (0:ℝ)..t, X s
  have h1 : σ ≤ ∫ s in (0:ℝ)..t, (A + σ / (2 * (T + 1))) :=
    intervalIntegral.integral_mono_on ht.1 hXi intervalIntegrable_const hX
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
  have hT1 : 0 < T + 1 := by linarith [ht.1, ht.2]
  have h2 : t * (σ / (2 * (T + 1))) ≤ σ / 2 := by
    rw [show t * (σ / (2 * (T + 1))) = σ / 2 * (t / (T + 1)) by field_simp]
    have : t / (T + 1) ≤ 1 := by rw [div_le_one hT1]; linarith [ht.2]
    have : 0 ≤ σ / 2 := by positivity
    nlinarith
  have h3 : t * A ≤ (T + 1) * A := mul_le_mul_of_nonneg_right (by linarith [ht.2]) hA
  nlinarith


lemma prim_mono (f : ℝ → ℝ) (hii : ∀ a b, IntervalIntegrable f volume a b) (hnn : ∀ x, 0 ≤ f x) :
    Monotone (fun u => ∫ s in (0:ℝ)..u, f s) := by
  intro a b hab
  have := intervalIntegral.integral_add_adjacent_intervals (hii 0 a) (hii a b)
  have h2 : 0 ≤ ∫ s in a..b, f s := intervalIntegral.integral_nonneg hab (fun x _ => hnn x)
  simp only
  linarith

lemma wsum_bound (c0 c1 u0 u1 B : ℝ) (h0 : |u0| ≤ B) (h1 : |u1| ≤ B) :
    |c0 * u0 + c1 * u1| ≤ (|c0| + |c1|) * B := by
  calc |c0 * u0 + c1 * u1| ≤ |c0 * u0| + |c1 * u1| := abs_add_le _ _
    _ = |c0| * |u0| + |c1| * |u1| := by rw [abs_mul, abs_mul]
    _ ≤ |c0| * B + |c1| * B := by gcongr
    _ = (|c0| + |c1|) * B := by ring

lemma ifs_simp_helper : ¬((0:Fin 2) = 1) ∧ ¬((1:Fin 2) = 0) := by decide

set_option maxHeartbeats 1000000 in
theorem core
    (rate : Fin 2 → ℝ) (hrate : ∀ i, 0 < rate i) (m : Matrix (Fin 2) (Fin 2) ℝ)
    (ν μ : Fin 2 → ℝ) (η : ℝ) (hη : 0 < η) (hνpos : ∀ i, 0 < ν i) (hμsign : μ 0 * μ 1 < 0)
    (hν : ∀ i, ∑ j : Fin 2, rate i * (m i j - if i = j then 1 else 0) * ν j = 0)
    (hμ : ∀ i, ∑ j : Fin 2, rate i * (m i j - if i = j then 1 else 0) * μ j = -η * μ i)
    (G : Fin 2 → Fin 2 → ℝ≥0 → ℝ) (hG : ∀ r a, Continuous (G r a))
    (cc : Fin 2 → ℝ)
    (hcc0 : cc 0 = rate 0 * μ 1 / (ν 0 * μ 1 - μ 0 * ν 1))
    (hcc1 : cc 1 = -(rate 1 * μ 0 / (ν 0 * μ 1 - μ 0 * ν 1)))
    (β γ : ℝ≥0 → ℝ)
    (hβ : ∀ u : ℝ≥0, β u = ∑ a : Fin 2, ν a * ∑ r : Fin 2, G r a (Real.toNNReal (cc r * u)))
    (hγ : ∀ u : ℝ≥0, γ u = ∑ a : Fin 2, μ a * ∑ r : Fin 2, G r a (Real.toNNReal (cc r * u)))
    (x₀ w₀ : ℝ) (hx₀ : 0 ≤ x₀)
    (hsub : Tendsto (fun u : ℝ≥0 => β u / u) atTop (𝓝 0))
    (Zh : ℕ → Fin 2 → ℝ → ℝ) (zh0 : ℕ → Fin 2 → ℝ)
    (hZi : ∀ n r a b, IntervalIntegrable (Zh n r) volume a b)
    (hZ0 : ∀ n r x, 0 ≤ Zh n r x)
    (hx0lim : Tendsto (fun n => ν 0 * zh0 n 0 + ν 1 * zh0 n 1) atTop (𝓝 x₀))
    (hw0lim : Tendsto (fun n => μ 0 * zh0 n 0 + μ 1 * zh0 n 1) atTop (𝓝 w₀))
    (hdrv : ∀ K ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t : ℝ, 0 ≤ t →
      (∀ r, rate r * ∫ s in (0:ℝ)..t, Zh n r s ≤ K) → ∀ a,
      |Zh n a t - zh0 n a - ∑ r : Fin 2, (((n + 1 : ℕ) : ℝ) * (rate r * ∫ s in (0:ℝ)..t, Zh n r s) *
        (m r a - if a = r then 1 else 0) + G r a (rate r * ∫ s in (0:ℝ)..t, Zh n r s).toNNReal)| < ε)
    (T : ℝ) (hT : 0 ≤ T) :
    ∃ L₀ BX : ℝ, ∀ τ > 0, ∀ᶠ n in atTop, ∀ t ∈ Icc 0 T,
      0 ≤ ∫ s in (0:ℝ)..t, lin2 ν (Zh n) s ∧ ∫ s in (0:ℝ)..t, lin2 ν (Zh n) s ≤ L₀ ∧
      lin2 ν (Zh n) t ≤ BX ∧
      |lin2 ν (Zh n) t - (x₀ + β (∫ s in (0:ℝ)..t, lin2 ν (Zh n) s).toNNReal)| < τ ∧
      |lin2 μ (Zh n) t + (∫ s in (0:ℝ)..t, ((n + 1 : ℕ) : ℝ) * η * lin2 μ (Zh n) s) -
        (w₀ + γ (∫ s in (0:ℝ)..t, lin2 ν (Zh n) s).toNNReal)| < τ := by
  have hne01 := ifs_simp_helper.1
  have hne10 := ifs_simp_helper.2
  -- algebraic consequences of the eigen-relations
  have hν0 : (m 0 0 - 1) * ν 0 + m 0 1 * ν 1 = 0 := by
    have h := hν 0
    simp only [Fin.sum_univ_two, Fin.isValue, if_true, hne01, if_false, sub_zero] at h
    have h' : rate 0 * ((m 0 0 - 1) * ν 0 + m 0 1 * ν 1) = 0 := by linear_combination h
    exact (mul_eq_zero.mp h').resolve_left (hrate 0).ne'
  have hν1 : m 1 0 * ν 0 + (m 1 1 - 1) * ν 1 = 0 := by
    have h := hν 1
    simp only [Fin.sum_univ_two, Fin.isValue, if_true, hne10, if_false, sub_zero] at h
    have h' : rate 1 * (m 1 0 * ν 0 + (m 1 1 - 1) * ν 1) = 0 := by linear_combination h
    exact (mul_eq_zero.mp h').resolve_left (hrate 1).ne'
  have hμ0 : rate 0 * ((m 0 0 - 1) * μ 0 + m 0 1 * μ 1) = -η * μ 0 := by
    have h := hμ 0
    simp only [Fin.sum_univ_two, Fin.isValue, if_true, hne01, if_false, sub_zero] at h
    linear_combination h
  have hμ1 : rate 1 * (m 1 0 * μ 0 + (m 1 1 - 1) * μ 1) = -η * μ 1 := by
    have h := hμ 1
    simp only [Fin.sum_univ_two, Fin.isValue, if_true, hne10, if_false, sub_zero] at h
    linear_combination h
  set d := ν 0 * μ 1 - μ 0 * ν 1 with hd_def
  have hν0p := hνpos 0
  have hν1p := hνpos 1
  have hd : d ≠ 0 := by
    rcases mul_neg_iff.mp hμsign with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · have : d < 0 := by rw [hd_def]; nlinarith
      exact this.ne
    · have : 0 < d := by rw [hd_def]; nlinarith
      exact this.ne'
  have hcc : 0 < cc 0 ∧ 0 < cc 1 := by
    rw [hcc0, hcc1]
    have hr0 := hrate 0
    have hr1 := hrate 1
    rcases mul_neg_iff.mp hμsign with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · have : d < 0 := by rw [hd_def]; nlinarith
      exact ⟨div_pos_of_neg_of_neg (by nlinarith) this,
        neg_pos.mpr (div_neg_of_pos_of_neg (by nlinarith) this)⟩
    · have : 0 < d := by rw [hd_def]; nlinarith
      exact ⟨div_pos (by nlinarith) this, neg_pos.mpr (div_neg_of_neg_of_pos (by nlinarith) this)⟩
  -- continuity of β
  have hβc : Continuous β := by
    have : β = fun u : ℝ≥0 => ∑ a : Fin 2, ν a * ∑ r : Fin 2, G r a (Real.toNNReal (cc r * u)) :=
      funext hβ
    rw [this]
    fun_prop
  -- constants
  have hT1 : 0 < T + 1 := by linarith
  obtain ⟨C₁, hC₁0, hC₁⟩ := sublin β hβc hsub (1 / (2 * (T + 1))) (by positivity)
  obtain ⟨L₀, hL₀⟩ : ∃ x, x = 2 * (T + 1) * (x₀ + 2 + C₁) := ⟨_, rfl⟩
  have hL₀0 : 0 ≤ L₀ := by rw [hL₀]; positivity
  obtain ⟨K, hK⟩ : ∃ x, x = (cc 0 + cc 1) * L₀ + 2 := ⟨_, rfl⟩
  have hK2 : 2 ≤ K := by have := mul_nonneg (add_pos hcc.1 hcc.2).le hL₀0; linarith
  obtain ⟨M00, hM00⟩ := bd_nn (G 0 0) (hG 0 0) (K + 1)
  obtain ⟨M01, hM01⟩ := bd_nn (G 0 1) (hG 0 1) (K + 1)
  obtain ⟨M10, hM10⟩ := bd_nn (G 1 0) (hG 1 0) (K + 1)
  obtain ⟨M11, hM11⟩ := bd_nn (G 1 1) (hG 1 1) (K + 1)
  obtain ⟨MG, hMG⟩ : ∃ x, x = |M00| + |M01| + |M10| + |M11| := ⟨_, rfl⟩
  have hMG0 : 0 ≤ MG := by rw [hMG]; positivity
  have hsumM : |M00| ≤ MG ∧ |M01| ≤ MG ∧ |M10| ≤ MG ∧ |M11| ≤ MG := by
    have := abs_nonneg M00; have := abs_nonneg M01; have := abs_nonneg M10
    have := abs_nonneg M11
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (rw [hMG]; linarith)
  have hMGb : ∀ r a, ∀ x : ℝ, 0 ≤ x → x ≤ K + 1 → |G r a x.toNNReal| ≤ MG := by
    intro r a x h0 h1
    fin_cases r <;> fin_cases a
    · exact (hM00 x h0 h1).trans ((le_abs_self _).trans hsumM.1)
    · exact (hM01 x h0 h1).trans ((le_abs_self _).trans hsumM.2.1)
    · exact (hM10 x h0 h1).trans ((le_abs_self _).trans hsumM.2.2.1)
    · exact (hM11 x h0 h1).trans ((le_abs_self _).trans hsumM.2.2.2)
  obtain ⟨νs, hνs⟩ : ∃ x, x = |ν 0| + |ν 1| := ⟨_, rfl⟩
  obtain ⟨μs, hμs⟩ : ∃ x, x = |μ 0| + |μ 1| := ⟨_, rfl⟩
  have hνs0 : 0 ≤ νs := by rw [hνs]; positivity
  have hμs0 : 0 ≤ μs := by rw [hμs]; positivity
  obtain ⟨MB, hMB⟩ : ∃ x, x = νs * (2 * MG) := ⟨_, rfl⟩
  obtain ⟨MC, hMC⟩ : ∃ x, x = μs * (2 * MG) := ⟨_, rfl⟩
  have hMB0 : 0 ≤ MB := by rw [hMB]; positivity
  have hMC0 : 0 ≤ MC := by rw [hMC]; positivity
  obtain ⟨νmin, hνmin⟩ : ∃ x, x = min (ν 0) (ν 1) := ⟨_, rfl⟩
  have hνmin0 : 0 < νmin := by rw [hνmin]; exact lt_min hν0p hν1p
  obtain ⟨κY, hκY⟩ : ∃ x, x = μs / νmin := ⟨_, rfl⟩
  have hκY0 : 0 ≤ κY := by rw [hκY]; positivity
  obtain ⟨BX, hBX⟩ : ∃ x, x = x₀ + 2 + MB := ⟨_, rfl⟩
  have hBX0 : 0 ≤ BX := by rw [hBX]; positivity
  obtain ⟨BQ, hBQ⟩ : ∃ x, x = κY * BX + |w₀| + 2 + MC := ⟨_, rfl⟩
  have hBQ0 : 0 ≤ BQ := by rw [hBQ]; positivity
  obtain ⟨κQ, hκQ⟩ : ∃ x, x = (rate 0 * ν 1 + rate 1 * ν 0) / |d| := ⟨_, rfl⟩
  have hκQ0 : 0 ≤ κQ := by rw [hκQ]; have := hrate 0; have := hrate 1; positivity
  refine ⟨L₀, BX, fun τ hτ => ?_⟩
  obtain ⟨τ₁, hτ₁⟩ : ∃ x, x = min τ 1 := ⟨_, rfl⟩
  have hτ₁0 : 0 < τ₁ := by rw [hτ₁]; exact lt_min hτ one_pos
  have hτ₁τ : τ₁ ≤ τ := by rw [hτ₁]; exact min_le_left _ _
  have hτ₁1 : τ₁ ≤ 1 := by rw [hτ₁]; exact min_le_right _ _
  obtain ⟨τ', hτ'⟩ : ∃ x, x = τ₁ / (4 * (νs + μs + 1)) := ⟨_, rfl⟩
  have hτ'0 : 0 < τ' := by rw [hτ']; positivity
  have hνsτ' : νs * τ' ≤ τ₁ / 4 := by
    have h1 : νs * τ' ≤ (νs + μs + 1) * τ' := mul_le_mul_of_nonneg_right (by linarith only [hμs0]) hτ'0.le
    have h2 : (νs + μs + 1) * τ' = τ₁ / 4 := by rw [hτ']; field_simp
    linarith only [h1, h2]
  have hμsτ' : μs * τ' ≤ τ₁ / 4 := by
    have h1 : μs * τ' ≤ (νs + μs + 1) * τ' := mul_le_mul_of_nonneg_right (by linarith only [hνs0]) hτ'0.le
    have h2 : (νs + μs + 1) * τ' = τ₁ / 4 := by rw [hτ']; field_simp
    linarith only [h1, h2]
  obtain ⟨ρ00, hρ00, hu00⟩ := uc_nn (G 0 0) (hG 0 0) (K + 1) hτ'0
  obtain ⟨ρ01, hρ01, hu01⟩ := uc_nn (G 0 1) (hG 0 1) (K + 1) hτ'0
  obtain ⟨ρ10, hρ10, hu10⟩ := uc_nn (G 1 0) (hG 1 0) (K + 1) hτ'0
  obtain ⟨ρ11, hρ11, hu11⟩ := uc_nn (G 1 1) (hG 1 1) (K + 1) hτ'0
  obtain ⟨ρ, hρ⟩ : ∃ x, x = min (min (min ρ00 ρ01) (min ρ10 ρ11)) (1 / 2) := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by rw [hρ]; exact lt_min (lt_min (lt_min hρ00 hρ01) (lt_min hρ10 hρ11)) (by norm_num)
  have hρle : ρ ≤ ρ00 ∧ ρ ≤ ρ01 ∧ ρ ≤ ρ10 ∧ ρ ≤ ρ11 ∧ ρ ≤ 1 / 2 := by
    rw [hρ]
    refine ⟨?_, ?_, ?_, ?_, min_le_right _ _⟩ <;>
    · simp only [min_le_iff, le_refl, true_or, or_true]
  filter_upwards [hdrv K τ' hτ'0, Metric.tendsto_nhds.mp hx0lim (τ₁ / 4) (by positivity),
    Metric.tendsto_nhds.mp hw0lim (τ₁ / 4) (by positivity), ev_large (κQ * BQ / η / ρ)]
    with n hE hx hw hN
  set N : ℝ := ((n + 1 : ℕ) : ℝ) with hNdef
  have hN0 : 0 < N := by positivity
  rw [Real.dist_eq] at hx hw
  have hQsmall : κQ * BQ / (N * η) < ρ := by
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hρ0, div_lt_iff₀ hη] at hN
    linarith [show N * ρ * η = ρ * (N * η) by ring]
  -- integrals as linear combinations
  have hσI : ∀ t, ∫ s in (0:ℝ)..t, lin2 ν (Zh n) s =
      ν 0 * (∫ s in (0:ℝ)..t, Zh n 0 s) + ν 1 * (∫ s in (0:ℝ)..t, Zh n 1 s) := by
    intro t
    unfold lin2
    rw [intervalIntegral.integral_add ((hZi n 0 0 t).const_mul _) ((hZi n 1 0 t).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hQI : ∀ t, ∫ s in (0:ℝ)..t, lin2 μ (Zh n) s =
      μ 0 * (∫ s in (0:ℝ)..t, Zh n 0 s) + μ 1 * (∫ s in (0:ℝ)..t, Zh n 1 s) := by
    intro t
    unfold lin2
    rw [intervalIntegral.integral_add ((hZi n 0 0 t).const_mul _) ((hZi n 1 0 t).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hInn : ∀ r, ∀ t, 0 ≤ t → 0 ≤ ∫ s in (0:ℝ)..t, Zh n r s := fun r t ht =>
    intervalIntegral.integral_nonneg ht (fun s _ => hZ0 n r s)
  -- the good-region estimate
  have good : ∀ t ∈ Icc 0 T, rate 0 * (∫ s in (0:ℝ)..t, Zh n 0 s) ≤ K →
      rate 1 * (∫ s in (0:ℝ)..t, Zh n 1 s) ≤ K →
      lin2 ν (Zh n) t ≤ BX ∧
      |lin2 ν (Zh n) t - (x₀ + β (∫ s in (0:ℝ)..t, lin2 ν (Zh n) s).toNNReal)| < τ₁ ∧
      |lin2 μ (Zh n) t + N * η * (∫ s in (0:ℝ)..t, lin2 μ (Zh n) s) -
        (w₀ + γ (∫ s in (0:ℝ)..t, lin2 ν (Zh n) s).toNNReal)| < τ₁ ∧
      |rate 0 * (∫ s in (0:ℝ)..t, Zh n 0 s) - cc 0 * ∫ s in (0:ℝ)..t, lin2 ν (Zh n) s| < ρ ∧
      |rate 1 * (∫ s in (0:ℝ)..t, Zh n 1 s) - cc 1 * ∫ s in (0:ℝ)..t, lin2 ν (Zh n) s| < ρ := by
    intro t ht h0 h1
    have hθK : ∀ r, rate r * ∫ s in (0:ℝ)..t, Zh n r s ≤ K := by
      intro r; fin_cases r
      · exact h0
      · exact h1
    have hE0 := hE t ht.1 hθK 0
    have hE1 := hE t ht.1 hθK 1
    simp only [Fin.sum_univ_two, Fin.isValue, if_true, hne01, hne10, if_false, sub_zero] at hE0 hE1
    set A0 := ∫ s in (0:ℝ)..t, Zh n 0 s with hA0
    set A1 := ∫ s in (0:ℝ)..t, Zh n 1 s with hA1
    have hA00 : 0 ≤ A0 := hInn 0 t ht.1
    have hA10 : 0 ≤ A1 := hInn 1 t ht.1
    have hθ00 : 0 ≤ rate 0 * A0 := mul_nonneg (hrate 0).le hA00
    have hθ10 : 0 ≤ rate 1 * A1 := mul_nonneg (hrate 1).le hA10
    set g00 := G 0 0 (rate 0 * A0).toNNReal
    set g01 := G 0 1 (rate 0 * A0).toNNReal
    set g10 := G 1 0 (rate 1 * A1).toNNReal
    set g11 := G 1 1 (rate 1 * A1).toNNReal
    obtain ⟨e0, he0def, he0⟩ : ∃ e0, Zh n 0 t = zh0 n 0 + N * (rate 0 * A0) * (m 0 0 - 1) + g00 +
        N * (rate 1 * A1) * m 1 0 + g10 + e0 ∧ |e0| < τ' := ⟨_, by ring, hE0⟩
    obtain ⟨e1, he1def, he1⟩ : ∃ e1, Zh n 1 t = zh0 n 1 + N * (rate 0 * A0) * m 0 1 + g01 +
        N * (rate 1 * A1) * (m 1 1 - 1) + g11 + e1 ∧ |e1| < τ' := ⟨_, by ring, hE1⟩
    have hX : lin2 ν (Zh n) t = (ν 0 * zh0 n 0 + ν 1 * zh0 n 1) +
        (ν 0 * (g00 + g10) + ν 1 * (g01 + g11)) + (ν 0 * e0 + ν 1 * e1) := by
      unfold lin2; rw [he0def, he1def]
      linear_combination (N * (rate 0 * A0)) * hν0 + (N * (rate 1 * A1)) * hν1
    have hW : lin2 μ (Zh n) t + N * η * (μ 0 * A0 + μ 1 * A1) = (μ 0 * zh0 n 0 + μ 1 * zh0 n 1) +
        (μ 0 * (g00 + g10) + μ 1 * (g01 + g11)) + (μ 0 * e0 + μ 1 * e1) := by
      unfold lin2; rw [he0def, he1def]
      linear_combination (N * A0) * hμ0 + (N * A1) * hμ1
    have hg00 := hMGb 0 0 _ hθ00 (by linarith only [h0])
    have hg01 := hMGb 0 1 _ hθ00 (by linarith only [h0])
    have hg10 := hMGb 1 0 _ hθ10 (by linarith only [h1])
    have hg11 := hMGb 1 1 _ hθ10 (by linarith only [h1])
    have hgsum0 : |g00 + g10| ≤ 2 * MG := (abs_add_le _ _).trans (by linarith only [hg00, hg10])
    have hgsum1 : |g01 + g11| ≤ 2 * MG := (abs_add_le _ _).trans (by linarith only [hg01, hg11])
    have hνsτ'' : (|ν 0| + |ν 1|) * τ' ≤ τ₁ / 4 := by rw [← hνs]; exact hνsτ'
    have hμsτ'' : (|μ 0| + |μ 1|) * τ' ≤ τ₁ / 4 := by rw [← hμs]; exact hμsτ'
    have hBt : |ν 0 * (g00 + g10) + ν 1 * (g01 + g11)| ≤ MB := by
      rw [hMB, hνs]; exact wsum_bound (ν 0) (ν 1) _ _ _ hgsum0 hgsum1
    have hCt : |μ 0 * (g00 + g10) + μ 1 * (g01 + g11)| ≤ MC := by
      rw [hMC, hμs]; exact wsum_bound (μ 0) (μ 1) _ _ _ hgsum0 hgsum1
    have hνe : |ν 0 * e0 + ν 1 * e1| ≤ τ₁ / 4 :=
      (wsum_bound (ν 0) (ν 1) _ _ _ he0.le he1.le).trans hνsτ''
    have hμe : |μ 0 * e0 + μ 1 * e1| ≤ τ₁ / 4 :=
      (wsum_bound (μ 0) (μ 1) _ _ _ he0.le he1.le).trans hμsτ''
    -- bound on X
    have hXle : lin2 ν (Zh n) t ≤ BX := by
      rw [hX]
      linarith only [(abs_le.mp hBt).2, (abs_le.mp hνe).2, (abs_lt.mp hx).2, hτ₁1, hBX]
    -- bound on Y
    have hYle : |lin2 μ (Zh n) t| ≤ κY * BX := by
      have hZ0t := hZ0 n 0 t
      have hZ1t := hZ0 n 1 t
      have hm0 : νmin ≤ ν 0 := by rw [hνmin]; exact min_le_left _ _
      have hm1 : νmin ≤ ν 1 := by rw [hνmin]; exact min_le_right _ _
      have ha0 : |μ 0| ≤ μs := by rw [hμs]; linarith only [abs_nonneg (μ 1)]
      have ha1 : |μ 1| ≤ μs := by rw [hμs]; linarith only [abs_nonneg (μ 0)]
      have hb0 : |μ 0| * Zh n 0 t ≤ κY * (ν 0 * Zh n 0 t) := by
        rw [hκY, div_mul_eq_mul_div, le_div_iff₀ hνmin0]
        calc |μ 0| * Zh n 0 t * νmin ≤ μs * Zh n 0 t * ν 0 := by gcongr
          _ = μs * (ν 0 * Zh n 0 t) := by ring
      have hb1 : |μ 1| * Zh n 1 t ≤ κY * (ν 1 * Zh n 1 t) := by
        rw [hκY, div_mul_eq_mul_div, le_div_iff₀ hνmin0]
        calc |μ 1| * Zh n 1 t * νmin ≤ μs * Zh n 1 t * ν 1 := by gcongr
          _ = μs * (ν 1 * Zh n 1 t) := by ring
      have : |lin2 μ (Zh n) t| ≤ κY * lin2 ν (Zh n) t := by
        unfold lin2
        calc |μ 0 * Zh n 0 t + μ 1 * Zh n 1 t| ≤ |μ 0 * Zh n 0 t| + |μ 1 * Zh n 1 t| :=
              abs_add_le _ _
          _ = |μ 0| * Zh n 0 t + |μ 1| * Zh n 1 t := by
              rw [abs_mul, abs_mul, abs_of_nonneg hZ0t, abs_of_nonneg hZ1t]
          _ ≤ κY * (ν 0 * Zh n 0 t) + κY * (ν 1 * Zh n 1 t) := add_le_add hb0 hb1
          _ = κY * (ν 0 * Zh n 0 t + ν 1 * Zh n 1 t) := by ring
      exact this.trans (mul_le_mul_of_nonneg_left hXle hκY0)
    -- bound on Q
    have hNη : 0 < N * η := mul_pos hN0 hη
    have hQ : |μ 0 * A0 + μ 1 * A1| ≤ BQ / (N * η) := by
      rw [le_div_iff₀ hNη]
      have hWb : |lin2 μ (Zh n) t + N * η * (μ 0 * A0 + μ 1 * A1)| ≤ |w₀| + 2 + MC := by
        rw [hW]
        have h1 := abs_add_three (μ 0 * zh0 n 0 + μ 1 * zh0 n 1)
          (μ 0 * (g00 + g10) + μ 1 * (g01 + g11)) (μ 0 * e0 + μ 1 * e1)
        have h3 : |μ 0 * zh0 n 0 + μ 1 * zh0 n 1| ≤ |w₀| + 1 := by
          have := abs_sub_abs_le_abs_sub (μ 0 * zh0 n 0 + μ 1 * zh0 n 1) w₀
          linarith only [this, hw, hτ₁1]
        linarith only [h1, h3, hCt, hμe, hτ₁1]
      have heq : N * η * (μ 0 * A0 + μ 1 * A1) =
          (lin2 μ (Zh n) t + N * η * (μ 0 * A0 + μ 1 * A1)) - lin2 μ (Zh n) t := by ring
      have habs : |μ 0 * A0 + μ 1 * A1| * (N * η) = |N * η * (μ 0 * A0 + μ 1 * A1)| := by
        rw [abs_mul (N * η), abs_of_pos hNη]; ring
      rw [habs, heq]
      have := abs_sub (lin2 μ (Zh n) t + N * η * (μ 0 * A0 + μ 1 * A1)) (lin2 μ (Zh n) t)
      linarith only [this, hWb, hYle, hBQ]
    -- clock relations
    have hσ := hσI t
    have hθ0σ : rate 0 * A0 - cc 0 * (ν 0 * A0 + ν 1 * A1) =
        -(rate 0 * ν 1 / d) * (μ 0 * A0 + μ 1 * A1) := by
      rw [hcc0]; field_simp; ring
    have hθ1σ : rate 1 * A1 - cc 1 * (ν 0 * A0 + ν 1 * A1) =
        (rate 1 * ν 0 / d) * (μ 0 * A0 + μ 1 * A1) := by
      rw [hcc1]; field_simp; ring
    have hκQb : ∀ c : ℝ, 0 ≤ c → c ≤ rate 0 * ν 1 + rate 1 * ν 0 →
        |c / d| * |μ 0 * A0 + μ 1 * A1| < ρ := by
      intro c hc0 hc
      rw [abs_div, abs_of_nonneg hc0]
      calc c / |d| * |μ 0 * A0 + μ 1 * A1| ≤ κQ * (BQ / (N * η)) := by
            apply mul_le_mul _ hQ (abs_nonneg _) hκQ0
            rw [hκQ]; exact div_le_div_of_nonneg_right hc (abs_nonneg _)
        _ = κQ * BQ / (N * η) := by ring
        _ < ρ := hQsmall
    have hr0 := hrate 0
    have hr1 := hrate 1
    have hp0 : 0 ≤ rate 0 * ν 1 := by positivity
    have hp1 : 0 ≤ rate 1 * ν 0 := by positivity
    have hdiff0 : |rate 0 * A0 - cc 0 * ∫ s in (0:ℝ)..t, lin2 ν (Zh n) s| < ρ := by
      rw [hσ, hθ0σ, abs_mul, abs_neg]
      exact hκQb _ hp0 (by linarith only [hp1])
    have hdiff1 : |rate 1 * A1 - cc 1 * ∫ s in (0:ℝ)..t, lin2 ν (Zh n) s| < ρ := by
      rw [hσ, hθ1σ, abs_mul]
      exact hκQb _ hp1 (by linarith only [hp0])
    set σN := ∫ s in (0:ℝ)..t, lin2 ν (Zh n) s with hσN
    have hσN0 : 0 ≤ σN := by rw [hσ]; positivity
    have hc0σ : 0 ≤ cc 0 * σN := mul_nonneg hcc.1.le hσN0
    have hc1σ : 0 ≤ cc 1 * σN := mul_nonneg hcc.2.le hσN0
    have hd0' := abs_lt.mp hdiff0
    have hd1' := abs_lt.mp hdiff1
    have hρh := hρle.2.2.2.2
    have u00 := hu00 _ _ hθ00 (by linarith only [h0]) hc0σ
      (by linarith only [h0, hd0'.1, hρh]) (hdiff0.trans_le hρle.1)
    have u01 := hu01 _ _ hθ00 (by linarith only [h0]) hc0σ
      (by linarith only [h0, hd0'.1, hρh]) (hdiff0.trans_le hρle.2.1)
    have u10 := hu10 _ _ hθ10 (by linarith only [h1]) hc1σ
      (by linarith only [h1, hd1'.1, hρh]) (hdiff1.trans_le hρle.2.2.1)
    have u11 := hu11 _ _ hθ10 (by linarith only [h1]) hc1σ
      (by linarith only [h1, hd1'.1, hρh]) (hdiff1.trans_le hρle.2.2.2.1)
    have hs0 : |(g00 - G 0 0 (cc 0 * σN).toNNReal) + (g10 - G 1 0 (cc 1 * σN).toNNReal)| ≤ 2 * τ' :=
      (abs_add_le _ _).trans (by linarith only [u00, u10])
    have hs1 : |(g01 - G 0 1 (cc 0 * σN).toNNReal) + (g11 - G 1 1 (cc 1 * σN).toNNReal)| ≤ 2 * τ' :=
      (abs_add_le _ _).trans (by linarith only [u01, u11])
    refine ⟨hXle, ?_, ?_, hdiff0, hdiff1⟩
    · -- slow mode estimate
      have hβσ := hβ σN.toNNReal
      rw [Real.coe_toNNReal _ hσN0] at hβσ
      simp only [Fin.sum_univ_two] at hβσ
      have hwb := wsum_bound (ν 0) (ν 1) _ _ _ hs0 hs1
      have hkey : lin2 ν (Zh n) t - (x₀ + β σN.toNNReal) = ((ν 0 * zh0 n 0 + ν 1 * zh0 n 1) - x₀) +
          (ν 0 * ((g00 - G 0 0 (cc 0 * σN).toNNReal) + (g10 - G 1 0 (cc 1 * σN).toNNReal)) +
           ν 1 * ((g01 - G 0 1 (cc 0 * σN).toNNReal) + (g11 - G 1 1 (cc 1 * σN).toNNReal))) +
          (ν 0 * e0 + ν 1 * e1) := by
        rw [hX, hβσ]; ring
      rw [hkey]
      refine (abs_add_three _ _ _).trans_lt ?_
      linarith only [hx, hwb, hνe, hνsτ'']
    · -- compensated mode estimate
      have hγσ := hγ σN.toNNReal
      rw [Real.coe_toNNReal _ hσN0] at hγσ
      simp only [Fin.sum_univ_two] at hγσ
      have hwb := wsum_bound (μ 0) (μ 1) _ _ _ hs0 hs1
      have hQ' := hQI t
      have hkey : lin2 μ (Zh n) t + N * η * (∫ s in (0:ℝ)..t, lin2 μ (Zh n) s) -
          (w₀ + γ σN.toNNReal) = ((μ 0 * zh0 n 0 + μ 1 * zh0 n 1) - w₀) +
          (μ 0 * ((g00 - G 0 0 (cc 0 * σN).toNNReal) + (g10 - G 1 0 (cc 1 * σN).toNNReal)) +
           μ 1 * ((g01 - G 0 1 (cc 0 * σN).toNNReal) + (g11 - G 1 1 (cc 1 * σN).toNNReal))) +
          (μ 0 * e0 + μ 1 * e1) := by
        rw [hQ', hW, hγσ]; ring
      rw [hkey]
      refine (abs_add_three _ _ _).trans_lt ?_
      linarith only [hw, hwb, hμe, hμsτ'']
  -- regularity
  have hXi : ∀ a b, IntervalIntegrable (lin2 ν (Zh n)) volume a b := fun a b =>
    ((hZi n 0 a b).const_mul _).add ((hZi n 1 a b).const_mul _)
  have hXnn : ∀ s, 0 ≤ lin2 ν (Zh n) s := fun s => by
    unfold lin2; have := hZ0 n 0 s; have := hZ0 n 1 s; positivity
  have hσm := prim_mono _ hXi hXnn
  have hθm : ∀ r, Monotone (fun t => rate r * ∫ s in (0:ℝ)..t, Zh n r s) := fun r a b hab =>
    mul_le_mul_of_nonneg_left (prim_mono _ (hZi n r) (hZ0 n r) hab) (hrate r).le
  have hθc : ∀ r, Continuous (fun t => rate r * ∫ s in (0:ℝ)..t, Zh n r s) := fun r =>
    continuous_const.mul (prim_cont _ (hZi n r))
  -- a priori bound on σN
  have hσbound : ∀ t₁ ∈ Icc 0 T, (∀ s ∈ Icc 0 t₁, rate 0 * (∫ x in (0:ℝ)..s, Zh n 0 x) ≤ K ∧
      rate 1 * (∫ x in (0:ℝ)..s, Zh n 1 x) ≤ K) → ∫ x in (0:ℝ)..t₁, lin2 ν (Zh n) x ≤ L₀ := by
    intro t₁ ht₁ hall
    have hσ0 : 0 ≤ ∫ x in (0:ℝ)..t₁, lin2 ν (Zh n) x :=
      intervalIntegral.integral_nonneg ht₁.1 (fun x _ => hXnn x)
    have := int_bound (lin2 ν (Zh n)) T t₁ (x₀ + 1 + C₁) (hXi 0 t₁) ht₁ (by positivity) hσ0 (by
      intro s hs
      have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht₁.2⟩
      obtain ⟨-, hg2, -⟩ := good s hsT (hall s hs).1 (hall s hs).2
      have hσs0 : 0 ≤ ∫ x in (0:ℝ)..s, lin2 ν (Zh n) x :=
        intervalIntegral.integral_nonneg hs.1 (fun x _ => hXnn x)
      have hβb := hC₁ (∫ x in (0:ℝ)..s, lin2 ν (Zh n) x).toNNReal
      rw [Real.coe_toNNReal _ hσs0] at hβb
      have hmono : (∫ x in (0:ℝ)..s, lin2 ν (Zh n) x) ≤ ∫ x in (0:ℝ)..t₁, lin2 ν (Zh n) x :=
        hσm hs.2
      have h3 : 1 / (2 * (T + 1)) * (∫ x in (0:ℝ)..s, lin2 ν (Zh n) x) ≤
          (∫ x in (0:ℝ)..t₁, lin2 ν (Zh n) x) / (2 * (T + 1)) := by
        rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_right hmono (by positivity)
      linarith only [(abs_lt.mp hg2).2, hβb, h3, hτ₁1])
    rw [hL₀]
    have : 2 * (T + 1) * (x₀ + 1 + C₁) ≤ 2 * (T + 1) * (x₀ + 2 + C₁) :=
      mul_le_mul_of_nonneg_left (by linarith only) (by positivity)
    linarith only [this, ‹∫ x in (0:ℝ)..t₁, lin2 ν (Zh n) x ≤ 2 * (T + 1) * (x₀ + 1 + C₁)›]
  -- bootstrap
  have hboot := boot_abstract T (K - 1)
    (fun t => max (rate 0 * ∫ s in (0:ℝ)..t, Zh n 0 s) (rate 1 * ∫ s in (0:ℝ)..t, Zh n 1 s))
    ((hθc 0).max (hθc 1)).continuousOn
    (by simp only [intervalIntegral.integral_same, mul_zero, max_self]; linarith only [hK2])
    (fun a _ b _ hab => max_le_max (hθm 0 hab) (hθm 1 hab))
    (by
      intro t₁ ht₁ hall
      have hall' : ∀ s ∈ Icc 0 t₁, rate 0 * (∫ x in (0:ℝ)..s, Zh n 0 x) ≤ K ∧
          rate 1 * (∫ x in (0:ℝ)..s, Zh n 1 x) ≤ K := fun s hs => by
        have h := hall s hs
        rw [max_le_iff] at h
        exact ⟨by linarith only [h.1], by linarith only [h.2]⟩
      have hσ1 := hσbound t₁ ht₁ hall'
      obtain ⟨-, -, -, hd0, hd1⟩ := good t₁ ht₁ (hall' t₁ ⟨ht₁.1, le_rfl⟩).1
        (hall' t₁ ⟨ht₁.1, le_rfl⟩).2
      have hρh := hρle.2.2.2.2
      have e0 : cc 0 * (∫ x in (0:ℝ)..t₁, lin2 ν (Zh n) x) ≤ cc 0 * L₀ :=
        mul_le_mul_of_nonneg_left hσ1 hcc.1.le
      have e1 : cc 1 * (∫ x in (0:ℝ)..t₁, lin2 ν (Zh n) x) ≤ cc 1 * L₀ :=
        mul_le_mul_of_nonneg_left hσ1 hcc.2.le
      have p0 : 0 ≤ cc 0 * L₀ := mul_nonneg hcc.1.le hL₀0
      have p1 : 0 ≤ cc 1 * L₀ := mul_nonneg hcc.2.le hL₀0
      have hKe : K - 1 = cc 0 * L₀ + cc 1 * L₀ + 1 := by rw [hK]; ring
      rw [max_lt_iff]
      exact ⟨by linarith only [(abs_lt.mp hd0).2, e0, hρh, hKe, p1],
        by linarith only [(abs_lt.mp hd1).2, e1, hρh, hKe, p0]⟩)
  intro t ht
  have hall : ∀ s ∈ Icc 0 t, rate 0 * (∫ x in (0:ℝ)..s, Zh n 0 x) ≤ K ∧
      rate 1 * (∫ x in (0:ℝ)..s, Zh n 1 x) ≤ K := fun s hs => by
    have := hboot s ⟨hs.1, hs.2.trans ht.2⟩
    simp only [max_lt_iff] at this
    exact ⟨by linarith only [this.1], by linarith only [this.2]⟩
  obtain ⟨g1, g2, g3, -, -⟩ := good t ht (hall t ⟨ht.1, le_rfl⟩).1 (hall t ⟨ht.1, le_rfl⟩).2
  refine ⟨intervalIntegral.integral_nonneg ht.1 (fun x _ => hXnn x), hσbound t ht hall, g1,
    g2.trans_le hτ₁τ, ?_⟩
  rw [intervalIntegral.integral_const_mul]
  exact g3.trans_le hτ₁τ

end K2cPriv

-- ===== part E2 =====

open MeasureTheory Filter Topology Set
open scoped NNReal

namespace K2cPriv
open EthierKurtz



lemma integral_exp_mul (a t : ℝ) (ha : 0 < a) :
    ∫ s in (0:ℝ)..t, Real.exp (a * s) = (Real.exp (a * t) - 1) / a := by
  have hF : ∀ x ∈ uIcc (0:ℝ) t, HasDerivAt (fun s => Real.exp (a * s) / a) (Real.exp (a * x)) x := by
    intro x _
    have := (((hasDerivAt_id x).const_mul a).exp).div_const a
    refine this.congr_deriv ?_
    simp only [id]; field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.intervalIntegrable)]
  simp only [mul_zero, Real.exp_zero]
  ring

lemma fast_est (a κ CL : ℝ) (ha : 0 < a) (hκ : 0 ≤ κ) (hCL : 0 ≤ CL) (Y : ℝ → ℝ)
    (hYm : Measurable Y) (hYi : ∀ a b, IntervalIntegrable Y volume a b)
    (hYc : ∀ x, ContinuousWithinAt Y (Ici x) x) (t : ℝ) (ht : 0 ≤ t)
    (hW : ∀ s ∈ Icc 0 t, |(Y t + a * ∫ r in (0:ℝ)..t, Y r) - (Y s + a * ∫ r in (0:ℝ)..s, Y r)| ≤
      κ + CL * (t - s)) :
    |Y t - Y 0 * Real.exp (-(a * t))| ≤ κ + CL / a := by
  have hQc := prim_cont Y hYi
  have hexpc : Continuous (fun s : ℝ => Real.exp (a * s)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hWi : IntervalIntegrable (fun s => Y s + a * ∫ r in (0:ℝ)..s, Y r) volume 0 t :=
    (hYi 0 t).add (hQc.continuousOn.intervalIntegrable.const_mul a)
  have hVi : IntervalIntegrable (fun s => (Y s + a * ∫ r in (0:ℝ)..s, Y r) - Y 0) volume 0 t :=
    hWi.sub intervalIntegrable_const
  have hb := fast_bound a κ CL t ha ht hκ hCL (fun s => (Y s + a * ∫ r in (0:ℝ)..s, Y r) - Y 0) hVi
    (fun s hs => by
      have := hW s hs
      rwa [show (Y t + a * ∫ r in (0:ℝ)..t, Y r) - Y 0 - ((Y s + a * ∫ r in (0:ℝ)..s, Y r) - Y 0) =
        (Y t + a * ∫ r in (0:ℝ)..t, Y r) - (Y s + a * ∫ r in (0:ℝ)..s, Y r) by ring])
    (by
      have := hW 0 ⟨le_rfl, ht⟩
      simp only [intervalIntegral.integral_same, mul_zero, add_zero, sub_zero] at this ⊢
      exact this)
  -- identify the expression
  have hEWi : IntervalIntegrable (fun s => Real.exp (a * s) * (Y s + a * ∫ r in (0:ℝ)..s, Y r))
      volume 0 t := hWi.continuousOn_mul hexpc.continuousOn
  have hEi : IntervalIntegrable (fun s => Real.exp (a * s)) volume 0 t :=
    hexpc.continuousOn.intervalIntegrable
  have hsplit : ∫ s in (0:ℝ)..t, Real.exp (a * s) *
      (((Y t + a * ∫ r in (0:ℝ)..t, Y r) - Y 0) - ((Y s + a * ∫ r in (0:ℝ)..s, Y r) - Y 0)) =
      (Y t + a * ∫ r in (0:ℝ)..t, Y r) * (∫ s in (0:ℝ)..t, Real.exp (a * s)) -
      ∫ s in (0:ℝ)..t, Real.exp (a * s) * (Y s + a * ∫ r in (0:ℝ)..s, Y r) := by
    have hfun : (fun s => Real.exp (a * s) *
        (((Y t + a * ∫ r in (0:ℝ)..t, Y r) - Y 0) - ((Y s + a * ∫ r in (0:ℝ)..s, Y r) - Y 0))) =
        fun s => (Y t + a * ∫ r in (0:ℝ)..t, Y r) * Real.exp (a * s) -
          Real.exp (a * s) * (Y s + a * ∫ r in (0:ℝ)..s, Y r) := by
      funext s; ring
    rw [hfun, intervalIntegral.integral_sub (hEi.const_mul _) hEWi,
      intervalIntegral.integral_const_mul]
  have hff := fast_formula a Y hYm hYi hYc t ht
  have hI1 := integral_exp_mul a t ha
  have hE : Real.exp (-(a * t)) * Real.exp (a * t) = 1 := by rw [← Real.exp_add]; simp
  have heq : Y t - Y 0 * Real.exp (-(a * t)) =
      ((Y t + a * ∫ r in (0:ℝ)..t, Y r) - Y 0) * Real.exp (-(a * t)) + a * Real.exp (-(a * t)) *
      ∫ s in (0:ℝ)..t, Real.exp (a * s) *
      (((Y t + a * ∫ r in (0:ℝ)..t, Y r) - Y 0) - ((Y s + a * ∫ r in (0:ℝ)..s, Y r) - Y 0)) := by
    have hI2 : a * ∫ s in (0:ℝ)..t, Real.exp (a * s) = Real.exp (a * t) - 1 := by
      rw [hI1]; field_simp
    rw [hsplit, ← hff]
    linear_combination (-(Real.exp (-(a * t)) * (Y t + a * ∫ r in (0:ℝ)..t, Y r))) * hI2 +
      (-(Y t)) * hE
  rw [heq]
  exact hb


lemma lin2_reg (v : Fin 2 → ℝ) (Z : Fin 2 → ℝ → ℝ) (hm : ∀ r, Measurable (Z r))
    (hi : ∀ r a b, IntervalIntegrable (Z r) volume a b) (hc : ∀ r x, ContinuousWithinAt (Z r) (Ici x) x) :
    Measurable (lin2 v Z) ∧ (∀ a b, IntervalIntegrable (lin2 v Z) volume a b) ∧
      (∀ x, ContinuousWithinAt (lin2 v Z) (Ici x) x) := by
  refine ⟨((hm 0).const_mul _).add ((hm 1).const_mul _), fun a b =>
    ((hi 0 a b).const_mul _).add ((hi 1 a b).const_mul _), fun x => ?_⟩
  exact (continuousWithinAt_const.mul (hc 0 x)).add (continuousWithinAt_const.mul (hc 1 x))

theorem analysis_C1 (ν μ : Fin 2 → ℝ) (η : ℝ) (Zh : ℕ → Fin 2 → ℝ → ℝ)
    (hZm : ∀ n r, Measurable (Zh n r)) (hZi : ∀ n r a b, IntervalIntegrable (Zh n r) volume a b)
    (hZc : ∀ n r x, ContinuousWithinAt (Zh n r) (Ici x) x) (hZ0 : ∀ n r x, 0 ≤ Zh n r x)
    (hνpos : ∀ i, 0 < ν i)
    (β γ : ℝ≥0 → ℝ) (hβc : Continuous β) (hγc : Continuous γ) (x₀ w₀ : ℝ)
    (hf0 : 0 < x₀ + β 0) (hnj : NJ x₀ β)
    (hnt : ∀ τ : ℝ≥0, 0 < τ → x₀ + β τ = 0 → (∀ u < τ, 0 < x₀ + β u) →
      ∀ δ : ℝ≥0, 0 < δ → ∃ u, τ < u ∧ u < τ + δ ∧ x₀ + β u < 0)
    (T : ℝ) (hT : 0 ≤ T)
    (hcore : ∃ L₀ BX : ℝ, ∀ τ > 0, ∀ᶠ n in atTop, ∀ t ∈ Icc 0 T,
      0 ≤ ∫ s in (0:ℝ)..t, lin2 ν (Zh n) s ∧ ∫ s in (0:ℝ)..t, lin2 ν (Zh n) s ≤ L₀ ∧
      lin2 ν (Zh n) t ≤ BX ∧
      |lin2 ν (Zh n) t - (x₀ + β (∫ s in (0:ℝ)..t, lin2 ν (Zh n) s).toNNReal)| < τ ∧
      |lin2 μ (Zh n) t + (∫ s in (0:ℝ)..t, ((n + 1 : ℕ) : ℝ) * η * lin2 μ (Zh n) s) -
        (w₀ + γ (∫ s in (0:ℝ)..t, lin2 ν (Zh n) s).toNNReal)| < τ)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t ∈ Icc 0 T,
      |lin2 ν (Zh n) t - (x₀ + β (feedbackClock x₀ β t.toNNReal))| < ε ∧
      |lin2 μ (Zh n) t + (∫ s in (0:ℝ)..t, ((n + 1 : ℕ) : ℝ) * η * lin2 μ (Zh n) s) -
        (w₀ + γ (feedbackClock x₀ β t.toNNReal))| < ε := by
  obtain ⟨L₀, BX, hc⟩ := hcore
  obtain ⟨ρβ, hρβ, huβ⟩ := uc_nn β hβc (L₀ + 1) (half_pos hε)
  obtain ⟨ργ, hργ, huγ⟩ := uc_nn γ hγc (L₀ + 1) (half_pos hε)
  obtain ⟨ε₁, hε₁⟩ : ∃ x, x = min (min ρβ ργ) 1 / 2 := ⟨_, rfl⟩
  have hε₁0 : 0 < ε₁ := by rw [hε₁]; exact half_pos (lt_min (lt_min hρβ hργ) one_pos)
  have hε₁β : ε₁ < ρβ := by
    rw [hε₁]; have := min_le_left (min ρβ ργ) 1; have := min_le_left ρβ ργ; linarith
  have hε₁γ : ε₁ < ργ := by
    rw [hε₁]; have := min_le_left (min ρβ ργ) 1; have := min_le_right ρβ ργ; linarith
  have hε₁1 : ε₁ ≤ 1 / 2 := by
    rw [hε₁]; have := min_le_right (min ρβ ργ) 1; linarith
  obtain ⟨δ, hδ, hode⟩ := ode_main hβc hf0 hnj hnt T hT ε₁ hε₁0
  filter_upwards [hc (min δ (ε / 2)) (lt_min hδ (half_pos hε))] with n hn
  intro t ht
  obtain ⟨hXm, hXi, hXc⟩ := lin2_reg ν (Zh n) (hZm n) (hZi n) (hZc n)
  have hXnn : ∀ s, 0 ≤ lin2 ν (Zh n) s := fun s => by
    unfold lin2; have := hZ0 n 0 s; have := hZ0 n 1 s; have := hνpos 0; have := hνpos 1; positivity
  have hode' := hode (fun t => ∫ s in (0:ℝ)..t, lin2 ν (Zh n) s) (lin2 ν (Zh n))
    (prim_cont _ hXi).continuousOn (by simp)
    (fun a _ b _ hab => prim_mono _ hXi hXnn hab) (fun r _ => prim_rderiv _ hXm hXi hXc r)
    (fun r _ => hXnn r) (fun r hr => ((hn r hr).2.2.2.1).le.trans (min_le_left _ _)) t ht
  obtain ⟨hσ0, hσL, -, h1, h2⟩ := hn t ht
  set σN := ∫ s in (0:ℝ)..t, lin2 ν (Zh n) s with hσN
  set σ := feedbackClock x₀ β t.toNNReal with hσ
  have hσ0' : (0 : ℝ) ≤ σ := σ.2
  have hσle : (σ : ℝ) ≤ L₀ + 1 := by
    have := (abs_le.mp hode').1; linarith
  have hb := huβ σN σ hσ0 (by linarith) hσ0' hσle (lt_of_le_of_lt hode' hε₁β)
  have hg := huγ σN σ hσ0 (by linarith) hσ0' hσle (lt_of_le_of_lt hode' hε₁γ)
  rw [Real.toNNReal_coe] at hb hg
  have hm : min δ (ε / 2) ≤ ε / 2 := min_le_right _ _
  constructor
  · calc _ = |(lin2 ν (Zh n) t - (x₀ + β σN.toNNReal)) + (β σN.toNNReal - β σ)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
      _ < ε := by linarith
  · calc _ = |(lin2 μ (Zh n) t + (∫ s in (0:ℝ)..t, ((n + 1 : ℕ) : ℝ) * η * lin2 μ (Zh n) s) -
          (w₀ + γ σN.toNNReal)) + (γ σN.toNNReal - γ σ)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
      _ < ε := by linarith

theorem analysis_C2 (ν μ : Fin 2 → ℝ) (η : ℝ) (hη : 0 < η) (Zh : ℕ → Fin 2 → ℝ → ℝ)
    (hZm : ∀ n r, Measurable (Zh n r)) (hZi : ∀ n r a b, IntervalIntegrable (Zh n r) volume a b)
    (hZc : ∀ n r x, ContinuousWithinAt (Zh n r) (Ici x) x) (hZ0 : ∀ n r x, 0 ≤ Zh n r x)
    (hνpos : ∀ i, 0 < ν i)
    (β γ : ℝ≥0 → ℝ) (hγc : Continuous γ) (x₀ w₀ : ℝ)
    (T : ℝ) (hT : 0 ≤ T)
    (hcore : ∃ L₀ BX : ℝ, ∀ τ > 0, ∀ᶠ n in atTop, ∀ t ∈ Icc 0 T,
      0 ≤ ∫ s in (0:ℝ)..t, lin2 ν (Zh n) s ∧ ∫ s in (0:ℝ)..t, lin2 ν (Zh n) s ≤ L₀ ∧
      lin2 ν (Zh n) t ≤ BX ∧
      |lin2 ν (Zh n) t - (x₀ + β (∫ s in (0:ℝ)..t, lin2 ν (Zh n) s).toNNReal)| < τ ∧
      |lin2 μ (Zh n) t + (∫ s in (0:ℝ)..t, ((n + 1 : ℕ) : ℝ) * η * lin2 μ (Zh n) s) -
        (w₀ + γ (∫ s in (0:ℝ)..t, lin2 ν (Zh n) s).toNNReal)| < τ)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t ∈ Icc 0 T,
      |lin2 μ (Zh n) t - lin2 μ (Zh n) 0 * Real.exp (-((((n + 1 : ℕ) : ℝ) * η) * t))| < ε := by
  obtain ⟨L₀, BX, hc⟩ := hcore
  obtain ⟨ργ, hργ, huγ⟩ := uc_nn γ hγc L₀ (show 0 < ε / 4 by positivity)
  obtain ⟨Mγ, hMγ⟩ := bd_nn γ hγc L₀
  obtain ⟨M, hM⟩ : ∃ x, x = max Mγ 0 := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hM]; exact le_max_right _ _
  have hMγ' : ∀ x, 0 ≤ x → x ≤ L₀ → |γ x.toNNReal| ≤ M := fun x h0 h1 =>
    (hMγ x h0 h1).trans (by rw [hM]; exact le_max_left _ _)
  obtain ⟨B, hB⟩ : ∃ x, x = max BX 0 := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hB]; exact le_max_right _ _
  have hBX : BX ≤ B := by rw [hB]; exact le_max_left _ _
  obtain ⟨CL, hCL⟩ : ∃ x, x = 2 * M * B / ργ := ⟨_, rfl⟩
  have hCL0 : 0 ≤ CL := by rw [hCL]; positivity
  filter_upwards [hc (ε / 8) (by positivity), ev_large (4 * CL / (ε * η))] with n hn hN
  intro t ht
  set N : ℝ := ((n + 1 : ℕ) : ℝ) with hNdef
  have hN0 : 0 < N := by positivity
  have ha : 0 < N * η := mul_pos hN0 hη
  obtain ⟨hYm, hYi, hYc⟩ := lin2_reg μ (Zh n) (hZm n) (hZi n) (hZc n)
  obtain ⟨-, hXi, -⟩ := lin2_reg ν (Zh n) (hZm n) (hZi n) (hZc n)
  have hfe := fast_est (N * η) (ε / 2) CL ha (by positivity) hCL0 (lin2 μ (Zh n)) hYm hYi hYc t ht.1
    (by
      intro s hs
      have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
      obtain ⟨σt0, σtL, -, -, ht2⟩ := hn t ht
      obtain ⟨σs0, σsL, -, -, hs2⟩ := hn s hsT
      rw [intervalIntegral.integral_const_mul] at ht2 hs2
      -- increment of the clock
      have hinc : (∫ x in (0:ℝ)..t, lin2 ν (Zh n) x) - (∫ x in (0:ℝ)..s, lin2 ν (Zh n) x) ≤
          B * (t - s) := by
        rw [intervalIntegral.integral_interval_sub_left (hXi 0 t) (hXi 0 s)]
        have := intervalIntegral.integral_mono_on hs.2 (hXi s t) (intervalIntegrable_const (c := B))
          (fun r hr => ((hn r ⟨hs.1.trans hr.1, hr.2.trans ht.2⟩).2.2.1).trans hBX)
        rw [intervalIntegral.integral_const, smul_eq_mul] at this
        linarith
      have hmono : (∫ x in (0:ℝ)..s, lin2 ν (Zh n) x) ≤ ∫ x in (0:ℝ)..t, lin2 ν (Zh n) x :=
        prim_mono _ hXi (fun x => by
          unfold lin2; have := hZ0 n 0 x; have := hZ0 n 1 x; have := hνpos 0; have := hνpos 1
          positivity) hs.2
      have hγd : |γ (∫ x in (0:ℝ)..t, lin2 ν (Zh n) x).toNNReal -
          γ (∫ x in (0:ℝ)..s, lin2 ν (Zh n) x).toNNReal| ≤ ε / 4 + CL * (t - s) := by
        by_cases hcl : |(∫ x in (0:ℝ)..t, lin2 ν (Zh n) x) - ∫ x in (0:ℝ)..s, lin2 ν (Zh n) x| < ργ
        · have := huγ _ _ σt0 σtL σs0 σsL hcl
          have : 0 ≤ CL * (t - s) := mul_nonneg hCL0 (by linarith [hs.2])
          linarith
        · push Not at hcl
          rw [abs_of_nonneg (by linarith)] at hcl
          have h1 := hMγ' _ σt0 σtL
          have h2 := hMγ' _ σs0 σsL
          have h3 : 2 * M ≤ CL * (t - s) := by
            rw [hCL, div_mul_eq_mul_div, le_div_iff₀ hργ]
            calc 2 * M * ργ ≤ 2 * M * (B * (t - s)) :=
                  mul_le_mul_of_nonneg_left (hcl.trans hinc) (by positivity)
              _ = 2 * M * B * (t - s) := by ring
          have := abs_sub (γ (∫ x in (0:ℝ)..t, lin2 ν (Zh n) x).toNNReal)
            (γ (∫ x in (0:ℝ)..s, lin2 ν (Zh n) x).toNNReal)
          have : (0:ℝ) < ε / 4 := by positivity
          linarith
      have := abs_lt.mp ht2
      have := abs_lt.mp hs2
      have := abs_le.mp hγd
      rw [abs_le]; constructor <;> linarith)
  have hsmall : CL / (N * η) < ε / 4 := by
    rw [div_lt_iff₀ ha]
    rw [div_lt_iff₀ (by positivity)] at hN
    linarith [show N * (ε * η) = ε / 4 * (N * η) * 4 by ring]
  calc _ ≤ ε / 2 + CL / (N * η) := hfe
    _ < ε := by linarith

end K2cPriv

-- ===== part F =====

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal

namespace K2cPriv
open EthierKurtz

lemma toNNReal_mul_nat (n : ℕ) (s : ℝ) : ((n : ℝ) * s).toNNReal = (n : ℝ≥0) * s.toNNReal := by
  rw [Real.toNNReal_mul (Nat.cast_nonneg n)]; simp

noncomputable def Zhc (zN : ℕ × ℕ) (rate : Fin 2 → ℝ) (g : Fin 2 → ℕ → ℝ) (k : Fin 2 → ℕ → ℕ × ℕ)
    (n : ℕ) (r : Fin 2) (s : ℝ) : ℝ :=
  Zr (z₀ := zN) (rate := rate) (g := g) (k := k) r (((n + 1 : ℕ) : ℝ) * s) / ((n + 1 : ℕ) : ℝ)

lemma mode_eq (zN : ℕ × ℕ) (rate : Fin 2 → ℝ) (g : Fin 2 → ℕ → ℝ) (k : Fin 2 → ℕ → ℕ × ℕ)
    (n : ℕ) (v : Fin 2 → ℝ) (s : ℝ) :
    twoTypeMode v n (fun t (_ : Unit) => twoTypeKurtzPath zN rate g k t) s.toNNReal () =
      lin2 v (Zhc zN rate g k n) s := by
  unfold twoTypeMode lin2 Zhc Zr twoTypeKurtzCoord
  rw [toNNReal_mul_nat]
  simp only [Fin.isValue, if_true, show ¬((1 : Fin 2) = 0) by decide, if_false]
  ring

lemma Zhc_reg (zN : ℕ × ℕ) (rate : Fin 2 → ℝ) (g : Fin 2 → ℕ → ℝ) (k : Fin 2 → ℕ → ℕ × ℕ)
    (hne : ∀ u : ℝ≥0, ∃ j, (u : ℝ≥0∞) < (twoTypeKurtzState zN rate g k j).time) (n : ℕ) (r : Fin 2) :
    Measurable (Zhc zN rate g k n r) ∧ (∀ a b, IntervalIntegrable (Zhc zN rate g k n r) volume a b) ∧
    (∀ x, ContinuousWithinAt (Zhc zN rate g k n r) (Ici x) x) ∧ (∀ x, 0 ≤ Zhc zN rate g k n r x) := by
  have hN0 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hm : Measurable (Zhc zN rate g k n r) :=
    ((Zr_measurable hne r).comp (measurable_const_mul _)).div_const _
  refine ⟨hm, fun a b => ?_, fun x => ?_, fun x => ?_⟩
  · obtain ⟨B, hB⟩ := Zr_bdd hne r (((n + 1 : ℕ) : ℝ) * max a b)
    apply ii_of_bdd _ hm a b (B / ((n + 1 : ℕ) : ℝ))
    intro s hs
    unfold Zhc
    rw [abs_div, abs_of_pos hN0]
    exact div_le_div_of_nonneg_right (hB _ (mul_le_mul_of_nonneg_left hs.2 hN0.le)) hN0.le
  · unfold Zhc
    apply ContinuousWithinAt.div_const
    exact (Zr_rcont hne r _).comp (continuousWithinAt_const.mul continuousWithinAt_id)
      (fun y hy => mul_le_mul_of_nonneg_left (show x ≤ y from hy) hN0.le)
  · unfold Zhc; exact div_nonneg (Zr_nonneg r _) hN0.le

lemma driver (rate : Fin 2 → ℝ) (hrate : ∀ i, 0 < rate i) (m : Matrix (Fin 2) (Fin 2) ℝ)
    (zN : ℕ → ℕ × ℕ) (D : ℕ → Fin 2 × ℕ → ℝ × (ℕ × ℕ)) (hpos : ∀ n p, 0 < (D n p).1)
    (hne : ∀ n (u : ℝ≥0), ∃ j, (u : ℝ≥0∞) < (twoTypeKurtzState (zN n) rate
      (fun r i => (D n (r, i)).1) (fun r i => (D n (r, i)).2) j).time)
    (bA : Fin 2 → ℝ≥0 → ℝ) (bS : Fin 2 → Fin 2 → ℝ≥0 → ℝ)
    (hbA : ∀ r, Continuous (bA r)) (hbS : ∀ r a, Continuous (bS r a))
    (hconv : ∀ U : ℝ≥0, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ u : ℝ≥0, u ≤ U →
        ∀ r : Fin 2,
          |(∑ i ∈ Finset.range ⌊((n + 1 : ℕ) : ℝ) ^ 2 * u⌋₊, (D n (r, i)).1 -
              ((n + 1 : ℕ) : ℝ) ^ 2 * u) / (n + 1 : ℕ) - bA r u| < ε ∧
          ∀ a : Fin 2,
            |(∑ i ∈ Finset.range ⌊((n + 1 : ℕ) : ℝ) ^ 2 * u⌋₊,
                ((if a = 0 then ((D n (r, i)).2.1 : ℝ) else ((D n (r, i)).2.2 : ℝ)) -
                  (if a = r then 1 else 0)) -
                ((n + 1 : ℕ) : ℝ) ^ 2 * u * (m r a - if a = r then 1 else 0)) / (n + 1 : ℕ) -
              bS r a u| < ε) :
    ∀ K ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t : ℝ, 0 ≤ t →
      (∀ r, rate r * ∫ s in (0:ℝ)..t, Zhc (zN n) rate (fun r i => (D n (r, i)).1)
        (fun r i => (D n (r, i)).2) n r s ≤ K) → ∀ a,
      |Zhc (zN n) rate (fun r i => (D n (r, i)).1) (fun r i => (D n (r, i)).2) n a t -
        twoTypeKurtzCoord (zN n) a / ((n + 1 : ℕ) : ℝ) -
        ∑ r : Fin 2, (((n + 1 : ℕ) : ℝ) * (rate r * ∫ s in (0:ℝ)..t, Zhc (zN n) rate
          (fun r i => (D n (r, i)).1) (fun r i => (D n (r, i)).2) n r s) *
          (m r a - if a = r then 1 else 0) +
          (bS r a (rate r * ∫ s in (0:ℝ)..t, Zhc (zN n) rate (fun r i => (D n (r, i)).1)
            (fun r i => (D n (r, i)).2) n r s).toNNReal -
           (m r a - if a = r then 1 else 0) * bA r (rate r * ∫ s in (0:ℝ)..t, Zhc (zN n) rate
            (fun r i => (D n (r, i)).1) (fun r i => (D n (r, i)).2) n r s).toNNReal))| < ε := by
  intro K ε hε
  have hren : ∀ r a : Fin 2, ∀ᶠ n in atTop, ∀ (c : ℕ) (θ : ℝ), 0 ≤ θ → θ ≤ K →
      ∑ i ∈ Finset.range c, (D n (r, i)).1 ≤ ((n + 1 : ℕ) : ℝ) ^ 2 * θ →
      ((n + 1 : ℕ) : ℝ) ^ 2 * θ ≤ ∑ i ∈ Finset.range (c + 1), (D n (r, i)).1 →
      |(∑ i ∈ Finset.range c, ((if a = 0 then ((D n (r, i)).2.1 : ℝ) else ((D n (r, i)).2.2 : ℝ)) -
          (if a = r then 1 else 0))) / (n + 1 : ℕ) -
        ((n + 1 : ℕ) : ℝ) * θ * (m r a - if a = r then 1 else 0) -
        (bS r a θ.toNNReal - (m r a - if a = r then 1 else 0) * bA r θ.toNNReal)| < ε / 2 :=
    fun r a => renewal (fun n i => (D n (r, i)).1)
      (fun n i => ((if a = 0 then ((D n (r, i)).2.1 : ℝ) else ((D n (r, i)).2.2 : ℝ)) -
          (if a = r then 1 else 0))) (fun n i => hpos n (r, i)) (m r a - if a = r then 1 else 0)
      (bA r) (bS r a) (hbA r) (hbS r a)
      (fun U ε hε => by filter_upwards [hconv U ε hε] with n h u hu using (h u hu r).1)
      (fun U ε hε => by filter_upwards [hconv U ε hε] with n h u hu using (h u hu r).2 a)
      K (half_pos hε)
  have hall := Filter.eventually_all.2 (fun r => Filter.eventually_all.2 (fun a => hren r a))
  filter_upwards [hall] with n hn
  intro t ht hθ a
  set N : ℝ := ((n + 1 : ℕ) : ℝ) with hNdef
  have hN0 : 0 < N := by positivity
  obtain ⟨hZ, hA⟩ := repr_at (hne n) hrate (fun r i => hpos n (r, i)) (N * t) (by positivity)
  set Zf := Zhc (zN n) rate (fun r i => (D n (r, i)).1) (fun r i => (D n (r, i)).2) n with hZf
  have hθeq : ∀ r, N ^ 2 * (rate r * ∫ s in (0:ℝ)..t, Zf r s) =
      rate r * ∫ s in (0:ℝ)..(N * t), Zr (z₀ := zN n) (rate := rate)
        (g := fun r i => (D n (r, i)).1) (k := fun r i => (D n (r, i)).2) r s := by
    intro r
    rw [hZf]
    unfold Zhc
    rw [intervalIntegral.integral_div,
      intervalIntegral.integral_comp_mul_left (fun x => Zr (z₀ := zN n) (rate := rate)
        (g := fun r i => (D n (r, i)).1) (k := fun r i => (D n (r, i)).2) r x) hN0.ne', mul_zero,
      smul_eq_mul]
    field_simp
    rw [hNdef]; ring
  have hθ0 : ∀ r, 0 ≤ rate r * ∫ s in (0:ℝ)..t, Zf r s := fun r =>
    mul_nonneg (hrate r).le (intervalIntegral.integral_nonneg ht
      (fun s _ => (Zhc_reg _ _ _ _ (hne n) n r).2.2.2 s))
  have key : ∀ r, |(Sw (fun r i => (D n (r, i)).2) r a
      ((twoTypeKurtzState (zN n) rate (fun r i => (D n (r, i)).1) (fun r i => (D n (r, i)).2)
        (Jf (hne n) (N * t).toNNReal)).cnt r)) / N -
      N * (rate r * ∫ s in (0:ℝ)..t, Zf r s) * (m r a - if a = r then 1 else 0) -
      (bS r a (rate r * ∫ s in (0:ℝ)..t, Zf r s).toNNReal -
        (m r a - if a = r then 1 else 0) * bA r (rate r * ∫ s in (0:ℝ)..t, Zf r s).toNNReal)| < ε / 2 := by
    intro r
    exact hn r a _ _ (hθ0 r) (hθ r) (by rw [hθeq r]; exact (hA r).1) (by rw [hθeq r]; exact (hA r).2)
  have hZa : Zf a t = (twoTypeKurtzCoord (zN n) a + ∑ r, Sw (fun r i => (D n (r, i)).2) r a
      ((twoTypeKurtzState (zN n) rate (fun r i => (D n (r, i)).1) (fun r i => (D n (r, i)).2)
        (Jf (hne n) (N * t).toNNReal)).cnt r)) / N := by
    rw [hZf]; unfold Zhc; rw [hZ a]
  rw [hZa]
  have k0 := key 0
  have k1 := key 1
  simp only [Fin.sum_univ_two]
  set c0 := (twoTypeKurtzState (zN n) rate (fun r i => (D n (r, i)).1) (fun r i => (D n (r, i)).2)
        (Jf (hne n) (N * t).toNNReal)).cnt 0
  set c1 := (twoTypeKurtzState (zN n) rate (fun r i => (D n (r, i)).1) (fun r i => (D n (r, i)).2)
        (Jf (hne n) (N * t).toNNReal)).cnt 1
  rw [show ∀ x y z w : ℝ, (x + (y + z)) / N - x / N - w = y / N + z / N - w from
    fun x y z w => by field_simp; ring]
  calc _ = |(Sw (fun r i => (D n (r, i)).2) 0 a c0 / N -
      N * (rate 0 * ∫ s in (0:ℝ)..t, Zf 0 s) * (m 0 a - if a = 0 then 1 else 0) -
      (bS 0 a (rate 0 * ∫ s in (0:ℝ)..t, Zf 0 s).toNNReal -
        (m 0 a - if a = 0 then 1 else 0) * bA 0 (rate 0 * ∫ s in (0:ℝ)..t, Zf 0 s).toNNReal)) +
      (Sw (fun r i => (D n (r, i)).2) 1 a c1 / N -
      N * (rate 1 * ∫ s in (0:ℝ)..t, Zf 1 s) * (m 1 a - if a = 1 then 1 else 0) -
      (bS 1 a (rate 1 * ∫ s in (0:ℝ)..t, Zf 1 s).toNNReal -
        (m 1 a - if a = 1 then 1 else 0) * bA 1 (rate 1 * ∫ s in (0:ℝ)..t, Zf 1 s).toNNReal))| := by
        ring_nf
    _ ≤ _ := abs_add_le _ _
    _ < ε := by linarith


lemma floor_tend (x : ℝ≥0) : Tendsto (fun n : ℕ =>
    ((⌊((n + 1 : ℕ) : ℝ≥0) * x⌋₊ : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 (x : ℝ)) := by
  have hlow : Tendsto (fun n : ℕ => (x : ℝ) - 1 / ((n : ℝ) + 1)) atTop (𝓝 (x : ℝ)) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat).const_sub (x : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds (fun n => ?_) (fun n => ?_)
  · have hN0 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have h := Nat.lt_floor_add_one (((n + 1 : ℕ) : ℝ≥0) * x)
    have h' : ((n + 1 : ℕ) : ℝ) * x < (⌊((n + 1 : ℕ) : ℝ≥0) * x⌋₊ : ℝ) + 1 := by
      have := NNReal.coe_lt_coe.mpr h; push_cast at this ⊢; linarith
    simp only
    rw [le_div_iff₀ hN0]
    have : ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [this, sub_mul, div_mul_cancel₀ _ hN0.ne']
    linarith
  · have hN0 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have h := Nat.floor_le (zero_le' (a := ((n + 1 : ℕ) : ℝ≥0) * x))
    have h' : (⌊((n + 1 : ℕ) : ℝ≥0) * x⌋₊ : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * x := by
      have := NNReal.coe_le_coe.mpr h; push_cast at this ⊢; linarith
    simp only
    rw [div_le_iff₀ hN0]
    linarith

lemma fc_zero (β : ℝ≥0 → ℝ) (hβ0 : β 0 = 0) (t : ℝ≥0) : feedbackClock 0 β t = 0 := by
  unfold feedbackClock
  split_ifs
  · apply le_antisymm _ zero_le'
    apply csSup_le'
    intro u hu
    exfalso
    have := hu.1 0 (zero_le')
    rw [hβ0] at this; simp at this
  · rfl

lemma norm_two (p q : ℝ) :
    ‖p • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) + q • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)‖ ≤
      |p| + |q| := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, EuclideanSpace.norm_single, EuclideanSpace.norm_single]
  simp

lemma smul_rearr (a b c d : ℝ) :
    a • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) + b • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) -
      (c • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) + d • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) =
    (a - c) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      (b - d) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
  simp only [sub_smul]; abel


end K2cPriv

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped NNReal ENNReal Topology BigOperators
open EthierKurtz

set_option autoImplicit true

theorem solution
    (rate : Fin 2 → ℝ) (hrate : ∀ i, 0 < rate i)
    (m : Matrix (Fin 2) (Fin 2) ℝ) (hmpos : ∀ i j, 0 < m i j)
    (ν μ : Fin 2 → ℝ) (η : ℝ) (hη : 0 < η)
    (hνpos : ∀ i, 0 < ν i) (hμsign : μ 0 * μ 1 < 0)
    (hν : ∀ i, ∑ j : Fin 2, rate i * (m i j - if i = j then 1 else 0) * ν j = 0)
    (hμ : ∀ i, ∑ j : Fin 2, rate i * (m i j - if i = j then 1 else 0) * μ j = -η * μ i)
    (z : Fin 2 → ℝ≥0)
    (D : ℕ → Fin 2 × ℕ → ℝ × (ℕ × ℕ)) (hpos : ∀ n p, 0 < (D n p).1)
    (hnonexp : ∀ n (u : ℝ≥0), ∃ j, (u : ℝ≥0∞) < (twoTypeKurtzState
      (⌊((n + 1 : ℕ) : ℝ≥0) * z 0⌋₊, ⌊((n + 1 : ℕ) : ℝ≥0) * z 1⌋₊) rate
      (fun r i => (D n (r, i)).1) (fun r i => (D n (r, i)).2) j).time)
    (bA : Fin 2 → ℝ≥0 → ℝ) (bS : Fin 2 → Fin 2 → ℝ≥0 → ℝ)
    (hbA : ∀ r, Continuous (bA r)) (hbS : ∀ r a, Continuous (bS r a))
    (hbA0 : ∀ r, bA r 0 = 0) (hbS0 : ∀ r a, bS r a 0 = 0)
    (hconv : ∀ U : ℝ≥0, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ u : ℝ≥0, u ≤ U →
        ∀ r : Fin 2,
          |(∑ i ∈ Finset.range ⌊((n + 1 : ℕ) : ℝ) ^ 2 * u⌋₊, (D n (r, i)).1 -
              ((n + 1 : ℕ) : ℝ) ^ 2 * u) / (n + 1 : ℕ) - bA r u| < ε ∧
          ∀ a : Fin 2,
            |(∑ i ∈ Finset.range ⌊((n + 1 : ℕ) : ℝ) ^ 2 * u⌋₊,
                ((if a = 0 then ((D n (r, i)).2.1 : ℝ) else ((D n (r, i)).2.2 : ℝ)) -
                  (if a = r then 1 else 0)) -
                ((n + 1 : ℕ) : ℝ) ^ 2 * u * (m r a - if a = r then 1 else 0)) / (n + 1 : ℕ) -
              bS r a u| < ε) :
    let d := ν 0 * μ 1 - μ 0 * ν 1
    let cc := fun r : Fin 2 => if r = 0 then rate 0 * μ 1 / d else -(rate 1 * μ 0 / d)
    let Γ := fun (a : Fin 2) (u : ℝ≥0) => ∑ r : Fin 2,
      (bS r a (Real.toNNReal (cc r * u)) -
        (m r a - if a = r then 1 else 0) * bA r (Real.toNNReal (cc r * u)))
    let β := fun u : ℝ≥0 => ∑ a : Fin 2, ν a * Γ a u
    let γ := fun u : ℝ≥0 => ∑ a : Fin 2, μ a * Γ a u
    let x₀ : ℝ := ν 0 * z 0 + ν 1 * z 1
    let w₀ : ℝ := μ 0 * z 0 + μ 1 * z 1
    Tendsto (fun u : ℝ≥0 => β u / u) atTop (𝓝 0) →
    (∀ τ : ℝ≥0, 0 < τ → x₀ + β τ = 0 → (∀ u < τ, 0 < x₀ + β u) →
      ∀ δ : ℝ≥0, 0 < δ → ∃ u, τ < u ∧ u < τ + δ ∧ x₀ + β u < 0) →
    let σ := feedbackClock x₀ β
    let Z := fun (n : ℕ) (t : ℝ≥0) (_ : Unit) =>
      twoTypeKurtzPath (⌊((n + 1 : ℕ) : ℝ≥0) * z 0⌋₊, ⌊((n + 1 : ℕ) : ℝ≥0) * z 1⌋₊) rate
        (fun r i => (D n (r, i)).1) (fun r i => (D n (r, i)).2) t
    (∀ T : ℝ≥0, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t : ℝ≥0, t ≤ T →
        ‖(twoTypeMode ν n (Z n) t () • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          (twoTypeMode μ n (Z n) t () +
            ∫ s in (0 : ℝ)..(t : ℝ), (n + 1 : ℕ) * η * twoTypeMode μ n (Z n) s.toNNReal ()) •
            EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) -
          ((x₀ + β (σ t)) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
            (w₀ + γ (σ t)) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))‖ < ε) ∧
    (∀ T : ℝ≥0, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t : ℝ≥0, t ≤ T →
        |twoTypeMode μ n (Z n) t () -
          twoTypeMode μ n (Z n) 0 () * Real.exp (-(n + 1 : ℕ) * η * (t : ℝ))| < ε) := by
  intro d cc Γ β γ x₀ w₀ hsub hnt σ Z
  have hne01 : ¬((1 : Fin 2) = 0) := by decide
  -- representation of β, γ
  have hβ : ∀ u : ℝ≥0, β u = ∑ a : Fin 2, ν a * ∑ r : Fin 2,
      (fun r a u => bS r a u - (m r a - if a = r then 1 else 0) * bA r u) r a
        (Real.toNNReal (cc r * u)) := fun u => rfl
  have hγ : ∀ u : ℝ≥0, γ u = ∑ a : Fin 2, μ a * ∑ r : Fin 2,
      (fun r a u => bS r a u - (m r a - if a = r then 1 else 0) * bA r u) r a
        (Real.toNNReal (cc r * u)) := fun u => rfl
  have hGc : ∀ r a, Continuous
      ((fun r a u => bS r a u - (m r a - if a = r then 1 else 0) * bA r u) r a :
        ℝ≥0 → ℝ) := fun r a => (hbS r a).sub (continuous_const.mul (hbA r))
  have hβc : Continuous β := by
    rw [show β = _ from funext hβ]
    fun_prop
  have hγc : Continuous γ := by
    rw [show γ = _ from funext hγ]
    fun_prop
  have hβ0 : β 0 = 0 := by rw [hβ]; simp [hbA0, hbS0]
  have hγ0 : γ 0 = 0 := by rw [hγ]; simp [hbA0, hbS0]
  have hx₀nn : 0 ≤ x₀ := by
    have := hνpos 0; have := hνpos 1
    show 0 ≤ ν 0 * (z 0 : ℝ) + ν 1 * (z 1 : ℝ)
    positivity
  have hmode : ∀ n v (s : ℝ), twoTypeMode v n (Z n) s.toNNReal () =
      K2cPriv.lin2 v (K2cPriv.Zhc (⌊((n + 1 : ℕ) : ℝ≥0) * z 0⌋₊, ⌊((n + 1 : ℕ) : ℝ≥0) * z 1⌋₊) rate
        (fun r i => (D n (r, i)).1) (fun r i => (D n (r, i)).2) n) s :=
    fun n v s => K2cPriv.mode_eq _ _ _ _ n v s
  have hmode' : ∀ n v (t : ℝ≥0), twoTypeMode v n (Z n) t () =
      K2cPriv.lin2 v (K2cPriv.Zhc (⌊((n + 1 : ℕ) : ℝ≥0) * z 0⌋₊, ⌊((n + 1 : ℕ) : ℝ≥0) * z 1⌋₊) rate
        (fun r i => (D n (r, i)).1) (fun r i => (D n (r, i)).2) n) t := by
    intro n v t
    have := hmode n v t
    rwa [Real.toNNReal_coe] at this
  by_cases hx0 : x₀ = 0
  · -- degenerate case: empty population
    have hz : z 0 = 0 ∧ z 1 = 0 := by
      have h0 := hνpos 0; have h1 := hνpos 1
      have e0 : (0 : ℝ) ≤ z 0 := (z 0).2
      have e1 : (0 : ℝ) ≤ z 1 := (z 1).2
      have hx : ν 0 * (z 0 : ℝ) + ν 1 * (z 1 : ℝ) = 0 := hx0
      have p0 : 0 ≤ ν 0 * (z 0 : ℝ) := by positivity
      have p1 : 0 ≤ ν 1 * (z 1 : ℝ) := by positivity
      have q0 : ν 0 * (z 0 : ℝ) = 0 := by linarith
      have q1 : ν 1 * (z 1 : ℝ) = 0 := by linarith
      constructor
      · have := (mul_eq_zero.mp q0).resolve_left h0.ne'; exact_mod_cast this
      · have := (mul_eq_zero.mp q1).resolve_left h1.ne'; exact_mod_cast this
    have hZ0 : ∀ n t, Z n t () = (0, 0) := by
      intro n t
      show twoTypeKurtzPath _ _ _ _ t = (0, 0)
      rw [hz.1, hz.2]
      simp only [mul_zero, Nat.floor_zero]
      exact K2cPriv.path_zero _ _ _ t
    have hmz : ∀ n v (t : ℝ≥0), twoTypeMode v n (Z n) t () = 0 := by
      intro n v t
      unfold twoTypeMode
      rw [hZ0]; simp
    have hσ : ∀ t, σ t = 0 := by
      intro t
      show feedbackClock x₀ β t = 0
      rw [hx0]; exact K2cPriv.fc_zero β hβ0 t
    have hw0 : w₀ = 0 := by
      show μ 0 * (z 0 : ℝ) + μ 1 * (z 1 : ℝ) = 0
      rw [hz.1, hz.2]; simp
    refine ⟨fun T ε hε => Eventually.of_forall (fun n t _ => ?_),
      fun T ε hε => Eventually.of_forall (fun n t _ => ?_)⟩
    · simp only [hmz, hσ, hx0, hw0, hβ0, hγ0, mul_zero, intervalIntegral.integral_zero]
      simpa using hε
    · simp only [hmz]; simpa using hε
  · have hx0pos : 0 < x₀ := lt_of_le_of_ne hx₀nn (Ne.symm hx0)
    have hf0 : 0 < x₀ + β 0 := by rw [hβ0]; linarith
    have hnj : K2cPriv.NJ x₀ β := K2cPriv.NJ_of_sublin x₀ β hβc hf0 hsub
    set zN : ℕ → ℕ × ℕ := fun n => (⌊((n + 1 : ℕ) : ℝ≥0) * z 0⌋₊, ⌊((n + 1 : ℕ) : ℝ≥0) * z 1⌋₊)
      with hzN
    set Zh : ℕ → Fin 2 → ℝ → ℝ := fun n => K2cPriv.Zhc (zN n) rate (fun r i => (D n (r, i)).1)
      (fun r i => (D n (r, i)).2) n with hZh
    have hreg := fun n r => K2cPriv.Zhc_reg (zN n) rate (fun r i => (D n (r, i)).1)
      (fun r i => (D n (r, i)).2) (hnonexp n) n r
    have hzh : ∀ r : Fin 2, Tendsto (fun n => twoTypeKurtzCoord (zN n) r / ((n + 1 : ℕ) : ℝ))
        atTop (𝓝 (z r : ℝ)) := by
      intro r
      fin_cases r
      · simpa [hzN, twoTypeKurtzCoord] using K2cPriv.floor_tend (z 0)
      · simpa [hzN, twoTypeKurtzCoord] using K2cPriv.floor_tend (z 1)
    have hx0lim : Tendsto (fun n => ν 0 * (twoTypeKurtzCoord (zN n) 0 / ((n + 1 : ℕ) : ℝ)) +
        ν 1 * (twoTypeKurtzCoord (zN n) 1 / ((n + 1 : ℕ) : ℝ))) atTop (𝓝 x₀) :=
      ((hzh 0).const_mul _).add ((hzh 1).const_mul _)
    have hw0lim : Tendsto (fun n => μ 0 * (twoTypeKurtzCoord (zN n) 0 / ((n + 1 : ℕ) : ℝ)) +
        μ 1 * (twoTypeKurtzCoord (zN n) 1 / ((n + 1 : ℕ) : ℝ))) atTop (𝓝 w₀) :=
      ((hzh 0).const_mul _).add ((hzh 1).const_mul _)
    have hdrv := K2cPriv.driver rate hrate m zN D hpos hnonexp bA bS hbA hbS hconv
    have hcc0 : cc 0 = rate 0 * μ 1 / (ν 0 * μ 1 - μ 0 * ν 1) := if_pos rfl
    have hcc1 : cc 1 = -(rate 1 * μ 0 / (ν 0 * μ 1 - μ 0 * ν 1)) := if_neg hne01
    have hcore := fun (T : ℝ≥0) => K2cPriv.core rate hrate m ν μ η hη hνpos hμsign hν hμ
      (fun r a u => bS r a u - (m r a - if a = r then 1 else 0) * bA r u) hGc cc hcc0 hcc1
      β γ hβ hγ x₀ w₀ hx₀nn hsub Zh (fun n r => twoTypeKurtzCoord (zN n) r / ((n + 1 : ℕ) : ℝ))
      (fun n r a b => (hreg n r).2.1 a b) (fun n r x => (hreg n r).2.2.2 x) hx0lim hw0lim hdrv
      (T : ℝ) T.2
    refine ⟨fun T ε hε => ?_, fun T ε hε => ?_⟩
    · have hC1 := K2cPriv.analysis_C1 ν μ η Zh (fun n r => (hreg n r).1)
        (fun n r a b => (hreg n r).2.1 a b) (fun n r x => (hreg n r).2.2.1 x)
        (fun n r x => (hreg n r).2.2.2 x) hνpos β γ hβc hγc x₀ w₀ hf0 hnj hnt (T : ℝ) T.2
        (hcore T) (ε / 2) (half_pos hε)
      filter_upwards [hC1] with n hn
      intro t ht
      obtain ⟨h1, h2⟩ := hn t ⟨t.2, by exact_mod_cast ht⟩
      rw [Real.toNNReal_coe] at h1 h2
      simp only [hmode, hmode']
      rw [K2cPriv.smul_rearr]
      refine (K2cPriv.norm_two _ _).trans_lt ?_
      have e1 : |K2cPriv.lin2 μ (Zh n) t + (∫ s in (0:ℝ)..(t : ℝ), ((n + 1 : ℕ) : ℝ) * η *
          K2cPriv.lin2 μ (Zh n) s) - (w₀ + γ (σ t))| < ε / 2 := h2
      have e0 : |K2cPriv.lin2 ν (Zh n) t - (x₀ + β (σ t))| < ε / 2 := h1
      linarith
    · have hC2 := K2cPriv.analysis_C2 ν μ η hη Zh (fun n r => (hreg n r).1)
        (fun n r a b => (hreg n r).2.1 a b) (fun n r x => (hreg n r).2.2.1 x)
        (fun n r x => (hreg n r).2.2.2 x) hνpos β γ hγc x₀ w₀ (T : ℝ) T.2 (hcore T) ε hε
      filter_upwards [hC2] with n hn
      intro t ht
      have h := hn t ⟨t.2, by exact_mod_cast ht⟩
      rw [hmode', hmode']
      rw [show (-((n + 1 : ℕ) : ℝ) * η * (t : ℝ)) = -((((n + 1 : ℕ) : ℝ) * η) * t) by ring,
        NNReal.coe_zero]
      exact h

