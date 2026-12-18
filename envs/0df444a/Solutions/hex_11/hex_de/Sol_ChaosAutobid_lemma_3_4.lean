-- Prove2me | solution 1 for ChaosAutobid.lemma_3_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:49:12.077979+00:00
-- url     : https://prove2.me/submissions/d5cddb7d-2ee0-48d1-872f-fd25894f0beb

import Mathlib
import Definitions.hex_1a.hex_3e.Def_ChaosAutobid_Dynamics

namespace ChaosAutobid.M34

open MeasureTheory

variable {n k : ℕ}

lemma single_top (I : Instance n k) (m : Fin n → ℝ) (j : Fin k) (w : Fin n)
    (hpos : 0 < I.bid m w j) (htop : ∀ i, i ≠ w → I.bid m i j < I.bid m w j)
    (hres : ∀ r, I.reserve j = some r → r < I.bid m w j) (i : Fin n) :
    I.val i j * I.alloc m i j - I.payment m i j =
      if i = w then I.val w j - I.compBid m w j else 0 := by
  have htopb : I.topBid m j = I.bid m w j := by
    unfold Instance.topBid
    apply le_antisymm
    · apply Finset.max'_le
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
        true_and, Option.mem_toFinset, Option.mem_def] at hy
      rcases hy with rfl | ⟨i', rfl⟩ | hy
      · exact hpos.le
      · by_cases h : i' = w
        · subst h; exact le_rfl
        · exact (htop i' h).le
      · exact (hres y hy).le
    · apply Finset.le_max'
      simp
  have hnum : I.numTop m j = 1 := by
    unfold Instance.numTop
    have h1 : (Finset.univ.filter (fun i => I.bid m i j = I.topBid m j)) = {w} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, htopb]
      constructor
      · intro h
        by_contra hne
        exact (htop i hne).ne h
      · rintro rfl; rfl
    have h2 : I.reserve j ≠ some (I.topBid m j) := by
      intro h
      have := hres _ h
      rw [htopb] at this
      exact lt_irrefl _ this
    rw [h1, if_neg h2]
    simp
  unfold Instance.payment Instance.alloc
  rw [hnum, htopb]
  by_cases h : i = w
  · subst h; simp
  · rw [if_neg (htop i h).ne, if_neg h]; simp

lemma compBid_eq (I : Instance n k) (m : Fin n → ℝ) (j : Fin k) (w : Fin n) (x : ℝ)
    (hx0 : 0 ≤ x) (hle : ∀ i, i ≠ w → I.bid m i j ≤ x) (hres : ∀ r, I.reserve j = some r → r ≤ x)
    (hmem : x = 0 ∨ (∃ i, i ≠ w ∧ I.bid m i j = x) ∨ I.reserve j = some x) :
    I.compBid m w j = x := by
  unfold Instance.compBid
  apply le_antisymm
  · apply Finset.max'_le
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_erase,
      Finset.mem_univ, and_true, Option.mem_toFinset, Option.mem_def] at hy
    rcases hy with rfl | ⟨i', hi', rfl⟩ | hy
    · exact hx0
    · exact hle i' hi'
    · exact hres y hy
  · apply Finset.le_max'
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_erase,
      Finset.mem_univ, and_true, Option.mem_toFinset, Option.mem_def]
    rcases hmem with h | ⟨i, hi, h⟩ | h
    · left; exact h
    · right; left; exact ⟨i, hi, h⟩
    · right; right; exact h

/-- the item: input (bidder 0) values it `λ`, output (bidder 1) values it `(3 - p₀) λ` -/
noncomputable def inst (lam p0 : ℝ) (hlam : 0 ≤ lam) (hp0 : p0 ≤ 3) : Instance 2 1 where
  val := fun i _ => if i = 0 then lam else (3 - p0) * lam
  val_nonneg := by
    intro i j
    split_ifs
    · exact hlam
    · exact mul_nonneg (by linarith) hlam
  reserve := fun _ => none
  reserve_nonneg := by simp

noncomputable def dfun (lam p0 : ℝ) : ℝ → ℝ :=
  Set.indicator (Set.Ici p0) (fun p => lam / max (p - 1) (p0 - 1))

lemma dfun_cont (lam p0 : ℝ) (hp0 : 1 < p0) : Continuous (fun p : ℝ => lam / max (p - 1) (p0 - 1)) :=
  continuous_const.div (by fun_prop) (fun p => (lt_max_of_lt_right (by linarith)).ne')

noncomputable def cont (lam p0 : ℝ) (hlam : 0 ≤ lam) (hp0 : 1 < p0) : Continuum 2 where
  owner := 1
  density := dfun lam p0
  density_nonneg := by
    intro p
    unfold dfun
    apply Set.indicator_nonneg
    intro x _
    exact div_nonneg hlam (le_max_of_le_right (by linarith))
  integrableOn := fun b =>
    ((dfun_cont lam p0 hp0).integrableOn_Icc).indicator measurableSet_Ici

noncomputable def sys (lam p0 : ℝ) (hlam : 0 ≤ lam) (hp1 : 1 < p0) (hp3 : p0 ≤ 3) : System 2 :=
  ⟨1, inst lam p0 hlam hp3, 1, fun _ => cont lam p0 hlam hp1⟩

lemma cont_util (lam p0 : ℝ) (hlam : 0 ≤ lam) (hp0 : 1 < p0) (mI mO : ℝ) (hO : p0 ≤ mO) :
    (cont lam p0 hlam hp0).utility ![mI, mO] 1 = -lam * (mO - p0) := by
  unfold Continuum.utility
  simp only [cont, if_true]
  have h1 : (fun p => (1 - p) * dfun lam p0 p) =
      Set.indicator (Set.Ici p0) (fun p => (1 - p) * (lam / max (p - 1) (p0 - 1))) := by
    funext p
    unfold dfun
    by_cases hp : p ∈ Set.Ici p0
    · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp]
    · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp, mul_zero]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
  rw [h1, setIntegral_indicator measurableSet_Ici]
  have h2 : Set.Ico 0 mO ∩ Set.Ici p0 = Set.Ico p0 mO := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Ico, Set.mem_Ici]; constructor
    · rintro ⟨⟨_, h⟩, h'⟩; exact ⟨h', h⟩
    · rintro ⟨h', h⟩; exact ⟨⟨by linarith, h⟩, h'⟩
  rw [h2, setIntegral_congr_fun measurableSet_Ico (g := fun _ => -lam)]
  · rw [setIntegral_const, Measure.real, Real.volume_Ico, ENNReal.toReal_ofReal (by linarith)]
    simp; ring
  · intro p hp
    have hp1 : p0 - 1 ≤ p - 1 := by linarith [hp.1]
    simp only
    rw [max_eq_left hp1]
    have : p - 1 ≠ 0 := by linarith [hp.1]
    field_simp
    ring

lemma sys_util (lam p0 : ℝ) (hlam : 0 < lam) (hp1 : 1 < p0) (hp2 : p0 ≤ 1.05)
    (mI mO : ℝ) (hI : mI ∈ Set.Icc (1.1:ℝ) 1.9) (hO : p0 ≤ mO) :
    (sys lam p0 hlam.le hp1 (by linarith)).utility ![mI, mO] 0 = 0 ∧
    (sys lam p0 hlam.le hp1 (by linarith)).utility ![mI, mO] 1 = lam * (3 - mI - mO) := by
  have hb0 : (inst lam p0 hlam.le (by linarith)).bid ![mI, mO] 0 0 = mI * lam := by
    simp [Instance.bid, inst]
  have hb1 : (inst lam p0 hlam.le (by linarith)).bid ![mI, mO] 1 0 = mO * ((3 - p0) * lam) := by
    simp [Instance.bid, inst]
  have hwin : mI * lam < mO * ((3 - p0) * lam) := by
    have : mI < mO * (3 - p0) := by nlinarith [hI.2]
    nlinarith
  have hpos : 0 < mO * ((3 - p0) * lam) := by
    have : 0 < 3 - p0 := by linarith
    have : 0 < mO := by linarith
    positivity
  have key := single_top (inst lam p0 hlam.le (by linarith)) ![mI, mO] 0 1 (by rw [hb1]; exact hpos)
    (by intro i hi
        match i, hi with
        | 0, _ => rw [hb0, hb1]; exact hwin
        | 1, hi => exact absurd rfl hi)
    (by intro r hr; simp [inst] at hr)
  have hcomp : (inst lam p0 hlam.le (by linarith)).compBid ![mI, mO] 1 0 = mI * lam := by
    apply compBid_eq
    · have : 0 < mI := by linarith [hI.1]
      positivity
    · intro i hi
      match i, hi with
      | 0, _ => rw [hb0]
      | 1, hi => exact absurd rfl hi
    · intro r hr; simp [inst] at hr
    · right; left; exact ⟨0, by decide, hb0⟩
  have hU : ∀ i, (sys lam p0 hlam.le hp1 (by linarith)).utility ![mI, mO] i =
      ((inst lam p0 hlam.le (by linarith)).val i 0 * (inst lam p0 hlam.le (by linarith)).alloc ![mI, mO] i 0
        - (inst lam p0 hlam.le (by linarith)).payment ![mI, mO] i 0) +
        (cont lam p0 hlam.le hp1).utility ![mI, mO] i := by
    intro i
    show (∑ j : Fin 1, _) + ∑ l : Fin 1, _ = _
    rw [Fin.sum_univ_one, Fin.sum_univ_one]
    rfl
  constructor
  · rw [hU 0, key 0]
    simp [Continuum.utility, cont]
  · rw [hU 1, key 1, cont_util lam p0 hlam.le hp1 mI mO hO, hcomp]
    simp [inst]
    ring

lemma integral_g (lam t : ℝ) :
    ∫ τ in (0:ℝ)..t, lam * Real.exp (lam * τ) = Real.exp (lam * t) - 1 := by
  have : ∀ x ∈ Set.uIcc (0:ℝ) t, HasDerivAt (fun τ => Real.exp (lam * τ)) (lam * Real.exp (lam * x)) x := by
    intro x _
    have := ((hasDerivAt_id x).const_mul lam).exp
    simpa [mul_comm] using this
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt this]
  · simp
  · apply Continuous.intervalIntegrable; fun_prop

end ChaosAutobid.M34

open ChaosAutobid ChaosAutobid.M34 in
theorem solution (lam : ℝ) (hlam : 1 ≤ lam) (a : ℝ) (ha : 1 < a) :
    ∃ S : System 2,
      (∀ mI ∈ Set.Icc (1.1 : ℝ) 1.9, ∀ mO : ℝ, a ≤ mO → S.utility ![mI, mO] 0 = 0) ∧
      ∀ m : ℝ → ℝ, ContinuousOn m (Set.Ici 0) →
        (∀ t, 0 ≤ t → m t ∈ Set.Icc (1.1 : ℝ) 1.9) →
        (∀ mbar₀ : ℝ, a ≤ mbar₀ → ∃ mbar : ℝ → ℝ, mbar 0 = mbar₀ ∧
          ∀ t, 0 ≤ t → HasDerivWithinAt mbar (S.utility ![m t, mbar t] 1) (Set.Ici 0) t) ∧
        ∀ mbar : ℝ → ℝ, a ≤ mbar 0 →
          (∀ t, 0 ≤ t → HasDerivWithinAt mbar (S.utility ![m t, mbar t] 1) (Set.Ici 0) t) →
          ∀ t, 0 ≤ t → mbar t =
            Real.exp (-lam * t) * (∫ τ in (0 : ℝ)..t, lam * Real.exp (lam * τ) * (3 - m τ)) +
              Real.exp (-lam * t) * mbar 0 := by
  set p0 := min a (1.05:ℝ) with hp0def
  have hp1 : 1 < p0 := lt_min ha (by norm_num)
  have hp2 : p0 ≤ 1.05 := min_le_right _ _
  have hpa : p0 ≤ a := min_le_left _ _
  have hlam0 : 0 < lam := by linarith
  refine ⟨sys lam p0 hlam0.le hp1 (by linarith), fun mI hI mO hO =>
    (sys_util lam p0 hlam0 hp1 hp2 mI mO hI (hpa.trans hO)).1, fun m hm hmI => ?_⟩
  -- extension of m to ℝ
  set mt : ℝ → ℝ := fun t => m (max 0 t) with hmt
  have hmtc : Continuous mt := by
    exact hm.comp_continuous (continuous_const.max continuous_id) (fun t => Set.mem_Ici.2 (le_max_left _ _))
  have hmt_eq : ∀ t, 0 ≤ t → mt t = m t := fun t ht => by simp [hmt, max_eq_right ht]
  have hmt_mem : ∀ t, mt t ∈ Set.Icc (1.1:ℝ) 1.9 := fun t => hmI _ (le_max_left _ _)
  constructor
  · -- existence
    intro mbar₀ hmb
    set G : ℝ → ℝ := fun t => ∫ τ in (0:ℝ)..t, lam * Real.exp (lam * τ) * (3 - mt τ) with hG
    set mbar : ℝ → ℝ := fun t => Real.exp (-lam * t) * (G t + mbar₀) with hmbar
    have hGd : ∀ t, HasDerivAt G (lam * Real.exp (lam * t) * (3 - mt t)) t := fun t =>
      intervalIntegral.integral_hasDerivAt_right
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.stronglyMeasurableAtFilter (by fun_prop) _ _) (by fun_prop : Continuous _).continuousAt
    have hmd : ∀ t, HasDerivAt mbar (lam * (3 - mt t - mbar t)) t := by
      intro t
      have he : HasDerivAt (fun t => Real.exp (-lam * t)) (Real.exp (-lam * t) * (-lam)) t := by
        have := ((hasDerivAt_id t).const_mul (-lam)).exp
        simpa using this
      have := he.fun_mul ((hGd t).add_const mbar₀)
      refine this.congr_deriv ?_
      show _ = lam * (3 - mt t - Real.exp (-lam * t) * (G t + mbar₀))
      have : Real.exp (-lam * t) * Real.exp (lam * t) = 1 := by rw [← Real.exp_add]; simp
      linear_combination (lam * (3 - mt t)) * this
    have hlow : ∀ t, 0 ≤ t → p0 ≤ mbar t := by
      intro t ht
      have hI : p0 * (Real.exp (lam * t) - 1) ≤ G t := by
        rw [← integral_g, ← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_mono_on ht
        · apply Continuous.intervalIntegrable; fun_prop
        · apply Continuous.intervalIntegrable; fun_prop
        · intro τ _
          have := hmt_mem τ
          have : 0 < lam * Real.exp (lam * τ) := by positivity
          nlinarith [this, (hmt_mem τ).2]
      have he : Real.exp (-lam * t) * Real.exp (lam * t) = 1 := by rw [← Real.exp_add]; simp
      have hep : 0 < Real.exp (-lam * t) := Real.exp_pos _
      have : p0 = Real.exp (-lam * t) * (p0 * (Real.exp (lam * t) - 1) + p0) := by
        linear_combination (-p0) * he
      rw [this]
      simp only [hmbar]
      gcongr
      linarith
    refine ⟨mbar, by simp [hmbar, hG], fun t ht => ?_⟩
    rw [(sys_util lam p0 hlam0 hp1 hp2 (m t) (mbar t) (hmI t ht) (hlow t ht)).2, ← hmt_eq t ht]
    exact (hmd t).hasDerivWithinAt
  · -- uniqueness / formula
    intro mbar hmb hd
    have hcont : ContinuousOn mbar (Set.Ici 0) := fun t ht => (hd t ht).continuousWithinAt
    -- stays above p0
    have hlow : ∀ t, 0 ≤ t → p0 ≤ mbar t := by
      intro t ht
      have := image_le_of_deriv_right_lt_deriv_boundary' (a := 0) (b := t)
        (f := fun s => -mbar s) (f' := fun s => -(sys lam p0 hlam0.le hp1 (by linarith)).utility
          ![m s, mbar s] 1)
        (hcont.neg.mono Set.Icc_subset_Ici_self)
        (fun x hx => ((hd x hx.1).neg).mono (Set.Ici_subset_Ici.2 hx.1))
        (B := fun _ => -p0) (B' := fun _ => 0) (by simp; linarith)
        continuousOn_const (fun x _ => hasDerivWithinAt_const _ _ _)
        (by
          intro x hx hfx
          have hx' : mbar x = p0 := by simp at hfx; linarith
          rw [hx', (sys_util lam p0 hlam0 hp1 hp2 (m x) p0 (hmI x hx.1) le_rfl).2]
          have := (hmI x hx.1).2
          have : 0 < 3 - m x - p0 := by linarith
          nlinarith)
        (Set.right_mem_Icc.2 ht)
      simp at this; linarith
    intro t ht
    set g : ℝ → ℝ := fun τ => lam * Real.exp (lam * τ) * (3 - m τ)
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
      (f := fun s => Real.exp (lam * s) * mbar s) (f' := g)
      ((by fun_prop : Continuous fun s => Real.exp (lam * s)).continuousOn.mul
        (hcont.mono Set.Icc_subset_Ici_self))
      (by
        intro x hx
        have hx0 : 0 < x := hx.1
        have hdx : HasDerivAt mbar (lam * (3 - m x - mbar x)) x := by
          have := hd x hx0.le
          rw [(sys_util lam p0 hlam0 hp1 hp2 (m x) (mbar x) (hmI x hx0.le) (hlow x hx0.le)).2]
            at this
          exact this.hasDerivAt (Ici_mem_nhds hx0)
        have he : HasDerivAt (fun s => Real.exp (lam * s)) (Real.exp (lam * x) * lam) x := by
          have := ((hasDerivAt_id x).const_mul lam).exp
          simpa using this
        refine (he.fun_mul hdx).congr_deriv ?_
        simp only [g]; ring)
      (by
        apply ContinuousOn.intervalIntegrable
        rw [Set.uIcc_of_le ht]
        exact ((by fun_prop : Continuous fun τ => lam * Real.exp (lam * τ)).continuousOn).mul
          (continuousOn_const.sub (hm.mono Set.Icc_subset_Ici_self)))
    simp only [mul_zero, Real.exp_zero, one_mul] at hFTC
    have he : Real.exp (-lam * t) * Real.exp (lam * t) = 1 := by rw [← Real.exp_add]; simp
    show mbar t = Real.exp (-lam * t) * (∫ τ in (0 : ℝ)..t, g τ) + Real.exp (-lam * t) * mbar 0
    rw [hFTC]
    linear_combination (-(mbar t)) * he
