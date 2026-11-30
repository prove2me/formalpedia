-- Prove2me | solution 1 for Kyprianou.Ch06.finiteHorizonInverseMeshPathLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T20:04:22.735269+00:00
-- url     : https://prove2.me/submissions/5d963690-087c-4457-a597-0f2784686c47

import Theorems.hex_6a.hex_b5.Thm_Kyprianou_Ch06_terminalLiveMeshRewardLimit
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Mathlib.Tactic
open Classical MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- A finite chronological horizon cuts out a bounded interval of inverse levels. -/
theorem solution {Omega : Type} (X : NNReal → Omega → ℝ)
    (L : NNReal → Omega → NNReal) (w : Omega) (t : NNReal)
    (beta : ℝ) (hb : 0 ≤ beta) (ht : 0 < t)
    (h0 : inverseLocalTime L 0 w = 0)
    (hm : Monotone (fun u => L u w))
    (hR : Antitone (fun u => Real.exp (-beta*runningMaximum X u w)) ∧
      ∀ u, 0 ≤ Real.exp (-beta*runningMaximum X u w) ∧
        Real.exp (-beta*runningMaximum X u w) ≤ 1)
    (hcont : ContinuousWithinAt (fun u => Real.exp (-beta*runningMaximum X u w)) (Iio t) t)
    (hcap : ∀ a b : NNReal, a < b → ∀ x : ℚ, 0 < x →
      (x:ℝ) < runningMaximum X a w →
      ∃ s : NNReal, inverseLocalTime L s w < (b:WithTop NNReal) ∧
        (x:ℝ) ≤ runningMaximum X ((inverseLocalTime L s w).untopD 0) w) :
    (∀ h : ℝ, 0 < h → ∃ n : ℕ,
      h.toNNReal*(n:NNReal) ∈ {s | inverseLocalTime L s w < (t:WithTop NNReal)} ∧
      h.toNNReal*((n+1:ℕ):NNReal) ∉ {s | inverseLocalTime L s w < (t:WithTop NNReal)} ∧
      ∀ k ≠ n, ¬ (inverseLocalTime L (h.toNNReal*(k:NNReal)) w < (t:WithTop NNReal) ∧
        ¬ inverseLocalTime L (h.toNNReal*((k+1:ℕ):NNReal)) w < (t:WithTop NNReal))) ∧
    Tendsto (fun h : ℝ => ∑' n : ℕ,
      if inverseLocalTime L (h.toNNReal*(n:NNReal)) w < (t:WithTop NNReal) ∧
        ¬ inverseLocalTime L (h.toNNReal*((n+1:ℕ):NNReal)) w < (t:WithTop NNReal)
      then Real.exp (-beta*runningMaximum X
        ((inverseLocalTime L (h.toNNReal*(n:NNReal)) w).untopD 0) w) else 0)
      (nhdsWithin 0 (Ioi 0)) (nhds (Real.exp (-beta*runningMaximum X t w))) := by
  let S : Set NNReal := {s | inverseLocalTime L s w < (t:WithTop NNReal)}
  let R (u : NNReal) := Real.exp (-beta*runningMaximum X u w)
  let W (s : NNReal) := R ((inverseLocalTime L s w).untopD 0)
  have hlive (s : NNReal) : s ∈ S ↔ ∃ u < t, s < L u w := by
    change inverseLocalTime L s w < (t:WithTop NNReal) ↔ _
    unfold inverseLocalTime
    constructor
    · intro h
      obtain ⟨_,⟨u,hu,rfl⟩,hut⟩ := sInf_lt_iff.mp h
      exact ⟨u,WithTop.coe_lt_coe.mp hut,hu⟩
    · rintro ⟨u,hut,hu⟩
      exact (sInf_le (show (u:WithTop NNReal) ∈ (fun v : NNReal => (v:WithTop NNReal)) '' {v | s < L v w} from ⟨u,hu,rfl⟩)).trans_lt (WithTop.coe_lt_coe.mpr hut)
  have hz : 0 ∈ S := by
    change inverseLocalTime L 0 w < (t:WithTop NNReal)
    rw [h0]
    exact_mod_cast ht
  have hd (a b : NNReal) (hab : a ≤ b) (hbs : b ∈ S) : a ∈ S := by
    obtain ⟨u,hut,hu⟩ := (hlive b).mp hbs
    exact (hlive a).mpr ⟨u,hut,hab.trans_lt hu⟩
  have hbound : ∃ B : NNReal, ∀ s ∈ S, s ≤ B := by
    refine ⟨L t w,fun s hs => ?_⟩
    obtain ⟨u,hut,hu⟩ := (hlive s).mp hs
    exact hu.le.trans (hm hut.le)
  have hnext (s : NNReal) (hs : s ∈ S) : ∃ r ∈ S, s < r := by
    obtain ⟨u,hut,hu⟩ := (hlive s).mp hs
    obtain ⟨r,hr,hrt⟩ := exists_between hu
    exact ⟨r,(hlive r).mpr ⟨u,hut,hrt⟩,hr⟩
  have hAnti : AntitoneOn W S := by
    intro a ha b hb' hab
    have hle : inverseLocalTime L a w ≤ inverseLocalTime L b w := by
      unfold inverseLocalTime
      exact sInf_le_sInf (image_mono fun u hu => hab.trans_lt hu)
    have hfin1 : inverseLocalTime L a w ≠ ⊤ := ne_of_lt (ha.trans_le le_top)
    have hfin2 : inverseLocalTime L b w ≠ ⊤ := ne_of_lt (hb'.trans_le le_top)
    obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp hfin1
    obtain ⟨v,hv⟩ := WithTop.ne_top_iff_exists.mp hfin2
    rw [← hu,← hv] at hle
    change R ((inverseLocalTime L b w).untopD 0) ≤ R ((inverseLocalTime L a w).untopD 0)
    rw [← hu,← hv,WithTop.untopD_coe,WithTop.untopD_coe]
    exact hR.1 (WithTop.coe_le_coe.mp hle)
  have hpos : ∀ s ∈ S, 0 ≤ W s := fun s _ => (hR.2 _).1
  have hWbd : BddBelow (W '' S) := ⟨0,by rintro _ ⟨s,hs,rfl⟩; exact hpos s hs⟩
  have hlow : ∀ a < t, sInf (W '' S) ≤ R a := by
    intro a hat
    by_contra! hh
    have hlt1 : R a < 1 := hh.trans_le
      ((csInf_le hWbd ⟨0,hz,rfl⟩).trans (hR.2 _).2)
    have hbeta : 0 < beta := by
      by_contra! hbn
      have he : beta = 0 := le_antisymm hbn hb
      simp [R,he] at hlt1
    have hmax : 0 < runningMaximum X a w := by
      have he := Real.exp_lt_one_iff.mp hlt1
      nlinarith
    have hnear : ∃ x : ℚ, 0 < x ∧ (x:ℝ) < runningMaximum X a w ∧
        Real.exp (-beta*(x:ℝ)) < sInf (W '' S) := by
      have hcont' : Continuous (fun z : ℝ => Real.exp (-beta*z)) := by fun_prop
      have hopen : IsOpen {z : ℝ | Real.exp (-beta*z) < sInf (W '' S)} :=
        isOpen_lt hcont' continuous_const
      have hmem : runningMaximum X a w ∈ {z : ℝ | Real.exp (-beta*z) < sInf (W '' S)} := hh
      obtain ⟨eps,heps,he⟩ := Metric.isOpen_iff.mp hopen _ hmem
      obtain ⟨x,hx,hxt⟩ := exists_rat_btwn (show max 0 (runningMaximum X a w-eps) <
        runningMaximum X a w from max_lt hmax (by linarith))
      refine ⟨x,by exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hx),hxt,he ?_⟩
      rw [Metric.mem_ball,Real.dist_eq,abs_of_neg (sub_neg.mpr hxt)]
      linarith [le_max_right (0:ℝ) (runningMaximum X a w-eps)]
    obtain ⟨x,hx,hxt,hxr⟩ := hnear
    obtain ⟨s,hs,hsx⟩ := hcap a t hat x hx hxt
    have hs' : s ∈ S := hs
    have hh' : W s ≤ Real.exp (-beta*(x:ℝ)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hsx (neg_nonpos.mpr hb))
    exact (not_lt_of_ge ((csInf_le hWbd ⟨s,hs',rfl⟩).trans hh')) hxr
  have hf : sInf (W '' S) = R t := by
    apply le_antisymm
    · haveI : NeBot (nhdsWithin t (Iio t)) :=
        nhdsWithin_Iio_neBot' (show (Iio t).Nonempty from ⟨0,ht⟩) le_rfl
      apply le_of_tendsto_of_tendsto tendsto_const_nhds hcont
      filter_upwards [self_mem_nhdsWithin] with a ha
      exact hlow a ha
    · apply le_csInf (show (W '' S).Nonempty from ⟨W 0,0,hz,rfl⟩)
      rintro _ ⟨s,hs,rfl⟩
      have hfin : inverseLocalTime L s w ≠ ⊤ := ne_of_lt (hs.trans_le le_top)
      obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp hfin
      change inverseLocalTime L s w < (t:WithTop NNReal) at hs
      rw [← hu] at hs
      change R t ≤ R ((inverseLocalTime L s w).untopD 0)
      rw [← hu,WithTop.untopD_coe]
      exact hR.1 (WithTop.coe_lt_coe.mp hs).le
  constructor
  · intro h hh
    obtain ⟨B,hB⟩ := hbound
    obtain ⟨k,hk⟩ := exists_nat_gt ((B:ℝ)/h)
    have hk' : h.toNNReal*(k:NNReal) ∉ S := by
      intro hs
      have hc : h*(k:ℝ) ≤ (B:ℝ) := by
        simpa [NNReal.coe_mul,Real.coe_toNNReal _ hh.le] using NNReal.coe_le_coe.mpr (hB _ hs)
      rw [div_lt_iff₀ hh] at hk
      nlinarith
    have he : ∃ n : ℕ, h.toNNReal*((n+1:ℕ):NNReal) ∉ S := by
      refine ⟨k,fun hs => hk' (hd _ _ (mul_le_mul_of_nonneg_left
        (by exact_mod_cast Nat.le_succ k) (show 0 ≤ h.toNNReal from zero_le)) hs)⟩
    let n := Nat.find he
    have hn' : h.toNNReal*((n+1:ℕ):NNReal) ∉ S := Nat.find_spec he
    have hn : h.toNNReal*(n:NNReal) ∈ S := by
      by_cases hn0 : n = 0
      · simpa [hn0] using hz
      · obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hn0
        rw [hj]
        exact not_not.mp (Nat.find_min he (by change j < n; omega))
    refine ⟨n,hn,hn',?_⟩
    intro k hk
    rintro ⟨hks,hks'⟩
    rcases lt_or_gt_of_ne hk with hkn|hnk
    · exact hks' (hd _ _ (mul_le_mul_of_nonneg_left
        (by exact_mod_cast (show k+1 ≤ n by omega)) (show 0 ≤ h.toNNReal from zero_le)) hn)
    · exact hn' (hd _ _ (mul_le_mul_of_nonneg_left
        (by exact_mod_cast (show n+1 ≤ k by omega)) (show 0 ≤ h.toNNReal from zero_le)) hks)
  · change Tendsto (fun h : ℝ => ∑' n : ℕ, if h.toNNReal*(n:NNReal) ∈ S ∧ h.toNNReal*((n+1:ℕ):NNReal) ∉ S then W (h.toNNReal*(n:NNReal)) else 0) (nhdsWithin 0 (Ioi 0)) (nhds (R t))
    rw [← hf]
    apply (terminalLiveMeshRewardLimit S W hz hd hbound hnext hAnti hpos).congr
    intro h
    apply tsum_congr
    intro n
    split_ifs <;> rfl
