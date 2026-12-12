-- Prove2me | solution 1 for CongestionApproxPNE.alphaBound_attained
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-12T01:36:09.060614+00:00
-- url     : https://prove2.me/submissions/c200f80a-4870-49d0-a724-47553ac755e7

import Definitions.hex_b8.hex_16.Def_CongestionApproxPNE_alphaBound

set_option autoImplicit false
open CongestionApproxPNE Set Topology

private lemma ratio_upper (d n k : ℕ) {w β : ℝ} (hw : 0 ≤ w) (hb : 0 ≤ β) :
    ratioOne d n k w β ≤ (1 + w) ^ d := by
  unfold ratioOne
  apply (div_le_iff₀ (by positivity)).mpr
  have h : 1 ≤ (1 + w) ^ d * (1 + (n : ℝ) * w) ^ k :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith))
      (one_le_pow₀ (le_add_of_nonneg_right (by positivity)))
  rw [mul_add, mul_comm ((1 + w) ^ d) ((n : ℝ) * β)]
  exact add_le_add_left h _

private lemma small_load (d n k : ℕ) {w β : ℝ} (hw : 0 ≤ w) (hw1 : w ≤ 1)
    (hb : 0 ≤ β) (hden : 0 < ((n : ℝ) * w) ^ k + β * (1 + w) ^ d)
    (h : 1 < ratioTwo d n k w β) : (n : ℝ) * w < 2 := by
  by_contra! hlarge
  have hx := pow_le_pow_left₀ (by linarith : 0 ≤ 1 + w)
    (by linarith : 1 + w ≤ (n : ℝ) * w) k
  have hy := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hw (by linarith : w ≤ 1 + w) d) hb
  unfold ratioTwo at h
  have := (lt_div_iff₀ hden).mp h
  linarith only [hx, hy, this]

private lemma compact_values (d N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    IsCompact (⋃ n ∈ Icc 1 N, ⋃ k ∈ Icc 1 d,
      (fun p : ℝ × ℝ => min (ratioOne d n k p.1 p.2) (ratioTwo d n k p.1 p.2)) ''
        (Icc ε 1 ×ˢ Icc 0 1)) := by
  refine (finite_Icc 1 N).isCompact_biUnion fun n hn =>
    (finite_Icc 1 d).isCompact_biUnion fun k _ =>
      (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn ?_
  have hn' : 0 < n := hn.1
  apply ContinuousOn.inf
  · unfold ratioOne
    refine ContinuousOn.div₀ (by fun_prop) (by fun_prop) ?_
    intro p hp
    have hw := hε.trans_le hp.1.1
    have hb : 0 ≤ p.2 := hp.2.1
    positivity
  · unfold ratioTwo
    refine ContinuousOn.div₀ (by fun_prop) (by fun_prop) ?_
    intro p hp
    have hw := hε.trans_le hp.1.1
    have hb : 0 ≤ p.2 := hp.2.1
    positivity

theorem solution (d : ℕ) (hd : 2 ≤ d) (h1 : 1 < alphaBound d) :
    ∃ (n k : ℕ) (w β : ℝ), 1 ≤ k ∧ k ≤ d ∧ 0 < w ∧ w ≤ 1 ∧ 0 ≤ β ∧ β ≤ 1 ∧
      0 < ((n : ℝ) * w) ^ k + β * (1 + w) ^ d ∧
      min (ratioOne d n k w β) (ratioTwo d n k w β) = alphaBound d := by
  let S := {r : ℝ | ∃ (n k : ℕ) (w β : ℝ), 1 ≤ k ∧ k ≤ d ∧ 0 ≤ w ∧ w ≤ 1 ∧
    0 ≤ β ∧ β ≤ 1 ∧ 0 < ((n : ℝ) * w) ^ k + β * (1 + w) ^ d ∧
    r = min (ratioOne d n k w β) (ratioTwo d n k w β)}
  have hS : S.Nonempty :=
    ⟨_, 1, 1, 1, 1, le_rfl, by omega, zero_le_one, le_rfl, zero_le_one, le_rfl,
      by positivity, rfl⟩
  have hB : BddAbove S := by
    refine ⟨(2 : ℝ) ^ d, ?_⟩
    rintro _ ⟨n,k,w,β,_,_,hw,hw1,hb,_,_,rfl⟩
    exact (min_le_left _ _).trans ((ratio_upper d n k hw hb).trans
      (pow_le_pow_left₀ (by positivity) (by linarith) _))
  -- Cut off the part of the range that is safely below the supremum.
  obtain ⟨c, hc, hsup⟩ := exists_between h1
  have hcont : ContinuousAt (fun w : ℝ => (1+w)^d) 0 := by fun_prop
  obtain ⟨ε, hε, hnear⟩ := Metric.mem_nhds_iff.mp
    (hcont.preimage_mem_nhds (Iio_mem_nhds (a := c) (by simpa using hc)))
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
  let T := ⋃ n ∈ Icc 1 N, ⋃ k ∈ Icc 1 d,
      (fun p : ℝ × ℝ => min (ratioOne d n k p.1 p.2) (ratioTwo d n k p.1 p.2)) ''
        (Icc ε 1 ×ˢ Icc 0 1)
  have hT : IsCompact T := compact_values d N hε
  have capture : ∀ r ∈ S, c < r → r ∈ T := by
    rintro _ ⟨n,k,w,β,hk,hkd,hw,hw1,hb,hb1,hden,rfl⟩ hr
    obtain ⟨hleft,hright⟩ := lt_min_iff.mp hr
    have hlow : ε ≤ w := by
      by_contra! hlt
      have hwball : w ∈ Metric.ball (0 : ℝ) ε := by
        simpa [Metric.mem_ball, Real.dist_eq, abs_of_nonneg hw] using hlt
      have hsmall : (1 + w) ^ d < c := hnear hwball
      exact hsmall.not_ge (hleft.trans_le (ratio_upper d n k hw hb)).le
    have hn : 1 ≤ n := by
      by_contra! hz
      have hn0 : n = 0 := by omega
      have hh := hc.trans hleft
      simp [hn0, ratioOne] at hh
    have hnN : n ≤ N := by
      have hload := small_load d n k hw hw1 hb hden (hc.trans hright)
      have hreal : (n : ℝ) < 2 / ε := (lt_div_iff₀ hε).mpr
        ((mul_le_mul_of_nonneg_left hlow (Nat.cast_nonneg n)).trans_lt hload)
      exact_mod_cast (hreal.trans hN).le
    exact mem_iUnion₂.mpr ⟨n, ⟨hn,hnN⟩, mem_iUnion₂.mpr
      ⟨k, ⟨hk,hkd⟩, (w,β), ⟨⟨hlow,hw1⟩,⟨hb,hb1⟩⟩, rfl⟩⟩
  -- A maximum of T is an upper bound for all of S, and itself belongs to S.
  obtain ⟨a,ha,hca⟩ := exists_lt_of_lt_csSup hS hsup
  have haT := capture a ha hca
  have hle : sSup S ≤ sSup T := by
    apply csSup_le hS
    intro r hr
    rcases le_or_gt r c with h | h
    · exact (h.trans hca.le).trans (le_csSup hT.bddAbove haT)
    · exact le_csSup hT.bddAbove (capture r hr h)
  obtain ⟨n,hn,hm⟩ := mem_iUnion₂.mp (hT.sSup_mem ⟨a, haT⟩)
  obtain ⟨k,hk,⟨w,β⟩,hp,heq⟩ := mem_iUnion₂.mp hm
  have hw : 0 < w := hε.trans_le hp.1.1
  have hb : 0 ≤ β := hp.2.1
  have hn0 : 0 < n := hn.1
  have hden : 0 < ((n : ℝ) * w) ^ k + β * (1 + w) ^ d := by positivity
  refine ⟨n,k,w,β,hk.1,hk.2,hw,hp.1.2,hb,hp.2.2,hden,le_antisymm ?_ ?_⟩
  · exact le_csSup hB ⟨n,k,w,β,hk.1,hk.2,hw.le,hp.1.2,hb,hp.2.2,hden,rfl⟩
  · exact hle.trans heq.ge
