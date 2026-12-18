-- Prove2me | solution 1 for Kahana2026.target_sharp
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T05:19:22.651826+00:00
-- url     : https://prove2.me/submissions/ec94d1d2-a652-4f1e-a393-bffa29760960

import Theorems.hex_65.hex_1d.Thm_Kahana2026_target_least
import Theorems.hex_80.hex_70.Thm_Kahana2026_target_range
import Theorems.hex_ea.hex_44.Thm_Kahana2026_rv_antitone
import Theorems.hex_7b.hex_b4.Thm_Kahana2026_pre_rv_m
import Mathlib

open Finset Kahana2026

-- Include ties at the cutoff, so the selected prefix is nonempty even for total zero.
private lemma capped_prefix {v : ℕ → ℝ} (hv : Antitone v) {m : ℕ} (hm : 0 < m)
    {g : ℝ} (hg : g ≤ v 0) :
    ∃ h ∈ Icc 1 m, (∑ k ∈ range m, max (v k - g) 0) = pre v h - (h : ℝ) * g := by
  classical
  have hex : ∃ k : ℕ, m ≤ k ∨ v k < g := ⟨m, Or.inl le_rfl⟩
  let h := Nat.find hex
  have hs : m ≤ h ∨ v h < g := Nat.find_spec hex
  have hl : 1 ≤ h := by
    by_contra! h0
    rw [show h = 0 by omega] at hs
    exact hs.elim (Nat.not_le.mpr hm) (not_lt.mpr hg)
  have hu : h ≤ m := Nat.find_min' hex (Or.inl le_rfl)
  refine ⟨h, mem_Icc.mpr ⟨hl, hu⟩, ?_⟩
  calc
    _ = ∑ k ∈ range h, max (v k - g) 0 := by
      symm
      apply sum_subset (range_mono hu)
      intro k hkm hkh
      have hk := le_of_not_gt (mt mem_range.mpr hkh)
      have hh : v h < g := hs.resolve_left (not_le.mpr (hk.trans_lt (mem_range.mp hkm)))
      exact max_eq_right (sub_nonpos.mpr ((hv hk).trans hh.le))
    _ = ∑ k ∈ range h, (v k - g) := by
      refine sum_congr rfl fun k hk => max_eq_left (sub_nonneg.mpr ?_)
      exact le_of_not_gt fun he => Nat.find_min hex (mem_range.mp hk) (Or.inr he)
    _ = _ := by simp [pre, sum_sub_distrib]

theorem solution {I : Type} [Fintype I] [Nonempty I] {m : ℕ} [NeZero m]
    {A : Fin m → Type} [∀ t, Fintype (A t)] [∀ t, Nonempty (A t)]
    (u0 : I → (t : Fin m) → A t → ℝ) (hu0 : ∀ i t a, 0 ≤ u0 i t a) (i : I) (lam : ℝ)
    (hlam0 : 0 ≤ lam) (hlam : lam < tau u0 i) :
    ∃ u : I → Fin m → Fin 2 → ℝ, (∀ j t a, 0 ≤ u j t a) ∧ (∀ t, peak u i t = peak u0 i t) ∧
      ∃ c : Outcome (fun _ : Fin m => Fin 2), lam ≤ util u i c ∧ ¬ (Prop1At u i c ∧ RRSAt u i c) := by
  classical
  let v := rv u0 i
  have hv : Antitone v := rv_antitone u0 hu0 i
  have hn (k : ℕ) : 0 ≤ v k := by
    have h := hv (show k ≤ k+m by omega)
    simpa [v, rv, show ¬ k+m < m by omega] using h
  have hp (t : Fin m) : 0 ≤ peak u0 i t := by
    let a : A t := Classical.choice (inferInstance : Nonempty (A t))
    exact (hu0 i t a).trans (le_sup' (u0 i t) (mem_univ a))
  let f : ℝ → ℝ := fun r => ∑ k ∈ range m, max (v k - r) 0
  have hcont : Continuous f := by unfold f; fun_prop
  have htop : f (v 0) = 0 := sum_eq_zero fun k _ =>
    max_eq_right (sub_nonpos.mpr (hv (Nat.zero_le k)))
  have hbot : lam ≤ f 0 := by
    have he : f 0 = pre v m := by simp [f, pre, max_eq_left (hn _)]
    rw [he, show pre v m = _ from pre_rv_m u0 i]
    have hn1 : (1 : ℝ) ≤ Fintype.card I := by exact_mod_cast (Fintype.card_pos (α := I))
    exact (hlam.le.trans (target_range u0 hu0 i).2).trans
      (div_le_self (sum_nonneg fun t _ => hp t) hn1)
  obtain ⟨g, ⟨hg0, hgv⟩, htotal⟩ := intermediate_value_Icc' (hn 0) hcont.continuousOn
    (show lam ∈ Set.Icc (f (v 0)) (f 0) from ⟨htop.trans_le hlam0, hbot⟩)
  let u : I → Fin m → Fin 2 → ℝ := fun _ t a =>
    if a = 0 then max (peak u0 i t - g) 0 else peak u0 i t
  let c : Outcome (fun _ : Fin m => Fin 2) := fun _ => 0
  have hpeak (t : Fin m) : peak u i t = peak u0 i t := by
    apply le_antisymm
    · refine sup'_le _ _ fun a _ => ?_
      change (if a = 0 then max (peak u0 i t - g) 0 else peak u0 i t) ≤ peak u0 i t
      split
      · exact max_le (sub_le_self _ hg0) (hp t)
      · exact le_rfl
    · exact le_sup' (u i t) (mem_univ (1 : Fin 2))
  have hutil : util u i c = lam := by
    calc
      _ = ∑ t, max (peak u0 i t - g) 0 := rfl
      _ = ∑ j : Fin m, max (peak u0 i (ranking u0 i j) - g) 0 :=
        (Equiv.sum_comp (ranking u0 i) (fun t => max (peak u0 i t - g) 0)).symm
      _ = f g := by
        unfold f
        rw [← Fin.sum_univ_eq_sum_range]
        simp [v, rv]
      _ = lam := htotal
  refine ⟨u, ?_, hpeak, c, hutil.ge, ?_⟩
  · intro j t a
    unfold u
    split
    · exact le_max_right _ _
    · exact hp t
  · rintro ⟨⟨t, ht⟩, hrrs⟩
    have hshare : propShare u i = propShare u0 i := by simp [propShare, hpeak]
    have hrank : ranking u i = ranking u0 i := by simp [ranking, hpeak]
    have hrv : rv u i = rv u0 i := by funext k; simp [rv, hrank, hpeak]
    rw [hutil, hpeak, hshare] at ht
    have hgap : propShare u0 i ≤ lam + g := by
      change propShare u0 i ≤ lam - max (peak u0 i t - g) 0 + peak u0 i t at ht
      linarith [le_max_left (peak u0 i t - g) 0]
    unfold RRSAt at hrrs
    rw [hutil, hrv] at hrrs
    apply hlam.not_ge
    apply (target_least u0 hu0 i).2.2 lam hrrs
    obtain ⟨h, hh, he⟩ := capped_prefix hv (NeZero.pos m) hgv
    have hsum : pre v h - (h : ℝ) * g = lam := he.symm.trans htotal
    refine ⟨h, hh, ?_⟩
    change (h : ℝ) * propShare u0 i ≤ pre v h + ((h : ℝ) - 1) * lam
    linarith only [hsum, mul_le_mul_of_nonneg_left hgap (Nat.cast_nonneg (α := ℝ) h)]
