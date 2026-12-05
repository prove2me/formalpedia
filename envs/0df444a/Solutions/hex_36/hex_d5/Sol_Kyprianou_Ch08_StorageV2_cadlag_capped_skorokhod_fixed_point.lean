-- Prove2me | solution 1 for Kyprianou.Ch08.StorageV2.cadlag_capped_skorokhod_fixed_point
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:29:51.219428+00:00
-- url     : https://prove2.me/submissions/57aad8bb-94c7-4752-a164-b6d550c53b7d

import Definitions.hex_8f.hex_ef.Def_Kyprianou_Ch08_StorageSkorokhodCore
import Theorems.hex_35.hex_8c.Thm_Kyprianou_Ch08_StorageV2_cadlag_band_supersolution
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open Set Filter Topology Kyprianou.Ch08.StorageV2.DeterministicConstruction

/-! Adapted from the deterministic core of the accepted Avram positive-barrier
proof (Prove2Me submission 240e94d6-648d-401d-ab3e-e97ea0c4d17d). -/

private theorem rsup_le {h : ℝ → ℝ} {t c : ℝ} (H : ∀ s ≤ t, h s ≤ c) : rsup h t ≤ c := by
  haveI : Nonempty (Iic t) := ⟨⟨t, Set.mem_Iic.2 le_rfl⟩⟩
  exact ciSup_le fun s => H s s.2

private theorem le_rsup {h : ℝ → ℝ} {t c s : ℝ} (hb : ∀ u ≤ t, h u ≤ c) (hs : s ≤ t) : h s ≤ rsup h t :=
  le_ciSup (f := fun u : Iic t => h u) ⟨c, by rintro _ ⟨u, rfl⟩; exact hb u u.2⟩ ⟨s, hs⟩

private theorem rsup_mono_fun {h h' : ℝ → ℝ} {t c : ℝ} (hb : ∀ u ≤ t, h' u ≤ c)
    (hh : ∀ u ≤ t, h u ≤ h' u) : rsup h t ≤ rsup h' t :=
  rsup_le fun s hs => (hh s hs).trans (le_rsup hb hs)
private theorem iter_snd (y : ℝ → ℝ) (a : ℝ) (n : ℕ) : (iter y a n).2 = updR y (iter y a n).1 := by
  cases n <;> rfl

private theorem iter_fst_succ (y : ℝ → ℝ) (a : ℝ) (n : ℕ) :
    (iter y a (n + 1)).1 = updL y a (iter y a n).2 := rfl

private theorem updL_le {y : ℝ → ℝ} {a T : ℝ} {L' R' R : ℝ → ℝ} (hL' : Monotone L') (hL0 : ∀ s, 0 ≤ L' s)
    (hband : ∀ s ≤ T, y s - a ≤ L' s - R' s) (hR : ∀ s ≤ T, R s ≤ R' s) {t : ℝ} (ht : t ≤ T) :
    0 ≤ updL y a R t ∧ updL y a R t ≤ L' t := by
  have hb : ∀ u ≤ t, max 0 (y u + R u - a) ≤ L' t := by
    intro u hu
    have h1 := hband u (hu.trans ht); have h2 := hR u (hu.trans ht)
    exact max_le (hL0 t) (by linarith [hL' hu])
  exact ⟨(le_max_left _ _).trans (le_rsup hb le_rfl), rsup_le hb⟩

private theorem updR_le {y : ℝ → ℝ} {T : ℝ} {L' R' L : ℝ → ℝ} (hR' : Monotone R') (hR0 : ∀ s, 0 ≤ R' s)
    (hband : ∀ s ≤ T, L' s - R' s ≤ y s) (hL : ∀ s ≤ T, L s ≤ L' s) {t : ℝ} (ht : t ≤ T) :
    0 ≤ updR y L t ∧ updR y L t ≤ R' t := by
  have hb : ∀ u ≤ t, max 0 (L u - y u) ≤ R' t := by
    intro u hu
    have h1 := hband u (hu.trans ht); have h2 := hL u (hu.trans ht)
    exact max_le (hR0 t) (by linarith [hR' hu])
  exact ⟨(le_max_left _ _).trans (le_rsup hb le_rfl), rsup_le hb⟩

private theorem iter_bound {y : ℝ → ℝ} {a T : ℝ} {L' R' : ℝ → ℝ} (hL' : Monotone L') (hR' : Monotone R')
    (hL0 : ∀ s, 0 ≤ L' s) (hR0 : ∀ s, 0 ≤ R' s)
    (hband : ∀ s ≤ T, y s - a ≤ L' s - R' s ∧ L' s - R' s ≤ y s) (n : ℕ) :
    ∀ t ≤ T, (0 ≤ (iter y a n).1 t ∧ (iter y a n).1 t ≤ L' t) ∧
      (0 ≤ (iter y a n).2 t ∧ (iter y a n).2 t ≤ R' t) := by
  induction n with
  | zero =>
    intro t ht
    refine ⟨⟨le_rfl, hL0 t⟩, ?_⟩
    exact updR_le hR' hR0 (fun s hs => (hband s hs).2) (fun s _ => hL0 s) ht
  | succ n ih =>
    have h1 : ∀ t ≤ T, 0 ≤ (iter y a (n + 1)).1 t ∧ (iter y a (n + 1)).1 t ≤ L' t :=
      fun t ht => updL_le hL' hL0 (fun s hs => (hband s hs).1) (fun s hs => (ih s hs).2.2) ht
    intro t ht
    refine ⟨h1 t ht, ?_⟩
    rw [iter_snd]
    exact updR_le hR' hR0 (fun s hs => (hband s hs).2) (fun s hs => (h1 s hs).2) ht
private theorem band_bounds {y : ℝ → ℝ} {a : ℝ} (hy : PathHyp y a) (T : ℝ) :
    IterBounds y a T := by
  obtain ⟨L', R', h1, h2, h3, h4, h5⟩ :=
    Kyprianou.Ch08.StorageV2.cadlag_band_supersolution y a hy.pos hy.rc hy.ll hy.neg T
  exact ⟨L', R', h1, h2, fun n => iter_bound h1 h2 h3 h4 h5 n, h5, h3, h4⟩

variable {y : ℝ → ℝ} {a : ℝ}

private theorem bdd_fst (hy : PathHyp y a) (t : ℝ) : BddAbove (range fun n => (iter y a n).1 t) := by
  obtain ⟨L', R', -, -, hb, -⟩ := band_bounds hy t
  exact ⟨L' t, by rintro _ ⟨n, rfl⟩; exact (hb n t le_rfl).1.2⟩

private theorem bdd_snd (hy : PathHyp y a) (t : ℝ) : BddAbove (range fun n => (iter y a n).2 t) := by
  obtain ⟨L', R', -, -, hb, -⟩ := band_bounds hy t
  exact ⟨R' t, by rintro _ ⟨n, rfl⟩; exact (hb n t le_rfl).2.2⟩

private theorem le_Lst (hy : PathHyp y a) (n : ℕ) (t : ℝ) : (iter y a n).1 t ≤ Lst y a t :=
  le_ciSup (bdd_fst hy t) n

private theorem le_Rst (hy : PathHyp y a) (n : ℕ) (t : ℝ) : (iter y a n).2 t ≤ Rst y a t :=
  le_ciSup (bdd_snd hy t) n

private theorem Lst_le (hy : PathHyp y a) {T : ℝ} {L' R' : ℝ → ℝ}
    (hb : ∀ n, ∀ t ≤ T, (0 ≤ (iter y a n).1 t ∧ (iter y a n).1 t ≤ L' t) ∧
      (0 ≤ (iter y a n).2 t ∧ (iter y a n).2 t ≤ R' t)) {t : ℝ} (ht : t ≤ T) :
    Lst y a t ≤ L' t ∧ Rst y a t ≤ R' t :=
  ⟨ciSup_le fun n => (hb n t ht).1.2, ciSup_le fun n => (hb n t ht).2.2⟩

private theorem Lst_nonneg (hy : PathHyp y a) (t : ℝ) : 0 ≤ Lst y a t := le_Lst hy 0 t

private theorem Rst_nonneg (hy : PathHyp y a) (t : ℝ) : 0 ≤ Rst y a t :=
  (by obtain ⟨L', R', -, -, hb, -⟩ := band_bounds hy t; exact (hb 0 t le_rfl).2.1 :
    0 ≤ (iter y a 0).2 t).trans (le_Rst hy 0 t)

private theorem fp_Lst (hy : PathHyp y a) : FP y a (Lst y a) (Rst y a) := by
  have bF : ∀ t, ∃ c, ∀ s ≤ t, max 0 (y s + Rst y a s - a) ≤ c := by
    intro t
    obtain ⟨L', R', hL', hR', hb, hband, hL0, hR0⟩ := band_bounds hy t
    refine ⟨L' t, fun s hs => max_le (hL0 t) ?_⟩
    have h1 := (Lst_le hy hb hs).2; have h2 := (hband s hs).1
    linarith [hL' hs]
  have bG : ∀ t, ∃ c, ∀ s ≤ t, max 0 (Lst y a s - y s) ≤ c := by
    intro t
    obtain ⟨L', R', hL', hR', hb, hband, hL0, hR0⟩ := band_bounds hy t
    refine ⟨R' t, fun s hs => max_le (hR0 t) ?_⟩
    have h1 := (Lst_le hy hb hs).1; have h2 := (hband s hs).2
    linarith [hR' hs]
  refine ⟨fun t => ?_, fun t => ?_, bF, bG⟩
  · obtain ⟨c, hc⟩ := bF t
    apply le_antisymm
    · refine ciSup_le fun n => ?_
      cases n with
      | zero => exact (le_max_left _ _).trans (le_rsup hc le_rfl)
      | succ n =>
        rw [iter_fst_succ]
        exact rsup_mono_fun hc fun u _ => max_le_max le_rfl (by linarith [le_Rst hy n u])
    · refine rsup_le fun s hs => max_le (Lst_nonneg hy t) ?_
      have : Rst y a s ≤ Lst y a t - y s + a := by
        refine ciSup_le fun n => ?_
        have h1 : max 0 (y s + (iter y a n).2 s - a) ≤ (iter y a (n + 1)).1 t := by
          rw [iter_fst_succ]
          obtain ⟨L', R', hL', hR', hb, hband, hL0, hR0⟩ := band_bounds hy t
          unfold updL
          refine le_rsup (h := fun u => max 0 (y u + (iter y a n).2 u - a)) (c := L' t)
            (fun u hu => max_le (hL0 t) ?_) hs
          have h1 := (hb n u hu).2.2; have h2 := (hband u hu).1
          linarith [hL' hu]
        linarith [le_max_right 0 (y s + (iter y a n).2 s - a), le_Lst hy (n + 1) t]
      linarith
  · obtain ⟨c, hc⟩ := bG t
    apply le_antisymm
    · refine ciSup_le fun n => ?_
      rw [iter_snd]
      exact rsup_mono_fun hc fun u _ => max_le_max le_rfl (by linarith [le_Lst hy n u])
    · refine rsup_le fun s hs => max_le (Rst_nonneg hy t) ?_
      have : Lst y a s ≤ Rst y a t + y s := by
        refine ciSup_le fun n => ?_
        have h1 : max 0 ((iter y a n).1 s - y s) ≤ (iter y a n).2 t := by
          rw [iter_snd]
          obtain ⟨L', R', hL', hR', hb, hband, hL0, hR0⟩ := band_bounds hy t
          unfold updR
          refine le_rsup (h := fun u => max 0 ((iter y a n).1 u - y u)) (c := R' t)
            (fun u hu => max_le (hR0 t) ?_) hs
          have h1 := (hb n u hu).1.2; have h2 := (hband u hu).2
          linarith [hR' hu]
        linarith [le_max_right 0 ((iter y a n).1 s - y s), le_Rst hy n t]
      linarith


theorem solution (y : ℝ → ℝ) (a : ℝ) (hy : PathHyp y a) :
    FP y a (Lst y a) (Rst y a) ∧ (∀ T, IterBounds y a T) := by
  exact ⟨fp_Lst hy, band_bounds hy⟩
