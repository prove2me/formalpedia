-- Prove2me | solution 1 for Gleason.IsFrameFunction.eq_latitude_of_normalised
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:59:33.344111+00:00
-- url     : https://prove2.me/submissions/f69f5de6-ca4f-4af9-8084-04d65921677b

module
public import Definitions.hex_79.hex_df.Def_GleasonFinite_Gleason_Piron
public import Definitions.hex_30.hex_9c.Def_GleasonFinite_Gleason_Warmup
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Order.Basic
public import Definitions.hex_29.hex_85.Def_GleasonFinite_Gleason_SimpleFrame
public import Theorems.hex_97.hex_ae.Thm_Gleason_latitude_nonneg
public import Theorems.hex_ae.hex_5a.Thm_Gleason_latitude_le_one
public import Theorems.hex_1f.hex_53.Thm_Gleason_latitude_neg
public import Theorems.hex_dc.hex_ee.Thm_Gleason_IsFrameFunction_equator_le
public import Theorems.hex_95.hex_c9.Thm_Gleason_IsFrameFunction_le_of_latitude_lt
public import Theorems.hex_d1.hex_45.Thm_Gleason_exists_frame_of_latitudes
public import Theorems.hex_d6.hex_6e.Thm_Gleason_le_parallelSup
public import Theorems.hex_0c.hex_2e.Thm_Gleason_parallelInf_le
public import Theorems.hex_20.hex_cd.Thm_Gleason_parallelSup_le_one
public import Theorems.hex_1a.hex_87.Thm_Gleason_parallelInf_nonneg
public import Theorems.hex_23.hex_b1.Thm_Gleason_parallelInf_le_parallelSup
public import Theorems.hex_4e.hex_27.Thm_Gleason_parallelSup_le_parallelInf
public import Theorems.hex_b3.hex_01.Thm_Gleason_parallelSup_zero
public import Theorems.hex_59.hex_17.Thm_Gleason_parallelInf_zero
public import Theorems.hex_7e.hex_df.Thm_Gleason_parallelSup_one
public import Theorems.hex_4b.hex_85.Thm_Gleason_parallelInf_one
public import Theorems.hex_a3.hex_9b.Thm_Gleason_IsFrameFunction_eq_of_triple
public import Theorems.hex_4d.hex_c6.Thm_Gleason_IsFrameFunction_neg_apply
public import Theorems.hex_65.hex_bf.Thm_Gleason_IsFrameFunction_sum_triple
public import Theorems.hex_89.hex_55.Thm_Gleason_eq_self_of_monotone_sum_eq_one
public import Theorems.hex_53.hex_65.Thm_Gleason_exists_unit_orthogonal
public import Theorems.hex_a2.hex_63.Thm_Gleason_inner_cross_left
public import Theorems.hex_21.hex_31.Thm_Gleason_norm_cross_of_orthonormal
public import Theorems.hex_1b.hex_21.Thm_Gleason_orthonormal_cross


set_option autoImplicit false
@[expose] public section
public section
open Matrix Real
open scoped Matrix InnerProductSpace
open Gleason
open Gleason.IsFrameFunction
variable {f : EuclideanSpace ℝ (Fin 3) → ℝ} {W m : ℝ} {p : EuclideanSpace ℝ (Fin 3)}
namespace Gleason.IsFrameFunction
theorem _root_.solution (hf : IsFrameFunction ℝ f W) (hp : ‖p‖ = 1) (hfp : f p = 1)
    (hM : ∀ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 → f u ≤ 1) (hE : ∀ e ∈ equator p, f e = 0) :
    ∀ s : EuclideanSpace ℝ (Fin 3), ‖s‖ = 1 → f s = latitude p s := by
  have hMp : ∀ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 → f u ≤ f p := fun u hu => hfp ▸ hM u hu
  have h0 : ∀ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 → 0 ≤ f u :=
    fun u hu => hf.equator_le hp hMp hE hu
  have hmono : ∀ s t : EuclideanSpace ℝ (Fin 3), s ∈ northern p → t ∈ northern p →
      latitude p s < latitude p t → f s ≤ f t :=
    fun s t hs ht hl => hf.le_of_latitude_lt hp hMp hE hs ht hl
  -- the weight is one
  have hW : W = 1 := by
    obtain ⟨e₁, he₁, hpe₁⟩ := exists_unit_orthogonal p
    have h := hf.eq_of_triple (orthonormal_cross hp he₁ hpe₁)
    rw [hfp, hE e₁ ⟨he₁, hpe₁⟩,
      hE (cross p e₁) ⟨norm_cross_of_orthonormal hp he₁ hpe₁, inner_cross_left p e₁⟩] at h
    linarith
  -- the exceptional set of latitudes where sup and inf differ
  obtain ⟨C, hC⟩ : ∃ C : Set ℝ,
      C = {l | l ∈ Set.Ioo (0 : ℝ) 1 ∧ parallelInf p f l < parallelSup p f l} := ⟨_, rfl⟩
  have hCsub : C ⊆ Set.Ioo 0 1 := by rw [hC]; exact fun l hl => hl.1
  have hagree : ∀ l, l ∈ Set.Icc (0 : ℝ) 1 → l ∉ C →
      parallelInf p f l = parallelSup p f l := by
    intro l hl hlC
    rcases eq_or_lt_of_le hl.1 with rfl | hl0
    · rw [parallelInf_zero hE, parallelSup_zero hE]
    rcases eq_or_lt_of_le hl.2 with rfl | hl1
    · rw [parallelInf_one hp, parallelSup_one hp]
    refine le_antisymm (parallelInf_le_parallelSup hp h0 hM hl) ?_
    by_contra hlt
    push Not at hlt
    exact hlC (by rw [hC]; exact ⟨⟨hl0, hl1⟩, hlt⟩)
  -- it is countable: the gaps are disjoint open intervals
  have hCc : C.Countable := by
    have hdisj : C.PairwiseDisjoint fun l => Set.Ioo (parallelInf p f l) (parallelSup p f l) := by
      intro l hl l' hl' hne
      have hl2 := hCsub hl
      have hl'2 := hCsub hl'
      rcases lt_or_gt_of_ne hne with h | h
      · refine Set.disjoint_left.mpr fun x hx hx' => ?_
        have := parallelSup_le_parallelInf hp hmono hl2.1.le hl'2.2.le h
        linarith [hx.2, hx'.1]
      · refine Set.disjoint_left.mpr fun x hx hx' => ?_
        have := parallelSup_le_parallelInf hp hmono hl'2.1.le hl2.2.le h
        linarith [hx.1, hx'.2]
    exact hdisj.countable_of_isOpen (fun l _ => isOpen_Ioo)
      (fun l hl => Set.nonempty_Ioo.mpr (by rw [hC] at hl; exact hl.2))
  -- Warmup Theorem II on the common value
  have hwarm : ∀ l, l ∈ Set.Icc (0 : ℝ) 1 → l ∉ C → parallelSup p f l = l := by
    refine eq_self_of_monotone_sum_eq_one hCc hCsub (parallelSup_zero hE) ?_ ?_
    · intro a b ha hb _ _ hab
      exact (parallelSup_le_parallelInf hp hmono ha.1 hb.2 hab).trans
        (parallelInf_le_parallelSup hp h0 hM hb)
    · intro a b c ha hb hc haC hbC hcC habc
      obtain ⟨q, hq, hqN, hqa, hqb, hqc⟩ := exists_frame_of_latitudes hp ha.1 hb.1 hc.1 habc
      have hsum := hf.sum_triple hq
      rw [Fin.sum_univ_three, hW] at hsum
      have e0 : f (q 0) = parallelSup p f a := by
        have h1 := le_parallelSup hM (hqN 0)
        have h2 := parallelInf_le h0 (hqN 0)
        rw [hqa] at h1 h2
        rw [hagree a ha haC] at h2
        exact le_antisymm h1 h2
      have e1 : f (q 1) = parallelSup p f b := by
        have h1 := le_parallelSup hM (hqN 1)
        have h2 := parallelInf_le h0 (hqN 1)
        rw [hqb] at h1 h2
        rw [hagree b hb hbC] at h2
        exact le_antisymm h1 h2
      have e2 : f (q 2) = parallelSup p f c := by
        have h1 := le_parallelSup hM (hqN 2)
        have h2 := parallelInf_le h0 (hqN 2)
        rw [hqc] at h1 h2
        rw [hagree c hc hcC] at h2
        exact le_antisymm h1 h2
      linarith
  -- the squeeze: every parallel's supremum is at most its latitude, and its infimum at least
  have hsup_le : ∀ l, l ∈ Set.Icc (0 : ℝ) 1 → parallelSup p f l ≤ l := by
    intro l hl
    rcases eq_or_lt_of_le hl.2 with rfl | hl1
    · exact parallelSup_le_one hp hM ⟨zero_le_one, le_rfl⟩
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨l', hl'⟩ : ∃ l', l' ∈ Set.Ioo l (min 1 (l + ε)) ∧ l' ∉ C := by
      by_contra hcon
      push Not at hcon
      have h := hCc.mono fun x hx => hcon x hx
      rw [Cardinal.Real.Ioo_countable_iff] at h
      exact absurd h (not_le.mpr (lt_min hl1 (by linarith)))
    have hl'I : l' ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨hl.1.trans hl'.1.1.le, hl'.1.2.le.trans (min_le_left _ _)⟩
    calc parallelSup p f l ≤ parallelInf p f l' :=
          parallelSup_le_parallelInf hp hmono hl.1 hl'I.2 hl'.1.1
      _ = parallelSup p f l' := hagree l' hl'I hl'.2
      _ = l' := hwarm l' hl'I hl'.2
      _ ≤ l + ε := hl'.1.2.le.trans (min_le_right _ _)
  have hle_inf : ∀ l, l ∈ Set.Icc (0 : ℝ) 1 → l ≤ parallelInf p f l := by
    intro l hl
    rcases eq_or_lt_of_le hl.1 with rfl | hl0
    · exact parallelInf_nonneg hp h0 ⟨le_rfl, zero_le_one⟩
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨l'', hl''⟩ : ∃ l'', l'' ∈ Set.Ioo (max 0 (l - ε)) l ∧ l'' ∉ C := by
      by_contra hcon
      push Not at hcon
      have h := hCc.mono fun x hx => hcon x hx
      rw [Cardinal.Real.Ioo_countable_iff] at h
      exact absurd h (not_le.mpr (max_lt hl0 (by linarith)))
    have hl''I : l'' ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨(le_max_left _ _).trans hl''.1.1.le, hl''.1.2.le.trans hl.2⟩
    have h1 : l - ε < l'' := lt_of_le_of_lt (le_max_right _ _) hl''.1.1
    have h2 := parallelSup_le_parallelInf hp hmono hl''I.1 hl.2 hl''.1.2
    rw [hwarm l'' hl''I hl''.2] at h2
    linarith
  -- the conclusion on the northern hemisphere, then by `f (−s) = f s`
  have hN : ∀ s : EuclideanSpace ℝ (Fin 3), s ∈ northern p → f s = latitude p s := by
    intro s hs
    have hl : latitude p s ∈ Set.Icc (0 : ℝ) 1 := ⟨latitude_nonneg p s, latitude_le_one hp hs.1⟩
    exact le_antisymm ((le_parallelSup hM hs).trans (hsup_le _ hl))
      ((hle_inf _ hl).trans (parallelInf_le h0 hs))
  intro s hs
  rcases le_or_gt 0 ⟪p, s⟫_ℝ with h | h
  · exact hN s ⟨hs, h⟩
  · have := hN (-s) ⟨by rw [norm_neg, hs], by rw [inner_neg_right]; linarith⟩
    rwa [hf.neg_apply hs, latitude_neg] at this
end Gleason.IsFrameFunction
