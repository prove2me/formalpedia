-- Prove2me | solution 1 for OnlineCRS.Matching.deterministic_remark
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:08:48.277243+00:00
-- url     : https://prove2.me/submissions/2a9b517a-d9c6-4b2a-afcb-7354138aa207

import Mathlib
import Definitions.hex_80.hex_d4.Def_OnlineCRS_Matching_Model
import Theorems.hex_6e.hex_b7.Thm_OnlineCRS_Matching_selectability_event
set_option autoImplicit false
open OnlineCRS.Matching

private def weight {E : Type} [Fintype E] [DecidableEq E]
    (p q : E → ℝ) (A : Finset E) : ℝ :=
  (∏ e ∈ A, p e) * ∏ e ∈ Aᶜ, q e

private lemma active_weight {E : Type} [Fintype E] [DecidableEq E]
    (x : E → ℝ) (A : Finset E) :
    OnlineCRS.Matroid.activeProb x A = weight x (fun e => 1 - x e) A := by
  classical
  unfold OnlineCRS.Matroid.activeProb
  rw [Finset.prod_ite]
  simp [weight, ← Finset.sdiff_eq_filter, Finset.compl_eq_univ_sdiff]

private lemma sum_weight {E : Type} [Fintype E] [DecidableEq E]
    (p q : E → ℝ) : ∑ A : Finset E, weight p q A = ∏ e, (p e + q e) := by
  simpa only [weight] using (Fintype.prod_add p q).symm

private lemma sum_absence {E : Type} [Fintype E] [DecidableEq E]
    (x : E → ℝ) (S : Finset E) :
    (∑ A : Finset E, OnlineCRS.Matroid.activeProb x A * if A ∩ S = ∅ then 1 else 0) =
      ∏ e ∈ S, (1 - x e) := by
  classical
  let p : E → ℝ := fun e => if e ∈ S then 0 else x e
  have hterm (A : Finset E) :
      OnlineCRS.Matroid.activeProb x A * (if A ∩ S = ∅ then 1 else 0) =
        weight p (fun e => 1 - x e) A := by
    rw [active_weight]
    by_cases hd : A ∩ S = ∅
    · rw [if_pos hd, mul_one]
      unfold weight
      congr 1
      apply Finset.prod_congr rfl
      intro e he
      have hn : e ∉ S := by
        intro heS
        have hc : e ∈ A ∩ S := Finset.mem_inter.mpr ⟨he, heS⟩
        simpa only [hd, Finset.notMem_empty] using hc
      simp [p, hn]
    · rw [if_neg hd, mul_zero]
      obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hd
      obtain ⟨heA, heS⟩ := Finset.mem_inter.mp he
      have hz : (∏ e ∈ A, p e) = 0 := Finset.prod_eq_zero heA (by simp [p, heS])
      simp only [weight, hz, zero_mul]
  simp_rw [hterm]
  rw [sum_weight]
  calc
    (∏ e, (p e + (1 - x e))) = ∏ e, if e ∈ S then 1 - x e else 1 := by
      apply Finset.prod_congr rfl
      intro e _
      by_cases he : e ∈ S <;> simp [p, he]
    _ = _ := Fintype.prod_ite_mem S _


open OnlineCRS.Matching EdmondsMatching65.Polyhedron
open scoped Pointwise

private lemma product_complement_lower {E : Type} [Fintype E] [DecidableEq E]
    (x : E → ℝ) (hx0 : ∀ e, 0 ≤ x e) (hx1 : ∀ e, x e ≤ 1) (S : Finset E) :
    1 - ∑ e ∈ S, x e ≤ ∏ e ∈ S, (1 - x e) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert e S he ih =>
      rw [Finset.sum_insert he, Finset.prod_insert he]
      calc
        1 - (x e + ∑ h ∈ S, x h) ≤ (1 - x e) * (1 - ∑ h ∈ S, x h) := by
          nlinarith [mul_nonneg (hx0 e) (Finset.sum_nonneg (s := S) (fun h _ => hx0 h))]
        _ ≤ (1 - x e) * ∏ h ∈ S, (1 - x h) :=
          mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (hx1 e))

theorem solution {V E : Type} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (G : EdmondsMatching65.Polyhedron.Graph V E)
    (b : ℝ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    OnlineCRS.Matroid.IsSelectableDet (EdmondsMatching65.Polyhedron.IsMatching G) (matchingRelax G) b ((1 - b) ^ 2)
      (fun _ => famK G Finset.univ) := by
  classical
  constructor
  · intro x
    refine ⟨?_, ?_, ?_⟩
    · simp [famK, IsMatching]
    · intro I hI J hJI
      simp only [famK, Finset.mem_filter, Finset.mem_univ, true_and] at hI ⊢
      refine ⟨Finset.subset_univ _, ?_⟩
      intro e he f hf hef v hv
      exact hI.2 e (hJI he) f (hJI hf) hef v hv
    · intro I hI
      simpa only [famK, Finset.mem_filter, Finset.mem_univ, Finset.subset_univ, true_and] using hI
  · intro x hx g
    obtain ⟨y, hy, rfl⟩ := hx
    have hx0 : ∀ e, 0 ≤ (b • y) e := fun e => mul_nonneg hb0 (hy.1 e)
    have hdeg (w : V) : ∑ e ∈ edgeStar G w, (b • y) e ≤ b := by
      simpa only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_one] using
        mul_le_mul_of_nonneg_left (hy.2 w) hb0
    have hx1 : ∀ e, (b • y) e ≤ 1 := by
      intro e
      obtain ⟨⟨u, v⟩, he⟩ := Sym2.mk_surjective (G.ends e)
      have hestar : e ∈ edgeStar G u := by simp [edgeStar, ← he]
      exact (Finset.single_le_sum (fun f _ => hx0 f) hestar).trans ((hdeg u).trans hb1)
    obtain ⟨⟨u, v⟩, hg⟩ := Sym2.mk_surjective (G.ends g)
    have hgv : G.ends g = s(u, v) := hg.symm
    have hev (A : Finset E) : OnlineCRS.Matroid.Selectable (famK G Finset.univ) A g ↔
        A ∩ otherIncident G u v g = ∅ := by
      simpa only [Finset.mem_univ, true_and, Finset.inter_univ] using
        OnlineCRS.Matching.selectability_event G Finset.univ A g u v hgv
    have hprob : OnlineCRS.Matroid.selProb (b • y) (famK G Finset.univ) g =
        ∏ e ∈ otherIncident G u v g, (1 - (b • y) e) := by
      unfold OnlineCRS.Matroid.selProb
      simp_rw [hev]
      simpa only [mul_ite, mul_one, mul_zero] using sum_absence (b • y) (otherIncident G u v g)
    have hnon (e : E) : 0 ≤ 1 - (b • y) e := sub_nonneg.mpr (hx1 e)
    have hone (e : E) : 1 - (b • y) e ≤ 1 := by linarith [hx0 e]
    have hstar (w : V) : 1 - b ≤ ∏ e ∈ edgeStar G w, (1 - (b • y) e) :=
      (sub_le_sub_left (hdeg w) 1).trans (product_complement_lower (b • y) hx0 hx1 (edgeStar G w))
    rw [hprob]
    calc
      (1 - b) ^ 2 = (1 - b) * (1 - b) := by ring
      _ ≤ (∏ e ∈ edgeStar G u, (1 - (b • y) e)) *
          ∏ e ∈ edgeStar G v, (1 - (b • y) e) :=
        mul_le_mul (hstar u) (hstar v) (sub_nonneg.mpr hb1)
          (Finset.prod_nonneg (fun e _ => hnon e))
      _ = (∏ e ∈ edgeStar G u ∪ edgeStar G v, (1 - (b • y) e)) *
          ∏ e ∈ edgeStar G u ∩ edgeStar G v, (1 - (b • y) e) :=
        Finset.prod_union_inter.symm
      _ ≤ ∏ e ∈ edgeStar G u ∪ edgeStar G v, (1 - (b • y) e) :=
        mul_le_of_le_one_right (Finset.prod_nonneg (fun e _ => hnon e))
          (Finset.prod_le_one (fun e _ => hnon e) (fun e _ => hone e))
      _ ≤ ∏ e ∈ otherIncident G u v g, (1 - (b • y) e) :=
        Finset.prod_le_prod_of_subset_of_le_one Finset.sdiff_subset
          (fun e _ => hnon e) (fun e _ _ => hone e)
