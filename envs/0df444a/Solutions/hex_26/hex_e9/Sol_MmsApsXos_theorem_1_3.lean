-- Prove2me | solution 1 for MmsApsXos.theorem_1_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:28:16.213511+00:00
-- url     : https://prove2.me/submissions/eddecf69-b627-4455-89c7-aefa3b822263

import Theorems.hex_02.hex_45.Thm_MmsApsXos_theorem_1_2
import Theorems.hex_e8.hex_fe.Thm_MmsApsXos_mms_le_anyPriceDual
open Finset AnyPriceShare.Bidding
private lemma xos_mono {m : ℕ} {v : Finset (Fin m) → ℝ} (hv : DSICHardRev.IsXOS v) :
    Monotone v := by
  obtain ⟨W,hW,hw,hv⟩ := hv
  intro S T hST
  rw [hv,hv]
  exact sup'_le _ _ fun w h => (sum_le_sum_of_subset_of_nonneg hST (fun j _ _ => hw w h j)).trans
    (le_sup' _ h)

private lemma pad {m : ℕ} {v : Finset (Fin m) → ℝ} (hv : DSICHardRev.IsXOS v) :
    ∃ u : Finset (Fin (m+1)) → ℝ, DSICHardRev.IsXOS u ∧
      (∀ T, u (T.map (Fin.succEmb m)) = v T) ∧ v univ ≤ u {0} := by
  classical
  obtain ⟨W,hW,hw,hv⟩ := hv
  let extw (w : Fin m → ℝ) : Fin (m+1) → ℝ := Fin.cons (α := fun _ => ℝ) (max 0 (v univ)) w
  let U := W.image extw
  have hU : U.Nonempty := hW.image _
  let u (S : Finset (Fin (m+1))) := U.sup' hU (fun w => ∑ j ∈ S, w j)
  refine ⟨u, ⟨U,hU,?_,fun _ => rfl⟩,?_,?_⟩
  · rintro _ h j
    obtain ⟨w,hw',rfl⟩ := mem_image.mp h
    refine Fin.cases ?_ (fun i => ?_) j
    · simpa [extw] using (le_max_left 0 (v univ))
    · simpa [extw] using hw w hw' i
  · intro T
    simp [u,U,sup'_image,Function.comp_def, extw,hv T]
  · obtain ⟨w,hw'⟩ := hW
    have := le_sup' (fun w : Fin (m+1) → ℝ => ∑ j ∈ ({0} : Finset _), w j)
      (mem_image_of_mem extw hw')
    exact (le_max_right 0 (v univ)).trans (by simpa [extw,u,U] using this)

private lemma aps_pad {m n : ℕ} (hn : 0 < n) (v : Finset (Fin m) → ℝ)
    (u : Finset (Fin (m+1)) → ℝ) (hm : Monotone v)
    (hmap : ∀ T, u (T.map (Fin.succEmb m)) = v T) (hd : v univ ≤ u {0}) :
    anyPriceDual (1/(n:ℝ)) v univ ≤ anyPriceDual (1/((n:ℝ)+1)) u univ := by
  classical
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  unfold anyPriceDual
  simp only [powerset_univ,mem_univ,true_implies]
  apply csSup_le_csSup
  · refine ⟨univ.sup' univ_nonempty u, ?_⟩
    rintro z ⟨w, hw, _, hz, _⟩
    by_contra! h
    have : ∑ T, w T = 0 := sum_eq_zero fun T _ => hz T ((le_sup' u (mem_univ T)).trans_lt h)
    linarith
  · refine ⟨v ∅, fun T => if T = ∅ then 1 else 0, by simp, ?_, ?_, ?_⟩
    · intro T
      by_cases h : T = ∅ <;> simp [h]
    · intro T h
      by_cases heq : T = ∅ <;> simp_all
    · intro j
      simp [hn'.le]
  · rintro z ⟨w,hw,hp,hz,hl⟩
    have hzu : z ≤ v univ := by
      by_contra! h
      have : ∑ T, w T = 0 := sum_eq_zero fun T _ => hz T ((hm (subset_univ T)).trans_lt h)
      linarith
    let c := 1 / ((n:ℝ)+1)
    let d := (n:ℝ)*c
    have hc : 0 ≤ c := by positivity [c]
    have hdn : 0 ≤ d := mul_nonneg hn'.le hc
    let emb (B : Finset (Fin m)) := B.map (Fin.succEmb m)
    refine ⟨fun T => (if T = {0} then c else 0) + ∑ B, if emb B = T then w B * d else 0,
      ?_, ?_, ?_, ?_⟩
    · rw [sum_add_distrib, sum_comm]
      simp [← sum_mul,hw,c,d]
      field_simp <;> ring
    · intro T
      apply add_nonneg (by split <;> positivity)
      exact sum_nonneg fun B _ => by split <;> first | exact mul_nonneg (hp B) hdn | exact le_rfl
    · intro T hT
      have ht : T ≠ {0} := fun h => by subst T; exact hT.not_ge (hzu.trans hd)
      simp only [if_neg ht,zero_add]
      apply sum_eq_zero
      intro B _
      split
      next h =>
        rw [← h,hmap] at hT
        simp [hz B hT]
      next => rfl
    · intro j
      rw [sum_add_distrib, sum_comm]
      refine Fin.cases ?_ (fun i => ?_) j
      · simp [emb,c,Finset.mem_map]
      · have he (B : Finset (Fin m)) : i.succ ∈ emb B ↔ i ∈ B := by simp [emb,Finset.mem_map]
        simp only [sum_ite_eq',mem_filter,mem_univ,true_and,mem_singleton,Fin.succ_ne_zero,
          if_false,zero_add,sum_ite_eq,he]
        calc
          _ = (∑ B ∈ univ.filter (fun B : Finset (Fin m) => i ∈ B), w B) * d := by
            rw [sum_mul,sum_filter]
          _ ≤ (1/(n:ℝ)) * d := mul_le_mul_of_nonneg_right (hl i) hdn
          _ = _ := by dsimp [d,c]; field_simp

private def uniformAt (α : ℝ) (n : ℕ) :=
  ∀ (m : ℕ) (v : Finset (Fin m) → ℝ), DSICHardRev.IsXOS v →
    ∃ P : Fin m → Fin n, ∀ i, α * anyPriceDual (1/(n:ℝ)) v univ ≤ v (allocBundle P i)

private lemma unpad (α : ℝ) (hα : 0 ≤ α) {n : ℕ} (hn : 0 < n) (h : uniformAt α (n+1)) :
    uniformAt α n := by
  classical
  intro m v hv
  obtain ⟨u,hu,he,hd⟩ := pad hv
  obtain ⟨P,hP⟩ := h _ _ hu
  have hh := mul_le_mul_of_nonneg_left (aps_pad hn v u (xos_mono hv) he hd) hα
  have : NeZero n := ⟨hn.ne'⟩
  let inc := (P 0).succAbove
  let Q : Fin m → Fin n := fun j => Function.invFun inc (P j.succ)
  refine ⟨Q, fun i => ?_⟩
  have hi := hP (inc i)
  push_cast at hi
  apply hh.trans (hi.trans ?_)
  rw [← he]
  apply xos_mono hu
  intro j hj
  have hj' : P j = inc i := (mem_filter.mp hj).2
  refine Fin.cases (motive := fun j => P j = inc i → j ∈ (allocBundle Q i).map (Fin.succEmb m)) ?_ ?_ j hj'
  · intro hz
    exact ((P 0).succAbove_ne i hz.symm).elim
  · intro k hk
    apply mem_map.mpr
    refine ⟨k,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
    dsimp only [Q]
    rw [hk]
    exact Function.leftInverse_invFun Fin.succAbove_right_injective i

theorem solution :
    ∃ α : ℝ, 11 / 40 < α ∧
      (∃ nα : ℕ, ∀ n : ℕ, nα ≤ n →
        ∀ (m : ℕ) (v : Fin n → Finset (Fin m) → ℝ), (∀ i, DSICHardRev.IsXOS (v i)) →
          (∃ P : Fin m → Fin n, ∀ i,
              α * LittleCharity.MMS.mms (v i) n Finset.univ ≤
                v i (AnyPriceShare.Bidding.allocBundle P i)) ∧
          (∃ P : Fin m → Fin n, ∀ i,
              α * AnyPriceShare.Bidding.anyPriceDual (1 / (n : ℝ)) (v i) Finset.univ ≤
                v i (AnyPriceShare.Bidding.allocBundle P i))) ∧
      ∀ n : ℕ, 1 ≤ n → ∀ (m : ℕ) (v : Finset (Fin m) → ℝ), DSICHardRev.IsXOS v →
        α * AnyPriceShare.Bidding.anyPriceDual (1 / (n : ℝ)) v Finset.univ ≤
          LittleCharity.MMS.mms v n Finset.univ := by
  obtain ⟨α,hα,N,hN⟩ := MmsApsXos.theorem_1_2
  have hα0 : 0 ≤ α := by linarith
  refine ⟨α,hα,⟨max 1 N,?_⟩,?_⟩
  · intro n hn m v hv
    obtain ⟨P,hP⟩ := hN n (le_trans (le_max_right _ _) hn) m v hv
    refine ⟨⟨P,fun i => ?_⟩,⟨P,hP⟩⟩
    apply le_trans _ (hP i)
    exact mul_le_mul_of_nonneg_left (MmsApsXos.mms_le_anyPriceDual (by omega) (v i) _) hα0
  · intro n hn m v hv
    have high (k : ℕ) (hk : N ≤ k) : uniformAt α k :=
      fun m v hv => hN k hk m (fun _ => v) (fun _ => hv)
    have allk (d k : ℕ) (hk : 0 < k) (hkd : N ≤ k+d) : uniformAt α k := by
      induction d generalizing k with
      | zero => exact high k (by omega)
      | succ d ih => exact unpad α hα0 hk (ih (k+1) (by omega) (by omega))
    obtain ⟨P,hP⟩ := allk N n hn (by omega) m v hv
    have : NeZero n := ⟨by omega⟩
    apply le_trans _ (le_ciSup (Set.finite_range _).bddAbove P)
    exact le_ciInf fun i => hP i
