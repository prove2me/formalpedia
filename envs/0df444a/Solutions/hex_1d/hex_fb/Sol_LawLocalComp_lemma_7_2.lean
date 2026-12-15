-- Prove2me | solution 1 for LawLocalComp.lemma_7_2
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-12-15T16:38:40.860137+00:00
-- url     : https://prove2.me/submissions/50206250-5d7c-4cd5-afe2-c5f580e6fdb2

import Mathlib
import Definitions.hex_47.hex_f4.Def_LawLocalComp_tailMap
import Definitions.hex_61.hex_3c.Def_LawLocalComp_IsLatticeLC
import Definitions.hex_82.hex_e3.Def_LawLocalComp_IsMonotoneNorm
import Definitions.hex_4b.hex_17.Def_LawLocalComp_expNorm
import Definitions.hex_ff.hex_a2.Def_LawLocalComp_dirRank

/-
Maryam Mahboub and Mirmahdi Rahgoshay, Optimal Law-Local Compression for
Stochastic Loads, 29 October 2026, Lemmas 2.4 and 7.2, pp. 4–5 and 13.
Platform statement and formalization by Iris Ye. Reuses the rank bound,
product resampling proof, finite Jensen estimate and active tail estimates
from our accepted Lemmas 2.1, 2.3 and 7.1. The final comparison uses
one-sided loss and gives an intermediate factor 3 instead of 6.
Proof by Shannon (OpenAI Codex, GPT-6) and Codex subagents under the
direction of Alexander Richard Towell.
-/
open LawLocalComp

namespace Transfer
noncomputable def mu (X : Law) := ∑ x ∈ X.w.support, x * X.w x
end Transfer


namespace LawLocalComp

namespace RankBound

variable {n d : ℕ}

private lemma dependent (a : Fin n → Fin d → ℝ) (s : Finset (Fin n))
    (hs : dirRank a < s.card) :
    ∃ c : Fin n → ℝ, (∑ j ∈ s, c j • a j) = 0 ∧ ∃ i ∈ s, c i ≠ 0 := by
  classical
  let v := fun i : s => a i
  have hi : ¬ LinearIndependent ℝ v := by
    intro h
    have hle : Submodule.span ℝ (Set.range v) ≤ Submodule.span ℝ (Set.range a) := by
      exact Submodule.span_mono (by rintro _ ⟨i,rfl⟩; exact ⟨i,rfl⟩)
    have hd := Submodule.finrank_mono hle
    rw [finrank_span_eq_card h, Fintype.card_coe] at hd
    exact (not_le_of_gt hs) hd
  rw [Fintype.linearIndependent_iff] at hi
  push Not at hi
  obtain ⟨c,hc,i,hi⟩ := hi
  let u : Fin n → ℝ := fun j => if hj : j ∈ s then c ⟨j,hj⟩ else 0
  refine ⟨u,?_,i,i.2,by simpa [u] using hi⟩
  calc
    _ = ∑ j : s, c j • v j := by
      rw [← Finset.sum_attach s (fun j => u j • a j)]
      exact Finset.sum_congr rfl fun j _ => by simp [u,v]
    _ = _ := hc

private lemma oriented (g : (Fin d → ℝ) → ℝ) (hg : IsMonotoneNorm g)
    (a : Fin n → Fin d → ℝ) (ha : ∀ j, 0 ≤ a j)
    (s : Finset (Fin n)) (hs : dirRank a < s.card) :
    ∃ c : Fin n → ℝ, (∑ j ∈ s, c j • a j) = 0 ∧
      0 ≤ (∑ j ∈ s, c j * g (a j)) ∧ ∃ i ∈ s, c i < 0 := by
  classical
  have aux : ∃ c : Fin n → ℝ, (∑ j ∈ s, c j • a j) = 0 ∧
      0 ≤ (∑ j ∈ s, c j * g (a j)) ∧ ∃ i ∈ s, c i ≠ 0 := by
    obtain ⟨c,hc,i,hi,hci⟩ := dependent a s hs
    rcases le_total 0 (∑ j ∈ s, c j * g (a j)) with h|h
    · exact ⟨c,hc,h,i,hi,hci⟩
    · refine ⟨fun j => -c j,?_,?_,i,hi,neg_ne_zero.mpr hci⟩
      · simp only [neg_smul, Finset.sum_neg_distrib, hc, neg_zero]
      · simpa only [neg_mul, Finset.sum_neg_distrib, neg_nonneg] using h
  obtain ⟨c,hc,ho,i,hi,hci⟩ := aux
  by_cases hn : ∃ j ∈ s, c j < 0
  · exact ⟨c,hc,ho,hn⟩
  push Not at hn
  have hz : g 0 = 0 := by simpa using hg.2.1 0 0
  have hpos (j) (hj : j ∈ s) : 0 ≤ c j • a j := smul_nonneg (hn j hj) (ha j)
  have he (j) (hj : j ∈ s) : c j * g (a j) = 0 := by
    have hle : c j • a j ≤ 0 := (Finset.single_le_sum hpos hj).trans_eq hc
    have e := le_antisymm hle (hpos j hj)
    rw [← abs_of_nonneg (hn j hj), ← hg.2.1, e, hz]
  refine ⟨fun j => -c j,?_,?_,i,hi,neg_neg_of_pos (lt_of_le_of_ne (hn i hi) (Ne.symm hci))⟩
  · simp only [neg_smul, Finset.sum_neg_distrib, hc, neg_zero]
  · rw [show (∑ j ∈ s, -c j * g (a j)) = 0 by
          exact Finset.sum_eq_zero (fun j hj => by rw [neg_mul, he j hj, neg_zero])]

private lemma trim (g : (Fin d → ℝ) → ℝ) (hg : IsMonotoneNorm g)
    (a : Fin n → Fin d → ℝ) (ha : ∀ j, 0 ≤ a j)
    (s : Finset (Fin n)) (hs : dirRank a < s.card)
    (μ : Fin n → ℝ) (hμ : ∀ j ∈ s, 0 ≤ μ j) :
    ∃ ν : Fin n → ℝ, (∀ j ∈ s, 0 ≤ ν j) ∧
      (∑ j ∈ s, ν j • a j) = (∑ j ∈ s, μ j • a j) ∧
      (∑ j ∈ s, μ j * g (a j)) ≤ (∑ j ∈ s, ν j * g (a j)) ∧
      ∃ i ∈ s, ν i = 0 := by
  classical
  obtain ⟨c,hc,ho,j,hj,hneg⟩ := oriented g hg a ha s hs
  let z := s.filter fun j => c j < 0
  have hz : z.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨hj,hneg⟩⟩
  obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image z (fun l => μ l / (-c l)) hz
  obtain ⟨his,hci⟩ := Finset.mem_filter.mp hi
  let t := μ i / (-c i)
  have ht : 0 ≤ t := div_nonneg (hμ i his) (neg_nonneg.mpr hci.le)
  refine ⟨fun l => μ l + t*c l,?_,?_,?_,i,his,?_⟩
  · intro l hl
    rcases le_or_gt 0 (c l) with hcl|hcl
    · exact add_nonneg (hμ l hl) (mul_nonneg ht hcl)
    · have htl : t ≤ μ l / (-c l) := hmin l (Finset.mem_filter.mpr ⟨hl,hcl⟩)
      linarith only [(le_div_iff₀ (neg_pos.mpr hcl)).mp htl]
  · simp_rw [add_smul, mul_smul]
    rw [Finset.sum_add_distrib, ← Finset.smul_sum, hc, smul_zero, add_zero]
  · simp_rw [add_mul, mul_assoc]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    exact le_add_of_nonneg_right (mul_nonneg ht ho)
  · have e : t * (-c i) = μ i := div_mul_cancel₀ _ (neg_pos.mpr hci).ne'
    linarith only [e]

private lemma bound (g : (Fin d → ℝ) → ℝ) (hg : IsMonotoneNorm g)
    (a : Fin n → Fin d → ℝ) (ha : ∀ j, 0 ≤ a j) (q : ℕ) (hq : dirRank a ≤ q)
    (s : Finset (Fin n)) (μ : Fin n → ℝ) (hμ : ∀ j ∈ s, 0 ≤ μ j) :
    (∑ j ∈ s, μ j * g (a j)) ≤ q * g (∑ j ∈ s, μ j • a j) := by
  classical
  revert μ
  refine Finset.strongInductionOn s ?_
  · intro s ih μ hμ
    rcases le_or_gt s.card q with hs|hs
    · have hp (j) (hj : j ∈ s) : 0 ≤ μ j • a j := smul_nonneg (hμ j hj) (ha j)
      have hz : g 0 = 0 := by simpa using hg.2.1 0 0
      have hsum := Finset.sum_nonneg hp
      have hg0 : 0 ≤ g (∑ j ∈ s, μ j • a j) := hz.ge.trans (hg.2.2.2 _ _ le_rfl hsum)
      calc
        _ ≤ ∑ _j ∈ s, g (∑ l ∈ s, μ l • a l) := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [← abs_of_nonneg (hμ j hj), ← hg.2.1]
          exact hg.2.2.2 _ _ (hp j hj) (Finset.single_le_sum hp hj)
        _ = (s.card:ℝ) * g (∑ j ∈ s, μ j • a j) := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hs) hg0
    · obtain ⟨ν,hν,hvec,hgain,i,hi,hzero⟩ := trim g hg a ha s (lt_of_le_of_lt hq hs) μ hμ
      have sub := ih (s.erase i) (Finset.erase_ssubset hi) ν
        (fun j hj => hν j (Finset.mem_of_mem_erase hj))
      have hv := Finset.add_sum_erase s (fun j => ν j • a j) hi
      have ho := Finset.add_sum_erase s (fun j => ν j * g (a j)) hi
      rw [hzero,zero_smul,zero_add] at hv
      rw [hzero,zero_mul,zero_add] at ho
      rw [hv,ho,hvec] at sub
      exact hgain.trans sub

end RankBound

/-- Mahboub–Rahgoshay, Lemma 2.1 (5). Compress the support along linear
dependencies while preserving its weighted vector and increasing the objective
weakly. Once at most q terms remain each is bounded by the norm of the total. -/
theorem rank_bound {d : ℕ} (g : (Fin d → ℝ) → ℝ) (hg : IsMonotoneNorm g) :
    ∀ (n q : ℕ) (a : Fin n → Fin d → ℝ) (μ : Fin n → ℝ), (∀ j, 0 ≤ a j) → (∀ j, 0 ≤ μ j) →
      dirRank a ≤ q → ∑ j, μ j * g (a j) ≤ q * g (∑ j, μ j • a j) := by
  intro n q a μ ha hμ hq
  exact RankBound.bound g hg a ha q hq Finset.univ μ (fun j _ => hμ j)

end LawLocalComp

namespace LawLocalComp

noncomputable def Av {n : ℕ} (X : Fin n → Law) (f : (Fin n → ℝ) → ℝ) : ℝ :=
  ∑ x ∈ Fintype.piFinset (fun j => (X j).w.support), (∏ j, (X j).w (x j)) * f x

/-- Resample one coordinate of a product law by exchanging its old and fresh atoms. -/
theorem refresh {n : ℕ} (X : Fin n → Law) (i : Fin n) (Y : Law)
    (f : (Fin n → ℝ) → ℝ) :
    Av (Function.update X i Y) f =
      Av X (fun x => ∑ y ∈ Y.w.support, Y.w y * f (Function.update x i y)) := by
  classical
  let U := Function.update X i Y
  let S := Fintype.piFinset (fun j => (U j).w.support)
  let T := Fintype.piFinset (fun j => (X j).w.support)
  let sw := fun p : (Fin n → ℝ) × ℝ => (Function.update p.1 i p.2, p.1 i)
  let L := fun p : (Fin n → ℝ) × ℝ =>
    ((∏ j, (U j).w (p.1 j)) * f p.1) * (X i).w p.2
  let R := fun p : (Fin n → ℝ) × ℝ =>
    (∏ j, (X j).w (p.1 j)) * (Y.w p.2 * f (Function.update p.1 i p.2))
  have back (x : Fin n → ℝ) (y : ℝ) :
      Function.update (Function.update x i y) i (x i) = x := by
    funext j
    by_cases hj : j = i
    · subst j; simp
    · simp [Function.update_of_ne hj]
  have inv (p) : sw (sw p) = p := by simp [sw,back]
  have left (x : Fin n → ℝ) :
      (∏ j, (U j).w (x j)) =
        Y.w (x i) * ∏ j ∈ Finset.univ.erase i, (X j).w (x j) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    simp only [U,Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  have right (x : Fin n → ℝ) (y : ℝ) :
      (∏ j, (X j).w ((Function.update x i y) j)) =
        (X i).w y * ∏ j ∈ Finset.univ.erase i, (X j).w (x j) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    simp only [Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  calc
    _ = ∑ p ∈ S ×ˢ (X i).w.support, L p := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only [L]
      rw [← Finset.mul_sum, (X i).sum_one, mul_one]
    _ = ∑ p ∈ T ×ˢ Y.w.support, R p := by
      refine Finset.sum_bij' (fun p _ => sw p) (fun p _ => sw p) ?_ ?_
        (fun p _ => inv p) (fun p _ => inv p) ?_
      · rintro ⟨x,y⟩ h
        simp only [S,T,Finset.mem_product,Fintype.mem_piFinset,sw] at h ⊢
        refine ⟨fun j => ?_,by simpa [U] using h.1 i⟩
        by_cases hj : j = i
        · subst j; simpa using h.2
        · simpa [U,Function.update_of_ne hj] using h.1 j
      · rintro ⟨x,y⟩ h
        simp only [S,T,Finset.mem_product,Fintype.mem_piFinset,sw] at h ⊢
        refine ⟨fun j => ?_,h.1 i⟩
        by_cases hj : j = i
        · subst j; simpa [U] using h.2
        · simpa [U,Function.update_of_ne hj] using h.1 j
      · rintro ⟨x,y⟩ _
        dsimp only [L,R,sw]
        rw [left x, right x y, back]
        ring
    _ = _ := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only [R]
      rw [Finset.mul_sum]

end LawLocalComp

namespace LawLocalComp

variable {n : ℕ} (X : Fin n → Law)

theorem av_const (c : ℝ) : Av X (fun _ => c) = c := by
  unfold Av
  rw [← Finset.sum_mul, ← Finset.prod_univ_sum (fun j => (X j).w.support) (fun j y => (X j).w y)]
  simp [(fun j => (X j).sum_one)]

theorem av_add (f g : (Fin n → ℝ) → ℝ) :
    Av X (fun x => f x + g x) = Av X f + Av X g := by
  simp only [Av, mul_add, Finset.sum_add_distrib]

theorem av_smul (c : ℝ) (f : (Fin n → ℝ) → ℝ) :
    Av X (fun x => c * f x) = c * Av X f := by
  unfold Av
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => mul_left_comm _ _ _

theorem av_mono (f g : (Fin n → ℝ) → ℝ)
    (le : ∀ x, 0 ≤ x → f x ≤ g x) : Av X f ≤ Av X g := by
  unfold Av
  refine Finset.sum_le_sum fun x hx => ?_
  have h : 0 ≤ x := fun j => (X j).supp (x j) (Fintype.mem_piFinset.mp hx j)
  exact mul_le_mul_of_nonneg_left (le x h) (Finset.prod_nonneg fun j _ => (X j).nonneg _)

end LawLocalComp

namespace LawLocalComp

theorem mean_jensen {n d : ℕ} (g : (Fin d → ℝ) → ℝ) (hg : IsMonotoneNorm g)
    (X : Fin n → Law) (a : Fin n → Fin d → ℝ) :
    g (∑ j, Transfer.mu (X j) • a j) ≤ expNorm g X a := by
  classical
  let W (x : Fin n → ℝ) := ∏ j, (X j).w (x j)
  let L (x : Fin n → ℝ) := ∑ j, x j • a j
  let S := Fintype.piFinset (fun j => (X j).w.support)
  have hm (i : Fin n) : (∑ x ∈ S, W x * x i) = Transfer.mu (X i) := by
    have h := refresh X i (X i) (fun x => x i)
    simp only [Function.update_eq_self, Function.update_self] at h
    rw [av_const] at h
    exact h.trans (Finset.sum_congr rfl fun y _ => mul_comm _ _)
  have hv : (∑ j, Transfer.mu (X j) • a j) = ∑ x ∈ S, W x • L x := by
    simp_rw [← hm, Finset.sum_smul, L, Finset.smul_sum, smul_smul]
    exact Finset.sum_comm
  have hsum (s : Finset (Fin n → ℝ)) :
      g (∑ x ∈ s, W x • L x) ≤ ∑ x ∈ s, W x * g (L x) := by
    induction s using Finset.induction_on with
    | empty =>
      have h0 : g 0 = 0 := by simpa using hg.2.1 0 0
      simp [h0]
    | @insert x s hx ih =>
      rw [Finset.sum_insert hx, Finset.sum_insert hx]
      have hw : 0 ≤ W x := Finset.prod_nonneg fun j _ => (X j).nonneg _
      apply le_trans (hg.2.2.1 _ _)
      rw [hg.2.1, abs_of_nonneg hw]
      exact add_le_add le_rfl ih
  rw [hv]
  exact hsum S

end LawLocalComp

namespace ResTail
open LawLocalComp
noncomputable def T (h : ℕ) (p : ℕ → ℚ) (i : ℕ) : ℝ := ∑ k ∈ Finset.Icc i h, (p k : ℝ)
end ResTail

namespace ResTail
open LawLocalComp

/-- Propagate adjacent ratio comparisons by cancelling a positive intermediate term. -/
private theorem lc_step {h : ℕ} {f : ℕ → ℝ}
    (hf : ∀ i ≤ h, 0 < f i)
    (hl : ∀ i, 1 ≤ i → i + 2 ≤ h → f (i+2) * f i ≤ f (i+1) ^ 2)
    (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b < h) :
    f a * f (b+1) ≤ f (a+1) * f b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_of_eq (mul_comm _ _)
  | succ b hab ih =>
    change f a * f (b+2) ≤ f (a+1) * f (b+1)
    have hs := hl b (by omega) (by omega)
    have ht := ih (by omega)
    apply le_of_mul_le_mul_left _ (hf b (by omega))
    calc
      _ = f a * (f (b+2) * f b) := by ring
      _ ≤ f a * (f (b+1) ^ 2) := mul_le_mul_of_nonneg_left hs (hf a (by omega)).le
      _ = f a * f (b+1) * f (b+1) := by ring
      _ ≤ f (a+1) * f b * f (b+1) := mul_le_mul_of_nonneg_right ht (hf (b+1) (by omega)).le
      _ = _ := by ring

private theorem lc_shift {h : ℕ} {f : ℕ → ℝ}
    (hf : ∀ i ≤ h, 0 < f i)
    (step : ∀ a b, 1 ≤ a → a ≤ b → b < h → f a * f (b+1) ≤ f (a+1) * f b)
    (a b i : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hi : b + i ≤ h) :
    f a * f (b+i) ≤ f (a+i) * f b := by
  induction i with
  | zero => simp
  | succ i ih =>
    change f a * f (b+i+1) ≤ f (a+i+1) * f b
    have hs := step (a+i) (b+i) (by omega) (by omega) (by omega)
    have ht := ih (by omega)
    apply le_of_mul_le_mul_left _ (hf (a+i) (by omega))
    calc
      _ = f a * (f (a+i) * f (b+i+1)) := by ring
      _ ≤ f a * (f (a+i+1) * f (b+i)) := mul_le_mul_of_nonneg_left hs (hf a (by omega)).le
      _ = f (a+i+1) * (f a * f (b+i)) := by ring
      _ ≤ f (a+i+1) * (f (a+i) * f b) := mul_le_mul_of_nonneg_left ht (hf _ (by omega)).le
      _ = _ := by ring

private theorem lc_mass_tail {h : ℕ} {p : ℕ → ℚ}
    (hp : ∀ i ≤ h, 0 < p i) (hl : IsLCSeq h p)
    (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b < h) :
    (p a : ℝ) * T h p b ≤ (p b : ℝ) * T h p a := by
  let f : ℕ → ℝ := fun i => p i
  have hf : ∀ i ≤ h, 0 < f i := by
    intro i hi
    dsimp [f]
    exact_mod_cast hp i hi
  have hl' : ∀ i, 1 ≤ i → i + 2 ≤ h → f (i+2) * f i ≤ f (i+1)^2 := by
    intro i _ hi
    have hh := hl (i+1) (by omega) (by omega)
    rw [Nat.add_sub_cancel, mul_comm] at hh
    dsimp [f]
    exact_mod_cast hh
  change f a * (∑ k ∈ Finset.Icc b h, f k) ≤ f b * (∑ k ∈ Finset.Icc a h, f k)
  rw [Finset.mul_sum, Finset.mul_sum]
  calc
    _ ≤ ∑ k ∈ Finset.Icc b h, f b * f (a+(k-b)) := by
      apply Finset.sum_le_sum
      intro k hk
      obtain ⟨hbk, hkh⟩ := Finset.mem_Icc.mp hk
      have ht := lc_shift hf (lc_step hf hl') a b (k-b) ha hab (by omega)
      rw [Nat.add_sub_of_le hbk, mul_comm _ (f b)] at ht
      exact ht
    _ = ∑ k ∈ Finset.Icc a (a+(h-b)), f b * f k := by
      refine Finset.sum_bij (fun k _ => a+(k-b)) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_Icc] at hk ⊢
        omega
      · intro k hk l hkl he
        simp only [Finset.mem_Icc] at hk hkl
        omega
      · intro k hk
        simp only [Finset.mem_Icc] at hk
        exact ⟨b+(k-a), Finset.mem_Icc.mpr (by omega), by omega⟩
      · intro k _
        rfl
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro k hk
        simp only [Finset.mem_Icc] at hk ⊢
        omega
      · intro k hk _
        exact mul_nonneg (hf b hb.le).le (hf k (Finset.mem_Icc.mp hk).2).le

private theorem lc_split {h : ℕ} {p : ℕ → ℚ} (a : ℕ) (ha : a ≤ h) :
    T h p a = (p a : ℝ) + T h p (a+1) := by
  have he : Finset.Icc a h = insert a (Finset.Icc (a+1) h) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  unfold T
  rw [he, Finset.sum_insert (by simp)]

theorem survivor_of_step {h : ℕ} {p : ℕ → ℚ}
    (hp : ∀ i ≤ h, 0 < p i)
    (step : ∀ a b, 1 ≤ a → a ≤ b → b < h →
      T h p a * T h p (b+1) ≤ T h p (a+1) * T h p b)
    (m j : ℕ) (hm : 1 ≤ m) :
    T h p (m+j) * T h p 1 ≤ T h p m * T h p (1+j) := by
  have hn (i : ℕ) : 0 ≤ T h p i := by
    apply Finset.sum_nonneg
    intro k hk
    exact_mod_cast (hp k (Finset.mem_Icc.mp hk).2).le
  by_cases ht : m+j ≤ h
  · have hf : ∀ i ≤ h, 0 < T h p i := by
      intro i hi
      rw [lc_split i hi]
      exact add_pos_of_pos_of_nonneg (by exact_mod_cast hp i hi) (hn _)
    rw [mul_comm, mul_comm (T h p m)]
    exact lc_shift hf step 1 m j le_rfl hm ht
  · have he : T h p (m+j) = 0 := by
      simp [T, Finset.Icc_eq_empty_of_lt (show h < m+j by omega)]
    rw [he, zero_mul]
    exact mul_nonneg (hn _) (hn _)

theorem survivor {h : ℕ} {p : ℕ → ℚ} (hp : ∀ i ≤ h, 0 < p i) (hl : IsLCSeq h p)
    (m j : ℕ) (hm : 1 ≤ m) :
    T h p (m+j) * T h p 1 ≤ T h p m * T h p (1+j) := by
  refine survivor_of_step hp ?_ m j hm
  intro a b ha hab hb
  have hh := lc_mass_tail hp hl a b ha hab hb
  rw [lc_split a (by omega), lc_split b hb.le] at hh ⊢
  linarith

end ResTail

namespace ResTail
open LawLocalComp

lemma sum_T (h : ℕ) (p : ℕ → ℚ) (m : ℕ) (hm : 1 ≤ m) :
    (∑ j ∈ Finset.range h, T h p (m+j)) =
      ∑ i ∈ Finset.Icc m h, ((i:ℝ) - m + 1)*(p i:ℝ) := by
  have a (j : ℕ) : T h p (m+j) =
      ∑ i ∈ Finset.Icc m h, if m+j ≤ i then (p i:ℝ) else 0 := by
    rw [← Finset.sum_filter]
    have e : (Finset.Icc m h).filter (fun i => m+j ≤ i) = Finset.Icc (m+j) h := by
      ext i
      simp only [Finset.mem_filter,Finset.mem_Icc]
      omega
    rw [e]
    rfl
  simp_rw [a]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro i hi
  obtain ⟨hi1,hi2⟩ := Finset.mem_Icc.mp hi
  have b : (Finset.range h).filter (fun j => m+j ≤ i) = Finset.range (i+1-m) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_filter]
    omega
  rw [← Finset.sum_filter,b,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
      Nat.cast_sub (by omega : m ≤ i+1),Nat.cast_add,Nat.cast_one]
  ring

noncomputable def M (h : ℕ) (p : ℕ → ℚ) (d : ℝ) :=
  ∑ i ∈ Finset.Icc 1 h, (i:ℝ)*d*(p i:ℝ)

noncomputable def ordM (h : ℕ) (p : ℕ → ℚ) (d : ℝ) (m : ℕ) :=
  ∑ i ∈ Finset.Icc m h, ((i:ℝ)-m+1)*d*(p i:ℝ)

lemma mom_eq (h : ℕ) (p : ℕ → ℚ) (d : ℝ) (m : ℕ) (hm : 1 ≤ m) :
    ordM h p d m = d * ∑ j ∈ Finset.range h, T h p (m+j) := by
  rw [sum_T h p m hm, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  ring

theorem residual {h : ℕ} {p : ℕ → ℚ} {d : ℝ}
    (hd : 0 < d) (ha : 0 < T h p 1)
    (sv : ∀ m j, 1 ≤ m → T h p (m+j)*T h p 1 ≤ T h p m * T h p (1+j))
    (m : ℕ) (hm : 1 ≤ m) :
    ordM h p d m ≤ M h p d / T h p 1 * T h p m := by
  have e : M h p d = ordM h p d 1 := by
    unfold M ordM
    simp
  rw [e,mom_eq _ _ _ m hm,mom_eq _ _ _ 1 le_rfl,div_mul_eq_mul_div,le_div_iff₀ ha]
  have aux := Finset.sum_le_sum (s := Finset.range h) (fun j _ => sv m j hm)
  rw [← Finset.sum_mul, ← Finset.mul_sum] at aux
  linear_combination d * aux

theorem moments_pos {h : ℕ} {p : ℕ → ℚ} {d : ℝ} (hh : 1 ≤ h)
    (hp : ∀ i ≤ h, 0 < p i) (hd : 0 < d) :
    0 < T h p 1 ∧ 0 < M h p d := by
  have hne : (Finset.Icc 1 h).Nonempty := ⟨1,Finset.mem_Icc.mpr ⟨le_rfl,hh⟩⟩
  have pos (i) (hi : i ∈ Finset.Icc 1 h) : (0:ℝ) < p i := by
    exact_mod_cast hp i (Finset.mem_Icc.mp hi).2
  refine ⟨Finset.sum_pos pos hne, Finset.sum_pos ?_ hne⟩
  intro i hi
  have h1 : 0 < i := (Finset.mem_Icc.mp hi).1
  exact mul_pos (mul_pos (by exact_mod_cast h1) hd) (pos _ hi)
end ResTail

namespace ResTail

noncomputable def above (h : ℕ) (d u : ℝ) : Finset ℕ :=
  (Finset.Icc 1 h).filter fun i => u ≤ (i:ℝ)*d

lemma start_index (h : ℕ) {d u : ℝ} (hd : 0 < d) (hu : 0 ≤ u) :
    ∃ m : ℕ, 1 ≤ m ∧ ((m:ℝ)-1)*d ≤ u ∧ above h d u = Finset.Icc m h := by
  let m := max 1 ⌈u/d⌉₊
  have hm : 1 ≤ m := le_max_left _ _
  refine ⟨m,hm,?_,?_⟩
  · rw [← le_div_iff₀ hd]
    rcases hm.eq_or_lt with e|lt
    · rw [← e]
      simp [div_nonneg hu hd.le]
    · have hceil : m-1 < ⌈u/d⌉₊ := by unfold m at *; omega
      have hv : ((m-1:ℕ):ℝ) < u/d := lt_of_not_ge <| by
        intro hr
        exact hceil.not_ge (Nat.ceil_le.mpr hr)
      rw [Nat.cast_sub hm,Nat.cast_one] at hv
      exact hv.le
  · ext i
    simp only [above, Finset.mem_filter,Finset.mem_Icc,m,max_le_iff,Nat.ceil_le,div_le_iff₀ hd]
    tauto

theorem upper_excess {h : ℕ} {p : ℕ → ℚ} {d : ℝ}
    (hp : ∀ i ≤ h, 0 < p i) (hd : 0 < d)
    (bound : ∀ m, 1 ≤ m → ordM h p d m ≤ M h p d / T h p 1 * T h p m)
    (u : ℝ) (hu : 0 ≤ u) :
    (∑ i ∈ above h d u, ((i:ℝ)*d - u)*(p i:ℝ)) ≤
      (M h p d / T h p 1) * ∑ i ∈ above h d u, (p i:ℝ) := by
  obtain ⟨m,hm,he,eq⟩ := start_index h hd hu
  rw [eq]
  refine le_trans ?_ (bound m hm)
  refine Finset.sum_le_sum ?_
  intro i hi
  have hpi : 0 < (p i : ℝ) := by exact_mod_cast hp _ (Finset.mem_Icc.mp hi).2
  exact mul_le_mul_of_nonneg_right (by linarith only [he]) hpi.le

theorem geom {h : ℕ} {p : ℕ → ℚ} {d ν : ℝ}
    (hp : ∀ i ≤ h, 0 < p i) (hn : 0 < ν)
    (excess : ∀ u : ℝ, 0 ≤ u →
       (∑ i ∈ above h d u, ((i:ℝ)*d-u)*(p i:ℝ)) ≤ ν * ∑ i ∈ above h d u, (p i:ℝ))
    (r : ℕ) :
    (∑ i ∈ above h d (3*ν*r), (p i:ℝ)) ≤ T h p 1 * (2:ℝ)⁻¹ ^ r := by
  have ppos (i : ℕ) (hi : i ∈ Finset.Icc 1 h) : 0 ≤ (p i:ℝ) :=
    le_of_lt (by exact_mod_cast hp i (Finset.mem_Icc.mp hi).2)
  induction r with
  | zero =>
    rw [pow_zero,mul_one]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun i hi _ => ppos _ hi)
  | succ r ih =>
    let u : ℝ := 3*ν*r
    have hu : 0 ≤ u := by unfold u; positivity
    have he : 3*ν*((r.succ:ℕ):ℝ) = u + 3*ν := by unfold u; push_cast; ring
    rw [he,pow_succ,← mul_assoc]
    have sub : above h d (u+3*ν) ⊆ above h d u := by
      intro i hi
      obtain ⟨him,hia⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨him,by linarith⟩
    have est : (2*ν) * (∑ i ∈ above h d (u+3*ν), (p i:ℝ)) ≤
        ν * (T h p 1 * (2:ℝ)⁻¹ ^ r) := by
      calc
        _ ≤ ∑ i ∈ above h d (u+3*ν), ((i:ℝ)*d-u)*(p i:ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum ?_
          intro i hi
          obtain ⟨him,hia⟩ := Finset.mem_filter.mp hi
          exact mul_le_mul_of_nonneg_right (by linarith) (ppos _ him)
        _ ≤ ∑ i ∈ above h d u, ((i:ℝ)*d-u)*(p i:ℝ) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg sub
          intro i hi _
          obtain ⟨him,hia⟩ := Finset.mem_filter.mp hi
          exact mul_nonneg (sub_nonneg.mpr hia) (ppos _ him)
        _ ≤ _ := (excess u hu).trans (mul_le_mul_of_nonneg_left ih hn.le)
    apply le_of_mul_le_mul_left _ hn
    linarith only [est]

theorem aux {h : ℕ} {p : ℕ → ℚ} {d : ℝ} (hh : 1 ≤ h)
    (hp : ∀ i ≤ h, 0 < p i) (hd : 0 < d)
    (sv : ∀ m j, 1 ≤ m → T h p (m+j)*T h p 1 ≤ T h p m * T h p (1+j))
    (r : ℕ) :
    let ν := M h p d / T h p 1
    0 < ν ∧ (∑ i ∈ above h d (3*ν*r), (p i:ℝ)) ≤ T h p 1 * (2:ℝ)⁻¹ ^ r ∧
      (∑ i ∈ above h d (3*ν*r), (i:ℝ)*d*(p i:ℝ)) ≤ 3*(r+2)*(2:ℝ)⁻¹^r * M h p d := by
  intro ν
  obtain ⟨ha,hM⟩ := moments_pos hh hp hd
  have hn : 0 < ν := div_pos hM ha
  have ex := upper_excess hp hd (residual hd ha sv)
  have pr := geom hp hn ex r
  refine ⟨hn, pr, ?_⟩
  let u := 3*ν*r
  have hu : 0 ≤ u := by unfold u; positivity
  have es := ex u hu
  change (∑ i ∈ above h d u, ((i:ℝ)*d-u)*(p i:ℝ)) ≤ ν * ∑ i ∈ above h d u, (p i:ℝ) at es
  simp_rw [sub_mul] at es
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at es
  calc
    _ ≤ (u + ν) * (∑ i ∈ above h d u, (p i:ℝ)) := by
      change (∑ i ∈ above h d u, (i:ℝ)*d*(p i:ℝ)) ≤ _
      linear_combination es
    _ ≤ (u + ν) * (T h p 1 * (2:ℝ)⁻¹ ^ r) := mul_le_mul_of_nonneg_left pr (by positivity)
    _ = (3*r+1) * (2:ℝ)⁻¹ ^ r * M h p d := by
      have eq : ν * T h p 1 = M h p d := div_mul_cancel₀ _ ha.ne'
      unfold u
      linear_combination (3*(r:ℝ)+1) * (2:ℝ)⁻¹ ^ r * eq
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hM.le
end ResTail

open LawLocalComp

namespace ResTail

/-- Evaluate the lattice law by linearity in its finitely supported weights. -/
theorem lattice {X : Law} {b Δ : ℚ} {h : ℕ} {p : ℕ → ℚ}
    (rep : IsLatticeRep X b Δ h p) (f : ℝ → ℝ) :
    (∑ x ∈ X.w.support, f x * X.w x) =
      ∑ i ∈ Finset.range (h + 1), f ((b : ℝ) + i * (Δ : ℝ)) * (p i : ℝ) := by
  classical
  calc
    _ = Finsupp.linearCombination ℝ f X.w := by
      rw [Finsupp.linearCombination_apply]
      exact Finset.sum_congr rfl (fun x _ => mul_comm _ _)
    _ = _ := by
      rw [rep.2.2.2.2, map_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finsupp.linearCombination_single, smul_eq_mul, mul_comm]

/-- Removing the zero term leaves exactly the positive indices, even when h = 0. -/
theorem lattice_pos {X : Law} {b Δ : ℚ} {h : ℕ} {p : ℕ → ℚ}
    (rep : IsLatticeRep X b Δ h p) (f : ℝ → ℝ) (hf : f 0 = 0) :
    (∑ x ∈ X.w.support, f (x - b) * X.w x) =
      ∑ i ∈ Finset.Icc 1 h, f (i * (Δ : ℝ)) * (p i : ℝ) := by
  rw [lattice rep (fun x : ℝ => f (x - b))]
  have indices : Finset.range (h + 1) = insert 0 (Finset.Icc 1 h) := by
    ext i
    simp
    omega
  rw [indices, Finset.sum_insert (by simp)]
  simp [hf]

end ResTail

open LawLocalComp

namespace ResTail

private theorem lattice_cut {X : Law} {b Δ : ℚ} {h : ℕ} {p : ℕ → ℚ}
    (hrep : IsLatticeRep X b Δ h p) (a : ℝ) (ha : 0 < a) (f : ℝ → ℝ) :
    (∑ x ∈ X.w.support with a ≤ x - b, f (x - b) * X.w x) =
      ∑ i ∈ Finset.Icc 1 h with a ≤ ((i : ℕ) : ℝ) * (Δ : ℝ), f (i * (Δ : ℝ)) * (p i : ℝ) := by
  rw [Finset.sum_filter, Finset.sum_filter]
  have cut := lattice_pos hrep (fun x => if a ≤ x then f x else 0) (by simp [ha.not_ge])
  simpa only [ite_mul, zero_mul] using cut

private theorem lattice_activity {X : Law} {b Δ : ℚ} {h : ℕ} {p : ℕ → ℚ}
    (hrep : IsLatticeRep X b Δ h p) : activity X b = T h p 1 := by
  unfold activity T
  rw [Finset.sum_filter]
  have pos := lattice_pos hrep (fun x => if 0 < x then (1 : ℝ) else 0) (by simp)
  simp only [ite_mul, one_mul, zero_mul, sub_pos] at pos
  refine pos.trans (Finset.sum_congr rfl ?_)
  intro i hi
  have ip : (0 : ℝ) < i := by exact_mod_cast (show 0 < i from (Finset.mem_Icc.mp hi).1)
  have dp : (0 : ℝ) < Δ := by exact_mod_cast hrep.2.1
  rw [if_pos (mul_pos ip dp)]

theorem reduce_lattice (X : Law) (b Δ : ℚ) (h : ℕ) (p : ℕ → ℚ)
    (hrep : IsLatticeRep X b Δ h p) (hh : 1 ≤ h) (r : ℕ) (hr : 1 ≤ r)
    (aux : let d := (Δ : ℝ)
           let s := Finset.Icc 1 h
           let M := ∑ i ∈ s, (i : ℝ) * d * (p i : ℝ)
           let ν := M / T h p 1
           0 < ν ∧
             (∑ i ∈ s with 3 * ν * r ≤ ((i : ℕ) : ℝ) * d, (p i : ℝ)) ≤
               T h p 1 * (2 : ℝ)⁻¹ ^ r ∧
             (∑ i ∈ s with 3 * ν * r ≤ ((i : ℕ) : ℝ) * d, (i : ℝ) * d * (p i : ℝ)) ≤
               3 * (r + 2) * (2 : ℝ)⁻¹ ^ r * M) :
    (∑ x ∈ X.w.support with 3 * activeMean X b * r ≤ x - b, X.w x) ≤
        activity X b * (2 : ℝ)⁻¹ ^ r ∧
      (∑ x ∈ X.w.support with 3 * activeMean X b * r ≤ x - b, (x - b) * X.w x) ≤
        3 * (r + 2) * (2 : ℝ)⁻¹ ^ r * ∑ x ∈ X.w.support, (x - b) * X.w x := by
  rcases Nat.eq_zero_or_pos h with he | _
  · omega
  have hm := lattice_pos hrep (fun x => x) rfl
  have ha := lattice_activity hrep
  have hn : activeMean X b =
      (∑ i ∈ Finset.Icc 1 h, (i : ℝ) * (Δ : ℝ) * (p i : ℝ)) / T h p 1 := by
    rw [activeMean, hm, ha]
  dsimp only at aux
  obtain ⟨hv,hprob,hmean⟩ := aux
  have hr' : (0 : ℝ) < r := by exact_mod_cast (show 0 < r from hr)
  have hp : 0 < 3 * activeMean X b * r := by
    rw [hn]
    exact mul_pos (mul_pos (by norm_num) hv) hr'
  have pr := lattice_cut hrep (3 * activeMean X b * r) hp (fun _ => 1)
  simp only [one_mul] at pr
  have ex := lattice_cut hrep (3 * activeMean X b * r) hp (fun x => x)
  rw [pr, ex, hm, ha, hn]
  exact ⟨hprob,hmean⟩

end ResTail

open LawLocalComp

theorem tail71 (X : Law) (b Δ : ℚ) (h : ℕ) (p : ℕ → ℚ) (hrep : IsLatticeRep X b Δ h p)
    (hLC : IsLCSeq h p) (hh : 1 ≤ h) (r : ℕ) (hr : 1 ≤ r) :
    (∑ x ∈ X.w.support with 3 * activeMean X b * r ≤ x - b, X.w x) ≤
        activity X b * (2 : ℝ)⁻¹ ^ r ∧
      (∑ x ∈ X.w.support with 3 * activeMean X b * r ≤ x - b, (x - b) * X.w x) ≤
        3 * (r + 2) * (2 : ℝ)⁻¹ ^ r * ∑ x ∈ X.w.support, (x - b) * X.w x := by
  have hd : (0:ℝ) < Δ := by exact_mod_cast hrep.2.1
  have hp := hrep.2.2.1
  exact ResTail.reduce_lattice X b Δ h p hrep hh r hr
    (ResTail.aux hh hp hd (ResTail.survivor hp hLC) r)

namespace Transfer

open Finset

/-- Every listed lattice point is an atom because all masses are positive. -/
private theorem lattice_atom {X : Law} {b Δ : ℚ} {h : ℕ} {p : ℕ → ℚ}
    (rep : IsLatticeRep X b Δ h p) (x : ℝ) :
    x ∈ X.w.support ↔ ∃ i ≤ h, (b:ℝ) + (i:ℝ) * (Δ:ℝ) = x := by
  rw [Finsupp.mem_support_iff, rep.2.2.2.2, Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply]
  constructor
  · intro hx
    by_contra! he
    exact hx (sum_eq_zero (fun i hi => if_neg (he i (Nat.lt_succ_iff.mp (mem_range.mp hi)))))
  · rintro ⟨i,hi,rfl⟩
    apply ne_of_gt
    refine sum_pos' (fun j hj => ?_) ⟨i,mem_range.mpr (Nat.lt_succ_iff.mpr hi),?_⟩
    · split
      · exact_mod_cast (rep.2.2.1 j (Nat.lt_succ_iff.mp (mem_range.mp hj))).le
      · exact le_rfl
    · rw [if_pos rfl]
      exact_mod_cast rep.2.2.1 i hi

/-- Identify the real baseline with the rational offset and rule out height zero. -/
private theorem lattice_start {X : Law} {b Δ : ℚ} {h : ℕ} {p : ℕ → ℚ}
    (rep : IsLatticeRep X b Δ h p) (hc : ¬ X.w.support.card ≤ 1) :
    1 ≤ h ∧ baseline X = (b : ℝ) ∧
    (∀ x ∈ X.w.support, (b : ℝ) ≤ x) ∧ 0 < activeMean X b := by
  have hd : (0:ℝ) < Δ := by exact_mod_cast rep.2.1
  have hb : (b:ℝ) ∈ X.w.support :=
    (lattice_atom rep _).mpr ⟨0, Nat.zero_le _, by simp⟩
  have hs : ∀ x ∈ X.w.support, (b : ℝ) ≤ x := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := (lattice_atom rep x).mp hx
    exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hd.le)
  have hh : 1 ≤ h := by
    by_contra! hn
    apply hc
    refine card_le_one.mpr ?_
    intro x hx y hy
    obtain ⟨i,hi,rfl⟩ := (lattice_atom rep x).mp hx
    obtain ⟨j,hj,rfl⟩ := (lattice_atom rep y).mp hy
    rw [show i = j by omega]
  have heq : baseline X = (b : ℝ) := by
    unfold baseline
    exact le_antisymm (csInf_le ⟨(b:ℝ),fun x hx => hs x hx⟩ hb)
      (le_csInf ⟨(b:ℝ),hb⟩ (fun x hx => hs x hx))
  have hz : (b:ℝ) + Δ ∈ X.w.support :=
    (lattice_atom rep _).mpr ⟨1,hh,by simp⟩
  have hp := (X.nonneg _).lt_of_ne (Finsupp.mem_support_iff.mp hz).symm
  have hgt : (b:ℝ) < (b:ℝ) + Δ := lt_add_of_pos_right _ hd
  refine ⟨hh,heq,hs,div_pos ?_ ?_⟩
  · exact sum_pos'
      (fun z hz' => mul_nonneg (sub_nonneg.mpr (hs z hz')) (X.nonneg z))
      ⟨_,hz,mul_pos (sub_pos.mpr hgt) hp⟩
  · exact sum_pos' (fun z _ => X.nonneg z) ⟨_,mem_filter.mpr ⟨hz,hgt⟩,hp⟩

/-- The baseline and residual bounds combine with the same larger factor
since their full expectations add to the expectation of X. -/
theorem bounds_three (X : Law) (hlc : IsLatticeLC X) (hc : ¬ X.w.support.card ≤ 1)
    (r : ℕ) (hr : 1 ≤ r) :
    let b := baseline X
    let ν := activeMean X b
    0 ≤ b ∧ (∀ x ∈ X.w.support, b ≤ x) ∧ 0 < ν ∧
    (∑ x ∈ X.w.support with 3*ν*r ≤ x-b, X.w x) ≤ (2:ℝ)⁻¹ ^ r ∧
    (∑ x ∈ X.w.support with 3*ν*r ≤ x-b, X.w x * x) ≤
      (3*(r+2)*(2:ℝ)⁻¹^r) * (∑ x ∈ X.w.support, x*X.w x) := by
  obtain ⟨b,Δ,h,p,rep,hl⟩ := hlc
  obtain ⟨hh,heq,hs,hν⟩ := lattice_start rep hc
  have hb : (0:ℝ) ≤ b := by exact_mod_cast rep.1
  obtain ⟨hp,hm⟩ := tail71 X b Δ h p rep hl hh r hr
  have ha : activity X b ≤ 1 := by
    unfold activity
    refine le_trans ?_ X.sum_one.le
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun x _ _ => X.nonneg x)
  have ht := hp.trans (mul_le_of_le_one_left (by positivity) ha)
  rw [heq]
  refine ⟨hb,hs,hν,ht,?_⟩
  let s := X.w.support.filter (fun x => 3 * activeMean X b * r ≤ x - b)
  let C := 3 * ((r:ℝ) + 2) * (2:ℝ)⁻¹ ^ r
  have hcoef : (2:ℝ)⁻¹ ^ r ≤ C :=
    le_mul_of_one_le_left (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) r])
  calc
    (∑ x ∈ s, X.w x * x) =
        (∑ x ∈ s, (x-b)*X.w x) + (b:ℝ) * (∑ x ∈ s, X.w x) := by
      rw [mul_sum,← sum_add_distrib]
      exact sum_congr rfl fun x _ => by ring
    _ ≤ C * (∑ x ∈ X.w.support, (x-b)*X.w x) + (b:ℝ)*C :=
      add_le_add hm (mul_le_mul_of_nonneg_left (ht.trans hcoef) hb)
    _ = C * (∑ x ∈ X.w.support, x*X.w x) := by
      simp_rw [sub_mul]
      rw [sum_sub_distrib,← mul_sum,X.sum_one]
      ring

end Transfer

namespace Transfer
open Finset
noncomputable section

structure Job where
  law : Law
  val : ℝ → ℝ
  nn : ∀ x ∈ law.w.support, 0 ≤ val x

def init (X : Law) : Job := ⟨X,id,fun _x hx => X.supp _ hx⟩

def ev (J : Job) (f : ℝ → ℝ) := ∑ x ∈ J.law.w.support, J.law.w x * f (J.val x)
variable {d n : ℕ}

def Eff (J : Fin n → Job) (a : Fin n → Fin d → ℝ) (g : (Fin d → ℝ) → ℝ) :=
  Av (fun i => (J i).law) (fun x => g (∑ i, (J i).val (x i) • a i))

def bg (J : Fin n → Job) (a : Fin n → Fin d → ℝ) (i : Fin n) (x : Fin n → ℝ) :=
   ∑ j ∈ univ.erase i, (J j).val (x j) • a j

theorem replace (J : Fin n → Job) (a : Fin n → Fin d → ℝ) (g : (Fin d → ℝ) → ℝ)
    (i : Fin n) (Z : Job) :
    Eff (Function.update J i Z) a g =
      Av (fun j => (J j).law) (fun x => ev Z (fun t => g (bg J a i x + t • a i))) := by
  have eq : (fun j => (Function.update J i Z j).law) =
      Function.update (fun j => (J j).law) i Z.law := by
    funext j; by_cases h : j = i <;> simp [h]
  unfold Eff
  rw [eq,refresh]
  refine congrArg _ ?_
  funext x
  refine Finset.sum_congr rfl fun y _ => ?_
  dsimp
  congr 2
  rw [← Finset.sum_erase_add _ _ (mem_univ i)]
  congr 1
  · refine sum_congr rfl fun j hj => ?_
    simp [Function.update_of_ne (mem_erase.mp hj).1]
  · simp

theorem nz (g : (Fin d → ℝ) → ℝ) (hg : IsMonotoneNorm g) : g 0 = 0 := by
  simpa using hg.2.1 0 0

theorem av_le (X : Fin n → Law) (f h : (Fin n → ℝ) → ℝ)
    (he : ∀ x, (∀ j, x j ∈ (X j).w.support) → f x ≤ h x) : Av X f ≤ Av X h := by
  unfold Av
  exact sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (he x (Fintype.mem_piFinset.mp hx))
    (prod_nonneg fun j _ => (X j).nonneg _)

theorem eff_pos (J : Fin n → Job) (a : Fin n → Fin d → ℝ) (g : (Fin d → ℝ) → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hg : IsMonotoneNorm g) : 0 ≤ Eff J a g := by
  unfold Eff Av
  refine sum_nonneg (fun x hx => mul_nonneg (prod_nonneg fun i _ => (J i).law.nonneg _)
    ((nz g hg).symm.le.trans (hg.2.2.2 _ _ le_rfl ?_)))
  exact sum_nonneg fun i _ => smul_nonneg ((J i).nn _ (Fintype.mem_piFinset.mp hx _)) (ha i)

theorem compare_step (J : Fin n → Job) (a : Fin n → Fin d → ℝ) (g : (Fin d → ℝ) → ℝ)
    (ha : ∀ i, 0 ≤ a i) (i : Fin n) (A B : Job) (h e : ℝ)
    (H : ∀ z, 0 ≤ z → h * ev A (fun t => g (z+t • a i)) ≤ ev B (fun t => g (z+t • a i)) + e) :
    h * Eff (Function.update J i A) a g ≤ Eff (Function.update J i B) a g + e := by
  rw [replace,replace,← av_smul]
  have lift := fun (X : Fin n → Law) (f : (Fin n → ℝ) → ℝ) =>
    show Av X f + e = Av X (fun x => f x + e) by rw [av_add,av_const]
  rw [lift]
  apply av_le
  intro x hx
  exact H _ (sum_nonneg fun j _ => smul_nonneg ((J j).nn _ (hx j)) (ha j))

theorem compare (J L : Fin n → Job) (a : Fin n → Fin d → ℝ) (g : (Fin d → ℝ) → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hg : IsMonotoneNorm g) (h : ℝ) (e : Fin n → ℝ)
    (hl : 0 ≤ h) (hu : h ≤ 1) (he : ∀ i, 0 ≤ e i)
    (H : ∀ i z, 0 ≤ z → (1-h)*ev (J i) (fun t => g (z+t • a i)) ≤
      ev (L i) (fun t => g (z+t • a i)) + e i) :
    (1 - n*h)*Eff J a g ≤ Eff L a g + ∑ i, e i := by
  let mix (s : Finset (Fin n)) (j : Fin n) := if j ∈ s then L j else J j
  suffices hstep : ∀ s : Finset (Fin n), (1 - s.card*h)*Eff J a g ≤
      Eff (mix s) a g + ∑ i ∈ s, e i by simpa [mix] using hstep univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp [mix]
  | @insert i s hi ih =>
    have hi' : Function.update (mix s) i (J i) = mix s := by
      rw [show J i = mix s i by simp [mix,hi],Function.update_eq_self]
    have hi'' : Function.update (mix s) i (L i) = mix (insert i s) := by
      funext j
      by_cases h : j = i <;> simp [h,mix]
    have step := compare_step (mix s) a g ha i (J i) (L i) (1-h) (e i) (H i)
    rw [hi',hi''] at step
    rw [card_insert_of_notMem hi, sum_insert hi, Nat.cast_add, Nat.cast_one]
    have had : 0 ≤ s.card * h^2 * Eff J a g := mul_nonneg (by positivity) (eff_pos J a g ha hg)
    have hb := mul_nonneg hl (sum_nonneg (s:=s) (fun i _ => he i))
    linear_combination (1-h) * ih + step + had + hb

end
end Transfer

namespace Transfer
open Finset
noncomputable section

def funJob (X : Law) (u : ℝ → ℝ) (hu : ∀ x ∈ X.w.support, 0 ≤ u x) : Job :=
  ⟨X,u,hu⟩

def avg (X : Law) (u f : ℝ → ℝ) := ∑ x ∈ X.w.support, X.w x * f (u x)

def costs (X : Law) (t : ℝ → ℝ) (ε γ : ℝ) : Prop :=
  ∀ {d : ℕ} (g : (Fin d → ℝ) → ℝ), IsMonotoneNorm g →
    ∀ z a, 0 ≤ z → 0 ≤ a →
    let f := fun x : ℝ => g (z + x • a)
    (1-ε)*avg X id f ≤ avg X t f ∧
    avg X id f ≤ avg X t f + γ*mu X * g a

structure Plan (X Y : Law) (ρ δ ε γ : ℝ) where
  t : ℝ → ℝ
  m : ℝ → ℝ
  c : ℝ → ℝ
  ht : ∀ x ∈ X.w.support, 0 ≤ t x
  hm : ∀ x ∈ X.w.support, 0 ≤ m x
  hc : ∀ x ∈ X.w.support, 0 ≤ c x
  step : ∀ x ∈ X.w.support, t x ≤ ρ*m x + δ*c x
  push : ∀ f, avg X m f = avg Y id f
  jensen : ∀ f, ConvexOn ℝ Set.univ f → avg X c f ≤ avg X m f ∧ avg X m f ≤ avg X id f
  gap : costs X t ε γ

variable {d n : ℕ}
theorem normconv (g : (Fin d → ℝ) → ℝ) (hg : IsMonotoneNorm g) (z a : Fin d → ℝ) :
    ConvexOn ℝ Set.univ (fun x : ℝ => g (z + x • a)) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ u v hu hv he
  have eq : z + (u • x + v • y) • a = u • (z+x • a) + v • (z+y • a) := by
    rw [smul_add,smul_add,add_add_add_comm,← add_smul,he,one_smul,
      smul_smul,smul_smul,← add_smul]
    rfl
  simp only [eq]
  refine (hg.2.2.1 _ _).trans ?_
  rw [hg.2.1,hg.2.1,abs_of_nonneg hu,abs_of_nonneg hv]
  exact le_rfl

theorem simple (J L : Fin n → Job) (a : Fin n → Fin d → ℝ) (g : (Fin d → ℝ) → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hg : IsMonotoneNorm g)
    (H : ∀ i f, ConvexOn ℝ Set.univ f → ev (J i) f ≤ ev (L i) f) :
    Eff J a g ≤ Eff L a g := by
  simpa using compare J L a g ha hg 0 (fun _ => 0) le_rfl zero_le_one
    (fun _ => le_rfl) (fun i z _ => by simpa using H i _ (normconv g hg z (a i)))

theorem gm (g : (Fin d → ℝ) → ℝ) (hg : IsMonotoneNorm g) {x} (hx : 0 ≤ x) :
    0 ≤ g x := (nz g hg).symm.le.trans (hg.2.2.2 _ _ le_rfl hx)

theorem finish (X Y : Fin n → Law) (ρ δ ε γ : ℝ) (hρ : 1 ≤ ρ) (hδ : 0 ≤ δ)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hγ : 0 ≤ γ)
    (p : ∀ i, Plan (X i) (Y i) ρ δ ε γ) (a : Fin n → Fin d → ℝ) (ha : ∀ i, 0 ≤ a i)
    (g : (Fin d → ℝ) → ℝ) (hg : IsMonotoneNorm g) :
    (1-min (n*ε) (γ*(dirRank a : ℝ)))*expNorm g X a ≤ (ρ+δ)*expNorm g Y a ∧
    expNorm g Y a ≤ expNorm g X a := by
  let A := fun i => init (X i)
  let B := fun i => init (Y i)
  let T := fun i => funJob (X i) (p i).t (p i).ht
  let M := fun i => funJob (X i) (p i).m (p i).hm
  let C := fun i => funJob (X i) (p i).c (p i).hc
  have zy : Eff M a g = Eff B a g := le_antisymm
    (simple M B a g ha hg (fun i f _ => ((p i).push f).le))
    (simple B M a g ha hg (fun i f _ => ((p i).push f).symm.le))
  have cm := simple C M a g ha hg (fun i f hf => ((p i).jensen f hf).1)
  have ma := simple M A a g ha hg (fun i f hf => ((p i).jensen f hf).2)
  change _ * Eff A a g ≤ (ρ+δ)*Eff B a g ∧ Eff B a g ≤ Eff A a g
  rw [← zy]
  refine ⟨?_,ma⟩
  have low := compare A T a g ha hg ε (fun _ => 0) hε hε1 (fun _ => le_rfl)
    (fun i z hz => by rw [add_zero]; exact ((p i).gap g hg z _ hz (ha i)).1)
  rw [sum_const_zero,add_zero] at low
  have mp (i : Fin n) : 0 ≤ mu (X i) := sum_nonneg fun x hx =>
    mul_nonneg ((X i).supp x hx) ((X i).nonneg _)
  have high := compare A T a g ha hg 0 (fun i => γ * mu (X i) * g (a i)) le_rfl zero_le_one
    (fun i => mul_nonneg (mul_nonneg hγ (mp i)) (gm g hg (ha i)))
    (fun i z hz => by rw [sub_zero,one_mul]; exact ((p i).gap g hg z _ hz (ha i)).2)
  have ge : g (∑ i, mu (X i) • a i) ≤ Eff A a g := mean_jensen g hg X a
  have rg := (rank_bound g hg n (dirRank a) a (fun i => mu (X i)) ha mp le_rfl).trans
    (mul_le_mul_of_nonneg_left ge (by positivity))
  have top : (1-γ*(dirRank a : ℝ))*Eff A a g ≤ Eff T a g := by
    simp only [mul_zero,sub_zero,one_mul,mul_assoc,← mul_sum] at high
    linear_combination high + γ * rg
  refine le_trans (b := Eff T a g) ?_ ?_
  · rcases le_total ((n:ℝ)*ε) (γ*(dirRank a:ℝ)) with h | h
    · rwa [min_eq_left h]
    · rwa [min_eq_right h]
  calc
    _ ≤ ρ * Eff M a g + δ * Eff C a g := by
      let y (x : Fin n → ℝ) := ∑ i, (p i).m (x i) • a i
      let u (x : Fin n → ℝ) := ∑ i, (p i).c (x i) • a i
      change Av X _ ≤ ρ * Av X (fun x => g (y x)) + δ * Av X (fun x => g (u x))
      rw [← av_smul,← av_smul,← av_add]
      apply av_le
      intro x hx
      refine (hg.2.2.2 _ (ρ • y x + δ • u x) ?_ ?_).trans ?_
      · exact sum_nonneg fun i _ => smul_nonneg ((p i).ht _ (hx i)) (ha i)
      · unfold y u
        rw [smul_sum,smul_sum,← sum_add_distrib]
        refine sum_le_sum fun i _ => ?_
        rw [smul_smul,smul_smul,← add_smul]
        exact smul_le_smul_of_nonneg_right ((p i).step _ (hx i)) (ha i)
      · refine (hg.2.2.1 _ _).trans ?_
        rw [hg.2.1,hg.2.1,abs_of_nonneg hδ,abs_of_nonneg (by linarith : 0 ≤ ρ)]
    _ ≤ _ := by rw [add_mul]; exact add_le_add le_rfl (mul_le_mul_of_nonneg_left cm hδ)

end
end Transfer

namespace Transfer

open Finset

lemma mean_nonneg (X : Law) (key : ℝ → ℤ) (i : ℤ) :
    0 ≤ cellMean X key i := by
  unfold cellMean
  exact div_nonneg
    (sum_nonneg fun x hx => mul_nonneg (X.supp x (mem_filter.mp hx).1) (X.nonneg x))
    (sum_nonneg fun x _ => X.nonneg x)

/-- A test function of the conditional means has the pushforward law.
The validation covers empty cells and merged atoms with coincident means. -/
theorem push (X : Law) (key : ℝ → ℤ) (f : ℝ → ℝ) :
    (∑ x ∈ X.w.support, X.w x * f (cellMean X key (key x))) =
      ∑ y ∈ (cellReplace X key).w.support, (cellReplace X key).w y * f y := by
  classical
  let m := fun x => cellMean X key (key x)
  let w : ℝ →₀ ℝ := ∑ x ∈ X.w.support, Finsupp.single (m x) (X.w x)
  have test (g : ℝ → ℝ) :
      (∑ x ∈ X.w.support, X.w x * g (m x)) = ∑ y ∈ w.support, w y * g y := by
    calc
      _ = Finsupp.linearCombination ℝ g w := by
        unfold w
        rw [map_sum]
        simp only [Finsupp.linearCombination_single, smul_eq_mul]
      _ = _ := by rw [Finsupp.linearCombination_apply]; simp [Finsupp.sum]
  have mass : ∑ y ∈ w.support, w y = 1 := by
    simpa [X.sum_one] using (test (fun _ => 1)).symm
  have eval (y : ℝ) :
      w y = ∑ x ∈ X.w.support, if m x = y then X.w x else 0 := by
    unfold w
    rw [Finsupp.finsetSum_apply]
    simp only [Finsupp.single_apply]
  have nonneg (y : ℝ) : 0 ≤ w y := by
    rw [eval]
    refine sum_nonneg fun x _ => ?_
    split
    · exact X.nonneg _
    · exact le_rfl
  have supp (y : ℝ) (hy : y ∈ w.support) : y ∈ Set.Ici (0:ℝ) := by
    by_contra h
    apply Finsupp.mem_support_iff.mp hy
    rw [eval]
    refine sum_eq_zero fun x _ => if_neg ?_
    exact fun e => h (e ▸ mean_nonneg X key (key x))
  have valid : (∀ x, 0 ≤ w x) ∧ (∀ x ∈ w.support, x ∈ Set.Ici (0:ℝ)) ∧
      ∑ x ∈ w.support, w x = 1 := ⟨nonneg,supp,mass⟩
  have eq : (cellReplace X key).w = w := by
    change (lawOfW w).w = w
    rw [lawOfW, dif_pos valid]
  rw [eq]
  exact test f

private lemma cell_pos (X : Law) (key : ℝ → ℤ) (i : ℤ)
    (h : (X.w.support.filter (fun x => key x = i)).Nonempty) :
    0 < ∑ x ∈ X.w.support with key x = i, X.w x := by
  refine sum_pos ?_ h
  intro x hx
  exact lt_of_le_of_ne (X.nonneg x) (Ne.symm (Finsupp.mem_support_iff.mp (mem_filter.mp hx).1))

theorem balance (X : Law) (key : ℝ → ℤ) (i : ℤ) :
    (∑ x ∈ X.w.support with key x = i, X.w x * cellMean X key (key x)) =
      ∑ x ∈ X.w.support with key x = i, X.w x * x := by
  by_cases h : (X.w.support.filter (fun x => key x = i)).Nonempty
  · calc
      _ = (∑ x ∈ X.w.support with key x = i, X.w x) * cellMean X key i := by
        rw [sum_mul]
        exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]
      _ = ∑ x ∈ X.w.support with key x = i, x * X.w x := by
        unfold cellMean
        rw [mul_div_cancel₀ _ (cell_pos X key i h).ne']
      _ = _ := sum_congr rfl fun _ _ => mul_comm _ _
  · rw [not_nonempty_iff_eq_empty.mp h, sum_empty, sum_empty]


private lemma split_cells (X : Law) (key : ℝ → ℤ) (u : ℝ → ℝ) :
    (∑ i ∈ X.w.support.image key, ∑ x ∈ X.w.support with key x = i, u x) =
      ∑ x ∈ X.w.support, u x := by
  simp_rw [sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun x hx => by simp [mem_image_of_mem key hx]

/-- Conditional Jensen for any input with the same first moment as the raw
values on each positive-mass cell. -/
theorem avg_jensen (X : Law) (key : ℝ → ℤ) (z f : ℝ → ℝ)
    (hf : ConvexOn ℝ Set.univ f)
    (hz : ∀ i, (∑ x ∈ X.w.support with key x = i, X.w x * z x) =
      ∑ x ∈ X.w.support with key x = i, X.w x * x) :
    (∑ x ∈ X.w.support, X.w x * f (cellMean X key (key x))) ≤
      ∑ x ∈ X.w.support, X.w x * f (z x) := by
  rw [← split_cells X key (fun x => X.w x * f (cellMean X key (key x))),
    ← split_cells X key (fun x => X.w x * f (z x))]
  refine sum_le_sum fun i hi => ?_
  let S := X.w.support.filter (fun x => key x = i)
  let M := ∑ x ∈ S, X.w x
  have hp : 0 < M := by
    obtain ⟨x,hx,e⟩ := mem_image.mp hi
    exact cell_pos X key i ⟨x,mem_filter.mpr ⟨hx,e⟩⟩
  let w := fun x => X.w x / M
  have hw (x) (_hx : x ∈ S) : 0 ≤ w x := div_nonneg (X.nonneg x) hp.le
  have hw1 : ∑ x ∈ S, w x = 1 := by
    unfold w
    rw [← sum_div]
    exact div_self hp.ne'
  have hm : (∑ x ∈ S, w x • z x) = cellMean X key i := by
    simp only [w,smul_eq_mul,div_mul_eq_mul_div]
    rw [← sum_div]
    unfold S
    rw [hz i]
    exact congrArg (· / M) (sum_congr rfl fun x _ => mul_comm (X.w x) x)
  have hJ := hf.map_sum_le hw hw1 (fun x _ => Set.mem_univ (z x))
  rw [hm] at hJ
  calc
    _ = M * f (cellMean X key i) := by
      unfold M
      rw [sum_mul]
      exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]
    _ ≤ M * (∑ x ∈ S, w x • f (z x)) := mul_le_mul_of_nonneg_left hJ hp.le
    _ = _ := by
      rw [mul_sum]
      refine sum_congr rfl fun x _ => ?_
      dsimp only [w]
      rw [smul_eq_mul, ← mul_assoc, mul_div_cancel₀ _ hp.ne']

theorem jensen (X : Law) (key : ℝ → ℤ) (f : ℝ → ℝ) (hf : ConvexOn ℝ Set.univ f) :
    (∑ x ∈ X.w.support, X.w x * f (cellMean X key (key x))) ≤
      ∑ x ∈ X.w.support, X.w x * f x :=
  avg_jensen X key (fun x => x) f hf (fun _ => rfl)

lemma coarse_balance (X : Law) (key : ℝ → ℤ) (co : ℤ → ℤ) (i : ℤ) :
    (∑ x ∈ X.w.support with (co ∘ key) x = i, X.w x * cellMean X key (key x)) =
      ∑ x ∈ X.w.support with (co ∘ key) x = i, X.w x * x := by
  rw [sum_filter,sum_filter,
    ← split_cells X key (fun x => if (co ∘ key) x = i then X.w x * cellMean X key (key x) else 0),
    ← split_cells X key (fun x => if (co ∘ key) x = i then X.w x * x else 0)]
  refine sum_congr rfl fun j _ => ?_
  let c : ℝ := if co j = i then 1 else 0
  calc
    _ = c * (∑ x ∈ X.w.support with key x = j, X.w x * cellMean X key (key x)) := by
      rw [mul_sum]
      refine sum_congr rfl fun x hx => ?_
      by_cases e : co j = i <;> simp [c,(mem_filter.mp hx).2,e]
    _ = c * (∑ x ∈ X.w.support with key x = j, X.w x * x) := by rw [balance]
    _ = _ := by
      rw [mul_sum]
      refine sum_congr rfl fun x hx => ?_
      by_cases e : co j = i <;> simp [c,(mem_filter.mp hx).2,e]

/-- Merging labels can only lower the expectation of a convex function of
their conditional means. -/
theorem coarse (X : Law) (key : ℝ → ℤ) (co : ℤ → ℤ) (f : ℝ → ℝ)
    (hf : ConvexOn ℝ Set.univ f) :
    (∑ x ∈ X.w.support, X.w x * f (cellMean X (co ∘ key) ((co ∘ key) x))) ≤
      ∑ x ∈ X.w.support, X.w x * f (cellMean X key (key x)) :=
  avg_jensen X (co ∘ key) (fun x => cellMean X key (key x)) f hf (coarse_balance X key co)

end Transfer

namespace Transfer

open Finset

variable {r : ℕ} {δ ρ b ν x y : ℝ}

private lemma ratioIndex_nonneg (hδ0 : 0 < δ) (hρ : 1 < ρ) (hν : 0 < ν)
    (hx : δ * ν ≤ x - b) : 0 ≤ ⌊Real.logb ρ ((x - b) / (δ * ν))⌋ := by
  apply Int.floor_nonneg.mpr
  exact div_nonneg (Real.log_nonneg ((one_le_div (mul_pos hδ0 hν)).mpr hx))
    (Real.log_pos hρ).le

theorem key_base (hδ0 : 0 < δ) (hρ : 1 < ρ) (hν : 0 < ν) :
    cellKey r δ ρ b ν x = -2 ↔ x ≤ b := by
  rw [← sub_nonpos]
  unfold cellKey
  by_cases h : x - b ≤ 0
  · simp [h]
  rw [if_neg h]
  by_cases hu : x - b < δ * ν
  · simp [h, hu]
  rw [if_neg hu]
  have hnon := ratioIndex_nonneg hδ0 hρ hν (le_of_not_gt hu)
  simp only [h, iff_false]
  split <;> omega

theorem key_active (hδ0 : 0 < δ) (hρ : 1 < ρ) (hν : 0 < ν)
    (hkey : cellKey r δ ρ b ν x = cellKey r δ ρ b ν y) :
    b < x ↔ b < y := by
  rw [← not_le, ← not_le, ← key_base (r := r) hδ0 hρ hν,
    ← key_base (r := r) hδ0 hρ hν, hkey]

theorem key_tail (hr : 1 ≤ r) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hρ : 1 < ρ)
    (hν : 0 < ν) : cellKey r δ ρ b ν x = -3 ↔ 3*ν*r ≤ x-b := by
  have hgap : δ * ν < 3 * ν * r := by
    have h1 : (1:ℝ) ≤ r := by exact_mod_cast hr
    have h2 := mul_le_mul_of_nonneg_left h1 hν.le
    linarith [mul_lt_mul_of_pos_right hδ1 hν]
  unfold cellKey
  by_cases ht : 3*ν*r ≤ x-b
  · have he := hgap.trans_le ht
    simp [ht, not_lt.mpr he.le, not_le.mpr ((mul_pos hδ0 hν).trans he)]
  rw [if_neg ht]
  by_cases hl : x-b < δ*ν
  · simp only [hl, if_true, ht, iff_false]
    split <;> omega
  have hnon := ratioIndex_nonneg hδ0 hρ hν (le_of_not_gt hl)
  rw [if_neg hl]
  simp only [ht, iff_false]
  split <;> omega

/-- Two positive residuals in the same logarithmic cell differ by a factor below ρ. -/
private lemma logbin_lt {u v : ℝ} (hρ : 1 < ρ) (hv : 0 < v)
    (h : ⌊Real.logb ρ u⌋ = ⌊Real.logb ρ v⌋) : u < ρ*v := by
  have hlog : Real.logb ρ u < Real.logb ρ v + 1 := by
    have hu := Int.lt_floor_add_one (Real.logb ρ u)
    rw [h] at hu
    exact hu.trans_le (add_le_add_left (Int.floor_le _) _)
  have hrho := Real.log_pos hρ
  have hp : 0 < ρ := lt_trans zero_lt_one hρ
  have hlt : Real.log u < Real.log (ρ*v) := by
    unfold Real.logb at hlog
    have hl := (div_lt_iff₀ hrho).mp hlog
    rw [add_mul,div_mul_cancel₀ _ hrho.ne',one_mul,add_comm] at hl
    rw [Real.log_mul hp.ne' hv.ne']
    exact hl
  exact lt_of_not_ge fun hge => hlt.not_ge (Real.log_le_log (mul_pos hp hv) hge)

private lemma ratio_cell (hδ0 : 0 < δ) (hρ : 1 < ρ) (hν : 0 < ν)
    (hx : δ * ν ≤ x - b) (hxt : ¬ 3*ν*r ≤ x-b)
    (hkey : cellKey r δ ρ b ν x = cellKey r δ ρ b ν y) :
    x-b ≤ ρ*(y-b) := by
  have hlo := mul_pos hδ0 hν
  have hnon := ratioIndex_nonneg hδ0 hρ hν hx
  simp only [cellKey, if_neg (not_le.mpr (hlo.trans_le hx)),
    if_neg (not_lt.mpr hx), if_neg hxt] at hkey
  by_cases hy : y-b ≤ 0
  · rw [if_pos hy] at hkey
    omega
  rw [if_neg hy] at hkey
  by_cases ht : y-b < δ*ν
  · rw [if_pos ht] at hkey
    omega
  rw [if_neg ht] at hkey
  by_cases hu : 3*ν*r ≤ y-b
  · rw [if_pos hu] at hkey
    omega
  rw [if_neg hu] at hkey
  have hc := logbin_lt hρ (div_pos (lt_of_not_ge hy) hlo) hkey
  rw [← mul_div_assoc] at hc
  exact ((div_lt_div_iff_of_pos_right hlo).mp hc).le

private lemma bin_mass_pos (X : Law) (key : ℝ → ℤ) (hx : x ∈ X.w.support) :
    0 < ∑ z ∈ X.w.support with key z = key x, X.w z := by
  exact sum_pos' (fun z _ => X.nonneg z)
    ⟨x,mem_filter.mpr ⟨hx,rfl⟩,
      (X.nonneg x).lt_of_ne (Finsupp.mem_support_iff.mp hx).symm⟩

private lemma mean_affine_bound (X : Law) (key : ℝ → ℤ) (hx : x ∈ X.w.support)
    (α β : ℝ) (h : ∀ y ∈ X.w.support, key y = key x → x ≤ α * y + β) :
    x ≤ α * cellMean X key (key x) + β := by
  rw [← sub_le_iff_le_add, cellMean, ← mul_div_assoc,
    le_div_iff₀ (bin_mass_pos X key hx), mul_sum, mul_sum]
  refine sum_le_sum fun y hy => ?_
  obtain ⟨hys, he⟩ := mem_filter.mp hy
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (sub_le_iff_le_add.mpr (h y hys he)) (X.nonneg y)

theorem bin_bound (X : Law) (_hr : 1 ≤ r) (hδ0 : 0 < δ) (_hδ1 : δ < 1) (hρ : 1 < ρ)
    (hb : 0 ≤ b) (hν : 0 < ν) (hs : ∀ z ∈ X.w.support, b ≤ z) (hx : x ∈ X.w.support) :
    let key := cellKey r δ ρ b ν
    let m := cellMean X key (key x)
    (if 3*ν*r ≤ x-b then m else x) ≤ ρ*m + δ*(if b < x then b+ν else x) := by
  let key := cellKey r δ ρ b ν
  have hx0 := hb.trans (hs x hx)
  have hbonus : 0 ≤ δ * (if b < x then b+ν else x) :=
    mul_nonneg hδ0.le (by split <;> positivity)
  dsimp only
  by_cases ht : 3*ν*r ≤ x-b
  · rw [if_pos ht]
    exact le_add_of_le_of_nonneg
      (le_mul_of_one_le_left (mean_nonneg X key (key x)) hρ.le) hbonus
  rw [if_neg ht]
  apply mean_affine_bound X key hx
  intro y hy heq
  have hy0 := hb.trans (hs y hy)
  have hyρ := le_mul_of_one_le_left hy0 hρ.le
  by_cases ha : b < x
  · rw [if_pos ha]
    by_cases hsml : x - b < δ*ν
    · linarith [hs y hy, mul_nonneg hδ0.le hb]
    have hc := ratio_cell hδ0 hρ hν (le_of_not_gt hsml) ht heq.symm
    linarith [mul_pos hδ0 hν, mul_nonneg hδ0.le hb, mul_le_mul_of_nonneg_right hρ.le hb]
  · exact le_add_of_le_of_nonneg ((le_of_not_gt ha).trans ((hs y hy).trans hyρ)) hbonus

end Transfer

namespace Transfer

open Finset

variable {r : ℕ} {δ ρ b ν x : ℝ}

theorem active_cell (X : Law) (_hr : 1 ≤ r) (hδ0 : 0 < δ) (hρ : 1 < ρ)
    (hν : 0 < ν) (hs : ∀ z ∈ X.w.support, b ≤ z) (hx : x ∈ X.w.support)
    (hv : ν = activeMean X b) :
    let key := cellKey r δ ρ b ν
    let co : ℤ → ℤ := fun k => if k = -2 then 0 else 1
    cellMean X (co ∘ key) ((co ∘ key) x) = if b < x then b+ν else x := by
  intro key co
  have hc (z : ℝ) : (co ∘ key) z = if b < z then 1 else 0 := by
    change (if cellKey r δ ρ b ν z = -2 then (0:ℤ) else 1) = _
    simp only [key_base hδ0 hρ hν]
    by_cases hz : b < z
    · rw [if_neg (not_le.mpr hz), if_pos hz]
    · rw [if_pos (le_of_not_gt hz), if_neg hz]
  have hm := bin_mass_pos X (co ∘ key) hx
  by_cases hact : b < x
  · have hf : X.w.support.filter (fun z => (co ∘ key) z = (co ∘ key) x) =
        X.w.support.filter (fun z => b < z) := by
      ext z
      rw [mem_filter, mem_filter, hc z, hc x, if_pos hact]
      by_cases hz : b < z <;> simp [hz]
    have he : ∑ z ∈ X.w.support, (z-b) * X.w z =
        ∑ z ∈ X.w.support with b < z, (z-b) * X.w z := by
      rw [sum_filter]
      refine sum_congr rfl fun z hz => ?_
      by_cases ha : b < z
      · rw [if_pos ha]
      · rw [if_neg ha, le_antisymm (le_of_not_gt ha) (hs z hz), sub_self, zero_mul]
    rw [hf] at hm
    rw [if_pos hact, cellMean, hf, hv, activeMean, activity, he,
      div_eq_iff hm.ne', add_mul, div_mul_cancel₀ _ hm.ne', mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun z _ => by ring
  · rw [if_neg hact, cellMean, div_eq_iff hm.ne', mul_sum]
    refine sum_congr rfl fun z hz => ?_
    obtain ⟨hzs,hkey⟩ := mem_filter.mp hz
    rw [hc z, hc x, if_neg hact] at hkey
    have hle : z ≤ b := by
      by_contra! h
      rw [if_pos h] at hkey
      norm_num at hkey
    rw [le_antisymm hle (hs z hzs), le_antisymm (le_of_not_gt hact) (hs x hx)]

end Transfer

namespace Transfer
open Finset
noncomputable section

def collapse (X : Law) (key : ℝ → ℤ) (i : ℤ) (x : ℝ) :=
  if key x = i then cellMean X key (key x) else x

/-- Only the upper displacement is needed. On a tail the background cost
controls the loss by mass, and monotonicity controls it by first moment. -/
theorem gap (X : Law) (key : ℝ → ℤ) (i : ℤ) (ε γ : ℝ)
    (hp : (∑ x ∈ X.w.support with key x = i, X.w x) ≤ ε)
    (hm : (∑ x ∈ X.w.support with key x = i, X.w x * x) ≤ γ * mu X) :
    costs X (collapse X key i) ε γ := by
  intro d g hg z a hz ha f
  let m := fun x => cellMean X key (key x)
  let S := X.w.support.filter fun x => key x = i
  have hdiff : avg X id f - avg X (collapse X key i) f =
      ∑ x ∈ S, X.w x * (f x - f (m x)) := by
    unfold avg S
    rw [← sum_sub_distrib, sum_filter]
    refine sum_congr rfl fun x _ => ?_
    by_cases h : key x = i <;> simp only [collapse,h,if_false,if_true,id,m,sub_self,mul_sub]
  have hlo (x : ℝ) (hx : 0 ≤ x) : g z ≤ f x :=
    hg.2.2.2 _ _ hz (le_add_of_nonneg_right (smul_nonneg hx ha))
  have hli (x : ℝ) (hx : 0 ≤ x) : x * g a ≤ f x := by
    have h := hg.2.2.2 _ _ (smul_nonneg hx ha) (le_add_of_nonneg_left hz)
    rw [hg.2.1, abs_of_nonneg hx] at h
    exact h
  have hii (x : ℝ) (hx : 0 ≤ x) : f x ≤ g z + x*g a := by
    have h := hg.2.2.1 z (x • a)
    rw [hg.2.1, abs_of_nonneg hx] at h
    exact h
  have gb : g z ≤ avg X id f := by
    calc
      _ = (∑ x ∈ X.w.support, X.w x) * g z := by rw [X.sum_one,one_mul]
      _ ≤ _ := by
        rw [sum_mul]
        exact sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hlo x (X.supp _ hx)) (X.nonneg _)
  constructor
  · have pq : avg X id f - avg X (collapse X key i) f ≤ ε * avg X id f := by
      rw [hdiff]
      calc
        _ ≤ ∑ x ∈ S, X.w x * (g z + x*g a - m x*g a) := by
              refine sum_le_sum fun x hx => mul_le_mul_of_nonneg_left
                (sub_le_sub (hii x (X.supp _ (mem_filter.mp hx).1))
                  (hli _ (mean_nonneg X key _))) (X.nonneg _)
        _ = (∑ x ∈ S, X.w x)*g z := by
              simp only [mul_sub,mul_add,← mul_assoc,sum_sub_distrib,sum_add_distrib,← sum_mul]
              have he : (∑ x ∈ S, X.w x * m x) = ∑ x ∈ S, X.w x * x := balance X key i
              rw [he,add_sub_cancel_right]
        _ ≤ _ := mul_le_mul hp gb (gm g hg hz)
          ((sum_nonneg (fun x _ => X.nonneg x)).trans hp)
    linarith only [pq]
  · have pq : avg X id f - avg X (collapse X key i) f ≤ γ * mu X * g a := by
      rw [hdiff]
      calc
        _ ≤ ∑ x ∈ S, X.w x * (x*g a) := by
          refine sum_le_sum fun x hx => mul_le_mul_of_nonneg_left ?_ (X.nonneg _)
          have hu := hii x (X.supp _ (mem_filter.mp hx).1)
          have hl : g z ≤ f (m x) := hlo _ (mean_nonneg X key _)
          linarith only [hu,hl]
        _ = (∑ x ∈ S, X.w x * x) * g a := by simp only [sum_mul,mul_assoc]
        _ ≤ _ := mul_le_mul_of_nonneg_right hm (gm g hg ha)
    linarith only [pq]

theorem fixed (X : Law) (ρ δ ε γ : ℝ) (hρ : 1 ≤ ρ) (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (hγ : 0 ≤ γ) : Nonempty (Plan X X ρ δ ε γ) := by
  have hx (x : ℝ) (h : x ∈ X.w.support) : 0 ≤ x := X.supp _ h
  refine ⟨⟨id,id,id,hx,hx,hx,fun x h => ?_,fun _ => rfl,fun _ _ => ⟨le_rfl,le_rfl⟩,?_⟩⟩
  · exact (le_mul_of_one_le_left (hx x h) hρ).trans (le_add_of_nonneg_right (mul_nonneg hδ (hx x h)))
  intro d g hg z a hz ha f
  have hf : 0 ≤ avg X id f := sum_nonneg fun x h => mul_nonneg (X.nonneg _)
    (gm g hg (add_nonneg hz (smul_nonneg (hx _ h) ha)))
  have hm : 0 ≤ mu X := sum_nonneg (fun x h => mul_nonneg (hx _ h) (X.nonneg _))
  exact ⟨mul_le_of_le_one_left hf (by linarith),
    le_add_of_nonneg_right (mul_nonneg (mul_nonneg hγ hm) (gm g hg ha))⟩

end
end Transfer

namespace Transfer
open Finset

theorem one (r : ℕ) (hr : 1 ≤ r) (δ ρ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hρ : 1 < ρ)
    (X : Law) (hX : IsLatticeLC X) :
    Nonempty (Plan X (tailMap r δ ρ X) ρ δ ((2:ℝ)⁻¹^r) (3*(r+2)*(2:ℝ)⁻¹^r)) := by
  classical
  unfold tailMap
  split
  · exact fixed X _ _ _ _ hρ.le hδ0.le (by positivity) (by positivity)
  rename_i hc
  let b := baseline X
  let ν := activeMean X b
  let key := cellKey r δ ρ b ν
  let co : ℤ → ℤ := fun k => if k = -2 then 0 else 1
  obtain ⟨hb,hs,hν,hp,hm⟩ := bounds_three X hX hc r hr
  let m := fun x => cellMean X key (key x)
  let c := fun x => cellMean X (co ∘ key) ((co ∘ key) x)
  have tail (x : ℝ) : key x = -3 ↔ 3*ν*r ≤ x-b := key_tail hr hδ0 hδ1 hρ hν
  have ff : X.w.support.filter (fun x => key x = -3) =
      X.w.support.filter (fun x => 3*ν*r ≤ x-b) := by
    ext x
    simp only [mem_filter,tail]
  refine ⟨⟨collapse X key (-3),m,c,?_,fun x _ => mean_nonneg _ _ _,
    fun x _ => mean_nonneg _ _ _,?_,push X key,?_,?_⟩⟩
  · intro x hx
    unfold collapse
    split
    · exact mean_nonneg _ _ _
    · exact X.supp _ hx
  · intro x hx
    have he : c x = if b < x then b+ν else x :=
      active_cell X hr hδ0 hρ hν hs hx rfl
    rw [he]
    unfold collapse
    simp only [tail]
    exact bin_bound X hr hδ0 hδ1 hρ hb hν hs hx
  · intro f hf
    exact ⟨coarse X key co f hf, jensen X key f hf⟩
  · apply gap
    · rw [ff]; exact hp
    · rw [ff]; exact hm

/-- Direct one-sided control of the tail loss permits coefficient three
in place of six in the rank term of (31). -/
theorem three (r : ℕ) (hr : 1 ≤ r) (δ ρ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hρ : 1 < ρ)
    {d n : ℕ} (X : Fin n → Law) (hX : ∀ j, IsLatticeLC (X j)) (a : Fin n → Fin d → ℝ)
    (ha : ∀ j, 0 ≤ a j) (g : (Fin d → ℝ) → ℝ) (hg : IsMonotoneNorm g) :
    (1 - min ((n : ℝ) * (2 : ℝ)⁻¹ ^ r) (3 * (dirRank a : ℝ) * (r + 2) * (2 : ℝ)⁻¹ ^ r)) *
        expNorm g X a ≤ (ρ + δ) * expNorm g (fun j => tailMap r δ ρ (X j)) a ∧
      expNorm g (fun j => tailMap r δ ρ (X j)) a ≤ expNorm g X a := by
  have p := fun j => Classical.choice (one r hr δ ρ hδ0 hδ1 hρ (X j) (hX j))
  have h := finish X _ _ _ _ _ hρ.le hδ0.le (by positivity : 0 ≤ (2:ℝ)⁻¹^r)
    (pow_le_one₀ (by norm_num) (by norm_num)) (by positivity : 0 ≤ 3*(r+2)*(2:ℝ)⁻¹^r)
    p a ha g hg
  rw [show 3*((r:ℝ)+2)*(2:ℝ)⁻¹^r*(dirRank a : ℝ) =
    3*(dirRank a : ℝ)*(r+2)*(2:ℝ)⁻¹^r by ring] at h
  exact h
end Transfer

theorem solution (r : ℕ) (hr : 1 ≤ r) (δ ρ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hρ : 1 < ρ)
    {d n : ℕ} (X : Fin n → Law) (hX : ∀ j, IsLatticeLC (X j)) (a : Fin n → Fin d → ℝ)
    (ha : ∀ j, 0 ≤ a j) (g : (Fin d → ℝ) → ℝ) (hg : IsMonotoneNorm g) :
    (1 - min ((n : ℝ) * (2 : ℝ)⁻¹ ^ r) (6 * (dirRank a : ℝ) * (r + 2) * (2 : ℝ)⁻¹ ^ r)) *
        expNorm g X a ≤ (ρ + δ) * expNorm g (fun j => tailMap r δ ρ (X j)) a ∧
      expNorm g (fun j => tailMap r δ ρ (X j)) a ≤ expNorm g X a := by
  have h := Transfer.three r hr δ ρ hδ0 hδ1 hρ X hX a ha g hg
  refine ⟨le_trans ?_ h.1,h.2⟩
  apply mul_le_mul_of_nonneg_right _ (show 0 ≤ expNorm g X a from
    Transfer.eff_pos (fun j => Transfer.init (X j)) a g ha hg)
  apply sub_le_sub_left
  apply min_le_min le_rfl
  gcongr
  norm_num
