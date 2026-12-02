-- Prove2me | solution 1 for EuclidDiamStream.theorem_2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T23:52:39.904686+00:00
-- url     : https://prove2.me/submissions/0d83000d-a6c9-4a37-8761-800bd6838297
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_ed.hex_44.Def_EuclidDiamStream_hardDist
import Theorems.hex_fd.hex_fc.Thm_EuclidDiamStream_lemma_3_3
import Theorems.hex_dc.hex_5d.Thm_EuclidDiamStream_lemma_3_4

section
namespace EuclidDiamStream.Dev.Thm2
open EuclidDiamStream

/-- The defining set of `hardDim`. -/
def S (n : ℕ) (c : ℝ) : Set ℕ :=
  {d : ℕ | 0 < d ∧ 1 + ∑ j ∈ Finset.range (⌊(d : ℝ) / (12 * c ^ 2)⌋₊ + 1), d.choose j ≤ n}

lemma one_mem_S {n : ℕ} {c : ℝ} (hn : 2 ≤ n) (hc : 1 < c) : 1 ∈ S n c := by
  have hc2 : (1 : ℝ) < c ^ 2 := by nlinarith
  have h0 : ⌊((1 : ℕ) : ℝ) / (12 * c ^ 2)⌋₊ = 0 := by
    apply Nat.floor_eq_zero.mpr
    rw [div_lt_one (by positivity)]
    push_cast; linarith
  refine ⟨one_pos, ?_⟩
  rw [h0]; simpa using hn

lemma bdd_S {n : ℕ} {c : ℝ} (hc : 1 < c) : BddAbove (S n c) := by
  refine ⟨n + ⌈12 * c ^ 2⌉₊, fun d hd => ?_⟩
  obtain ⟨hd0, hd1⟩ := hd
  by_cases h : (d : ℝ) < 12 * c ^ 2
  · have : d ≤ ⌈12 * c ^ 2⌉₊ := by
      have := Nat.le_ceil (12 * c ^ 2)
      exact_mod_cast (le_trans h.le this)
    omega
  · push_neg at h
    have hpos : 0 < ⌊(d : ℝ) / (12 * c ^ 2)⌋₊ := by
      apply Nat.floor_pos.mpr
      rw [le_div_iff₀ (by positivity)]; linarith
    have hsub : Finset.range 2 ⊆ Finset.range (⌊(d : ℝ) / (12 * c ^ 2)⌋₊ + 1) := by
      intro x hx; simp at hx ⊢; omega
    have := Finset.sum_le_sum_of_subset (f := fun j => d.choose j) hsub
    have e2 : ∑ j ∈ Finset.range 2, d.choose j = 1 + d := by
      simp [Finset.sum_range_succ]
    omega

lemma hardDim_mem {n : ℕ} {c : ℝ} (hn : 2 ≤ n) (hc : 1 < c) : hardDim n c ∈ S n c :=
  Nat.sSup_mem ⟨1, one_mem_S hn hc⟩ (bdd_S hc)

lemma hardDim_pos {n : ℕ} {c : ℝ} (hn : 2 ≤ n) (hc : 1 < c) : 0 < hardDim n c :=
  (hardDim_mem hn hc).1

lemma hardDim_succ_not_mem {n : ℕ} {c : ℝ} (hc : 1 < c) : hardDim n c + 1 ∉ S n c := by
  intro h
  have := le_csSup (bdd_S hc) h
  have h2 : hardDim n c + 1 ≤ hardDim n c := this
  omega

lemma le_hardDim {n : ℕ} {c : ℝ} (hc : 1 < c) (D : ℕ) (hD : 1 ≤ D)
    (hDn : 1 + 2 ^ D ≤ n) : D ≤ hardDim n c := by
  apply le_csSup (bdd_S hc)
  refine ⟨hD, le_trans ?_ hDn⟩
  have : ∑ j ∈ Finset.range (⌊(D : ℝ) / (12 * c ^ 2)⌋₊ + 1), D.choose j ≤ 2 ^ D := by
    rw [← Nat.sum_range_choose D]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro x hx
      simp only [Finset.mem_range] at hx ⊢
      have hle : ⌊(D : ℝ) / (12 * c ^ 2)⌋₊ ≤ D := by
        apply Nat.floor_le_of_le
        rw [div_le_iff₀ (by positivity)]
        have : (1 : ℝ) ≤ c ^ 2 := by nlinarith
        have : (0 : ℝ) ≤ D := by positivity
        nlinarith
      omega
    · intros; exact Nat.zero_le _
  omega

lemma hardScale_pos {n : ℕ} {c : ℝ} (hn : 2 ≤ n) (hc : 1 < c) : 0 < hardScale n c := by
  unfold hardScale
  have := hardDim_pos hn hc
  have h1 : (0 : ℝ) < hardDim n c := by exact_mod_cast this
  positivity

end EuclidDiamStream.Dev.Thm2
end

section
namespace EuclidDiamStream.Dev.Thm2
open EuclidDiamStream

lemma embed_inj {d Δ : ℕ} (hΔ : 1 ≤ Δ) {z z' : Cube d} (h : embed Δ z = embed Δ z') : z = z' := by
  funext i
  have := congrFun h i
  unfold embed at this
  obtain ⟨Δ', rfl⟩ : ∃ Δ', Δ = Δ' + 1 := ⟨Δ - 1, by omega⟩
  by_cases h1 : z i <;> by_cases h2 : z' i <;> simp_all [Fin.ext_iff]

lemma embed_val {d Δ : ℕ} (hΔ : 1 ≤ Δ) (z : Cube d) (i : Fin d) :
    ((embed Δ z i : ℕ) : ℝ) = if z i then 1 else 0 := by
  obtain ⟨Δ', rfl⟩ : ∃ Δ', Δ = Δ' + 1 := ⟨Δ - 1, by omega⟩
  unfold embed
  by_cases h : z i <;> simp [h]

lemma euclidDist_embed {d Δ : ℕ} (hΔ : 1 ≤ Δ) (z z' : Cube d) :
    euclidDist (embed Δ z) (embed Δ z') = Real.sqrt (ham z z') := by
  unfold euclidDist ham hammingDist
  congr 1
  simp only [embed_val hΔ]
  rw [Finset.card_filter]
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  by_cases h1 : z i <;> by_cases h2 : z' i <;> simp [h1, h2]

lemma ball_card_le {d : ℕ} (x : Cube d) (τ : ℕ) :
    (hamBall x τ).card ≤ ∑ j ∈ Finset.range (τ + 1), d.choose j := by
  classical
  let g : Cube d → Finset (Fin d) := fun z => Finset.univ.filter (fun i => x i ≠ z i)
  have ginj : Function.Injective g := by
    intro z z' h
    funext i
    have := congrArg (fun s => i ∈ s) h
    simp only [g, Finset.mem_filter, Finset.mem_univ, true_and, eq_iff_iff] at this
    revert this
    cases x i <;> cases z i <;> cases z' i <;> simp
  have h1 : (hamBall x τ).card = ((hamBall x τ).image g).card :=
    (Finset.card_image_of_injective _ ginj).symm
  have h2 : (hamBall x τ).image g ⊆
      (Finset.range (τ + 1)).biUnion (fun j => Finset.powersetCard j (Finset.univ : Finset (Fin d))) := by
    intro s hs
    simp only [Finset.mem_image, hamBall, Finset.mem_filter, Finset.mem_univ, true_and] at hs
    obtain ⟨z, hz, rfl⟩ := hs
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard]
    exact ⟨(g z).card, by unfold ham hammingDist at hz; simpa [g] using Nat.lt_succ_of_le hz,
      Finset.subset_univ _, rfl⟩
  calc (hamBall x τ).card = ((hamBall x τ).image g).card := h1
    _ ≤ _ := Finset.card_le_card h2
    _ ≤ ∑ j ∈ Finset.range (τ + 1), (Finset.powersetCard j (Finset.univ : Finset (Fin d))).card :=
        Finset.card_biUnion_le
    _ = _ := by simp

end EuclidDiamStream.Dev.Thm2
end

section
namespace EuclidDiamStream.Dev.Thm2
open EuclidDiamStream

lemma hardVec_supp {d K : ℕ} (Δ τ P : ℕ) (hP : 0 < P) (x y : Cube d) (b : Bool) (w : Cube d → Fin K) (p : Point d Δ) :
    p ∈ supp (hardVec Δ τ P x y b w) →
      (∃ z, embed Δ z = p ∧ ham x z ≤ τ) ∨ (p = embed Δ y ∧ b = true) := by
  intro h
  simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at h
  unfold hardVec at h
  split_ifs at h with h1 h2
  · exact Or.inl h1
  · exact Or.inr h2
  · exact absurd rfl h

lemma hardVec_ball {d K : ℕ} (Δ τ P : ℕ) (x y : Cube d) (b : Bool) (w : Cube d → Fin K) (z : Cube d)
    (hz : ham x z ≤ τ) : embed Δ z ∈ supp (hardVec Δ τ P x y b w) := by
  classical
  simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and]
  unfold hardVec
  rw [dif_pos ⟨z, rfl, hz⟩]
  omega

lemma hardVec_far {d K : ℕ} {Δ : ℕ} (hΔ : 1 ≤ Δ) (τ P : ℕ) (hP : 0 < P) (x y : Cube d)
    (w : Cube d → Fin K) (hy : ¬ ham x y ≤ τ) :
    embed Δ y ∈ supp (hardVec Δ τ P x y true w) := by
  classical
  simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and]
  unfold hardVec
  rw [dif_neg, if_pos ⟨rfl, rfl⟩]
  · omega
  · rintro ⟨z, hz, hz'⟩
    have := embed_inj hΔ hz
    subst this
    exact hy hz'

lemma diamGap_ne_none_gen {d K : ℕ} {n : ℕ} {c : ℝ} (hc : 1 < c) {Δ : ℕ} (hΔ : 1 ≤ Δ)
    (τ P : ℕ) (hP : 0 < P) (hdpos : 0 < d)
    (hdS : 1 + ∑ j ∈ Finset.range (τ + 1), d.choose j ≤ n)
    (hτle : (τ : ℝ) ≤ d / (12 * c ^ 2))
    (x y : Cube d) (b : Bool) (w : Cube d → Fin K)
    (hbad : ¬ (b = true ∧ 3 * ham x y < d)) :
    diamGap (Real.sqrt d / (c * Real.sqrt 3)) c n (hardVec Δ τ P x y b w) ≠ none := by
  classical
  set v := hardVec Δ τ P x y b w with hv
  have hdR : (0 : ℝ) < d := by exact_mod_cast hdpos
  have hc0 : 0 < c := by linarith
  -- support card
  have hcard : (supp v).card ≤ n := by
    have hsub : supp v ⊆ (hamBall x τ).image (embed Δ) ∪ {embed Δ y} := by
      intro p hp
      rcases hardVec_supp Δ τ P hP x y b w p hp with ⟨z, rfl, hz⟩ | ⟨rfl, _⟩
      · apply Finset.mem_union_left
        exact Finset.mem_image.mpr ⟨z, by simp [hamBall, hz], rfl⟩
      · simp
    calc (supp v).card ≤ ((hamBall x τ).image (embed Δ) ∪ {embed Δ y}).card := Finset.card_le_card hsub
      _ ≤ ((hamBall x τ).image (embed Δ)).card + ({embed Δ y} : Finset _).card := Finset.card_union_le _ _
      _ ≤ (hamBall x τ).card + 1 := by
          rw [Finset.card_singleton]; exact Nat.add_le_add_right Finset.card_image_le 1
      _ ≤ _ := by
          have := ball_card_le x τ
          omega
  have hr2 : (Real.sqrt d / (c * Real.sqrt 3)) ^ 2 = d / (3 * c ^ 2) := by
    rw [div_pow, mul_pow, Real.sq_sqrt hdR.le, Real.sq_sqrt (by norm_num)]
    ring
  have hr0 : 0 < Real.sqrt d / (c * Real.sqrt 3) := by positivity
  have hfin : BddAbove ((fun p : Point d Δ × Point d Δ => euclidDist p.1 p.2) ''
      (↑(supp v ×ˢ supp v) : Set _)) :=
    ((Finset.finite_toSet _).image _).bddAbove
  have gap1 : diam v ≤ (Real.sqrt d / (c * Real.sqrt 3)) → diamGap ((Real.sqrt d / (c * Real.sqrt 3))) c n v ≠ none := by
    intro h
    unfold diamGap
    rw [if_pos ⟨h, hcard⟩]; simp
  have gap2 : ¬ diam v ≤ (Real.sqrt d / (c * Real.sqrt 3)) → c * (Real.sqrt d / (c * Real.sqrt 3)) ≤ diam v →
      diamGap ((Real.sqrt d / (c * Real.sqrt 3))) c n v ≠ none := by
    intro h h'
    unfold diamGap
    rw [if_neg (fun h2 => h h2.1), if_pos ⟨h', hcard⟩]; simp
  by_cases hin : ∀ p ∈ supp v, ∃ z, embed Δ z = p ∧ ham x z ≤ τ
  · -- all in the ball
    have hdiam : diam v ≤ (Real.sqrt d / (c * Real.sqrt 3)) := by
      unfold diam
      apply Real.sSup_le _ hr0.le
      rintro _ ⟨⟨p, q⟩, hpq, rfl⟩
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at hpq
      obtain ⟨z, rfl, hz⟩ := hin p hpq.1
      obtain ⟨z', rfl, hz'⟩ := hin q hpq.2
      simp only
      rw [euclidDist_embed hΔ]
      rw [Real.sqrt_le_left hr0.le, hr2]
      have h1 : ham z z' ≤ 2 * τ := by
        have := hammingDist_triangle z x z'
        unfold ham at hz hz' ⊢
        rw [hammingDist_comm z x] at this
        omega
      have h2 : (ham z z' : ℝ) ≤ 2 * τ := by exact_mod_cast h1
      rw [le_div_iff₀ (by positivity)]
      have : (τ : ℝ) * (12 * c ^ 2) ≤ d := by
        rwa [le_div_iff₀ (by positivity)] at hτle
      nlinarith [sq_nonneg c]
    exact gap1 hdiam
  · obtain ⟨p, hp, hnp⟩ : ∃ p ∈ supp v, ¬ ∃ z, embed Δ z = p ∧ ham x z ≤ τ := by
      by_contra h
      exact hin (fun p hp => by by_contra h'; exact h ⟨p, hp, h'⟩)
    rcases hardVec_supp Δ τ P hP x y b w p hp with ⟨z, hz1, hz2⟩ | ⟨rfl, hb⟩
    · exact absurd ⟨z, hz1, hz2⟩ hnp
    · have hy : ¬ ham x y ≤ τ := fun h => hnp ⟨y, rfl, h⟩
      subst hb
      have hxy : ¬ 3 * ham x y < d := fun h => hbad ⟨rfl, h⟩
      have hxs := hardVec_ball Δ τ P x y true w x (by simp [ham, hammingDist])
      have hys := hardVec_far hΔ τ P hP x y w hy
      have hdle : euclidDist (embed Δ x) (embed Δ y) ≤ diam v := by
        unfold diam
        apply le_csSup hfin
        exact ⟨(embed Δ x, embed Δ y), Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨hxs, hys⟩), rfl⟩
      by_cases h1 : diam v ≤ (Real.sqrt d / (c * Real.sqrt 3))
      · exact gap1 h1
      · 
        have : c * (Real.sqrt d / (c * Real.sqrt 3)) ≤ diam v := by
          refine le_trans ?_ hdle
          rw [euclidDist_embed hΔ]
          apply Real.le_sqrt_of_sq_le
          have : (c * (Real.sqrt d / (c * Real.sqrt 3))) ^ 2 = d / 3 := by
            rw [mul_pow, hr2]; field_simp
          rw [this]
          have : (d : ℝ) ≤ 3 * ham x y := by exact_mod_cast not_lt.mp hxy
          linarith
        exact gap2 h1 this

lemma diamGap_ne_none {K : ℕ} {n : ℕ} {c : ℝ} (hn : 2 ≤ n) (hc : 1 < c) {Δ : ℕ} (hΔ : 1 ≤ Δ)
    (P : ℕ) (hP : 0 < P) (x y : Cube (hardDim n c)) (b : Bool)
    (w : Cube (hardDim n c) → Fin K)
    (hbad : ¬ (b = true ∧ 3 * ham x y < hardDim n c)) :
    diamGap (hardScale n c) c n (hardVec Δ (hardTau n c) P x y b w) ≠ none :=
  diamGap_ne_none_gen hc hΔ (hardTau n c) P hP (hardDim_pos hn hc) (hardDim_mem hn hc).2
    (Nat.floor_le (by have := hardDim_pos hn hc; positivity)) x y b w hbad

end EuclidDiamStream.Dev.Thm2
end

section
namespace EuclidDiamStream.Dev.Thm2
open EuclidDiamStream

lemma sum_half_ham {d : ℕ} (x : Cube d) :
    ∑ z : Cube d, ((1 : ℝ) / 2) ^ (ham x z) = (3 / 2) ^ d := by
  have h := Finset.prod_univ_sum (fun (_ : Fin d) => (Finset.univ : Finset Bool))
    (fun i (b : Bool) => if b = x i then (1 : ℝ) else 1 / 2)
  simp only [Fintype.piFinset_univ] at h
  have h1 : ∀ i, ∑ b : Bool, (if b = x i then (1 : ℝ) else 1 / 2) = 3 / 2 := by
    intro i; cases x i <;> simp <;> norm_num
  simp only [h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro z _
  have : ∏ i, (if z i = x i then (1 : ℝ) else 1 / 2) = (1 / 2) ^ (ham x z) := by
    rw [Finset.prod_ite]
    simp only [Finset.prod_const_one, one_mul, ham, hammingDist, Finset.prod_const]
    congr 2
    apply Finset.filter_congr
    intro i _
    simp [eq_comm]
  exact this.symm

lemma count_small {d : ℕ} (x : Cube d) :
    ((Finset.univ.filter (fun z : Cube d => 3 * ham x z < d)).card : ℝ) ≤
      (2 : ℝ) ^ ((d : ℝ) / 3) * (3 / 2) ^ d := by
  rw [← sum_half_ham x]
  have : ∀ z ∈ Finset.univ.filter (fun z : Cube d => 3 * ham x z < d),
      (2 : ℝ) ^ ((d : ℝ) / 3) ≤ 2 ^ d * 0 + 2 ^ ((d : ℝ) / 3) := fun z _ => by simp
  have key : ∀ z ∈ Finset.univ.filter (fun z : Cube d => 3 * ham x z < d),
      (1 : ℝ) ≤ (2 : ℝ) ^ ((d : ℝ) / 3) * ((1 : ℝ) / 2) ^ (ham x z) := by
    intro z hz
    have hz' : 3 * ham x z < d := (Finset.mem_filter.mp hz).2
    have h1 : ((1 : ℝ) / 2) ^ (ham x z) = (2 : ℝ) ^ (-(ham x z : ℝ)) := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]
    rw [h1, ← Real.rpow_add (by norm_num)]
    apply Real.one_le_rpow (by norm_num)
    have : (3 * ham x z : ℝ) < d := by exact_mod_cast hz'
    linarith
  calc ((Finset.univ.filter (fun z : Cube d => 3 * ham x z < d)).card : ℝ)
      = ∑ z ∈ Finset.univ.filter (fun z : Cube d => 3 * ham x z < d), (1 : ℝ) := by simp
    _ ≤ ∑ z ∈ Finset.univ.filter (fun z : Cube d => 3 * ham x z < d),
          (2 : ℝ) ^ ((d : ℝ) / 3) * ((1 : ℝ) / 2) ^ (ham x z) := Finset.sum_le_sum key
    _ ≤ ∑ z : Cube d, (2 : ℝ) ^ ((d : ℝ) / 3) * ((1 : ℝ) / 2) ^ (ham x z) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => by positivity)
    _ = (2 : ℝ) ^ ((d : ℝ) / 3) * ∑ z : Cube d, ((1 : ℝ) / 2) ^ (ham x z) := by rw [Finset.mul_sum]
    _ = _ := by rw [sum_half_ham]

/-- the contraction ratio -/
noncomputable def rho : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 3) * (3 / 4)

lemma rho_lt_one : rho < 1 := by
  have h0 : 0 ≤ rho := by unfold rho; positivity
  have h3 : rho ^ 3 = 27 / 32 := by
    unfold rho
    rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  by_contra h
  push_neg at h
  have : 1 ≤ rho ^ 3 := one_le_pow₀ h
  linarith

lemma frac_small {d : ℕ} :
    ((Finset.univ.filter (fun p : Cube d × Cube d => 3 * ham p.1 p.2 < d)).card : ℝ) ≤
      rho ^ d * 4 ^ d := by
  have h1 : (Finset.univ.filter (fun p : Cube d × Cube d => 3 * ham p.1 p.2 < d)).card =
      ∑ x : Cube d, (Finset.univ.filter (fun z : Cube d => 3 * ham x z < d)).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.card_filter]
  rw [h1]
  push_cast
  calc ∑ x : Cube d, ((Finset.univ.filter (fun z : Cube d => 3 * ham x z < d)).card : ℝ)
      ≤ ∑ x : Cube d, (2 : ℝ) ^ ((d : ℝ) / 3) * (3 / 2) ^ d := Finset.sum_le_sum (fun x _ => count_small x)
    _ = 2 ^ d * ((2 : ℝ) ^ ((d : ℝ) / 3) * (3 / 2) ^ d) := by
        simp
    _ = rho ^ d * 4 ^ d := by
        have : (2 : ℝ) ^ ((d : ℝ) / 3) = ((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ d := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; ring
        rw [this]
        unfold rho
        rw [mul_pow, div_pow, div_pow]
        have : (4 : ℝ) ^ d = 2 ^ d * 2 ^ d := by rw [← mul_pow]; norm_num
        rw [this]
        field_simp

end EuclidDiamStream.Dev.Thm2
end

section
namespace EuclidDiamStream.Dev.Thm2
open EuclidDiamStream

lemma outer_add_compl {α : Type*} (p : PMF α) (E : Set α) :
    p.toOuterMeasure E + p.toOuterMeasure Eᶜ = 1 := by
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← ENNReal.tsum_add]
  have : ∀ x, E.indicator p x + Eᶜ.indicator p x = p x := fun x => by
    have := Set.indicator_self_add_compl E p
    exact congrFun this x
  simp only [this]
  exact p.tsum_coe

lemma uniform_pair_bound {d K : ℕ} [Nonempty (Fin K)] :
    (PMF.uniformOfFintype (Cube d × Cube d × Bool × (Cube d → Fin K))).toOuterMeasure
      {t | 3 * ham t.1 t.2.1 < d} ≤ ENNReal.ofReal (rho ^ d) := by
  classical
  rw [PMF.toOuterMeasure_apply_fintype]
  simp only [PMF.uniformOfFintype_apply, Set.indicator_apply, Set.mem_setOf_eq]
  have hK : 0 < Fintype.card (Cube d → Fin K) := Fintype.card_pos
  set M := Fintype.card (Cube d × Cube d × Bool × (Cube d → Fin K)) with hM
  have hc : M = (2 ^ d * 2 ^ d) * (2 * Fintype.card (Cube d → Fin K)) := by
    simp [hM, Fintype.card_prod, Fintype.card_bool, mul_assoc]
  have hN : (∑ t : Cube d × Cube d × Bool × (Cube d → Fin K),
      (if 3 * ham t.1 t.2.1 < d then ((M : ENNReal))⁻¹ else 0)) =
      ((Finset.univ.filter (fun p : Cube d × Cube d => 3 * ham p.1 p.2 < d)).card : ENNReal) *
        (2 * Fintype.card (Cube d → Fin K)) * (M : ENNReal)⁻¹ := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul, Nat.cast_sum,
      Finset.sum_mul]
    apply Finset.sum_congr rfl; intro x _
    apply Finset.sum_congr rfl; intro y _
    split_ifs <;> simp [mul_assoc]
  rw [hN]
  have hMpos : (0 : ℝ) < M := by rw [hc]; push_cast; positivity
  have hfr := frac_small (d := d)
  have hMR : (M : ℝ) = 2 ^ d * 2 ^ d * (2 * Fintype.card (Cube d → Fin K)) := by
    rw [hc]; push_cast; ring
  have hMne : (M : ENNReal) ≠ 0 := by exact_mod_cast hMpos.ne'
  calc _ = ENNReal.ofReal ((((Finset.univ.filter (fun p : Cube d × Cube d => 3 * ham p.1 p.2 < d)).card : ℝ) *
        (2 * Fintype.card (Cube d → Fin K))) / M) := by
        rw [ENNReal.ofReal_div_of_pos hMpos, ENNReal.ofReal_mul (by positivity)]
        simp [ENNReal.ofReal_natCast, div_eq_mul_inv]
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        rw [div_le_iff₀ hMpos, hMR]
        have h4 : (4 : ℝ) ^ d = 2 ^ d * 2 ^ d := by rw [← mul_pow]; norm_num
        rw [h4] at hfr
        have : (0 : ℝ) ≤ 2 * Fintype.card (Cube d → Fin K) := by positivity
        nlinarith

lemma part2_bound {n : ℕ} {c : ℝ} (hn : 2 ≤ n) (hc : 1 < c) {Δ : ℕ} (hΔ : 1 ≤ Δ) (P U : ℕ+) :
    (hardDist n c Δ P U).toOuterMeasure {v | diamGap (hardScale n c) c n v = none} ≤
      ENNReal.ofReal (rho ^ hardDim n c) := by
  unfold hardDist
  rw [PMF.toOuterMeasure_map_apply]
  refine le_trans (MeasureTheory.OuterMeasure.mono _ ?_) uniform_pair_bound
  intro t ht
  simp only [Set.mem_preimage, Set.mem_setOf_eq] at ht ⊢
  by_contra hcon
  exact diamGap_ne_none hn hc hΔ (P : ℕ) P.pos t.1 t.2.1 t.2.2.1 t.2.2.2
    (fun h => hcon h.2) ht

theorem part2 (ε : ℝ) (hε : 0 < ε) : ∃ n₁ : ℕ, ∀ (n : ℕ) (c : ℝ) (Δ : ℕ) (P U : ℕ+), n₁ ≤ n → 1 < c → 1 ≤ Δ →
      (hardDist n c Δ P U).toOuterMeasure {v | diamGap (hardScale n c) c n v = none} ≤
        ENNReal.ofReal ε := by
  obtain ⟨D, hD⟩ := exists_pow_lt_of_lt_one hε rho_lt_one
  have hr0 : 0 ≤ rho := by unfold rho; positivity
  refine ⟨1 + 2 ^ (D + 1), fun n c Δ P U hn hc hΔ => ?_⟩
  have hn2 : 2 ≤ n := by
    have : 1 ≤ 2 ^ (D + 1) := Nat.one_le_two_pow
    omega
  refine le_trans (part2_bound hn2 hc hΔ P U) (ENNReal.ofReal_le_ofReal ?_)
  have := le_hardDim hc (D + 1) (by omega) hn
  calc rho ^ hardDim n c ≤ rho ^ (D + 1) := pow_le_pow_of_le_one hr0 rho_lt_one.le this
    _ ≤ rho ^ D := pow_le_pow_of_le_one hr0 rho_lt_one.le (by omega)
    _ ≤ ε := hD.le

end EuclidDiamStream.Dev.Thm2
end

section
namespace EuclidDiamStream.Dev.Thm2
open EuclidDiamStream

/-- binomial tail bound -/
lemma binom_tail {D k : ℕ} (hk : k ≤ D) {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    ((∑ j ∈ Finset.range (k + 1), D.choose j : ℕ) : ℝ) * x ^ k ≤ (1 + x) ^ D := by
  have h1 : ((∑ j ∈ Finset.range (k + 1), D.choose j : ℕ) : ℝ) * x ^ k ≤
      ∑ j ∈ Finset.range (k + 1), (D.choose j : ℝ) * x ^ j := by
    push_cast
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j hj
    have : j ≤ k := by simp at hj; omega
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hx0.le hx1 this) (by positivity)
  have h2 : ∑ j ∈ Finset.range (k + 1), (D.choose j : ℝ) * x ^ j ≤
      ∑ j ∈ Finset.range (D + 1), (D.choose j : ℝ) * x ^ j := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro j hj; simp at hj ⊢; omega
    · intros; positivity
  have h3 : (1 + x) ^ D = ∑ j ∈ Finset.range (D + 1), (D.choose j : ℝ) * x ^ j := by
    rw [add_comm, add_pow]
    apply Finset.sum_congr rfl
    intro j _
    simp [mul_comm]
  linarith

lemma log_two_bounds : Real.log 2 < 1 ∧ 0.69 < Real.log 2 := by
  constructor
  · have := Real.log_two_lt_d9; linarith
  · have := Real.log_two_gt_d9; linarith

lemma log_n_le {n : ℕ} {c : ℝ} (hn : 2 ≤ n) (hc : 1 < c) :
    12 * c ^ 2 ≤ (hardDim n c : ℝ) + 1 ∧
    Real.log n ≤ ((hardDim n c : ℝ) + 1) * Real.logb 2 (2 * c) / c ^ 2 := by
  set d := hardDim n c with hd
  have hc0 : 0 < c := by linarith
  have hc2 : 1 < c ^ 2 := by nlinarith
  have hnot := hardDim_succ_not_mem (n := n) hc
  rw [← hd] at hnot
  simp only [S, Set.mem_setOf_eq, not_and, not_le] at hnot
  have hnot := hnot (Nat.succ_pos d)
  push_cast at hnot
  set τ' := ⌊((d : ℝ) + 1) / (12 * c ^ 2)⌋₊ with hτ'
  set Ssum := ∑ j ∈ Finset.range (τ' + 1), (d + 1).choose j with hSs
  have hDge : 12 * c ^ 2 ≤ (d : ℝ) + 1 := by
    by_contra hlt
    push_neg at hlt
    have : τ' = 0 := Nat.floor_eq_zero.mpr ((div_lt_one (by positivity)).mpr hlt)
    rw [hSs, this] at hnot
    simp at hnot
    omega
  refine ⟨hDge, ?_⟩
  have hnS : n ≤ Ssum := by omega
  have hSpos : 0 < Ssum := by omega
  -- the bound
  set x : ℝ := 1 / (12 * c ^ 2) with hx
  have hx0 : 0 < x := by positivity
  have hx1 : x ≤ 1 := by rw [hx, div_le_one (by positivity)]; nlinarith
  have hkD : τ' ≤ d + 1 := by
    have : (τ' : ℝ) ≤ ((d : ℝ) + 1) / (12 * c ^ 2) := Nat.floor_le (by positivity)
    have h2 : ((d : ℝ) + 1) / (12 * c ^ 2) ≤ (d : ℝ) + 1 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    exact_mod_cast this.trans h2
  have hbt := binom_tail hkD hx0 hx1
  have hm : (τ' : ℝ) ≤ ((d : ℝ) + 1) * x := by
    have : (τ' : ℝ) ≤ ((d : ℝ) + 1) / (12 * c ^ 2) := Nat.floor_le (by positivity)
    rw [hx]; rw [mul_one_div]; exact this
  have hSreal : (Ssum : ℝ) ≤ (1 + x) ^ (d + 1) / x ^ τ' := by
    rw [le_div_iff₀ (by positivity)]; exact hbt
  have hlogS : Real.log Ssum ≤ ((d : ℝ) + 1) * x * (Real.log 12 + 2 * Real.log c + 1) := by
    have hpos : (0 : ℝ) < Ssum := by exact_mod_cast hSpos
    have h1 : Real.log Ssum ≤ Real.log ((1 + x) ^ (d + 1) / x ^ τ') := Real.log_le_log hpos hSreal
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h1
    have h2 : Real.log (1 + x) ≤ x := by
      have := Real.add_one_le_exp x
      calc Real.log (1 + x) ≤ Real.log (Real.exp x) := Real.log_le_log (by positivity) (by linarith)
        _ = x := Real.log_exp x
    have h3 : Real.log x = -(Real.log 12 + 2 * Real.log c) := by
      rw [hx, one_div, Real.log_inv, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      push_cast; ring
    have h4 : 0 ≤ Real.log 12 + 2 * Real.log c := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ 12 by norm_num)
      have := Real.log_nonneg hc.le
      linarith
    push_cast at h1
    rw [h3] at h1
    have h5 : (τ' : ℝ) * (Real.log 12 + 2 * Real.log c) ≤
        ((d : ℝ) + 1) * x * (Real.log 12 + 2 * Real.log c) :=
      mul_le_mul_of_nonneg_right hm h4
    have h6 : ((d : ℝ) + 1) * Real.log (1 + x) ≤ ((d : ℝ) + 1) * x :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    nlinarith
  have hnR : (n : ℝ) ≤ Ssum := by exact_mod_cast hnS
  have hlogn : Real.log n ≤ Real.log Ssum :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) hnR
  -- numeric
  have hu1 : 1 ≤ Real.logb 2 (2 * c) := by
    have : Real.logb 2 2 ≤ Real.logb 2 (2 * c) :=
      Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by linarith)
    simpa using this
  obtain ⟨hl2a, _⟩ := log_two_bounds
  have hlogc : Real.log c ≤ Real.logb 2 (2 * c) := by
    have h1 : Real.log c ≤ Real.log (2 * c) := Real.log_le_log hc0 (by linarith)
    have h2 : Real.log (2 * c) = Real.logb 2 (2 * c) * Real.log 2 := by
      unfold Real.logb; field_simp
    nlinarith
  have hl12 : Real.log 12 ≤ 2.8 := by
    have h1 : Real.log 12 ≤ Real.log 16 := Real.log_le_log (by norm_num) (by norm_num)
    have h2 : Real.log 16 = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_lt_d9
    linarith
  have hx' : x = 1 / (12 * c ^ 2) := rfl
  have hfin : ((d : ℝ) + 1) * x * (Real.log 12 + 2 * Real.log c + 1) ≤
      ((d : ℝ) + 1) * Real.logb 2 (2 * c) / c ^ 2 := by
    have hD0 : 0 < (d : ℝ) + 1 := by positivity
    have : Real.log 12 + 2 * Real.log c + 1 ≤ 12 * Real.logb 2 (2 * c) := by linarith
    calc ((d : ℝ) + 1) * x * (Real.log 12 + 2 * Real.log c + 1)
        ≤ ((d : ℝ) + 1) * x * (12 * Real.logb 2 (2 * c)) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by rw [hx']; field_simp
  linarith

end EuclidDiamStream.Dev.Thm2
end

section
namespace EuclidDiamStream.Dev.Thm2
open EuclidDiamStream

lemma two_le_of_evading {d s τ : ℕ} (f : Cube d → (Fin s → ℝ))
    (h : IsBallSubspaceEvading (1 / 4) τ f) : 2 ≤ s := by
  classical
  by_contra hs
  push_neg at hs
  unfold IsBallSubspaceEvading at h
  set Z := Finset.univ.filter (fun z : Cube d => f z = 0) with hZ
  set N := Finset.univ.filter (fun z : Cube d => ¬ f z = 0) with hN
  have hsub : (Finset.univ : Finset (Cube d × Cube d)).filter
      (fun p => f p.2 ∉ Submodule.span ℝ (f '' (↑(hamBall p.1 τ) : Set (Cube d)))) ⊆ Z ×ˢ N := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hy : ¬ f p.2 = 0 := fun h0 => hp (by rw [h0]; exact Submodule.zero_mem _)
    have hx : f p.1 = 0 := by
      by_contra hx
      have hs1 : s = 1 := by
        rcases Nat.lt_or_ge s 1 with h0 | h1
        · exfalso; apply hy; funext i; exact absurd i.2 (by omega)
        · omega
      subst hs1
      apply hp
      have hmem : f p.1 ∈ Submodule.span ℝ (f '' (↑(hamBall p.1 τ) : Set (Cube d))) :=
        Submodule.subset_span ⟨p.1, by simp [hamBall, ham, hammingDist], rfl⟩
      have hx0 : f p.1 0 ≠ 0 := fun h0 => hx (by funext i; rw [Subsingleton.elim i 0]; simpa using h0)
      have : f p.2 = (f p.2 0 / f p.1 0) • f p.1 := by
        funext i; rw [Subsingleton.elim i 0]; simp; field_simp
      rw [this]
      exact Submodule.smul_mem _ _ hmem
    simp [hZ, hN, hx, hy]
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_product] at hcard
  have hsum : Z.card + N.card = 2 ^ d := by
    rw [hZ, hN, Finset.card_filter_add_card_filter_not]  
    simp [Fintype.card_fun]
  have hcardR : (((Finset.univ : Finset (Cube d × Cube d)).filter
      (fun p => f p.2 ∉ Submodule.span ℝ (f '' (↑(hamBall p.1 τ) : Set (Cube d))))).card : ℝ) ≤
      (Z.card : ℝ) * N.card := by exact_mod_cast hcard
  have hsumR : (Z.card : ℝ) + N.card = 2 ^ d := by exact_mod_cast hsum
  have h4 : (4 : ℝ) ^ d = 2 ^ d * 2 ^ d := by rw [← mul_pow]; norm_num
  have hpos : (0 : ℝ) < 2 ^ d := by positivity
  rw [h4] at h
  nlinarith [sq_nonneg ((Z.card : ℝ) - N.card)]

lemma final_ineq {n : ℕ} {c : ℝ} (hn : 2 ≤ n) (hc : 1 < c) {κ C : ℝ} (hκ : 0 < κ) (hC0 : 0 < C)
    (hC1 : C ≤ 1 / 20) (hC2 : C ≤ κ / 1152) {s : ℕ} (h2 : 2 ≤ s)
    (hs : Real.exp (κ * (hardTau n c : ℝ) ^ 2 / (hardDim n c : ℝ)) ≤ (s : ℝ)) :
    (n : ℝ) ^ (C / (c ^ 2 * Real.logb 2 (2 * c))) ≤ (s : ℝ) := by
  obtain ⟨hD, hL⟩ := log_n_le hn hc
  have hc0 : 0 < c := by linarith
  have hc2 : 1 < c ^ 2 := by nlinarith
  have hdpos : 0 < hardDim n c := hardDim_pos hn hc
  have hdR : (1 : ℝ) ≤ hardDim n c := by exact_mod_cast hdpos
  have hu1 : 1 ≤ Real.logb 2 (2 * c) := by
    have : Real.logb 2 2 ≤ Real.logb 2 (2 * c) :=
      Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by linarith)
    simpa using this
  have hu0 : 0 < Real.logb 2 (2 * c) := by linarith
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [Real.rpow_def_of_pos hnpos]
  set d := hardDim n c with hd
  set u := Real.logb 2 (2 * c) with hu
  have hE : Real.log n * (C / (c ^ 2 * u)) ≤ C * ((d : ℝ) + 1) / c ^ 4 := by
    calc Real.log n * (C / (c ^ 2 * u)) ≤ (((d : ℝ) + 1) * u / c ^ 2) * (C / (c ^ 2 * u)) :=
          mul_le_mul_of_nonneg_right hL (by positivity)
      _ = C * ((d : ℝ) + 1) / c ^ 4 := by field_simp
  by_cases hτ : hardTau n c = 0
  · have hlt : (d : ℝ) < 12 * c ^ 2 := by
      have : ⌊(d : ℝ) / (12 * c ^ 2)⌋₊ = 0 := hτ
      have := Nat.floor_eq_zero.mp this
      rwa [div_lt_one (by positivity)] at this
    have h13 : (d : ℝ) + 1 ≤ 13 * c ^ 2 := by nlinarith
    have : C * ((d : ℝ) + 1) / c ^ 4 ≤ 13 * C := by
      rw [div_le_iff₀ (by positivity)]
      have : C * ((d : ℝ) + 1) ≤ C * (13 * c ^ 2) := mul_le_mul_of_nonneg_left h13 hC0.le
      nlinarith [sq_nonneg (c ^ 2 - 1), mul_pos hC0 (by linarith : (0 : ℝ) < c ^ 2 - 1)]
    obtain ⟨_, hl2⟩ := log_two_bounds
    calc Real.exp _ ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr (by linarith)
      _ = 2 := Real.exp_log (by norm_num)
      _ ≤ s := by exact_mod_cast h2
  · have hτ1 : 1 ≤ hardTau n c := by omega
    have hx1 : 1 ≤ (d : ℝ) / (12 * c ^ 2) := by
      have : 0 < ⌊(d : ℝ) / (12 * c ^ 2)⌋₊ := hτ1
      exact Nat.floor_pos.mp this
    have hτx : (d : ℝ) / (12 * c ^ 2) < (hardTau n c : ℝ) + 1 := Nat.lt_floor_add_one _
    have hτ1R : (1 : ℝ) ≤ hardTau n c := by exact_mod_cast hτ1
    have hτ2 : (d : ℝ) / (24 * c ^ 2) ≤ hardTau n c := by
      have : (d : ℝ) / (24 * c ^ 2) = ((d : ℝ) / (12 * c ^ 2)) / 2 := by field_simp; ring
      rw [this]; linarith
    have hτsq : ((d : ℝ) / (24 * c ^ 2)) ^ 2 ≤ (hardTau n c : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hτ2 2
    have h1 : κ * (d : ℝ) / (576 * c ^ 4) ≤ κ * (hardTau n c : ℝ) ^ 2 / d := by
      rw [le_div_iff₀ (by positivity)]
      have : ((d : ℝ) / (24 * c ^ 2)) ^ 2 = (d : ℝ) ^ 2 / (576 * c ^ 4) := by field_simp; ring
      rw [this] at hτsq
      have := mul_le_mul_of_nonneg_left hτsq hκ.le
      calc κ * d / (576 * c ^ 4) * d = κ * ((d : ℝ) ^ 2 / (576 * c ^ 4)) := by field_simp
        _ ≤ _ := this
    have h2d : C * ((d : ℝ) + 1) / c ^ 4 ≤ κ * (d : ℝ) / (576 * c ^ 4) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : C * ((d : ℝ) + 1) ≤ C * (2 * d) := mul_le_mul_of_nonneg_left (by linarith) hC0.le
      have h3 : C * 576 ≤ κ / 2 := by linarith
      have h4 : 0 < (d : ℝ) * c ^ 4 := by positivity
      nlinarith [mul_le_mul_of_nonneg_right this (by positivity : (0 : ℝ) ≤ 576 * c ^ 4)]
    exact le_trans (Real.exp_le_exp.mpr (by linarith)) hs

end EuclidDiamStream.Dev.Thm2
end

section
namespace EuclidDiamStream.Dev.Thm2
open EuclidDiamStream

lemma hardError_le {s : ℕ} {n : ℕ} {c : ℝ} {Δ : ℕ} {P U : ℕ+}
    {T : Matrix (Fin s) (Point (hardDim n c) Δ) ℤ} {Dec : (Fin s → ℤ) → Bool} {δ : ℝ}
    (hδ : δ ≤ 1) (hδn : 0 ≤ δ) (h : ENNReal.ofReal (1 - δ) ≤ hardSuccess n c Δ P U T Dec) :
    hardError n c Δ P U T Dec ≤ ENNReal.ofReal δ := by
  have hsum := outer_add_compl (hardDist n c Δ P U)
    {v | some (Dec (T.mulVec v)) = diamGap (hardScale n c) c n v}
  have hcompl : ({v | some (Dec (T.mulVec v)) = diamGap (hardScale n c) c n v}ᶜ :
      Set (Point (hardDim n c) Δ → ℤ)) =
      {v | some (Dec (T.mulVec v)) ≠ diamGap (hardScale n c) c n v} := by
    ext v; simp
  rw [hcompl] at hsum
  unfold hardError
  unfold hardSuccess at h
  have h1 : ENNReal.ofReal (1 - δ) + ENNReal.ofReal δ = 1 := by
    rw [← ENNReal.ofReal_add (by linarith) hδn]; simp
  refine (ENNReal.add_le_add_iff_left (ENNReal.ofReal_ne_top (r := 1 - δ))).mp ?_
  rw [h1, ← hsum]
  exact add_le_add_left h _

end EuclidDiamStream.Dev.Thm2

namespace EuclidDiamStream
open Dev.Thm2

theorem chk_theorem_2 :
    (∀ (n : ℕ) (c : ℝ), 2 ≤ n → 1 < c → 0 < hardScale n c) ∧
    (∀ ε : ℝ, 0 < ε → ∃ n₁ : ℕ, ∀ (n : ℕ) (c : ℝ) (Δ : ℕ) (P U : ℕ+), n₁ ≤ n → 1 < c → 1 ≤ Δ →
      (hardDist n c Δ P U).toOuterMeasure {v | diamGap (hardScale n c) c n v = none} ≤
        ENNReal.ofReal ε) ∧
    (∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ,
      ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∀ c : ℝ, 1 < c → ∀ n : ℕ, n₀ ≤ n → ∀ Δ : ℕ, 1 ≤ Δ →
      ∀ lam : ℕ, ∃ P U : ℕ+,
        ∀ (s : ℕ) (T : Matrix (Fin s) (Point (hardDim n c) Δ) ℤ) (Dec : (Fin s → ℤ) → Bool),
          IsLinearSketch T lam → ENNReal.ofReal (1 - δ) ≤ hardSuccess n c Δ P U T Dec →
          (n : ℝ) ^ (C / (c ^ 2 * Real.logb 2 (2 * c))) ≤ (s : ℝ)) := by
  refine ⟨fun n c hn hc => hardScale_pos hn hc, part2, ?_⟩
  obtain ⟨d₀, hd₀⟩ := lemma_3_3 (1 / 16) (by norm_num)
  obtain ⟨κ, hκ, hκ'⟩ := lemma_3_4 (1 / 4) (by norm_num) (by norm_num)
  refine ⟨1 / 16, by norm_num, min (1 / 20) (κ / 1152), by positivity, 2 + 2 ^ (max d₀ 1), ?_⟩
  intro δ hδ hδ0 c hc n hn Δ hΔ lam
  have hpow : 0 < 2 ^ (max d₀ 1) := by positivity
  have hn2 : 2 ≤ n := by omega
  have hdge : d₀ ≤ hardDim n c :=
    le_trans (le_max_left _ _) (le_hardDim hc (max d₀ 1) (le_max_right _ _) (by omega))
  obtain ⟨P, U, hPU⟩ := hd₀ n c Δ hn2 hc hΔ hdge lam
  refine ⟨P, U, ?_⟩
  intro s T Dec hT hsucc
  have herr : hardError n c Δ P U T Dec ≤ ENNReal.ofReal (1 / 16) :=
    (hardError_le (by linarith) hδ.le hsucc).trans (ENNReal.ofReal_le_ofReal hδ0)
  have hev := hPU s T Dec hT herr
  have h4 : (4 : ℝ) * (1 / 16) = 1 / 4 := by norm_num
  rw [h4] at hev
  have hs3 := hκ' (hardDim n c) (hardTau n c) s _ hev
  have h2 := two_le_of_evading _ hev
  exact final_ineq hn2 hc hκ (lt_min (by norm_num) (by positivity)) (min_le_left _ _)
    (min_le_right _ _) h2 hs3

end EuclidDiamStream
end
theorem solution : type_of% @EuclidDiamStream.chk_theorem_2 := @EuclidDiamStream.chk_theorem_2
