-- Prove2me | solution 1 for SparseReznick.Psatz.lemma_3_5
-- status  : ACCEPTED   (prove)
-- author  : @mambocab
-- created : 2026-12-10T11:21:32.615524+00:00
-- url     : https://prove2.me/submissions/0ba7061c-2164-47b4-8350-0fb0173283ef

import Mathlib
import Definitions.hex_6d.hex_06.Def_SparseReznick_Psatz_Model
import Theorems.hex_cf.hex_48.Thm_SparseReznick_Psatz_lemma_3_4
open MvPolynomial SparseReznick.Psatz

/-
Proof found and written by AI agents (Claude); machine-checked by Lean, not reviewed by a
mathematician. Thank you to the human verifier.
Style: ponytail (https://github.com/DietrichGebert/ponytail); comments follow the ethos of
LLM UI Smells (https://gist.github.com/birep/bb865b2799d3f86d55fde62d7911afbb).
-/

namespace SparseReznick.Psatz

lemma crf_add {n m : ℕ} {I : Finset (Fin n)} {f g : (Fin n → ℝ) → ℝ}
    (hf : IsContRatForm I m f) (hg : IsContRatForm I m g) : IsContRatForm I m (f + g) := by
  obtain ⟨df, cf, hf, P, Q, hP, hQ, hQ0, hPQ⟩ := hf
  obtain ⟨dg, cg, hg, P', Q', hP', hQ', hQ0', hPQ'⟩ := hg
  refine ⟨fun x y h => by simp [df x y h, dg x y h], cf.add cg,
    fun t x => by simp [hf, hg, mul_add], P * Q' + P' * Q, Q * Q',
    add_mem (mul_mem hP hQ') (mul_mem hP' hQ), mul_mem hQ hQ', mul_ne_zero hQ0 hQ0',
    fun x hx => ?_⟩
  rw [map_mul] at hx
  have h1 := left_ne_zero_of_mul hx
  have h2 := right_ne_zero_of_mul hx
  simp only [Pi.add_apply, hPQ x h1, hPQ' x h2, map_add, map_mul]
  rw [div_add_div _ _ h1 h2]; ring

lemma crf_neg {n m : ℕ} {I : Finset (Fin n)} {f : (Fin n → ℝ) → ℝ}
    (hf : IsContRatForm I m f) : IsContRatForm I m (-f) := by
  obtain ⟨df, cf, hf, P, Q, hP, hQ, hQ0, hPQ⟩ := hf
  exact ⟨fun x y h => by simp [df x y h], cf.neg, fun t x => by simp [hf], -P, Q, neg_mem hP, hQ,
    hQ0, fun x hx => by simp [hPQ x hx, neg_div]⟩

lemma crf_sub {n m : ℕ} {I : Finset (Fin n)} {f g : (Fin n → ℝ) → ℝ}
    (hf : IsContRatForm I m f) (hg : IsContRatForm I m g) : IsContRatForm I m (f - g) :=
  sub_eq_add_neg f g ▸ crf_add hf (crf_neg hg)

lemma crf_mono {n m : ℕ} {I I' : Finset (Fin n)} {f : (Fin n → ℝ) → ℝ} (hII : I ⊆ I')
    (hf : IsContRatForm I m f) : IsContRatForm I' m f := by
  obtain ⟨df, cf, hf, P, Q, hP, hQ, hQ0, hPQ⟩ := hf
  have hs := supported_mono (R := ℝ) (Finset.coe_subset.mpr hII)
  exact ⟨fun x y h => df x y fun i hi => h i (hII hi), cf, hf, P, Q, hs hP, hs hQ, hQ0, hPQ⟩

lemma crf_sum {n m : ℕ} {I : Finset (Fin n)} {ι : Type*} (t : Finset ι)
    (F : ι → (Fin n → ℝ) → ℝ) (h : ∀ i ∈ t, IsContRatForm I m (F i)) :
    IsContRatForm I m (∑ i ∈ t, F i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    exact ⟨fun _ _ _ => rfl, continuous_const, by simp, 0, 1, zero_mem _, one_mem _, one_ne_zero,
      by simp⟩
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact crf_add (h a (by simp)) (ih fun i hi => h i (by simp [hi]))

lemma crf_ratForm {n m k : ℕ} {I J : Finset (Fin n)} {q : MvPolynomial (Fin n) ℝ}
    (hq : q ∈ supported ℝ (↑J : Set (Fin n))) {g : (Fin n → ℝ) → ℝ}
    (hg : IsContRatForm I m g) (hg' : IsContRatForm I m (g + ratForm J q k)) :
    IsContRatForm J m (ratForm J q k) := by
  have e : ratForm J q k = g + ratForm J q k - g := (add_sub_cancel_left _ _).symm
  have hS : sqNorm J ∈ supported ℝ (↑J : Set (Fin n)) :=
    Subalgebra.sum_mem _ fun i hi => pow_mem (X_mem_supported.mpr hi) 2
  have hev : ∀ {r : MvPolynomial (Fin n) ℝ}, r ∈ supported ℝ (↑J : Set (Fin n)) →
      ∀ x y : Fin n → ℝ, (∀ i ∈ J, x i = y i) → eval x r = eval y r := fun hr x y h =>
    eval₂Hom_congr' rfl (fun i hi _ => h i (mem_supported.mp hr hi)) rfl
  refine ⟨fun x y h => by simp only [ratForm, hev hq x y h, hev hS x y h], ?_, fun t x => ?_, ?_⟩
  · rw [e]; exact hg'.2.1.sub hg.2.1
  · have h1 := hg'.2.2.1 t x
    rw [Pi.add_apply, Pi.add_apply] at h1
    linear_combination h1 - hg.2.2.1 t x
  · by_cases hz : sqNorm J ^ k = 0
    · refine ⟨0, 1, zero_mem _, one_mem _, one_ne_zero, fun x _ => ?_⟩
      have : eval x (sqNorm J) ^ k = 0 := by rw [← map_pow, hz, map_zero]
      simp [ratForm, this]
    · exact ⟨q, sqNorm J ^ k, hq, pow_mem hS k, hz, fun x _ => by simp [ratForm]⟩

noncomputable def pad {n : ℕ} (C : Finset (Fin n)) (d : ℕ) (x : Fin n → ℝ) : ℝ :=
  (∑ i ∈ C, x i ^ 2) ^ d

lemma crf_pad {n : ℕ} (C : Finset (Fin n)) (d : ℕ) : IsContRatForm C (2 * d) (pad C d) := by
  refine ⟨fun x y h => ?_, ?_, fun t x => ?_, sqNorm C ^ d, 1,
    pow_mem (Subalgebra.sum_mem _ fun i hi => pow_mem (X_mem_supported.mpr hi) 2) d, one_mem _,
    one_ne_zero, fun x _ => by simp [pad, sqNorm]⟩
  · simp only [pad]
    rw [Finset.sum_congr rfl (fun i hi => by rw [h i hi] : ∀ i ∈ C, x i ^ 2 = y i ^ 2)]
  · unfold pad; fun_prop
  · simp only [pad, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]; ring

-- Lemma 3.4 needs `I1 ∪ I2 = univ`; the uncovered coordinates `C` are padded onto block 1
lemma split {n : ℕ} (hn : 0 < n) (I1 I2 : Finset (Fin n)) (d : ℕ) (hd : 0 < d)
    (f1 f2 : (Fin n → ℝ) → ℝ) (hf1 : IsContRatForm I1 (2 * d) f1)
    (hf2 : IsContRatForm I2 (2 * d) f2)
    (hpos : ∀ x : Fin n → ℝ, (∃ i ∈ I1 ∪ I2, x i ≠ 0) → 0 < f1 x + f2 x) :
    ∃ (k : ℕ) (q : MvPolynomial (Fin n) ℝ),
      q ∈ MvPolynomial.supported ℝ (↑(I1 ∩ I2) : Set (Fin n)) ∧
      q.IsHomogeneous (2 * (d + k)) ∧
      IsContRatForm (I1 ∩ I2) (2 * d) (ratForm (I1 ∩ I2) q k) ∧
      IsContRatForm I1 (2 * d) (f1 - ratForm (I1 ∩ I2) q k) ∧
      IsPDOn I1 (f1 - ratForm (I1 ∩ I2) q k) ∧
      IsContRatForm I2 (2 * d) (f2 + ratForm (I1 ∩ I2) q k) ∧
      IsPDOn I2 (f2 + ratForm (I1 ∩ I2) q k) := by
  set C := (I1 ∪ I2)ᶜ with hC
  have hcover : I1 ∪ C ∪ I2 = Finset.univ := by ext i; simp [hC]; tauto
  have hJ : (I1 ∪ C) ∩ I2 = I1 ∩ I2 := by ext i; simp [hC]; tauto
  have h0 : ∀ {I : Finset (Fin n)} {f : (Fin n → ℝ) → ℝ}, IsContRatForm I (2 * d) f → f 0 = 0 :=
    fun hf => by simpa [hd.ne'] using hf.2.2.1 0 0
  have hpos' : ∀ x : Fin n → ℝ, x ≠ 0 → 0 < (f1 + pad C d) x + f2 x := fun x hx => by
    rw [Pi.add_apply]
    by_cases h : ∃ i ∈ I1 ∪ I2, x i ≠ 0
    · have := hpos x h
      have : 0 ≤ pad C d x := pow_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _) d
      linarith
    · push Not at h
      have e1 : f1 x = 0 := (hf1.1 x 0 fun i hi => h i (Finset.mem_union_left _ hi)).trans (h0 hf1)
      have e2 : f2 x = 0 :=
        (hf2.1 x 0 fun i hi => h i (Finset.mem_union_right _ hi)).trans (h0 hf2)
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
      have hi' : x i ≠ 0 := hi
      have : 0 < pad C d x := pow_pos (Finset.sum_pos' (fun i _ => sq_nonneg _)
        ⟨i, Finset.mem_compl.mpr fun hi'' => hi (h i hi''), by positivity⟩) d
      linarith
  obtain ⟨k, q, hq, hqh, h⟩ := lemma_3_4 hn (I1 ∪ C) I2 hcover d hd (f1 + pad C d) f2
    (crf_add (crf_mono Finset.subset_union_left hf1) (crf_mono Finset.subset_union_right
      (crf_pad C d))) hf2 hpos'
  simp only [hJ] at hq h
  obtain ⟨-, h2, h3, h4⟩ := h
  have hphi := crf_ratForm hq hf2 h3
  refine ⟨k, q, hq, hqh, hphi, crf_sub hf1 (crf_mono Finset.inter_subset_left hphi),
    fun x ⟨i, hi, hxi⟩ => ?_, h3, h4⟩
  -- evaluate at `x` with the coordinates outside `I1` zeroed: the padding vanishes there
  set y : Fin n → ℝ := fun j => if j ∈ I1 then x j else 0 with hy
  have h2y : 0 < f1 y + pad C d y - ratForm (I1 ∩ I2) q k y :=
    h2 y ⟨i, Finset.mem_union_left _ hi, by simpa [hy, hi] using hxi⟩
  have e1 : f1 y = f1 x := hf1.1 _ _ fun j hj => by simp [hy, hj]
  have e2 : ratForm (I1 ∩ I2) q k y = ratForm (I1 ∩ I2) q k x :=
    hphi.1 _ _ fun j hj => by simp [hy, (Finset.mem_inter.mp hj).1]
  have e3 : pad C d y = 0 := by
    have : ∑ j ∈ C, y j ^ 2 = 0 := Finset.sum_eq_zero fun j hj => by
      have : j ∉ I1 := fun h => Finset.mem_compl.mp hj (Finset.mem_union_left _ h)
      simp [hy, this]
    rw [pad, this, zero_pow hd.ne']
  show 0 < f1 x - ratForm (I1 ∩ I2) q k x
  linarith

lemma sum_split {α M : Type*} [Fintype α] [AddCommMonoid M] (g : α → M)
    (P Q R : α → Prop) [DecidablePred P] [DecidablePred Q] [DecidablePred R]
    (h : ∀ a, P a ↔ Q a ∨ R a) (h' : ∀ a, ¬(Q a ∧ R a)) :
    ∑ a ∈ Finset.univ.filter P, g a =
      ∑ a ∈ Finset.univ.filter Q, g a + ∑ a ∈ Finset.univ.filter R, g a := by
  simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  have := h a; have := h' a
  split_ifs <;> simp_all

noncomputable def phiF {n p : ℕ} (I : Fin p → Finset (Fin n)) (k : Fin p → ℕ)
    (q : Fin p → MvPolynomial (Fin n) ℝ) (c : Fin p) : (Fin n → ℝ) → ℝ :=
  if c.val = 0 then 0 else ratForm (Ihat I c) (q c) (k c)

noncomputable def hF {n p : ℕ} (I : Fin p → Finset (Fin n)) (s : Fin p → Fin p)
    (fl : Fin p → (Fin n → ℝ) → ℝ) (k : Fin p → ℕ) (q : Fin p → MvPolynomial (Fin n) ℝ)
    (l : Fin p) : (Fin n → ℝ) → ℝ :=
  fl l + phiF I k q l - ∑ j ∈ Finset.univ.filter (fun j : Fin p => l < j ∧ s j = l), phiF I k q j

noncomputable def GF {n p : ℕ} (I : Fin p → Finset (Fin n)) (s : Fin p → Fin p)
    (fl : Fin p → (Fin n → ℝ) → ℝ) (k : Fin p → ℕ) (q : Fin p → MvPolynomial (Fin n) ℝ)
    (m : ℕ) : (Fin n → ℝ) → ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin p => j.val < m), fl j -
    ∑ c ∈ Finset.univ.filter (fun c : Fin p => m ≤ c.val ∧ (s c).val < m), phiF I k q c

def UF {n p : ℕ} (I : Fin p → Finset (Fin n)) (m : ℕ) : Finset (Fin n) :=
  (Finset.univ.filter (fun j : Fin p => j.val < m)).biUnion I

def Inv {n p : ℕ} (I : Fin p → Finset (Fin n)) (s : Fin p → Fin p)
    (fl : Fin p → (Fin n → ℝ) → ℝ) (d m : ℕ) : Prop :=
  ∃ (k : Fin p → ℕ) (q : Fin p → MvPolynomial (Fin n) ℝ),
    (∀ l : Fin p, m ≤ l.val →
      q l ∈ supported ℝ (↑(Ihat I l) : Set (Fin n)) ∧ (q l).IsHomogeneous (2 * (d + k l)) ∧
      IsContRatForm (Ihat I l) (2 * d) (phiF I k q l) ∧
      IsContRatForm (I l) (2 * d) (hF I s fl k q l) ∧ IsPDOn (I l) (hF I s fl k q l)) ∧
    IsContRatForm (UF I m) (2 * d) (GF I s fl k q m) ∧ IsPDOn (UF I m) (GF I s fl k q m)

lemma inv_step {n p : ℕ} (hn : 0 < n) {I : Fin p → Finset (Fin n)} {s : Fin p → Fin p}
    (hrip : RIP I s) {d : ℕ} (hd : 0 < d) {fl : Fin p → (Fin n → ℝ) → ℝ}
    (hfl : ∀ l, IsContRatForm (I l) (2 * d) (fl l)) {m : ℕ} (hm1 : 1 ≤ m) (hm : m < p)
    (H : Inv I s fl d (m + 1)) : Inv I s fl d m := by
  obtain ⟨k, q, hl, hG, hGpd⟩ := H
  set l : Fin p := ⟨m, hm⟩
  have hlv : l.val = m := rfl
  have hl0 : l.val ≠ 0 := by omega
  have hsl : (s l).val < m := (hrip.2.2.2 l hl0).1
  set B := ∑ j ∈ Finset.univ.filter (fun j : Fin p => j.val < m), fl j -
    ∑ c ∈ Finset.univ.filter (fun c : Fin p => m < c.val ∧ (s c).val < m), phiF I k q c
  set A := fl l - ∑ c ∈ Finset.univ.filter (fun c : Fin p => l < c ∧ s c = l), phiF I k q c
  have hphi : ∀ c : Fin p, m < c.val → IsContRatForm (I (s c)) (2 * d) (phiF I k q c) :=
    fun c hc => crf_mono (hrip.2.2.2 c (by omega)).2 (hl c hc).2.2.1
  have hB : IsContRatForm (UF I m) (2 * d) B := by
    refine crf_sub (crf_sum _ _ fun j hj => crf_mono ?_ (hfl j))
      (crf_sum _ _ fun c hc => crf_mono ?_ (hphi c (Finset.mem_filter.mp hc).2.1))
    · exact Finset.subset_biUnion_of_mem I hj
    · exact Finset.subset_biUnion_of_mem I (by simpa using (Finset.mem_filter.mp hc).2.2)
  have hA : IsContRatForm (I l) (2 * d) A := by
    refine crf_sub (hfl l) (crf_sum _ _ fun c hc => ?_)
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hc).2
    exact h2 ▸ hphi c (by simpa [Fin.lt_def, l] using h1)
  have hU : UF I (m + 1) = UF I m ∪ I l := by
    ext i
    simp only [UF, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union]
    constructor
    · rintro ⟨j, hj, hi⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h
      · exact Or.inl ⟨j, h, hi⟩
      · exact Or.inr (by rwa [show l = j from Fin.ext h.symm])
    · rintro (⟨j, hj, hi⟩ | hi)
      · exact ⟨j, by omega, hi⟩
      · exact ⟨l, by simp [l], hi⟩
  have hGBA : GF I s fl k q (m + 1) = B + A := by
    rw [GF, sum_split _ (fun j : Fin p => j.val < m + 1) (fun j : Fin p => j.val < m)
        (fun j => j = l)
        (fun j => by rw [Fin.ext_iff]; simp [l]; omega)
        (fun j => by rw [Fin.ext_iff]; simp [l]; omega),
      sum_split _ (fun c : Fin p => m + 1 ≤ c.val ∧ (s c).val < m + 1)
        (fun c : Fin p => m < c.val ∧ (s c).val < m) (fun c => l < c ∧ s c = l)
        (fun c => by simp only [Fin.lt_def, Fin.ext_iff, hlv]; omega)
        (fun c => by simp only [Fin.lt_def, Fin.ext_iff, hlv]; omega),
      Finset.filter_eq', if_pos (Finset.mem_univ _), Finset.sum_singleton]
    simp only [B, A]; abel
  have hJ : UF I m ∩ I l = Ihat I l := by
    rw [Finset.inter_comm, Ihat, UF]
    congr 2
  obtain ⟨k', q', hq1, hq2, hq3, hB', hBpd, hA', hApd⟩ := split hn (UF I m) (I l) d hd B A hB hA
    fun x hx => by rw [← Pi.add_apply B, ← hGBA]; exact hGpd x (hU ▸ hx)
  rw [hJ] at hq1 hq3 hB' hBpd hA' hApd
  have hne : ∀ c, c ≠ l → phiF I (Function.update k l k') (Function.update q l q') c =
      phiF I k q c := fun c hc => by simp [phiF, Function.update_of_ne hc]
  have hel : phiF I (Function.update k l k') (Function.update q l q') l =
      ratForm (Ihat I l) q' k' := by simp [phiF, hl0]
  have hsum : ∀ l' : Fin p, l ≤ l' →
      ∑ j ∈ Finset.univ.filter (fun j : Fin p => l' < j ∧ s j = l'),
        phiF I (Function.update k l k') (Function.update q l q') j =
      ∑ j ∈ Finset.univ.filter (fun j : Fin p => l' < j ∧ s j = l'), phiF I k q j :=
    fun l' hl' => Finset.sum_congr rfl fun j hj =>
      hne j (ne_of_gt (lt_of_le_of_lt hl' (Finset.mem_filter.mp hj).2.1))
  refine ⟨Function.update k l k', Function.update q l q', fun l' hl' => ?_, ?_, ?_⟩
  · rcases eq_or_ne l' l with h | h
    · have e : hF I s fl (Function.update k l k') (Function.update q l q') l =
          A + ratForm (Ihat I l) q' k' := by
        rw [hF, hel, hsum l le_rfl]; simp only [A]; abel
      rw [h]
      simp only [Function.update_self, hel, e]
      exact ⟨hq1, hq2, hq3, hA', hApd⟩
    · have hl'' : m + 1 ≤ l'.val := by
        have : l'.val ≠ m := fun e => h (Fin.ext e)
        omega
      have e : hF I s fl (Function.update k l k') (Function.update q l q') l' =
          hF I s fl k q l' := by
        rw [hF, hF, hne l' h, hsum l' (by simp [Fin.le_def, l]; omega)]
      simp only [Function.update_of_ne h, hne l' h, e]
      exact hl l' hl''
  all_goals
    have e : GF I s fl (Function.update k l k') (Function.update q l q') m =
        B - ratForm (Ihat I l) q' k' := by
      rw [GF, sum_split _ (fun c : Fin p => m ≤ c.val ∧ (s c).val < m)
          (fun c : Fin p => m < c.val ∧ (s c).val < m) (fun c => c = l)
          (fun c => by
            rw [Fin.ext_iff]; simp only [l]
            constructor
            · intro h; by_cases e : c.val = m
              · exact Or.inr e
              · exact Or.inl ⟨by omega, h.2⟩
            · rintro (h | h)
              · exact ⟨h.1.le, h.2⟩
              · exact ⟨h.ge, by rw [show c = l from Fin.ext h]; exact hsl⟩)
          (fun c => by rw [Fin.ext_iff]; simp only [l]; omega),
        Finset.filter_eq', if_pos (Finset.mem_univ _), Finset.sum_singleton, hel,
        Finset.sum_congr rfl fun c hc => hne c fun e => by
          have := (Finset.mem_filter.mp hc).2.1; rw [e] at this; simp [l] at this]
      simp only [B]; abel
    rw [e]
  · exact hB'
  · exact hBpd

lemma inv_base {n p : ℕ} {I : Fin p → Finset (Fin n)} {s : Fin p → Fin p}
    (hrip : RIP I s) {d : ℕ} {fl : Fin p → (Fin n → ℝ) → ℝ}
    (hfl : ∀ l, IsContRatForm (I l) (2 * d) (fl l))
    (hpos : ∀ x : Fin n → ℝ, x ≠ 0 → 0 < ∑ l, fl l x) : Inv I s fl d p := by
  refine ⟨0, 0, fun l hl => absurd l.isLt (by omega), ?_⟩
  have hU : UF I p = Finset.univ := by
    rw [UF, Finset.filter_true_of_mem fun j _ => j.isLt]; exact hrip.2.2.1
  have hG : GF I s fl 0 0 p = ∑ j, fl j := by
    rw [GF, Finset.filter_true_of_mem fun j _ => j.isLt,
      Finset.filter_false_of_mem fun c _ h => by have := c.isLt; omega, Finset.sum_empty,
      sub_zero]
  rw [hU, hG]
  refine ⟨crf_sum _ _ fun j _ => crf_mono (Finset.subset_univ _) (hfl j), fun x ⟨i, _, hi⟩ => ?_⟩
  rw [Finset.sum_apply]; exact hpos x fun h => hi (by simp [h])

end SparseReznick.Psatz

theorem solution {n p : ℕ} (I : Fin p → Finset (Fin n))
    (s : Fin p → Fin p) (hrip : RIP I s)
    (d : ℕ) (hd : 0 < d) (fl : Fin p → (Fin n → ℝ) → ℝ)
    (hfl : ∀ l, IsContRatForm (I l) (2 * d) (fl l))
    (hpos : ∀ x : Fin n → ℝ, x ≠ 0 → 0 < ∑ l, fl l x) :
    ∃ (k : Fin p → ℕ) (q : Fin p → MvPolynomial (Fin n) ℝ),
      (∀ l, l.val ≠ 0 →
        q l ∈ MvPolynomial.supported ℝ (↑(Ihat I l) : Set (Fin n)) ∧
        (q l).IsHomogeneous (2 * (d + k l))) ∧
      let phi : Fin p → (Fin n → ℝ) → ℝ :=
        fun l => if l.val = 0 then 0 else ratForm (Ihat I l) (q l) (k l)
      let h : Fin p → (Fin n → ℝ) → ℝ :=
        fun l => fl l + phi l -
          ∑ j ∈ Finset.univ.filter (fun j : Fin p => l < j ∧ s j = l), phi j
      (∀ l, IsContRatForm (I l) (2 * d) (h l) ∧ IsPDOn (I l) (h l)) ∧
        ∀ x, (∑ l, fl l x) = ∑ l, h l x := by
  have htel : ∀ k q, ∑ l, hF I s fl k q l = ∑ l, fl l := by
    intro k q
    have : ∑ l : Fin p, ∑ j ∈ Finset.univ.filter (fun j : Fin p => l < j ∧ s j = l),
        phiF I k q j = ∑ j, phiF I k q j := by
      simp only [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j.val = 0
      · have : phiF I k q j = 0 := by simp [phiF, hj]
        simp [this]
      · rw [Finset.sum_eq_single (s j) (fun b _ hb => if_neg fun h => hb h.2.symm) (by simp)]
        exact if_pos ⟨(hrip.2.2.2 j hj).1, rfl⟩
    simp only [hF, Finset.sum_sub_distrib, Finset.sum_add_distrib, this, add_sub_cancel_right]
  suffices H : ∃ (k : Fin p → ℕ) (q : Fin p → MvPolynomial (Fin n) ℝ),
      (∀ l : Fin p, l.val ≠ 0 → q l ∈ supported ℝ (↑(Ihat I l) : Set (Fin n)) ∧
        (q l).IsHomogeneous (2 * (d + k l))) ∧
      ∀ l, IsContRatForm (I l) (2 * d) (hF I s fl k q l) ∧ IsPDOn (I l) (hF I s fl k q l) by
    obtain ⟨k, q, h1, h2⟩ := H
    refine ⟨k, q, h1, h2, fun x => ?_⟩
    have := congrFun (htel k q) x
    simp only [Finset.sum_apply] at this
    exact this.symm
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨0, 0, fun l _ => ⟨zero_mem _, isHomogeneous_zero _ _ _⟩, fun l => ?_⟩
    have hz : ∀ J : Finset (Fin 0), ratForm J 0 0 = 0 := fun J => by funext x; simp [ratForm]
    have : hF I s fl 0 0 l = fl l := by simp [hF, phiF, hz]
    rw [this]; exact ⟨hfl l, fun x ⟨i, _⟩ => i.elim0⟩
  have hp := hrip.1
  have hinv : ∀ t, t < p → Inv I s fl d (p - t) := by
    intro t
    induction t with
    | zero => intro _; exact inv_base hrip hfl hpos
    | succ t ih =>
      intro ht
      refine inv_step hn hrip hd hfl (m := p - (t + 1)) (by omega) (by omega) ?_
      rw [show p - (t + 1) + 1 = p - t by omega]; exact ih (by omega)
  obtain ⟨k, q, hl, hG, hGpd⟩ := hinv (p - 1) (by omega)
  rw [show p - (p - 1) = 1 by omega] at hl hG hGpd
  refine ⟨k, q, fun l hl0 => ⟨(hl l (by omega)).1, (hl l (by omega)).2.1⟩, fun l => ?_⟩
  by_cases hl0 : l.val = 0
  · have f1 : Finset.univ.filter (fun j : Fin p => j.val < 1) = {l} := by
      ext j; simp [Fin.ext_iff, hl0]
    have f2 : Finset.univ.filter (fun c : Fin p => 1 ≤ c.val ∧ (s c).val < 1) =
        Finset.univ.filter (fun c => l < c ∧ s c = l) :=
      Finset.filter_congr fun c _ => by simp only [Fin.lt_def, Fin.ext_iff, hl0]; omega
    have e1 : hF I s fl k q l = GF I s fl k q 1 := by
      rw [hF, GF, f1, f2, Finset.sum_singleton, show phiF I k q l = 0 by simp [phiF, hl0],
        add_zero]
    have e2 : UF I 1 = I l := by rw [UF, f1, Finset.singleton_biUnion]
    rw [e1, ← e2]; exact ⟨hG, hGpd⟩
  · exact (hl l (by omega)).2.2.2
