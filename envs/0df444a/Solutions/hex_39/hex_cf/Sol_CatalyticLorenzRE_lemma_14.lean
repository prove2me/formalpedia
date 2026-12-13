-- Prove2me | solution 1 for CatalyticLorenzRE.lemma_14
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T19:04:06.754468+00:00
-- url     : https://prove2.me/submissions/a315aac4-e272-4797-b6e9-62dde541e719

import Mathlib
import Definitions.hex_d2.hex_be.Def_CatalyticLorenzRE_Pairs
import Definitions.hex_2a.hex_0a.Def_CatalyticLorenzRE_Functionals

set_option autoImplicit false

open Matrix
open scoped ComplexOrder

namespace CatalyticLorenzRE
namespace L14

noncomputable def Gs {n : ℕ} (p q : Fin n → ℝ) (t : ℝ) : ℝ := ∑ i, max (t * p i) ((1 - t) * q i)

lemma trace_re (n : ℕ) (Λ : Matrix (Fin n) (Fin n) ℂ) (p : Fin n → ℝ) :
    (Λ * diagonal (fun i => (p i : ℂ))).trace.re = ∑ i, (Λ i i).re * p i := by
  simp [Matrix.trace, Matrix.mul_apply, Matrix.diagonal_apply, Complex.re_sum]

lemma comp_eq {n : ℕ} (P : Fin n → Prop) [DecidablePred P] :
    (1 : Matrix (Fin n) (Fin n) ℂ) - diagonal (fun i => ((if P i then 1 else 0 : ℝ) : ℂ)) =
      diagonal (fun i => ((if P i then 0 else 1 : ℝ) : ℂ)) := by
  ext i j
  by_cases h : i = j
  · subst h; by_cases hp : P i <;> simp [hp]
  · simp [h, Matrix.one_apply, Matrix.diagonal_apply]

lemma pguess_diag (n : ℕ) (p q : Fin n → ℝ) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (CPair.toPair ⟨n, p, q⟩).pguess t = Gs p q t := by
  unfold Pair.pguess
  show sSup {v : ℝ | ∃ Λ : Matrix (Fin n) (Fin n) ℂ, Pair.IsEffect Λ ∧
    v = t * (Λ * diagonal (fun i => (p i : ℂ))).trace.re +
      (1 - t) * ((1 - Λ) * diagonal (fun i => (q i : ℂ))).trace.re} = _
  apply IsGreatest.csSup_eq
  constructor
  · refine ⟨diagonal (fun i => ((if (1 - t) * q i ≤ t * p i then 1 else 0 : ℝ) : ℂ)), ⟨?_, ?_⟩, ?_⟩
    · rw [Matrix.posSemidef_diagonal_iff]
      intro i
      by_cases h : (1 - t) * q i ≤ t * p i <;> simp [h]
    · have : (1 : Matrix (Fin n) (Fin n) ℂ) - diagonal (fun i => ((if (1 - t) * q i ≤ t * p i then 1 else 0 : ℝ) : ℂ)) = diagonal (fun i => ((if (1 - t) * q i ≤ t * p i then 0 else 1 : ℝ) : ℂ)) := comp_eq (fun i => (1 - t) * q i ≤ t * p i)
      rw [this, Matrix.posSemidef_diagonal_iff]
      intro i
      by_cases h : (1 - t) * q i ≤ t * p i <;> simp [h]
    · have e1 : (1 : Matrix (Fin n) (Fin n) ℂ) - diagonal (fun i => ((if (1 - t) * q i ≤ t * p i then 1 else 0 : ℝ) : ℂ)) = diagonal (fun i => ((if (1 - t) * q i ≤ t * p i then 0 else 1 : ℝ) : ℂ)) := comp_eq (fun i => (1 - t) * q i ≤ t * p i)
      rw [e1, trace_re, trace_re, Gs, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine (Finset.sum_congr rfl (fun i _ => ?_)).symm
      by_cases h : (1 - t) * q i ≤ t * p i
      · simp [h, max_eq_left h]
      · push Not at h
        simp [not_le.2 h, max_eq_right h.le]
  · rintro v ⟨Λ, ⟨hP, hP1⟩, rfl⟩
    have h1 : (1 - Λ) * diagonal (fun i => (q i : ℂ)) = (1 - Λ) * diagonal (fun i => (q i : ℂ)) := rfl
    rw [trace_re, trace_re, Gs, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun i _ => ?_)
    have a0 : 0 ≤ Λ i i := hP.diag_nonneg
    have a1 : 0 ≤ (1 - Λ) i i := hP1.diag_nonneg
    have b0 : 0 ≤ (Λ i i).re := (Complex.nonneg_iff.1 a0).1
    have b1 : 0 ≤ ((1 - Λ) i i).re := (Complex.nonneg_iff.1 a1).1
    have b2 : ((1 - Λ) i i).re = 1 - (Λ i i).re := by simp
    rw [b2] at b1 ⊢
    set l := (Λ i i).re
    have m1 := le_max_left (t * p i) ((1 - t) * q i)
    have m2 := le_max_right (t * p i) ((1 - t) * q i)
    nlinarith [mul_le_mul_of_nonneg_left m1 b0, mul_le_mul_of_nonneg_left m2 b1]

lemma lor_of_G {X Y : CPair} (h : ∀ t ∈ Set.Icc (0:ℝ) 1, Gs Y.p Y.q t ≤ Gs X.p X.q t) :
    LorenzGE X.toPair Y.toPair := by
  intro t ht
  have h1 : X.toPair.pguess t = Gs X.p X.q t := pguess_diag X.n X.p X.q t ht
  have h2 : Y.toPair.pguess t = Gs Y.p Y.q t := pguess_diag Y.n Y.p Y.q t ht
  rw [h1, h2]; exact h t ht

lemma D_eq {D : CPair → ℝ} (hmono : ClassLorenzMono D) {X Y : CPair} (hX : X.IsFin) (hY : Y.IsFin)
    (h : ∀ t ∈ Set.Icc (0:ℝ) 1, Gs X.p X.q t = Gs Y.p Y.q t) : D X = D Y :=
  le_antisymm (hmono Y X hY hX (lor_of_G (fun t ht => (h t ht).le)))
    (hmono X Y hX hY (lor_of_G (fun t ht => (h t ht).ge)))

lemma G_unif (k : ℕ) (hk : 1 ≤ k) (t : ℝ) : Gs (unif k) (unif k) t = max t (1 - t) := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have e : ∀ i : Fin k, max (t * unif k i) ((1 - t) * unif k i) = max t (1 - t) * (1 / k) := by
    intro i
    unfold unif
    rw [max_mul_of_nonneg _ _ (by positivity)]
  unfold Gs
  rw [Finset.sum_congr rfl (fun i _ => e i)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

lemma G_one (t : ℝ) : Gs CPair.one.p CPair.one.q t = max t (1 - t) := by
  show ∑ i : Fin 1, max (t * 1) ((1 - t) * 1) = _
  simp

lemma G_app (k m : ℕ) (hk : 1 ≤ k) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    Gs (Fin.append (unif k) (fun _ : Fin m => (0:ℝ))) (unif (k + m)) t =
      max t ((1 - t) * (k / (k + m : ℝ))) + (1 - t) * (m / (k + m : ℝ)) := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hm : (0:ℝ) ≤ m := by positivity
  have hkm : (0:ℝ) < (k:ℝ) + m := by linarith
  have h1t : 0 ≤ 1 - t := by linarith [ht.2]
  unfold Gs
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  have e1 : ∀ i : Fin k, max (t * unif k i) ((1 - t) * unif (k + m) (Fin.castAdd m i)) =
      max t ((1 - t) * (k / (k + m : ℝ))) * (1 / k) := by
    intro i
    unfold unif
    rw [max_mul_of_nonneg _ _ (by positivity)]
    push_cast
    congr 1 <;> field_simp
  have e2 : ∀ i : Fin m, max (t * (0:ℝ)) ((1 - t) * unif (k + m) (Fin.natAdd k i)) =
      (1 - t) * (1 / (k + m : ℝ)) := by
    intro i
    unfold unif
    push_cast
    rw [mul_zero]
    exact max_eq_right (by positivity)
  rw [Finset.sum_congr rfl (fun i _ => e1 i), Finset.sum_congr rfl (fun i _ => e2 i)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

lemma G_bin (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    Gs (CPair.binary s).p (CPair.binary s).q t = max t ((1 - t) * s) + (1 - t) * (1 - s) := by
  have h1 : 0 ≤ (1 - t) * (1 - s) := mul_nonneg (by linarith [ht.2]) (by linarith [hs.2])
  show ∑ i : Fin 2, max (t * ![(1:ℝ), 0] i) ((1 - t) * ![s, 1 - s] i) = _
  simp [Fin.sum_univ_two, max_eq_right h1]

lemma isFin_unif (k : ℕ) (hk : 1 ≤ k) : (⟨k, unif k, unif k⟩ : CPair).IsFin := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hs : ∑ _i : Fin k, unif k _i = 1 := by
    simp [unif]; field_simp
  have hp : IsProb (unif k) := ⟨fun i => by unfold unif; positivity, hs⟩
  exact ⟨hp, hp, fun i h => by simp [unif] at h; exact absurd h (by omega)⟩

lemma isFin_app (k m : ℕ) (hk : 1 ≤ k) :
    (⟨k + m, Fin.append (unif k) (fun _ : Fin m => (0:ℝ)), unif (k + m)⟩ : CPair).IsFin := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hkm : (0:ℝ) < ((k + m : ℕ) : ℝ) := by positivity
  have hq : IsProb (unif (k + m)) := by
    refine ⟨fun i => by unfold unif; positivity, ?_⟩
    simp [unif]; field_simp
  refine ⟨⟨fun i => ?_, ?_⟩, hq, fun i h => ?_⟩
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp [unif]
    · simp
  · rw [Fin.sum_univ_add]
    simp [unif]; field_simp
  · simp [unif] at h; exact absurd h (by push_cast at hkm; exact hkm.ne')

lemma isFin_bin (t : ℝ) (h0 : 0 < t) (h1 : t ≤ 1) : (CPair.binary t).IsFin := by
  refine ⟨⟨fun i => ?_, ?_⟩, ⟨fun i => ?_, ?_⟩, fun i hi => ?_⟩
  · fin_cases i <;> simp [CPair.binary]
  · show ∑ i : Fin 2, ![(1:ℝ), 0] i = 1
    simp [Fin.sum_univ_two]
  · fin_cases i <;> simp [CPair.binary] <;> linarith
  · show ∑ i : Fin 2, ![t, 1 - t] i = 1
    simp [Fin.sum_univ_two]
  · fin_cases i <;> simp [CPair.binary] at hi ⊢
    exact absurd hi h0.ne'

lemma isFin_one : CPair.one.IsFin := by
  refine ⟨⟨fun i => ?_, ?_⟩, ⟨fun i => ?_, ?_⟩, fun i hi => ?_⟩
  · simp [CPair.one]
  · show ∑ i : Fin 1, (1:ℝ) = 1
    simp
  · simp [CPair.one]
  · show ∑ i : Fin 1, (1:ℝ) = 1
    simp
  · simp [CPair.one] at hi ⊢

lemma key_unif {D : CPair → ℝ} (hmono : ClassLorenzMono D) (hnorm : D CPair.one = 0)
    (k : ℕ) (hk : 1 ≤ k) : D ⟨k, unif k, unif k⟩ = 0 := by
  rw [← hnorm]
  exact D_eq hmono (isFin_unif k hk) isFin_one (fun t _ => by
    rw [G_unif k hk, G_one])

lemma key_app {D : CPair → ℝ} (hmono : ClassLorenzMono D) (k m : ℕ) (hk : 1 ≤ k) :
    D ⟨k + m, Fin.append (unif k) (fun _ : Fin m => (0:ℝ)), unif (k + m)⟩ =
      D (CPair.binary (k / ((k + m : ℕ) : ℝ))) := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hkm : (0:ℝ) < ((k + m : ℕ) : ℝ) := by positivity
  have hs0 : 0 < (k:ℝ) / ((k + m : ℕ) : ℝ) := by positivity
  have hs1 : (k:ℝ) / ((k + m : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one hkm]; push_cast; linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]
  refine D_eq hmono (isFin_app k m hk) (isFin_bin _ hs0 hs1) (fun t ht => ?_)
  show Gs (Fin.append (unif k) (fun _ : Fin m => (0:ℝ))) (unif (k + m)) t = _
  rw [G_app k m hk t ht, G_bin _ ⟨hs0.le, hs1⟩ t ht]
  push_cast
  have : (1:ℝ) - k / (k + m) = m / (k + m) := by field_simp; ring
  rw [this]

lemma bin_mono {D : CPair → ℝ} (hmono : ClassLorenzMono D) (t s : ℝ) (h0 : 0 < t) (hts : t ≤ s)
    (hs : s ≤ 1) : D (CPair.binary s) ≤ D (CPair.binary t) := by
  refine hmono _ _ (isFin_bin t h0 (hts.trans hs)) (isFin_bin s (h0.trans_le hts) hs) ?_
  refine lor_of_G (fun u hu => ?_)
  rw [G_bin s ⟨(h0.trans_le hts).le, hs⟩ u hu, G_bin t ⟨h0.le, hts.trans hs⟩ u hu]
  have h1u : 0 ≤ 1 - u := by linarith [hu.2]
  have : (1 - u) * t ≤ (1 - u) * s := mul_le_mul_of_nonneg_left hts h1u
  have h2 : max u ((1 - u) * s) - (1 - u) * s ≤ max u ((1 - u) * t) - (1 - u) * t := by
    rcases le_total u ((1 - u) * s) with h | h
    · rw [max_eq_right h]
      rcases le_total u ((1 - u) * t) with h' | h'
      · rw [max_eq_right h']; linarith
      · rw [max_eq_left h']; linarith
    · rw [max_eq_left h]
      have : u ≤ max u ((1 - u) * t) := le_max_left _ _
      have : (1 - u) * t ≤ max u ((1 - u) * t) := le_max_right _ _
      linarith [le_max_left u ((1 - u) * t)]
  nlinarith

lemma ent_rel {D : CPair → ℝ} (hmono : ClassLorenzMono D) (hnorm : D CPair.one = 0) (k m : ℕ)
    (hk : 1 ≤ k) :
    assocEntropy D (k + m) (Fin.append (unif k) (fun _ : Fin m => (0:ℝ))) =
        Real.logb 2 ((k + m : ℕ) : ℝ) - D (CPair.binary (k / ((k + m : ℕ) : ℝ))) ∧
      assocEntropy D k (unif k) = Real.logb 2 k := by
  constructor
  · unfold assocEntropy
    rw [← key_app hmono k m hk]
  · unfold assocEntropy
    rw [key_unif hmono hnorm k hk]; ring

lemma rat_form {D : CPair → ℝ} (hmono : ClassLorenzMono D) (hnorm : D CPair.one = 0) (k m : ℕ)
    (hk : 1 ≤ k) :
    (assocEntropy D (k + m) (Fin.append (unif k) (fun _ : Fin m => (0:ℝ))) =
      assocEntropy D k (unif k)) ↔
    D (CPair.binary (k / ((k + m : ℕ) : ℝ))) = -Real.logb 2 (k / ((k + m : ℕ) : ℝ)) := by
  obtain ⟨h1, h2⟩ := ent_rel hmono hnorm k m hk
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hkm : (0:ℝ) < ((k + m : ℕ) : ℝ) := by positivity
  rw [h1, h2, Real.logb_div hk'.ne' hkm.ne']
  constructor <;> intro h <;> linarith

lemma squeeze (f : ℝ → ℝ) (hf : ∀ t s, 0 < t → t ≤ s → s ≤ 1 → f s ≤ f t) (N : ℕ → ℕ)
    (hN : ∀ n, n < N n)
    (h : ∀ n k : ℕ, 1 ≤ k → k ≤ N n → f (k / (N n : ℝ)) = -Real.logb 2 (k / (N n : ℝ))) :
    ∀ t : ℝ, 0 < t → t ≤ 1 → f t = -Real.logb 2 t := by
  intro t ht0 ht1
  have hc : ContinuousAt (fun x : ℝ => -Real.logb 2 x) t := by
    have : ContinuousAt (fun x : ℝ => Real.logb 2 x) t := by
      unfold Real.logb
      exact (Real.continuousAt_log ht0.ne').div_const _
    exact this.neg
  have key : ∀ ε : ℝ, 0 < ε → f t - ε ≤ -Real.logb 2 t ∧ -Real.logb 2 t - ε ≤ f t := by
    intro ε hε
    obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousAt_iff.1 hc ε hε
    set d := min δ t with hd
    have hd0 : 0 < d := lt_min hδ ht0
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / d)
    set M := N n with hM
    have hMn : (n : ℝ) < M := by exact_mod_cast hN n
    have hM1 : 1 / d < M := hn.trans hMn
    have hM0 : (0:ℝ) < M := (one_div_pos.2 hd0).trans hM1
    have hinv : 1 / (M:ℝ) < d := by
      rw [div_lt_iff₀ hM0]; rw [div_lt_iff₀ hd0] at hM1; linarith
    have htM : 1 < t * M := by
      have : 1 < d * M := by rw [div_lt_iff₀ hd0] at hM1; linarith
      nlinarith [min_le_right δ t, hM0]
    have hinvδ : 1 / (M:ℝ) < δ := hinv.trans_le (min_le_left _ _)
    constructor
    · set k := ⌊t * M⌋₊ with hk
      have hk1 : (t * M) - 1 < k := by
        have := Nat.lt_floor_add_one (t * M); linarith
      have hk2 : (k : ℝ) ≤ t * M := Nat.floor_le (by positivity)
      have hkpos : 1 ≤ k := by
        have : (0:ℝ) < k := by linarith
        exact_mod_cast this
      have hkM : k ≤ M := by
        have : (k : ℝ) ≤ M := by nlinarith
        exact_mod_cast this
      have ha := h n k hkpos hkM
      have hapos : 0 < (k:ℝ) / M := by
        have : (0:ℝ) < k := by exact_mod_cast hkpos
        positivity
      have hale : (k:ℝ) / M ≤ t := by rw [div_le_iff₀ hM0]; linarith
      have hlow : t - 1 / (M:ℝ) < (k:ℝ) / M := by
        have h1 : (t * M - 1) / M < (k:ℝ) / M := div_lt_div_of_pos_right hk1 hM0
        have h2 : (t * M - 1) / M = t - 1 / M := by field_simp
        linarith
      have hg := hδ' (x := (k:ℝ) / M) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
      rw [Real.dist_eq] at hg
      have h3 := hf ((k:ℝ) / M) t hapos hale ht1
      rw [ha] at h3
      have := (abs_lt.1 hg).2
      linarith
    · set k := ⌈t * M⌉₊ with hk
      have hk1 : t * M ≤ k := Nat.le_ceil _
      have hk2 : (k : ℝ) < t * M + 1 := Nat.ceil_lt_add_one (by positivity)
      have hkpos : 1 ≤ k := Nat.ceil_pos.2 (by positivity)
      have hkM : k ≤ M := Nat.ceil_le.2 (by nlinarith)
      have ha := h n k hkpos hkM
      have hbge : t ≤ (k:ℝ) / M := by rw [le_div_iff₀ hM0]; linarith
      have hble : (k:ℝ) / M ≤ 1 := by
        rw [div_le_one hM0]; exact_mod_cast hkM
      have hup : (k:ℝ) / M < t + 1 / M := by
        have h1 : (k:ℝ) / M < (t * M + 1) / M := div_lt_div_of_pos_right hk2 hM0
        have h2 : (t * M + 1) / M = t + 1 / M := by field_simp
        linarith
      have hg := hδ' (x := (k:ℝ) / M) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
      rw [Real.dist_eq] at hg
      have h3 := hf t ((k:ℝ) / M) ht0 hbge hble
      rw [ha] at h3
      have := (abs_lt.1 hg).1
      linarith
  refine le_antisymm ?_ ?_
  · exact le_of_forall_pos_le_add fun ε hε => by linarith [(key ε hε).1]
  · exact le_of_forall_pos_le_add fun ε hε => by linarith [(key ε hε).2]

theorem main (D : CPair → ℝ) (hmono : ClassLorenzMono D) (hnorm : D CPair.one = 0) :
    (ExpansibleUnif D ↔ ∀ t : ℝ, 0 < t → t ≤ 1 → D (CPair.binary t) = -Real.logb 2 t) ∧
    ((∀ n k : ℕ, 1 ≤ k → k ≤ 2 ^ n →
        assocEntropy D (k + (2 ^ n - k))
            (Fin.append (unif k) (fun _ : Fin (2 ^ n - k) => (0 : ℝ))) =
          assocEntropy D k (unif k)) →
      ∀ t : ℝ, 0 < t → t ≤ 1 → D (CPair.binary t) = -Real.logb 2 t) := by
  have hf : ∀ t s : ℝ, 0 < t → t ≤ s → s ≤ 1 → D (CPair.binary s) ≤ D (CPair.binary t) :=
    fun t s h0 hts hs => bin_mono hmono t s h0 hts hs
  have hrat : ∀ N : ℕ → ℕ, ∀ n k m : ℕ, 1 ≤ k → k + m = N n →
      (assocEntropy D (k + m) (Fin.append (unif k) (fun _ : Fin m => (0:ℝ))) =
        assocEntropy D k (unif k)) →
      D (CPair.binary (k / (N n : ℝ))) = -Real.logb 2 (k / (N n : ℝ)) := by
    intro N n k m hk hkm he
    have := (rat_form hmono hnorm k m hk).1 he
    rw [hkm] at this
    exact this
  refine ⟨⟨fun hE => ?_, fun hall k m hk => ?_⟩, fun H => ?_⟩
  · refine squeeze (fun t => D (CPair.binary t)) hf (fun n => n + 1) (fun n => Nat.lt_succ_self n) ?_
    intro n k hk hkn
    obtain ⟨m, hm⟩ : ∃ m, k + m = n + 1 := ⟨n + 1 - k, by omega⟩
    exact hrat (fun n => n + 1) n k m hk hm (hE k m hk)
  · have hk' : (0:ℝ) < k := by exact_mod_cast hk
    have hkm : (0:ℝ) < ((k + m : ℕ) : ℝ) := by
      have : 0 < k + m := by omega
      exact_mod_cast this
    have h1 : 0 < (k:ℝ) / ((k + m : ℕ) : ℝ) := by positivity
    have h2 : (k:ℝ) / ((k + m : ℕ) : ℝ) ≤ 1 := by
      rw [div_le_one hkm]; push_cast; linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]
    exact (rat_form hmono hnorm k m hk).2 (hall _ h1 h2)
  · refine squeeze (fun t => D (CPair.binary t)) hf (fun n => 2 ^ n) (fun n => Nat.lt_two_pow_self) ?_
    intro n k hk hkn
    exact hrat (fun n => 2 ^ n) n k (2 ^ n - k) hk (by omega) (H n k hk hkn)

end L14

theorem lemma14_main (D : CPair → ℝ) (hmono : ClassLorenzMono D) (hnorm : D CPair.one = 0) :
    (ExpansibleUnif D ↔ ∀ t : ℝ, 0 < t → t ≤ 1 → D (CPair.binary t) = -Real.logb 2 t) ∧
    ((∀ n k : ℕ, 1 ≤ k → k ≤ 2 ^ n →
        assocEntropy D (k + (2 ^ n - k))
            (Fin.append (unif k) (fun _ : Fin (2 ^ n - k) => (0 : ℝ))) =
          assocEntropy D k (unif k)) →
      ∀ t : ℝ, 0 < t → t ≤ 1 → D (CPair.binary t) = -Real.logb 2 t) :=
  L14.main D hmono hnorm

end CatalyticLorenzRE

theorem solution (D : CatalyticLorenzRE.CPair → ℝ) (hmono : CatalyticLorenzRE.ClassLorenzMono D)
    (hnorm : D CatalyticLorenzRE.CPair.one = 0) :
    (CatalyticLorenzRE.ExpansibleUnif D ↔ ∀ t : ℝ, 0 < t → t ≤ 1 →
        D (CatalyticLorenzRE.CPair.binary t) = -Real.logb 2 t) ∧
    ((∀ n k : ℕ, 1 ≤ k → k ≤ 2 ^ n →
        CatalyticLorenzRE.assocEntropy D (k + (2 ^ n - k))
            (Fin.append (CatalyticLorenzRE.unif k) (fun _ : Fin (2 ^ n - k) => (0 : ℝ))) =
          CatalyticLorenzRE.assocEntropy D k (CatalyticLorenzRE.unif k)) →
      ∀ t : ℝ, 0 < t → t ≤ 1 → D (CatalyticLorenzRE.CPair.binary t) = -Real.logb 2 t) :=
  CatalyticLorenzRE.lemma14_main D hmono hnorm
