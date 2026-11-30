-- Prove2me | solution 1 for ParityBarrier563.Trilinear.lemma_4_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:52:26.037158+00:00
-- url     : https://prove2.me/submissions/734cbe99-a646-427e-a7c1-f476c166cf45

import Mathlib
import Definitions.hex_2d.hex_73.Def_ParityBarrier563_Trilinear_Correlation

set_option autoImplicit false

open Classical

namespace ParityBarrier563.Trilinear.L41Aux
open ParityBarrier563.Trilinear

variable {V : Type} [Fintype V] [DecidableEq V]

lemma card_eq_width_of_termSat (π : LitSet V) (x : V → Bool) (h : TermSat π x) :
    π.card = width π := by
  unfold width
  symm
  apply Finset.card_image_of_injOn
  intro l1 h1 l2 h2 he
  have e1 := h l1 (Finset.mem_coe.mp h1)
  have e2 := h l2 (Finset.mem_coe.mp h2)
  exact Prod.ext he (by rw [← e1, ← e2, he])

lemma card_small_litsets (b : ℕ) :
    ((Finset.univ : Finset (LitSet V)).filter (fun π => π.card ≤ b)).card
      ≤ (2 * Fintype.card V + 1) ^ b := by
  have hsub : (Finset.univ : Finset (LitSet V)).filter (fun π => π.card ≤ b) ⊆
      (Finset.univ : Finset (Fin b → Option (Literal V))).image
        (fun f => Finset.eraseNone (Finset.univ.image f)) := by
    intro π hπ
    rw [Finset.mem_filter] at hπ
    rw [Finset.mem_image]
    refine ⟨fun i => π.toList[i.val]?, Finset.mem_univ _, ?_⟩
    ext x
    rw [Finset.mem_eraseNone, Finset.mem_image]
    constructor
    · rintro ⟨i, -, hi⟩
      exact Finset.mem_toList.mp (List.mem_of_getElem? hi)
    · intro hx
      obtain ⟨n, hn, hnx⟩ := List.mem_iff_getElem.mp (Finset.mem_toList.mpr hx)
      have hlen : π.toList.length ≤ b := by rw [Finset.length_toList]; exact hπ.2
      refine ⟨⟨n, by omega⟩, Finset.mem_univ _, ?_⟩
      simp [List.getElem?_eq_getElem hn, hnx]
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_image_le
    _ = _ := by
      simp [Finset.card_univ, Fintype.card_option, Fintype.card_prod, Fintype.card_bool]
      ring

lemma avg_ind_mul_term (H : BoolFn V) (π : LitSet V) :
    avg (fun x => ind H x * ind (termFn π) x) =
      ((Finset.univ.filter (fun x => H x = true ∧ TermSat π x)).card : ℝ) /
        (Fintype.card (V → Bool) : ℝ) := by
  unfold avg
  congr 1
  rw [Finset.natCast_card_filter]
  apply Finset.sum_congr rfl
  intro x _
  unfold ind termFn
  by_cases h1 : H x = true <;> by_cases h2 : TermSat π x <;> simp [h1, h2]

lemma avg_ind (H : BoolFn V) :
    avg (ind H) = ((Finset.univ.filter (fun x => H x = true)).card : ℝ) /
        (Fintype.card (V → Bool) : ℝ) := by
  unfold avg
  congr 1
  rw [Finset.natCast_card_filter]
  apply Finset.sum_congr rfl
  intro x _
  unfold ind
  rfl

lemma exists_hitting (b ℓ : ℕ) (τ : ℝ) (H : BoolFn V) (hτ1 : τ ≤ 1)
    (hsat : ∃ x, H x = true)
    (hτ : ∀ π : LitSet V, width π ≤ b →
          avg (fun x => ind H x * ind (termFn π) x) = 0 ∨
            τ * avg (ind H) ≤ avg (fun x => ind H x * ind (termFn π) x))
    (hnum : (((2 * Fintype.card V + 1) ^ b : ℕ) : ℝ) * (1 - τ) ^ ℓ < 1) :
    ∃ t : Fin ℓ → V → Bool, (∀ i, H (t i) = true) ∧
      ∀ π : LitSet V, width π ≤ b → (∃ x, H x = true ∧ TermSat π x) →
        ∃ i, TermSat π (t i) := by
  set Sat := Finset.univ.filter (fun x : V → Bool => H x = true) with hSat
  set N := Sat.card with hNdef
  have hD : (0 : ℝ) < (Fintype.card (V → Bool) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hN : 1 ≤ N := by
    obtain ⟨x, hx⟩ := hsat
    exact Finset.card_pos.mpr ⟨x, by simp [Sat, hx]⟩
  set R := (Finset.univ : Finset (LitSet V)).filter
    (fun π => width π ≤ b ∧ ∃ x, H x = true ∧ TermSat π x) with hRdef
  have hR : R.card ≤ (2 * Fintype.card V + 1) ^ b := by
    refine le_trans (Finset.card_le_card ?_) (card_small_litsets b)
    intro π hπ
    simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
    obtain ⟨hw, x, -, hx⟩ := hπ
    rw [card_eq_width_of_termSat π x hx]; exact hw
  set bad : LitSet V → Finset (Fin ℓ → V → Bool) := fun π =>
    Fintype.piFinset (fun _ => Sat.filter (fun x => ¬ TermSat π x)) with hbaddef
  have hbad : ∀ π ∈ R, ((bad π).card : ℝ) ≤ ((1 - τ) * N) ^ ℓ := by
    intro π hπ
    simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hπ
    obtain ⟨hw, x, hHx, hx⟩ := hπ
    have hcard : (bad π).card = (Sat.filter (fun x => ¬ TermSat π x)).card ^ ℓ := by
      simp [bad, Fintype.card_piFinset]
    have hsplit := Finset.card_filter_add_card_filter_not (s := Sat)
      (fun x => TermSat π x)
    have hpos : Sat.filter (fun x => TermSat π x) =
        Finset.univ.filter (fun x => H x = true ∧ TermSat π x) := by
      rw [hSat, Finset.filter_filter]
    have havgπ := avg_ind_mul_term H π
    have havgH := avg_ind H
    have hne : (Finset.univ.filter (fun x => H x = true ∧ TermSat π x)).card ≠ 0 := by
      apply Finset.card_ne_zero.mpr
      exact ⟨x, by simp [hHx, hx]⟩
    rcases hτ π hw with h0 | h1
    · exfalso
      rw [havgπ, div_eq_zero_iff] at h0
      rcases h0 with h0 | h0
      · exact hne (by exact_mod_cast h0)
      · exact (ne_of_gt hD) h0
    · rw [havgπ, havgH, ← hSat, ← hpos] at h1
      have h2 : τ * (N : ℝ) ≤ (Sat.filter (fun x => TermSat π x)).card := by
        have h1' : τ * (N : ℝ) / (Fintype.card (V → Bool) : ℝ) ≤
            ((Sat.filter (fun x => TermSat π x)).card : ℝ) / (Fintype.card (V → Bool) : ℝ) := by
          rw [mul_div_assoc]; exact h1
        exact (div_le_div_iff_of_pos_right hD).mp h1'
      have h3 : ((Sat.filter (fun x => ¬ TermSat π x)).card : ℝ) =
          (N : ℝ) - (Sat.filter (fun x => TermSat π x)).card := by
        have : ((Sat.filter (fun x => TermSat π x)).card : ℝ) +
            ((Sat.filter (fun x => ¬ TermSat π x)).card : ℝ) = (N : ℝ) := by
          exact_mod_cast hsplit
        linarith
      rw [hcard]
      push_cast
      apply pow_le_pow_left₀ (by positivity)
      rw [h3]
      linarith
  have hU : ((R.biUnion bad).card : ℝ) < ((Fintype.piFinset (fun _ : Fin ℓ => Sat)).card : ℝ) := by
    have h1 : ((R.biUnion bad).card : ℝ) ≤ ∑ π ∈ R, ((bad π).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    have h2 : ∑ π ∈ R, ((bad π).card : ℝ) ≤ (R.card : ℝ) * ((1 - τ) * N) ^ ℓ := by
      calc _ ≤ ∑ π ∈ R, ((1 - τ) * (N : ℝ)) ^ ℓ := Finset.sum_le_sum hbad
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have h3 : (Fintype.piFinset (fun _ : Fin ℓ => Sat)).card = N ^ ℓ := by
      simp [Fintype.card_piFinset, N]
    rw [h3]
    push_cast
    have hNpos : (0 : ℝ) < (N : ℝ) ^ ℓ := by
      have : (0 : ℝ) < N := by exact_mod_cast hN
      positivity
    have hA : (0 : ℝ) ≤ (1 - τ) ^ ℓ := pow_nonneg (by linarith) _
    have hRc : (R.card : ℝ) ≤ (((2 * Fintype.card V + 1) ^ b : ℕ) : ℝ) := by
      exact_mod_cast hR
    calc _ ≤ _ := h1
      _ ≤ _ := h2
      _ = (R.card : ℝ) * (1 - τ) ^ ℓ * (N : ℝ) ^ ℓ := by rw [mul_pow]; ring
      _ ≤ (((2 * Fintype.card V + 1) ^ b : ℕ) : ℝ) * (1 - τ) ^ ℓ * (N : ℝ) ^ ℓ := by
        gcongr
      _ < 1 * (N : ℝ) ^ ℓ := mul_lt_mul_of_pos_right hnum hNpos
      _ = _ := one_mul _
  obtain ⟨t, ht, htU⟩ := Finset.exists_mem_notMem_of_card_lt_card (by exact_mod_cast hU)
  refine ⟨t, fun i => ?_, fun π hw hex => ?_⟩
  · have := (Fintype.mem_piFinset.mp ht) i
    simpa [Sat] using this
  · have hπR : π ∈ R := by simp [R, hw, hex]
    have hnot : t ∉ bad π := fun h => htU (Finset.mem_biUnion.mpr ⟨π, hπR, h⟩)
    by_contra hall
    push Not at hall
    apply hnot
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_filter]
    exact ⟨(Fintype.mem_piFinset.mp ht) i, hall i⟩

lemma closure_eq (b : ℕ) (H : BoolFn V) (hH : IsCNF b H) (S : Finset (V → Bool))
    (hS : ∀ x ∈ S, H x = true)
    (hhit : ∀ π : LitSet V, width π ≤ b → (∃ x, H x = true ∧ TermSat π x) →
      ∃ y ∈ S, TermSat π y) :
    closure b S = H := by
  funext x
  obtain ⟨F, -, hFw, hF⟩ := hH
  have key : closure b S x = true ↔ H x = true := by
    unfold closure
    rw [decide_eq_true_iff]
    constructor
    · intro h
      rw [hF]
      intro C hC
      exact h C (hFw C hC) (fun y hy => (hF y).mp (hS y hy) C hC)
    · intro hx C hCw hCS
      by_contra hneg
      have hπx : TermSat (C.image (fun l : Literal V => (l.1, !l.2))) x := by
        intro l hl
        obtain ⟨l', hl', rfl⟩ := Finset.mem_image.mp hl
        have : x l'.1 ≠ l'.2 := fun h => hneg ⟨l', hl', h⟩
        simp only
        cases h' : x l'.1 <;> cases h'' : l'.2 <;> simp_all
      have hwπ : width (C.image (fun l : Literal V => (l.1, !l.2))) = width C := by
        unfold width; rw [Finset.image_image]; rfl
      obtain ⟨y, hyS, hy⟩ := hhit _ (hwπ ▸ hCw) ⟨x, hx, hπx⟩
      obtain ⟨l, hl, hyl⟩ := hCS y hyS
      have := hy (l.1, !l.2) (Finset.mem_image_of_mem _ hl)
      simp only at this
      rw [hyl] at this
      cases l.2 <;> simp at this
  exact Bool.eq_iff_iff.mpr key

lemma numeric (n b : ℕ) (τ : ℝ) (hb : 1 ≤ b) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) :
    (((2 * n + 1) ^ b : ℕ) : ℝ) *
        (1 - τ) ^ (⌈2 * ((b : ℝ) * Real.logb 2 (2 * (n : ℝ) + 2) / τ)⌉₊) < 1 ∧
      ((⌈2 * ((b : ℝ) * Real.logb 2 (2 * (n : ℝ) + 2) / τ)⌉₊ : ℕ) : ℝ) ≤
        3 * ((b : ℝ) * Real.logb 2 (2 * (n : ℝ) + 2) / τ) := by
  set Y : ℝ := 2 * (n : ℝ) + 2 with hYdef
  have hY : 2 ≤ Y := by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
  have hYpos : 0 < Y := by linarith
  set L := Real.logb 2 Y with hLdef
  have hL : 1 ≤ L := by
    rw [hLdef, Real.le_logb_iff_rpow_le (by norm_num) hYpos]; simpa using hY
  have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb
  set X := (b : ℝ) * L / τ with hXdef
  have hbL : 1 ≤ (b : ℝ) * L := by nlinarith
  have hX : 1 ≤ X := by
    rw [hXdef, le_div_iff₀ hτ0]; linarith
  set ℓ := ⌈2 * X⌉₊ with hℓdef
  have hℓ1 : (ℓ : ℝ) < 2 * X + 1 := Nat.ceil_lt_add_one (by linarith)
  have hℓ2 : 2 * X ≤ (ℓ : ℝ) := Nat.le_ceil _
  refine ⟨?_, by linarith⟩
  have hlogY : 0 ≤ Real.log Y := Real.log_nonneg (by linarith)
  have hLlog : Real.log Y ≤ L := by
    rw [hLdef, Real.logb]
    have h2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
    have h2' : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [le_div_iff₀ h2']
    nlinarith
  have hτℓ : 2 * (b : ℝ) * Real.log Y ≤ τ * ℓ := by
    have : τ * (2 * X) = 2 * ((b : ℝ) * L) := by
      rw [hXdef]; field_simp
    have h4 : τ * (2 * X) ≤ τ * ℓ := mul_le_mul_of_nonneg_left hℓ2 hτ0.le
    nlinarith
  set A := (1 - τ) ^ ℓ with hAdef
  have hA0 : 0 ≤ A := pow_nonneg (by linarith) _
  have hAY : A * Y ^ (2 * b) ≤ 1 := by
    have h1 : 1 - τ ≤ Real.exp (-τ) := by have := Real.add_one_le_exp (-τ); linarith
    have h2 : A ≤ Real.exp (-τ) ^ ℓ := pow_le_pow_left₀ (by linarith) h1 _
    have h3 : Real.exp (-τ) ^ ℓ = Real.exp (ℓ * (-τ)) := (Real.exp_nat_mul _ _).symm
    have h4 : Y ^ (2 * b) = Real.exp (((2 * b : ℕ) : ℝ) * Real.log Y) := by
      rw [Real.exp_nat_mul, Real.exp_log hYpos]
    have h5 : Real.exp (ℓ * (-τ)) * Real.exp (((2 * b : ℕ) : ℝ) * Real.log Y) ≤ 1 := by
      rw [← Real.exp_add]
      apply Real.exp_le_one_iff.mpr
      push_cast
      nlinarith
    calc A * Y ^ (2 * b) ≤ Real.exp (-τ) ^ ℓ * Y ^ (2 * b) := by gcongr
      _ ≤ 1 := by rw [h3, h4]; exact h5
  have hcast : (((2 * n + 1) ^ b : ℕ) : ℝ) = (Y - 1) ^ b := by
    push_cast; rw [hYdef]; ring
  rw [hcast]
  rcases eq_or_lt_of_le hA0 with hA | hA
  · rw [← hA]; simp
  · have h6 : (Y - 1) ^ b < Y ^ b := pow_lt_pow_left₀ (by linarith) (by linarith) (by omega)
    have h7 : Y ^ b ≤ Y ^ (2 * b) := pow_le_pow_right₀ (by linarith) (by omega)
    calc (Y - 1) ^ b * A < Y ^ (2 * b) * A := by
          apply mul_lt_mul_of_pos_right _ hA; linarith
      _ = A * Y ^ (2 * b) := by ring
      _ ≤ 1 := hAY

end ParityBarrier563.Trilinear.L41Aux

open ParityBarrier563.Trilinear in
theorem solution :
    ∃ K : ℝ, 0 < K ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (b : ℕ) (τ : ℝ) (H : BoolFn V),
        1 ≤ b → 0 < τ → τ ≤ 1 → IsCNF b H → (∃ x, H x = true) →
        (∀ π : LitSet V, width π ≤ b →
          avg (fun x => ind H x * ind (termFn π) x) = 0 ∨
            τ * avg (ind H) ≤ avg (fun x => ind H x * ind (termFn π) x)) →
        ∃ S : Finset (V → Bool), (∀ x ∈ S, H x = true) ∧
          (S.card : ℝ) ≤ K * ((b : ℝ) * Real.logb 2 (2 * Fintype.card V + 2) / τ) ∧
          closure b S = H := by
  refine ⟨3, by norm_num, ?_⟩
  intro V _ _ b τ H hb hτ0 hτ1 hH hsat hτ
  obtain ⟨hnum, hℓ⟩ := L41Aux.numeric (Fintype.card V) b τ hb hτ0 hτ1
  obtain ⟨t, htH, hhit⟩ := L41Aux.exists_hitting b _ τ H hτ1 hsat hτ hnum
  refine ⟨Finset.univ.image t, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    exact htH i
  · refine le_trans ?_ hℓ
    have := Finset.card_image_le (s := (Finset.univ : Finset (Fin _))) (f := t)
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact_mod_cast this
  · apply L41Aux.closure_eq b H hH
    · intro x hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      exact htH i
    · intro π hw hex
      obtain ⟨i, hi⟩ := hhit π hw hex
      exact ⟨t i, Finset.mem_image_of_mem _ (Finset.mem_univ _), hi⟩
