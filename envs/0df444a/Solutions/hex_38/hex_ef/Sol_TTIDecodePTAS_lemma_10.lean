-- Prove2me | solution 1 for TTIDecodePTAS.lemma_10
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:36:14.253492+00:00
-- url     : https://prove2.me/submissions/ed9f0ac8-1eaa-4a70-90f4-8e945b552b1d

import Mathlib
import Definitions.hex_7c.hex_c0.Def_TTIDecodePTAS_Dissection

open TTIDecodePTAS
open Finset

namespace L10Aux

open Classical

variable {L q : ℕ} [NeZero L]

lemma pauli_add_self (x : Pauli1) : x + x = 0 := by
  ext <;> simp [CharTwo.add_self_eq_zero]

lemma err_add_self (e : Err L q) : e + e = 0 := by
  funext i; exact pauli_add_self (e i)

lemma symp_add (u e1 e2 : Err L q) : symp u (e1 + e2) = symp u e1 + symp u e2 := by
  unfold symp
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add]
  ring

lemma syn_add (C : TTICode) (e1 e2 : Err L C.q) :
    syndrome C (e1 + e2) = syndrome C e1 + syndrome C e2 :=
  funext (fun g => symp_add _ _ _)

lemma syn_add_self (C : TTICode) (σ : Gen C L → ZMod 2) : σ + σ = 0 := by
  funext g; simp [CharTwo.add_self_eq_zero]

lemma weight_add_le (e1 e2 : Err L q) : weight (e1 + e2) ≤ weight e1 + weight e2 := by
  unfold weight supp
  calc (univ.filter (fun i => (e1 + e2) i ≠ 0)).card
      ≤ (univ.filter (fun i => e1 i ≠ 0) ∪ univ.filter (fun i => e2 i ≠ 0)).card := by
        apply Finset.card_le_card
        intro i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        intro h
        by_contra hc
        push Not at hc
        apply h
        simp [hc.1, hc.2]
    _ ≤ _ := Finset.card_union_le _ _

lemma restrict_comp (V : Finset (Site L)) (e : Err L q) :
    e + restrictTo V e = restrictTo Vᶜ e := by
  funext i
  unfold restrictTo
  by_cases h : i.1 ∈ V
  · simp [h, pauli_add_self]
  · simp [h]

lemma gen_zero_off (C : TTICode) (g : Gen C L) (i : Qubit L C.q)
    (hi : i.1 ∉ plaquetteCorners g.2) : gen C L g i = 0 := by
  unfold gen
  apply Finset.sum_eq_zero
  intro t _
  rw [if_neg]
  intro h
  apply hi
  simp only [plaquetteCorners, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨t, h.symm⟩

lemma syn_zero_of_vanish (C : TTICode) (g : Gen C L) (e : Err L C.q)
    (h : ∀ i : Qubit L C.q, i.1 ∈ plaquetteCorners g.2 → e i = 0) : syndrome C e g = 0 := by
  unfold syndrome symp
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : i.1 ∈ plaquetteCorners g.2
  · simp [h i hi]
  · simp [gen_zero_off C g i hi]

/-- the vertices that are corners of a plaquette touching the lines -/
noncomputable def band (s0 c d : ℕ) : Finset (Site L) :=
  univ.filter (fun v => ∃ p : Site L, v ∈ plaquetteCorners p ∧
    ∃ t : Fin 2 × Fin 2, OnLines s0 c d (corner p t.1 t.2))

lemma clear (C : TTICode) (s0 c d : ℕ) (σ : Gen C L → ZMod 2) (e : Err L C.q)
    (hsyn : syndrome C e = σ) :
    ClearOfLines C s0 c d (σ + syndrome C (restrictTo (band s0 c d) e)) := by
  intro g hg dx dy hon
  apply hg
  rw [← hsyn, ← syn_add, restrict_comp]
  apply syn_zero_of_vanish
  intro i hi
  unfold restrictTo
  rw [if_neg]
  simp only [Finset.mem_compl, not_not, band, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨g.2, hi, (dx, dy), hon⟩

lemma approx_transfer (C : TTICode) (σ : Gen C L → ZMod 2) (estar : Err L C.q)
    (hsyn : syndrome C estar = σ)
    (hmin : ∀ e0 : Err L C.q, syndrome C e0 = σ → weight estar ≤ weight e0)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (e' : Err L C.q)
    (he' : (weight e' : ℝ) ≤ ε / 4 * weight estar)
    (et : Err L C.q) (hap : IsApprox C (σ + syndrome C e') (ε / 4) et) :
    IsApprox C σ ε (et + e') := by
  obtain ⟨h1, h2⟩ := hap
  refine ⟨?_, fun e0 he0 => ?_⟩
  · rw [syn_add, h1, add_assoc, syn_add_self, add_zero]
  · have k1 := h2 (estar + e') (by rw [syn_add, hsyn])
    have k2 : (weight (et + e') : ℝ) ≤ weight et + weight e' := by
      exact_mod_cast weight_add_le et e'
    have k3 : (weight (estar + e') : ℝ) ≤ weight estar + weight e' := by
      exact_mod_cast weight_add_le estar e'
    have k4 : (weight estar : ℝ) ≤ weight e0 := by exact_mod_cast hmin e0 he0
    have hw0 : (0 : ℝ) ≤ weight estar := Nat.cast_nonneg _
    have hwe : (0 : ℝ) ≤ weight e' := Nat.cast_nonneg _
    have k5 : (weight et : ℝ) ≤ (1 + ε / 4) * (weight estar + weight e') :=
      le_trans k1 (mul_le_mul_of_nonneg_left k3 (by linarith))
    have k6 : (2 + ε / 4) * (weight e' : ℝ) ≤ 3 * (ε / 4 * weight estar) := by
      have : (2 + ε / 4) * (weight e' : ℝ) ≤ 3 * weight e' := by nlinarith
      linarith
    calc (weight (et + e') : ℝ) ≤ weight et + weight e' := k2
      _ ≤ (1 + ε / 4) * (weight estar + weight e') + weight e' := by linarith
      _ = (1 + ε / 4) * weight estar + (2 + ε / 4) * weight e' := by ring
      _ ≤ (1 + ε / 4) * weight estar + 3 * (ε / 4 * weight estar) := by linarith
      _ = (1 + ε) * weight estar := by ring
      _ ≤ (1 + ε) * weight e0 := mul_le_mul_of_nonneg_left k4 (by linarith)

lemma unique_c (s0 i0 : ℕ) (hL : L = s0 * 2 ^ i0) (x : ZMod L) (c1 c2 : ℕ) (h1 : c1 < s0)
    (h2 : c2 < s0) (hc1 : (x - ((c1 : ℕ) : ZMod L)).val % s0 = 0)
    (hc2 : (x - ((c2 : ℕ) : ZMod L)).val % s0 = 0) : c1 = c2 := by
  have hdvd : s0 ∣ L := ⟨2 ^ i0, hL⟩
  have hs0 : 0 < s0 := by omega
  have : NeZero s0 := ⟨hs0.ne'⟩
  have key : ∀ z : ZMod L, z.val % s0 = 0 → ZMod.castHom hdvd (ZMod s0) z = 0 := by
    intro z hz
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff]
    exact Nat.dvd_of_mod_eq_zero hz
  have e1 := key _ hc1
  have e2 := key _ hc2
  rw [map_sub, map_natCast, sub_eq_zero] at e1 e2
  have h3 : ((c1 : ℕ) : ZMod s0) = ((c2 : ℕ) : ZMod s0) := by rw [← e1, e2]
  rw [ZMod.natCast_eq_natCast_iff'] at h3
  rwa [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h3

lemma band_count (s0 i0 : ℕ) (hL : L = s0 * 2 ^ i0) (v : Site L) :
    ((range s0 ×ˢ range s0).filter (fun cd : ℕ × ℕ => v ∈ band s0 cd.1 cd.2)).card ≤ 8 * s0 := by
  set X := (range s0).filter (fun c => ∃ t : Fin 2 × Fin 2,
      ((v.1 - ((t.1 : ℕ) : ZMod L) + ((t.2 : ℕ) : ZMod L)) - ((c : ℕ) : ZMod L)).val % s0 = 0)
    with hX
  set Y := (range s0).filter (fun d => ∃ t : Fin 2 × Fin 2,
      ((v.2 - ((t.1 : ℕ) : ZMod L) + ((t.2 : ℕ) : ZMod L)) - ((d : ℕ) : ZMod L)).val % s0 = 0)
    with hY
  have hsub : (range s0 ×ˢ range s0).filter (fun cd : ℕ × ℕ => v ∈ band s0 cd.1 cd.2) ⊆
      (X ×ˢ range s0) ∪ (range s0 ×ˢ Y) := by
    intro cd hcd
    rw [Finset.mem_filter, Finset.mem_product] at hcd
    obtain ⟨⟨hc, hd⟩, hb⟩ := hcd
    simp only [band, Finset.mem_filter, Finset.mem_univ, true_and] at hb
    obtain ⟨p, hp, t', hon⟩ := hb
    simp only [plaquetteCorners, Finset.mem_image, Finset.mem_univ, true_and] at hp
    obtain ⟨t, ht⟩ := hp
    have hv1 : p.1 = v.1 - ((t.1 : ℕ) : ZMod L) := by rw [← ht]; simp [corner]
    have hv2 : p.2 = v.2 - ((t.2 : ℕ) : ZMod L) := by rw [← ht]; simp [corner]
    unfold OnLines corner at hon
    rw [Finset.mem_union]
    rcases hon with h | h
    · left
      rw [Finset.mem_product]
      refine ⟨?_, hd⟩
      rw [hX, Finset.mem_filter]
      refine ⟨hc, (t.1, t'.1), ?_⟩
      rw [hv1] at h
      exact h
    · right
      rw [Finset.mem_product]
      refine ⟨hc, ?_⟩
      rw [hY, Finset.mem_filter]
      refine ⟨hd, (t.2, t'.2), ?_⟩
      rw [hv2] at h
      exact h
  have hcount : ∀ x : ZMod L, ((range s0).filter (fun c => ∃ t : Fin 2 × Fin 2,
      ((x - ((t.1 : ℕ) : ZMod L) + ((t.2 : ℕ) : ZMod L)) - ((c : ℕ) : ZMod L)).val % s0 = 0)).card
      ≤ 4 := by
    intro x
    have hsub2 : ((range s0).filter (fun c => ∃ t : Fin 2 × Fin 2,
        ((x - ((t.1 : ℕ) : ZMod L) + ((t.2 : ℕ) : ZMod L)) - ((c : ℕ) : ZMod L)).val % s0 = 0)) ⊆
        (univ : Finset (Fin 2 × Fin 2)).biUnion (fun t => (range s0).filter (fun c =>
          ((x - ((t.1 : ℕ) : ZMod L) + ((t.2 : ℕ) : ZMod L)) - ((c : ℕ) : ZMod L)).val % s0 = 0)) := by
      intro c hc
      rw [Finset.mem_filter] at hc
      obtain ⟨hc1, t, ht⟩ := hc
      rw [Finset.mem_biUnion]
      exact ⟨t, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hc1, ht⟩⟩
    calc _ ≤ _ := Finset.card_le_card hsub2
      _ ≤ ∑ t : Fin 2 × Fin 2, ((range s0).filter (fun c =>
          ((x - ((t.1 : ℕ) : ZMod L) + ((t.2 : ℕ) : ZMod L)) - ((c : ℕ) : ZMod L)).val % s0 = 0)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _t : Fin 2 × Fin 2, 1 := by
          apply Finset.sum_le_sum
          intro t _
          apply Finset.card_le_one.mpr
          intro a ha b hb
          rw [Finset.mem_filter, Finset.mem_range] at ha hb
          exact unique_c s0 i0 hL _ a b ha.1 hb.1 ha.2 hb.2
      _ = 4 := by simp
  calc _ ≤ ((X ×ˢ range s0) ∪ (range s0 ×ˢ Y)).card := Finset.card_le_card hsub
    _ ≤ (X ×ˢ range s0).card + (range s0 ×ˢ Y).card := Finset.card_union_le _ _
    _ = X.card * s0 + s0 * Y.card := by rw [Finset.card_product, Finset.card_product, Finset.card_range]
    _ ≤ 4 * s0 + s0 * 4 := by
        gcongr
        · exact hcount v.1
        · exact hcount v.2
    _ = 8 * s0 := by ring

lemma weight_restrict (V : Finset (Site L)) (e : Err L q) :
    weight (restrictTo V e) = ((supp e).filter (fun i => i.1 ∈ V)).card := by
  unfold weight supp restrictTo
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases h : i.1 ∈ V <;> simp [h]

lemma sum_band (s0 i0 : ℕ) (hL : L = s0 * 2 ^ i0) (e : Err L q) :
    ∑ cd ∈ range s0 ×ˢ range s0, weight (restrictTo (band s0 cd.1 cd.2) e) ≤ 8 * s0 * weight e := by
  simp only [weight_restrict, Finset.card_filter]
  rw [Finset.sum_comm]
  calc ∑ i ∈ supp e, ∑ cd ∈ range s0 ×ˢ range s0, (if i.1 ∈ band s0 cd.1 cd.2 then 1 else 0)
      = ∑ i ∈ supp e, ((range s0 ×ˢ range s0).filter
          (fun cd : ℕ × ℕ => i.1 ∈ band s0 cd.1 cd.2)).card := by
        apply Finset.sum_congr rfl; intro i _; rw [Finset.card_filter]
    _ ≤ ∑ _i ∈ supp e, 8 * s0 := Finset.sum_le_sum (fun i _ => band_count s0 i0 hL i.1)
    _ = 8 * s0 * weight e := by rw [Finset.sum_const, smul_eq_mul, weight]; ring

end L10Aux

open Classical in
/-- **Lemma 10** (p. 15). Let `C` be a 2D TTI code in which every qubit is in the support of at most
`w` generators, `0 < ε < 1` and `s₀ ≥ 192qw/ε`. For every `L = s₀ 2^{i₀}` and every valid syndrome
`σ`, for at least half of the offsets `(c, d) ∈ [0, s₀)²` there is an operator `e′` such that
`σ̃ = σ + syndrome(e′)` has no excitation on a plaquette adjacent to a line, and for every
`(1 + ε/4)`-approximation `ẽ_ε` for `σ̃`, `ẽ_ε + e′` is a `(1 + ε)`-approximation for `σ`. -/
theorem solution (C : TTICode) (hC : IsTwoDimTTI C) (w : ℕ) (hw : IsWBounded C w)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (s0 : ℕ) (hs0 : 192 * (C.q : ℝ) * w / ε ≤ s0)
    (i0 L : ℕ) [NeZero L] (hL : L = s0 * 2 ^ i0)
    (σ : Gen C L → ZMod 2) (hσ : ∃ e : Err L C.q, syndrome C e = σ) :
    s0 ^ 2 ≤ 2 * ((range s0 ×ˢ range s0).filter (fun cd : ℕ × ℕ =>
      ∃ e' : Err L C.q, ClearOfLines C s0 cd.1 cd.2 (σ + syndrome C e') ∧
        ∀ et : Err L C.q, IsApprox C (σ + syndrome C e') (ε / 4) et →
          IsApprox C σ ε (et + e'))).card := by
  obtain ⟨e0, he0⟩ := hσ
  obtain ⟨estar, hmem, hmin⟩ := (univ.filter (fun e : Err L C.q => syndrome C e = σ)).exists_min_image
    weight ⟨e0, by simp [he0]⟩
  have hsyn : syndrome C estar = σ := (Finset.mem_filter.mp hmem).2
  have hmin' : ∀ e : Err L C.q, syndrome C e = σ → weight estar ≤ weight e :=
    fun e he => hmin e (by simp [he])
  set Good := (range s0 ×ˢ range s0).filter (fun cd : ℕ × ℕ =>
    (weight (restrictTo (L10Aux.band s0 cd.1 cd.2) estar) : ℝ) ≤ ε / 4 * weight estar) with hGood
  have hGT : Good ⊆ (range s0 ×ˢ range s0).filter (fun cd : ℕ × ℕ =>
      ∃ e' : Err L C.q, ClearOfLines C s0 cd.1 cd.2 (σ + syndrome C e') ∧
        ∀ et : Err L C.q, IsApprox C (σ + syndrome C e') (ε / 4) et →
          IsApprox C σ ε (et + e')) := by
    intro cd hcd
    rw [hGood, Finset.mem_filter] at hcd
    rw [Finset.mem_filter]
    refine ⟨hcd.1, restrictTo (L10Aux.band s0 cd.1 cd.2) estar,
      L10Aux.clear C s0 cd.1 cd.2 σ estar hsyn, fun et hap => ?_⟩
    exact L10Aux.approx_transfer C σ estar hsyn hmin' ε hε0 hε1 _ hcd.2 et hap
  have hR : (range s0 ×ˢ range s0).card = s0 ^ 2 := by
    rw [Finset.card_product, Finset.card_range, sq]
  suffices hG : s0 ^ 2 ≤ 2 * Good.card by
    have := Finset.card_le_card hGT
    omega
  by_cases hw0 : weight estar = 0
  · have hall : Good = range s0 ×ˢ range s0 := by
      rw [hGood]
      apply Finset.filter_true_of_mem
      intro cd _
      have h1 : weight (restrictTo (L10Aux.band s0 cd.1 cd.2) estar) ≤ weight estar := by
        rw [L10Aux.weight_restrict]
        exact Finset.card_filter_le _ _
      rw [hw0] at h1
      have h2 : weight (restrictTo (L10Aux.band s0 cd.1 cd.2) estar) = 0 := by omega
      rw [h2, hw0]
      simp
    rw [hall, hR]
    omega
  · have hwpos : (0 : ℝ) < weight estar := by exact_mod_cast Nat.pos_of_ne_zero hw0
    have hσne : σ ≠ 0 := by
      intro h
      apply hw0
      have h0 : syndrome C (0 : Err L C.q) = σ := by
        rw [h]; funext g; simp [syndrome, symp]
      have := hmin' 0 h0
      have hz : weight (0 : Err L C.q) = 0 := by simp [weight, supp]
      omega
    obtain ⟨g, hg⟩ : ∃ g, σ g ≠ 0 := by
      by_contra h
      push Not at h
      exact hσne (funext h)
    obtain ⟨i, hi⟩ : ∃ i, gen C L g i ≠ 0 := by
      by_contra h
      push Not at h
      apply hg
      rw [← hsyn]
      unfold syndrome symp
      apply Finset.sum_eq_zero
      intro i _
      simp [h i]
    have hq : 1 ≤ C.q := by have := i.2.isLt; omega
    have hw1 : 1 ≤ w := by
      have h1 := hw L i
      have h2 : g ∈ univ.filter (fun g' : Gen C L => gen C L g' i ≠ 0) := by simp [hi]
      have h3 := Finset.card_pos.mpr ⟨g, h2⟩
      omega
    have hs0' : (192 : ℝ) / ε ≤ s0 := by
      refine le_trans ?_ hs0
      apply div_le_div_of_nonneg_right _ hε0.le
      have hq' : (1 : ℝ) ≤ C.q := by exact_mod_cast hq
      have hw' : (1 : ℝ) ≤ w := by exact_mod_cast hw1
      nlinarith
    set Bad := (range s0 ×ˢ range s0).filter (fun cd : ℕ × ℕ =>
      ¬ (weight (restrictTo (L10Aux.band s0 cd.1 cd.2) estar) : ℝ) ≤ ε / 4 * weight estar) with hBad
    have hsplit : Good.card + Bad.card = (range s0 ×ˢ range s0).card :=
      Finset.card_filter_add_card_filter_not _
    have hB1 : (Bad.card : ℝ) * (ε / 4 * weight estar) ≤ 8 * s0 * weight estar := by
      calc (Bad.card : ℝ) * (ε / 4 * weight estar) = ∑ _cd ∈ Bad, (ε / 4 * weight estar) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ cd ∈ Bad, (weight (restrictTo (L10Aux.band s0 cd.1 cd.2) estar) : ℝ) := by
            apply Finset.sum_le_sum
            intro cd hcd
            rw [hBad, Finset.mem_filter] at hcd
            exact le_of_lt (not_le.mp hcd.2)
        _ ≤ ∑ cd ∈ range s0 ×ˢ range s0,
              (weight (restrictTo (L10Aux.band s0 cd.1 cd.2) estar) : ℝ) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            intro _ _ _
            exact Nat.cast_nonneg _
        _ ≤ 8 * s0 * weight estar := by
            have := L10Aux.sum_band s0 i0 hL estar
            exact_mod_cast this
    have hB2 : (Bad.card : ℝ) * ε ≤ 32 * s0 := by
      have : ((Bad.card : ℝ) * ε - 32 * s0) * weight estar ≤ 0 := by nlinarith
      by_contra hc
      push Not at hc
      have : 0 < ((Bad.card : ℝ) * ε - 32 * s0) * weight estar := mul_pos (by linarith) hwpos
      linarith
    have hes : 192 ≤ ε * s0 := by
      rw [div_le_iff₀ hε0] at hs0'
      linarith
    have hs0pos : (0 : ℝ) ≤ s0 := Nat.cast_nonneg _
    have hB3 : (2 * Bad.card : ℝ) ≤ s0 ^ 2 := by nlinarith
    have hRc : (Good.card : ℝ) + Bad.card = s0 ^ 2 := by
      have := hsplit.trans hR
      exact_mod_cast this
    have : ((s0 ^ 2 : ℕ) : ℝ) ≤ 2 * Good.card := by push_cast; linarith
    exact_mod_cast this
