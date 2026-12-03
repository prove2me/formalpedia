-- Prove2me | solution 1 for DivQuotient.sandwich
-- status  : ACCEPTED   (prove)
-- author  : @sockpaprika
-- created : 2026-12-03T02:52:14.543688+00:00
-- url     : https://prove2.me/submissions/078a18ff-93d4-485f-aaa1-3662f0c68339

import Mathlib
import Definitions.hex_fe.hex_ad.Def_DivQuotient_ProofObjects

open MeasureTheory DivQuotient

theorem solution {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (φ : Lp ℝ ⊤ P → ℝ) (hφ : IsMCP φ) (D : (Fin n → Lp ℝ ⊤ P) → EReal)
    (hNonneg : AxNonneg D) (hLI : AxLI D) (hSI : AxSI D) (hR : AxR φ D) (hN : AxN φ D)
    (hC : AxCLsc φ D) :
    (∀ ε : ℝ, 0 < ε → ∀ X : Lp ℝ ⊤ P,
        (ε < 1 → (φ X : EReal) ≤ rhoBeta φ D (1 - ε) X) ∧
          rhoBeta φ D (1 + ε) X ≤ (φ X : EReal)) ∧
      (IsSubadditive φ → ∀ β : ℝ, 0 < β → ∀ X : Lp ℝ ⊤ P, (φ X : EReal) ≤ rhoBeta φ D β X) := by
  classical
  have hn : 0 < n := by
    by_contra! hz
    have he : n = 0 := by omega
    subst n
    have h := hN.2.2 0 ⟨0, fun i => Fin.elim0 i, by simp [S]⟩
    rw [hN.1] at h
    exact (not_le_of_gt (show (0 : EReal) < 1 by exact_mod_cast (zero_lt_one : (0 : ℝ) < 1))) h
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hφ0 : φ 0 = 0 := by
    have h := hφ.2.2 2 0 (by norm_num)
    rw [smul_zero] at h
    linarith
  have cash (X : Lp ℝ ⊤ P) (m : ℝ) : φ (X - Lp.const ⊤ P m) = φ X - m := by
    simpa only [sub_eq_add_neg, map_neg] using hφ.2.1 X (-m)
  have centered (Y : Fin n → Lp ℝ ⊤ P) (i : Fin n) : φ (phiCenter φ Y i) = 0 := by
    simp only [phiCenter, cash, sub_self]
  have index (Y : Fin n → Lp ℝ ⊤ P) : D (phiCenter φ Y) = D Y := by
    unfold phiCenter
    simpa only [sub_eq_add_neg, map_neg] using hLI Y (fun i => -φ (Y i))
  have cancel (L : Lp ℝ ⊤ P) : (n : ℝ) • ((n : ℝ)⁻¹ • L) = L := by
    simp [smul_smul, hn'.ne']
  constructor
  · intro ε he X
    constructor
    · intro _
      apply le_iInf₂
      intro m hm
      apply EReal.coe_le_coe_iff.mpr
      by_contra! low
      have hRlt : Rmap φ D (X - Lp.const ⊤ P m) < 1 :=
        (show Rmap φ D _ ≤ ((1-ε : ℝ) : EReal) from hm).trans_lt (by exact_mod_cast (show 1-ε < 1 by linarith))
      unfold Rmap at hRlt
      obtain ⟨Y, hY⟩ := iInf_lt_iff.mp hRlt
      obtain ⟨htot, hDY⟩ := iInf_lt_iff.mp hY
      apply hDY.not_ge
      rw [← index Y]
      apply hN.2.2
      refine ⟨(n : ℝ)⁻¹ • (X - Lp.const ⊤ P m), ?_, ?_⟩
      · intro i
        rw [centered, hφ.2.2 _ _ (inv_pos.mpr hn'), cash]
        exact mul_pos (inv_pos.mpr hn') (sub_pos.mpr low)
      · rwa [cancel]
    · unfold rhoBeta
      apply iInf₂_le (φ X)
      let L := X - Lp.const ⊤ P (φ X)
      let Z := (n : ℝ)⁻¹ • L
      have hz : φ Z = 0 := by
        simp [Z, L, hφ.2.2 _ _ (inv_pos.mpr hn'), cash]
      have hsum : S (phiCenter φ (fun _ : Fin n => Z)) = L := by
        simp only [S, phiCenter, hz, map_zero, sub_zero, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin]
        simpa only [Nat.cast_smul_eq_nsmul ℝ] using cancel L
      change Rmap φ D L ≤ ((1+ε : ℝ) : EReal)
      calc
        Rmap φ D L ≤ D (fun _ : Fin n => Z) := by
          unfold Rmap
          apply iInf₂_le (fun _ : Fin n => Z)
          exact hsum.ge
        _ ≤ 1 := hN.2.1 Z
        _ ≤ _ := by exact_mod_cast (show (1 : ℝ) ≤ 1+ε by linarith)
  · intro hsub β _ X
    apply le_iInf₂
    intro m hm
    apply EReal.coe_le_coe_iff.mpr
    have hRlt : Rmap φ D (X - Lp.const ⊤ P m) < ⊤ :=
      (show Rmap φ D _ ≤ (β : EReal) from hm).trans_lt (EReal.coe_lt_top _)
    unfold Rmap at hRlt
    obtain ⟨Y, hY⟩ := iInf_lt_iff.mp hRlt
    obtain ⟨htot, _⟩ := iInf_lt_iff.mp hY
    have hsum (s : Finset (Fin n)) : φ (∑ i ∈ s, phiCenter φ Y i) ≤ 0 := by
      induction s using Finset.induction_on with
      | empty => simp [hφ0]
      | @insert i s hi ih =>
        rw [Finset.sum_insert hi]
        exact (hsub _ _).trans (by rw [centered, zero_add]; exact ih)
    have h := (hφ.1 _ _ htot).trans (hsum Finset.univ)
    rwa [cash, sub_nonpos] at h
