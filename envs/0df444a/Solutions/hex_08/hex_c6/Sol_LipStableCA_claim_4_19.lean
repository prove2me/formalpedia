-- Prove2me | solution 1 for LipStableCA.claim_4_19
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T01:41:46.306383+00:00
-- url     : https://prove2.me/submissions/8d514a24-296e-41ec-88cc-9f9447d1c7b6

import Definitions.hex_e0.hex_c9.Def_LipStableCA_hardProfile
import Definitions.hex_3a.hex_25.Def_LipStableCA_IsLipschitz

open LipStableCA

open ComplementFreeCA.CFRounding
open Classical

private theorem gap_eq : entropyGap * Real.log 2 = (3 / 4) * Real.log 3 - Real.log 2 := by
  have ht := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  have he : Real.log 4 = 2 * Real.log 2 := by
    simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num, Nat.cast_ofNat] using Real.log_pow (2 : ℝ) 2
  unfold entropyGap Real.logb
  rw [Real.log_div (by norm_num : (1 : ℝ) ≠ 0) (by norm_num : (4 : ℝ) ≠ 0),
    Real.log_div (by norm_num : (3 : ℝ) ≠ 0) (by norm_num : (4 : ℝ) ≠ 0), Real.log_one, he]
  field_simp
  ring

private theorem gap_lower : 1 / 8 ≤ entropyGap := by
  have hh := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  have hp : Real.log ((2 : ℝ)^3) ≤ Real.log ((3 : ℝ)^2) :=
    Real.log_le_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at hp
  norm_num at hp
  apply le_of_mul_le_mul_right _ hh
  rw [gap_eq]
  linarith

private theorem length_bound {m : ℕ} (hm : 32 ≤ m) :
    2 ≤ (codeLength m : ℝ) ∧ entropyGap * pairCount m ≤ 2 * (codeLength m : ℝ) := by
  have h : (16 : ℝ) ≤ pairCount m := by
    exact_mod_cast (show 16 ≤ pairCount m by unfold pairCount; omega)
  have hg : 2 ≤ entropyGap * (pairCount m : ℝ) := by nlinarith [gap_lower]
  have ha : 2 ≤ codeLength m := by
    unfold codeLength
    apply Nat.le_floor
    simpa using hg
  have hb' : (2 : ℝ) ≤ codeLength m := by exact_mod_cast ha
  have hc : entropyGap * (pairCount m : ℝ) < (codeLength m : ℝ) + 1 := Nat.lt_floor_add_one _
  exact ⟨hb', by linarith⟩

private theorem length_pos {m : ℕ} (hm : 32 ≤ m) : 0 < (codeLength m : ℝ) := by
  linarith [(length_bound hm).1]

private def bitItem {m : ℕ} (s : Fin (pairCount m) → Bool) (l : Fin (pairCount m)) : Fin m :=
  ⟨2 * l.val + (if s l then 1 else 0), by
    have := l.isLt
    unfold pairCount at this
    split <;> omega⟩

private theorem bitItem_eq {m : ℕ} {s t : Fin (pairCount m) → Bool} {l j : Fin (pairCount m)}
    (h : bitItem s l = bitItem t j) : l = j ∧ s l = t j := by
  have h' := congrArg Fin.val h
  simp only [bitItem] at h'
  cases hs : s l <;> cases ht : t j <;> simp [hs, ht] at h' <;> first | omega | exact ⟨Fin.ext (by omega), rfl⟩

private theorem bundle_image {m : ℕ} (z : CodeMap m) (b : Code m) :
    codeBundle z b = Finset.univ.image (bitItem (z b)) := by
  ext j
  simp only [codeBundle, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
    ← Fin.val_inj, bitItem]
  exact exists_congr fun l => eq_comm

private theorem bundle_card {m : ℕ} (z : CodeMap m) (b : Code m) :
    (codeBundle z b).card = pairCount m := by
  rw [bundle_image, Finset.card_image_of_injective _ (fun _ _ h => (bitItem_eq h).1)]
  simp

private theorem item_in {m : ℕ} (z : CodeMap m) (b : Code m) (l : Fin (pairCount m)) :
    bitItem (z b) l ∈ codeBundle z b := by
  rw [bundle_image]
  exact Finset.mem_image_of_mem _ (Finset.mem_univ _)

private theorem item_out {m : ℕ} (z : CodeMap m) (b c : Code m) (l : Fin (pairCount m))
    (hl : z b l ≠ z c l) : bitItem (z b) l ∉ codeBundle z c := by
  rw [bundle_image]
  intro hin
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hin
  obtain ⟨rfl, he⟩ := bitItem_eq hj
  exact hl he.symm

private theorem bundle_inj {m : ℕ} {z : CodeMap m} (hz : IsCodeMap z) :
    Function.Injective (codeBundle z) := by
  intro b c he
  by_contra hn
  have hh : z b = z c := by
    funext l
    by_contra hl
    apply item_out z b c l hl
    rw [← he]
    exact item_in z b l
  have := hz b c hn
  rw [hh, hammingDist_self, Nat.cast_zero] at this
  exact (not_lt_of_ge (by positivity)) this

private theorem ham_le {m : ℕ} (b σ : Code m) : (hammingDist b σ : ℝ) ≤ (codeLength m : ℝ) := by
  exact_mod_cast (show hammingDist b σ ≤ codeLength m by
    simpa using (hammingDist_le_card_fintype (x := b) (y := σ)))

private theorem bonus_nn {m : ℕ} {ϵ : ℝ} (h0 : 0 < ϵ) (σ b : Code m) : 0 ≤ bonus ϵ σ b :=
  mul_nonneg (by positivity) (sub_nonneg.mpr (ham_le b σ))

private theorem bonus_exact {m : ℕ} (hm : 32 ≤ m) (ϵ : ℝ) (σ b : Code m) :
    bonus ϵ σ b = 16 * ϵ - 16 * ϵ / (codeLength m : ℝ) * (hammingDist b σ : ℝ) := by
  rw [bonus, mul_sub, div_mul_cancel₀ _ (length_pos hm).ne']

private theorem bonus_le {m : ℕ} (hm : 32 ≤ m) {ϵ : ℝ} (h0 : 0 < ϵ) (σ b : Code m) :
    bonus ϵ σ b ≤ 16 * ϵ := by
  rw [bonus_exact hm]
  exact sub_le_self _ (by positivity)

private theorem observation_4_17 {m : ℕ} (hm : 32 ≤ m) (z : CodeMap m) (hz : IsCodeMap z) {ϵ : ℝ} (h0 : 0 < ϵ) (h1 : ϵ ≤ 1 / 16) (σ : Code m) :
    (∀ b, welfare (hardProfile z ϵ σ) (goodAlloc z b).1 = 2 + bonus ϵ σ b) ∧
    (∀ S : Alloc 2 m, ¬ IsGood z S → welfare (hardProfile z ϵ σ) S.1 ≤ 1 + 16 * ϵ) ∧
    opt (hardProfile z ϵ σ) = 2 + 16 * ϵ ∧
    (∀ S : Alloc 2 m, 16 * ϵ / (codeLength m : ℝ) * (hammingDist (decode z S) σ : ℝ) ≤
      opt (hardProfile z ϵ σ) - welfare (hardProfile z ϵ σ) S.1) ∧
    (∀ S : Alloc 2 m, ¬ IsGood z S → 1 ≤ opt (hardProfile z ϵ σ) - welfare (hardProfile z ϵ σ) S.1) := by
  have hg : ∀ b, welfare (hardProfile z ϵ σ) (goodAlloc z b).1 = 2 + bonus ϵ σ b := by
    intro b
    rw [welfare, Fin.sum_univ_two]
    change hardValuation₁ z ϵ σ (codeBundle z b) + hardValuation₂ z (Finset.univ \ codeBundle z b) = _
    have hw : ∃ c, codeBundle z b = codeBundle z c := ⟨b, rfl⟩
    have hw' : ∃ c, Finset.univ \ codeBundle z c ⊆ Finset.univ \ codeBundle z b := ⟨b, Finset.Subset.refl _⟩
    simp only [hardValuation₁, bundle_card, lt_self_iff_false, if_false, dif_pos hw,
      ← bundle_inj hz hw.choose_spec, hardValuation₂, if_pos hw']
    ring
  have hbad : ∀ S : Alloc 2 m, ¬ IsGood z S → welfare (hardProfile z ϵ σ) S.1 ≤ 1 + 16 * ϵ := by
    intro S hS
    rw [welfare, Fin.sum_univ_two]
    change hardValuation₁ z ϵ σ (S.1 0) + hardValuation₂ z (S.1 1) ≤ _
    unfold hardValuation₂
    split
    · next h =>
        obtain ⟨b, hb⟩ := h
        have dis := Finset.disjoint_left.mp (S.2 0 1 (by decide))
        have sub : S.1 0 ⊆ codeBundle z b := by
          intro j hj
          by_contra hn
          exact dis hj (hb (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hn⟩))
        have hlt : (S.1 0).card < pairCount m := by
          by_contra! hge
          have e : S.1 0 = codeBundle z b := Finset.eq_of_subset_of_card_le sub (by rwa [bundle_card])
          have e' : S.1 1 = Finset.univ \ codeBundle z b := by
            apply Finset.Subset.antisymm _ hb
            intro j hj
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hj' => dis (by rwa [e]) hj⟩
          apply hS
          refine ⟨b, Subtype.ext (funext ?_)⟩
          intro j
          fin_cases j
          · exact e
          · exact e'
        rw [hardValuation₁, if_pos hlt]
        linarith
    · rw [add_zero]
      unfold hardValuation₁
      split
      · linarith
      split
      · exact le_rfl
      split
      · exact add_le_add_right (bonus_le hm h0 σ _) _
      · linarith
  have ho : opt (hardProfile z ϵ σ) = 2 + 16 * ϵ := by
    apply le_antisymm
    · apply Finset.sup'_le; intro S _
      by_cases h : IsGood z S
      · obtain ⟨b,rfl⟩ := h
        rw [hg]
        exact add_le_add_right (bonus_le hm h0 σ _) _
      · linarith [hbad S h]
    · have h := Finset.le_sup' (f := fun S : Alloc 2 m => welfare (hardProfile z ϵ σ) S.1)
          (Finset.mem_univ (goodAlloc z σ))
      simp only [hg, bonus_exact hm, hammingDist_self, Nat.cast_zero, mul_zero, sub_zero] at h
      exact h
  refine ⟨hg, hbad, ho, ?_, ?_⟩
  · intro S
    rw [ho]
    by_cases h : IsGood z S
    · rw [decode, dif_pos h]
      have h' := hg h.choose
      rw [← h.choose_spec, bonus_exact hm] at h'
      linarith
    · have hh := bonus_nn h0 σ (decode z S)
      rw [bonus_exact hm] at hh
      linarith [hbad S h]
  · intro S hs
    rw [ho]
    linarith [hbad S hs]

private theorem valid_hard {m : ℕ} (hm : 32 ≤ m) (z : CodeMap m) {ϵ : ℝ} (h0 : 0 < ϵ) (σ : Code m) :
    IsProfile (hardProfile z ϵ σ) := by
  have hr : 0 < pairCount m := by unfold pairCount; omega
  intro i
  fin_cases i
  · change IsValuation (hardValuation₁ z ϵ σ)
    constructor
    · simp [IsNormalized, hardValuation₁, hr]
    · intro A B hAB
      by_cases h : A = B
      · rw [h]
      have hlt := Finset.card_lt_card (show A ⊂ B from ⟨hAB, fun hn => h (Finset.Subset.antisymm hAB hn)⟩)
      by_cases ha : A.card < pairCount m
      · rw [hardValuation₁, if_pos ha]
        unfold hardValuation₁
        split
        · exact le_rfl
        split
        · positivity
        split
        · exact add_nonneg zero_le_one (bonus_nn h0 σ _)
        · exact zero_le_one
      · have hb : pairCount m < B.card := by omega
        rw [hardValuation₁, if_neg ha, hardValuation₁, if_neg (not_lt_of_ge hb.le), if_pos hb]
        split
        · exact le_rfl
        split
        · exact add_le_add_right (bonus_le hm h0 σ _) _
        · linarith
  · change IsValuation (hardValuation₂ z)
    constructor
    · have hn : ¬ ∃ b, Finset.univ \ codeBundle z b ⊆ (∅ : Finset (Fin m)) := by
        rintro ⟨b,hb⟩
        have hh := Finset.card_le_card hb
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
          bundle_card, Finset.card_empty] at hh
        unfold pairCount at hh
        omega
      exact if_neg hn
    · intro A B hAB
      unfold hardValuation₂
      split
      · next h =>
          obtain ⟨b,hb⟩ := h
          rw [if_pos (show ∃ b, Finset.univ \ codeBundle z b ⊆ B from ⟨b,hb.trans hAB⟩)]
      · split <;> norm_num

private theorem claim_4_18 {m : ℕ} (hm : 32 ≤ m) (z : CodeMap m) (hz : IsCodeMap z) {ϵ : ℝ} (h0 : 0 < ϵ) (h1 : ϵ ≤ 1 / 16)
    (P : Profile 2 m → Alloc 2 m → ℝ) (hP : ∀ v, IsProfile v → IsLaw (P v))
    (happ : IsApprox P (1 - ϵ)) (σ : Code m) :
    ∑ S, (if IsGood z S then 0 else P (hardProfile z ϵ σ) S) ≤ 3 * ϵ ∧
      ∑ l, decodeError z (P (hardProfile z ϵ σ)) σ l ≤ 3 * (codeLength m : ℝ) / 16 := by
  let v := hardProfile z ϵ σ
  have hv : IsProfile v := valid_hard hm z h0 σ
  obtain ⟨hp,hmass⟩ := hP v hv
  obtain ⟨_,_,ho,hdec,hbad⟩ := observation_4_17 hm z hz h0 h1 σ
  change opt v = _ at ho
  have hloss : ∑ S : Alloc 2 m, P v S * (opt v - welfare v S.1) ≤ 3 * ϵ := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hmass, one_mul]
    have h := happ v hv
    unfold expectedWelfare at h
    rw [ho] at h ⊢
    nlinarith [mul_le_mul_of_nonneg_right h1 h0.le]
  constructor
  · apply le_trans _ hloss
    apply Finset.sum_le_sum
    intro S _
    split
    · apply mul_nonneg (hp S)
      apply sub_nonneg.mpr
      exact Finset.le_sup' (f := fun T : Alloc 2 m => welfare v T.1) (Finset.mem_univ S)
    · next hS => exact le_mul_of_one_le_right (hp S) (hbad S hS)
  · have hk := length_pos hm
    have hc : 0 < 16 * ϵ / (codeLength m : ℝ) := by positivity
    apply le_of_mul_le_mul_left _ hc
    have he : 16 * ϵ / (codeLength m : ℝ) * (3 * (codeLength m : ℝ) / 16) = 3 * ϵ := by
      field_simp
    rw [he]
    apply le_trans _ hloss
    unfold decodeError
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro S _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    change _ * ((hammingDist (decode z S) σ : ℝ) * P v S) ≤ _
    rw [← mul_assoc, mul_comm _ (P v S)]
    exact mul_le_mul_of_nonneg_left (hdec S) (hp S)

theorem solution {m : ℕ} (hm : 32 ≤ m) (z : CodeMap m) (hz : IsCodeMap z) {ϵ : ℝ} (h0 : 0 < ϵ) (h1 : ϵ ≤ 1 / 16)
    (P : Profile 2 m → Alloc 2 m → ℝ) (hP : ∀ v, IsProfile v → IsLaw (P v))
    (happ : IsApprox P (1 - ϵ)) :
    ∃ (l : Fin (codeLength m)) (σ σ' : Code m), σ l ≠ σ' l ∧ (∀ j, j ≠ l → σ j = σ' j) ∧
      decodeError z (P (hardProfile z ϵ σ)) σ l + decodeError z (P (hardProfile z ϵ σ')) σ' l ≤ 3 / 8 := by
  classical
  let e := fun (l : Fin (codeLength m)) (σ : Code m) => decodeError z (P (hardProfile z ϵ σ)) σ l
  let flip := fun (l : Fin (codeLength m)) (σ : Code m) => Function.update σ l (!σ l)
  have invol : ∀ l, Function.Involutive (flip l) := by
    intro l σ
    simp [flip]
  have hf : ∀ l, ∑ σ, e l (flip l σ) = ∑ σ, e l σ := by
    intro l
    exact Equiv.sum_comp (Function.Involutive.toPerm (flip l) (invol l)) (e l)
  have hk : 0 < codeLength m := by exact_mod_cast length_pos hm
  letI : Nonempty (Fin (codeLength m)) := ⟨⟨0,hk⟩⟩
  by_contra hn
  have hstrict : ∀ l σ, (3 : ℝ) / 8 < e l σ + e l (flip l σ) := by
    intro l σ
    apply lt_of_not_ge
    intro h
    apply hn
    refine ⟨l, σ, flip l σ, ?_, ?_, h⟩
    · simp [flip]
    · intro j hj; simp [flip,hj]
  have hlt : (∑ _l : Fin (codeLength m), ∑ _σ : Code m, (3 : ℝ) / 8) <
      ∑ l, ∑ σ, (e l σ + e l (flip l σ)) := by
    apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    intro l _
    apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    exact fun σ _ => hstrict l σ
  simp only [Finset.sum_add_distrib, hf] at hlt
  have ht : (∑ l, ∑ σ, e l σ) ≤ ∑ _σ : Code m, 3 * (codeLength m : ℝ) / 16 := by
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum (fun σ _ => (claim_4_18 hm z hz h0 h1 P hP happ σ).2)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at ht hlt
  linarith
