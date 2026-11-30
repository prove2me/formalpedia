-- Prove2me | solution 1 for ExtremalForrelation.Nonadaptive.claim_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:10:12.142423+00:00
-- url     : https://prove2.me/submissions/9df49623-4694-4187-9033-cf138cbbf1fb

import Mathlib
import Definitions.hex_05.hex_70.Def_ExtremalForrelation_Nonadaptive_Pinning
import Definitions.hex_83.hex_0e.Def_ExtremalForrelation_Nonadaptive_Algorithm
import Theorems.hex_39.hex_e8.Thm_ExtremalForrelation_Nonadaptive_claim_1
import Theorems.hex_b7.hex_57.Thm_ExtremalForrelation_Nonadaptive_orth_basics

open Classical

namespace ExtremalForrelation.Nonadaptive.Claim2Aux
open ExtremalForrelation.Nonadaptive

section Generic
variable {α β : Type*} [DecidableEq α]

/-- The switched matching `π' = π ∘ ρ` where `ρ = (a ↦ c ↦ b ↦ a)` with `c = π⁻¹ j`:
`π' a = π c = j`, `π' b = π a`, `π' c = π b`. -/
def sw (π : α ≃ β) (a b : α) (j : β) : α ≃ β :=
  ((Equiv.swap a (π.symm j)).trans (Equiv.swap a b)).trans π

lemma cyc_apply (a b c x : α) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Equiv.swap a b (Equiv.swap a c x) =
      if x = a then c else if x = b then a else if x = c then b else x := by
  rw [Equiv.swap_apply_def a c x]
  by_cases h1 : x = a
  · subst h1; simp [Equiv.swap_apply_def, hac.symm, hbc.symm]
  · by_cases h2 : x = c
    · subst h2
      simp [Equiv.swap_apply_def, h1, hab, hac, hbc, Ne.symm hbc]
    · by_cases h3 : x = b
      · subst h3; simp [Equiv.swap_apply_def, h1, h2]
      · simp [Equiv.swap_apply_def, h1, h2, h3]

lemma sw_apply (π : α ≃ β) (a b : α) (j : β) (hab : a ≠ b) (hac : a ≠ π.symm j)
    (hbc : b ≠ π.symm j) (x : α) :
    sw π a b j x = π (if x = a then π.symm j else if x = b then a else
      if x = π.symm j then b else x) := by
  unfold sw
  simp only [Equiv.trans_apply]
  rw [cyc_apply a b (π.symm j) x hab hac hbc]

omit [DecidableEq α] in
lemma trans_cancel (ρ : α ≃ α) (π π' : α ≃ β) (h : ρ.trans π = ρ.trans π') : π = π' := by
  ext x
  have := congrArg (fun f : α ≃ β => f (ρ.symm x)) h
  simpa using this

end Generic

lemma pin_vac {n : ℕ} (Q : Finset (V n)) (K : Submodule (ZMod 2) (V n)) (τ : Transcript Q)
    (C : V n ⧸ K) (D : V n ⧸ orth K) (hC : C ∉ Fset Q K) (hD : D ∉ Gset Q K) :
    pinGraph Q K τ C D := by
  refine ⟨fun x hx _ _ hxC _ _ _ => absurd (Finset.mem_image.mpr ⟨x, hx, hxC⟩) hC,
    fun y hy _ _ hyD _ _ _ => absurd (Finset.mem_image.mpr ⟨y, hy, hyD⟩) hD⟩

/-- Choices of `i₂`. -/
noncomputable def S2 {n : ℕ} (Q : Finset (V n)) (K : Submodule (ZMod 2) (V n)) (τ : Transcript Q)
    (j1 : V n ⧸ orth K) (π : (V n ⧸ K) ≃ (V n ⧸ orth K)) : Finset (V n ⧸ K) :=
  (Finset.univ.filter (fun C : V n ⧸ K => C ∉ Fset Q K ∧ pinGraph Q K τ C j1)).filter
    (fun C => π C ∉ Gset Q K)

/-- Choices of `j₃`. -/
noncomputable def S3 {n : ℕ} (Q : Finset (V n)) (K : Submodule (ZMod 2) (V n)) (τ : Transcript Q)
    (i1 : V n ⧸ K) (π : (V n ⧸ K) ≃ (V n ⧸ orth K)) (i2 : V n ⧸ K) : Finset (V n ⧸ orth K) :=
  (Finset.univ.filter (fun D : V n ⧸ orth K => D ∉ Gset Q K ∧ pinGraph Q K τ i1 D)).filter
    (fun D => π.symm D ∉ Fset Q K ∧ D ≠ π i2)

lemma card_S2 {n : ℕ} (Q : Finset (V n)) (K : Submodule (ZMod 2) (V n)) (τ : Transcript Q)
    (j1 : V n ⧸ orth K) (π : (V n ⧸ K) ≃ (V n ⧸ orth K)) :
    (Finset.univ.filter (fun C : V n ⧸ K => C ∉ Fset Q K ∧ pinGraph Q K τ C j1)).card ≤
      (S2 Q K τ j1 π).card + Q.card := by
  unfold S2
  rw [← Finset.card_filter_add_card_filter_not (s := Finset.univ.filter
    (fun C : V n ⧸ K => C ∉ Fset Q K ∧ pinGraph Q K τ C j1)) (fun C => π C ∉ Gset Q K)]
  apply Nat.add_le_add_left
  have hsub : (Finset.univ.filter (fun C : V n ⧸ K => C ∉ Fset Q K ∧
      pinGraph Q K τ C j1)).filter (fun C => ¬ (π C ∉ Gset Q K)) ⊆ (Gset Q K).image π.symm := by
    intro C hC
    simp only [Finset.mem_filter, not_not] at hC
    exact Finset.mem_image.mpr ⟨π C, hC.2, by simp⟩
  calc _ ≤ ((Gset Q K).image π.symm).card := Finset.card_le_card hsub
    _ ≤ (Gset Q K).card := Finset.card_image_le
    _ ≤ Q.card := Finset.card_image_le

lemma card_S3 {n : ℕ} (Q : Finset (V n)) (K : Submodule (ZMod 2) (V n)) (τ : Transcript Q)
    (i1 : V n ⧸ K) (π : (V n ⧸ K) ≃ (V n ⧸ orth K)) (i2 : V n ⧸ K) :
    (Finset.univ.filter (fun D : V n ⧸ orth K => D ∉ Gset Q K ∧ pinGraph Q K τ i1 D)).card ≤
      (S3 Q K τ i1 π i2).card + (Q.card + 1) := by
  unfold S3
  rw [← Finset.card_filter_add_card_filter_not (s := Finset.univ.filter
    (fun D : V n ⧸ orth K => D ∉ Gset Q K ∧ pinGraph Q K τ i1 D))
    (fun D => π.symm D ∉ Fset Q K ∧ D ≠ π i2)]
  apply Nat.add_le_add_left
  have hsub : (Finset.univ.filter (fun D : V n ⧸ orth K => D ∉ Gset Q K ∧
      pinGraph Q K τ i1 D)).filter (fun D => ¬ (π.symm D ∉ Fset Q K ∧ D ≠ π i2)) ⊆
      insert (π i2) ((Fset Q K).image π) := by
    intro D hD
    simp only [Finset.mem_filter] at hD
    rw [Finset.mem_insert]
    by_cases h : D = π i2
    · exact Or.inl h
    · right
      have : π.symm D ∈ Fset Q K := by
        by_contra h'
        exact hD.2 ⟨h', h⟩
      exact Finset.mem_image.mpr ⟨π.symm D, this, by simp⟩
  calc _ ≤ (insert (π i2) ((Fset Q K).image π)).card := Finset.card_le_card hsub
    _ ≤ ((Fset Q K).image π).card + 1 := Finset.card_insert_le _ _
    _ ≤ (Fset Q K).card + 1 := Nat.add_le_add_right Finset.card_image_le _
    _ ≤ Q.card + 1 := Nat.add_le_add_right Finset.card_image_le _

lemma card_quot_orth {n : ℕ} (K : Submodule (ZMod 2) (V n))
    (hK : Module.finrank (ZMod 2) K = n / 2) :
    (Fintype.card (V n ⧸ orth K) : ℝ) = (2 : ℝ) ^ (n / 2) := by
  have h1 := (ExtremalForrelation.Nonadaptive.orth_basics K).1
  have h2 := (ExtremalForrelation.Nonadaptive.orth_basics (orth K)).2.2.2
  rw [h1, hK, show n - (n - n / 2) = n / 2 by omega] at h2
  rw [← Nat.card_eq_fintype_card, h2]
  push_cast
  ring

end ExtremalForrelation.Nonadaptive.Claim2Aux

open ExtremalForrelation.Nonadaptive ExtremalForrelation.Nonadaptive.Claim2Aux in
theorem solution {n : ℕ} (hn : 4 ∣ n) (Q : Finset (V n)) (K : Submodule (ZMod 2) (V n))
    (hK : Module.finrank (ZMod 2) K = n / 2) (r : ℕ) (hr : 1 ≤ r) (hgood : IsGood Q r K)
    (τ : Transcript Q) (hτ : 0 < rhoK Q K τ)
    (hq1 : 1 ≤ Q.card) (hq : (Q.card : ℝ) ≤ (2 : ℝ) ^ (n / 2) / 2 ^ (r + 3))
    (T : Finset ((V n ⧸ K) × (V n ⧸ orth K))) (hT : T ⊆ Fset Q K ×ˢ Gset Q K)
    (hTm : IsPartialMatching T) (e : (V n ⧸ K) × (V n ⧸ orth K))
    (he : e ∈ (Fset Q K ×ˢ Gset Q K) \ T) :
    ((PiT (pinGraph Q K τ) (insert e T)).card : ℝ) ≤
      (4 : ℝ) ^ (r + 1) / 2 ^ (n / 2) * (PiT (pinGraph Q K τ) T).card := by
  obtain ⟨i1, j1⟩ := e
  rw [Finset.mem_sdiff, Finset.mem_product] at he
  obtain ⟨⟨hi1, hj1⟩, heT⟩ := he
  simp only at hi1 hj1
  set M : ℝ := (2 : ℝ) ^ (n / 2) with hMdef
  set t : ℝ := (2 : ℝ) ^ r with htdef
  have hM : 0 < M := by positivity
  have ht : 0 < t := by positivity
  set X : ℝ := M / t with hXdef
  have hq' : (Q.card : ℝ) ≤ X / 8 := by
    have : (2 : ℝ) ^ (n / 2) / 2 ^ (r + 3) = X / 8 := by
      rw [hXdef, pow_add]; norm_num; ring
    linarith
  have hq1' : (1 : ℝ) ≤ Q.card := by exact_mod_cast hq1
  obtain ⟨c1F, c1G⟩ := ExtremalForrelation.Nonadaptive.claim_1 hn Q K hK r hr hgood τ hτ
  have hA := c1G j1 hj1
  have hB := c1F i1 hi1
  -- lower bounds for the number of choices
  have hS2 : ∀ π : (V n ⧸ K) ≃ (V n ⧸ orth K), X / 2 ≤ ((S2 Q K τ j1 π).card : ℝ) := by
    intro π
    have := card_S2 Q K τ j1 π
    have h' : ((Finset.univ.filter (fun C : V n ⧸ K => C ∉ Fset Q K ∧
        pinGraph Q K τ C j1)).card : ℝ) ≤ (S2 Q K τ j1 π).card + Q.card := by exact_mod_cast this
    linarith
  have hS3 : ∀ (π : (V n ⧸ K) ≃ (V n ⧸ orth K)) (i2 : V n ⧸ K),
      X / 2 ≤ ((S3 Q K τ i1 π i2).card : ℝ) := by
    intro π i2
    have := card_S3 Q K τ i1 π i2
    have h' : ((Finset.univ.filter (fun D : V n ⧸ orth K => D ∉ Gset Q K ∧
        pinGraph Q K τ i1 D)).card : ℝ) ≤ (S3 Q K τ i1 π i2).card + (Q.card + 1) := by
      exact_mod_cast this
    linarith
  have hX0 : 0 ≤ X / 2 := by positivity
  -- the domain of the switching map
  set Dom := (PiT (pinGraph Q K τ) (insert (i1, j1) T)).sigma
    (fun π => (S2 Q K τ j1 π).sigma (fun i2 => S3 Q K τ i1 π i2)) with hDom
  have hlow : (X / 2) ^ 2 * ((PiT (pinGraph Q K τ) (insert (i1, j1) T)).card : ℝ) ≤
      (Dom.card : ℝ) := by
    rw [hDom, Finset.card_sigma]
    push_cast
    rw [mul_comm, ← nsmul_eq_mul]
    apply Finset.card_nsmul_le_sum
    intro π _
    rw [Finset.card_sigma]
    push_cast
    calc (X / 2) ^ 2 = X / 2 * (X / 2) := by ring
      _ ≤ ((S2 Q K τ j1 π).card : ℝ) * (X / 2) :=
          mul_le_mul_of_nonneg_right (hS2 π) hX0
      _ = (S2 Q K τ j1 π).card • (X / 2) := by rw [nsmul_eq_mul]
      _ ≤ _ := Finset.card_nsmul_le_sum _ _ _ (fun i2 _ => hS3 π i2)
  -- the switching map is injective into `Π_T × [M]`
  have hup : Dom.card ≤ ((PiT (pinGraph Q K τ) T) ×ˢ
      (Finset.univ : Finset (V n ⧸ orth K))).card := by
    apply Finset.card_le_card_of_injOn
      (fun x => (sw x.1 i1 x.2.1 x.2.2, x.1 x.2.1))
    · intro x hx
      obtain ⟨π, i2, j3⟩ := x
      simp only [hDom, Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe] at hx
      obtain ⟨hπ, hi2, hj3⟩ := hx
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_univ, and_true]
      simp only [PiT, PMs, Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
      simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and] at hi2
      simp only [S3, Finset.mem_filter, Finset.mem_univ, true_and] at hj3
      obtain ⟨hπPM, hπT⟩ := hπ
      obtain ⟨⟨hi2F, hi2H⟩, hi2G⟩ := hi2
      obtain ⟨⟨hj3G, hj3H⟩, hi3F, hj3ne⟩ := hj3
      have hπ1 : π i1 = j1 := hπT (i1, j1) (Finset.mem_insert_self _ _)
      have h12 : i1 ≠ i2 := fun h => hi2F (h ▸ hi1)
      have h13 : i1 ≠ π.symm j3 := fun h => hi3F (h ▸ hi1)
      have h23 : i2 ≠ π.symm j3 := fun h => hj3ne (by rw [h]; simp)
      have hval := sw_apply π i1 i2 j3 h12 h13 h23
      constructor
      · intro C
        rw [hval]
        by_cases c1 : C = i1
        · rw [if_pos c1, Equiv.apply_symm_apply, c1]; exact hj3H
        · by_cases c2 : C = i2
          · rw [if_neg c1, if_pos c2, hπ1, c2]; exact hi2H
          · by_cases c3 : C = π.symm j3
            · rw [if_neg c1, if_neg c2, if_pos c3, c3]
              exact pin_vac Q K τ _ _ hi3F hi2G
            · rw [if_neg c1, if_neg c2, if_neg c3]; exact hπPM C
      · intro e' he'
        have heFG := Finset.mem_product.mp (hT he')
        have hne1 : e'.1 ≠ i1 := by
          intro h
          have h2 : e'.2 = j1 := by
            rw [← hπT e' (Finset.mem_insert_of_mem he'), h, hπ1]
          apply heT
          have : e' = (i1, j1) := Prod.ext h h2
          rw [← this]; exact he'
        have hne2 : e'.1 ≠ i2 := fun h => hi2F (h ▸ heFG.1)
        have hne3 : e'.1 ≠ π.symm j3 := fun h => hi3F (h ▸ heFG.1)
        rw [hval]
        simp only [hne1, hne2, hne3, if_false]
        exact hπT e' (Finset.mem_insert_of_mem he')
    · intro x hx y hy hxy
      obtain ⟨π, i2, j3⟩ := x
      obtain ⟨π', i2', j3'⟩ := y
      simp only [hDom, Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe] at hx hy
      simp only [Prod.mk.injEq] at hxy
      obtain ⟨hsw, hj2⟩ := hxy
      obtain ⟨hπ, hi2, hj3⟩ := hx
      obtain ⟨hπ', hi2', hj3'⟩ := hy
      simp only [PiT, PMs, Finset.mem_filter, Finset.mem_univ, true_and] at hπ hπ'
      simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and] at hi2 hi2'
      simp only [S3, Finset.mem_filter, Finset.mem_univ, true_and] at hj3 hj3'
      have hπ1 : π i1 = j1 := hπ.2 (i1, j1) (Finset.mem_insert_self _ _)
      have hπ1' : π' i1 = j1 := hπ'.2 (i1, j1) (Finset.mem_insert_self _ _)
      have h12 : i1 ≠ i2 := fun h => hi2.1.1 (h ▸ hi1)
      have h13 : i1 ≠ π.symm j3 := fun h => hj3.2.1 (h ▸ hi1)
      have h23 : i2 ≠ π.symm j3 := fun h => hj3.2.2 (by rw [h]; simp)
      have h12' : i1 ≠ i2' := fun h => hi2'.1.1 (h ▸ hi1)
      have h13' : i1 ≠ π'.symm j3' := fun h => hj3'.2.1 (h ▸ hi1)
      have h23' : i2' ≠ π'.symm j3' := fun h => hj3'.2.2 (by rw [h]; simp)
      have hval := sw_apply π i1 i2 j3 h12 h13 h23
      have hval' := sw_apply π' i1 i2' j3' h12' h13' h23'
      -- recover `j₃`
      have ej3 : j3 = j3' := by
        have a1 := hval i1
        have a2 := hval' i1
        simp only [if_true, Equiv.apply_symm_apply] at a1 a2
        rw [← a1, ← a2, hsw]
      subst ej3
      -- recover `i₂`
      have ei2 : i2 = i2' := by
        have a1 := hval i2
        have a2 := hval' i2'
        simp only [h12.symm, h12'.symm, if_false, if_true, hπ1, hπ1'] at a1 a2
        rw [hsw] at a1
        exact (sw π' i1 i2' j3).injective (a1.trans a2.symm)
      subst ei2
      -- recover `i₃`
      have ei3 : π.symm j3 = π'.symm j3 := by
        have a1 := hval (π.symm j3)
        have a2 := hval' (π'.symm j3)
        simp only [h13.symm, h23.symm, h13'.symm, h23'.symm, if_false, if_true] at a1 a2
        rw [hsw, hj2] at a1
        exact (sw π' i1 i2 j3).injective (a1.trans a2.symm)
      -- recover `π`
      have eπ : π = π' := by
        unfold sw at hsw
        rw [ei3] at hsw
        exact trans_cancel _ _ _ hsw
      subst eπ
      rfl
  have hup' : (Dom.card : ℝ) ≤ M * (PiT (pinGraph Q K τ) T).card := by
    have : (((PiT (pinGraph Q K τ) T) ×ˢ (Finset.univ : Finset (V n ⧸ orth K))).card : ℝ) =
        M * (PiT (pinGraph Q K τ) T).card := by
      rw [Finset.card_product, Finset.card_univ, Nat.cast_mul, card_quot_orth K hK, mul_comm]
    rw [← this]
    exact_mod_cast hup
  -- arithmetic
  have key := hlow.trans hup'
  set a := ((PiT (pinGraph Q K τ) (insert (i1, j1) T)).card : ℝ)
  set b := ((PiT (pinGraph Q K τ) T).card : ℝ)
  have h4 : (4 : ℝ) ^ (r + 1) = 4 * t ^ 2 := by
    rw [htdef, pow_succ, ← pow_mul, mul_comm r 2, pow_mul]; norm_num; ring
  rw [h4]
  have e1 : (X / 2) ^ 2 * a * (4 * t ^ 2 / M) = M * a := by
    rw [hXdef]; field_simp; ring
  calc a = (M * a) / M := by field_simp
    _ = ((X / 2) ^ 2 * a * (4 * t ^ 2 / M)) / M := by rw [e1]
    _ ≤ (M * b * (4 * t ^ 2 / M)) / M := by
        apply div_le_div_of_nonneg_right _ hM.le
        exact mul_le_mul_of_nonneg_right key (by positivity)
    _ = 4 * t ^ 2 / M * b := by field_simp
