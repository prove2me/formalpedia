-- Prove2me | solution 1 for ExtremalForrelation.Nonadaptive.claim_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:10:09.696364+00:00
-- url     : https://prove2.me/submissions/9d21dfac-1988-4ab4-8ed5-02e0befa0fe1

import Mathlib
import Definitions.hex_05.hex_70.Def_ExtremalForrelation_Nonadaptive_Pinning
import Definitions.hex_83.hex_0e.Def_ExtremalForrelation_Nonadaptive_Algorithm
import Theorems.hex_96.hex_9b.Thm_ExtremalForrelation_Nonadaptive_lemma_1
import Theorems.hex_86.hex_6b.Thm_ExtremalForrelation_Nonadaptive_lemma_7

open Classical

namespace ExtremalForrelation.Nonadaptive.Claim1Aux
open ExtremalForrelation.Nonadaptive

lemma rep_mk {n : ℕ} (W : Submodule (ZMod 2) (V n)) (c : V n ⧸ W) :
    Submodule.Quotient.mk (rep W c) = c := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective W c
  have hs : (Finset.univ.filter (fun y : V n => (Submodule.Quotient.mk y : V n ⧸ W) =
      Submodule.Quotient.mk x)).Nonempty := ⟨x, by simp⟩
  have h : minBin (Finset.univ.filter (fun y : V n => (Submodule.Quotient.mk y : V n ⧸ W) =
      Submodule.Quotient.mk x)) ∈ Finset.univ.filter (fun y : V n =>
        (Submodule.Quotient.mk y : V n ⧸ W) = Submodule.Quotient.mk x) := by
    unfold minBin; rw [dif_pos hs]; exact (Finset.exists_min_image _ binVal hs).choose_spec.1
  unfold rep
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
  convert h

lemma dot_add_left {n : ℕ} (a b c : V n) : dot (a + b) c = dot a c + dot b c := by
  simp [dot, add_mul, Finset.sum_add_distrib]

lemma dot_add_right {n : ℕ} (a b c : V n) : dot a (b + c) = dot a b + dot a c := by
  simp [dot, mul_add, Finset.sum_add_distrib]

lemma dot_comm {n : ℕ} (a b : V n) : dot a b = dot b a := by
  unfold dot; exact Finset.sum_congr rfl (fun k _ => mul_comm _ _)

lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by fin_cases a <;> rfl

lemma zmod2_eq_of_add (a b : ZMod 2) (h : a + b = 0) : a = b := by
  have : a = a + (b + b) := by rw [zmod2_add_self, add_zero]
  rw [this, ← add_assoc, h, zero_add]

lemma mk_eq_iff_add_mem {n : ℕ} (W : Submodule (ZMod 2) (V n)) (x y : V n) :
    (Submodule.Quotient.mk x : V n ⧸ W) = Submodule.Quotient.mk y ↔ x + y ∈ W := by
  rw [Submodule.Quotient.eq]
  have : x - y = x + y := by
    funext k; simp only [Pi.sub_apply, Pi.add_apply]
    generalize x k = a; generalize y k = b
    fin_cases a <;> fin_cases b <;> rfl
  rw [this]

/-- `w ↦ ⟨w, z⟩` as a linear form. -/
noncomputable def dotL {n : ℕ} (z : V n) : V n →ₗ[ZMod 2] ZMod 2 where
  toFun w := dot w z
  map_add' a b := dot_add_left a b z
  map_smul' c a := by
    simp only [dot, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun k _ => by ring)

/-- If `⟨u_ℓ, z⟩ = ⟨u_ℓ, z₀⟩` on a basis of `W`, then `⟨w, z⟩ = ⟨w, z₀⟩` for all `w ∈ W`. -/
lemma agree {n : ℕ} (W : Submodule (ZMod 2) (V n)) {t : ℕ} (b : Module.Basis (Fin t) (ZMod 2) W)
    (z z0 : V n) (h : ∀ ℓ, dot ((b ℓ : W) : V n) z = dot ((b ℓ : W) : V n) z0) :
    ∀ w ∈ W, dot w z = dot w z0 := by
  have hL : (dotL (z + z0)).comp W.subtype = 0 := by
    apply b.ext
    intro ℓ
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.zero_apply, dotL,
      LinearMap.coe_mk, AddHom.coe_mk]
    rw [dot_add_right, h ℓ, zmod2_add_self]
  intro w hw
  have := LinearMap.congr_fun hL ⟨w, hw⟩
  simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.zero_apply, dotL,
    LinearMap.coe_mk, AddHom.coe_mk] at this
  rw [dot_add_right] at this
  exact zmod2_eq_of_add _ _ this

/-- `ρ(τ | K) > 0` gives a perfect matching of the pinning graph. -/
lemma exists_compat {n : ℕ} (hn : 4 ∣ n) (Q : Finset (V n)) (K : Submodule (ZMod 2) (V n))
    (hK : Module.finrank (ZMod 2) K = n / 2) (τ : Transcript Q) (hτ : 0 < rhoK Q K τ) :
    ∃ π : (V n ⧸ K) ≃ (V n ⧸ orth K), Compat Q K π τ := by
  by_contra hcon
  push Not at hcon
  have h0 : ∀ π : (V n ⧸ K) ≃ (V n ⧸ orth K), rhoKP Q K π τ = 0 := by
    intro π
    rw [(ExtremalForrelation.Nonadaptive.lemma_7 hn Q K hK π).2.2.2 τ, if_neg (hcon π),
      mul_zero]
  have : rhoK Q K τ = 0 := by
    unfold rhoK uavg
    simp [h0]
  linarith

lemma span_diff_le {n : ℕ} (Q : Finset (V n)) (W : Submodule (ZMod 2) (V n)) (c : V n ⧸ W) :
    Submodule.span (ZMod 2) (diffSet Q W c) ≤ W := by
  rw [Submodule.span_le]
  rintro z ⟨x, _, x', _, hx, hx', rfl⟩
  exact (mk_eq_iff_add_mem W x x').mp (hx.trans hx'.symm)

lemma mem_span_diff {n : ℕ} (Q : Finset (V n)) (W : Submodule (ZMod 2) (V n)) (c : V n ⧸ W)
    (x x' : V n) (hx : x ∈ Q) (hx' : x' ∈ Q) (hxc : Submodule.Quotient.mk x = c)
    (hxc' : Submodule.Quotient.mk x' = c) :
    x + x' ∈ Submodule.span (ZMod 2) (diffSet Q W c) :=
  Submodule.subset_span ⟨x, hx, x', hx', hxc, hxc', rfl⟩

lemma pow_div_mono (M : ℝ) (hM : 0 ≤ M) (t r : ℕ) (htr : t ≤ r) :
    M / 2 ^ r ≤ M / 2 ^ t :=
  div_le_div_of_nonneg_left hM (by positivity) (pow_le_pow_right₀ (by norm_num) htr)

end ExtremalForrelation.Nonadaptive.Claim1Aux

open ExtremalForrelation.Nonadaptive ExtremalForrelation.Nonadaptive.Claim1Aux in
theorem solution {n : ℕ} (hn : 4 ∣ n) (Q : Finset (V n)) (K : Submodule (ZMod 2) (V n))
    (hK : Module.finrank (ZMod 2) K = n / 2) (r : ℕ) (hr : 1 ≤ r) (hgood : IsGood Q r K)
    (τ : Transcript Q) (hτ : 0 < rhoK Q K τ) :
    (∀ C ∈ Fset Q K, (2 : ℝ) ^ (n / 2) / 2 ^ r - Q.card ≤
      ((Finset.univ.filter (fun D : V n ⧸ orth K =>
        D ∉ Gset Q K ∧ pinGraph Q K τ C D)).card : ℝ)) ∧
    (∀ D ∈ Gset Q K, (2 : ℝ) ^ (n / 2) / 2 ^ r - Q.card ≤
      ((Finset.univ.filter (fun C : V n ⧸ K =>
        C ∉ Fset Q K ∧ pinGraph Q K τ C D)).card : ℝ)) := by
  obtain ⟨π, hπ⟩ := exists_compat hn Q K hK τ hτ
  obtain ⟨_, _, L3, _, _, L6⟩ := ExtremalForrelation.Nonadaptive.lemma_1 hn K hK
  have hM : (0 : ℝ) ≤ 2 ^ (n / 2) := by positivity
  have hGq : ((Gset Q K).card : ℝ) ≤ Q.card := by exact_mod_cast Finset.card_image_le
  have hFq : ((Fset Q K).card : ℝ) ≤ Q.card := by exact_mod_cast Finset.card_image_le
  constructor
  · intro C _
    set W := Submodule.span (ZMod 2) (diffSet Q K C) with hW
    have hWK : W ≤ K := span_diff_le Q K C
    have hWr : Module.finrank (ZMod 2) W ≤ r := hgood.1 C
    set t := Module.finrank (ZMod 2) W
    let b := Module.finBasis (ZMod 2) W
    let u : Fin t → V n := fun ℓ => ((b ℓ : W) : V n)
    have huK : ∀ ℓ, u ℓ ∈ K := fun ℓ => hWK (b ℓ).2
    have hli : LinearIndependent (ZMod 2) u :=
      b.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
    set y0 := rep (orth K) (π C)
    let bb : Fin t → ZMod 2 := fun ℓ => dot (u ℓ) y0
    have hcard := L3 t u huK hli bb
    set S := Finset.univ.filter (fun D : V n ⧸ orth K =>
      ∀ ℓ, ∀ y : V n, Submodule.Quotient.mk y = D → dot (u ℓ) y = bb ℓ) with hS
    have hsub : S.filter (fun D => D ∉ Gset Q K) ⊆ Finset.univ.filter (fun D : V n ⧸ orth K =>
        D ∉ Gset Q K ∧ pinGraph Q K τ C D) := by
      intro D hD
      simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hD ⊢
      obtain ⟨hDS, hDG⟩ := hD
      refine ⟨hDG, ?_, ?_⟩
      · intro x hx x' hx' hxC hx'C y hy
        have h0 := (hπ C).1 x hx x' hx' hxC hx'C y0 (rep_mk _ _)
        rw [h0]
        have hag := agree W b y y0 (fun ℓ => hDS ℓ y hy)
        exact (hag (x + x') (mem_span_diff Q K C x x' hx hx' hxC hx'C)).symm
      · intro y hy _ _ hyD
        exact absurd (Finset.mem_image.mpr ⟨y, hy, hyD⟩) hDG
    have hsplit := Finset.card_filter_add_card_filter_not (s := S) (fun D => D ∉ Gset Q K)
    have hG' : (S.filter (fun D => ¬ (D ∉ Gset Q K))).card ≤ (Gset Q K).card := by
      apply Finset.card_le_card
      intro D hD
      simp only [Finset.mem_filter, not_not] at hD
      exact hD.2
    have h1 : ((S.filter (fun D => D ∉ Gset Q K)).card : ℝ) ≤
        ((Finset.univ.filter (fun D : V n ⧸ orth K =>
          D ∉ Gset Q K ∧ pinGraph Q K τ C D)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have h2 : (S.card : ℝ) = (S.filter (fun D => D ∉ Gset Q K)).card +
        (S.filter (fun D => ¬ (D ∉ Gset Q K))).card := by exact_mod_cast hsplit.symm
    have h3 : ((S.filter (fun D => ¬ (D ∉ Gset Q K))).card : ℝ) ≤ (Gset Q K).card := by
      exact_mod_cast hG'
    have h4 := pow_div_mono _ hM t r hWr
    linarith
  · intro D _
    set W := Submodule.span (ZMod 2) (diffSet Q (orth K) D) with hW
    have hWK : W ≤ orth K := span_diff_le Q (orth K) D
    have hWr : Module.finrank (ZMod 2) W ≤ r := hgood.2 D
    set t := Module.finrank (ZMod 2) W
    let b := Module.finBasis (ZMod 2) W
    let u : Fin t → V n := fun ℓ => ((b ℓ : W) : V n)
    have huK : ∀ ℓ, u ℓ ∈ orth K := fun ℓ => hWK (b ℓ).2
    have hli : LinearIndependent (ZMod 2) u :=
      b.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
    set x0 := rep K (π.symm D)
    let bb : Fin t → ZMod 2 := fun ℓ => dot (u ℓ) x0
    have hcard := L6 t u huK hli bb
    set S := Finset.univ.filter (fun C : V n ⧸ K =>
      ∀ ℓ, ∀ x : V n, Submodule.Quotient.mk x = C → dot (u ℓ) x = bb ℓ) with hS
    have hπD : pinGraph Q K τ (π.symm D) D := by
      have := hπ (π.symm D); rwa [Equiv.apply_symm_apply] at this
    have hsub : S.filter (fun C => C ∉ Fset Q K) ⊆ Finset.univ.filter (fun C : V n ⧸ K =>
        C ∉ Fset Q K ∧ pinGraph Q K τ C D) := by
      intro C hC
      simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hC ⊢
      obtain ⟨hCS, hCF⟩ := hC
      refine ⟨hCF, ?_, ?_⟩
      · intro x hx _ _ hxC
        exact absurd (Finset.mem_image.mpr ⟨x, hx, hxC⟩) hCF
      · intro y hy y' hy' hyD hy'D x hx
        have h0 := hπD.2 y hy y' hy' hyD hy'D x0 (rep_mk _ _)
        rw [h0, dot_comm x0, dot_comm x]
        have hag := agree W b x x0 (fun ℓ => hCS ℓ x hx)
        exact (hag (y + y') (mem_span_diff Q (orth K) D y y' hy hy' hyD hy'D)).symm
    have hsplit := Finset.card_filter_add_card_filter_not (s := S) (fun C => C ∉ Fset Q K)
    have hF' : (S.filter (fun C => ¬ (C ∉ Fset Q K))).card ≤ (Fset Q K).card := by
      apply Finset.card_le_card
      intro C hC
      simp only [Finset.mem_filter, not_not] at hC
      exact hC.2
    have h1 : ((S.filter (fun C => C ∉ Fset Q K)).card : ℝ) ≤
        ((Finset.univ.filter (fun C : V n ⧸ K =>
          C ∉ Fset Q K ∧ pinGraph Q K τ C D)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have h2 : (S.card : ℝ) = (S.filter (fun C => C ∉ Fset Q K)).card +
        (S.filter (fun C => ¬ (C ∉ Fset Q K))).card := by exact_mod_cast hsplit.symm
    have h3 : ((S.filter (fun C => ¬ (C ∉ Fset Q K))).card : ℝ) ≤ (Fset Q K).card := by
      exact_mod_cast hF'
    have h4 := pow_div_mono _ hM t r hWr
    linarith
