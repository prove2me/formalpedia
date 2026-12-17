-- Prove2me | solution 1 for OptDQI.corollary_E_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:38:11.999775+00:00
-- url     : https://prove2.me/submissions/401f2e58-736a-4086-ab6f-db3ed5457602

import Mathlib
import Definitions.hex_7a.hex_64.Def_OptDQI_Bent
import Theorems.hex_3e.hex_18.Thm_OptDQI_lemma_E_4

open OptDQI
namespace CorE2Aux

/-- A nonempty affine subspace of `V m` over `𝔽₂` has `2 ^ dim` points. -/
lemma ncard_affine {m : ℕ} (B : AffineSubspace (ZMod 2) (V m)) (hB : (B : Set (V m)).Nonempty) :
    (B : Set (V m)).ncard = 2 ^ Module.finrank (ZMod 2) B.direction := by
  obtain ⟨p, hp⟩ := hB
  have h1 : (B : Set (V m)) = (fun v => v + p) '' (B.direction : Set (V m)) := by
    ext u
    constructor
    · intro hu
      refine ⟨u - p, ?_, sub_add_cancel u p⟩
      have := AffineSubspace.vsub_mem_direction hu hp
      simpa [vsub_eq_sub] using this
    · rintro ⟨v, hv, rfl⟩
      have := AffineSubspace.vadd_mem_of_mem_direction hv hp
      simpa [vadd_eq_add] using this
  rw [h1, Set.ncard_image_of_injective _ (add_left_injective p), ← Nat.card_coe_set_eq]
  have := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := B.direction)
  rw [Nat.card_zmod] at this
  exact this

/-- A submodule of `V m` over `𝔽₂` has `2 ^ dim` points. -/
lemma ncard_submodule {m : ℕ} (W : Submodule (ZMod 2) (V m)) :
    (W : Set (V m)).ncard = 2 ^ Module.finrank (ZMod 2) W := by
  rw [← Nat.card_coe_set_eq]
  have := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := W)
  rw [Nat.card_zmod] at this
  exact this

end CorE2Aux

open CorE2Aux in
theorem solution (e k : ℕ) (he : 1 ≤ e) (hk : 1 < k)
    (hB : ∀ B : AffineSubspace (ZMod 2) (V (k - 1)), (B : Set (V (k - 1))).Nonempty →
      (Module.finrank (ZMod 2) B.direction = e ∨ Module.finrank (ZMod 2) B.direction = e + 1) →
      ((((B : Set (V (k - 1))) ∩ Sset (k - 1)).ncard : ℝ) ≤
        (2 : ℝ) ^ ((Module.finrank (ZMod 2) B.direction : ℤ) - 1) + (2 : ℝ) ^ ((k : ℤ) - 3)))
    (a b c : V (k - 1)) (W : Submodule (ZMod 2) (V (k - 1)))
    (hW : Module.finrank (ZMod 2) W = e)
    (hdisj : Pairwise fun i j : Fin 4 =>
      Disjoint (![AffineSubspace.mk' a W, AffineSubspace.mk' (a + b) W, AffineSubspace.mk' (a + c) W,
          AffineSubspace.mk' (a + b + c) W] i : Set (V (k - 1)))
        (![AffineSubspace.mk' a W, AffineSubspace.mk' (a + b) W, AffineSubspace.mk' (a + c) W,
          AffineSubspace.mk' (a + b + c) W] j : Set (V (k - 1)))) :
    ((((AffineSubspace.mk' a W : Set (V (k - 1))) ∩ Sset (k - 1)).ncard : ℝ) +
        (((AffineSubspace.mk' (a + b) W : Set (V (k - 1))) ∩ Sset (k - 1)).ncard : ℝ) +
        (((AffineSubspace.mk' (a + c) W : Set (V (k - 1))) ∩ Sset (k - 1)).ncard : ℝ) +
        (((AffineSubspace.mk' (a + b + c) W : Set (V (k - 1))) ∩ Rset (k - 1)).ncard : ℝ)) ≤
      (2 : ℝ) ^ (e + 1) + (2 : ℝ) ^ ((k : ℤ) - 2) := by
  obtain ⟨B₁, B₂, -, h33, hsum⟩ := lemma_E_4 (k - 1) (by omega) a b c W hdisj
  rw [ncard_submodule, hW, ← pow_succ'] at hsum
  have h2k3 : (2 : ℝ) ^ ((k : ℤ) - 3) = (2 : ℝ) ^ k / 8 := by
    rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]; norm_num
  have h2k2 : (2 : ℝ) ^ ((k : ℤ) - 2) = (2 : ℝ) ^ k / 4 := by
    rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]; norm_num
  have hpk : (0 : ℝ) < 2 ^ k := by positivity
  have hpe : (0 : ℝ) < 2 ^ (e + 1) := by positivity
  have htot : ((((AffineSubspace.mk' a W : Set (V (k - 1))) ∩ Sset (k - 1)).ncard : ℝ) +
        (((AffineSubspace.mk' (a + b) W : Set (V (k - 1))) ∩ Sset (k - 1)).ncard : ℝ) +
        (((AffineSubspace.mk' (a + c) W : Set (V (k - 1))) ∩ Sset (k - 1)).ncard : ℝ) +
        (((AffineSubspace.mk' (a + b + c) W : Set (V (k - 1))) ∩ Rset (k - 1)).ncard : ℝ)) =
      ((B₁ : Set (V (k - 1))).ncard : ℝ) + 2 * (((B₂ : Set (V (k - 1))) ∩ Sset (k - 1)).ncard : ℝ) := by
    exact_mod_cast h33
  rw [htot, h2k2]
  have hsumR : ((B₁ : Set (V (k - 1))).ncard : ℝ) + ((B₂ : Set (V (k - 1))).ncard : ℝ) = 2 ^ (e + 1) := by
    exact_mod_cast hsum
  by_cases hB2 : (B₂ : Set (V (k - 1))).Nonempty
  · by_cases hB1 : (B₁ : Set (V (k - 1))).Nonempty
    · -- both nonempty: both have dimension `e`
      rw [ncard_affine B₁ hB1] at hsum hsumR
      rw [ncard_affine B₂ hB2] at hsum hsumR
      set d₁ := Module.finrank (ZMod 2) B₁.direction with hd₁
      set d₂ := Module.finrank (ZMod 2) B₂.direction with hd₂
      have hd1lt : d₁ < e + 1 := by
        by_contra h
        have : 2 ^ (e + 1) ≤ 2 ^ d₁ := Nat.pow_le_pow_right (by norm_num) (by omega)
        have : 0 < 2 ^ d₂ := by positivity
        omega
      have hd2lt : d₂ < e + 1 := by
        by_contra h
        have : 2 ^ (e + 1) ≤ 2 ^ d₂ := Nat.pow_le_pow_right (by norm_num) (by omega)
        have : 0 < 2 ^ d₁ := by positivity
        omega
      have hd1 : d₁ = e := by
        by_contra h
        have h1 : 2 ^ d₁ ≤ 2 ^ (e - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        have h2 : 2 ^ d₂ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) (by omega)
        have h3 : 2 ^ (e + 1) = 2 * 2 ^ e := by rw [pow_succ']
        have h4 : 2 ^ e = 2 * 2 ^ (e - 1) := by
          rw [← pow_succ']; congr 1; omega
        have h5 : 0 < 2 ^ (e - 1) := by positivity
        omega
      have hd2 : d₂ = e := by
        have h3 : 2 ^ (e + 1) = 2 * 2 ^ e := by rw [pow_succ']
        rw [hd1] at hsum
        have : 2 ^ d₂ = 2 ^ e := by omega
        exact Nat.pow_right_injective (le_refl 2) this
      have hb := hB B₂ hB2 (Or.inl hd2)
      rw [← hd₂, hd2, h2k3] at hb
      have hz : (2 : ℝ) ^ ((e : ℤ) - 1) * 4 = 2 ^ (e + 1) := by
        rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, pow_succ]; field_simp; ring
      have hB1v : ((B₁ : Set (V (k - 1))).ncard : ℝ) = 2 ^ (e + 1) / 2 := by
        rw [ncard_affine B₁ hB1, ← hd₁, hd1, pow_succ]
        push_cast; ring
      rw [hB1v]
      nlinarith
    · -- `B₁ = ∅`, so `B₂` has dimension `e + 1`
      have hB1e : (B₁ : Set (V (k - 1))) = ∅ := Set.not_nonempty_iff_eq_empty.mp hB1
      rw [hB1e, Set.ncard_empty] at hsum
      rw [ncard_affine B₂ hB2] at hsum
      have hd2 : Module.finrank (ZMod 2) B₂.direction = e + 1 :=
        Nat.pow_right_injective (le_refl 2) (by beta_reduce; omega)
      have hb := hB B₂ hB2 (Or.inr hd2)
      rw [hd2, h2k3] at hb
      have hz : (2 : ℝ) ^ (((e + 1 : ℕ) : ℤ) - 1) * 2 = 2 ^ (e + 1) := by
        rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]; field_simp
      rw [hB1e, Set.ncard_empty]
      push_cast
      nlinarith
  · -- `B₂ = ∅`
    have hB2e : (B₂ : Set (V (k - 1))) = ∅ := Set.not_nonempty_iff_eq_empty.mp hB2
    rw [hB2e, Set.empty_inter, Set.ncard_empty]
    rw [hB2e, Set.ncard_empty] at hsumR
    push_cast
    nlinarith
