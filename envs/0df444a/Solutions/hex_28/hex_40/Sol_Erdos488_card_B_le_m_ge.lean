-- Prove2me | solution 1 for Erdos488.card_B_le_m_ge
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:40:23.6+00:00
-- url     : https://prove2.me/submissions/41a961cc-8fc4-4ce7-958c-75a052f72042

import Mathlib
import Definitions.hex_37.hex_7a.Def_E488_Counting
import Theorems.hex_ed.hex_30.Thm_Erdos488_totient_Pr
import Theorems.hex_8a.hex_f4.Thm_Erdos488_exists_dvd_window

section
open Finset Filter Topology

open scoped Classical

namespace Erdos488

lemma prime_lt_of_mem_S {u p : ℕ} (hu : u ∈ S) (hp : p.Prime) (hpu : p ∣ u) : p < 62 :=
  Nat.mem_smoothNumbers'.1 hu p hp hpu

lemma pos_of_mem_S {u : ℕ} (hu : u ∈ S) : 0 < u :=
  Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_smoothNumbers hu)

end Erdos488
end

section
open Finset

open scoped Classical

namespace Erdos488

lemma Pr_pos : 0 < Pr := prod_pos fun _ hp => (Nat.mem_primesBelow.1 hp).2.pos

/-- Counting integers coprime to `a` in `c` consecutive blocks of length `a`. -/
lemma card_coprime_Ico (a n c : ℕ) : #{x ∈ Ico n (n + a * c) | a.Coprime x} = c * Nat.totient a := by
  induction c with
  | zero => simp
  | succ c ih =>
    have h1 : n + a * (c + 1) = n + a * c + a := by ring
    rw [h1, ← Ico_union_Ico_eq_Ico (by omega : n ≤ n + a * c) (by omega), filter_union,
      card_union_of_disjoint (disjoint_filter_filter (Ico_disjoint_Ico_consecutive _ _ _)), ih,
      Nat.filter_coprime_Ico_eq_totient]
    ring

lemma coprime_of_mem_S {u j : ℕ} (hu : u ∈ S) (hj : Pr.Coprime j) : u.Coprime j := by
  apply Nat.coprime_of_dvd
  intro q hq hqu hqj
  have hqP : q ∣ Pr :=
    dvd_prod_of_mem _ (Nat.mem_primesBelow.2 ⟨prime_lt_of_mem_S hu hq hqu, hq⟩)
  exact hq.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hj hqP hqj)

lemma card_Su {u : ℕ} (hu : 0 < u) (c : ℕ) : #(Su u c) = c * Nat.totient Pr := by
  rw [Su, card_image_of_injective _ (mul_right_injective₀ hu.ne'), card_coprime_Ico]

lemma disjoint_Su {u u' : ℕ} (hu : u ∈ S) (hu' : u' ∈ S) (h : u ≠ u') (c c' : ℕ) :
    Disjoint (Su u c) (Su u' c') := by
  rw [disjoint_left]
  intro k hk hk'
  simp only [Su, mem_image, mem_filter] at hk hk'
  obtain ⟨j, ⟨-, hj⟩, rfl⟩ := hk
  obtain ⟨j', ⟨-, hj'⟩, hjj⟩ := hk'
  apply h
  apply Nat.dvd_antisymm
  · exact (coprime_of_mem_S hu hj').dvd_of_dvd_mul_right ⟨j, hjj⟩
  · exact (coprime_of_mem_S hu' hj).dvd_of_dvd_mul_right ⟨j', hjj.symm⟩

section window

variable (T : ℕ)

end window

end Erdos488
end

open Finset
open scoped Classical
open Erdos488
variable (T : ℕ)
theorem solution (hT : 1 ≤ T) {U : Finset ℕ} (hU : ∀ u ∈ U, u ∈ S ∧ T < u) :
    (mval T U : ℝ) * W * ∑ u ∈ U, (1 / (u : ℝ)) ≤
      #{k ∈ Icc 1 (mval T U) | k ∈ Bset (Aset T)} := by
  set m := mval T U
  have hdvd : ∀ u ∈ U, u * Pr ∣ m := by
    intro u hu
    have : u * Pr ∣ Pr * ∏ u ∈ U, u :=
      (mul_comm Pr u) ▸ Nat.mul_dvd_mul_left Pr (dvd_prod_of_mem _ hu)
    exact this.trans ⟨67 * T - 1 + 1, by simp only [m, mval]; ring⟩
  let c : ℕ → ℕ := fun u => m / (u * Pr)
  have hsub : U.biUnion (fun u => Su u (c u)) ⊆ {k ∈ Icc 1 m | k ∈ Bset (Aset T)} := by
    intro k hk
    simp only [mem_biUnion, Su, mem_image, mem_filter, mem_Ico] at hk
    obtain ⟨u, hu, j, ⟨⟨hj1, hj2⟩, -⟩, rfl⟩ := hk
    obtain ⟨huS, hTu⟩ := hU u hu
    have hu0 := pos_of_mem_S huS
    have hm : u * (Pr * c u) = m := by
      rw [← mul_assoc]; exact Nat.mul_div_cancel' (hdvd u hu)
    obtain ⟨d, hdu, hTd, hd61⟩ := exists_dvd_window huS hT hTu
    simp only [mem_filter, mem_Icc, Bset, Aset, mem_Ioc, Set.mem_ofPred_eq]
    refine ⟨⟨Nat.one_le_iff_ne_zero.2 (by positivity), ?_⟩, Nat.one_le_iff_ne_zero.2 (by positivity),
      d, ⟨⟨hTd, by omega⟩, Nat.mem_smoothNumbers_of_dvd huS hdu⟩, hdu.trans (dvd_mul_right _ _)⟩
    rw [← hm]
    exact Nat.mul_le_mul_left u (by omega)
  have hcard : #(U.biUnion (fun u => Su u (c u))) = ∑ u ∈ U, c u * Nat.totient Pr := by
    rw [card_biUnion]
    · exact sum_congr rfl fun u hu => card_Su (pos_of_mem_S (hU u hu).1) _
    · intro u hu u' hu' huu'
      exact disjoint_Su (hU u hu).1 (hU u' hu').1 huu' _ _
  have hle := card_le_card hsub
  rw [hcard] at hle
  calc (m : ℝ) * W * ∑ u ∈ U, (1 / (u : ℝ)) = ∑ u ∈ U, ((c u * Nat.totient Pr : ℕ) : ℝ) := by
        rw [mul_sum]
        refine sum_congr rfl fun u hu => ?_
        have hu0 : (u : ℝ) ≠ 0 := by exact_mod_cast (pos_of_mem_S (hU u hu).1).ne'
        have hP : (Pr : ℝ) ≠ 0 := by exact_mod_cast Pr_pos.ne'
        rw [Nat.cast_mul, totient_Pr, Nat.cast_div (hdvd u hu) (by push_cast; positivity)]
        push_cast
        field_simp
    _ ≤ _ := by rw [← Nat.cast_sum]; exact_mod_cast hle
