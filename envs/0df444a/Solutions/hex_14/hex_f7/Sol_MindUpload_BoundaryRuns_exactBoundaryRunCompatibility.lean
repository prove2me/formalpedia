-- Prove2me | solution 1 for MindUpload.BoundaryRuns.exactBoundaryRunCompatibility
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-09T18:27:08.668054+00:00
-- url     : https://prove2.me/submissions/d1e9250b-5ea8-42c1-bafc-15e219ae85bd

import Mathlib.Data.Nat.Init
import Mathlib.Data.List.Basic
import Mathlib.Algebra.BigOperators.Group.List.Defs
import Mathlib.Tactic.Ring

namespace BoundaryRunsAux10

def UniformBoundaryAux10 (runs lo hi count : ℕ) (xs : List ℕ) : Prop :=
  xs.length = runs ∧ xs.sum = count ∧ ∀ x ∈ xs, lo ≤ x ∧ x ≤ hi

def CompatibleBoundaryAux10 (r ones zeros a A b B L R : ℕ) : Prop :=
  ∃ (on interior : List ℕ) (first last : ℕ),
    UniformBoundaryAux10 r a A ones on ∧ UniformBoundaryAux10 (r-1) b B interior.sum interior ∧
    1 ≤ first ∧ first ≤ L ∧ 1 ≤ last ∧ last ≤ R ∧
    first + interior.sum + last = zeros

end BoundaryRunsAux10

open BoundaryRunsAux10

private lemma sum_bounds_of_forall_mem {lo hi : ℕ} :
    ∀ xs : List ℕ, (∀ x ∈ xs, lo ≤ x ∧ x ≤ hi) →
      xs.length * lo ≤ xs.sum ∧ xs.sum ≤ xs.length * hi := by
  intro xs
  induction xs with
  | nil =>
      intro _
      simp
  | cons y ys ih =>
      intro h
      have hy := h y (by simp)
      have hys := ih (fun x hx => h x (List.mem_cons_of_mem y hx))
      have hlenlo : (y :: ys).length * lo = ys.length * lo + lo := by
        simp only [List.length_cons]
        ring
      have hlenhi : (y :: ys).length * hi = ys.length * hi + hi := by
        simp only [List.length_cons]
        ring
      simp only [List.sum_cons]
      omega

private lemma uniform_exists_boundary :
    ∀ (n lo hi count : ℕ), lo ≤ hi → n * lo ≤ count → count ≤ n * hi →
      ∃ xs : List ℕ, xs.length = n ∧ xs.sum = count ∧
        ∀ x ∈ xs, lo ≤ x ∧ x ≤ hi := by
  intro n
  induction n with
  | zero =>
      intro lo hi count _hlohi _hlo hhi
      have hcount : count = 0 := by
        have h0 : count ≤ 0 := by simpa using hhi
        omega
      subst hcount
      exact ⟨[], rfl, rfl, by simp⟩
  | succ n ih =>
      intro lo hi count hlohi hlo hhi
      set e := count - (n + 1) * lo with he_def
      set x := lo + min (hi - lo) e with hx_def
      have hsucc_lo : (n + 1) * lo = n * lo + lo := by ring
      have hsucc_hi : (n + 1) * hi = n * hi + hi := by ring
      have h1 : lo + (hi - lo) = hi := Nat.add_sub_cancel' hlohi
      have hdecomp_hi : (n + 1) * hi = (n + 1) * lo + (n + 1) * (hi - lo) := by
        calc (n + 1) * hi = (n + 1) * (lo + (hi - lo)) := by rw [h1]
          _ = (n + 1) * lo + (n + 1) * (hi - lo) := by ring
      have hdecomp_n : n * hi = n * lo + n * (hi - lo) := by
        calc n * hi = n * (lo + (hi - lo)) := by rw [h1]
          _ = n * lo + n * (hi - lo) := by ring
      have hprod : (n + 1) * (hi - lo) = n * (hi - lo) + (hi - lo) := by ring
      have hmin_le : min (hi - lo) e ≤ hi - lo := min_le_left _ _
      have hmin_le_e : min (hi - lo) e ≤ e := min_le_right _ _
      have hx_lo : lo ≤ x := by omega
      have hx_hi : x ≤ hi := by omega
      have hx_le_count : x ≤ count := by omega
      have htail_lo : n * lo ≤ count - x := by
        by_cases he : e ≤ hi - lo
        · have hmin : min (hi - lo) e = e := min_eq_right he
          omega
        · have hle : hi - lo ≤ e := by omega
          have hmin : min (hi - lo) e = hi - lo := min_eq_left hle
          omega
      have htail_hi : count - x ≤ n * hi := by
        by_cases he : e ≤ hi - lo
        · have hmin : min (hi - lo) e = e := min_eq_right he
          omega
        · have hle : hi - lo ≤ e := by omega
          have hmin : min (hi - lo) e = hi - lo := min_eq_left hle
          omega
      obtain ⟨xt, hlen, hsum, hmem⟩ :=
        ih lo hi (count - x) hlohi htail_lo htail_hi
      refine ⟨x :: xt, ?_, ?_, ?_⟩
      · simp [List.length_cons, hlen]
      · simp only [List.sum_cons, hsum]
        omega
      · intro y hy
        rw [List.mem_cons] at hy
        rcases hy with rfl | hy
        · exact ⟨hx_lo, hx_hi⟩
        · exact hmem y hy

private lemma exists_first_last_boundary {T L R : ℕ}
    (hL : 1 ≤ L) (hR : 1 ≤ R) (hlo : 2 ≤ T) (hhi : T ≤ L + R) :
    ∃ first last : ℕ, 1 ≤ first ∧ first ≤ L ∧ 1 ≤ last ∧ last ≤ R ∧
      first + last = T := by
  by_cases hcase : T - 1 ≤ L
  · refine ⟨T - 1, 1, by omega, hcase, le_refl 1, hR, by omega⟩
  · have hle : L ≤ T - 1 := by omega
    refine ⟨L, T - L, hL, le_refl L, by omega, by omega, by omega⟩

theorem solution (r ones zeros a A b B L R : ℕ)
    (hr : 1 ≤ r) (_ha : 1 ≤ a) (_hb : 1 ≤ b) (hA : a ≤ A)
    (hB : b ≤ B) (hL : 1 ≤ L) (hR : 1 ≤ R) :
    CompatibleBoundaryAux10 r ones zeros a A b B L R ↔
      (r * a ≤ ones ∧ ones ≤ r * A) ∧
      (2 + (r - 1) * b ≤ zeros ∧ zeros ≤ L + (r - 1) * B + R) := by
  constructor
  · intro hcomp
    unfold CompatibleBoundaryAux10 at hcomp
    obtain ⟨on, interior, first, last, hon, hinter, hf1, hfL, hl1, hlR, hzeros⟩ :=
      hcomp
    unfold UniformBoundaryAux10 at hon hinter
    obtain ⟨hlen_on, hsum_on, hmem_on⟩ := hon
    obtain ⟨hlen_int, _hsum_int, hmem_int⟩ := hinter
    have hon_bounds := sum_bounds_of_forall_mem on hmem_on
    have hint_bounds := sum_bounds_of_forall_mem interior hmem_int
    rw [hlen_on, hsum_on] at hon_bounds
    rw [hlen_int] at hint_bounds
    refine ⟨⟨hon_bounds.1, hon_bounds.2⟩, ⟨?_, ?_⟩⟩ <;> omega
  · intro h
    obtain ⟨⟨hones_lo, hones_hi⟩, ⟨hzeros_lo, hzeros_hi⟩⟩ := h
    have hbB : (r - 1) * b ≤ (r - 1) * B := Nat.mul_le_mul_left (r - 1) hB
    set S := min ((r - 1) * B) (zeros - 2) with hS_def
    have hS_lo : (r - 1) * b ≤ S := le_min hbB (by omega)
    have hS_hi : S ≤ (r - 1) * B := min_le_left _ _
    have hS_le : S ≤ zeros - 2 := min_le_right _ _
    have hT_lo : 2 ≤ zeros - S := by omega
    have hT_hi : zeros - S ≤ L + R := by
      by_cases hcase : zeros - 2 ≤ (r - 1) * B
      · have hSeq : S = zeros - 2 := min_eq_right hcase
        omega
      · have hle : (r - 1) * B ≤ zeros - 2 := by omega
        have hSeq : S = (r - 1) * B := min_eq_left hle
        omega
    obtain ⟨first, last, hf1, hfL, hl1, hlR, hfl⟩ :=
      exists_first_last_boundary hL hR hT_lo hT_hi
    obtain ⟨on, hon_len, hon_sum, hon_mem⟩ :=
      uniform_exists_boundary r a A ones hA hones_lo hones_hi
    obtain ⟨interior, hint_len, hint_sum, hint_mem⟩ :=
      uniform_exists_boundary (r - 1) b B S hB hS_lo hS_hi
    unfold CompatibleBoundaryAux10
    refine ⟨on, interior, first, last, ?_, ?_, hf1, hfL, hl1, hlR, ?_⟩
    · exact ⟨hon_len, hon_sum, hon_mem⟩
    · exact ⟨hint_len, rfl, hint_mem⟩
    · omega
