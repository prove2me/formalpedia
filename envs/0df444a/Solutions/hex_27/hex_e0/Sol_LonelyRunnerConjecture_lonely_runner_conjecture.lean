-- Prove2me | solution 1 for LonelyRunnerConjecture.lonely_runner_conjecture
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-28T23:17:13.701419+00:00
-- url     : https://prove2.me/submissions/95e51639-06ed-473e-be15-5512fe5cef20
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_95.hex_4b.Thm_LonelyRunnerConjecture_mss_finite_checking
import Theorems.hex_a6.hex_f9.Thm_LonelyRunnerConjecture_classical_small_cases
import Theorems.hex_19.hex_9c.Thm_LonelyRunnerConjecture_rosenfeld_eight_runners
import Theorems.hex_db.hex_43.Thm_LonelyRunnerConjecture_trakulthongchai_nine_ten
import Theorems.hex_7b.hex_ad.Thm_LonelyRunnerConjecture_eleven_twelve_thirteen
import Theorems.hex_47.hex_73.Thm_LonelyRunnerConjecture_primitive_endpoint_certificate

set_option autoImplicit false

open LonelyRunnerConjecture

/-- Convert the two endpoint-inclusive residue inequalities to a circular distance. -/
private lemma gap_of_residue (a v b D : ℕ) (hD : 0 < D)
    (hlo : b ≤ a * v % D) (hhi : a * v % D + b ≤ D) :
    (b : ℝ) / D ≤ distToNearestInt ((a : ℝ) / D * (v : ℝ)) := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have heq : (a : ℝ) / D * v = ((a * v : ℕ) : ℝ) / D := by push_cast; ring
  rw [heq, distToNearestInt, Int.fract_div_natCast_eq_div_natCast_mod]
  apply le_min
  · exact (div_le_div_iff_of_pos_right hD').2 (by exact_mod_cast hlo)
  · apply le_sub_iff_add_le.mpr
    rw [← add_div, div_le_one hD']
    rw [add_comm]
    exact_mod_cast hhi

/-- A denominator missed by every speed gives a common time immediately. -/
private lemma gap_of_missing_divisor {n d : ℕ} (hd : 2 ≤ d) (hdn : d ≤ n + 1)
    (v : Fin n → ℕ) (hmiss : ∀ i, ¬ d ∣ v i) :
    ∃ t : ℝ, ∀ i, (1 : ℝ) / (n + 1 : ℝ) ≤ distToNearestInt (t * (v i : ℝ)) := by
  refine ⟨1 / (d : ℝ), fun i => ?_⟩
  have hdpos : 0 < d := by omega
  have hlow : 1 ≤ v i % d := Nat.pos_of_ne_zero (fun h => hmiss i (Nat.dvd_of_mod_eq_zero h))
  have hhigh := Nat.mod_lt (v i) hdpos
  have hgap := gap_of_residue 1 (v i) 1 d hdpos (by simpa using hlow)
    (by simpa using (show v i % d + 1 ≤ d by omega))
  have hdR : (0 : ℝ) < d := by exact_mod_cast hdpos
  exact (one_div_le_one_div_of_le hdR (by exact_mod_cast hdn)).trans (by simpa using hgap)

private lemma small_runners (n : ℕ) (hn : n ≤ 12) : LRC n := by
  by_cases h : n ≤ 6
  · exact classical_small_cases n h
  obtain rfl | rfl | rfl | rfl | rfl | rfl :
      n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 := by omega
  · exact rosenfeld_eight_runners
  · exact trakulthongchai_nine_ten.1
  · exact trakulthongchai_nine_ten.2
  · exact eleven_twelve_thirteen.1
  · exact eleven_twelve_thirteen.2.1
  · exact eleven_twelve_thirteen.2.2

theorem solution : ∀ k : ℕ, LonelyRunnerConjecture.LRC k := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hsmall : n ≤ 12
    · exact small_runners n hsmall
    have hn : 13 ≤ n := by omega
    intro S hcard hpos
    classical
    let v := S.orderEmbOfFin hcard
    let g := Finset.univ.gcd (fun i => v i)
    let w : Fin n → ℕ := fun i => v i / g
    have hvpos (i : Fin n) : 0 < v i := hpos _ (S.orderEmbOfFin_mem hcard i)
    have hdvd (i : Fin n) : g ∣ v i := Finset.gcd_dvd (f := fun j => v j) (Finset.mem_univ i)
    let first : Fin n := ⟨0, by omega⟩
    have hg : 0 < g := Nat.pos_of_dvd_of_pos (hdvd first) (hvpos first)
    have hscale (i : Fin n) : w i * g = v i := Nat.div_mul_cancel (hdvd i)
    have hwpos (i : Fin n) : 0 < w i := Nat.div_pos (Nat.le_of_dvd (hvpos i) (hdvd i)) hg
    have hworder : StrictMono w := by
      intro i j hij
      by_contra! hle
      have h := Nat.mul_le_mul_right g hle
      rw [hscale j, hscale i] at h
      exact (not_le_of_gt (v.strictMono hij)) h
    have hwgcd : Finset.univ.gcd w = 1 :=
      Finset.gcd_div_eq_one (f := fun i => v i) (Finset.mem_univ first) (hvpos first).ne'
    obtain ⟨t, ht⟩ : ∃ t : ℝ, ∀ i, (1 : ℝ) / (n + 1 : ℝ) ≤ distToNearestInt (t * (w i : ℝ)) := by
      by_cases hlarge : Nat.choose (n + 1) 2 ^ (n - 1) <
          ∑ A ∈ (Finset.univ : Finset (Fin n)).powerset, A.gcd w
      · exact mss_finite_checking n (by omega) (ih (n - 1) (by omega)) w hwpos hwgcd hlarge
      by_cases hdiv : ∀ d : ℕ, 2 ≤ d → d ≤ n + 1 → ∃ i, d ∣ w i
      · obtain ⟨j, a, ha⟩ := primitive_endpoint_certificate n hn w hwpos hworder hwgcd
          (le_of_not_gt hlarge) hdiv
        let D := (n + 1) * w j
        let A := (n + 1) * a.val + 1
        have hD : 0 < D := Nat.mul_pos (Nat.succ_pos n) (hwpos j)
        have hwR : (w j : ℝ) ≠ 0 := by exact_mod_cast (hwpos j).ne'
        have hden : (w j : ℝ) / (D : ℝ) = 1 / (n + 1 : ℝ) := by
          dsimp [D]; push_cast; field_simp
        refine ⟨(A : ℝ) / D, fun i => ?_⟩
        have lo : w j ≤ A * w i % D := (ha i).1
        have hi : A * w i % D ≤ n * w j := (ha i).2
        have hi' : A * w i % D + w j ≤ D := by
          simpa [D, Nat.succ_mul] using Nat.add_le_add_right hi (w j)
        rw [← hden]
        exact gap_of_residue A (w i) (w j) D hD lo hi'
      · push Not at hdiv
        obtain ⟨d, hd, hdn, hmiss⟩ := hdiv
        exact gap_of_missing_divisor hd hdn w hmiss
    refine ⟨t / g, ?_⟩
    intro s hs
    obtain ⟨i, rfl⟩ : s ∈ Set.range v := by simpa [v] using hs
    have hscaleR : (w i : ℝ) * (g : ℝ) = (v i : ℝ) := by exact_mod_cast hscale i
    have hgR : (g : ℝ) ≠ 0 := by exact_mod_cast hg.ne'
    have heq : t / g * (v i : ℝ) = t * (w i : ℝ) := by rw [← hscaleR]; field_simp
    rw [heq]
    exact ht i
