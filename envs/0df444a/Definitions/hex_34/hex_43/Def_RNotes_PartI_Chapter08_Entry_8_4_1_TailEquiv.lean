-- Prove2me | Definitions.hex_34.hex_43.Def_RNotes_PartI_Chapter08_Entry_8_4_1_TailEquiv
-- name    : RNotes_PartI_Chapter08_Entry_8_4_1_TailEquiv
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T23:22:05.049046+00:00
-- url     : https://prove2.me/theorems/3443e7a6-d4f0-5ab7-9118-48c60d6942b9
-- title:
--   Lost Notebook formalization support module PartI.Chapter08.Entry_8_4_1_TailEquiv
-- statement:
--   Support module `RNotes.PartI.Chapter08.Entry_8_4_1_TailEquiv` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 4 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter08.Entry_8_4_1_TailEquiv of the rnote repository at 10f18208.

import Definitions.hex_7e.hex_d4.Def_RNotes_PartI_Chapter08_Entry_8_4_1_Omega

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Entry 8.4.1: finite-depth equivalence of the continued fractions (8.4.2) and (8.4.3)

    1 + omega / secondTail q n (k + 1) = 1 / firstTail q (2 * n + 2) (2 * k + 1)

(one step of (8.4.3) = two steps of (8.4.2)). Found numerically by the coordinator (480 cases, 40 digits, error 3e-38)
and proved here by induction on n, assuming only the tails along the induction chain are nonzero (Lean has x / 0 = 0);
global nonvanishing is false inside the disk (firstTail q 2 2 vanishes at |q| ≈ 0.618).
Consequence: part 02 reduces to part 01 by passing to the limit (n ↦ 2n+2 is cofinal), once nonvanishing is established.
See RUN_LOG_Entry841_part02.md. Coordinator sprint, 2026-09-28.
-/

namespace RNotes.PartI.Chapter08.Entry_8_4_1_TailEquiv

open RNotes.PartI.Chapter08.Entry_8_4_1 RNotes.PartI.Chapter08.Entry_8_4_1_Omega
open Filter Topology

lemma two_k_one_odd (k : ℕ) : ¬ Even (2 * k + 1) := by
  rw [Nat.not_even_iff_odd]; exact odd_two_mul_add_one k

lemma two_k_two_even (k : ℕ) : Even (2 * k + 1 + 1) := ⟨k + 1, by ring⟩

theorem tail_equiv_local (q : ℂ) (hq0 : q ≠ 0) :
    ∀ n k : ℕ,
      (∀ j ≤ n, secondTail q j (k + (n - j) + 1) ≠ 0) →
      (∀ j ≤ n, firstTail q (2 * j + 1) (2 * (k + (n - j)) + 2) ≠ 0 ∧
                firstTail q (2 * j + 2) (2 * (k + (n - j)) + 1) ≠ 0) →
      1 + omega / secondTail q n (k + 1) = 1 / firstTail q (2 * n + 2) (2 * k + 1) := by
  have hw : omega ^ 2 + omega + 1 = 0 := omega_squared_add_omega_add_one
  intro n
  induction n with
  | zero =>
    intro k hS hF
    have e1 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    have e2 : (2 * k + 1 + 1 + 1) / 2 = k + 1 := by omega
    have h1 : secondTail q 0 (k + 1) ≠ 0 := by simpa using hS 0 le_rfl
    have h2 : firstTail q 1 (2 * k + 1 + 1) ≠ 0 := by simpa using (hF 0 le_rfl).1
    have h3 : firstTail q 2 (2 * k + 1) ≠ 0 := by simpa using (hF 0 le_rfl).2
    simp only [secondTail, firstTail, if_neg (two_k_one_odd k), if_pos (two_k_two_even k), e1, e2] at h1 h2 h3 ⊢
    rw [zpow_neg, zpow_natCast] at h1 ⊢
    have ht : q ^ (k + 1) ≠ 0 := pow_ne_zero _ hq0
    generalize q ^ (k + 1) = t at ht h1 h2 h3 ⊢
    rw [omega_squared_eq] at h2 h3 ⊢
    have hD : 1 - (-omega - 1) * t ≠ 0 := by simpa using h2
    have h1' : t + 1 ≠ 0 := by
      intro h0; apply h1; field_simp; linear_combination h0
    have hN : 1 - omega * t / (1 - (-omega - 1) * t) ≠ 0 := by simpa using h3
    have hD' : 1 + t + t * omega ≠ 0 := by
      intro h0; apply hD; linear_combination h0
    have hD2 : 1 - t * (-omega - 1) ≠ 0 := by
      intro h0; apply hD; linear_combination h0
    have hden : 1 - t * (-omega - 1) = 1 + t + t * omega := by ring
    have key : 1 - omega * t / (1 - t * (-omega - 1)) = (1 + t) / (1 + t + t * omega) := by
      rw [hden, eq_div_iff hD', sub_mul, div_mul_cancel₀ _ hD']; ring
    field_simp
    have hden3 : 1 - t * (-omega - 1) - omega * t = t + 1 := by ring
    rw [hden3]
    field_simp
    ring
  | succ n ih =>
    intro k hS hF
    have fstep : ∀ m j : ℕ, firstTail q (m + 1) j =
        1 - (if Even j then omega ^ 2 else omega) * q ^ ((j + 1) / 2) / firstTail q m (j + 1) :=
      fun m j => rfl
    have sstep : ∀ m j : ℕ, secondTail q (m + 1) j =
        1 + q ^ (-(j : ℤ)) - 1 / secondTail q m (j + 1) := fun m j => rfl
    have ih' := ih (k + 1)
      (fun j hj => by have := hS j (by omega); rwa [show k + (n + 1 - j) + 1 = k + 1 + (n - j) + 1 by omega] at this)
      (fun j hj => by
        have := hF j (by omega)
        rwa [show 2 * (k + (n + 1 - j)) + 2 = 2 * (k + 1 + (n - j)) + 2 by omega,
             show 2 * (k + (n + 1 - j)) + 1 = 2 * (k + 1 + (n - j)) + 1 by omega] at this)
    have e1 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    have e2 : (2 * k + 1 + 1 + 1) / 2 = k + 1 := by omega
    have ei : 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 := by ring
    have en : 2 * (n + 1) + 2 = (2 * n + 2) + 1 + 1 := by ring
    rw [ei] at ih'
    have hSn : secondTail q n (k + 1 + 1) ≠ 0 := by
      have := hS n (by omega); rwa [show k + (n + 1 - n) + 1 = k + 1 + 1 by omega] at this
    have hSs : secondTail q (n + 1) (k + 1) ≠ 0 := by simpa using hS (n + 1) le_rfl
    have hF0 : firstTail q (2 * n + 2) (2 * k + 1 + 1 + 1) ≠ 0 := by
      have := (hF n (by omega)).2; rwa [show 2 * (k + (n + 1 - n)) + 1 = 2 * k + 1 + 1 + 1 by omega] at this
    have hF1 : firstTail q (2 * n + 2 + 1) (2 * k + 1 + 1) ≠ 0 := by
      have := (hF (n + 1) le_rfl).1; rwa [show 2 * (n + 1) + 1 = 2 * n + 2 + 1 by ring,
        show 2 * (k + (n + 1 - (n + 1))) + 2 = 2 * k + 1 + 1 by omega] at this
    have hF2 : firstTail q (2 * n + 2 + 1 + 1) (2 * k + 1) ≠ 0 := by
      have := (hF (n + 1) le_rfl).2; rwa [show 2 * (n + 1) + 2 = 2 * n + 2 + 1 + 1 by ring,
        show 2 * (k + (n + 1 - (n + 1))) + 1 = 2 * k + 1 by omega] at this
    rw [en, fstep (2 * n + 2 + 1), fstep (2 * n + 2), sstep n]
    rw [fstep (2 * n + 2)] at hF1
    rw [fstep (2 * n + 2 + 1), fstep (2 * n + 2)] at hF2
    rw [sstep n] at hSs
    simp only [if_neg (two_k_one_odd k), if_pos (two_k_two_even k), e1, e2] at hF1 hF2 ⊢
    rw [zpow_neg, zpow_natCast] at hSs ⊢
    have ht : q ^ (k + 1) ≠ 0 := pow_ne_zero _ hq0
    generalize q ^ (k + 1) = t at ht hSs hF1 hF2 ⊢
    generalize secondTail q n (k + 1 + 1) = S at hSn hSs ih' ⊢
    generalize firstTail q (2 * n + 2) (2 * k + 1 + 1 + 1) = F at hF0 hF1 hF2 ih' ⊢
    rw [omega_squared_eq] at hF1 hF2 ⊢
    have hSw : S + omega ≠ 0 := by
      intro h0
      have : (1 : ℂ) / F = 0 := by rw [← ih']; field_simp; linear_combination h0
      exact hF0 (by simpa using this)
    have hFv : F = S / (S + omega) := by
      field_simp at ih' ⊢; linear_combination ih'
    subst hFv
    have hS0 : S ≠ 0 := hSn
    have hA : -t + t * S + S ≠ 0 := by
      intro h0; apply hSs; field_simp; linear_combination h0
    have hD1 : (t + 1) * S - t ≠ 0 := by intro h0; apply hA; linear_combination h0
    have hD2 : S - t * (-omega - 1) * (S + omega) ≠ 0 := by
      intro h0; apply hF1; field_simp; linear_combination h0
    have hD3 : S - t * (-omega - 1) * (S + omega) - omega * t * S ≠ 0 := by
      intro h0; apply hD1; linear_combination h0 - t * hw
    field_simp
    linear_combination S * t ^ 2 * omega * hw

/-- Part 02 from the convergence of the part 01 approximants to `V ≠ 1`, given that the diagonal chain is eventually
nonzero. Remaining obligations for Entry 8.4.1 part 02: part 01's convergence, `V ≠ 1`, and eventual chain nonvanishing. -/
theorem part02_of_tendsto (q : ℂ) (hq0 : q ≠ 0) (V : ℂ)
    (hlim : Tendsto (fun n => 1 / firstTail q n 1) atTop (𝓝 V)) (hV : V ≠ 1)
    (hchain : ∀ᶠ n : ℕ in atTop,
      (∀ j ≤ n, secondTail q j (n - j + 1) ≠ 0) ∧
      (∀ j ≤ n, firstTail q (2 * j + 1) (2 * (n - j) + 2) ≠ 0 ∧
                firstTail q (2 * j + 2) (2 * (n - j) + 1) ≠ 0)) :
    1 + omega / limUnder atTop (fun n => secondTail q n 1) = V := by
  have homega : omega ≠ 0 := by
    intro h; have h3 := omega_cubed; rw [h] at h3; norm_num at h3
  have hsub : Tendsto (fun n : ℕ => 1 / firstTail q (2 * n + 2) 1) atTop (𝓝 V) :=
    hlim.comp (tendsto_atTop_mono (fun n => show n ≤ 2 * n + 2 by omega) tendsto_id)
  have heq : ∀ᶠ n : ℕ in atTop,
      1 / firstTail q (2 * n + 2) 1 = 1 + omega / secondTail q n 1 := by
    filter_upwards [hchain] with n hn
    have := tail_equiv_local q hq0 n 0 (by simpa using hn.1) (by simpa using hn.2)
    simpa using this.symm
  have hne : ∀ᶠ n : ℕ in atTop, secondTail q n 1 ≠ 0 := by
    filter_upwards [hchain] with n hn
    simpa using hn.1 n le_rfl
  have h1 : Tendsto (fun n => omega / secondTail q n 1) atTop (𝓝 (V - 1)) := by
    have := (hsub.congr' heq).sub (tendsto_const_nhds (x := (1 : ℂ)))
    simpa using this
  have hV1 : V - 1 ≠ 0 := sub_ne_zero.mpr hV
  have h2 : Tendsto (fun n => secondTail q n 1) atTop (𝓝 (omega / (V - 1))) := by
    have := (tendsto_const_nhds (x := omega)).div h1 hV1
    refine this.congr' ?_
    filter_upwards [hne] with n hn
    simp only [Pi.div_apply]
    field_simp
  rw [h2.limUnder_eq]
  field_simp
  ring

end RNotes.PartI.Chapter08.Entry_8_4_1_TailEquiv


