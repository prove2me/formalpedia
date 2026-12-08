-- Prove2me | Definitions.hex_94.hex_37.Def_Helfgott_SmallMuPhiSpecPub
-- name    : Helfgott_SmallMuPhiSpecPub
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-08T12:53:42.676981+00:00
-- url     : https://prove2.me/theorems/943735cc-4fce-550d-9dbd-f9ce4161c6af
-- title:
--   Helfgott_SmallMuPhiSpecPub (public)
-- statement:
--   Public re-publish for import.
-- source:
--   calr3/ternary-goldbach

import Mathlib

/-!
# `∑_{q ≤ 150000, q odd} μ²(q)/φ(q) ∈ [6.798779, 6.79878]`, checked by the kernel

For odd `q`, trial division (`phiTD`, proved correct) decides whether `q` is squarefree and computes
`φ(q)`. The kernel walks `q = 1, …, 150000` accumulating `L(K) = ∑_{q ≤ K odd squarefree} ⌊10¹⁸/φ(q)⌋`,
with the state certified every 1000 steps; then `L ≤ 10¹⁸ S ≤ L + 150000`.
-/

open Finset

namespace TernaryGoldbach.Prelim.SmallMuPhi

/-- Trial division by odd `d`, for `m` without prime factors below `d`: `some none` if `m` is not
squarefree, `some (some φ(m))` if it is, `none` when out of fuel. -/
def phiTD : ℕ → ℕ → ℕ → Option (Option ℕ)
  | 0, _, _ => none
  | f + 1, m, d =>
    if m < 2 then some (some 1)
    else if m < d * d then some (some (m - 1))
    else if m % d = 0 then
      (if (m / d) % d = 0 then some none
        else (phiTD f (m / d) (d + 2)).map (Option.map (· * (d - 1))))
    else phiTD f m (d + 2)

theorem next_le {d p : ℕ} (h3 : 3 ≤ d) (hd : d % 2 = 1) (hp : p.Prime) (hdp : d ≤ p) (hne : p ≠ d) :
    d + 2 ≤ p := by
  by_contra hlt
  have hp1 : p = d + 1 := by omega
  have hev : 2 ∣ p := by omega
  have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 hev
  omega

theorem phiTD_spec : ∀ (f m d : ℕ) (r : Option ℕ), 3 ≤ d → d % 2 = 1 → 1 ≤ m →
    (∀ p, p.Prime → p ∣ m → d ≤ p) → phiTD f m d = some r →
    (r = none → ¬ Squarefree m) ∧ (∀ t, r = some t → Squarefree m ∧ m.totient = t) := by
  intro f
  induction f with
  | zero => intro m d r _ _ _ _ h; simp [phiTD] at h
  | succ f ih =>
    intro m d r hd hodd hm1 hinv h
    rw [phiTD] at h
    split_ifs at h with h1 h2 h3 h4
    · cases h
      have : m = 1 := by omega
      subst this
      exact ⟨fun h => by simp at h, fun t ht => by
        simp only [Option.some.injEq] at ht; subst ht; exact ⟨squarefree_one, Nat.totient_one⟩⟩
    · cases h
      have hp : m.Prime := by
        by_contra hnp
        have hmf := Nat.minFac_prime (show m ≠ 1 by omega)
        have hle := hinv _ hmf (Nat.minFac_dvd m)
        have hsq := Nat.minFac_sq_le_self (by omega) hnp
        have : d * d ≤ m.minFac ^ 2 := by rw [sq]; exact Nat.mul_le_mul hle hle
        omega
      exact ⟨fun h => by simp at h, fun t ht => by
        simp only [Option.some.injEq] at ht; subst ht; exact ⟨hp.squarefree, Nat.totient_prime hp⟩⟩
    · cases h
      refine ⟨fun _ hsq => ?_, fun t ht => by simp at ht⟩
      have hdm : d ∣ m := Nat.dvd_of_mod_eq_zero h3
      have hdd : d ∣ m / d := Nat.dvd_of_mod_eq_zero h4
      have : d * d ∣ m := by
        rw [← Nat.mul_div_cancel' hdm]; exact Nat.mul_dvd_mul_left d hdd
      have := Nat.isUnit_iff.1 (hsq d this)
      omega
    · obtain ⟨r', hr', rfl⟩ := Option.map_eq_some_iff.1 h
      have hdm : d ∣ m := Nat.dvd_of_mod_eq_zero h3
      have hnd : ¬ d ∣ m / d := fun hc => h4 (Nat.mod_eq_zero_of_dvd hc)
      have hdp : d.Prime := by
        rw [Nat.prime_def_minFac]
        refine ⟨by omega, ?_⟩
        have hmf := Nat.minFac_prime (show d ≠ 1 by omega)
        have h1' := hinv _ hmf ((Nat.minFac_dvd d).trans hdm)
        have h2' := Nat.minFac_le (show 0 < d by omega)
        omega
      have hq : 1 ≤ m / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdm) (by omega)
      have hcop : Nat.Coprime d (m / d) := (Nat.Prime.coprime_iff_not_dvd hdp).2 hnd
      have ih' := ih (m / d) (d + 2) r' (by omega) (by omega) hq (fun p hp hpd => by
        have h1' := hinv p hp (hpd.trans (Nat.div_dvd_of_dvd hdm))
        have hne : p ≠ d := fun e => hnd (e ▸ hpd)
        exact next_le hd hodd hp h1' hne) hr'
      have hm : m = d * (m / d) := (Nat.mul_div_cancel' hdm).symm
      refine ⟨fun hr hsq => ?_, fun t ht => ?_⟩
      · cases r' with
        | none => exact ih'.1 rfl (hsq.squarefree_of_dvd (Nat.div_dvd_of_dvd hdm))
        | some _ => simp at hr
      · cases r' with
        | none => simp at ht
        | some t' =>
          simp only [Option.map_some, Option.some.injEq] at ht
          obtain ⟨hs', ht'⟩ := ih'.2 t' rfl
          rw [hm, Nat.squarefree_mul hcop, Nat.totient_mul hcop, Nat.totient_prime hdp, ht', ← ht]
          exact ⟨⟨hdp.squarefree, hs'⟩, by ring⟩
    · refine ih m (d + 2) r (by omega) (by omega) hm1 (fun p hp hpm => ?_) h
      have h1' := hinv p hp hpm
      have hne : p ≠ d := fun e => h3 (Nat.mod_eq_zero_of_dvd (e ▸ hpm))
      exact next_le hd hodd hp h1' hne


end TernaryGoldbach.Prelim.SmallMuPhi


