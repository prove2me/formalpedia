-- Prove2me | Definitions.hex_66.hex_f4.Def_RNotesQseries_Pending_Chapter17_ASD_Mod5_Full
-- name    : RNotesQseries_Pending_Chapter17_ASD_Mod5_Full
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T06:33:49.210421+00:00
-- url     : https://prove2.me/theorems/66f4c6b5-c8e8-59dc-9fcb-b1bd9f8ec8dc
-- title:
--   q-series library module Pending.Chapter17_ASD_Mod5_Full (rnote support copy)
-- statement:
--   Support module `Pending.Chapter17_ASD_Mod5_Full` of the Lean formalization of Chan, *An Invitation to $q$-Series*, copied verbatim except that the namespace `QseriesFormalization` is renamed to `RNotesQseries`. It supplies lemmas used by the formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I. It declares 3 names.
-- source:
--   H.-C. Chan, An Invitation to q-Series, World Scientific 2011; Lean module QseriesFormalization.Pending.Chapter17_ASD_Mod5_Full of the qseries formalization, branch upgrade/lean-4.33 at 25b7e545d93bae73a6567e8998b231f301f0546a.

import Definitions.hex_03.hex_4e.Def_RNotesQseries_Pending_Chapter17_ASD_Mod5
import Definitions.hex_c9.hex_48.Def_RNotesQseries_Chapter19_Section5

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Chapter 17 — Full mod-5 ASD residue extraction

This file continues `Pending.Chapter17_ASD_Mod5`.  It keeps the
Atkin--Swinnerton-Dyer mod-5 dissection in terms of the already-proved section
components

* `A 0`, the residue-0 component of `(q;q)_∞^3`;
* `A 1`, the residue-1 component of `(q;q)_∞^3`.

After Frobenius, the denominator-cleared form of Hirschhorn §3.6 is

`partitionGenFun * (expand 5 qPochInfPS)^2 = (A 0 + A 1)^3`

in `(ZMod 5)⟦X⟧`.  Applying the compressed `5`-section operator gives the five
generating-function congruences, with the right-hand side still written in
section-component form.
-/

namespace RNotesQseries
namespace Pending
namespace ASDMod5Full

open PowerSeries
open RNotesQseries.PartIV.Ch19
open RNotesQseries.Pending.ASDMod5





















/-- Multiplication adds mod-5 supports. -/
theorem isRes5_mul {R : Type*} [CommRing R] {r s : ℕ} {φ ψ : R⟦X⟧}
    (hφ : IsRes5 r φ) (hψ : IsRes5 s ψ) :
    IsRes5 ((r + s) % 5) (φ * ψ) := by
  intro n hn
  rw [PowerSeries.coeff_mul]
  apply Finset.sum_eq_zero
  rintro ⟨i, j⟩ hij
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
  by_cases hi : i % 5 = r
  · by_cases hj : j % 5 = s
    · exfalso
      apply hn
      rw [← hij, Nat.add_mod, hi, hj]
    · change φ.coeff i * ψ.coeff j = 0
      rw [hψ j hj, mul_zero]
  · change φ.coeff i * ψ.coeff j = 0
    rw [hφ i hi, zero_mul]

/-- Powers multiply the support residue. -/
theorem isRes5_pow {R : Type*} [CommRing R] {r : ℕ} {φ : R⟦X⟧}
    (hφ : IsRes5 r φ) :
    ∀ m, IsRes5 ((m * r) % 5) (φ ^ m)
  | 0 => by
      intro n hn
      rw [pow_zero]
      by_cases hn0 : n = 0
      · subst hn0
        simp at hn
      · rw [PowerSeries.coeff_one]
        simp [hn0]
  | m + 1 => by
      have hm := isRes5_pow hφ m
      simpa [Nat.succ_mul, Nat.add_mod, Nat.mod_mod, pow_succ]
        using isRes5_mul hm hφ

/-- Multiplication by a scalar power series does not change mod-5 support. -/
theorem isRes5_natCast_mul {R : Type*} [CommRing R] (c r : ℕ) {φ : R⟦X⟧}
    (hφ : IsRes5 r φ) :
    IsRes5 r ((c : R⟦X⟧) * φ) := by
  intro n hn
  rw [PowerSeries.coeff_mul]
  apply Finset.sum_eq_zero
  rintro ⟨i, j⟩ hij
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
  by_cases hi : i = 0
  · subst hi
    have hj : j = n := by omega
    rw [hj, hφ n hn, mul_zero]
  · have hcoeff : ((c : R⟦X⟧).coeff i) = 0 := by
      rw [show (c : R⟦X⟧) = (PowerSeries.C : R →+* R⟦X⟧) (c : R) by
        exact (map_natCast (PowerSeries.C : R →+* R⟦X⟧) c).symm]
      rw [PowerSeries.coeff_C]
      simp [hi]
    rw [hcoeff, zero_mul]























































end ASDMod5Full
end Pending
end RNotesQseries


