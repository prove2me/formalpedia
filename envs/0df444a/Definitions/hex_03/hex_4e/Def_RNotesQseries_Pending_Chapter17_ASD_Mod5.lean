-- Prove2me | Definitions.hex_03.hex_4e.Def_RNotesQseries_Pending_Chapter17_ASD_Mod5
-- name    : RNotesQseries_Pending_Chapter17_ASD_Mod5
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T06:33:14.190577+00:00
-- url     : https://prove2.me/theorems/034e090f-c1e9-557b-b51f-8cfa74ca0a40
-- title:
--   q-series library module Pending.Chapter17_ASD_Mod5 (rnote support copy)
-- statement:
--   Support module `Pending.Chapter17_ASD_Mod5` of the Lean formalization of Chan, *An Invitation to $q$-Series*, copied verbatim except that the namespace `QseriesFormalization` is renamed to `RNotesQseries`. It supplies lemmas used by the formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I. It declares 5 names.
-- source:
--   H.-C. Chan, An Invitation to q-Series, World Scientific 2011; Lean module QseriesFormalization.Pending.Chapter17_ASD_Mod5 of the qseries formalization, branch upgrade/lean-4.33 at 25b7e545d93bae73a6567e8998b231f301f0546a.

import Definitions.hex_a2.hex_48.Def_RNotesQseries_Chapter17_PerTermAnalysis
import Definitions.hex_f0.hex_63.Def_RNotesQseries_Pending_JacobiCubeAnalyticToFormal

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Chapter 17 — Atkin-Swinnerton-Dyer congruences mod 5

This file records the mod-5 dissection used in Hirschhorn §3.6.
In `(ZMod 5)⟦X⟧`, Jacobi's cube identity shows that `(q;q)_∞^3`
has only residue `0` and residue `1` terms modulo `5`: triangular
exponents have residues `{0,1,3}`, but the `3` residue occurs exactly
when the Jacobi coefficient `2k+1` is zero in `ZMod 5`.
-/

namespace RNotesQseries
namespace Pending
namespace ASDMod5

open PowerSeries
open RNotesQseries.PartIV.Ch19
open RNotesQseries.PartIV.Ch17
open RNotesQseries.PartI.Ch04Franklin

/-- The 5-residue section of a formal power series over `R`: keep only
coefficients at indices `≡ r (mod 5)`, set the rest to zero. -/
noncomputable def section5 (R : Type*) [CommRing R] (r : ℕ) (φ : R⟦X⟧) : R⟦X⟧ :=
  PowerSeries.mk (fun n => if n % 5 = r then φ.coeff n else 0)

@[simp] theorem coeff_section5 (R : Type*) [CommRing R] (r : ℕ) (φ : R⟦X⟧)
    (n : ℕ) :
    (section5 R r φ).coeff n = if n % 5 = r then φ.coeff n else 0 := by
  rw [section5, PowerSeries.coeff_mk]

/-- A series is supported on one residue class modulo `5`. -/
def IsRes5 {R : Type*} [CommRing R] (r : ℕ) (φ : R⟦X⟧) : Prop :=
  ∀ n, n % 5 ≠ r → φ.coeff n = 0

theorem coeff_section5_of_ne (R : Type*) [CommRing R] (r : ℕ) (φ : R⟦X⟧)
    (n : ℕ) (h : n % 5 ≠ r) : (section5 R r φ).coeff n = 0 := by
  rw [coeff_section5, if_neg h]

theorem isRes5_section5 {R : Type*} [CommRing R] (r : ℕ) (φ : R⟦X⟧) :
    IsRes5 r (section5 R r φ) := by
  intro n hn
  exact coeff_section5_of_ne R r φ n hn

























end ASDMod5
end Pending
end RNotesQseries


