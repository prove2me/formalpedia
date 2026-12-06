-- Prove2me | Definitions.hex_d5.hex_72.Def_RNotesQseries_Pending_Chapter17_Ramanujan7
-- name    : RNotesQseries_Pending_Chapter17_Ramanujan7
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T04:58:53.404915+00:00
-- url     : https://prove2.me/theorems/d5725b75-634c-5839-b5b1-9ef8dfd4d5cc
-- title:
--   q-series library module Pending.Chapter17_Ramanujan7 (rnote support copy)
-- statement:
--   Support module `Pending.Chapter17_Ramanujan7` of the Lean formalization of Chan, *An Invitation to $q$-Series*, copied verbatim except that the namespace `QseriesFormalization` is renamed to `RNotesQseries`. It supplies lemmas used by the formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I. It declares 1 names.
-- source:
--   H.-C. Chan, An Invitation to q-Series, World Scientific 2011; Lean module QseriesFormalization.Pending.Chapter17_Ramanujan7 of the qseries formalization, branch upgrade/lean-4.33 at 25b7e545d93bae73a6567e8998b231f301f0546a.

import Definitions.hex_c9.hex_48.Def_RNotesQseries_Chapter19_Section5
import Definitions.hex_94.hex_f6.Def_RNotesQseries_Chapter17_SectionBridge
import Definitions.hex_1f.hex_5f.Def_RNotesQseries_Chapter17_Mod7PerTermAnalysis
import Definitions.hex_f0.hex_63.Def_RNotesQseries_Pending_JacobiCubeAnalyticToFormal

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Chapter 17 — Ramanujan's second congruence `∀ n, 7 ∣ p(7n+5)`

UNCONDITIONAL proof via the analytic-formal Taylor uniqueness chain +
mod-7 per-term residue analysis.

Chain:
  - B2 cube identity (qPochInfPS R)^3 = jacobiThetaPS R  (JacobiCubeAnalyticToFormal)
  - Squaring: (qPochInfPS R)^6 = (jacobiThetaPS R)^2 (in particular for R = ZMod 7)
  - Coefficient at 7n+5: by PowerSeries.coeff_mul, sum over antidiagonal
  - Per-term mod-7 zero (Chapter17_Mod7PerTermAnalysis)
  - ramanujan_from_pochInf_vanishes 7 ... 5
-/

namespace RNotesQseries
namespace Pending
namespace Ch17p7

open RNotesQseries.PartIV.Ch19

/-- **Ramanujan's second congruence (UNCONDITIONAL)**: `∀ n, 7 ∣ p(7n + 5)`. -/
theorem ramanujan_7_dvd_p_7n_plus_5 :
    ∀ n, 7 ∣ RNotesQseries.Ch01.partitionCount (7 * n + 5) := by
  haveI : Fact (Nat.Prime 7) := ⟨by decide⟩
  intro n
  apply (ZMod.natCast_eq_zero_iff _ 7).mp
  refine ramanujan_from_pochInf_vanishes 7 (by decide) 5 (by decide) ?_ n
  intro m
  rw [show (7 - 1 : ℕ) = 6 from rfl]
  have h_pow6 : (qPochInfPS (ZMod 7)) ^ 6 = (jacobiThetaPS (ZMod 7)) ^ 2 :=
    RNotesQseries.Pending.JacobiCubeAnalyticToFormal.qPochInfPS_pow_six_eq_jacobiThetaPS_pow_two
      (ZMod 7)
  rw [h_pow6]
  rw [sq, PowerSeries.coeff_mul]
  apply Finset.sum_eq_zero
  rintro ⟨i, j⟩ hij
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
  rw [coeff_jacobiThetaPS, coeff_jacobiThetaPS]
  exact RNotesQseries.PartIV.Ch17.jacobiTripleSign_squared_per_term_zero_mod_7
    i j m hij













end Ch17p7
end Pending
end RNotesQseries


