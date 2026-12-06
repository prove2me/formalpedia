-- Prove2me | Definitions.hex_e4.hex_da.Def_RNotes_PartI_Chapter08_Entry_8_3_1_EventualMain
-- name    : RNotes_PartI_Chapter08_Entry_8_3_1_EventualMain
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T23:35:03.282776+00:00
-- url     : https://prove2.me/theorems/e4da6009-01d4-5398-b9ca-7f9b10176732
-- title:
--   Lost Notebook formalization support module PartI.Chapter08.Entry_8_3_1_EventualMain
-- statement:
--   Support module `RNotes.PartI.Chapter08.Entry_8_3_1_EventualMain` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 4 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter08.Entry_8_3_1_EventualMain of the rnote repository at 10f18208.

import Definitions.hex_9f.hex_15.Def_RNotes_PartI_Chapter08_Entry_8_3_1_EventualRegular
import Definitions.hex_53.hex_cd.Def_RNotes_PartI_Chapter08_Entry_8_3_1_Main

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Entry 8.2.2 / 8.3.1 via EVENTUAL regularity (ChatGPT Q8381 §4, coordinator-integrated 2026-09-28)
New reductions that need regularity only for N ≥ N0 (proved in Entry_8_3_1_EventualRegular), replacing the false all-N
premise. `approximant_omega_tendsto_via_eventual_regular` needs only ‖q‖ < 1. No existing statement is changed.
-/

namespace RNotes.PartI.Chapter08.Entry_8_2_2_Main

open Filter Topology
open RNotes.PartI.Chapter08.Entry_8_2_2
open RNotes.PartI.Chapter08.Entry_8_2_2_Continuant
open RNotes.PartI.Chapter08.Entry_8_3_1_EventualRegular

/-- The same three residue limits, requiring regularity only eventually. -/
theorem entry_8_2_2_of_eventually_regular
    (q a : ℂ)
    (h1 : ‖q‖ < 1)
    (h2 : 1 - a * omega ≠ 0)
    (h3 : qPochInf (omega * q) q ≠ 0)
    (h4 : qPochInf q (q ^ 3) ≠ 0)
    (h5 : Omega q a - omega ^ ((-1 : ℤ) - 1) ≠ 0)
    (h6 : Omega q a - omega ^ ((0 : ℤ) - 1) ≠ 0)
    (h6' : Omega q a - omega ^ ((1 : ℤ) - 1) ≠ 0)
    (hreg : ∃ N0 : ℕ, ∀ N ≥ N0, RegularAt q a N) :
    Tendsto (fun v : ℕ => approximant q a (3 * v)) atTop
        (𝓝 (residueLimit q a (-1))) ∧
    Tendsto (fun v : ℕ => approximant q a (3 * v + 1)) atTop
        (𝓝 (residueLimit q a 0)) ∧
    Tendsto (fun v : ℕ => approximant q a (3 * v + 2)) atTop
        (𝓝 (residueLimit q a 1)) := by
  obtain ⟨N0, hN0⟩ := hreg
  have heq (j : ℕ) :
      (fun v : ℕ => Pa q a (3 * v + j) / Qa q a (3 * v + j))
        =ᶠ[atTop] (fun v : ℕ => approximant q a (3 * v + j)) := by
    filter_upwards [eventually_ge_atTop (max N0 2)] with v hv
    have hlarge : N0 ≤ 3 * v + j := by omega
    have htwo : 2 ≤ 3 * v + j := by omega
    obtain ⟨htail, hden⟩ := hN0 (3 * v + j) hlarge
    exact (approximant_eq_Pa_div_Qa q a (3 * v + j)
      htwo htail hden).symm
  have heq0 :
      (fun v : ℕ => Pa q a (3 * v) / Qa q a (3 * v))
        =ᶠ[atTop] (fun v : ℕ => approximant q a (3 * v)) := by
    simpa only [Nat.add_zero] using heq 0
  exact ⟨
    (Pa_Qa_limit_eps_minus_one q a h1 h2 h3 h4 h5).congr' heq0,
    (Pa_Qa_limit_eps_zero q a h1 h2 h3 h4 h6).congr' (heq 1),
    (Pa_Qa_limit_eps_one q a h1 h2 h3 h4 h6').congr' (heq 2)⟩

end RNotes.PartI.Chapter08.Entry_8_2_2_Main

namespace RNotes.PartI.Chapter08.Entry_8_3_1_Main

open Filter Topology
open RNotes.PartI.Chapter08.Entry_8_2_2
open RNotes.PartI.Chapter08.Entry_8_2_2_Main
open RNotes.PartI.Chapter08.Entry_8_3_1_Continuant
open RNotes.PartI.Chapter08.Entry_8_3_1_EventualRegular

private theorem tendsto_of_three_residues
    (u : ℕ → ℂ) (L : ℂ)
    (h0 : Tendsto (fun v : ℕ => u (3 * v)) atTop (𝓝 L))
    (h1 : Tendsto (fun v : ℕ => u (3 * v + 1)) atTop (𝓝 L))
    (h2 : Tendsto (fun v : ℕ => u (3 * v + 2)) atTop (𝓝 L)) :
    Tendsto u atTop (𝓝 L) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨n0, hn0⟩ := Metric.tendsto_atTop.mp h0 ε hε
  obtain ⟨n1, hn1⟩ := Metric.tendsto_atTop.mp h1 ε hε
  obtain ⟨n2, hn2⟩ := Metric.tendsto_atTop.mp h2 ε hε
  refine ⟨3 * max n0 (max n1 n2), ?_⟩
  intro N hN
  have hv0 : n0 ≤ N / 3 := by omega
  have hv1 : n1 ≤ N / 3 := by omega
  have hv2 : n2 ≤ N / 3 := by omega
  have hc : N % 3 = 0 ∨ N % 3 = 1 ∨ N % 3 = 2 := by omega
  rcases hc with hc | hc | hc
  · have he : N = 3 * (N / 3) := by omega
    rw [he]
    exact hn0 (N / 3) hv0
  · have he : N = 3 * (N / 3) + 1 := by omega
    rw [he]
    exact hn1 (N / 3) hv1
  · have he : N = 3 * (N / 3) + 2 := by omega
    rw [he]
    exact hn2 (N / 3) hv2

/-- The previous Main proof with eventual, rather than all-N, regularity. -/
theorem approximant_omega_tendsto_of_eventually_regular
    (q : ℂ) (hq : ‖q‖ < 1)
    (h_denom1 : qPochInf (omega * q) q ≠ 0)
    (h_denom2 : qPochInf q (q ^ 3) ≠ 0)
    (hreg : ∃ N0 : ℕ, ∀ N ≥ N0, RegularAt q omega N) :
    Tendsto (fun N : ℕ => approximant q omega N) atTop
      (𝓝 (commonLimit q)) := by
  have hh := entry_8_2_2_of_eventually_regular q omega hq
    one_minus_omega_sq_ne_zero h_denom1 h_denom2
    (Omega_omega_minus_omega_inv_sq_ne_zero q hq h_denom1)
    (Omega_omega_minus_omega_inv_ne_zero q hq h_denom1)
    (Omega_omega_minus_one_ne_zero q hq h_denom1) hreg
  have h0 : Tendsto (fun v : ℕ => approximant q omega (3 * v))
      atTop (𝓝 (commonLimit q)) := by
    simpa only [residueLimit_omega_eq_commonLimit q hq h_denom1 h_denom2]
      using hh.1
  have h1 : Tendsto (fun v : ℕ => approximant q omega (3 * v + 1))
      atTop (𝓝 (commonLimit q)) := by
    simpa only [residueLimit_omega_eq_commonLimit q hq h_denom1 h_denom2]
      using hh.2.1
  have h2 : Tendsto (fun v : ℕ => approximant q omega (3 * v + 2))
      atTop (𝓝 (commonLimit q)) := by
    simpa only [residueLimit_omega_eq_commonLimit q hq h_denom1 h_denom2]
      using hh.2.2
  exact tendsto_of_three_residues
    (fun N : ℕ => approximant q omega N) (commonLimit q) h0 h1 h2

/-- Assembly from the new regularity result and the existing residue limits.
Its axiom closure also includes those existing residue-limit theorems. -/
theorem approximant_omega_tendsto_via_eventual_regular
    (q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (fun N : ℕ => approximant q omega N) atTop
      (𝓝 (commonLimit q)) := by
  obtain ⟨h1, h2⟩ := product_hypotheses q hq
  exact approximant_omega_tendsto_of_eventually_regular
    q hq h1 h2 (eventually_regular q hq)

end RNotes.PartI.Chapter08.Entry_8_3_1_Main


