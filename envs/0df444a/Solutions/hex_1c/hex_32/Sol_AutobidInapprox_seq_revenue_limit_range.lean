-- Prove2me | solution 1 for AutobidInapprox.seq_revenue_limit_range
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T05:39:31.222392+00:00
-- url     : https://prove2.me/submissions/2beece8e-7e76-4e45-ba92-6d6f88fdd210

import Mathlib
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Theorems.hex_13.hex_4d.Thm_AutobidInapprox_seq_opt_limit
import Theorems.hex_39.hex_fa.Thm_AutobidInapprox_seq_min_limit
import Theorems.hex_ea.hex_9e.Thm_AutobidInapprox_seq_optima_attained
import Theorems.hex_4a.hex_2a.Thm_AutobidInapprox_seq_opt_ge_equilibrium
import Theorems.hex_0f.hex_ad.Thm_AutobidInapprox_seq_min_le_equilibrium
import Theorems.hex_d5.hex_40.Thm_AutobidInapprox_seq_revenue_le_welfare

noncomputable section
open Classical Filter Topology
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hV : I.Valid) (hNR : I.NoReserve) (β : ℝ) (hβ : 0 ≤ β) :
    ∃ Rmin Rmax Wmax : ℝ,
      Tendsto (fun T : ℕ => sInf {r | ∃ m x, I.IsSecondPriceSeq T β m x ∧ r = I.seqRevenue T m x})
        atTop (𝓝 Rmin) ∧
      Tendsto (fun T : ℕ => sSup {r | ∃ m x, I.IsSecondPriceSeq T β m x ∧ r = I.seqRevenue T m x})
        atTop (𝓝 Rmax) ∧
      Tendsto (fun T : ℕ => sSup {w | ∃ m x, I.IsSecondPriceSeq T β m x ∧ w = I.seqWelfare T x})
        atTop (𝓝 Wmax) ∧
      Rmin ≤ Rmax ∧ Rmax ≤ Wmax + Fintype.card N * β ∧
      ∀ m x, I.IsEquilibrium m x → Rmin ≤ I.revenue m x ∧ I.revenue m x ≤ Rmax := by
  obtain ⟨Rm, -, hRm⟩ := (seq_min_limit I hV hNR β hβ).1
  obtain ⟨Rp, -, hRp⟩ := (seq_opt_limit I hV hNR β hβ).1
  obtain ⟨Wp, -, hWp⟩ := (seq_opt_limit I hV hNR β hβ).2
  set R : ℕ → Set ℝ := fun T => {r | ∃ m x, I.IsSecondPriceSeq T β m x ∧ r = I.seqRevenue T m x}
    with hR
  set W : ℕ → Set ℝ := fun T => {w | ∃ m x, I.IsSecondPriceSeq T β m x ∧ w = I.seqWelfare T x}
    with hW
  have key : ∀ T : ℕ, 1 ≤ T →
      sInf (R T) ≤ sSup (R T) ∧ sSup (R T) ≤ sSup (W T) + Fintype.card N * β := by
    intro T hT
    obtain ⟨⟨m₁, x₁, h₁, hmax⟩, ⟨m₀, x₀, h₀, hmin⟩, ⟨m₂, x₂, h₂, hwmax⟩, -⟩ :=
      seq_optima_attained I hV hNR T hT β hβ
    have hsup : sSup (R T) = I.seqRevenue T m₁ x₁ :=
      IsGreatest.csSup_eq ⟨⟨m₁, x₁, h₁, rfl⟩, by
        rintro r ⟨m', x', h', rfl⟩; exact hmax m' x' h'⟩
    have hinf : sInf (R T) = I.seqRevenue T m₀ x₀ :=
      IsLeast.csInf_eq ⟨⟨m₀, x₀, h₀, rfl⟩, by
        rintro r ⟨m', x', h', rfl⟩; exact hmin m' x' h'⟩
    have hwsup : sSup (W T) = I.seqWelfare T x₂ :=
      IsGreatest.csSup_eq ⟨⟨m₂, x₂, h₂, rfl⟩, by
        rintro w ⟨m', x', h', rfl⟩; exact hwmax m' x' h'⟩
    refine ⟨?_, ?_⟩
    · rw [hsup, hinf]; exact hmax m₀ x₀ h₀
    · rw [hsup, hwsup]
      have := seq_revenue_le_welfare I T β m₁ x₁ h₁
      have := hwmax m₁ x₁ h₁
      linarith
  have ev : ∀ᶠ T : ℕ in atTop, 1 ≤ T := eventually_ge_atTop 1
  refine ⟨Rm, Rp, Wp, hRm, hRp, hWp, ?_, ?_, ?_⟩
  · exact le_of_tendsto_of_tendsto hRm hRp (ev.mono fun T hT => (key T hT).1)
  · exact le_of_tendsto_of_tendsto hRp (hWp.add_const _) (ev.mono fun T hT => (key T hT).2)
  · intro m x heq
    constructor
    · exact le_of_tendsto hRm (ev.mono fun T hT =>
        (seq_min_le_equilibrium I hV hNR T hT β hβ m x heq).1)
    · exact ge_of_tendsto hRp (ev.mono fun T hT =>
        (seq_opt_ge_equilibrium I hV hNR T hT β hβ m x heq).1)
