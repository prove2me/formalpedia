-- Prove2me | solution 1 for Arxiv1801_00461.real_conductivity_resistive_limit_constant
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-02T22:03:04.425375+00:00
-- url     : https://prove2.me/submissions/3636a1ac-5d8e-4ca6-b198-77e1a4d13c6e

import Mathlib
import Definitions.hex_02.hex_70.Def_Arxiv1801_00461_Basic
import Theorems.hex_d2.hex_74.Thm_Arxiv1801_00461_kramers_kronig_conductivity

open MeasureTheory Filter Topology Arxiv1801_00461

theorem solution (k : ℝ) :
    (∀ dsig : ℝ → ℝ, IntegrableOn dsig (Set.Ioi 0) →
      (∀ ω : ℝ, (condFreq (fun _ => (k : ℂ)) dsig ω).im = 0) → ∀ ω : ℝ, condFreq (fun _ => (k : ℂ)) dsig ω = k) ∧
    (∀ x c : ℝ, c ≠ 0 → ¬ ∃ dsig : ℝ → ℝ, IntegrableOn dsig (Set.Ioi 0) ∧
      ∀ ω : ℝ, 0 < ω → condFreq (fun _ => (k : ℂ)) dsig ω = ((ω ^ x * Real.exp (-ω / c) + k : ℝ) : ℂ)) := by
  have hpart1 : ∀ dsig : ℝ → ℝ, IntegrableOn dsig (Set.Ioi 0) →
      (∀ ω : ℝ, (condFreq (fun _ => (k : ℂ)) dsig ω).im = 0) →
      ∀ ω : ℝ, condFreq (fun _ => (k : ℂ)) dsig ω = k := by
    intro dsig hdsig him ω
    have hdsig1 : IntegrableOn (fun t => dsig t * 1) (Set.Ioi 0) := by simpa using hdsig
    have hzero : IntegrableOn (fun t : ℝ => (0 : ℝ) * (0 : ℝ)) (Set.Ioi 0) := by
      simpa using (integrableOn_zero (s := Set.Ioi (0 : ℝ)) (μ := volume))
    have huniq := (kramers_kronig_conductivity (fun _ => 0) (fun _ => 0) hzero).2.2.2.2.2
      dsig (fun _ => 1) hdsig1
    have hfun1 : (fun t : ℝ => dsig t * (1 : ℝ)) = dsig := by ext t; ring
    have hfun0 : (fun t : ℝ => (0 : ℝ) * (0 : ℝ)) = (fun _ => 0) := by ext t; ring
    have hcond0 : ∀ a : ℝ, condDev (fun _ => 0) a = 0 := fun a => by
      unfold condDev causalFT; simp
    have him_eq : ∀ a : ℝ, (condDev (fun t => dsig t * 1) a).im =
        (condDev (fun t => (0 : ℝ) * (0 : ℝ)) a).im := by
      intro a
      rw [hfun1, hfun0, hcond0 a, Complex.zero_im]
      have h := him a
      unfold condFreq at h
      simpa using h
    have hre0 : (condDev dsig ω).re = 0 := by
      have h := huniq.2 him_eq ω
      rw [hfun1, hfun0, hcond0 ω, Complex.zero_re] at h
      exact h
    have him0 : (condDev dsig ω).im = 0 := by
      have h := him ω
      unfold condFreq at h
      simpa using h
    unfold condFreq
    apply Complex.ext
    · simp [hre0]
    · simp [him0]
  refine ⟨hpart1, ?_⟩
  intro x c _ ⟨dsig, hdsig, hformula⟩
  have hdsig1 : IntegrableOn (fun t => dsig t * 1) (Set.Ioi 0) := by simpa using hdsig
  have hpar := (kramers_kronig_conductivity dsig (fun _ => 1) hdsig1).2.2.2.1
  have hfun1 : (fun t : ℝ => dsig t * (1 : ℝ)) = dsig := by ext t; ring
  have him_zero : ∀ ω : ℝ, (condFreq (fun _ => (k : ℂ)) dsig ω).im = 0 := by
    intro ω
    rcases lt_trichotomy ω 0 with hlt | rfl | hgt
    · have hpos : 0 < -ω := neg_pos.mpr hlt
      have hf := hformula (-ω) hpos
      have him_neg : (condDev dsig ((-ω : ℝ) : ℂ)).im = 0 := by
        unfold condFreq at hf
        have h := congrArg Complex.im hf
        rw [Complex.add_im, Complex.ofReal_im, zero_add, Complex.ofReal_im] at h
        exact h
      have hp := (hpar ω).2
      rw [hfun1] at hp
      unfold condFreq
      simp only [Complex.add_im, Complex.ofReal_im, zero_add]
      linarith
    · have hp := (hpar 0).2
      rw [hfun1] at hp
      simp only [neg_zero] at hp
      unfold condFreq
      simp only [Complex.add_im, Complex.ofReal_im, zero_add]
      linarith
    · have hf := hformula ω hgt
      rw [hf, Complex.ofReal_im]
  have hconst := hpart1 dsig hdsig him_zero 1
  have h1 := hformula 1 zero_lt_one
  rw [hconst] at h1
  have hre := congrArg Complex.re h1
  simp only [Complex.ofReal_re, Real.one_rpow, one_mul] at hre
  have hexp_pos : 0 < Real.exp (-1 / c) := Real.exp_pos _
  linarith
