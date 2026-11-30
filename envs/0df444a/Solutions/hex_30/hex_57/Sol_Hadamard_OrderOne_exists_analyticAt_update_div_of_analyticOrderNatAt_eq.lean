-- Prove2me | solution 1 for Hadamard.OrderOne.exists_analyticAt_update_div_of_analyticOrderNatAt_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T09:45:48.16689+00:00
-- url     : https://prove2.me/submissions/d81c2f4d-f203-46c6-ad9b-66f5428f9276

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.Order
import Definitions.hex_91.hex_fa.Def_Hadamard_OrderOne_QuotientCancellation

set_option autoImplicit false
open Complex Filter Topology
open scoped Topology
open Hadamard
open Hadamard.OrderOne
namespace Hadamard.OrderOne
theorem _root_.solution
    {f g : ℂ → ℂ} {a : ℂ}
    (hf : AnalyticAt ℂ f a) (hg : AnalyticAt ℂ g a)
    (hf' : analyticOrderAt f a ≠ ⊤) (hg' : analyticOrderAt g a ≠ ⊤)
    (hord : analyticOrderNatAt f a = analyticOrderNatAt g a) :
    ∃ q : ℂ, AnalyticAt ℂ (fun z => if z = a then q else f z / g z) a := by
  classical
  set n : ℕ := analyticOrderNatAt f a
  obtain ⟨F, hF_an, hF_ne, hF_eq⟩ := (hf.analyticOrderAt_ne_top).1 hf'
  obtain ⟨G, hG_an, hG_ne, hG_eq⟩ := (hg.analyticOrderAt_ne_top).1 hg'
  have hn : analyticOrderNatAt g a = n := by simpa [n] using hord.symm
  have hF_eq' : f =ᶠ[𝓝 a] fun z => (z - a) ^ n * F z := by
    filter_upwards [hF_eq] with z hz
    simpa [smul_eq_mul, n] using hz
  have hG_eq' : g =ᶠ[𝓝 a] fun z => (z - a) ^ n * G z := by
    filter_upwards [hG_eq] with z hz
    simpa [smul_eq_mul, hn, n] using hz
  let q : ℂ := F a / G a
  refine ⟨q, ?_⟩
  have h_model : AnalyticAt ℂ (fun z => F z / G z) a := hF_an.div hG_an hG_ne
  have h_model : AnalyticAt ℂ (fun z => F z / G z) a := hF_an.div hG_an hG_ne
  have h_congr :
      (fun z => F z / G z) =ᶠ[𝓝 a] (fun z => if z = a then q else f z / g z) := by
    filter_upwards [hF_eq', hG_eq'] with z hfz hgz
    by_cases hz : z = a
    · subst hz
      simp [q]
    · have hza : z - a ≠ 0 := sub_ne_zero.mpr hz
      have hpow : (z - a) ^ n ≠ 0 := pow_ne_zero n hza
      have hquot : f z / g z = F z / G z := by
        calc
          f z / g z = ((z - a) ^ n * F z) / ((z - a) ^ n * G z) := by simp [hfz, hgz]
          _ = F z / G z := by
            simp [mul_div_mul_left (c := (z - a) ^ n) (F z) (G z) hpow]
      simp [q, hz, hquot]
  exact h_model.congr h_congr
end Hadamard.OrderOne
