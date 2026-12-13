-- Prove2me | solution 1 for ElliottHalberstam.exists_re_riemannZeta_neg
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:13:36.715697+00:00
-- url     : https://prove2.me/submissions/f7aa47a4-62a8-435f-97e1-a0c811b84375

import Mathlib
import Definitions.hex_2e.hex_2f.Def_EH_SiegelApplication

open Finset Filter Topology
open ArithmeticFunction hiding log
open scoped ComplexOrder LSeries.notation
open DirichletCharacter
open ElliottHalberstam
variable {q : ℕ} [NeZero q]
theorem solution {d : ℝ} (hd : 0 < d) :
    ∃ β : ℝ, 1 - d < β ∧ β < 1 ∧ (riemannZeta β).re < 0 := by
  have hto : Tendsto (fun β : ℝ ↦ (β : ℂ)) (𝓝[<] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have := (Complex.continuous_ofReal.tendsto (1 : ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))
      simpa using this
    · filter_upwards [self_mem_nhdsWithin] with β hβ
      have hβ' : β < 1 := hβ
      show (β : ℂ) ≠ 1
      intro h
      have : β = 1 := by exact_mod_cast h
      linarith
  have hre : Tendsto (fun β : ℝ ↦ (((β : ℂ) - 1) * riemannZeta β).re) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
    have := (Complex.continuous_re.tendsto (1 : ℂ)).comp (riemannZeta_residue_one.comp hto)
    rw [Complex.one_re] at this
    exact this
  have hev := hre.eventually (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  have hIoo : Set.Ioo (1 - d) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT (by linarith)
  obtain ⟨β, hβ, hβ2⟩ := (hev.and hIoo).exists
  refine ⟨β, hβ2.1, hβ2.2, ?_⟩
  have e : ((β : ℂ) - 1) * riemannZeta β = (((β - 1 : ℝ)) : ℂ) * riemannZeta β := by
    push_cast; ring
  rw [e, Complex.re_ofReal_mul] at hβ
  have hβ1 : β - 1 < 0 := by linarith [hβ2.2]
  by_contra hcon
  rw [not_lt] at hcon
  nlinarith
