-- Prove2me | solution 1 for TransducerLCU.cayleySplitPrivateResolvent
-- status  : ACCEPTED   (prove)
-- author  : @Yuxin
-- created : 2026-12-13T14:29:32.720639+00:00
-- url     : https://prove2.me/submissions/0d7e0591-a5e6-4957-b69f-6405b5b7bf1b

import Mathlib
import Definitions.hex_30.hex_ad.Def_TransducerLCU_CayleyTransducer
import Theorems.hex_2d.hex_39.Thm_TransducerLCU_cayleyPrivateClockBlocks
import Theorems.hex_c4.hex_38.Thm_TransducerLCU_phasePrivateSchurBound

open Matrix TransducerLCU Polynomial
open scoped Matrix.Norms.L2Operator

set_option maxHeartbeats 600000 in
theorem solution
    {Sys Sig Ix : Type} [Fintype Sys] [DecidableEq Sys] [Fintype Sig]
    [DecidableEq Sig] [Fintype Ix] [DecidableEq Ix] (i0 : Ix) (sig0 : Sig) {r : ℕ}
    (D : SharedCircuits (Sig × Sys) Ix r) (hC : 1 ≤ D.Cmax)
    (Up : Matrix Ix Ix ℂ) (hUp : Up ∈ Matrix.unitaryGroup Ix ℂ)
    (P : Fin r → Matrix (Sig × Sys) (Sig × Sys) ℂ)
    (hP : ∀ i, P i ∈ Matrix.unitaryGroup (Sig × Sys) ℂ)
    (hHerm : ∀ j, (D.U P j)ᴴ = D.U P j) :
    let S := cayleySplit D i0 sig0 Up P
    IsUnit (1 - tBlock S) ∧ resolventNorm S ≤ 6 * D.Cmax := by
  letI : DecidableEq (CayRest (Sys := Sys) i0 sig0) :=
    inferInstanceAs (DecidableEq {x : Ix × (Sig × Sys) // ¬ (x.1 = i0 ∧ x.2.1 = sig0)})
  dsimp only
  obtain ⟨H, E, F, T, hSplit, hInv, hR, hE, hF, hHerm'⟩ :=
    cayleyPrivateClockBlocks i0 sig0 D hC Up hUp P hP hHerm
  have hc : (1 : ℝ) ≤ D.Cmax := by exact_mod_cast hC
  have hh := phasePrivateSchurBound H E F T (D.Cmax : ℝ) hc hInv hR hE hF hHerm'
  simpa only [resolventNorm, hSplit] using hh
