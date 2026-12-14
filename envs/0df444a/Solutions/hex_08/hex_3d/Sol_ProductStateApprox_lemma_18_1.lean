-- Prove2me | solution 1 for ProductStateApprox.lemma_18_1
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:42:16.531184+00:00
-- url     : https://prove2.me/submissions/738e4ddb-bd95-4e76-99b3-235f004b4df2

import Mathlib
import Definitions.hex_f7.hex_e1.Def_ProductStateApprox_Quantum

open Matrix ProductStateApprox
open scoped ComplexOrder

theorem solution {α β γ : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ] (ρ : Matrix (α × β × γ) (α × β × γ) ℂ) (hρ : IsState ρ) :
    qMI ρ = qMI (margAC ρ) + qCMI ρ := by
  have hA : trR ρ = trR (margAC ρ) := by
    ext a a' : 1
    unfold trR margAC
    rw [Fintype.sum_prod_type]
    exact Finset.sum_comm
  have hBR : trL ρ = margBC ρ := rfl
  have hR : trL (margAC ρ) = margC ρ := rfl
  unfold qMI qCMI
  rw [hA, hBR, hR]
  abel
