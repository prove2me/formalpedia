-- Prove2me | solution 1 for DirichletBridge.variationalEigenvalue_eq_spectral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:45:14.113293+00:00
-- url     : https://prove2.me/submissions/7c817a2d-f6ca-4ed7-b2eb-a7cda1814e5d

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_5e.hex_a1.Thm_DirichletBridge_spectralDirichletEigenvalue_pos
public import Theorems.hex_6e.hex_29.Thm_DirichletBridge_dirichletEigenvalue_eq_spectral

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
noncomputable section
open scoped Topology
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
open DirichletBridge
open MeasureTheory Set Real
open scoped InnerProductSpace
namespace DirichletBridge
theorem _root_.solution (Ω : Set ℂ) (hopen : IsOpen Ω)
    (hne : Ω.Nonempty) (hbdd : Bornology.IsBounded Ω) (j : ℕ) :
    variationalEigenvalue Ω j = spectralDirichletEigenvalue Ω hbdd j := by
  by_cases hj : j = 0
  · subst j
    simp [variationalEigenvalue, dirichletEigenvalue_zero, spectralDirichletEigenvalue]
  · rw [variationalEigenvalue, dirichletEigenvalue_eq_spectral Ω hopen hne hbdd (by omega),
      ENNReal.toReal_ofReal (spectralDirichletEigenvalue_pos Ω hopen hne hbdd (by omega)).le]
end DirichletBridge
