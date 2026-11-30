-- Prove2me | solution 1 for DirichletBridge.variationalEigenvalue_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:45:25.495914+00:00
-- url     : https://prove2.me/submissions/dd4f9406-b2d9-432e-b753-66d33d5bf8a7

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_27.hex_4f.Thm_dirichletEigenvalue_lt_top
public import Theorems.hex_91.hex_db.Thm_dirichletEigenvalue_pos


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open DirichletBridge
open MeasureTheory Set Real
namespace DirichletBridge
theorem _root_.solution {Ω : Set ℂ} (hopen : IsOpen Ω)
    (hne : Ω.Nonempty) (hbdd : Bornology.IsBounded Ω) {j : ℕ} (hj : 1 ≤ j) :
    0 < variationalEigenvalue Ω j :=
  ENNReal.toReal_pos_iff.mpr
    ⟨dirichletEigenvalue_pos Ω hbdd hj, dirichletEigenvalue_lt_top hopen hne j⟩
end DirichletBridge
