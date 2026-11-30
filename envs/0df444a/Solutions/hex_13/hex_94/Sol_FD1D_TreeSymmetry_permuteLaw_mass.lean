-- Prove2me | solution 1 for FD1D.TreeSymmetry.permuteLaw_mass
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T08:12:51.080631+00:00
-- url     : https://prove2.me/submissions/6540bf44-e883-4a42-9e00-e5fd366a5b2b

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_e6.hex_61.Def_FD1D_Symmetry

set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open FD1D.TreeSymmetry
open LocalHazard
namespace FD1D.TreeSymmetry
theorem _root_.solution
    {α : Type*} [Fintype α] [DecidableEq α]
    (e : Equiv.Perm α) (μ : FiniteLaw α) (x : α) :
    (permuteLaw e μ).mass x = μ.mass (e.symm x) :=
  rfl
end FD1D.TreeSymmetry
