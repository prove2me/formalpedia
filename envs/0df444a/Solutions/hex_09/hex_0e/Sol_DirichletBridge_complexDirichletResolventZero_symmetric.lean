-- Prove2me | solution 1 for DirichletBridge.complexDirichletResolventZero_symmetric
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:39:55.04914+00:00
-- url     : https://prove2.me/submissions/ab9f6eed-71a4-4030-be51-2c29ff5a2297

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_37.hex_5c.Thm_DirichletBridge_dirichletResolventZero_symmetric
public import Theorems.hex_aa.hex_e8.Thm_DirichletBridge_complexify_symmetric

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
noncomputable section
noncomputable section
open DirichletBridge
open MeasureTheory Set Metric Topology
open scoped InnerProductSpace
namespace DirichletBridge
theorem _root_.solution (Ω : Set ℂ)
    (hbdd : Bornology.IsBounded Ω) : (complexDirichletResolventZero Ω hbdd).IsSymmetric :=
  complexify_symmetric Ω (dirichletResolventZero Ω hbdd)
    (dirichletResolventZero_symmetric Ω hbdd)
end DirichletBridge
