-- Prove2me | solution 1 for DirichletBridge.complexDirichletResolventZero_hasEigenvalue_real
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:40:59.661628+00:00
-- url     : https://prove2.me/submissions/01efb11a-e571-4eed-a9d8-de8f968a22f7

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_37.hex_5c.Thm_DirichletBridge_dirichletResolventZero_symmetric
public import Theorems.hex_68.hex_96.Thm_DirichletBridge_complexify_hasEigenvalue_real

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
    (hbdd : Bornology.IsBounded Ω) (μ : ℂ)
    (hμ : Module.End.HasEigenvalue (complexDirichletResolventZero Ω hbdd).toLinearMap μ) :
    (μ.re : ℂ) = μ :=
  complexify_hasEigenvalue_real Ω (dirichletResolventZero Ω hbdd)
    (dirichletResolventZero_symmetric Ω hbdd) μ hμ
end DirichletBridge
