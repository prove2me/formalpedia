-- Prove2me | solution 1 for DirichletBridge.complexDirichletResolventZero_dense
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:43:53.826437+00:00
-- url     : https://prove2.me/submissions/dfe9425d-5394-4a4e-90d7-45005ec34161

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_0c.hex_07.Thm_PolyaBridge_InverseOperator_denseRange_of_symmetric_injective
public import Theorems.hex_5d.hex_bd.Thm_DirichletBridge_complexDirichletResolventZero_injective
public import Theorems.hex_09.hex_0e.Thm_DirichletBridge_complexDirichletResolventZero_symmetric
public import Theorems.hex_09.hex_30.Thm_PolyaBridge_ComplexInverseOperator_denseRange_of_symmetric_injective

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
noncomputable section
set_option synthInstance.maxHeartbeats 200000
noncomputable section
noncomputable section
open DirichletBridge
open scoped InnerProductSpace
namespace DirichletBridge
theorem _root_.solution (Ω : Set ℂ) (hopen : IsOpen Ω)
    (hbdd : Bornology.IsBounded Ω) : DenseRange (complexDirichletResolventZero Ω hbdd) :=
  PolyaBridge.ComplexInverseOperator.denseRange_of_symmetric_injective _
    (complexDirichletResolventZero_symmetric Ω hbdd)
    (complexDirichletResolventZero_injective Ω hopen hbdd)
end DirichletBridge
