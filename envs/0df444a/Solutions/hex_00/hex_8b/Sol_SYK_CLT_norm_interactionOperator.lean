-- Prove2me | solution 1 for SYK.CLT.norm_interactionOperator
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:38:41.191981+00:00
-- url     : https://prove2.me/submissions/23c8ccfb-1bcf-4393-bc57-f39b5b49f47d

module
public import Definitions.hex_7b.hex_6f.Def_SYK_CLT_Chaos_PartitionSymmetry
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Definitions.hex_f7.hex_82.Def_SYK_Probability_GaussianChaos_HermiteIBP
public import Definitions.hex_d9.hex_2b.Def_SYK_CLT_Chaos_PartitionDerivatives
public import Definitions.hex_e1.hex_1d.Def_SYK_CLT_Chaos_PartitionHigherDerivatives
public import Theorems.hex_79.hex_92.Thm_SYK_MajoranaSystem_interactionOperator_sq
public import Theorems.hex_20.hex_cf.Thm_SYK_MajoranaSystem_interactionOperator_star


set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Filter
open scoped Topology Matrix.Norms.L2Operator InnerProductSpace
open SYK.GaussianChaos
open SYK SYK.CLT
namespace SYK.CLT
theorem _root_.solution
    {N q : ℕ} {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    (M : MajoranaSystem N (Matrix d d ℂ)) (hq : Even q)
    (I : InteractionIndex N q) :
    ‖M.interactionOperator I‖ = 1 := by
  apply CStarRing.norm_of_mem_unitary
  change star (M.interactionOperator I) * M.interactionOperator I = 1 ∧
    M.interactionOperator I * star (M.interactionOperator I) = 1
  rw [M.interactionOperator_star hq, M.interactionOperator_sq hq]
  exact ⟨rfl, rfl⟩
end SYK.CLT
