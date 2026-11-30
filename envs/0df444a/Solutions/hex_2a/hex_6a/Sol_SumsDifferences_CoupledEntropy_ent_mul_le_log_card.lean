-- Prove2me | solution 1 for SumsDifferences.CoupledEntropy.ent_mul_le_log_card
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:04:00.564423+00:00
-- url     : https://prove2.me/submissions/55609401-b532-4c51-b3e1-56197e3104df

module
public import Mathlib
public import Definitions.hex_e4.hex_7c.Def_SumDifference_FinEntropy
public import Definitions.hex_c8.hex_cc.Def_SumDifference_JointEntropy
public import Definitions.hex_98.hex_1a.Def_SumDifference_CondEntropy
public import Definitions.hex_0b.hex_11.Def_SumDifference_ProductLaw
public import Definitions.hex_ae.hex_8c.Def_SumDifference_EntropySumsetCalculus
public import Theorems.hex_cf.hex_33.Thm_SumsDifferences_CoupledEntropy_IsLaw_nonneg_on
public import Theorems.hex_0a.hex_7b.Thm_SumsDifferences_CoupledEntropy_ent_mul_eq_pushEntropy
public import Theorems.hex_0e.hex_cf.Thm_SumsDifferences_productLaw_nonneg
public import Theorems.hex_52.hex_6f.Thm_SumsDifferences_productLaw_sum
public import Theorems.hex_14.hex_62.Thm_SumsDifferences_pushEntropy_le_log_card


set_option autoImplicit true
@[expose] public section
public section
open Finset Real Pointwise
open SumsDifferences
open SumsDifferences.CoupledEntropy
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
namespace SumsDifferences.CoupledEntropy
theorem _root_.solution {f g : AddMonoidAlgebra ℝ G} (hf : IsLaw f) (hg : IsLaw g)
    {X Y : Finset G} (hX : f.coeff.support ⊆ X) (hY : g.coeff.support ⊆ Y) :
    ent (f * g) ≤ Real.log #(X + Y) := by
  rw [ent_mul_eq_pushEntropy]
  refine pushEntropy_le_log_card (productLaw_nonneg hf.nonneg_on hg.nonneg_on)
    (productLaw_sum hf.2 hg.2) fun ω hω => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_product.mp hω
  exact Finset.add_mem_add (hX h1) (hY h2)
end SumsDifferences.CoupledEntropy
