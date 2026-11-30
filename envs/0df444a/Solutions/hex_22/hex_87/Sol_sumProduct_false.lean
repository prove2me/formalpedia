-- Prove2me | solution 1 for sumProduct_false
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-23T02:52:35.988895+00:00
-- url     : https://prove2.me/submissions/2047ab24-8b6c-46a8-b5e6-13e53a22c524

import Definitions.hex_96.hex_14.Def_SumProduct
import Definitions.hex_1e.hex_22.Def_SumProductImport_Solution
import Theorems.hex_e5.hex_79.Thm_DedekindZeta_ConeRadialReduction_mem_normEqOneSurface
import Theorems.hex_f1.hex_5f.Thm_DedekindZeta_Theta_gaussVSchwartz_apply
import Theorems.hex_3d.hex_97.Thm_DedekindZeta_Theta_mixedGaussianSchwartz_apply
import Theorems.hex_43.hex_a4.Thm_SumProduct_idealCountArith_apply_ne
import Theorems.hex_49.hex_17.Thm_SumProduct_latticeEmbed_apply
import Theorems.hex_7c.hex_29.Thm_SumProduct_latticeEquiv_coe
import Theorems.hex_d4.hex_29.Thm_SumProduct_mem_boxMult
import Theorems.hex_de.hex_2e.Thm_SumProduct_mem_cubeSection
import Theorems.hex_6e.hex_43.Thm_SumProduct_sumProduct_false
attribute [local simp] DedekindZeta.ConeRadialReduction.mem_normEqOneSurface
attribute [local simp] DedekindZeta.Theta.gaussVSchwartz_apply
attribute [local simp] DedekindZeta.Theta.mixedGaussianSchwartz_apply
attribute [local simp] SumProduct.idealCountArith_apply_ne
attribute [local simp] SumProduct.latticeEmbed_apply
attribute [local simp] SumProduct.latticeEquiv_coe
attribute [local simp] SumProduct.mem_boxMult
attribute [local simp] SumProduct.mem_cubeSection



set_option autoImplicit true
open scoped NumberField
open Pointwise
theorem _root_.solution (hMartinet : MartinetTotallyRealTowers) :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, ∃ A : Finset ℝ, N ≤ A.card ∧
      ((max (A + A).card (A * A).card : ℕ) : ℝ) ≤ (A.card : ℝ) ^ (2 - c) := by
  exact SumProduct.sumProduct_false (by
    simpa [MartinetTotallyRealTowers, SumProduct.MartinetTotallyRealTowers] using hMartinet)
