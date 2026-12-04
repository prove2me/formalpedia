-- Prove2me | solution 1 for Formalism.L2.Ker.hwB_pOne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T11:21:33.320356+00:00
-- url     : https://prove2.me/submissions/e4b6c01e-79cc-4a58-876d-ed1197e5d9c4

import Mathlib
import Definitions.hex_23.hex_95.Def_Formalism_LocalToGlobal_KernelLattices_InterlaceAll
import Definitions.hex_9f.hex_91.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_BranchMap
import Definitions.hex_14.hex_2a.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_Numeric
import Definitions.hex_1a.hex_a0.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_StdDual
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_ba.hex_52.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardIntegralLatticeExists
import Definitions.hex_59.hex_62.Def_Formalism_LocalRingCardinality_FactDelDualNabla
import Definitions.hex_a8.hex_5b.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_BranchScale
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_cc.hex_6b.Def_Formalism_BranchSandwichDivisors_DivFromPassageAndNorm
import Definitions.hex_0d.hex_22.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_WeylDim
import Definitions.hex_e8.hex_ba.Def_Formalism_SharpRestriction_GlobalSchurBounds_FiniteModelOfAdmissibleTransports
import Definitions.hex_b1.hex_c5.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Wlocal
import Definitions.hex_1b.hex_ac.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_InterlaceDifferenceShiftInvariant
import Theorems.hex_1b.hex_8d.Thm_Formalism_L2_Ker_hwB_prod_zero
import Theorems.hex_87.hex_95.Thm_Formalism_L2_Ker_hwB_pow_zero
import Theorems.hex_a3.hex_86.Thm_Formalism_L2_Ker_hwB_mul_zero
import Theorems.hex_eb.hex_45.Thm_Formalism_L2_Ker_hwB_rE_X
import Theorems.hex_59.hex_14.Thm_Formalism_L2_Ker_hwB_xiB_raise
import Theorems.hex_d8.hex_e8.Thm_Formalism_L2_Ker_hwB_xiB_euler
import Theorems.hex_7b.hex_ed.Thm_Formalism_L2_Ker_hwB_rename_rho
import Theorems.hex_b7.hex_0b.Thm_Formalism_L2_Ker_hwB_ext_rename
import Theorems.hex_d8.hex_2c.Thm_Formalism_L2_Ker_hwB_il

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain
noncomputable section
set_option linter.unusedSimpArgs false
open MvPolynomial NumberField
open scoped Matrix
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Col.Br Formalism.GradedWeylDivisibility
variable {K : Type} [Field K] {n : ℕ}
variable {N : ℕ} (hN : N = n + 1)
namespace Formalism.L2.Ker
theorem _root_.solution (lam : DomWeight N) (sg : DomWeight n) : IsHwRow hN sg (pOne K hN lam sg) := by
  have hz : ∀ a a' : Fin n, rE K N N (iC hN a) (iC hN a')
      (∏ s : Fin n, X (iL hN, iC hN s) ^ (bBr hN lam sg s).toNat) = 0 := by
    intro a a'
    refine hwB_prod_zero _ _ _ fun s _ => hwB_pow_zero _ _ _ ?_
    rw [hwB_rE_X, if_neg]
    exact fun h => lx_iC_ne_iL hN a' h.symm
  unfold pOne
  rw [hwB_ext_rename]
  constructor
  · intro a a' h
    exact hwB_mul_zero _ _ _ (by rw [hwB_rename_rho, hwB_xiB_raise _ _ _ _ h, map_zero]) (hz a a')
  · intro a
    rw [Derivation.leibniz, hz, smul_zero, zero_add, hwB_rename_rho, hwB_xiB_euler _ _ (hwB_il sg), map_smul,
      smul_eq_mul, mul_smul_comm, mul_comm]
end Formalism.L2.Ker
