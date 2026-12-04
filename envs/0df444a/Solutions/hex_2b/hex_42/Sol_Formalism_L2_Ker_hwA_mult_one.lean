-- Prove2me | solution 1 for Formalism.L2.Ker.hwA_mult_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T11:21:29.957704+00:00
-- url     : https://prove2.me/submissions/5b481ed0-0ac3-4e90-87f2-80211e075ffd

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
import Theorems.hex_18.hex_1d.Thm_Formalism_L2_Ker_hwA_slice_unique
import Theorems.hex_d7.hex_33.Thm_Formalism_L2_Ker_hwA_top
import Theorems.hex_d5.hex_90.Thm_Formalism_L2_Ker_hwA_isHwRow_sub
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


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
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Col.Br Formalism.GradedWeylDivisibility
variable {K : Type} [Field K] [CharZero K] {N n : ℕ} (hN : N = n + 1)
namespace Formalism.L2.Ker
theorem _root_.solution (lam : DomWeight N) (sg : DomWeight n) (f ξ : MvPolynomial (Fin N × Fin N) K)
    (hf : f ∈ nablaSq K N lam) (hw : IsHwRow hN sg f) (hξ : ξ ∈ nablaSq K N lam) (hwξ : IsHwRow hN sg ξ) (hne : ξ ≠ 0) :
    ∃ κ : K, f = κ • ξ := by
  obtain ⟨m, hm, hs⟩ := hwA_top hN lam sg ξ hξ hwξ hne
  refine ⟨coeff m f / coeff m ξ, ?_⟩
  by_contra hcon
  have hH : f - (coeff m f / coeff m ξ) • ξ ≠ 0 := fun h => hcon (sub_eq_zero.1 h)
  obtain ⟨m', hm', hs'⟩ := hwA_top hN lam sg _ (Submodule.sub_mem _ hf (Submodule.smul_mem _ _ hξ))
    (hwA_isHwRow_sub hN sg f ξ _ hw hwξ) hH
  rw [hwA_slice_unique hN _ _ m' m hs' hs] at hm'
  apply mem_support_iff.1 hm'
  rw [coeff_sub, coeff_smul, smul_eq_mul, div_mul_cancel₀ _ (mem_support_iff.1 hm), sub_self]
end Formalism.L2.Ker
