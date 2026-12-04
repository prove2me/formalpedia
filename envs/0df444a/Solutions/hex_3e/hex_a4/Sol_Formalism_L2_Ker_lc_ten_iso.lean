-- Prove2me | solution 1 for Formalism.L2.Ker.lc_ten_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T00:02:20.012567+00:00
-- url     : https://prove2.me/submissions/80828d25-1582-4bd1-8919-1f9e37d175ed

import Mathlib
import Definitions.hex_1b.hex_ac.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_InterlaceDifferenceShiftInvariant
import Definitions.hex_39.hex_e7.Def_Formalism_LocalToGlobal_LatticeGeometry_GeometryDefinitions_TensorFockHolds
import Definitions.hex_dc.hex_59.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LowerTieChain
import Theorems.hex_6d.hex_12.Thm_Formalism_L2_Ker_lc_fockF_zero_right
import Theorems.hex_b0.hex_52.Thm_Formalism_L2_Ker_lc_fock_ten
import Theorems.hex_59.hex_4a.Thm_Formalism_BranchingDeterminantCap_bs_fock_smul_left
import Theorems.hex_0e.hex_ce.Thm_Formalism_BranchingDeterminantCap_bs_fock_smul_right
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_c4.hex_1b.Thm_Formalism_L2_Ker_nm_fockF_zero_left
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_b2.hex_52.Thm_Formalism_MainNotions_product_first_zeroth_parts_blk_ten
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add
import Theorems.hex_1c.hex_61.Thm_UpperTheory_MU_smul
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Col.Br Formalism.GradedWeylDivisibility Formalism.REAL
open Formalism.BranchingDeterminantCap
variable {ι : Type} [Fintype ι] [DecidableEq ι]
namespace Formalism.L2.Ker
theorem _root_.solution {n n' : ℕ} (J : ι → MvPolynomial (Fin n' × Fin n') ℂ →ₗ[ℂ] MvPolynomial (Fin n × Fin n) ℂ)
    (W : ι → Submodule ℂ (MvPolynomial (Fin n' × Fin n') ℂ)) (b : ι → ℂ)
    (hiso : ∀ τ, ∀ v ∈ W τ, ∀ v' ∈ W τ, fockF (J τ v) (J τ v') = b τ * fockF v v')
    (y : MvPolynomial (ι × Fin n' × Fin n') ℂ) (hy : y ∈ tSpan W) (y' : MvPolynomial (ι × Fin n' × Fin n') ℂ)
    (hy' : y' ∈ tSpan W) :
    fockF (Formalism.MainNotions.product_first_zeroth_parts.blk (fun τ => ⇑(J τ)) y) (Formalism.MainNotions.product_first_zeroth_parts.blk (fun τ => ⇑(J τ)) y') = (∏ τ, b τ) * fockF y y' := by
  induction hy using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨f, hf, rfl⟩ := hp
    induction hy' using Submodule.span_induction with
    | mem q hq =>
      obtain ⟨g, hg, rfl⟩ := hq
      rw [Formalism.MainNotions.product_first_zeroth_parts.blk_ten, Formalism.MainNotions.product_first_zeroth_parts.blk_ten, lc_fock_ten, lc_fock_ten, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun τ _ => hiso τ _ (hf τ) _ (hg τ)
    | zero => rw [map_zero, lc_fockF_zero_right, lc_fockF_zero_right, mul_zero]
    | add y y' _ _ h1 h2 => rw [map_add, fischerInner_add_right, fischerInner_add_right, h1, h2, mul_add]
    | smul c y _ h1 => rw [map_smul, bs_fock_smul_right, bs_fock_smul_right, h1]; ring
  | zero => rw [map_zero, nm_fockF_zero_left, nm_fockF_zero_left, mul_zero]
  | add x x' _ _ h1 h2 => rw [map_add, fischerInner_add_left, fischerInner_add_left, h1, h2, mul_add]
  | smul c x _ h1 => rw [map_smul, bs_fock_smul_left, bs_fock_smul_left, h1]; ring
end Formalism.L2.Ker
