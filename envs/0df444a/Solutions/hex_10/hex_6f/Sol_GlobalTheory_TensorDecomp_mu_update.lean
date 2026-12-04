-- Prove2me | solution 1 for GlobalTheory.TensorDecomp.mu_update
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T14:43:24.54649+00:00
-- url     : https://prove2.me/submissions/c96985f3-c4b3-492d-bcfc-856c83fc3f31

import Mathlib
import Definitions.hex_5a.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PiTensorSubmoduleEqTopOfAbsolutelyIrreducibleSta
import Definitions.hex_fd.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsTensorDecompositionCommutingFamilies
import Theorems.hex_73.hex_75.Thm_GlobalTheory_TensorDecomp_prodAt_erase_commute
import Theorems.hex_3f.hex_e8.Thm_GlobalTheory_TensorDecomp_res_apply
import Theorems.hex_ef.hex_00.Thm_GlobalTheory_TensorDecomp_mu_apply
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.TensorDecomp
open GlobalTheory.Chain.IoLift Module
variable {ι : Type} [Fintype ι] {W : Type} [AddCommGroup W] [Module ℂ W] {G : ι → Type}
  {a : ∀ i, G i → Module.End ℂ W} (hc : ∀ i j, i ≠ j → ∀ g h, a i g * a j h = a j h * a i g)
  {w₀ : W} (s : ∀ i, cyc a i w₀ →ₗ[ℂ] alg a i)
variable (hs : ∀ i y, (s i y : Module.End ℂ W) w₀ = y)
include hs
namespace GlobalTheory.TensorDecomp
theorem _root_.solution {dec : DecidableEq ι} (x : ∀ i, cyc a i w₀) (i : ι) (g : G i) :
    mu hc s hs (Function.update x i (res a i w₀ g (x i))) = a i g (mu hc s hs x) := by
  rw [mu_apply, mu_apply, prodAt_univ_update hc s hs, res_apply, prodAt_univ_apply hc s hs x i]
  exact (LinearMap.congr_fun (prodAt_erase_commute hc s x i (gen_mem_alg i g)).eq (x i : W)).symm
end GlobalTheory.TensorDecomp
