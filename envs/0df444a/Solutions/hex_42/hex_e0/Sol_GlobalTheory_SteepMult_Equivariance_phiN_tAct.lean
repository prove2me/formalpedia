-- Prove2me | solution 1 for GlobalTheory.SteepMult.Equivariance.phiN_tAct
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:29:07.622068+00:00
-- url     : https://prove2.me/submissions/f01023d1-8b10-4b01-b1be-2c95eb8c6f0a

import Mathlib
import Definitions.hex_0d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrActApply
import Definitions.hex_93.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiltrationMapEquivariant
import Theorems.hex_f0.hex_e1.Thm_GlobalTheory_SteepMult_Equivariance_bracket_eNC
import Theorems.hex_da.hex_8c.Thm_GlobalTheory_SteepMult_Equivariance_mul_prod_ofFn
import Theorems.hex_c3.hex_e6.Thm_GlobalTheory_SteepMult_Equivariance_sum_update_swap
import Theorems.hex_d9.hex_85.Thm_GlobalTheory_SteepMult_kpart_of_isKC
import Theorems.hex_d3.hex_e5.Thm_GlobalTheory_SteepMult_phiN_apply
import Theorems.hex_39.hex_04.Thm_GlobalTheory_SteepMult_restrAct_apply
import Theorems.hex_8f.hex_32.Thm_GlobalTheory_SteepMult_tAct_apply
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.SteepMult
open GlobalTheory GlobalTheory.SteepMult GlobalTheory.SteepMult.Equivariance
variable {R S : ℕ}
theorem solution : ∀ (R S : ℕ) (M : GKMod R S) (N : Submodule ℂ M.V) (hN : KStable M.act N) (k : ℕ) (Z : Mat R S),
    IsKC Z → ∀ Ψ : (Fin k → NC R S) → N,
      phiN M.act N k (tAct k (restrAct M.act N hN) Z Ψ) = M.act Z (phiN M.act N k Ψ) := by
  intro R S M N hN k Z hZ Ψ
  have h : ∀ x : NC R S, M.act Z * M.act (eNC x) =
      M.act (eNC x) * M.act Z + ∑ y, adP Z y x • M.act (eNC y) := by
    intro x
    have h1 := M.lie Z (eNC x)
    rw [bracket_eNC hZ, map_sum] at h1
    simp only [map_smul] at h1
    rw [h1]; abel
  have hw : ∀ (g : Fin k → NC R S) (v : M.V), M.act Z (word M.act g v) = word M.act g (M.act Z v) +
      ∑ i, ∑ y, adP Z y (g i) • word M.act (Function.update g i y) v := by
    intro g v
    have := congrArg (fun T : Module.End ℂ M.V => T v)
      (mul_prod_ofFn (fun x => M.act (eNC x)) (M.act Z) (adP Z) h k g)
    simpa [word, LinearMap.sum_apply] using this
  simp only [phiN_apply, tAct_apply, map_sum, hw, Submodule.coe_add, Submodule.coe_sum, Submodule.coe_smul,
    restrAct_apply, kpart_of_isKC hZ, map_add, map_smul, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact sum_update_swap i (fun g g' y x => adP Z y x • word M.act g (Ψ g' : M.V))
