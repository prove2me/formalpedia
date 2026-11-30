-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TraceSpec.leftMulMatrix_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:49:15.137305+00:00
-- url     : https://prove2.me/submissions/431e4007-0e88-475c-a98e-57e388382f6d

import Mathlib
import Definitions.hex_67.hex_65.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TracePowerSumModEq
import Definitions.hex_1f.hex_27.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TraceIntegralSubringExtension
import Theorems.hex_da.hex_f0.Thm_GlobalTheory_CompanionTheory_TraceSpec_repr_aeval
import Theorems.hex_a6.hex_ad.Thm_GlobalTheory_TraceAeval_powMat_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Module
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TraceSpec
open GlobalTheory.TraceAeval (powMat powMat_map)
namespace GlobalTheory.CompanionTheory.TraceSpec
theorem _root_.solution {F S : Type*} [Field F] [CommRing S] [Algebra F S]
    (pb : PowerBasis F S) :
    Algebra.leftMulMatrix pb.basis pb.gen = powMat pb.dim (minpoly F pb.gen) := by
  ext i j
  have hm : (minpoly F pb.gen).Monic := minpoly.monic pb.isIntegral_gen
  have hne : minpoly F pb.gen ≠ 1 := by
    intro h
    have := pb.natDegree_minpoly
    rw [h, natDegree_one] at this
    have := i.2
    omega
  rw [Algebra.leftMulMatrix_eq_repr_mul, pb.basis_eq_pow j, ← pow_succ']
  have h1 : pb.gen ^ ((j : ℕ) + 1) = aeval pb.gen ((X ^ ((j : ℕ) + 1)) %ₘ minpoly F pb.gen) := by
    rw [aeval_modByMonic_eq_self_of_root (minpoly.aeval F pb.gen)]
    simp
  rw [h1, repr_aeval pb _ (lt_of_lt_of_eq (natDegree_modByMonic_lt _ hm hne) pb.natDegree_minpoly)]
  rfl
end GlobalTheory.CompanionTheory.TraceSpec
