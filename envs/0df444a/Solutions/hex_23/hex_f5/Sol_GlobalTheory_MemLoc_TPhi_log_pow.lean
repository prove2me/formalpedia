-- Prove2me | solution 1 for GlobalTheory.MemLoc.TPhi.log_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T08:56:53.070974+00:00
-- url     : https://prove2.me/submissions/56f2b5a8-e72a-4df9-ac4e-481596b6304a

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_3c.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPrimitiveTiltedRootOfUnityLocalPeriodRingsData
import Definitions.hex_37.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OneAddMulDerivativeTrunc
import Definitions.hex_a9.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AcrisToBdRPlusInjectiveStatement
import Definitions.hex_a1.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLogTeichmullerAcrisEqMuMulUnitStatement
import Definitions.hex_06.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AcrisLogTeichmullerUniqueGaloisFrobeniusBdRStatement
import Definitions.hex_5f.hex_70.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AcrisFrobeniusFontaineTEqMul
import Theorems.hex_4f.hex_02.Thm_GlobalTheory_MemLoc_TPhi_untilt_pow_eq_one
import Theorems.hex_d0.hex_34.Thm_GlobalTheory_MemLoc_LogAdd_log_add
import Theorems.hex_07.hex_58.Thm_GlobalTheory_T_acris_logTeichmuller_unique_galois_frobenius_bdR
import Theorems.hex_59.hex_47.Thm_GlobalTheory_T_exists_log_teichmuller_acris_eq_mu_mul_unit


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
open GlobalTheory GlobalTheory.MemLoc GlobalTheory.MemLoc.TPhi
set_option allowUnsafeReducibility true in
attribute [local irreducible] Per.Acris Per.Bcris
namespace GlobalTheory.MemLoc.TPhi
theorem _root_.solution (l : ℕ) [Fact l.Prime] (j : Per.Acris l →+* Per.BdRp l) (hj : IsCrisP j)
    (e : Per.Fl l) (he : e.untilt = 1) (x : Per.BdRp l) (hx : Per.IsLog l e x) (n : ℕ) :
    ∀ y : Per.BdRp l, Per.IsLog l (e ^ n) y → y = (n : Per.BdRp l) * x := by
  induction n with
  | zero =>
    intro y hy
    have h0 := untilt_pow_eq_one l e he 0
    have h := LogAdd.log_add l (e ^ 0) (e ^ 0) y y y h0 h0 hy hy (by rwa [← pow_add])
    rw [Nat.cast_zero, zero_mul]
    exact left_eq_add.mp h
  | succ n ih =>
    intro y hy
    have hn := untilt_pow_eq_one l e he n
    obtain ⟨s, _, hs, -, -⟩ := GlobalTheory.T.exists_log_teichmuller_acris_eq_mu_mul_unit l (e ^ n) hn
    have hs' := (GlobalTheory.T.acris_logTeichmuller_unique_galois_frobenius_bdR l (e ^ n) s hn hs).2.2.2 j hj
    have h := LogAdd.log_add l (e ^ n) e (j s) x y hn he hs' hx (by rwa [← pow_succ])
    rw [h, ih _ hs', Nat.cast_succ, add_mul, one_mul]
end GlobalTheory.MemLoc.TPhi
