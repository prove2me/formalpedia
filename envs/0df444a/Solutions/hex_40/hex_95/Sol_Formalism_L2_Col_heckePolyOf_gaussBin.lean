-- Prove2me | solution 1 for Formalism.L2.Col.heckePolyOf_gaussBin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T07:03:06.185531+00:00
-- url     : https://prove2.me/submissions/5049b5c7-8bb9-4d25-a669-f424ea20e8ac

import Definitions.hex_4f.hex_5f.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverAlg
import Definitions.hex_ba.hex_01.Def_Formalism_LocalToGlobal_Columns_RhoEqOfSmulEq
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Theorems.hex_91.hex_93.Thm_Formalism_L2_Col_gaussBin_eq_zero
import Theorems.hex_88.hex_94.Thm_P2M_Formalism_L2_Col_blockPoly_succ__2e9c7e6e0caf
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply



set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Module Module.End Formalism.L2.NCov
open Polynomial
variable {L : Type} [Field L]
namespace Formalism.L2.Col
theorem _root_.solution (q n : ℕ) (ν : L) :
    heckePolyOf n q (fun i => ν ^ i * (gaussBin q n i : L)) = blockPoly ν q n := by
  induction n generalizing ν with
  | zero => simp [heckePolyOf, blockPoly, gaussBin]
  | succ n ih =>
    rw [blockPoly_succ', ← ih]
    let T : ℕ → L[X] := fun i =>
      C ((-1) ^ i * (q : L) ^ (i * (i - 1) / 2) * ((ν * q) ^ i * (gaussBin q n i : L))) * X ^ i
    have hS : heckePolyOf n q (fun i => (ν * q) ^ i * (gaussBin q n i : L)) =
        ∑ i ∈ Finset.range (n + 1), T i := rfl
    have hlast : T (n + 1) = 0 := by simp [T, gaussBin_eq_zero q (Nat.lt_succ_self n)]
    have step : ∀ i, C ((-1) ^ (i + 1) * (q : L) ^ ((i + 1) * (i + 1 - 1) / 2) *
        (ν ^ (i + 1) * (gaussBin q (n + 1) (i + 1) : L))) * X ^ (i + 1) =
        T (i + 1) - C ν * X * T i := by
      intro i
      simp only [T]
      rw [Nat.triangle_succ, gaussBin]
      push_cast
      simp only [map_mul, map_add, map_pow, map_neg, map_one]
      ring
    have h0 : C ((-1) ^ 0 * (q : L) ^ (0 * (0 - 1) / 2) * (ν ^ 0 * (gaussBin q (n + 1) 0 : L))) * X ^ 0 =
        T 0 := by simp [T, gaussBin]
    have h1 : ∑ i ∈ Finset.range (n + 1), T (i + 1) + T 0 = ∑ i ∈ Finset.range (n + 1), T i := by
      rw [← Finset.sum_range_succ' T (n + 1), Finset.sum_range_succ, hlast, add_zero]
    rw [hS]
    simp only [heckePolyOf]
    rw [Finset.sum_range_succ', h0, Finset.sum_congr rfl (fun i _ => step i), Finset.sum_sub_distrib,
      ← Finset.mul_sum]
    linear_combination h1
end Formalism.L2.Col
