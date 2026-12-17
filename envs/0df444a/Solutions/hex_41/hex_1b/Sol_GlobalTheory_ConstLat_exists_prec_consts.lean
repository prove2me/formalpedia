-- Prove2me | solution 1 for GlobalTheory.ConstLat.exists_prec_consts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T12:37:43.542057+00:00
-- url     : https://prove2.me/submissions/0d0a1899-c9a9-4772-8c99-1d7746867f1e

import Mathlib
import Definitions.hex_21.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNonarchimedeanW
import Definitions.hex_26.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationPowerBounds
import Theorems.hex_4a.hex_b9.Thm_GlobalTheory_ConstLat_w_prime_lt_one
import Theorems.hex_9f.hex_6a.Thm_GlobalTheory_ConstLat_w_prime_pow_le_w_nat
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_f0.hex_89.Thm_GlobalTheory_AddLaw_Represents_ne_zero
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_1f.hex_30.Thm_GlobalTheory_ChowHt_IsChowFormCycle_ne_zero
import Theorems.hex_0c.hex_67.Thm_GlobalTheory_ChowHt_IsChowFormInt_pos
import Theorems.hex_a5.hex_be.Thm_GlobalTheory_CompHt_IsImageDeg_pos
import Theorems.hex_7e.hex_8b.Thm_GlobalTheory_ConstLat_RelFlag_ne_zero
import Theorems.hex_f2.hex_99.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ne_zero
import Theorems.hex_17.hex_3f.Thm_GlobalTheory_FamFree_IsSecBasis_ne_zero
import Theorems.hex_61.hex_61.Thm_GlobalTheory_ThetaFn_HasAnConst_ne_zero
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_78.hex_7f.Thm_ReciprocityTheory_PGsh_Up_U3_IsTeich_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam.Pad GlobalTheory.TrivFlag GlobalTheory.WholeFlag GlobalTheory.ConstLat
open scoped Classical
set_option autoImplicit false
open GlobalTheory GlobalTheory.ConstLat
namespace GlobalTheory.ConstLat
theorem _root_.solution : ∀ {F : Type} [Field F] [NumberField F] (p n k : ℕ), p.Prime → n ≠ 0 → ∃ k' : ℕ,
    ∀ v : HeightOneSpectrum (𝓞 F), resP v = p → ∀ e : Ext v,
      e.w (p : AlgebraicClosure F) ^ k' / e.w (n : AlgebraicClosure F) ^ 3 ≤ e.w (p : AlgebraicClosure F) ^ k ∧
      e.w (p : AlgebraicClosure F) ^ k' / e.w (n : AlgebraicClosure F) ^ 2 < 1 ∧ e.w (p : AlgebraicClosure F) ^ k' < 1 := by
  intro F _ _ p n k hp hn
  refine ⟨k + 3 * n + 1, fun v hv e => ?_⟩
  have hwp := w_prime_lt_one hv e
  have hP0 : 0 < e.w (p : AlgebraicClosure F) :=
    e.w.pos (Nat.cast_ne_zero.2 hp.ne_zero)
  have hlow := w_prime_pow_le_w_nat hp hv e hn
  set P := e.w (p : AlgebraicClosure F)
  set N := e.w (n : AlgebraicClosure F)
  have hPn : 0 < P ^ n := pow_pos hP0 n
  have hN0 : 0 < N := hPn.trans_le hlow
  refine ⟨?_, ?_, ?_⟩
  · rw [div_le_iff₀ (pow_pos hN0 3)]
    calc P ^ (k + 3 * n + 1) = P ^ k * (P ^ n) ^ 3 * P := by ring
      _ ≤ P ^ k * (P ^ n) ^ 3 * 1 := mul_le_mul_of_nonneg_left hwp.le (by positivity)
      _ ≤ P ^ k * N ^ 3 := by
        rw [mul_one]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hPn.le hlow 3) (by positivity)
  · rw [div_lt_one (pow_pos hN0 2)]
    calc P ^ (k + 3 * n + 1) = (P ^ n) ^ 2 * (P ^ (k + n + 1)) := by ring
      _ < (P ^ n) ^ 2 * 1 := mul_lt_mul_of_pos_left (pow_lt_one₀ hP0.le hwp (by omega)) (by positivity)
      _ ≤ N ^ 2 := by rw [mul_one]; exact pow_le_pow_left₀ hPn.le hlow 2
  · exact pow_lt_one₀ hP0.le hwp (by omega)
end GlobalTheory.ConstLat
