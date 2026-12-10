-- Prove2me | solution 1 for Formalism.L2.DIV.Arith4S.errB_rec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T04:47:03.924486+00:00
-- url     : https://prove2.me/submissions/08bf3a51-f204-4409-89e1-acf730020e87

import Mathlib
import Definitions.hex_e3.hex_b3.Def_Formalism_LocalToGlobal_Divisibility_NumericScaleExponentEqExtended
import Definitions.hex_d1.hex_90.Def_Formalism_LocalToGlobal_Divisibility_TwistedPlaceEtaSumLeExtended
import Definitions.hex_a0.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_ConstantGeTwentyEightAlt
import Definitions.hex_59.hex_67.Def_Formalism_LocalToGlobal_Divisibility_SmallTies
import Definitions.hex_22.hex_ae.Def_Formalism_LocalToGlobal_GroupLattices_JointServices_VwResChar
import Definitions.hex_a2.hex_07.Def_Formalism_LocalToGlobal_Divisibility_NumbersLemmas
import Definitions.hex_1f.hex_55.Def_Formalism_LocalToGlobal_Divisibility_NumbersLink
import Definitions.hex_9c.hex_ce.Def_Formalism_LocalToGlobal_Divisibility_ZscOfNum
import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_9b.hex_41.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_ConstRankBaseLePolyFourth
import Definitions.hex_38.hex_bf.Def_Formalism_SharpRestriction_Divisibility_HookProducts_LwPNonneg
import Definitions.hex_65.hex_1f.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_GZeroLogBound
import Definitions.hex_54.hex_a0.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityConstruction_RBLam
import Definitions.hex_29.hex_d8.Def_Formalism_LocalToGlobal_Divisibility_EigenvalueSumLeClosedOf
import Theorems.hex_5f.hex_9b.Thm_Formalism_L2_DIV_one_le_unitE
import Theorems.hex_f3.hex_19.Thm_Formalism_L2_DIV_Arith4S_unitE_le_rec
import Theorems.hex_e2.hex_d7.Thm_Formalism_L2_DIV_RecNums_ofNum_errB
import Theorems.hex_4c.hex_9e.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_m_le
import Theorems.hex_8f.hex_0f.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_one_le_szPol
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_33.hex_fe.Thm_Formalism_MainNotions_Lnk_Nc_nonneg
import Theorems.hex_9f.hex_b9.Thm_Formalism_MainNotions_Lnk_m_le
import Theorems.hex_3e.hex_01.Thm_Formalism_MainNotions_Nc_nonneg
import Theorems.hex_ae.hex_d8.Thm_Formalism_MainNotions_WeightDegreeSizes_Nc_nonneg
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_64.hex_91.Thm_GZeroLogBound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV Formalism.L2.DIV.Arith4S
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.Indef
open NumberField IsDedekindDomain
open Formalism.MainNotions.DIV.Proofs Formalism.MainNotions.DIV.Proofs.HHParts
variable {D : D7} (L : SizeData₂ D) (Del h0 : ℕ)
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 I0 Ty T : Type} {m : ℕ}
namespace Formalism.L2.DIV.Arith4S
theorem _root_.solution {J : Type} [Fintype J] (eJ : J ≃ Fin (ofRecord D L Del h0).R.m)
    (δ : Code (ofRecord D L Del h0)) (Tl : ℕ) (lam0 C0 ce Ch Sw C1 : ℝ)
    (H : (ofRecord D L Del h0).NumFacts δ L.Nc lam0 C0 ce Ch Sw C1) (hce : 0 ≤ ce) :
    (RecNums.ofNum (ofRecord D L Del h0) eJ δ Tl L.Nc lam0 C0 ce Ch Sw C1 H).errB ≤ 2 * ce * szPol L ^ 5 * L.sc.b := by
  rw [RecNums.ofNum_errB]
  have hu := unitE_le_rec L Del h0
  have hu0 : 0 ≤ (ofRecord D L Del h0).unitE L.Nc := by
    have := one_le_unitE (ofRecord D L Del h0) (Nc_nonneg L); linarith
  have hm := m_le L
  have h1 : (0:ℝ) ≤ D.R.m := Nat.cast_nonneg _
  have e : (ofRecord D L Del h0).sc.x ^ (ofRecord D L Del h0).sc.eps * ((ofRecord D L Del h0).B0 + L.Nc) =
      (ofRecord D L Del h0).unitE L.Nc := rfl
  show ce * (D.R.m : ℝ) * ((ofRecord D L Del h0).sc.x ^ (ofRecord D L Del h0).sc.eps * ((ofRecord D L Del h0).B0 + L.Nc)) ≤ _
  rw [e]
  have a : (D.R.m : ℝ) * (ofRecord D L Del h0).unitE L.Nc ≤ szPol L * (2 * szPol L ^ 4 * L.sc.b) :=
    mul_le_mul hm hu hu0 (by linarith [one_le_szPol L])
  calc ce * (D.R.m : ℝ) * (ofRecord D L Del h0).unitE L.Nc = ce * ((D.R.m : ℝ) * (ofRecord D L Del h0).unitE L.Nc) := by ring
    _ ≤ ce * (szPol L * (2 * szPol L ^ 4 * L.sc.b)) := mul_le_mul_of_nonneg_left a hce
    _ = 2 * ce * szPol L ^ 5 * L.sc.b := by ring
end Formalism.L2.DIV.Arith4S
