-- Prove2me | solution 1 for Formalism.L2.DIV.hg_of_sizeG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-10T04:46:44.596821+00:00
-- url     : https://prove2.me/submissions/b211ccb3-321d-43db-8df9-fff5ebc050c8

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
import Theorems.hex_b1.hex_b9.Thm_Formalism_L2_DIV_one_le_Q
import Theorems.hex_06.hex_12.Thm_Formalism_L2_DIV_QOfR_le_record
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_6f.hex_f1.Thm_Formalism_MainNotions_BridgeLemma_one_le_b
import Theorems.hex_5f.hex_5d.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_k_two
import Theorems.hex_2f.hex_bf.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_one_le_b
import Theorems.hex_98.hex_02.Thm_Formalism_MainNotions_DIV_one_le_b
import Theorems.hex_e4.hex_c4.Thm_Formalism_MainNotions_Lnk_one_le_b
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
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
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.Indef Formalism.BasicNotions
open Formalism.LatticeIndexTer (ph)
open Formalism.MainNotions
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 I0 Ty T : Type} {m : ℕ}
variable {D : D7} (L : SizeData₂ D) (Del h0 : ℕ)
namespace Formalism.L2.DIV
theorem _root_.solution (hSG : SizeG L) {A3 : FamIn3 K G Pl0 I0 Ty T m} {eJz : A3.fam3.base3.J ≃ Fin (ofRecord D L Del h0).R.m}
    {Nc : ℝ} {Zsc : DefSub A3.fam3.amb3 → IndefScale A3.fam3.base3} (hZ : ClosedScale3 A3 (ofRecord D L Del h0) eJz Nc Zsc)
    (Zs : DefSub A3.fam3.amb3) (C CH B : ℝ)
    (hB : B ≤ L.sc.b ^ 2) (hCH : L.sc.x ^ CH ≤ L.sc.b) (hG : 28 * Real.log (Fintype.card G) ≤ L.sc.b ^ 2)
    (hfr : 72 * (D.R.f : ℝ) * (D.R.r : ℝ) ≤ L.sc.b ^ 6) :
    24 * ((ofRecord D L Del h0).R.f : ℝ) * ((ofRecord D L Del h0).R.r : ℝ) *
        QOfR B ((Zsc Zs).num C CH) ≤
      (((min ((ofRecord D L Del h0).g 0) ((ofRecord D L Del h0).g 1)) : ℕ) : ℝ) := by
  have hb1 : 1 ≤ L.sc.b := (ofRecord D L Del h0).one_le_b
  have hQ := QOfR_le_record L Del h0 hZ Zs C CH B hB hCH hG
  have hQ1 : 1 ≤ QOfR B ((Zsc Zs).num C CH) := one_le_Q _ _
  have hfr0 : 0 ≤ 24 * (D.R.f : ℝ) * (D.R.r : ℝ) := by positivity
  have hk : (1 : ℝ) ≤ (D.R.k : ℝ) := by
    have h2 : 2 ≤ D.R.k := (ofRecord D L Del h0).k_two
    exact_mod_cast (show 1 ≤ D.R.k by omega)
  have h8 : L.sc.b ^ 8 ≤ ((D.R.k : ℝ) * L.sc.b) ^ 8 := by
    apply pow_le_pow_left₀ (by linarith)
    nlinarith
  have hmain : 24 * (D.R.f : ℝ) * (D.R.r : ℝ) *
      QOfR B ((Zsc Zs).num C CH) ≤ L.sc.b ^ 8 := by
    calc 24 * (D.R.f : ℝ) * (D.R.r : ℝ) * QOfR B ((Zsc Zs).num C CH)
        ≤ 24 * (D.R.f : ℝ) * (D.R.r : ℝ) * (3 * L.sc.b ^ 2) := mul_le_mul_of_nonneg_left hQ hfr0
      _ = (72 * (D.R.f : ℝ) * (D.R.r : ℝ)) * L.sc.b ^ 2 := by ring
      _ ≤ L.sc.b ^ 6 * L.sc.b ^ 2 := mul_le_mul_of_nonneg_right hfr (by positivity)
      _ = L.sc.b ^ 8 := by ring
  have hg : ∀ i : Fin 2, L.sc.b ^ 8 ≤ (D.host.g i : ℝ) := fun i => h8.trans (hSG i i).1
  show 24 * (D.R.f : ℝ) * (D.R.r : ℝ) * QOfR B ((Zsc Zs).num C CH) ≤
    (((min (D.host.g 0) (D.host.g 1)) : ℕ) : ℝ)
  rw [Nat.cast_min]
  exact le_min (hmain.trans (hg 0)) (hmain.trans (hg 1))
end Formalism.L2.DIV
