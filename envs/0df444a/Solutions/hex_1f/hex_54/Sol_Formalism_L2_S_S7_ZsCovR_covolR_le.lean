-- Prove2me | solution 1 for Formalism.L2.S.S7.ZsCovR.covolR_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T16:17:24.380157+00:00
-- url     : https://prove2.me/submissions/56e989f8-58a7-4905-b424-e8b300e8babd

import Definitions.hex_8a.hex_a3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirVolumeRatios_VolumeClassRepresentatives_IwasawaCovolume
import Definitions.hex_15.hex_77.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_Statement
import Definitions.hex_90.hex_08.Def_Formalism_SharpRestriction_CuspSpanNormBounds_MassRatioBoundPower
import Definitions.hex_9b.hex_2b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLemV
import Definitions.hex_4f.hex_63.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLevelGen
import Definitions.hex_f1.hex_4e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeVolRatio
import Definitions.hex_38.hex_85.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirVolumeRatios_VolumeClassRepresentatives_ZsCovR
import Theorems.hex_8a.hex_a1.Thm_Formalism_L2_S_S7_ZsCovR_volgU_le
import Theorems.hex_7b.hex_94.Thm_Formalism_L2_S_S7_ZsCovR_mass_chain
import Theorems.hex_90.hex_82.Thm_Formalism_L2_S_S7_ZsCovR_mass_nonneg
import Theorems.hex_03.hex_ab.Thm_Formalism_L2_S_S7_ZsCovR_fDeg_E
import Theorems.hex_2c.hex_4e.Thm_Formalism_L2_S_S7_ZsCovR_card_F
import Theorems.hex_c7.hex_e6.Thm_Formalism_L2_S_S7_ZsCovR_two_vInv_E
import Theorems.hex_61.hex_ec.Thm_Formalism_L2_S_S7_IwasawaCovolume_volgU_pos
import Theorems.hex_12.hex_64.Thm_Formalism_MainNotions_BridgeLemV_mass_two_le_pow
import Theorems.hex_ea.hex_8b.Thm_Formalism_MainNotions_BridgeLevelGen_finrank_E
import Theorems.hex_91.hex_9d.Thm_Formalism_MainNotions_BridgeVolRatio_one_le_f
import Theorems.hex_51.hex_93.Thm_Formalism_MainNotions_BridgeVolRatio_one_le_rd
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc
import Theorems.hex_b4.hex_4b.Thm_Formalism_MainNotions_MassRatioBoundPower_mass_ratio_rhs_nonneg
import Theorems.hex_0b.hex_0b.Thm_Formalism_MainNotions_MassRatioBoundPower_prod_massRatio_le
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.S7 Formalism.L2.S.S7.ZsCovR
open NumberField Formalism.MainNotions.S Formalism.MainNotions.BridgeLemma Formalism.MainNotions.LeviCoordinates Formalism.L2.S.S7.IwasawaCovolume
variable [Fact Formalism.HermitianLattices.Ext.L3.HermRepUnram]
namespace Formalism.L2.S.S7.ZsCovR
theorem _root_.solution (hMR : Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.MassRatioStd) (X : CData) {n₀ : ℕ} {A : ℝ}
    (hX : X.HypB n₀ A) (hn2 : 2 ≤ X.I.n) :
    covolR X ≤ cn_Y X ^ ((CasimirBaseCount : ℝ) * (X.I.n : ℝ) ^ 2 * (X.I.f : ℝ)) := by
  unfold covolR
  rw [card_F]
  obtain ⟨hset, -, -⟩ := hX
  have hb : (2 : ℝ) ≤ X.b := hset.2.2.1
  have hg : 1 ≤ X.g := hset.2.2.2.2.2.2.2.1
  have hf1 : 1 ≤ X.I.f := Formalism.MainNotions.BridgeVolRatio.one_le_f X.I
  have hrd : 1 ≤ X.I.rd := Formalism.MainNotions.BridgeVolRatio.one_le_rd X.I
  have hE : Formalism.HermitianLatticesTheory.IsCMUnram X.I.E := X.I.cm.cmUnram
  have hd : Module.finrank ℚ X.I.E ≤ 2 * Formalism.HermitianLatticesTheory.fDeg X.I.E := by
    rw [Formalism.MainNotions.BridgeLevelGen.finrank_E, fDeg_E]
  have hchain := mass_chain hMR X.I.E hE X.I.n hn2
  have hvI := two_vInv_E X.I
  have hfD := fDeg_E X.I
  set n := X.I.n with hndef
  set f := X.I.f with hfdef
  set Y := cn_Y X with hY
  have hYdef : Y = (n : ℝ) * f * X.I.rd * (X.g : ℝ) * X.b := rfl
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hf1' : (1 : ℝ) ≤ f := by exact_mod_cast hf1
  have hg1 : (1 : ℝ) ≤ X.g := by exact_mod_cast hg
  have hb1 : (1 : ℝ) ≤ X.b := by linarith
  have hnf : (1 : ℝ) ≤ (n : ℝ) * f := one_le_mul_of_one_le_of_one_le hn1 hf1'
  have hnfr : (1 : ℝ) ≤ (n : ℝ) * f * X.I.rd := one_le_mul_of_one_le_of_one_le hnf hrd
  have hnfrg : (1 : ℝ) ≤ (n : ℝ) * f * X.I.rd * X.g := one_le_mul_of_one_le_of_one_le hnfr hg1
  have hY1' : (n : ℝ) * f * X.I.rd * X.g ≤ Y := by
    rw [hYdef]; exact le_mul_of_one_le_right (by linarith) hb1
  have hY2 : 2 ≤ Y := by rw [hYdef]; nlinarith
  have hY1 : (1 : ℝ) ≤ Y := by linarith
  have hrdY : X.I.rd ≤ Y := by
    calc X.I.rd ≤ (n : ℝ) * f * X.I.rd := le_mul_of_one_le_left (by linarith) hnf
      _ ≤ (n : ℝ) * f * X.I.rd * X.g := le_mul_of_one_le_right (by linarith) hg1
      _ ≤ Y := hY1'
  have hnY : (n : ℝ) ≤ Y := by
    calc (n : ℝ) ≤ (n : ℝ) * f := le_mul_of_one_le_right (by linarith) hf1'
      _ ≤ (n : ℝ) * f * X.I.rd := le_mul_of_one_le_right (by linarith) hrd
      _ ≤ (n : ℝ) * f * X.I.rd * X.g := le_mul_of_one_le_right (by linarith) hg1
      _ ≤ Y := hY1'
  have hfY : (f : ℝ) ≤ Y := by
    calc (f : ℝ) ≤ (n : ℝ) * f := le_mul_of_one_le_left (by linarith) hn1
      _ ≤ (n : ℝ) * f * X.I.rd := le_mul_of_one_le_right (by linarith) hrd
      _ ≤ (n : ℝ) * f * X.I.rd * X.g := le_mul_of_one_le_right (by linarith) hg1
      _ ≤ Y := hY1'

  have hv : 2 * Formalism.HermitianLatticesTheory.vInv X.I.E ≤ Y := by rw [hvI]; exact hrdY
  have hfDY : (Formalism.HermitianLatticesTheory.fDeg X.I.E : ℝ) ≤ Y := by rw [hfD]; exact hfY
  have hprod := Formalism.MainNotions.MassRatioBoundPower.prod_massRatio_le (K := X.I.E) hd n hY2 hnY hv
  rw [hfD] at hprod
  have hmass2 := Formalism.MainNotions.BridgeLemV.mass_two_le_pow hE hY2 hv hfDY
  rw [hfD] at hmass2
  have h8 : (8 : ℝ) ≤ Y ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hY2 3
    norm_num at this
    linarith
  have hvol : volgU n ^ f ≤ Y ^ (3 * (n * n) * f) := by
    calc volgU n ^ f ≤ ((7 : ℝ) ^ (n * n)) ^ f := pow_le_pow_left₀ (volgU_pos n).le (volgU_le n) f
      _ ≤ ((Y ^ 3) ^ (n * n)) ^ f := by
          gcongr
          linarith
      _ = Y ^ (3 * (n * n) * f) := by rw [← pow_mul, ← pow_mul]; ring_nf

  have hpn : 0 ≤ ∏ M ∈ Finset.Icc 3 n, Formalism.HermitianLatticesTheory.massRatioRightSide X.I.E M :=
    Finset.prod_nonneg fun M hM => Formalism.MainNotions.MassRatioBoundPower.mass_ratio_rhs_nonneg (Finset.mem_Icc.1 hM).1
  have hmn : Formalism.HermitianLatticesTheory.mass (Formalism.MainNotions.StandardLattice.stdForm X.I.E n) (Formalism.MainNotions.StandardLattice.stdLat X.I.E n) ≤
      Y ^ (22 * f) * Y ^ ((2 * n + Formalism.MainNotions.MassRatioBoundPower.cZ) * n * f) := by
    rw [hchain]
    exact mul_le_mul hmass2 hprod hpn (by positivity)
  have hexp : 3 * (n * n) * f + (22 * f + (2 * n + Formalism.MainNotions.MassRatioBoundPower.cZ) * n * f) ≤ CasimirBaseCount * n ^ 2 * f := by
    have e1 : 3 * (n * n) * f + (22 * f + (2 * n + Formalism.MainNotions.MassRatioBoundPower.cZ) * n * f) =
        5 * (n * n * f) + 22 * f + Formalism.MainNotions.MassRatioBoundPower.cZ * (n * f) := by ring
    have e2 : CasimirBaseCount * n ^ 2 * f = 27 * (n * n * f) + Formalism.MainNotions.MassRatioBoundPower.cZ * (n * n * f) := by
      unfold CasimirBaseCount; ring
    have h1 : f ≤ n * n * f := Nat.le_mul_of_pos_left f (Nat.mul_pos (by omega) (by omega))
    have h2 : n * f ≤ n * n * f := Nat.mul_le_mul_right f (Nat.le_mul_of_pos_left n (by omega))
    have h3 := Nat.mul_le_mul_left Formalism.MainNotions.MassRatioBoundPower.cZ h2
    rw [e1, e2]
    linarith
  calc volgU n ^ f * Formalism.HermitianLatticesTheory.mass (Formalism.MainNotions.StandardLattice.stdForm X.I.E n) (Formalism.MainNotions.StandardLattice.stdLat X.I.E n)
      ≤ Y ^ (3 * (n * n) * f) * (Y ^ (22 * f) * Y ^ ((2 * n + Formalism.MainNotions.MassRatioBoundPower.cZ) * n * f)) :=
        mul_le_mul hvol hmn (mass_nonneg _ _) (by positivity)
    _ = Y ^ (3 * (n * n) * f + (22 * f + (2 * n + Formalism.MainNotions.MassRatioBoundPower.cZ) * n * f)) := by
        rw [← pow_add, ← pow_add]
    _ ≤ Y ^ (CasimirBaseCount * n ^ 2 * f) := pow_le_pow_right₀ hY1 hexp
    _ = Y ^ ((CasimirBaseCount : ℝ) * (n : ℝ) ^ 2 * (f : ℝ)) := by
        rw [← Real.rpow_natCast]
        congr 1
        push_cast
        ring
end Formalism.L2.S.S7.ZsCovR
