-- Prove2me | solution 1 for Formalism.L2.SG.Pf.BunEx.unipotence_mod_g
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T16:25:23.465609+00:00
-- url     : https://prove2.me/submissions/d0b37ef7-5efd-4bcd-8e69-5001bffd2161

import Mathlib
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_17.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RightRegularIsometricMultiplicative
import Definitions.hex_aa.hex_c6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RrdStronglyMeasurable
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_2b.hex_f7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_ProjRows
import Definitions.hex_29.hex_ab.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_ConstructionA
import Definitions.hex_a2.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_ConstructionB
import Definitions.hex_e1.hex_d8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_ConstructionD
import Definitions.hex_82.hex_99.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_AdIndexEq
import Definitions.hex_1c.hex_46.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLitG
import Definitions.hex_45.hex_c4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_UnitaryPointsRankZeroSubsingleton
import Definitions.hex_67.hex_1d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SettingBlocks
import Definitions.hex_b7.hex_dd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_WuDecayPf
import Definitions.hex_e7.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelSubgroupCharacterUnitary
import Definitions.hex_1d.hex_9b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_BunExists
import Theorems.hex_ba.hex_b7.Thm_Formalism_L2_SG_Pf_BunEx_Unip_iter
import Theorems.hex_65.hex_98.Thm_Formalism_L2_SG_Pf_BunEx_Unip_Gs_zero
import Theorems.hex_42.hex_46.Thm_Formalism_L2_SG_Pf_BunEx_Unip_Gs_top
import Theorems.hex_f7.hex_d5.Thm_Formalism_L2_SG_Pf_BunEx_Unip_mL_pow
import Theorems.hex_22.hex_7d.Thm_Formalism_L2_SG_Pf_BunEx_Unip_mL_dvd
import Theorems.hex_aa.hex_4f.Thm_Formalism_L2_SG_Pf_unitaryCongruence_Mo_mono
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Pf.unitaryCongruence Matrix
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.BunEx
namespace Formalism.L2.SG.Pf.BunEx
theorem _root_.solution : UnipCore := by
  intro I g g₀ r k e0 f0 z0 bw bwd ew hg hdiv hn hmem hgram hzz hW hidem horth hint hbw hbwd hdual hspan x hx y hy
  have h : Unip.FH I g e0 f0 z0 bw bwd ew := ⟨hmem, hgram, hzz, hW, horth, hbw, hbwd, hdual, hspan⟩
  have hN : ((I.fmat x - 1) ^ (2 * r + 1 + k)) *ᵥ y ∈ mL I g := by
    have := Unip.iter h hx.1 hx.2 (2 * r + 1 + k) 0 y (by
      rw [Nat.zero_add]
      exact Mo_mono I Unip.Gs_top (h.span y hy))
    rw [Unip.Gs_zero] at this
    have e : Mo I g (∅ : Set (VA I)) = mL I g := by
      unfold Mo; rw [Submodule.span_empty, bot_sup_eq]
    rwa [e] at this
  have hpow : (I.fmat x - 1) ^ I.n = (I.fmat x - 1) ^ (I.n - (2 * r + 1 + k)) * (I.fmat x - 1) ^ (2 * r + 1 + k) := by
    rw [← pow_add]; congr 1; omega
  rw [hpow, ← Matrix.mulVec_mulVec]
  exact Unip.mL_dvd hdiv _ (Unip.mL_pow hx.1 _ _ hN)
end Formalism.L2.SG.Pf.BunEx
