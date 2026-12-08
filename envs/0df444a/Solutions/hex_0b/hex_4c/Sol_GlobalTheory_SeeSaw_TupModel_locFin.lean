-- Prove2me | solution 1 for GlobalTheory.SeeSaw.TupModel.locFin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T05:42:34.125411+00:00
-- url     : https://prove2.me/submissions/011ccea1-8903-4479-8dd4-7f369d3d6f0c

import Mathlib
import Definitions.hex_37.hex_2f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ValLastX
import Definitions.hex_6f.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CmHostImaginaryGeneratorNeZero
import Definitions.hex_ca.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsClosedOfLocallyCompactSpace
import Definitions.hex_23.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AdelicUnitaryTopCong
import Definitions.hex_f8.hex_37.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsCompactParahoricLevelAndContainsLifts
import Definitions.hex_13.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_StepVanOfStepX
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_32.hex_b3.Thm_GlobalTheory_FinWeil_IsHeis_ne_zero
import Theorems.hex_c0.hex_f8.Thm_GlobalTheory_Glob_ExtraTie_ne_zero
import Theorems.hex_f6.hex_73.Thm_GlobalTheory_IndefiniteRowSideFullHecke_CharacterValuation_UnitAt_ne_zero
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_92.hex_4d.Thm_GlobalTheory_LFun_IsParamVec_ne_zero
import Theorems.hex_f6.hex_20.Thm_GlobalTheory_ParahoricCompact_isCompact_levG
import Theorems.hex_b9.hex_5a.Thm_GlobalTheory_ParahoricCompact_isOpen_comap_lev
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SeeSaw GlobalTheory.SeeSaw.TupModel
variable {D : D7} {u : D.what₂.Word}
variable (d : Dat D u) (hb : d.Base)
namespace GlobalTheory.SeeSaw.TupModel
theorem _root_.solution (hg : GlobalTheory.IndefiniteRowSideFullHecke.ThetaSourceAction.NodeGap D) (hLL : GlobalTheory.ChainOnto.LevelLaw D) (h1 : d.Supp1) : (tup d hb).LocFin := by
  intro j σ h P₁ P₂
  have hL1 := hLL hg d.c hb.com j (by omega) (d.st j) (d.st (j + 1)) (hb.st j (by omega)) (hb.st (j + 1) (by omega)) (d.p j)
    (hb.p j (by omega)) P₁
  have hL2 := hLL hg d.c hb.com (j + 1) (by omega) (d.st (j + 1)) (d.st (j + 1 + 1)) (hb.st (j + 1) (by omega))
    (hb.st (j + 1 + 1) (by omega)) (d.p (j + 1)) (hb.p (j + 1) (by omega)) P₂
  refine ⟨Lev.levG (d.st (j + 1)).V (d.st (j + 1)).β (d.st (j + 1)).L, {d.t (j + 1)}, fun k hk => hk.1,
    GlobalTheory.ParahoricCompact.isCompact_levG _ _ _, ?_, fun q hq => Finset.mem_singleton.1 hq ▸ hb.t _, fun k hk =>
      ⟨_, Units.ne_zero _, hL1.2 k hk, hL2.1 k hk⟩, fun _ g hg' h₁ hne => ⟨_, Finset.mem_singleton_self _, ?_⟩⟩
  · convert (GlobalTheory.ParahoricCompact.isOpen_comap_lev (d.st (j + 1)).V (d.st (j + 1)).β (d.st (j + 1)).L).preimage
      (continuous_subtype_val (p := fun x => x ∈ GfC (d.st (j + 1)).V)) using 1
    ext k
    exact ⟨fun hk => hk.2, fun hk => ⟨k.2, hk⟩⟩
  · obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hg')
    exact h1 j σ h P₁ h₁ hne
end GlobalTheory.SeeSaw.TupModel
