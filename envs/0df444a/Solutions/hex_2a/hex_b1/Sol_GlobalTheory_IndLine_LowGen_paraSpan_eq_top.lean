-- Prove2me | solution 1 for GlobalTheory.IndLine.LowGen.paraSpan_eq_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T02:49:32.376889+00:00
-- url     : https://prove2.me/submissions/8795dc65-22b8-4442-913e-beab64ebe4e7

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_41.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndLineInf
import Definitions.hex_5d.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolEqISupFockDeg
import Definitions.hex_d4.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParaSpan
import Definitions.hex_59.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KStab
import Definitions.hex_d6.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolActs
import Definitions.hex_d1.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRealmapsIsomorphism
import Definitions.hex_18.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBThetaUnfolding
import Definitions.hex_f2.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialDatumActionOfPairStatement
import Definitions.hex_61.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineDecompositionUnipotentStatement
import Definitions.hex_06.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilLineCommutatorActionStatement
import Definitions.hex_ba.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilCompactLineActionStatement
import Definitions.hex_52.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowPartCompactStableStatement
import Definitions.hex_08.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAMatchedDescent
import Theorems.hex_9c.hex_6e.Thm_GlobalTheory_IndLine_LowGen_pGen_of_kStab_adapted
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_6c.hex_79.Thm_GlobalTheory_IndLine_lowPartInf_ne_bot
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_7a.hex_f9.Thm_GlobalTheory_SqZero_IsAway_mem_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_c4.hex_d4.Thm_GlobalTheory_StepData_Level_mem_map
import Theorems.hex_cc.hex_6b.Thm_GlobalTheory_T_low_part_compact_stable


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.IndLine GlobalTheory.IndLine.LowGen
open GlobalTheory.IndLine.PGenReal
namespace GlobalTheory.IndLine.LowGen
theorem _root_.solution : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (B : Base F E) (b a' : ℕ) (G : Geo σ (b + 2) a') (G₁ : Geo σ b a') (H : Plane E (b + 2) b)
    (H' : Plane E (b + 2 + a') (b + a')), CfgA B G G₁ H H' →
    ∀ (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W) (R : RealMaps F (b + 2) a') (Rf : FinMaps F (b + 2) a'),
      IsMatched B G X om om' R Rf → paraSpan B G.M om G₁.W H' R.p = ⊤ := by
  intro hKP F E _ _ _ _ _ σ B b a' G G₁ H H' hC X om om' R Rf hM
  have hne : lowPartInf B G.M R.p ≠ ⊥ := by
    haveI := hM.real.nontriv
    obtain ⟨y, hy⟩ := exists_ne (0 : R.Pi)
    have hy' : y ∈ (G.M.Pol B.ψ B.emb).map R.p := hM.real.quot.onto ▸ Submodule.mem_top
    obtain ⟨f, hf, rfl⟩ := Submodule.mem_map.1 hy'
    exact lowPartInf_ne_bot B G.M R.p ⟨f, hf, hy⟩
  have hgen := pGen_of_kStab_adapted hKP hC.hH' hM _ hne (GlobalTheory.T.low_part_compact_stable hKP F E σ B _ _ G X om om' R Rf hM)
  refine sInf_eq_top.2 fun S hS => hgen S hS.1 (fun γ hγ hu => hS.2 γ hγ (Or.inl hu)) ?_
  rintro γ hγ ⟨t, γ₁, hγ₁, hl⟩
  exact hS.2 γ hγ (Or.inr ⟨γ₁, hγ₁, t, hl⟩)
end GlobalTheory.IndLine.LowGen
