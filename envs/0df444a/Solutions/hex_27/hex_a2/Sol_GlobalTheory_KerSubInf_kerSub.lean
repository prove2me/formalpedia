-- Prove2me | solution 1 for GlobalTheory.KerSubInf.kerSub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:10:13.367926+00:00
-- url     : https://prove2.me/submissions/37f67f72-0fe5-4c41-8754-8f126b44354c

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_21.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
import Definitions.hex_27.hex_c3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityReal_e92bbcc59ed05d18
import Definitions.hex_8a.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PureLApply
import Definitions.hex_94.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealLinePolynomialEquivarianceStatement
import Definitions.hex_73.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedPairThetaIdentity
import Theorems.hex_56.hex_b9.Thm_GlobalTheory_KerSubInf_actsD_zero
import Theorems.hex_81.hex_c5.Thm_GlobalTheory_KerSubInf_acts_zero
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_50.hex_d5.Thm_GlobalTheory_T_real_line_polynomial_equivariance
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped TensorProduct
open GlobalTheory GlobalTheory.KerSubInf
namespace GlobalTheory.KerSubInf
theorem _root_.solution : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Base F E) (a a' : ℕ) (G : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Geo σ a a') (X : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Chars F E) (om : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Rep σ G.V G.W) (om' : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Rep σ G.V' G.W) (R : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.RealMaps F a a') (Rf : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.FinMaps F a a'), GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.IsMatched B G X om om' R Rf → GlobalTheory.Published.ThetaSubInf G.M B.ψ B.emb om (G.M.Pol B.ψ B.emb ⊓ LinearMap.ker R.p) := by
  intro hKP F E _ _ _ _ _ σ B a a' G X om om' R Rf hM
  have hP := GlobalTheory.T.real_line_polynomial_equivariance hKP F E σ B a a' G X om om' hM.triple
  obtain ⟨hP1, hP2, hP3, hP4⟩ := hP
  refine ⟨inf_le_left, ?_, ?_, ?_, ?_⟩
  · intro γ hγ f hf f₁ hA
    exact ⟨hP1 γ hγ f hf f₁ hA, hM.real.quot.lie γ hγ f hf f₁ hA⟩
  · intro k hk f hf f₁ hA
    refine ⟨sub_mem (hP2 k hk f hf f₁ hA) hf, ?_⟩
    show R.p (f₁ - f) = 0
    rw [map_sub, hM.real.quot.cpt k hk f hf f₁ hA, sub_self]
  · intro γ hγ f hf f₁ hA
    obtain ⟨g, hg, _, hu⟩ := hP3 γ hγ f hf.1
    refine ⟨hu f₁ hA ▸ hg, ?_⟩
    show R.p f₁ = 0
    have hf0 : R.p f = 0 := hf.2
    have := hM.real.lie γ hγ f hf.1 0 (zero_mem _) f₁ 0 hA
      (actsD_zero (fun t => om' (1, γ (Multiplicative.ofAdd t)))) (by rw [hf0, map_zero])
    rw [this, map_zero]
  · intro k hk f hf f₁ hA
    obtain ⟨g, hg, _, hu⟩ := hP4 k hk f hf.1
    refine ⟨hu f₁ hA ▸ hg, ?_⟩
    show R.p f₁ = 0
    have hf0 : R.p f = 0 := hf.2
    have := hM.real.cpt k hk f hf.1 0 (zero_mem _) f₁ 0 hA
      (acts_zero (om' (1, k))) (by rw [hf0, map_zero])
    rw [this, map_zero]
end GlobalTheory.KerSubInf
