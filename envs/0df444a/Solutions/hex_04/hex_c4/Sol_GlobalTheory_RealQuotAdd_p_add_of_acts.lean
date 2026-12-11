-- Prove2me | solution 1 for GlobalTheory.RealQuotAdd.p_add_of_acts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-11T05:01:40.070594+00:00
-- url     : https://prove2.me/submissions/0c2bec94-8fa2-43d0-bdb9-348114e61092

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_41.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndLineInf
import Definitions.hex_59.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KStab
import Definitions.hex_5d.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolEqISupFockDeg
import Definitions.hex_99.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KEqOnId
import Definitions.hex_52.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowPartCompactStableStatement
import Definitions.hex_ab.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowPartFiniteDimensionalStatement
import Definitions.hex_94.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealLinePolynomialEquivarianceStatement
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEq
import Definitions.hex_4b.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinHasTemperateGrowth
import Definitions.hex_60.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedPolynomialTripleProduct
import Theorems.hex_41.hex_80.Thm_GlobalTheory_RealQuotAdd_acts_sub_sub
import Theorems.hex_34.hex_b0.Thm_GlobalTheory_RealQuotAdd_acts_zero
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_38.hex_ef.Thm_Formalism_HC_Der_Rd_abel
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_81.hex_c5.Thm_GlobalTheory_KerSubInf_acts_zero
import Theorems.hex_50.hex_d5.Thm_GlobalTheory_T_real_line_polynomial_equivariance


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
open GlobalTheory GlobalTheory.RealQuotAdd
open GlobalTheory.ThK.EvAt0.PolD
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.RealQuotAdd
theorem _root_.solution : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (B : Base F E) (a a' : ℕ) (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W)
    (R : RealMaps F a a') (Rf : FinMaps F a a'), IsMatched B G X om om' R Rf →
      ∀ k ∈ KInf σ G.W B.emb, ∀ f ∈ G.M.Pol B.ψ B.emb, ∀ g ∈ G.M.Pol B.ψ B.emb, ∀ h ∈ G.M.Pol B.ψ B.emb,
        ∀ f₁ g₁ h₁ : SInf F (Fin a × Fin (a + a')), Acts (evI F) (om (1, k)) f f₁ → Acts (evI F) (om (1, k)) g g₁ →
          Acts (evI F) (om (1, k)) h h₁ → R.p f = R.p g + R.p h → R.p f₁ = R.p g₁ + R.p h₁ := by
  intro hKP F E _ _ _ _ _ σ B a a' G X om om' R Rf hM k hk f hf g hg h hh f₁ g₁ h₁ af ag ah hp
  obtain ⟨-, -, -, hP4⟩ := GlobalTheory.T.real_line_polynomial_equivariance hKP F E σ B a a' G X om om' hM.triple
  have he : f - g - h ∈ G.M.Pol B.ψ B.emb := Submodule.sub_mem _ (Submodule.sub_mem _ hf hg) hh
  obtain ⟨e₁, -, ae, -⟩ := hP4 k hk _ he
  have e1 : e₁ = f₁ - g₁ - h₁ := acts_sub_sub (om (1, k)) af ag ah ae
  have h0 : R.p (f - g - h) = R.p' 0 := by
    rw [map_sub, map_sub, hp, map_zero]; abel
  have h1 := hM.real.cpt k hk _ he 0 (Submodule.zero_mem _) e₁ 0 ae (acts_zero (om' (1, k))) h0
  rw [e1, map_sub, map_sub, map_zero, sub_sub, sub_eq_zero] at h1
  exact h1
end GlobalTheory.RealQuotAdd
