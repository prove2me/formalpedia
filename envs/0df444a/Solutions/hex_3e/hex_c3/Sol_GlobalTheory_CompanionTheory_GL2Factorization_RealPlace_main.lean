-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GL2Factorization.RealPlace.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:52:56.29668+00:00
-- url     : https://prove2.me/submissions/d1f11054-ccfe-46ea-ba4e-ef6c87d45ce4

import Mathlib
import Definitions.hex_69.hex_20.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_CasselmanShalikaStandardVector
import Definitions.hex_cd.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BndIUnits
import Definitions.hex_5f.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousRealWhittakerStatement
import Definitions.hex_88.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormRealWhittakerTorusLeStatement
import Definitions.hex_a7.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeylTransposeInvIwasawaRealStatement
import Definitions.hex_c7.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EmbeddingIwasawaRealOrthogonalStatement
import Definitions.hex_d9.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Weyl3TransposeInvEmbeddingIwasawaStatement
import Definitions.hex_26.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousOfSmoothRealGL3Statement
import Definitions.hex_c0.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousRealEmbeddingGL3Statement
import Definitions.hex_f4.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousRealTransposeInvStatement
import Definitions.hex_fb.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousIwasawaRealParametrizationStatement
import Definitions.hex_59.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousRealRotationOrthogonalStatement
import Definitions.hex_7e.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableIwasawaRealOfDecayStatement
import Definitions.hex_9c.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormZetaIntegrandDecayBoundStatement
import Definitions.hex_cd.hex_44.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealThetaIntegralConvergence
import Theorems.hex_1c.hex_43.Thm_GlobalTheory_CompanionTheory_GL2Factorization_RealPlace_cont_rI
import Theorems.hex_cc.hex_f5.Thm_GlobalTheory_CompanionTheory_GL2Factorization_RealPlace_int_core
import Theorems.hex_b5.hex_1d.Thm_GlobalTheory_CompanionTheory_GL2Factorization_RealPlace_cont_thR
import Theorems.hex_33.hex_95.Thm_GlobalTheory_CompanionTheory_GL2Factorization_RealPlace_norm_thR_le
import Theorems.hex_25.hex_98.Thm_GlobalTheory_T_continuous_of_smooth_real_GL3
import Theorems.hex_a5.hex_83.Thm_GlobalTheory_T_continuous_real_transposeInv
import Theorems.hex_e3.hex_b8.Thm_GlobalTheory_T_embedding_iwasawa_real_orthogonal
import Theorems.hex_8e.hex_08.Thm_GlobalTheory_T_weyl3_transposeInv_embedding_iwasawa
import Theorems.hex_fc.hex_97.Thm_GlobalTheory_T_weyl_transposeInv_iwasawa_real
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
import Theorems.hex_ca.hex_2c.Thm_GroundTheory_Automorphic_Spherical_Bdd_mul
import Theorems.hex_5a.hex_0f.Thm_GroundTheory_Automorphic_Spherical_MBdd_mul
import Theorems.hex_af.hex_3d.Thm_GroundTheory_LocalField_IsCharacter_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open GroundTheory.Global.AdicLiesOver
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open Ad3.R (G2 Jd md KA lc)
open scoped NumberField.AdeleRing ValuativeRel
open GlobalTheory.CompanionTheory.GL2Factorization
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GL2Factorization GlobalTheory.CompanionTheory.GL2Factorization.RealPlace
namespace GlobalTheory.CompanionTheory.GL2Factorization.RealPlace
theorem _root_.solution : ∀ (k : ℕ) (V : Submodule ℂ (GL (Fin 3) ℝ → ℂ)) (E : Fin 3 → Fin 3 → Module.End ℂ V), WhR k V E → ∀ W ∈ V, ∀ (n : ℤ) (t : ℝ),
  (∀ s : ℂ, Continuous (fun p : ℝˣ × ℝˣ × GL (Fin 2) ℝ => rI W (thR n t) s p.1 p.2.1 p.2.2) ∧
    Continuous (fun p : ℝˣ × ℝˣ × GL (Fin 2) ℝ => rI (GL2LocalData.dW3R W) (GL2LocalData.dW2R (thR n t)) s p.1 p.2.1 p.2.2)) ∧
  ∃ σ : ℝ, ∀ s : ℂ, σ < s.re → ∀ ε : Bool, Integrable (GL2LocalData.iwR W (thR n t) s ε) GL2LocalData.mIwR ∧
    Integrable (GL2LocalData.iwR (GL2LocalData.dW3R W) (GL2LocalData.dW2R (thR n t)) s ε) GL2LocalData.mIwR := by
  intro k V E h W hW n t
  have cW : Continuous W := GlobalTheory.T.continuous_of_smooth_real_GL3 W (h.smooth W hW)
  have cT : Continuous (thR n t) := cont_thR n t
  have cW' : Continuous (GL2LocalData.dW3R W) := by
    unfold GL2LocalData.dW3R
    exact cW.comp (continuous_const.mul (GlobalTheory.T.continuous_real_transposeInv 3))
  have cT' : Continuous (GL2LocalData.dW2R (thR n t)) := by
    unfold GL2LocalData.dW2R
    exact cT.comp (continuous_const.mul (GlobalTheory.T.continuous_real_transposeInv 2))
  refine ⟨fun s => ⟨cont_rI cW cT s, cont_rI cW' cT' s⟩, ?_⟩
  obtain ⟨T, hT⟩ := h.gauge W hW
  have hm : 0 ≤ mE n := by unfold mE; positivity
  refine ⟨(T : ℝ) + 3, fun s hs ε => ⟨?_, ?_⟩⟩
  · refine int_core W (thR n t) cW cT T (mE n) hm ?_ (fun a b k hk => norm_thR_le n t a b k hk) s hs ε
    intro N
    obtain ⟨C, hC⟩ := hT N
    refine ⟨C, fun a b k hk => ?_⟩
    obtain ⟨e1, e2⟩ := GlobalTheory.T.embedding_iwasawa_real_orthogonal a b k hk
    rw [e1]
    exact hC a b _ e2
  · refine int_core _ _ cW' cT' T (mE n) hm ?_ ?_ s hs ε
    · intro N
      obtain ⟨C, hC⟩ := hT N
      refine ⟨C, fun a b k hk => ?_⟩
      obtain ⟨o, ho, e⟩ := GlobalTheory.T.weyl3_transposeInv_embedding_iwasawa a b k hk
      have e' : GL2LocalData.dW3R W (GL2LocalData.emR (dg2 (a * b) b * k)) = W (dg (b * a) a 1 * o) := by
        unfold GL2LocalData.dW3R
        rw [e, h.cen W hW]
      rw [e']
      have := hC b a o ho
      rw [mul_comm |(b : ℝ)| |(a : ℝ)|, mul_comm (1 + |(b : ℝ)|) (1 + |(a : ℝ)|)] at this
      exact this
    · intro a b k hk
      obtain ⟨k', hk', e⟩ := GlobalTheory.T.weyl_transposeInv_iwasawa_real a b k hk
      unfold GL2LocalData.dW2R
      rw [e]
      exact norm_thR_le n t a _ k' hk'
end GlobalTheory.CompanionTheory.GL2Factorization.RealPlace
