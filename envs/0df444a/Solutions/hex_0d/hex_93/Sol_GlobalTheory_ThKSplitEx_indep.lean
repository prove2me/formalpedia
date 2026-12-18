-- Prove2me | solution 1 for GlobalTheory.ThKSplitEx.indep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T00:17:26.633612+00:00
-- url     : https://prove2.me/submissions/af5983ab-c171-4de5-b628-cb6251c44328

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_fb.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviElementAdaptedStatement
import Definitions.hex_f6.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdeleAbsGtOneStatement
import Definitions.hex_bc.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermUnipotentIntegralStatement
import Definitions.hex_63.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftLeftInvariantStatement
import Definitions.hex_ae.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermFundamentalDomainStatement
import Definitions.hex_81.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermHaarVanishStatement
import Definitions.hex_9d.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleAdaptedPlaneRestriction
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_0f.hex_a4.Thm_GlobalTheory_GlEmbed_hQ
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at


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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ThKSplitEx
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.ThKSplitEx
theorem _root_.solution {f g : (AE F E)ˣ → ℂ} (hf : f 1 = 1) (hg : g 1 = 1) (hne : ∃ t, f t ≠ g t) {P Q : ℂ}
    (h : ∀ t, P * f t + Q * g t = 0) : P = 0 ∧ Q = 0 := by
  obtain ⟨t, ht⟩ := hne
  have h1 := h 1
  rw [hf, hg, mul_one, mul_one] at h1
  have hQ : Q = -P := by linear_combination h1
  have h2 := h t
  rw [hQ] at h2
  have h3 : P * (f t - g t) = 0 := by linear_combination h2
  have hP : P = 0 := (mul_eq_zero.1 h3).resolve_right (sub_ne_zero.2 ht)
  exact ⟨hP, by rw [hQ, hP, neg_zero]⟩
end GlobalTheory.ThKSplitEx
