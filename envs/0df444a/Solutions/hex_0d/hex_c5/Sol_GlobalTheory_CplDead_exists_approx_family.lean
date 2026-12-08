-- Prove2me | solution 1 for GlobalTheory.CplDead.exists_approx_family
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T06:39:16.916478+00:00
-- url     : https://prove2.me/submissions/0b74d01c-d277-4b11-91cb-5d898740d6a5

import Mathlib
import Definitions.hex_ab.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_CosInj
import Definitions.hex_7e.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PhiTopAgree
import Definitions.hex_c9.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TwistPlaceCouplingIndexFiniteLevelStable
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_f3.hex_09.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EmbHInjective
import Definitions.hex_15.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FullOfSpanEqTop
import Definitions.hex_4a.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_XiCpl1EqZeroOfFrames
import Theorems.hex_dc.hex_f8.Thm_GlobalTheory_CplDead_full_finset_inf
import Theorems.hex_9a.hex_91.Thm_Formalism_FourierDecayAlt_P_A6x8_Adic_approx
import Theorems.hex_cc.hex_b4.Thm_Formalism_FourierDecayAlt_P_AdicNeighbourhood_Adic_approx
import Theorems.hex_24.hex_92.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_Adic_approx
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_ba.hex_c8.Thm_Formalism_FourierDecayAlt_P_S6x6_approx
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_d8.hex_98.Thm_Formalism_L2_DIV_localization_mono
import Theorems.hex_fa.hex_23.Thm_Formalism_L2_Indef_Tree_localization_mono
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_ec.hex_82.Thm_GlobalTheory_LatVac_approx
import Theorems.hex_7c.hex_74.Thm_GlobalTheory_ThetaMove_Full_approx
import Theorems.hex_54.hex_81.Thm_GlobalTheory_ThetaMove_localization_mono
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix ValuativeRel Formalism.L2.Col
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.CplDead
open Formalism.HermitianLatticesTheory GlobalTheory.ThetaMove
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.CplDead
theorem _root_.solution {W : Type} [AddCommGroup W] [Module (𝓞 E) W] (S : Finset (HeightOneSpectrum (𝓞 E)))
    (M : HeightOneSpectrum (𝓞 E) → Submodule (𝓞 E) W) (hM : ∀ P, Full (M P)) (x : HeightOneSpectrum (𝓞 E) → W) :
    ∃ t : W, ∀ P ∈ S, t - x P ∈ localization₂ P.asIdeal (M P) := by
  have h := fun P => (full_finset_inf S M hM).approx {P} (x P)
  choose t h1 h2 using h
  refine ⟨∑ P ∈ S, t P, fun P hP => localization_mono P (Finset.inf_le hP) ?_⟩
  rw [← Finset.add_sum_erase S t hP, add_sub_right_comm]
  refine Submodule.add_mem _ (h1 P P (Finset.mem_singleton_self P)) (Submodule.sum_mem _ fun Q hQ => h2 Q P ?_)
  rw [Finset.mem_singleton]
  exact (Finset.ne_of_mem_erase hQ).symm
end GlobalTheory.CplDead
