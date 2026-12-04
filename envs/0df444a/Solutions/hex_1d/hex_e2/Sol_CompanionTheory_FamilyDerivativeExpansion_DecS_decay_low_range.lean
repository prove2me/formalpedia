-- Prove2me | solution 1 for CompanionTheory.FamilyDerivativeExpansion.DecS.decay_low_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:50:24.515495+00:00
-- url     : https://prove2.me/submissions/5fe0f76e-42f7-47f7-8c92-3ca3ef75f6d1

import Definitions.hex_e0.hex_21.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_InfinitesimalDecay_DecBoundOfCompact
import Definitions.hex_50.hex_cf.Def_Formalism_HermitianCurvature_BesselNonvanishingReduction
import Definitions.hex_b5.hex_15.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PolynomialProperness_ZhatNormLinearBound
import Definitions.hex_47.hex_f9.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AdmissibleSmoothVectors_AdmissibleOfIwasawa
import Definitions.hex_bd.hex_86.Def_CompanionTheory_AutomorphicTheory_KFiniteVectors_KDecay
import Definitions.hex_23.hex_46.Def_CompanionTheory_AutomorphicTheory_RankOneEstimates_DecSender
import Theorems.hex_3f.hex_46.Thm_CompanionTheory_FamilyDerivativeExpansion_DecS_decay
import Theorems.hex_06.hex_3b.Thm_CompanionTheory_D_gk_admitted_k_finite_smooth
import Theorems.hex_be.hex_13.Thm_Formalism_FourierDecayAlt_P_B1_decay
import Theorems.hex_aa.hex_f1.Thm_MainStatements_BetaInf_isKFinHpk_of_low


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData ReciprocityTheory.ChartRestriction.DS
open scoped InnerProductSpace
noncomputable section
open CompanionTheory CompanionTheory.FamilyDerivativeExpansion CompanionTheory.FamilyDerivativeExpansion.DecS
namespace CompanionTheory.FamilyDerivativeExpansion.DecS
theorem _root_.solution : DecLow := by
  intro k r _ ε lam h H _ _ _ σ hl hσ hg hh P hP w₁ w₂ h₁ h₂
  have s := fun w hw => CompanionTheory.D.gk.admitted.k_finite_smooth k r ε lam H σ hl hσ w
    (MainStatements.BetaInf.isKFinHpk_of_low (lam := lam) (σ := σ) hP (w := w) hw)
  obtain ⟨C, Ws, -, h2⟩ := decay hl hσ hg hh w₂ (s _ h₂)
  exact ⟨_, fun x hx => h2 (aOf r h) le_rfl w₁ (s _ h₁) x hx⟩
end CompanionTheory.FamilyDerivativeExpansion.DecS
