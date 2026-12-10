-- Prove2me | solution 1 for GlobalTheory.ShareOn.chi_one_of_toData
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T13:48:32.078749+00:00
-- url     : https://prove2.me/submissions/0932872e-2845-4f53-bb63-da7ba049a38f

import Mathlib
import Definitions.hex_a1.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RunModel
import Definitions.hex_c4.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsIsometryOfSabMap
import Definitions.hex_1a.hex_43.Def_Development_AbelianVarietyTheory_Counterexamples_ThetaValuation_UniformMultiplier
import Definitions.hex_33.hex_5f.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_LatticeAndConstantUnique
import Definitions.hex_3b.hex_95.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_ModelLatA
import Definitions.hex_5f.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLatPIffMulVec
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Module ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.IndefiniteRowSideFullHecke.FrameWeightGapBounds
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.CovTop Formalism.L2.Pj GlobalTheory.FormTies GlobalTheory.Shares
open ReciprocityTheory.ChartRestriction.G.PullbackSections.PfModelLatA
open GlobalTheory GlobalTheory.ShareOn
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.ShareOn
theorem _root_.solution {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (Xd : DataX E r) (X : Data E r)
    (e : Xd.toData = X) (h : ∀ la, ∀ γ ∈ X.Γ, X.χ la γ = 1) : ∀ la, ∀ γ ∈ Xd.Γ, Xd.χ la γ = 1 := by
  subst e
  exact h
end GlobalTheory.ShareOn
